import Pulse

/-! Scope — Sections 2, 3 and 5. Spectral evolution of the two normal
modes in the mass-one potential, and the coherent Gaussian coefficients
in free endpoint coordinates. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

def radius (h : ℝ) := Real.sqrt (h^2 + d^2)
def freq (s h : ℝ) := Real.sqrt (1-h+s*radius h)
def proj (s δ : ℝ) (v : ℝ → ℝ) (h : ℝ) := (δ + s*v h / radius h)/2
def scaleM (h : ℝ) := Real.sqrt (Real.sqrt (1-2*h))

namespace ModeCalc

/-- §2. The specified coupling is positive. -/
theorem dp : 0 < d := by norm_num [d]
/-- §2. Spectral radius at return. -/
theorem rad0 : radius 0 = d := by simp [radius, Real.sqrt_sq dp.le]
/-- §3. Stationarity of the spectral radius. -/
theorem drad : HasDerivAt radius 0 0 := by
  have t := (((hasDerivAt_id' (0 : ℝ)).pow 2).add_const (d^2)).sqrt
    (by simp [dp.ne'])
  simp at t
  exact t

/-- §3. Frequency derivative. -/
theorem dfreq (s : ℝ) (hp : 0 < 1+s*d) :
    HasDerivAt (freq s) (-1 / (2*freq s 0)) 0 := by
  have t := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).add
    (drad.const_mul s)).sqrt (by simpa [rad0] using hp.ne')
  simp only [mul_zero, add_zero] at t
  exact t

/-- §2. Mechanical boundary scale derivative. -/
theorem dscale : HasDerivAt scaleM (-1/2) 0 := by
  have t := (((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).sqrt
    (by norm_num)).sqrt (by norm_num))
  norm_num [scaleM] at t ⊢
  convert t using 1
  rfl

end ModeCalc
open ModeCalc

/-- Sections 2–3. Quadrature increments C−1, F, K of a spectral component,
combined with arbitrary differentiable real multipliers. -/
def block (s : ℝ) (u v w : ℝ → ℝ) (h : ℝ) :=
  u h * (Real.cos (pulseT * freq s h) - 1) +
  v h * (Real.sin (pulseT * freq s h) / freq s h) -
  w h * (freq s h * Real.sin (pulseT * freq s h))

private theorem mode (s : ℝ) (hp : 0 < 1+s*d)
    (hc : Real.cos (pulseT * freq s 0) = 1)
    {u v w : ℝ → ℝ} {a b c : ℝ} (hu : HasDerivAt u a 0)
    (hv : HasDerivAt v b 0) (hw : HasDerivAt w c 0) :
    block s u v w 0 = 0 ∧ HasDerivAt (block s u v w)
      (pulseT/2 * (w 0 - v 0 * (freq s 0 ^ 2)⁻¹)) 0 := by
  have hs : Real.sin (pulseT * freq s 0) = 0 := by
    have e := Real.sin_sq_add_cos_sq (pulseT * freq s 0)
    rw [hc, one_pow] at e
    by_contra h
    exact pow_ne_zero 2 h (add_right_cancel (e.trans (zero_add (1 : ℝ)).symm))
  have hn : freq s 0 ≠ 0 := (Real.sqrt_pos.2 (by simpa [rad0] using hp)).ne'
  have f := dfreq s hp
  have t := f.const_mul pulseT
  constructor
  · simp [block, hs, hc]
  · have hcos : HasDerivAt (fun h => Real.cos (pulseT * freq s h) - 1) 0 0 := by
      simpa [hs] using t.cos.sub_const (1 : ℝ)
    have hsinq : HasDerivAt (fun h => Real.sin (pulseT * freq s h) / freq s h)
        (-pulseT / (2 * freq s 0 ^ 2)) 0 := by
      have raw := t.sin.div f hn
      have eq :
          (Real.cos (pulseT * freq s 0) * (pulseT * (-1 / (2 * freq s 0))) * freq s 0 -
            Real.sin (pulseT * freq s 0) * (-1 / (2 * freq s 0))) / freq s 0 ^ 2 =
          -pulseT / (2 * freq s 0 ^ 2) := by
        rw [hs, hc, one_mul, zero_mul, sub_zero]
        generalize freq s 0 = x at hn ⊢
        field_simp [hn]
      exact eq ▸ raw
    have hfs : HasDerivAt (fun h => freq s h * Real.sin (pulseT * freq s h))
        (-(pulseT / 2)) 0 := by
      have raw := f.mul t.sin
      have eq :
          -1 / (2 * freq s 0) * Real.sin (pulseT * freq s 0) +
            freq s 0 * (Real.cos (pulseT * freq s 0) * (pulseT * (-1 / (2 * freq s 0)))) =
          -(pulseT / 2) := by
        rw [hs, hc, mul_zero, zero_add, one_mul]
        generalize freq s 0 = x at hn ⊢
        field_simp [hn]
      exact eq ▸ raw
    have hb := ((hu.mul hcos).add (hv.mul hsinq)).sub (hw.mul hfs)
    have eq :
        a * (Real.cos (pulseT * freq s 0) - 1) + u 0 * 0 +
          (b * (Real.sin (pulseT * freq s 0) / freq s 0) +
            v 0 * (-pulseT / (2 * freq s 0 ^ 2))) -
          (c * (freq s 0 * Real.sin (pulseT * freq s 0)) + w 0 * -(pulseT / 2)) =
        pulseT / 2 * (w 0 - v 0 * (freq s 0 ^ 2)⁻¹) := by
      simp only [hs, hc, sub_self, mul_zero, zero_add, div_eq_mul_inv, mul_inv_rev]
      ring
    exact eq ▸ hb

def both (u v w : ℝ → ℝ → ℝ) (h : ℝ) :=
  block 1 (u 1) (v 1) (w 1) h + block (-1) (u (-1)) (v (-1)) (w (-1)) h

/-- §3. Two-mode spectral derivative at return. -/
theorem modes (u v w : ℝ → ℝ → ℝ)
    (hu : ∀ s, (s = 1 ∨ s = -1) → DifferentiableAt ℝ (u s) 0)
    (hv : ∀ s, (s = 1 ∨ s = -1) → DifferentiableAt ℝ (v s) 0)
    (hw : ∀ s, (s = 1 ∨ s = -1) → DifferentiableAt ℝ (w s) 0) :
    both u v w 0 = 0 ∧ HasDerivAt (both u v w)
      (pulseT/2 * (w 1 0 - v 1 0 * (fplus ^ 2)⁻¹) +
       pulseT/2 * (w (-1) 0 - v (-1) 0 * (fminus ^ 2)⁻¹)) 0 := by
  have p : freq 1 0 = fplus := by simp [freq, rad0, fplus]
  have m : freq (-1) 0 = fminus := by simp [freq, rad0, fminus, sub_eq_add_neg]
  have cp : Real.cos (pulseT * freq 1 0) = 1 := by
    rw [p, plus_return, show 22 * Real.pi = (11 : ℕ) * (2 * Real.pi) by norm_num; ring]
    exact Real.cos_nat_mul_two_pi 11
  have cm : Real.cos (pulseT * freq (-1) 0) = 1 := by
    rw [m, minus_return, show 20 * Real.pi = (10 : ℕ) * (2 * Real.pi) by norm_num; ring]
    exact Real.cos_nat_mul_two_pi 10
  have P := mode 1 (by norm_num [d]) cp (hu 1 (Or.inl rfl)).hasDerivAt (hv 1 (Or.inl rfl)).hasDerivAt (hw 1 (Or.inl rfl)).hasDerivAt
  have M := mode (-1) (by norm_num [d]) cm (hu (-1) (Or.inr rfl)).hasDerivAt (hv (-1) (Or.inr rfl)).hasDerivAt (hw (-1) (Or.inr rfl)).hasDerivAt
  rw [p] at P
  rw [m] at M
  exact ⟨by simp only [both, P.1, M.1, add_zero], P.2.add M.2⟩

end P038Cert
