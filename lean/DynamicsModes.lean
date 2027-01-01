import Quadratures

/-! Scope — §§2–5. Bogoliubov entries and their first variations.
Here the slopes follow by direct spectral differentiation. Variation
integrates the corresponding real quadratic symbol separately. -/
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert
open ModeCalc

def zeroRow (_ _ : ℝ) : ℝ := 0
def cc (δ : ℝ) (v x y : ℝ → ℝ) (e s h : ℝ) :=
  proj s δ v h * (x h / y h + e * (y h / x h)) / 2
def ff (δ : ℝ) (v x y : ℝ → ℝ) (e s h : ℝ) :=
  proj s δ v h * (e * (x h * y h)) / 2
def kk (δ : ℝ) (v x y : ℝ → ℝ) (s h : ℝ) :=
  -proj s δ v h / (2 * (x h * y h))

/-- Sections 2 and 5. Free-mode Bogoliubov entries. The signs e=1 and
e=−1 select the number and pair blocks. The sign t=−1 conjugates. -/
def entry (δ : ℝ) (v x y : ℝ → ℝ) (e t h : ℝ) : ℂ :=
  (δ * (1+e)/2 : ℝ) + (both (cc δ v x y e) zeroRow zeroRow h : ℂ) +
    Complex.I * (t : ℂ) * (both zeroRow (ff δ v x y (-e)) (fun s h => -kk δ v x y s h) h : ℂ)

def Jet (f : ℝ → ℂ) (z l : ℂ) := f 0 = z ∧ HasDerivAt f l 0

private theorem entryJet (δ : ℝ) (v x y : ℝ → ℝ) (e t : ℝ)
    (hv : DifferentiableAt ℝ v 0) (hx : DifferentiableAt ℝ x 0)
    (hy : DifferentiableAt ℝ y 0) (X : x 0 = 1) (Y : y 0 = 1) :
    Jet (entry δ v x y e t) (↑(δ * (1+e)/2))
      (Complex.I * (t : ℂ) * ↑(pulseT/4 *
        (proj 1 δ v 0 * (1 + e * (fplus^2)⁻¹) +
         proj (-1) δ v 0 * (1 + e * (fminus^2)⁻¹)))) := by
  have dz : ∀ s, (s = 1 ∨ s = -1) → DifferentiableAt ℝ (zeroRow s) 0 := fun _ _ => differentiableAt_const _
  have pr : ∀ s, DifferentiableAt ℝ (proj s δ v) 0 := by
    intro s
    exact (differentiableAt_const δ |>.add (((differentiableAt_const s).mul hv).div
      drad.differentiableAt (by rw [rad0]; exact dp.ne'))).div_const _
  have xn : x 0 ≠ 0 := by simp [X]
  have yn : y 0 ≠ 0 := by simp [Y]
  have r := modes (cc δ v x y e) zeroRow zeroRow (fun s _ =>
    ((pr s).mul ((hx.div hy yn).add ((differentiableAt_const e).mul
      (hy.div hx xn)))).div_const _) dz dz
  have i := modes zeroRow (ff δ v x y (-e)) (fun s h => -kk δ v x y s h) dz
    (fun s _ => ((pr s).mul ((differentiableAt_const _).mul (hx.mul hy))).div_const _)
    (fun s _ => ((pr s).neg.div ((differentiableAt_const _).mul (hx.mul hy))
      (by simp [X,Y])).neg)
  constructor
  · simp [entry, r.1, i.1]
  · have g := (r.2.ofReal_comp.const_add ((δ * (1+e)/2 : ℝ) : ℂ)).add
      (i.2.ofReal_comp.const_mul (Complex.I * (t : ℂ)))
    convert g using 1 <;> try rfl
    simp only [zeroRow, ff, kk, X, Y]
    push_cast
    ring

def unitScale (_ : ℝ) : ℝ := 1
def optical (e t : ℝ) := entry 1 id unitScale unitScale e t
def mechanical (e t : ℝ) := entry 1 (fun h => -h) scaleM scaleM e t
def cross (e t : ℝ) := entry 0 (fun _ => d) unitScale scaleM e t
def reverseCross (e t : ℝ) := entry 0 (fun _ => d) scaleM unitScale e t

/-- Sections 2 and 3. At return the two diagonal entries have the same first jet. -/
theorem jdiag (e t : ℝ) :
    let z := ((1+e)/2 : ℝ)
    let l := Complex.I * (t : ℂ) * ↑(pulseT/8 *
      (2 + e * (fplus^2)⁻¹ + e * (fminus^2)⁻¹))
    Jet (optical e t) z l ∧ Jet (mechanical e t) z l := by
  have h := entryJet 1 id unitScale unitScale e t differentiableAt_id
    (differentiableAt_const _) (differentiableAt_const _) rfl rfl
  have m : scaleM 0 = 1 := by simp [scaleM]
  have k := entryJet 1 (fun h => -h) scaleM scaleM e t differentiableAt_id.neg
    dscale.differentiableAt dscale.differentiableAt m m
  simp only [proj, id_eq, neg_zero, mul_zero, zero_div, add_zero, one_mul] at h k
  have eq : pulseT/4 *
      (1/2 * (1 + e * (fplus^2)⁻¹) + 1/2 * (1 + e * (fminus^2)⁻¹)) =
      pulseT/8 * (2 + e * (fplus^2)⁻¹ + e * (fminus^2)⁻¹) := by ring
  rw [eq] at h k
  exact ⟨h, k⟩

/-- Section 5. The off-diagonal entries have the exchange Hessian at return. -/
theorem jcross (e t : ℝ) :
    Jet (cross e t) 0 (Complex.I * (t : ℂ) * (e : ℂ) * ↑(-beta)) ∧
    Jet (reverseCross e t) 0 (Complex.I * (t : ℂ) * (e : ℂ) * ↑(-beta)) := by
  have m : scaleM 0 = 1 := by simp [scaleM]
  have p := entryJet 0 (fun _ => d) unitScale scaleM e t (differentiableAt_const _)
    (differentiableAt_const _) dscale.differentiableAt rfl m
  have q := entryJet 0 (fun _ => d) scaleM unitScale e t (differentiableAt_const _)
    dscale.differentiableAt (differentiableAt_const _) m rfl
  simp only [proj, rad0, mul_div_assoc, div_self dp.ne', mul_one, zero_add, zero_mul,
    zero_div, Complex.ofReal_zero] at p q
  have eq : pulseT/4 *
      (1/2 * (1 + e * (fplus^2)⁻¹) + -1/2 * (1 + e * (fminus^2)⁻¹)) =
      e * -beta := by rw [← exchange_hessian]; ring
  rw [eq, Complex.ofReal_mul, ← mul_assoc] at p q
  exact ⟨p, q⟩

end P038Cert
