import DynamicsModes

/-! Scope — §2. Spectral projectors and Hamiltonian evolution in mass-one coordinates. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

abbrev PhasePoint := ℝ × ℝ × ℝ × ℝ
abbrev Flow := ℝ → PhasePoint → PhasePoint

def Motion (h : ℝ) (z : ℝ → PhasePoint) (t : ℝ) : Prop :=
    let y := z t
    HasDerivAt (fun s => (z s).1) y.2.2.1 t ∧
    HasDerivAt (fun s => (z s).2.1) y.2.2.2 t ∧
    HasDerivAt (fun s => (z s).2.2.1) (-(y.1 + d*y.2.1)) t ∧
    HasDerivAt (fun s => (z s).2.2.2) (-(d*y.1 + (1-2*h)*y.2.1)) t

/-- §2. Hamilton's equations for V_h in optical, mechanical, momentum order. -/
def PulseODE (h : ℝ) (U : Flow) : Prop :=
  U 0 = id ∧ ∀ x t, t ∈ Set.Icc 0 pulseT →
    Motion h (fun s => U s x) t


def Stable (h : ℝ) := 0 < 1-h-radius h

/-- §2. Both oscillator frequencies are real and positive near the return. -/
theorem stable_near : ∀ᶠ h in 𝓝 (0 : ℝ), Stable h := by
  have cr : Continuous radius :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have c : Continuous (fun h : ℝ => 1-h-radius h) :=
    (continuous_const.sub continuous_id).sub cr
  exact c.continuousAt.eventually (lt_mem_nhds (by
    simp [radius, Real.sqrt_sq (show 0 ≤ d by norm_num [d])]
    norm_num [d]))

def rotQ (w q p t : ℝ) := Real.cos (t*w)*q + Real.sin (t*w)/w*p
def rotP (w q p t : ℝ) := Real.cos (t*w)*p - w*Real.sin (t*w)*q

def oa (s h : ℝ) := proj s 1 id h
def om (s h : ℝ) := proj s 0 (fun _ => d) h
def mm (s h : ℝ) := proj s 1 (fun u => -u) h

private theorem eigen_nums (s h r : ℝ) (hs2 : s ^ 2 = 1) (rsq : r ^ 2 = h ^ 2 + d ^ 2) :
    (1 - h + s * r) * (r + s * h) = r + s * h + s * d ^ 2 ∧
    (1 - h + s * r) * (s * d) = s * d + d * (r - s * h) ∧
    (1 - h + s * r) * (s * d) = d * (r + s * h) + (1 - 2 * h) * (s * d) ∧
    (1 - h + s * r) * (r - s * h) = s * d ^ 2 + (1 - 2 * h) * (r - s * h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s * rsq + r * h * hs2
  · linear_combination r * d * hs2
  · linear_combination r * d * hs2
  · linear_combination s * rsq - r * h * hs2

private theorem proj_norm (s h : ℝ) (hr : radius h ≠ 0) :
    oa s h = (radius h + s * h) / (2 * radius h) ∧
    om s h = s * d / (2 * radius h) ∧
    mm s h = (radius h - s * h) / (2 * radius h) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold oa proj
    simp only [id_eq]
    rw [← div_self hr, ← add_div, div_div, mul_comm (radius h) 2]
  · unfold om proj
    simp only [zero_add]
    rw [div_div, mul_comm (radius h) 2]
  · unfold mm proj
    change (1 + s * (-h) / radius h) / 2 = (radius h - s * h) / (2 * radius h)
    rw [show s * (-h) = -(s * h) by ring, ← div_self hr, ← add_div, ← sub_eq_add_neg,
      div_div, mul_comm (radius h) 2]

/-- §2. Each projector intertwines the potential with its squared frequency. -/
theorem eigen (s h : ℝ) (hs : s = 1 ∨ s = -1) (hh : Stable h) :
    freq s h ≠ 0 ∧
    freq s h ^ 2 * oa s h = oa s h + d*om s h ∧
    freq s h ^ 2 * om s h = om s h + d*mm s h ∧
    freq s h ^ 2 * om s h = d*oa s h + (1-2*h)*om s h ∧
    freq s h ^ 2 * mm s h = d*om s h + (1-2*h)*mm s h := by
  have dp : 0 < d := by norm_num [d]
  have rp : 0 < radius h := by unfold radius; positivity
  have rs : radius h ^ 2 = h^2+d^2 := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have pos : 0 < 1-h+s*radius h := by
    unfold Stable at hh
    rcases hs with rfl|rfl <;> linarith
  obtain ⟨nA, nB, nC, nD⟩ := eigen_nums s h (radius h) hs2 rs
  obtain ⟨hoa, hom, hmm⟩ := proj_norm s h rp.ne'
  have ω : freq s h ^ 2 = 1 - h + s * radius h := by simp [freq, Real.sq_sqrt pos.le]
  refine ⟨(Real.sqrt_pos.mpr pos).ne', ?_, ?_, ?_, ?_⟩
  all_goals simp only [ω, hoa, hom, hmm, ← mul_div_assoc, ← add_div, nA, nB, nD,
    show s * d ^ 2 = d * (s * d) by ring]

  rw [← nB, nC]

end P038Cert
