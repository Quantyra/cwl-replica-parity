import Assembly
import SectorFlow

/-! Scope — §§2–5. Householder formula for the bilinear complement, terminal
ensemble projection, mechanical preparation and passive product channels.
The physical Gaussian identification remains the explicit Conversion input. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset Filter Topology

private theorem house (n : ℕ) : Nonempty (LabelFrame (n+1)) := by
  let s : ℂ := ↑(Real.sqrt (↑(n+1:ℕ)))
  have sqs : s^2 = n+1 := by
    rw [show s = _ from rfl,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hs : s ≠ 0 := by unfold s; exact_mod_cast (by positivity : Real.sqrt (↑(n+1:ℕ)) ≠ 0)
  have ht : s+1 ≠ 0 := by
    have h : 0 < Real.sqrt (↑(n+1:ℕ))+1 := by positivity
    unfold s
    exact_mod_cast h.ne'
  let k := fun x : Fin (n+1) → ℂ => (normalizedLabel x + x 0)/(s+1)
  have tail (x : Fin (n+1) → ℂ) :
      ∑ i : Fin n, x i.succ = s * normalizedLabel x - x 0 := by
    change _ = s * ((∑ i, x i)/s) - _
    rw [mul_div_cancel₀ _ hs,Fin.sum_univ_succ,add_sub_cancel_left]
  refine ⟨⟨fun x j => x j.succ - k x,?_⟩⟩
  intro x y
  have e : uniform x y = normalizedLabel x * normalizedLabel y := by
    unfold uniform normalizedLabel
    rw [div_mul_div_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),
      Complex.ofReal_natCast]
  change ∑ j : Fin n, (x j.succ-k x)*(y j.succ-k y) = _
  rw [e,Fin.sum_univ_succ (fun i => x i*y i)]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,tail]
  rw [show (n:ℂ) = s^2-1 by rw [sqs]; ring]
  unfold k
  field_simp
  ring

/-- §2. A witness for the bilinear complement identity at every positive size. -/
def physicalFrame {n : ℕ} (hn : 0 < n) : LabelFrame n :=
  Classical.choice (by cases n with
    | zero => omega
    | succ m => exact house m)

/-- §§2,5. The terminal classical split and its tensor kernel in line labels. -/
theorem ensemble_projection {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : Stable h)
    {r : Reader} (rule : Conversion r) (u : Fin n → PhasePoint) (x y : Fin n → ℂ) :
    let g := endpoint r h
    let z := endpoint r 0
    let R := physicalFrame hn
    (∀ i, ensemble h u pulseT i =
      spectralFlow h pulseT (centerPoint u) + (u i - centerPoint u)) ∧
    modeKernel g.C g.A g.B g.D (normalizedLabel x) (scaleM h*normalizedLabel y) *
      (∏ j, modeKernel z.C z.A z.B z.D (R.row x j) (R.row y j)) =
    prefactor g z n * Complex.exp (pairExponent g.A g.B g.D (scaleM h) x y) := by
  dsimp only
  refine ⟨(ensemble_solution hn u hh).2.2,?_⟩
  rw [tensor_kernel,(assembled_exponents rule x y h).2]
  rfl

/-- §4. Collective width ω/Ω and relative width one in units of Ω. -/
theorem ground_reflection (n : ℕ) (hn : 1 < n) (h : ℝ) (hp : 0 < h) (hu : h < 1/2) :
    let W := fun x y : ℝ => Real.sqrt (1-2*h)*((x+y)^2/n) +
      (x^2+y^2-(x+y)^2/n)
    W 1 1 ≠ W (-1) 1 ∧ ¬ ∃ w : ℝ, ∀ x y, W x y = w*(x^2+y^2) := by
  have e : 0 < 1-Real.sqrt (1-2*h) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-2*h by linarith)]
  have w (x y : ℝ) : Real.sqrt (1-2*h)*((x+y)^2/n) + (x^2+y^2-(x+y)^2/n) =
      x^2+y^2-(1-Real.sqrt (1-2*h))*(x+y)^2/n := by ring
  dsimp only
  simp only [w]
  exact reflection_failure n (by omega) _ e

def passiveProduct {n : ℕ} (z : ℂ) (s t : Finset (Fin n)) :=
  ∏ i : Fin n, if i ∈ s then (if i ∈ t then z else 0) else (if i ∈ t then 0 else 1)

/-- §3. Vacuum and single-photon local entries of the independent product. -/
theorem product_channels (z : ℂ) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, passiveProduct z {i} {j}) / (n:ℂ) = collectiveChannel z n ∧
    passiveProduct z (univ : Finset (Fin n)) univ = lineChannel z n := by
  have e (i j : Fin n) : passiveProduct z {i} {j} = if i = j then z else 0 := by
    unfold passiveProduct
    by_cases h : i = j
    · subst j
      rw [prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · rw [ite_eq_right h]
      apply prod_eq_zero (mem_univ i)
      simp [h]
  constructor
  · simp only [e,collectiveChannel]
  · simp [passiveProduct,lineChannel]

/-- §3. The explicit splitter column with the two normalized limits. -/
theorem splitter_limits (x y z w : ℂ) :
    let u : ℂ := ↑(Real.sqrt (3/4))
    let v : ℂ := ↑(Real.sqrt (1/4))
    star (u*x-v*y)*(u*z-v*w) + star (v*x+u*y)*(v*z+u*w) = star x*z + star y*w ∧
    Tendsto (returnShare collectiveChannel u v) atTop (𝓝 (1/2)) ∧
    Tendsto (returnShare lineChannel u v) atTop (𝓝 (3/4)) := by
  intro u v
  have hu : ‖u‖^2 = 3/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have hv : ‖v‖^2 = 1/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  obtain ⟨cu,cv,lu,lv,_⟩ := passive_counterexample u v hu hv
  refine ⟨beam_splitter x y z w,?_,?_⟩
  · have t := cu.div (cu.add cv) (by norm_num)
    norm_num at t
    exact t
  · have t := lu.div (lu.add lv) (by norm_num)
    norm_num at t
    exact t
end P038Cert
