import Limits
import SectorFlow

/-! Scope — §§1–5. The collective projector and its complement, phase-fixed
Gaussian product and independent-label Fock projections. The conversion
rule [5] is used for both the shifted and unshifted pairs. Conversion specifies equality
with gaussianOf, whose physical interpretation is external. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology Finset
namespace P038Cert

abbrev Reader := ℝ → (PhasePoint → PhasePoint) → KernelData
def endpoint (r : Reader) (h : ℝ) := r h (spectralFlow h pulseT)
def Conversion (r : Reader) := GaussianIdentification r ∧
  ∀ M, (∀ x y, symp (M x) (M y) = symp x y) → r 0 M = gaussianOf 0 M

/-- §2. SN one-photon probabilities and relative kernel including its phase convention. -/
theorem sn_return {r : Reader} (rule : Conversion r) :
    endpoint r 0 = ⟨0,0,0,1,0,1⟩ ∧
    ‖(endpoint r 0).C * (endpoint r 0).Bo‖^2 = 1 ∧
    ‖(endpoint r 0).C * (endpoint r 0).B‖^2 = 0 := by
  have e : endpoint r 0 = ⟨0,0,0,1,0,1⟩ := by
    rw [endpoint, rule.2 _ (by rw [relative_return]; exact fun _ _ => rfl),
      terminal_kernel (by simp [scaleM])]
    obtain ⟨a,b,c,g,_,u,_,t⟩ := pulse_jets
    simp [spectralData,a.1,b.1,c.1,g.1,u,pref,t]
  simp [e]

def centered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) := x i - average x

/-- §2. The rank-one gravitational force has eigenvalues 1−2h and 1
on the uniform and relative components, with unchanged coupling d. -/
theorem force_split {n : ℕ} (x y : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    x i + d*y i = average x + d*average y + (centered x i + d*centered y i) ∧
    d*x i + y i - 2*h*average y = d*average x + (1-2*h)*average y +
      (d*centered x i + centered y i) := by
  unfold centered
  constructor <;> ring

def uniform {n : ℕ} (x y : Fin n → ℂ) := (∑ i, x i)*(∑ i, y i)/(n:ℂ)
def remLabel {n : ℕ} (x : Fin n → ℂ) (i : Fin n) := x i - (∑ j, x j)/(n:ℂ)

/-- §§2,5. Relative dot product in original labels, valid also for self-pairings. -/
theorem complement {n : ℕ} (x y : Fin n → ℂ) :
    ∑ i, remLabel x i * remLabel y i = (∑ i, x i*y i) - uniform x y := by
  by_cases hn : n = 0
  · subst n
    simp [uniform]
  have ne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [remLabel,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,uniform]
  field_simp
  ring

def prefactor (g r : KernelData) (n : ℕ) := g.C * r.C^(n-1)

def vacProjection (g r : KernelData) (n : ℕ) :=
  (∑ j ∈ range (n+1), MvPolynomial.C (r.C^(n-1)*(r.A/2)^j/j.factorial) *
    gaussian n n (g.A-r.A) g.C * squares n^j).coeff (labels univ)

/-- §5. Restricted to a returned relative kernel in projections. The uniform
mechanical scale acts on the surviving collective term only. A non-returning
relative occupied kernel requires separate relative label contractions. -/
def mechProjection (g r : KernelData) (h : ℝ) (n : ℕ) :=
  prefactor g r n * occupied (univ : Finset (Fin n)) (g.A-r.A) (g.B-r.B) (g.D-r.D) (scaleM h)

def optProjection (g r : KernelData) (n : ℕ) :=
  prefactor g r n * ∑ s ∈ (univ : Finset (Fin n)).powerset,
    r.Bo^(n-s.card) * occupied s (g.A-r.A) (g.Bo-r.Bo) (g.Do-r.Do) 1

/-- §§2–5. Independent-label projections after relative return. -/
theorem projections {r : Reader} (rule : Conversion r) (g : KernelData) (h : ℝ) :
    vacProjection g (endpoint r 0) = vacuum g.A g.C ∧
    mechProjection g (endpoint r 0) h = g.darkPort h ∧
    optProjection g (endpoint r 0) = g.bright := by
  rw [(sn_return rule).1]
  refine ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩
  · unfold vacProjection
    rw [local_extraction]
    simp [changed]
  · simp only [mechProjection,prefactor,one_pow,mul_one,sub_zero]
    exact mechanical_labels n _ _ _ _ _
  · simp only [optProjection,prefactor,one_pow,mul_one,one_mul,sub_zero]
    exact congrArg (g.C * ·) (optical_labels n _ _ _)

/-- §§3,5. All three projected sectors at fixed shift, including the two
vacuum ratios and the unrooted optical generating function. -/
theorem replica_limits {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), let g := endpoint r h
      let v := vacProjection g (endpoint r 0)
      let b := optProjection g (endpoint r 0)
      let m := mechProjection g (endpoint r 0) h
      let a := diagonal g.A (g.Bo-1) g.Do
      (¬ ∃ L, Tendsto (weight v) atTop (𝓝 L)) ∧
      Tendsto (weight b) atTop (𝓝 1) ∧ Tendsto (weight m) atTop (𝓝 (ratio h)) ∧
      0 < ratio h ∧ Tendsto (fun n => weight m n / weight b n) atTop (𝓝 (ratio h)) ∧
      0 < ‖g.A‖ / Real.exp 1 ∧
      Tendsto (fun k => weight v (2*k) / weight b (2*k)) atTop (𝓝 (‖g.A‖ / Real.exp 1)) ∧
      Tendsto (fun k => weight v (2*k+1) / weight b (2*k+1)) atTop (𝓝 0) ∧
      (∑' k, a k) ≠ 0 ∧ Tendsto (fun n => b n / g.C) atTop (𝓝 (∑' k, a k)) := by
  obtain ⟨a,_,_,g,u,u0,_,_⟩ := pulse_jets
  have t := (a.2.continuousAt.mul g.2.continuousAt).norm.sqrt.add
    (u.sub (continuousAt_const (y := (1 : ℂ)))).norm
  have z : Real.sqrt ‖pairA 0 * brightD 0‖ + ‖brightB 0 - 1‖ < 1/4 := by
    norm_num [a.1,u0]
  filter_upwards [rule.1,stable_near.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds,
    (t.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds z),
    spectral_endpoints,spectral_ratio] with h ident st hu bound ep lim
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  obtain ⟨v,m,b⟩ := projections rule (endpoint r h) h
  dsimp only
  rw [v,m,b,endpoint,ident _ (terminal_symplectic (spectral_solution st)),terminal_kernel hs]
  obtain ⟨_,nz,l⟩ := bright_series (diagonal (pairA h) (brightB h-1) (brightD h))
    (by simp [diagonal,Nat.centralBinom]) (fun k =>
      (diagonal_bound (pairA h) (brightB h-1) (brightD h) k).trans (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (le_of_lt bound) k))
  obtain ⟨p,tm,tb,q⟩ := lim
  obtain ⟨e,o⟩ := vacuum_ratios (pairA h) _ ep.1 _ tb
  refine ⟨ep.2.2.1,tb,tm,p,q,div_pos (norm_pos_iff.mpr ep.2.1) (Real.exp_pos _),e,o,nz,?_⟩
  apply l.congr'
  filter_upwards with n
  simp [KernelData.bright,spectralData,ep.1]
end P038Cert
