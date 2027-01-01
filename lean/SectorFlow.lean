import Hamilton

/-! Scope — §2. Direct solution of the coupled replica equations.
The uniform coordinate is represented by its per-line contribution. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Finset
namespace P038Cert

def average {n : ℕ} (x : Fin n → ℝ) := (∑ i, x i) / n

def centerPoint {n : ℕ} (x : Fin n → PhasePoint) : PhasePoint :=
  (average fun i => (x i).1, average fun i => (x i).2.1,
   average fun i => (x i).2.2.1, average fun i => (x i).2.2.2)

def ensemble {n : ℕ} (h : ℝ) (x : Fin n → PhasePoint) (t : ℝ) (i : Fin n) :=
  spectralFlow h t (centerPoint x) + spectralFlow 0 t (x i - centerPoint x)

private theorem residual {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, (x i - average x) = 0 := by
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [sum_sub_distrib,average,← mul_div_assoc,mul_div_cancel_left₀ _ h]

private theorem mirrorMean {n : ℕ} (hn : 0 < n) (x : Fin n → PhasePoint) (h t : ℝ) :
    average (fun i => (ensemble h x t i).2.1) = (spectralFlow h t (centerPoint x)).2.1 := by
  have z : ∑ i, (spectralFlow 0 t (x i - centerPoint x)).2.1 = 0 := by
    simp only [spectralFlow,row,component,rotQ,Prod.fst_sub,Prod.snd_sub,centerPoint,
      sum_add_distrib,← mul_sum,residual hn,mul_zero,add_zero]
  have ne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [average]
  simp only [ensemble,Prod.snd_add,Prod.fst_add,sum_add_distrib,z,add_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ ne]

def replicaMotion {n : ℕ} (h : ℝ) (u : ℝ → Fin n → PhasePoint) (t : ℝ) (i : Fin n) :=
  let y := u t i
  HasDerivAt (fun s => (u s i).1) y.2.2.1 t ∧
  HasDerivAt (fun s => (u s i).2.1) y.2.2.2 t ∧
  HasDerivAt (fun s => (u s i).2.2.1) (-(y.1+d*y.2.1)) t ∧
  HasDerivAt (fun s => (u s i).2.2.2)
    (-(d*y.1+y.2.1-2*h*average (fun j => (u t j).2.1))) t

/-- §2. All replica trajectories with arbitrary initial data, including the
terminal decomposition into collective propagation and relative identity. -/
theorem ensemble_solution {n : ℕ} (hn : 0 < n) (x : Fin n → PhasePoint)
    {h : ℝ} (hh : Stable h) :
    ensemble h x 0 = x ∧
    (∀ t ∈ Set.Icc 0 pulseT, ∀ i, replicaMotion h (ensemble h x) t i) ∧
    ∀ i, ensemble h x pulseT i =
      spectralFlow h pulseT (centerPoint x) + (x i - centerPoint x) := by
  have h0 : Stable 0 := by
    simp [Stable,radius,Real.sqrt_sq (show 0 ≤ d by norm_num [d])]
    norm_num [d]
  have a := spectral_solution hh
  have b := spectral_solution h0
  refine ⟨?_,?_,?_⟩
  · funext i
    simp [ensemble,a.1,b.1]
  · intro t ht i
    obtain ⟨p,q,r,s⟩ := a.2 (centerPoint x) t ht
    obtain ⟨u,v,w,z⟩ := b.2 (x i - centerPoint x) t ht
    unfold replicaMotion
    dsimp only
    rw [mirrorMean hn]
    refine ⟨p.add u,q.add v,?_,?_⟩
    · convert r.add w using 1 <;> try rfl
      simp only [ensemble,Prod.fst_add,Prod.snd_add]
      ring
    · convert s.add z using 1 <;> try rfl
      simp only [ensemble,Prod.fst_add,Prod.snd_add]
      ring
  · intro i
    rw [ensemble,relative_return]
    rfl
end P038Cert