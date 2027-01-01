import OccupiedTaylor

/-! Scope — §§2,5. Actual occupied-kernel derivatives, their independent
Taylor factors, and the matched optical identities in physical line labels. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial Filter Topology
variable {n : ℕ}
local notation "P" => MvPolynomial (Fin (n+n)) ℂ

private theorem evCollective (A B D κ : ℂ) (z : Fin (n+n) → ℂ) :
    eval z (collectivePair n A B D κ) =
      pairExponent A B D κ (z ∘ inSlot) (z ∘ outSlot) := by
  simp [collectivePair,inputPair,exchangePair,outputPair,inSum,outSum,
    collective,pairExponent,uniform]
  ring

private theorem evLocal (z : Fin (n+n) → ℂ) (s : Finset (Fin n)) :
    eval z (∑ i ∈ s, localPair i) = ∑ i ∈ s, z (inSlot i) * z (outSlot i) := by
  simp [localPair]

private theorem localTrunc (p : P) (s : Finset (Fin n)) (i : Fin n) (r : ℕ) (hr : 0 < r) :
    (p * truncExp (localPair i) r).coeff (labels (pairedSlots s)) =
      (p * (1+localPair i)).coeff (labels (pairedSlots s)) := by
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  rw [truncExp,sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,map_one,pow_zero,mul_one,
    mul_add,mul_sum,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_sum]
  rw [sum_eq_single 0]
  · simp [add_comm]
  · intro j _ hj
    have e : j+1 = (j-1)+2 := by omega
    rw [e,pow_add,← mul_assoc,← mul_assoc,local_pair_square_zero]
  · simp

private theorem localFactors (p : P) (s t : Finset (Fin n)) (r : ℕ)
    (hr : (pairedSlots s).card ≤ r) (hp : 0 < r) :
    (p * truncExp (∑ i ∈ t, localPair i) r).coeff (labels (pairedSlots s)) =
      (p * ∏ i ∈ t, (1+localPair i)).coeff (labels (pairedSlots s)) := by
  classical
  induction t using Finset.induction generalizing p with
  | empty =>
    simp only [sum_empty,prod_empty,mul_one]
    have e : truncExp (0 : P) r = 1 := by
      rw [truncExp,sum_eq_single 0]
      · simp
      · intro j _ hj
        rw [zero_pow hj,mul_zero]
      · simp
    rw [e,mul_one]
  | insert i t hi ih =>
    rw [sum_insert hi,prod_insert hi,add_comm (localPair i)]
    have h : eval 0 (∑ j ∈ t, localPair j) = 0 := by rw [evLocal]; simp
    have d : eval 0 (localPair i) = 0 := by simp [localPair]
    let l := (pairedSlots s).toList
    have hl : l.length ≤ r := by simpa [l] using hr
    have e := split_taylor _ _ h d l (nodup_toList _) p r r r hl hl hl
    simp only [l,toList_toFinset] at e
    rw [e,← mul_assoc,localTrunc _ _ _ _ hp]
    rw [mul_right_comm,ih,mul_assoc]

/-- §5. Full mechanical extraction, including the physical outgoing
width factor raised to the number of replicas. -/
theorem mechanical_derivative (A B D κ c : ℂ) :
    mixed (univ : Finset (Fin (n+n))).toList
      (fun z => c * Complex.exp (pairExponent A B D κ (z ∘ inSlot) (z ∘ outSlot))) =
      c * contract (univ : Finset (Fin n)) A B D κ := by
  have e := analytic_slots (collectivePair n A B D κ)
    (by rw [evCollective]; simp [pairExponent,uniform]) univ.toList (nodup_toList _)
    (C c) (n+n) (by simp)
  simp only [eval_C,evCollective,toList_toFinset] at e
  rw [e,← paired_univ]
  apply collective_taylor
  simp [paired_univ]

/-- §5. Full optical extraction. Matched identity terms arise from the local
exponential, leaving precisely one collective contraction for each subset. -/
theorem optical_derivative (hn : 0 < n) (A B D c : ℂ) :
    mixed (univ : Finset (Fin (n+n))).toList
      (fun z => c * Complex.exp ((∑ i, z (inSlot i) * z (outSlot i)) +
        pairExponent A B D 1 (z ∘ inSlot) (z ∘ outSlot))) =
      c * ∑ s ∈ (univ : Finset (Fin n)).powerset, contract s A B D 1 := by
  let q := collectivePair n A B D 1
  let p := ∑ i : Fin n, localPair i
  let l := (univ : Finset (Fin (n+n))).toList
  have hq : eval 0 q = 0 := by rw [show q = _ from rfl,evCollective]; simp [pairExponent,uniform]
  have hp : eval 0 p = 0 := by change eval 0 (∑ i ∈ univ, localPair i) = _; rw [evLocal]; simp
  have h : eval 0 (p+q) = 0 := by rw [map_add,hp,hq,zero_add]
  have hl : l.length ≤ n+n := by simp [l]
  have e := analytic_slots (p+q) h l (nodup_toList _) (C c) (n+n) hl
  have f := split_taylor p q hp hq l (nodup_toList _) (C c) (n+n) (n+n) (n+n) hl hl hl
  simp only [l,p,q,eval_C,map_add,evCollective,evLocal,toList_toFinset] at e
  simp only [l,toList_toFinset] at f
  rw [e,f,← mul_assoc,mul_right_comm,← paired_univ]
  change ((C c * truncExp q (n+n)) * truncExp (∑ i ∈ univ, localPair i) (n+n)).coeff _ = _
  rw [localFactors _ _ _ _ (by simp [paired_univ]) (by omega),matched_product,mul_sum]
  apply sum_congr rfl
  intro s _
  exact collective_taylor s _ _ _ _ _ _ (by simpa using card_le_univ (pairedSlots s))

/-- §5. The normalized collective kernel times all relative kernels,
evaluated on independent incoming and outgoing physical line labels. -/
def occupiedKernel {n : ℕ} (R : LabelFrame n) (g z : KernelData) (κ : ℂ)
    (x : Fin (n+n) → ℂ) :=
  let a := x ∘ inSlot
  let b := x ∘ outSlot
  modeKernel g.C g.A g.B g.D (normalizedLabel a) (κ*normalizedLabel b) *
    ∏ j, modeKernel z.C z.A z.B z.D (R.row a j) (R.row b j)

def opticalData (g : KernelData) : KernelData := ⟨g.A,g.Bo,g.Do,g.Bo,g.Do,g.C⟩

/-- §§2,5. Both assembled tensor-kernel derivatives equal their endpoint
sectors at every positive replica size. -/
theorem assembled_occupied_derivatives {r : Reader} (rule : Conversion r)
    (h : ℝ) {n : ℕ} (hn : 0 < n) (R : LabelFrame n) :
    let g := endpoint r h
    let z := endpoint r 0
    mixed univ.toList (occupiedKernel R g z (scaleM h)) = mechanicalSector r h n ∧
    mixed univ.toList (occupiedKernel R (opticalData g) (opticalData z) 1) = opticalSector r h n := by
  dsimp only
  have m : occupiedKernel R (endpoint r h) (endpoint r 0) (scaleM h) =
      fun x => prefactor (endpoint r h) (endpoint r 0) n * Complex.exp
        (pairExponent (endpoint r h).A (endpoint r h).B (endpoint r h).D
          (scaleM h) (x ∘ inSlot) (x ∘ outSlot)) := by
    funext x
    unfold occupiedKernel
    rw [tensor_kernel,(assembled_exponents rule _ _ h).2]
    rfl
  have b : occupiedKernel R (opticalData (endpoint r h)) (opticalData (endpoint r 0)) 1 =
      fun x => prefactor (endpoint r h) (endpoint r 0) n * Complex.exp
        ((∑ i, x (inSlot i) * x (outSlot i)) +
          pairExponent (endpoint r h).A ((endpoint r h).Bo-1) (endpoint r h).Do 1
            (x ∘ inSlot) (x ∘ outSlot)) := by
    funext x
    unfold occupiedKernel
    rw [tensor_kernel]
    simp only [opticalData]
    rw [(assembled_exponents rule _ _ h).1]
    rfl
  rw [m,b,mechanical_derivative,optical_derivative hn]
  exact ⟨rfl,rfl⟩
end P038Cert

