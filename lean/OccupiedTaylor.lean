import PairedLabels

/-! Scope — §5. Independent Taylor factors of the collective occupied
kernel in the physical incident and outgoing labels. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial
variable {n : ℕ}
local notation "P" => MvPolynomial (Fin (n+n)) ℂ

def inputPair (n : ℕ) (A : ℂ) : MvPolynomial (Fin (n+n)) ℂ := C (A/2/n) * inSum n ^ 2
def exchangePair (n : ℕ) (B κ : ℂ) : MvPolynomial (Fin (n+n)) ℂ :=
  C (B*κ/n) * (inSum n * outSum n)
def outputPair (n : ℕ) (D κ : ℂ) : MvPolynomial (Fin (n+n)) ℂ := C (D/2*κ^2/n) * outSum n ^ 2
def collectivePair (n : ℕ) (A B D κ : ℂ) : MvPolynomial (Fin (n+n)) ℂ :=
  inputPair n A + (exchangePair n B κ + outputPair n D κ)

private theorem taylor_term (s : Finset (Fin n)) (A B D κ : ℂ) (j t l : ℕ) :
    (C ((j.factorial : ℂ)⁻¹) * inputPair n A ^ j *
     (C ((t.factorial : ℂ)⁻¹) * exchangePair n B κ ^ t *
      (C ((l.factorial : ℂ)⁻¹) * outputPair n D κ ^ l))).coeff (labels (pairedSlots s)) =
    ((A/2)^j/j.factorial * ((D/2)^l/l.factorial) * (B^t/t.factorial)) *
      (κ^s.card/(n:ℂ)^s.card) * (takeLabels s (2*j+t) * takeLabels s (2*l+t)) := by
  have p :
      C ((j.factorial : ℂ)⁻¹) * inputPair n A ^ j *
        (C ((t.factorial : ℂ)⁻¹) * exchangePair n B κ ^ t *
        (C ((l.factorial : ℂ)⁻¹) * outputPair n D κ ^ l)) =
      C ((A/2/n)^j/j.factorial * ((D/2*κ^2/n)^l/l.factorial) *
        ((B*κ/n)^t/t.factorial)) * (inSum n^(2*j+t) * outSum n^(2*l+t)) := by
    simp only [inputPair, exchangePair, outputPair,mul_pow, ← map_pow, div_eq_mul_inv,
      map_mul,pow_add,pow_mul]
    ring
  rw [p,coeff_C_mul,paired_powers]
  by_cases h : takeLabels s (2*j+t) * takeLabels s (2*l+t) = 0
  · rw [h,mul_zero,mul_zero]
  obtain ⟨he,hk⟩ := balanced s j t l h
  have e₁ : t+2*l = s.card := by omega
  have e₂ : j+t+l = s.card := by omega
  congr 1
  nth_rw 1 [← e₁, ← e₂]
  simp only [pow_add,pow_mul,mul_pow,div_eq_mul_inv, mul_inv_rev]
  ring

private theorem contract_raw (s : Finset (Fin n)) (A B D κ : ℂ) (r : ℕ)
    (hr : s.card ≤ r) :
    (∑ j ∈ range (r+1), ∑ t ∈ range (r+1), ∑ l ∈ range (r+1),
      ((A/2)^j/j.factorial * ((D/2)^l/l.factorial) * (B^t/t.factorial)) *
      (κ^s.card/(n:ℂ)^s.card) * (takeLabels s (2*j+t) * takeLabels s (2*l+t))) =
      contract s A B D κ := by
  classical
  let f := fun j t l : ℕ =>
    ((A/2)^j/j.factorial * ((D/2)^l/l.factorial) * (B^t/t.factorial)) *
      (κ^s.card/(n:ℂ)^s.card) * (takeLabels s (2*j+t) * takeLabels s (2*l+t))
  have bounds (j t l : ℕ) (h : f j t l ≠ 0) :
      2*j ≤ s.card ∧ t ≤ s.card ∧ l ≤ s.card := by
    have hb := balanced s j t l (right_ne_zero_of_mul h)
    omega
  let J := (range (r+1)).filter fun j => 2*j ≤ s.card
  let E := (range (s.card+1)).filter fun i => 2*(i/2)=i
  have shrink (j : ℕ) :
      (∑ t ∈ range (r+1), ∑ l ∈ range (r+1), f j t l) =
        ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1), f j t l := by
    symm
    rw [sum_subset (range_mono (by omega) : range (s.card+1) ⊆ range (r+1))]
    · apply sum_congr rfl
      intro t _
      apply sum_subset (range_mono (by omega))
      intro l _ hl
      by_contra hz
      exact hl (mem_range.mpr (by have := (bounds j t l hz).2.2; omega))
    · intro t _ ht
      apply sum_eq_zero
      intro l _
      by_contra hz
      exact ht (mem_range.mpr (by have := (bounds j t l hz).2.1; omega))
  change (∑ j ∈ range (r+1), ∑ t ∈ range (r+1), ∑ l ∈ range (r+1), f j t l) = _
  simp_rw [shrink]
  have restrictJ :
      (∑ j ∈ J, ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1), f j t l) =
      ∑ j ∈ range (r+1), ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1), f j t l := by
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    apply sum_eq_zero
    intro t _
    apply sum_eq_zero
    intro l _
    by_contra hz
    exact hn (mem_filter.mpr ⟨hj,(bounds j t l hz).1⟩)
  rw [← restrictJ,contract,← sum_filter]
  change (∑ j ∈ J, ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1), f j t l) =
    ∑ i ∈ E, ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1), f (i/2) t l
  apply sum_bij (fun j _ => 2*j)
  · intro j hj
    have h := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro a _ b _ h
    omega
  · intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    have hi := mem_range.mp hm
    exact ⟨i/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩
  · intro j _
    rw [show 2*j/2=j by omega]

private theorem triple (u v w : P) (r : ℕ) (d : Fin (n+n) →₀ ℕ) :
    (truncExp u r * (truncExp v r * truncExp w r)).coeff d =
    ∑ j ∈ range (r+1), ∑ t ∈ range (r+1), ∑ l ∈ range (r+1),
      (C ((j.factorial:ℂ)⁻¹) * u^j * (C ((t.factorial:ℂ)⁻¹) * v^t *
        (C ((l.factorial:ℂ)⁻¹) * w^l))).coeff d := by
  unfold truncExp
  rw [sum_mul,coeff_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul,mul_sum,coeff_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_sum,mul_sum,coeff_sum]

set_option maxHeartbeats 100000 in
/-- §5. From actual squarefree Gaussian coefficient extraction to the
independent Taylor contraction. All three Taylor indices are summed before
balancing, which fixes the mechanical width power at the remaining size. -/
theorem collective_taylor (s : Finset (Fin n)) (A B D κ c : ℂ) (r : ℕ)
    (hr : (pairedSlots s).card ≤ r) :
    (C c * truncExp (collectivePair n A B D κ) r).coeff (labels (pairedSlots s)) =
      c * contract s A B D κ := by
  let l := (pairedSlots s).toList
  have hl : l.length ≤ r := by simpa [l] using hr
  have z (u : P) (f : constantCoeff u = 0) : eval 0 u = 0 := by rwa [eval_zero]
  have i := z (inputPair n A) (by simp [inputPair,inSum,collective])
  have b := z (exchangePair n B κ) (by simp [exchangePair,inSum,outSum,collective])
  have d := z (outputPair n D κ) (by simp [outputPair,outSum,collective])
  have bd : eval 0 (exchangePair n B κ + outputPair n D κ) = 0 := by
    rw [map_add,b,d,add_zero]
  have e₁ := split_taylor _ _ i bd l (nodup_toList _) (C c) r r r hl hl hl
  have e₂ := split_taylor _ _ b d l (nodup_toList _)
      (C c * truncExp (inputPair n A) r) r r r hl hl hl
  simp only [l,toList_toFinset] at e₁ e₂
  rw [collectivePair,e₁,← mul_assoc,e₂,mul_assoc,coeff_C_mul]
  apply congrArg (c * ·)
  rw [triple]
  simp_rw [taylor_term]
  refine contract_raw s A B D κ r ?_
  have h : s.card ≤ (pairedSlots s).card := by
    unfold pairedSlots
    exact (card_map (f := inSlot) (s := s)).symm.le.trans (card_le_card subset_union_left)
  omega
end P038Cert

