import Bridge
import MixedDerivative

/-! Scope — Sections 5 and 6. Independent input and output coefficient
functionals, with matched identity factors indexed by subsets. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Finset MvPolynomial
namespace P038Cert

def takeLabels {N : ℕ} (s : Finset (Fin N)) (i : ℕ) :=
  (collective N ^ i).coeff (labels s)

/-- Section 5. A term with j incident pairs, t exchanges and l outgoing
pairs cannot contribute unless both degrees match the unmatched labels. -/
theorem balanced {N : ℕ} (s : Finset (Fin N)) (j t l : ℕ)
    (h : takeLabels s (2*j+t)*takeLabels s (2*l+t) ≠ 0) :
    j = l ∧ 2*j+t = s.card := by
  simp only [takeLabels,collective_coeff] at h
  split at h <;> split at h <;> first | omega | simp at h

def occupied {N : ℕ} (s : Finset (Fin N)) (A B D κ : ℂ) :=
  ∑ i ∈ range (s.card+1), if 2*(i/2)=i then
    ((A/2)^(i/2)/(i/2).factorial * ((D/2)^(i/2)/(i/2).factorial) *
    (B^(s.card-i)/(s.card-i).factorial)) *
    (κ^s.card/(N:ℂ)^s.card) * takeLabels s s.card * takeLabels s s.card else 0

/-- Section 5. Extraction from the three exponential Taylor factors. -/
theorem occupied_formula {N : ℕ} (s : Finset (Fin N)) (A B D κ : ℂ) :
    occupied s A B D κ = κ^s.card*s.card.factorial/(N:ℂ)^s.card*diagonal A B D s.card := by
  unfold occupied diagonal takeLabels
  rw [mul_sum,collective_coeff,ite_eq_left rfl]
  apply sum_congr rfl
  intro i hi
  split
  · next he =>
    have f (n : ℕ) : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h (n k : ℕ) (hk : k ≤ n) :
        (n.choose k:ℂ) = n.factorial / ((k.factorial:ℂ)*(n-k).factorial) := by
      rw [eq_div_iff (mul_ne_zero (f _) (f _)),← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    rw [Nat.centralBinom,h _ _ (by omega),he,show i-i/2=i/2 by omega,
        h s.card i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_pow,div_pow,div_pow,
        show (4:ℂ)^(i/2) = 2^(i/2)*2^(i/2) by rw [← mul_pow]; norm_num]
    field_simp [f]

  · ring

/-- Section 5. Independent mechanical output labels and their scale. -/
theorem mechanical_labels (N : ℕ) (A B D κ c : ℂ) :
    c*occupied (univ : Finset (Fin N)) A B D κ =
      c*κ^N*N.factorial/(N:ℂ)^N*diagonal A B D N := by
  rw [occupied_formula,card_univ,Fintype.card_fin]
  ring

def matched (N : ℕ) (A B D : ℂ) :=
  ∑ s ∈ (univ : Finset (Fin N)).powerset, occupied s A B D 1

/-- Section 5. The complement of s takes the matched xᵢ yᵢ term from
each local identity exponential. Each unmatched subset contributes once. -/
theorem optical_labels (N : ℕ) (A B D : ℂ) :
    matched N A B D = brightCorrection (diagonal A B D) N := by
  unfold matched brightCorrection
  rw [powerset_card_disjiUnion]
  erw [sum_disjiUnion]
  rw [card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro k _
  rw [sum_congr (s₂ := powersetCard k (univ : Finset (Fin N))) (g := fun _ =>
    (k.factorial:ℂ)/(N:ℂ)^k*diagonal A B D k) rfl (by
      intro s hs
      rw [occupied_formula,(mem_powersetCard.mp hs).2,one_pow,one_mul])]
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring

def squares (N : ℕ) := ∑ i : Fin N, (X i : MvPolynomial (Fin N) ℂ)^2

private theorem localZero {N : ℕ} (p : MvPolynomial (Fin N) ℂ) :
    (p*squares N).coeff (labels univ) = 0 := by
  rw [squares,mul_sum,coeff_sum]
  apply sum_eq_zero
  intro i _
  have e : labels (univ : Finset (Fin N)) = labels (univ.erase i)+Finsupp.single i 1 :=
    (sum_erase_add univ (fun j => Finsupp.single j 1) (mem_univ i)).symm
  rw [sq,← mul_assoc,e,coeff_mul_X,coeff_mul_X']
  have h : i ∉ (labels (univ.erase i)).support := by
    rw [Finsupp.mem_support_iff,labels,Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  simp [h]

/-- Section 6. Arbitrary truncation of the relative local exponential
gives precisely the perturbed amplitude used in changed_limit. -/
theorem local_extraction (N r : ℕ) (A a c R : ℂ) :
    (∑ j ∈ range (r+1), C (R^(N-1)*(a/2)^j/j.factorial) *
      gaussian N N (A-a) c * squares N^j).coeff (labels univ) = changed A a c R N := by
  rw [coeff_sum,sum_eq_single 0]
  · rw [pow_zero (squares N),mul_one,coeff_C_mul]
    simp [changed,vacuum]
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ (squares N),← mul_assoc,localZero]
  · simp
/-- §6. The actual perturbed vacuum derivative drops the local squares,
leaving the collective coefficient and both vacuum prefactors. -/
theorem analytic_changed (N : ℕ) (A a c R : ℂ) :
    mixed (univ : Finset (Fin N)).toList
      (fun x => (c * R^(N-1)) * Complex.exp
        (a/2 * (∑ i, x i^2) + (A-a)/(2*N) * (∑ i, x i)^2)) =
      changed A a c R N := by
  let q := C ((A-a)/(2*N)) * collective N ^ 2
  let v := C (a/2) * squares N
  have vanish (k : ℕ) : ∃ p : MvPolynomial (Fin N) ℂ,
      (q+v)^k = q^k + p*squares N := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨q^k * C (a/2) + p*(q+v), ?_⟩
      rw [pow_succ (q+v), hp, pow_succ q]
      unfold v
      ring
  let l := (univ : Finset (Fin N)).toList
  let b : MvPolynomial (Fin N) ℂ := C (c * R^(N-1))
  have eq : (b * truncExp (q+v) N).coeff (labels univ) =
      (b * truncExp q N).coeff (labels univ) := by
    simp only [truncExp,mul_sum,coeff_sum]
    apply sum_congr rfl
    intro k _
    obtain ⟨p,hp⟩ := vanish k
    rw [hp,mul_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      show b * (C ((k.factorial:ℂ)⁻¹) * (p * squares N)) =
        (b * C ((k.factorial:ℂ)⁻¹) * p) * squares N by ring,
      localZero,add_zero]
  have ev (x : Fin N → ℂ) : eval x (q+v) =
      a/2 * (∑ i, x i^2) + (A-a)/(2*N) * (∑ i, x i)^2 := by
    simp [q,v,collective,squares,add_comm]
  have ez : eval 0 (q+v) = 0 := by rw [ev]; simp
  have e := analytic_slots (q+v) ez l (nodup_toList _) b N (by simp [l])
  simp only [l, b,eval_C,ev,toList_toFinset] at e
  rw [e,eq]
  have f := analytic_slots q (by simp [q, collective]) l (nodup_toList _) b N (by simp [l])
  simp only [l,b,eval_C,toList_toFinset] at f
  rw [← f]
  have h (x : Fin N → ℂ) : eval x q = (A-a)/(2*N) * (∑ i, x i)^2 := by
    simp [q,collective]
  simp only [h,analytic_vacuum]
  rw [changed, vacuum, vacuum, gaussian, gaussian, ← coeff_C_mul]
  apply congrArg (fun p : MvPolynomial (Fin N) ℂ => p.coeff (labels univ))
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc,← map_mul]
  congr 1
  ring
end P038Cert
