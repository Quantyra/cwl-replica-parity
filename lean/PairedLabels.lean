import Assembly
import Mathlib.Algebra.MvPolynomial.Rename

/-! Scope — §5. Coefficients on independently indexed incident and
outgoing labels, and extraction of matched local identity factors. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial

variable {n : ℕ}
local notation "P" => MvPolynomial (Fin (n+n)) ℂ

def inSlot : Fin n ↪ Fin (n+n) := ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩
def outSlot : Fin n ↪ Fin (n+n) := ⟨Fin.natAdd n, Fin.natAdd_injective n n⟩

private theorem slot_ne (i j : Fin n) : inSlot i ≠ outSlot j := by
  intro e
  have h := congrArg Fin.val e
  change i.val = n+j.val at h
  omega

def pairedSlots (s : Finset (Fin n)) := s.map inSlot ∪ s.map outSlot

private theorem slots_disjoint (s t : Finset (Fin n)) :
    Disjoint (s.map inSlot) (t.map outSlot) := by
  rw [Finset.disjoint_left]
  intro k hk hl
  obtain ⟨i,_,rfl⟩ := mem_map.mp hk
  obtain ⟨j,_,hj⟩ := mem_map.mp hl
  exact slot_ne i j hj.symm

/-- §5. The occupied endpoint at size n differentiates in all 2n slots. -/
theorem paired_univ : pairedSlots (univ : Finset (Fin n)) = univ := by
  apply eq_univ_of_card
  rw [pairedSlots,card_union_of_disjoint (slots_disjoint _ _),card_map,card_map,
    card_univ,Fintype.card_fin,Fintype.card_fin]

private theorem mapLabels (f : Fin n ↪ Fin (n+n)) (s : Finset (Fin n)) :
    (labels s).mapDomain f = labels (s.map f) := by
  unfold labels
  change Finsupp.mapDomain.addMonoidHom f (∑ i ∈ s, Finsupp.single i 1) = _
  rw [map_sum, sum_map]
  exact sum_congr rfl (fun _ _ => Finsupp.mapDomain_single)

private theorem pairedLabels (s : Finset (Fin n)) :
    labels (pairedSlots s) = (labels s).mapDomain inSlot + (labels s).mapDomain outSlot := by
  rw [mapLabels,mapLabels]
  exact sum_union (slots_disjoint _ _)

def inSum (n : ℕ) : MvPolynomial (Fin (n+n)) ℂ := rename inSlot (collective n)
def outSum (n : ℕ) : MvPolynomial (Fin (n+n)) ℂ := rename outSlot (collective n)
def localPair (i : Fin n) : P := X (inSlot i) * X (outSlot i)

private theorem coeff_sep (p q : MvPolynomial (Fin n) ℂ) (s : Finset (Fin n)) :
    (rename inSlot p * rename outSlot q).coeff (labels (pairedSlots s)) =
      p.coeff (labels s) * q.coeff (labels s) := by
  classical
  let d := (labels s).mapDomain inSlot
  let e := (labels s).mapDomain outSlot
  have z₁ (u : Fin n →₀ ℕ) (j : Fin n) : u.mapDomain inSlot (outSlot j) = 0 :=
    Finsupp.mapDomain_of_notMem_range u _ (fun ⟨i,hi⟩ => slot_ne i j hi)
  have z₂ (u : Fin n →₀ ℕ) (j : Fin n) : u.mapDomain outSlot (inSlot j) = 0 :=
    Finsupp.mapDomain_of_notMem_range u _ (fun ⟨i,hi⟩ => slot_ne j i hi.symm)
  rw [pairedLabels,coeff_mul,sum_eq_single (d,e)]
  · rw [coeff_rename_mapDomain _ inSlot.injective,coeff_rename_mapDomain _ outSlot.injective]
  · intro w hw hn
    by_contra h
    obtain ⟨u,hu,_⟩ := coeff_rename_ne_zero _ _ _ (left_ne_zero_of_mul h)
    obtain ⟨v,hv,_⟩ := coeff_rename_ne_zero _ _ _ (right_ne_zero_of_mul h)
    have eq := mem_antidiagonal.mp hw
    rw [← hu,← hv] at eq
    have eu : u = labels s := by
      ext i
      have ei := congrArg (fun a : Fin (n+n) →₀ ℕ => a (inSlot i)) eq
      simpa [d,e,z₂,Finsupp.mapDomain_apply_of_injective inSlot.injective] using ei
    have ev : v = labels s := by
      ext i
      have ei := congrArg (fun a : Fin (n+n) →₀ ℕ => a (outSlot i)) eq
      simpa [d,e,z₁,Finsupp.mapDomain_apply_of_injective outSlot.injective] using ei
    exact hn (Prod.ext (by rw [← hu,eu]) (by rw [← hv,ev]))
  · intro h
    exact (h (mem_antidiagonal.mpr rfl)).elim

/-- §5. Each Taylor monomial separates into an incident and an outgoing
collective power, with both label degrees recorded by their coefficients. -/
theorem paired_powers (s : Finset (Fin n)) (j k : ℕ) :
    (inSum n ^ j * outSum n ^ k).coeff (labels (pairedSlots s)) =
      takeLabels s j * takeLabels s k := by
  simpa [inSum,outSum,takeLabels,map_pow] using coeff_sep (collective n^j) (collective n^k) s

private theorem pair_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    labels (pairedSlots (insert i s)) =
      labels (pairedSlots s) + (Finsupp.single (inSlot i) 1 + Finsupp.single (outSlot i) 1) := by
  rw [pairedLabels, pairedLabels]
  simp only [labels, sum_insert hi, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single]
  ac_rfl

private theorem squarefree_at (s : Finset (Fin n)) (i : Fin (n+n)) :
    labels (pairedSlots s) i ≤ 1 := by
  classical
  by_cases h : i ∈ pairedSlots s <;>
    simp [labels,Finsupp.finsetSum_apply,Finsupp.single_apply,h]

/-- §5. A squared local match cannot survive any squarefree extraction. -/
theorem local_pair_square_zero (p : P) (s : Finset (Fin n)) (i : Fin n) :
    (p * localPair i ^ 2).coeff (labels (pairedSlots s)) = 0 := by
  rw [localPair, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    coeff_mul_monomial']
  rw [ite_eq_right]
  intro h
  have e := h (inSlot i)
  simp [slot_ne i i] at e
  have := squarefree_at s (inSlot i)
  omega

private theorem prodLocal (s : Finset (Fin n)) :
    (∏ i ∈ s, localPair i) = monomial (labels (pairedSlots s)) (1 : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pairedSlots, labels]
  | insert i s hi ih =>
    rw [prod_insert hi, ih, localPair, X, X, monomial_mul_monomial, monomial_mul_monomial,
      pair_insert hi]
    simp [add_comm]

/-- §5. Matched optical identity factors remove exactly one incident and
one outgoing label of the same replica. The remaining subset is extracted
from the collective polynomial. -/
theorem matched_product (s : Finset (Fin n)) (p : P) :
    (p * ∏ i ∈ s, (1+localPair i)).coeff (labels (pairedSlots s)) =
      ∑ t ∈ s.powerset, p.coeff (labels (pairedSlots t)) := by
  classical
  rw [show (∏ i ∈ s, (1+localPair i)) = ∑ t ∈ s.powerset, ∏ i ∈ t, localPair i by
    exact Finset.prod_one_add s]
  rw [mul_sum, coeff_sum]
  have sdiff_sdiff_cancel_left {t : Finset (Fin n)} (ht : t ⊆ s) : s \ (s \ t) = t := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun ⟨a,b⟩ => Classical.byContradiction fun c => b ⟨a,c⟩, fun a => ⟨ht a,fun b => b.2 a⟩⟩
  apply Finset.sum_bij (fun t _ => s \ t)
  · intro t _
    exact mem_powerset.mpr sdiff_subset
  · intro t ht u hu h
    rw [← sdiff_sdiff_cancel_left (mem_powerset.mp ht), ← sdiff_sdiff_cancel_left (mem_powerset.mp hu), h]
  · intro t ht
    exact ⟨s \ t, mem_powerset.mpr sdiff_subset, sdiff_sdiff_cancel_left (mem_powerset.mp ht)⟩
  · intro t ht
    have h : labels (pairedSlots s) =
        labels (pairedSlots (s \ t)) + labels (pairedSlots t) := by
      rw [pairedLabels,pairedLabels,pairedLabels]
      have e : labels s = labels (s \ t) + labels t :=
        (sum_sdiff (mem_powerset.mp ht)).symm
      rw [e,Finsupp.mapDomain_add,Finsupp.mapDomain_add]
      ac_rfl
    rw [prodLocal,h,coeff_mul_monomial,mul_one]
end P038Cert

