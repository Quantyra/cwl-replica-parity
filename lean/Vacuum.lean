import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scope - P038 — Independent-label vacuum coefficients

Sections 2–3. Finite Gaussian Taylor coefficients and the elementary
factorial estimate. This module takes the Gaussian kernel as input. EndpointBridge.gaussianOf
transcribes [5] with [1]'s boundary rule, fixing the vacuum phase by
C = |Δ|^(-1/2). Replica and Assembly specialize these coefficients.

-/

noncomputable section

open Finset MvPolynomial

namespace P038Cert

/-- Section 3, square-free exponent for a set of incident labels. -/
def labels {N : ℕ} (s : Finset (Fin N)) : Fin N →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

/-- Section 2, unnormalized collective optical coordinate. -/
def collective (N : ℕ) : MvPolynomial (Fin N) ℂ :=
  ∑ i : Fin N, MvPolynomial.X i

/-- Section 3, finite Gaussian expansion through Taylor index `r`. -/
def gaussian (N r : ℕ) (A c : ℂ) : MvPolynomial (Fin N) ℂ :=
  ∑ j ∈ range (r + 1),
    MvPolynomial.C (c * (A / (2 * (N : ℂ))) ^ j / (j.factorial : ℂ)) *
      collective N ^ (2 * j)

/-- Section 3, vacuum amplitude from independent-label coefficient extraction. -/
def vacuum (A c : ℂ) (N : ℕ) : ℂ :=
  (gaussian N N A c).coeff (labels (univ : Finset (Fin N)))

/-- Section 1, rooted squared modulus with real exponent. -/
def weight (K : ℕ → ℂ) (N : ℕ) : ℝ :=
  ‖K N‖ ^ ((2 : ℝ) / (N : ℝ))

private theorem labels_apply {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    labels s i = if i ∈ s then 1 else 0 := by
  unfold labels
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem labels_erase {N : ℕ} (s : Finset (Fin N)) (i : Fin N)
    (hi : i ∈ s) :
    labels s = labels (s.erase i) + Finsupp.single i 1 := by
  unfold labels
  exact (Finset.sum_erase_add s (fun j => Finsupp.single j 1) hi).symm

private theorem labels_ne_zero {N : ℕ} (s : Finset (Fin N))
    (hs : s.Nonempty) : labels s ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  intro h
  have he := DFunLike.congr_fun h i
  rw [labels_apply, ite_eq_left hi, Finsupp.zero_apply] at he
  exact Nat.one_ne_zero he

private theorem collective_mul_coeff {N : ℕ} (k : ℕ)
    (s : Finset (Fin N)) (i : Fin N)
    (ih : ∀ t : Finset (Fin N),
      (collective N ^ k).coeff (labels t) =
        if k = t.card then (k.factorial : ℂ) else 0) :
    (collective N ^ k * MvPolynomial.X i).coeff (labels s) =
      if i ∈ s then
        (if k + 1 = s.card then (k.factorial : ℂ) else 0)
      else 0 := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, labels_erase s i hi, MvPolynomial.coeff_mul_X,
      ih, Finset.card_erase_of_mem hi]
    have hp : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    have he : k = s.card - 1 ↔ k + 1 = s.card := by
      omega
    simp only [he]
  · rw [ite_eq_right hi, MvPolynomial.coeff_mul_X']
    have hnot : i ∉ (labels s).support := by
      rw [Finsupp.mem_support_iff, labels_apply, ite_eq_right hi]
      exact not_not.mpr rfl
    rw [ite_eq_right hnot]

/-- Section 3, coefficient of any square-free monomial in a power of the
sum of all incident labels, at every degree. -/
theorem collective_coeff {N : ℕ} (k : ℕ) (s : Finset (Fin N)) :
    (collective N ^ k).coeff (labels s) =
      if k = s.card then (k.factorial : ℂ) else 0 := by
  induction k generalizing s with
  | zero =>
      rw [pow_zero, MvPolynomial.coeff_one]
      by_cases hs : s = ∅
      · subst s
        simp [labels]
      · have hs' := Finset.nonempty_iff_ne_empty.mpr hs
        have hn := labels_ne_zero s hs'
        have hc := Finset.card_ne_zero.mpr hs'
        rw [ite_eq_right (Ne.symm hn), ite_eq_right (Ne.symm hc)]
  | succ k ih =>
      rw [pow_succ]
      change (collective N ^ k *
          (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℂ))).coeff (labels s) = _
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      have hsum :
          (∑ i : Fin N, (collective N ^ k * MvPolynomial.X i).coeff (labels s)) =
          ∑ i : Fin N, if i ∈ s then
            (if k + 1 = s.card then (k.factorial : ℂ) else 0)
            else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact collective_mul_coeff k s i ih
      rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      by_cases h : k + 1 = s.card
      · rw [ite_eq_left h, ite_eq_left h, ← h, Nat.factorial_succ, Nat.cast_mul]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Section 3, the coefficient of the product of all `N` labels is `N!`. -/
theorem squarefree_factorial (N : ℕ) :
    (collective N ^ N).coeff (labels (univ : Finset (Fin N))) = (N.factorial : ℂ) := by
  rw [collective_coeff, Finset.card_univ, Fintype.card_fin, ite_eq_left rfl]

/-- Section 3, exact finite Taylor coefficient formula before parity reduction. -/
theorem gaussian_coeff (N r : ℕ) (A c : ℂ) :
    (gaussian N r A c).coeff (labels (univ : Finset (Fin N))) =
      ∑ j ∈ range (r + 1),
        (c * (A / (2 * (N : ℂ))) ^ j / (j.factorial : ℂ)) *
          (if 2 * j = N then ((2 * j).factorial : ℂ) else 0) := by
  unfold gaussian
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.coeff_C_mul, collective_coeff,
    Finset.card_univ, Fintype.card_fin]

/-- Section 3, all Taylor terms above total degree `N` have zero coefficient. -/
theorem higher_degree_zero (N j : ℕ) (A c : ℂ) (hj : N < 2 * j) :
    (MvPolynomial.C (c * (A / (2 * (N : ℂ))) ^ j / (j.factorial : ℂ)) *
        collective N ^ (2 * j)).coeff (labels (univ : Finset (Fin N))) = 0 := by
  rw [MvPolynomial.coeff_C_mul, collective_coeff,
    Finset.card_univ, Fintype.card_fin, ite_eq_right (ne_of_gt hj), mul_zero]

/-- Section 3, odd-sector vacuum amplitude for every Taylor cutoff. -/
theorem gaussian_odd (m r : ℕ) (A c : ℂ) :
    (gaussian (2 * m + 1) r A c).coeff (labels (univ : Finset (Fin (2 * m + 1)))) = 0 := by
  rw [gaussian_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have h : 2 * j ≠ 2 * m + 1 := by omega
  rw [ite_eq_right h, mul_zero]

/-- Section 3, even-sector vacuum amplitude at every sufficiently large cutoff. -/
theorem gaussian_even (m r : ℕ) (A c : ℂ) (hr : m ≤ r) :
    (gaussian (2 * m) r A c).coeff (labels (univ : Finset (Fin (2 * m)))) =
      c * ((2 * m).factorial : ℂ) * (A / (4 * (m : ℂ))) ^ m /
        (m.factorial : ℂ) := by
  rw [gaussian_coeff, Finset.sum_eq_single m]
  · rw [ite_eq_left rfl]
    have hd : 2 * ((2 * m : ℕ) : ℂ) = 4 * (m : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hd]
    ring
  · intro j _ hj
    have h : 2 * j ≠ 2 * m := by omega
    rw [ite_eq_right h, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim

/-- Section 3, `Kᵥ,₂ₘ₊₁ = 0`. -/
theorem vacuum_odd (A c : ℂ) (m : ℕ) :
    vacuum A c (2 * m + 1) = 0 :=
  gaussian_odd m (2 * m + 1) A c

/-- Section 3, `Kᵥ,₂ₘ = C (2m)! (A/(4m))^m / m!`. -/
theorem vacuum_even (A c : ℂ) (m : ℕ) :
    vacuum A c (2 * m) =
      c * ((2 * m).factorial : ℂ) * (A / (4 * (m : ℂ))) ^ m /
        (m.factorial : ℂ) :=
  gaussian_even m (2 * m) A c (by omega)

/-- Section 3, independent-label normalization check at one replica. -/
theorem vacuum_one (A c : ℂ) : vacuum A c 1 = 0 :=
  vacuum_odd A c 0

/-- Section 3, independent-label normalization check at two replicas. -/
theorem vacuum_two (A c : ℂ) : vacuum A c 2 = c * A / 2 := by
  have h := vacuum_even A c 1
  norm_num [Nat.factorial] at h
  rw [h]
  ring

/-- Section 3, independent-label normalization check at four replicas. -/
theorem vacuum_four (A c : ℂ) : vacuum A c 4 = 3 * c * A ^ 2 / 16 := by
  have h := vacuum_even A c 2
  norm_num [Nat.factorial] at h
  rw [h]
  ring

/-- Section 3, elementary lower estimate for the factorial ratio. -/
theorem factorial_lower (m : ℕ) :
    m ^ m * m.factorial ≤ (2 * m).factorial := by
  have h₁ : m ^ m ≤ (2 * m).descFactorial m := by
    calc
      m ^ m ≤ (2 * m + 1 - m) ^ m :=
        Nat.pow_le_pow_left (by omega) m
      _ ≤ (2 * m).descFactorial m :=
        Nat.pow_sub_le_descFactorial (2 * m) m
  have h₂ := Nat.factorial_mul_descFactorial
    (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at h₂
  calc
    m ^ m * m.factorial = m.factorial * m ^ m := Nat.mul_comm _ _
    _ ≤ m.factorial * (2 * m).descFactorial m :=
      Nat.mul_le_mul_left _ h₁
    _ = (2 * m).factorial := h₂

/-- Section 3, exact zero for a vanishing incident pair coefficient at every
positive even sector size. -/
theorem vacuum_even_zero (c : ℂ) (m : ℕ) (hm : 0 < m) :
    vacuum 0 c (2 * m) = 0 := by
  rw [vacuum_even, zero_div, zero_pow hm.ne', mul_zero, zero_div]

end P038Cert
