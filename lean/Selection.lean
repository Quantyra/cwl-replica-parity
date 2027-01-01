import Obstruction

/-! Scope — §§2–4. Total parity from centered quadratic propagation [5].
Each derivative has its own slot. Repeated physical labels are polarized
by replacing a label by a sum of slots. The quadratic matrix may include
any cross-replica terms. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Finset MvPolynomial
namespace P038Cert

def quadratic {n : ℕ} (Q : Fin n → Fin n → ℂ) :=
  ∑ i, ∑ j, C (Q i j / 2) * X i * X j

private theorem removeSlot {n : ℕ} {m : Fin n →₀ ℕ} {i : Fin n}
    (hi : i ∈ m.support) : (∑ j, (m - Finsupp.single i 1 : Fin n →₀ ℕ) j) + 1 = ∑ j, m j := by
  have e := congrArg (fun u : Fin n →₀ ℕ => ∑ j, u j)
    (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi))
  simpa [sum_add_distrib,Finsupp.single_apply] using e

private theorem degreeTwo {n : ℕ} (Q : Fin n → Fin n → ℂ) (k : ℕ) (m : Fin n →₀ ℕ)
    (h : (∑ i, m i) ≠ 2*k) : ((quadratic Q)^k).coeff m = 0 := by
  induction k generalizing m with
  | zero =>
    have ne : 0 ≠ m := by intro e; subst m; simp at h
    rw [pow_zero,coeff_one,ite_eq_right ne]
  | succ k ih =>
    rw [pow_succ]
    unfold quadratic at ih ⊢
    rw [mul_sum,coeff_sum]
    apply sum_eq_zero
    intro i _
    rw [mul_sum,coeff_sum]
    apply sum_eq_zero
    intro j _
    rw [← mul_assoc,← mul_assoc,coeff_mul_X']
    split
    · next hj =>
      rw [coeff_mul_X']
      split
      · next hi =>
        rw [mul_comm,coeff_C_mul,ih _ (by have ej := removeSlot hj; have ei := removeSlot hi; omega),
          mul_zero]
      · rfl
    · rfl

def polarized {n : ℕ} (Q : Fin n → Fin n → ℂ) (c : ℂ) (r : ℕ) :=
  (∑ k ∈ range (r+1), C (c / k.factorial) * quadratic Q ^ k).coeff (labels univ)

/-- §§2–3. Every odd mixed derivative vanishes for every Taylor cutoff. -/
theorem odd_gaussian {n : ℕ} (Q : Fin n → Fin n → ℂ) (c : ℂ) (r : ℕ)
    (hn : Odd n) : polarized Q c r = 0 := by
  unfold polarized
  rw [coeff_sum]
  apply sum_eq_zero
  intro k _
  rw [coeff_C_mul,degreeTwo,mul_zero]
  have e : ∀ i : Fin n, labels univ i = 1 := by
    intro i
    simp [labels,Finsupp.finsetSum_apply,Finsupp.single_apply]
  simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  obtain ⟨l,hl⟩ := hn
  omega

/-- §3. One input per line and an even number of output derivatives per line. -/
theorem symmetric_selection (a b n : ℕ) (he : Even (a+b)) (hn : Odd n)
    (Q : Fin (n+(a+b)*n) → Fin (n+(a+b)*n) → ℂ) (c : ℂ) (r : ℕ) :
    polarized Q c r = 0 :=
  odd_gaussian Q c r (hn.add_even (he.mul_right n))

/-- §4. Arbitrary initial and final even mechanical Fock profiles, including
different squeezed vacuum widths. Normalizations may be absorbed in u,v. -/
def evenOverlap (u v : ℕ → ℂ) (c : ℂ)
    (Q : ∀ i j : ℕ, Fin (1+2*i+2*j) → Fin (1+2*i+2*j) → ℂ) :=
  ∑' i, ∑' j, u i * v j * polarized (Q i j) c (1+2*i+2*j)

/-- §4. The bilinear pulse gives a zero first factor for all even preparations. -/
theorem even_return (u v : ℕ → ℂ) (c : ℂ)
    (Q : ∀ i j : ℕ, Fin (1+2*i+2*j) → Fin (1+2*i+2*j) → ℂ) :
    evenOverlap u v c Q = 0 := by
  have e (i j : ℕ) := odd_gaussian (Q i j) c (1+2*i+2*j) (by exact ⟨i+j,by omega⟩)
  simp [evenOverlap,e]

/-- §4. Literal tower with arbitrary higher sectors. -/
theorem even_product (u v : ℕ → ℂ) (c : ℂ)
    (Q : ∀ i j : ℕ, Fin (1+2*i+2*j) → Fin (1+2*i+2*j) → ℂ)
    (K : ℕ → ℂ) (hk : K 1 = evenOverlap u v c Q) (M : ℕ) (hm : 0 < M)
    (z : ℂ) (p : ℝ) (hp : 0 < p) : ‖z * tower K M‖ ^ p = 0 :=
  normalized_tower_zero K (hk.trans (even_return u v c Q)) M hm z p hp
end P038Cert