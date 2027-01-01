import Dynamics
import Mathlib.Analysis.Normed.Group.Tannery

/-! Scope — Section 5. Fixed-shift asymptotics for the binomial convolution
of the two inverse square-root factors of the dark generating function. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Finset Filter Topology
namespace P038Cert

def bin (n : ℕ) : ℝ := n.centralBinom / (4:ℝ)^n

private theorem bp (n : ℕ) : 0 < bin n := by
  unfold bin
  have h := Nat.centralBinom_pos n
  positivity

private theorem bz : bin 0 = 1 := by norm_num [bin, Nat.centralBinom]

private theorem step (n : ℕ) :
    bin (n+1) = bin n * (1 - 1 / (2*((n:ℝ)+1))) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have g : ((n:ℝ)+1) * ↑(n+1).centralBinom =
      2 * (2*(n:ℝ)+1) * ↑n.centralBinom := by exact_mod_cast h
  unfold bin
  rw [pow_succ, show ((n+1).centralBinom : ℝ) =
    2 * (2*(n:ℝ)+1) * ↑n.centralBinom / ((n:ℝ)+1) by
      rw [eq_div_iff (by positivity), mul_comm,g]]
  field_simp
  ring

private theorem superBin (k n : ℕ) : bin k * bin n ≤ bin (n+k) := by
  induction k with
  | zero => simp [bz]
  | succ k ih =>
    rw [step k, mul_right_comm, ← Nat.add_assoc, step (n+k)]
    have hn : 0 ≤ 1 - 1 / (2*((k:ℝ)+1)) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (mul_le_mul_of_nonneg_right ih hn).trans ?_
    apply mul_le_mul_of_nonneg_left _ (bp _).le
    gcongr
    omega

private theorem binBounds (n : ℕ) :
    bin n ^ 2 * (n+1:ℝ) ≤ 1 ∧ 1 ≤ bin n ^ 2 * (4*n+1:ℝ) := by
  induction n with
  | zero => norm_num [bz]
  | succ n ih =>
    rw [step]
    push_cast
    constructor
    · refine le_trans ?_ ih.1
      rw [mul_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · refine le_trans ih.2 ?_
      rw [mul_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- §5. Uniform first-half bound and square-root tail bound. -/
theorem bin_tail (n k : ℕ) :
    (2*k ≤ n → bin (n-k)/bin n ≤ 3) ∧
    bin (n-k)/bin n ≤ Real.sqrt (4*n+1) := by
  have a := (binBounds (n-k)).1
  have b := (binBounds n).2
  have p := bp n
  have h : bin (n-k)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (bin (n-k))) (Nat.cast_nonneg (α := ℝ) (n-k))]
  constructor
  · intro hk
    have f : (n:ℝ) ≤ 2*((n-k:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-k) by omega)
    have g : bin (n-k)^2 * (4*n+1:ℝ) ≤ 8 := by
      nlinarith [mul_le_mul_of_nonneg_left f (sq_nonneg (bin (n-k)))]
    rw [div_le_iff₀ p]
    by_contra! ht
    have j := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0))
      (show (0:ℝ) < 4*n+1 by positivity)
    nlinarith
  · rw [div_le_iff₀ p]
    by_contra! ht
    have j := pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,Real.sq_sqrt (by positivity)] at j
    nlinarith

def portion (n k : ℕ) : ℝ := bin k * bin (n-k) / bin n

private theorem shiftLimit (k : ℕ) :
    Tendsto (fun n : ℕ => bin (n+k) / bin n) atTop (𝓝 1) := by
  induction k with
  | zero => simp [div_self (bp _).ne']
  | succ k ih =>
    have h : Tendsto (fun n : ℕ => (2:ℝ) * (((n+k:ℕ):ℝ)+1)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num)
      apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
      intro n
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have t := ih.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop h))
    rw [sub_zero, mul_one] at t
    apply t.congr'
    filter_upwards with n
    rw [← Nat.add_assoc, step (n+k)]
    ring



def factorSeries (q : ℂ) := ∑' k : ℕ, (bin k : ℂ) * q^k
def correction (q : ℂ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (portion n k : ℂ) * q^k

/-- Section 5. The normalized convolution tends to the inverse square-root
series. Supermultiplicativity absorbs the central binomial factor in the tail. -/
theorem convolution_limit (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (correction q) atTop (𝓝 (factorSeries q)) := by
  let f (n k : ℕ) := if k ≤ n then (portion n k : ℂ) * q^k else 0
  have h : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 ((bin k : ℂ) * q^k)) := by
    intro k
    apply (tendsto_add_atTop_iff_nat k).mp
    have t := (shiftLimit k).inv₀ one_ne_zero
    rw [inv_one] at t
    have u := t.const_mul (bin k)
    rw [mul_one] at u
    apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp u).mul_const (q^k)).congr'
    filter_upwards with n
    simp [f,portion,div_eq_mul_inv,mul_assoc]
  have b : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ ‖q‖^k := by
    filter_upwards with n k
    unfold f
    split
    · next hk =>
      have hb := superBin k (n-k)
      rw [Nat.sub_add_cancel hk] at hb
      have hp : 0 ≤ portion n k := div_nonneg (mul_nonneg (bp _).le (bp _).le) (bp _).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_pow]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (bp n)).mpr hb)
    · simp only [norm_zero]
      positivity
  apply (tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (norm_nonneg _) hq) h b).congr'
  filter_upwards with n
  rw [tsum_eq_sum (s := range (n+1))]
  · apply sum_congr rfl
    intro k hk
    simp [f, Nat.le_of_lt_succ (mem_range.mp hk)]
  · intro k hk
    simp only [mem_range] at hk
    simp [f, show ¬ k ≤ n by omega]

end P038Cert
