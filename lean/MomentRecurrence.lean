import Dark
import Mathlib.Algebra.Polynomial.Derivative

/-! Scope — Section 5. Diagonal generating function by polynomial moments. -/
-- Keep simultaneous elaboration of polynomial proofs below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Polynomial Finset
namespace P038Cert

def moment (i : ℕ) : ℂ := if 2*(i/2) = i then bin (i/2) else 0
def avg : ℂ[X] →ₗ[ℂ] ℂ := lsum (fun i => moment i • LinearMap.id)

/-- Section 5. Constant factors pass through the polynomial average. -/
theorem scaleAvg (a : ℂ) (p : ℂ[X]) :
    avg (C a * p) = a * avg p := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Section 5. The polynomial average takes the prescribed monomial moments. -/
theorem monoAvg (n : ℕ) : avg (X^n) = moment n := by
  rw [← one_mul (X^n), ← C_1, C_mul_X_pow_eq_monomial]
  simp [avg]

/-- Section 5. Recursion for normalized central binomial coefficients. -/
theorem cb (k : ℕ) : (2*((k:ℂ)+1)) * (bin (k+1):ℂ) = (2*k+1:ℂ)*bin k := by
  have g : ((k:ℂ)+1) * ↑(k+1).centralBinom =
      2 * (2*(k:ℂ)+1) * ↑k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [bin, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat, pow_succ, ← mul_div_assoc]
  rw [mul_assoc, g, mul_comm ((4:ℂ)^k) 4, ← div_div]
  have eq : 2 * (2 * (2*(k:ℂ)+1) * ↑k.centralBinom) =
      ((2*(k:ℂ)+1) * ↑k.centralBinom) * 4 := by ring
  have four : (4:ℂ) ≠ 0 := by norm_num
  rw [eq, mul_div_cancel_right₀ _ four]

private theorem evenMoment (k : ℕ) : moment (2*k) = (bin k : ℂ) := by
  unfold moment
  rw [show 2*k/2 = k by omega, ite_eq_left rfl]

private theorem recMom (n : ℕ) : ((n:ℂ)+2)*moment (n+2) = (n+1:ℂ)*moment n := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · rw [show n = 2*k by omega, show 2*k+2 = 2*(k+1) by omega,
      evenMoment, evenMoment, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2:ℂ)*k+2 = 2*((k:ℂ)+1) by ring]
    exact cb k
  · have h₁ : ¬ 2*((n+2)/2) = n+2 := by omega
    have h₂ : ¬ 2*(n/2) = n := by omega
    simp only [moment, ite_eq_right h₁, ite_eq_right h₂, mul_zero]

/-- Section 5. Integration by parts for polynomial moments. -/
theorem parts (p : ℂ[X]) :
    avg ((1-X^2)*derivative p) = avg (X*p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,mul_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, mul_left_comm, scaleAvg,
      mul_left_comm X, scaleAvg]
    congr 1
    cases n with
    | zero => simp [show avg X = 0 by simpa [moment] using monoAvg 1]
    | succ n =>
      rw [derivative_X_pow, Nat.add_sub_cancel, mul_left_comm, scaleAvg,
        sub_mul, one_mul, ← pow_add, mul_comm X, ← pow_succ, add_comm 2 n,
        map_sub, monoAvg, monoAvg]
      push_cast
      linear_combination -recMom n

end P038Cert
