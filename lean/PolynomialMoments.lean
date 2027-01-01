import MixedMoments

/-! Scope — Section 5. Diagonal generating function by polynomial moments. -/
-- Keep simultaneous elaboration of polynomial proofs below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Polynomial Finset
namespace P038Cert

private theorem stepProduct (a b c d e f g h : ℂ) (hs : 2*a*f = g*e) :
    g * (b*c*d*e*h) = a*b*c*(d*2)*f*h := by
  linear_combination -(b*c*d*h)*hs

/-- Section 5. Factorial evaluation of the mixed binomial moments. -/
theorem evalAvg (n k : ℕ) :
    ((n+k).factorial:ℂ)*avg (basis n k) =
      n.factorial * (k.factorial:ℂ) * 2^(n+k) * bin n * bin k := by
  induction n with
  | zero =>
    induction k with
    | zero =>
      have b₀ : (bin 0 : ℂ) = 1 := by norm_num [bin, Nat.centralBinom]
      have e : moment 0 = (bin 0 : ℂ) := by simp [moment]
      have a₀ : avg 1 = 1 := by simpa only [pow_zero, e, b₀] using monoAvg 0
      simpa only [basis, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, pow_zero,
        one_mul, b₀] using a₀
    | succ k ih =>
      simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] at ih ⊢
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      have t : ((k:ℂ)+1)*avg (basis 0 (k+1)) = (2*k+1:ℂ)*avg (basis 0 k) := by
        simpa only [Nat.cast_zero, zero_add] using (moveAvg 0 k).2
      calc
        _ = (2*k+1:ℂ) * ((k.factorial:ℂ)*avg (basis 0 k)) := by
          rw [mul_comm ((k:ℂ)+1), mul_assoc, t]; ring
        _ = _ := by
          rw [ih]
          calc
            _ = (k.factorial:ℂ)*2^k*↑(bin 0)*((2*k+1:ℂ)*bin k) := by ac_rfl
            _ = _ := by rw [← cb k]; ac_rfl
  | succ n ih =>
    rw [Nat.succ_add,Nat.factorial_succ,Nat.factorial_succ n,pow_succ]
    simp only [Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
    rw [mul_comm ((n:ℂ)+k+1), mul_assoc, (moveAvg n k).1, mul_left_comm, ih]
    exact stepProduct _ _ _ _ _ _ _ _ (cb n)

end P038Cert
