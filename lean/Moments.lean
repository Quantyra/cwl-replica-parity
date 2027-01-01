import PolynomialMoments

/-! Scope — Section 5. Diagonal generating function by polynomial moments. -/
-- Keep simultaneous elaboration of polynomial proofs below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Polynomial Finset
namespace P038Cert

private theorem expandAvg (p q : ℂ[X]) (a b : ℂ) (n : ℕ) :
    avg ((C a*p+C b*q)^n) = ∑ i ∈ range (n+1),
      a^i*b^(n-i)*avg (p^i*q^(n-i))*n.choose i := by
  rw [add_pow,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,← map_pow,← map_pow,← map_natCast C,
    show C (a^i)*p^i*(C (b^(n-i))*q^(n-i))*C (n.choose i:ℂ) =
      C (a^i*b^(n-i)*(n.choose i:ℂ))*(p^i*q^(n-i)) by simp only [map_mul]; ring,
    scaleAvg]
  ring

/-- Section 5. Coefficients of the product of the two binomial series. -/
theorem diagonal_factors (A B D S : ℂ) (hs : S^2 = A*D) (n : ℕ) :
    diagonal A B D n = ∑ i ∈ range (n+1),
      (bin i:ℂ)*(B-S)^i*((bin (n-i):ℂ)*(B+S)^(n-i)) := by
  calc
    _ = avg ((C S*X+C B*1)^n) := by
      rw [expandAvg]
      apply sum_congr rfl
      intro i _
      rw [one_pow,mul_one,monoAvg]
      unfold moment
      split
      · next hi =>
        rw [show S^i = (A*D)^(i/2) by rw [← hs,← pow_mul,hi]]
        simp only [bin,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
          Complex.ofReal_ofNat]
        ring
      · ring
    _ = _ := by
      rw [show C S*X+C B*1 = C ((B-S)/2)*(1-X)+C ((B+S)/2)*(1+X) by
            have a : C ((B-S)/2)*2 = C B - C S := by rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_sub]
            have b : C ((B+S)/2)*2 = C B + C S := by rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_add]
            apply mul_right_cancel₀ (show (2:ℂ[X]) ≠ 0 by norm_num)
            linear_combination -(1-X)*a - (1+X)*b,
          expandAvg]
      apply sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      have e := evalAvg (n-i) i
      rw [Nat.sub_add_cancel h, ← Nat.choose_mul_factorial_mul_factorial h] at e
      push_cast at e
      have f : (i.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have g : ((n-i).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      rw [mul_comm ((1-X : ℂ[X])^i), ← basis, div_pow,div_pow]
      have t : (n.choose i:ℂ)*avg (basis (n-i) i) = 2^n*(bin (n-i):ℂ)*bin i := by
        apply mul_left_cancel₀ (mul_ne_zero f g)
        linear_combination e
      rw [mul_assoc _ (avg _), mul_comm (avg _), t,
        show (2:ℂ)^n = 2^(n-i)*2^i by rw [← pow_add,Nat.sub_add_cancel h]] 
      field_simp
end P038Cert
