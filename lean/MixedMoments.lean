import MomentRecurrence

/-! Scope — Section 5. Diagonal generating function by polynomial moments. -/
-- Keep simultaneous elaboration of polynomial proofs below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Polynomial Finset
namespace P038Cert

def basis (n k : ℕ) : ℂ[X] := (1+X)^n * (1-X)^k

private theorem basisDer (n k : ℕ) :
    (1-X^2)*derivative (basis n k) =
      (C (n:ℂ)*(1-X)-C (k:ℂ)*(1+X))*basis n k := by
  induction n with
  | zero =>
    induction k with
    | zero => simp [basis]
    | succ k ih =>
      rw [show basis 0 (k+1) = basis 0 k * (1-X) by simp [basis,pow_succ],
        derivative_mul, mul_add, ← mul_assoc, ih]
      simp only [map_sub, derivative_one, derivative_X, Nat.cast_succ, map_add, map_one]
      ring
  | succ n ih =>
    rw [show basis (n+1) k = basis n k * (1+X) by unfold basis; rw [pow_succ]; ring,
      derivative_mul, mul_add, ← mul_assoc, ih]
    simp only [derivative_one, derivative_X, Nat.cast_succ, map_add, map_one]
    ring

/-- Section 5. Two recurrences from polynomial integration by parts. -/
theorem moveAvg (n k : ℕ) :
    ((n:ℂ)+k+1)*avg (basis (n+1) k) = (2*n+1:ℂ)*avg (basis n k) ∧
    ((n:ℂ)+k+1)*avg (basis n (k+1)) = (2*k+1:ℂ)*avg (basis n k) := by
  have e := parts (basis n k)
  rw [basisDer, sub_mul, mul_assoc, mul_assoc (C _), map_sub, scaleAvg, scaleAvg,
    sub_mul, add_mul, one_mul, map_sub, map_add] at e
  rw [show basis (n+1) k = basis n k + X*basis n k by unfold basis; rw [pow_succ]; ring,
      show basis n (k+1) = basis n k - X*basis n k by unfold basis; rw [pow_succ]; ring,
      map_add,map_sub]
  constructor
  · linear_combination -e
  · linear_combination e

end P038Cert
