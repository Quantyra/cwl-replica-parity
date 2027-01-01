import Quadratures
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Scope — §§2,3,5. Units, boundary metric and decimal enclosures.
Claim map: §3 uses the exact coefficient in `vacuum_expansion`, and §5
uses the exact coefficient in `ratio_expansion`. `rounded_coefficients`
certifies the two printed decimals as ten-place rounded values. See
`DecimalErrors` for the literal equalities at the printed remainder orders. -/
set_option Elab.async false
noncomputable section
namespace P038Cert

/-- §2. Rescaling the physical coupling and taking the positive square root
of the collective boundary metric. -/
theorem units_metric (F m Ω ω x y : ℝ) (hm : 0 < m) (ho : 0 < Ω) (hw : 0 < ω) :
    F * (y / Real.sqrt (m*Ω)) * (Real.sqrt 2*x) / Ω =
      2*(F/Real.sqrt (2*m*Ω))/Ω*x*y ∧
    scaleM ((Ω^2-ω^2)/(2*Ω^2)) = Real.sqrt (ω/Ω) := by
  constructor
  · rw [mul_assoc 2 m Ω, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (m * Ω)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [scaleM,show 1-2*((Ω^2-ω^2)/(2*Ω^2)) = (ω/Ω)^2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]

/-- §§3,5. Strict half-unit errors for the decimal approximations.
The leading coefficients in the asymptotic equalities are the exact
symbolic expressions on the left of each difference. -/
theorem coefficient_intervals :
    0.0553477234 < alpha / Real.exp 1 ∧
    alpha / Real.exp 1 < 0.05534772345 ∧
    0.40681004345 < (pulseT*d/(4*Real.exp 1*(1-d)))^2 ∧
    (pulseT*d/(4*Real.exp 1*(1-d)))^2 < 0.4068100435 := by
  have l : 10.511898020814 < Real.sqrt (221/2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have u : Real.sqrt (221/2) < 10.511898020815 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have a := mul_lt_mul_of_pos_left l (by norm_num : (0:ℝ) < 3.14159265358979323846)
  have b := mul_lt_mul_of_pos_right Real.pi_gt_d20 (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 221/2))
  have c := mul_lt_mul_of_pos_right Real.pi_lt_d20 (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 221/2))
  have f := mul_lt_mul_of_pos_left u (by norm_num : (0:ℝ) < 3.14159265358979323847)
  have e := abs_le.mp Real.exp_one_near_20
  have lo : 24.29777608173 < pulseT / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos _),pulseT]
    linarith
  have hi : pulseT / Real.exp 1 < 24.29777608174 := by
    rw [div_lt_iff₀ (Real.exp_pos _),pulseT]
    linarith
  generalize hx : pulseT / Real.exp 1 = x at *
  have v : alpha / Real.exp 1 = x*441/193600 := by rw [← hx,alpha,beta,d]; ring
  have w : pulseT*d/(4*Real.exp 1*(1-d)) = x*21/800 := by rw [← hx,d]; ring
  rw [v,w]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- §§3,5. Decimal approximations reported separately from the expansions. -/
theorem rounded_coefficients :
    |alpha / Real.exp 1 - 0.0553477234| < 0.00000000005 ∧
    |(pulseT*d/(4*Real.exp 1*(1-d)))^2 - 0.4068100435| < 0.00000000005 := by
  obtain ⟨a,b,c,e⟩ := coefficient_intervals
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

/-- §§3,5. The exact coefficients obey a common calibration identity
which the two printed approximations violate. -/
theorem coefficient_identity :
    441 * (pulseT*d/(4*Real.exp 1*(1-d)))^2 = 58564 * (alpha / Real.exp 1)^2 ∧
    441 * (0.4068100435 : ℝ) ≠ 58564 * 0.0553477234^2 := by
  constructor
  · unfold alpha beta d
    ring
  · norm_num

/-- §§1,6. Excitation conservation exhausts the passive symmetric labels. -/
theorem passive_occupations {N a b : ℕ} (hn : 0 < N) (hc : (a+b)*N = N) :
    a+b = 1 ∧ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  have e : a+b = 1 := Nat.eq_of_mul_eq_mul_right hn (hc.trans (one_mul N).symm)
  omega
end P038Cert
