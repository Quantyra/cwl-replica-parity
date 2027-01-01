import MixedDerivative

/-! Scope — §3. Coefficientwise analytic first derivatives of finite Taylor
polynomials. The cutoff in the differentiated exponential drops by one. -/
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial
variable {n : ℕ}

def PolyJet (p : ℝ → MvPolynomial (Fin n) ℂ) (v w : MvPolynomial (Fin n) ℂ) :=
  p 0 = v ∧ ∀ m, AnalyticAt ℝ (fun h => (p h).coeff m) 0 ∧
    HasDerivAt (fun h => (p h).coeff m) (w.coeff m) 0

variable {p q : ℝ → MvPolynomial (Fin n) ℂ} {v w a b : MvPolynomial (Fin n) ℂ}

/-- §3. Fixed polynomial factors. -/
theorem PolyJet.fixed (v : MvPolynomial (Fin n) ℂ) : PolyJet (fun _ => v) v 0 :=
  ⟨rfl, fun m => ⟨analyticAt_const, by simpa using hasDerivAt_const (0:ℝ) (v.coeff m)⟩⟩

/-- §3. Analytic scalar times a fixed monomial or polynomial. -/
theorem PolyJet.scale (f : ℝ → ℂ) (x y : ℂ) (u : MvPolynomial (Fin n) ℂ) (h : AnalyticAt ℝ f 0)
    (e : f 0 = x) (d : HasDerivAt f y 0) :
    PolyJet (fun t => C (f t) * u) (C x * u) (C y * u) := by
  refine ⟨by simp only [e], fun m => ?_⟩
  simp only [coeff_C_mul]
  exact ⟨h.mul analyticAt_const,d.mul_const _⟩

/-- §3. Additive rule for coherent symbols. -/
theorem PolyJet.add (hp : PolyJet p v w) (hq : PolyJet q a b) :
    PolyJet (fun h => p h + q h) (v+a) (w+b) := by
  refine ⟨by simp only [hp.1,hq.1], fun m => ?_⟩
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact ⟨(hp.2 m).1.add (hq.2 m).1,(hp.2 m).2.fun_add (hq.2 m).2⟩

/-- §3. Product rule via the finite coefficient convolution. -/
theorem PolyJet.mul (hp : PolyJet p v w) (hq : PolyJet q a b) :
    PolyJet (fun h => p h * q h) (v*a) (w*a+v*b) := by
  refine ⟨by simp only [hp.1,hq.1], fun m => ?_⟩
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_mul,← sum_add_distrib]
  constructor
  · exact analyticAt_fun_sum _ fun i _ => (hp.2 i.1).1.mul (hq.2 i.2).1
  · apply HasDerivAt.fun_sum
    intro i _
    simpa only [hp.1,hq.1] using (hp.2 i.1).2.fun_mul (hq.2 i.2).2

private theorem PolyJet.power (hp : PolyJet p v w) (k : ℕ) :
    PolyJet (fun h => p h^(k+1)) (v^(k+1)) ((k+1:ℕ) * v^k * w) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    have h := ih.mul hp
    rw [show ((↑(k+1:ℕ) : MvPolynomial (Fin n) ℂ) * v^k * w * v + v^(k+1)*w) =
      ↑(k+1+1:ℕ) * v^(k+1)*w by push_cast; ring] at h
    simpa only [pow_succ] using h

/-- §3. Truncated chain rule for arbitrary occupation cutoff. -/
theorem PolyJet.exponential (hp : PolyJet p v w) (r : ℕ) :
    PolyJet (fun h => truncExp (p h) (r+1)) (truncExp v (r+1)) (w * truncExp v r) := by
  have term (k : ℕ) : PolyJet
      (fun h => C ((↑(k+1).factorial:ℂ)⁻¹) * p h^(k+1))
      (C ((↑(k+1).factorial:ℂ)⁻¹) * v^(k+1))
      (w * (C ((k.factorial:ℂ)⁻¹) * v^k)) := by
    have t := (PolyJet.fixed (C ((↑(k+1).factorial:ℂ)⁻¹))).mul (hp.power k)
    have e : C ((↑(k+1).factorial:ℂ)⁻¹) * (↑(k+1:ℕ) : MvPolynomial (Fin n) ℂ) = C ((k.factorial:ℂ)⁻¹) := by
      rw [Nat.factorial_succ,← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ),← map_mul]
      congr 1
      push_cast
      field_simp
    rw [zero_mul,zero_add,← mul_assoc,← mul_assoc,e] at t
    simpa only [mul_comm w] using t
  unfold truncExp
  simp only [sum_range_succ' (n := r+1),pow_zero,mul_one,mul_sum]
  have s : PolyJet
      (fun h => ∑ k ∈ range (r+1), C ((↑(k+1).factorial:ℂ)⁻¹) * p h^(k+1))
      (∑ k ∈ range (r+1), C ((↑(k+1).factorial:ℂ)⁻¹) * v^(k+1))
      (∑ k ∈ range (r+1), w * (C ((k.factorial:ℂ)⁻¹) * v^k)) := by
    refine ⟨by simp only [hp.1], fun m => ?_⟩
    simp only [coeff_sum]
    exact ⟨analyticAt_fun_sum _ fun k _ => ((term k).2 m).1,
      HasDerivAt.fun_sum fun k _ => ((term k).2 m).2⟩
  simpa only [add_zero] using s.add (PolyJet.fixed (C ((↑(Nat.factorial 0):ℂ)⁻¹)))

end P038Cert
