import Selection
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Scope — §§2–6. Actual iterated complex derivatives in distinct slots
for any polynomial exponent vanishing at zero, including polarized labels. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial
variable {n : ℕ}
local notation "Poly" => MvPolynomial (Fin n) ℂ

def slotD (i : Fin n) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :=
  deriv (fun z => f (Function.update x i z)) (x i)

def mixed (l : List (Fin n)) (f : (Fin n → ℂ) → ℂ) :=
  l.foldl (fun g i => slotD i g) f 0

private theorem slotPoly (i : Fin n) (p : Poly) (x : Fin n → ℂ) :
    HasDerivAt (fun z => eval (Function.update x i z) p)
      (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (x i) c
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a =>
    have b : HasDerivAt (fun z => eval (Function.update x i z) (X j))
        (eval x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [Function.update_of_ne h,pderiv_X_of_ne h,Pi.single_eq_of_ne h] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul,map_mul,map_add,Function.update_eq_self] using a.fun_mul b

/-- §§2–6. The actual complex slot derivative of a polynomial times an
exponential satisfies the conjugated product rule. -/
theorem slot_gaussian (i : Fin n) (p q : Poly) :
    slotD i (fun x => eval x p * Complex.exp (eval x q)) =
      fun x => eval x (pderiv i p + p * pderiv i q) * Complex.exp (eval x q) := by
  funext x
  rw [slotD,((slotPoly i p x).fun_mul (slotPoly i q x).cexp).deriv]
  simp only [Function.update_eq_self,map_add,map_mul]
  ring

def truncExp (q : Poly) (r : ℕ) :=
  ∑ k ∈ range (r+1), C ((k.factorial:ℂ)⁻¹) * q^k

private theorem truncD (q : Poly) (r : ℕ) (i : Fin n) :
    pderiv i (truncExp q (r+1)) = truncExp q r * pderiv i q := by
  unfold truncExp
  rw [sum_range_succ',map_add,map_sum,sum_mul]
  simp only [pow_zero,mul_one,pderiv_C,add_zero]
  apply sum_congr rfl
  intro k _
  rw [pderiv_C_mul,pderiv_pow,Nat.add_sub_cancel,Nat.factorial_succ]
  have e : C (((((k+1)*k.factorial:ℕ):ℂ))⁻¹) * ((↑(k+1:ℕ)) : Poly) =
      C ((k.factorial:ℂ)⁻¹) := by
    rw [← map_natCast (C : ℂ →+* Poly),← map_mul]
    congr 1
    push_cast
    field_simp
  rw [← mul_assoc,← mul_assoc,e]

private theorem emptyExp (q : Poly) (hq : eval 0 q = 0) (r : ℕ) :
    eval 0 (truncExp q r) = 1 := by
  rw [truncExp,map_sum,sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [map_mul,map_pow,hq,zero_pow hk,mul_zero]
  · simp

private theorem slotCoeff (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) (p : Poly) :
    p.coeff (labels (i::l).toFinset) = (pderiv i p).coeff (labels l.toFinset) := by
  have hn : i ∉ l.toFinset := by simpa using hi
  have z : labels l.toFinset i = 0 := by
    simp [labels,Finsupp.finsetSum_apply,Finsupp.single_apply,hn]
  rw [coeff_pderiv,z,Nat.cast_zero,zero_add,mul_one,List.toFinset_cons]
  simp only [labels,sum_insert hn,add_comm]

/-- §§5–6. Squarefree extraction of an exponential of a sum is extraction
from the product of independent Taylor factors. Each cutoff may be chosen
independently, provided it covers the selected slots. -/
theorem split_taylor (q s : Poly) (hq : eval 0 q = 0) (hs : eval 0 s = 0)
    (l : List (Fin n)) (hl : l.Nodup) (p : Poly) (r a b : ℕ)
    (hr : l.length ≤ r) (ha : l.length ≤ a) (hb : l.length ≤ b) :
    (p * truncExp (q+s) r).coeff (labels l.toFinset) =
      (p * (truncExp q a * truncExp s b)).coeff (labels l.toFinset) := by
  induction l generalizing p r a b with
  | nil =>
    have h : eval 0 (q+s) = 0 := by rw [map_add,hq,hs,add_zero]
    simp [labels, ← constantCoeff_eq, ← eval_zero, emptyExp _ h, emptyExp _ hq, emptyExp _ hs]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨r, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by simp at hr; omega⟩
    obtain ⟨a, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by simp at ha; omega⟩
    obtain ⟨b, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by simp at hb; omega⟩
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hr ha hb
    let Q := truncExp q
    let S := truncExp s
    let T := truncExp (q+s)
    have left : pderiv i (p * T (r+1)) =
        pderiv i p * T (r+1) + (p * pderiv i q) * T r + (p * pderiv i s) * T r := by
      simp only [T,pderiv_mul,truncD,map_add]
      ring
    have right : pderiv i (p * (Q (a+1) * S (b+1))) =
        pderiv i p * (Q (a+1) * S (b+1)) +
        (p * pderiv i q) * (Q a * S (b+1)) + (p * pderiv i s) * (Q (a+1) * S b) := by
      simp only [Q,S,pderiv_mul,truncD]
      ring
    rw [slotCoeff i l hi, slotCoeff i l hi, left, right]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    rw [ih hl (pderiv i p) (r+1) (a+1) (b+1) (by omega) (by omega) (by omega),
      ih hl (p * pderiv i q) r a (b+1) hr ha (by omega),
      ih hl (p * pderiv i s) r (a+1) b hr (by omega) hb]

/-- §§2–6. Any cutoff at least the number of derivatives suffices. -/
theorem analytic_slots (q : Poly) (hq : eval 0 q = 0) (l : List (Fin n))
    (hl : l.Nodup) (p : Poly) (r : ℕ) (hr : l.length ≤ r) :
    mixed l (fun x => eval x p * Complex.exp (eval x q)) =
      (p * truncExp q r).coeff (labels l.toFinset) := by
  induction l generalizing p r with
  | nil =>
    have e : eval 0 (truncExp q r) = 1 := by
      rw [truncExp,map_sum,sum_eq_single 0]
      · simp
      · intro k _ hk
        rw [map_mul,map_pow,hq,zero_pow hk,mul_zero]
      · simp
    simp only [mixed,List.foldl_nil,List.toFinset_nil,labels,sum_empty,← constantCoeff_eq,
      ← eval_zero,map_mul,e,hq,Complex.exp_zero]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    cases r with
    | zero => simp at hr
    | succ r =>
      have h : l.length ≤ r := Nat.le_of_succ_le_succ hr
      have step (P : Poly) :
          P.coeff (labels (i::l).toFinset) = (pderiv i P).coeff (labels l.toFinset) := by
        have hn : i ∉ l.toFinset := by simpa using hi
        have z : labels l.toFinset i = 0 := by
          simp [labels,Finsupp.finsetSum_apply,Finsupp.single_apply,hn]
        rw [coeff_pderiv,z,Nat.cast_zero,zero_add,mul_one,List.toFinset_cons]
        simp only [labels,sum_insert hn,add_comm]
      change mixed l (slotD i _) = _
      rw [slot_gaussian,ih hl _ r h,step,pderiv_mul,truncD,add_mul,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Finsupp.add_apply,
        ← ih hl (pderiv i p) r h,← ih hl (pderiv i p) (r+1) (by omega)]
      rw [mul_assoc p, mul_comm (pderiv i q)]

/-- §§2–4. The finite polarized coefficient equals the mixed derivative. -/
theorem polarized_derivative (Q : Fin n → Fin n → ℂ) (c : ℂ) :
    mixed (univ : Finset (Fin n)).toList
      (fun x => c * Complex.exp (eval x (quadratic Q))) = polarized Q c n := by
  have e := analytic_slots (quadratic Q) (by simp [quadratic]) univ.toList
    (nodup_toList _) (C c) n (by simp)
  simp only [eval_C,toList_toFinset,truncExp,mul_sum,← mul_assoc] at e
  rw [e,polarized]
  apply congrArg (fun P : Poly => P.coeff (labels univ))
  apply sum_congr rfl
  intro k _
  rw [div_eq_mul_inv,map_mul]
/-- §3. The actual normalized collective derivative has zero vacuum overlap. -/
theorem collective_selection (Q : Fin n → Fin n → ℂ) (c : ℂ) :
    (∑ i, slotD i (fun x => c * Complex.exp (eval x (quadratic Q))) 0) /
      (Real.sqrt n : ℂ) = 0 := by
  have hz (i : Fin n) : slotD i (fun x => c * Complex.exp (eval x (quadratic Q))) 0 = 0 := by
    have e := slot_gaussian i (C c) (quadratic Q)
    have ev : eval 0 (pderiv i (quadratic Q)) = 0 := by
      simp [quadratic, map_sum]
    rw [eval_zero] at ev
    simpa [ev] using congrFun e 0
  simp [hz]

/-- §3. Derivatives of the assembled vacuum exponential are exactly the
amplitudes used in the rooted-limit theorems. -/
theorem analytic_vacuum (A c : ℂ) :
    mixed (univ : Finset (Fin n)).toList
      (fun x => c * Complex.exp (A/(2*n) * (∑ i, x i)^2)) = vacuum A c n := by
  let q : Poly := C (A/(2*n)) * collective n ^ 2
  have e := analytic_slots q (by simp [q,collective]) univ.toList
    (nodup_toList _) (C c) n (by simp)
  have v (x : Fin n → ℂ) : eval x q = A/(2*n) * (∑ i, x i)^2 := by
    simp [q,collective]
  simp only [eval_C,v,toList_toFinset,truncExp,mul_sum] at e
  rw [e,vacuum,gaussian]
  apply congrArg (fun P : Poly => P.coeff (labels univ))
  apply sum_congr rfl
  intro k _
  rw [show q = C (A/(2*n)) * collective n ^ 2 from rfl,mul_pow,← pow_mul,
    div_eq_mul_inv (c * _),map_mul,map_mul,map_pow]
  ring
end P038Cert
