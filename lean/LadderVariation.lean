import Variation
import Taylor
import MixedDerivative
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Scope — §3. Quantization of the integrated interaction. The four
time-dependent coefficients multiply the two normal-mode positions and
momenta. The time integral is taken coefficientwise in their ordered products.
The Bargmann representation uses multiplication for creation and
differentiation for annihilation. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset MvPolynomial Complex intervalIntegral

def integrated (q p r s : ℝ) :=
  ∫ t in (0:ℝ)..pulseT, ((rotQ fplus q p t - rotQ fminus r s t)/Real.sqrt 2)^2

def gq := integrated 1 0 0 0
def gp := integrated 0 1 0 0
def gr := integrated 0 0 1 0
def gs := integrated 0 0 0 1

/-- §3. The four pure squares exhaust the integrated symbol. -/
theorem generator_form (q p r s : ℝ) :
    integrated q p r s = gq*q^2 + gp*p^2 + gr*r^2 + gs*s^2 := by
  have e (a b c d' : ℝ) : integrated a b c d' = _ := (interaction_integral a b c d').2
  rw [gq,gp,gr,gs,e,e,e,e,e]
  ring

-- In normal coordinates q±=(a+A ± (b+B))/2 and similarly for ip±.
-- Each squared linear form gains 2/4 from commuting the two modes.
def normalG (a b u v : ℂ) :=
  gq * ((a+u+b+v)^2+2)/4 + gp * (2-(a-u+b-v)^2)/4 +
  gr * ((a+u-b-v)^2+2)/4 + gs * (2-(a-u-b+v)^2)/4

private def weights (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (t*fplus)/Real.sqrt 2, Real.sin (t*fplus)/fplus/Real.sqrt 2,
   -Real.cos (t*fminus)/Real.sqrt 2, -(Real.sin (t*fminus)/fminus)/Real.sqrt 2]

private def gram (i j : Fin 4) :=
  ∫ t in (0:ℝ)..pulseT, weights t i * weights t j

private def squareWeights : Fin 4 → ℝ := ![gq,gp,gr,gs]

private theorem integrated_gram (i j : Fin 4) :
    gram i j = if i = j then squareWeights i else 0 := by
  let e (i : Fin 4) (j : Fin 4) : ℝ := if j = i then 1 else 0
  let form (z : Fin 4 → ℝ) (t : ℝ) :=
    (rotQ fplus (z 0) (z 1) t - rotQ fminus (z 2) (z 3) t)/Real.sqrt 2
  have expand (z : Fin 4 → ℝ) (t : ℝ) :
      form z t = ∑ k, z k * weights t k := by
    simp [Fin.sum_univ_succ, weights, form, rotQ]
    ring
  have fe (i : Fin 4) (t : ℝ) : form (e i) t = weights t i := by
    rw [expand]
    simp [e]
  have fa (t : ℝ) : form (e i + e j) t = weights t i + weights t j := by
    simp only [expand,Pi.add_apply,add_mul,sum_add_distrib]
    rw [← expand, ← expand, fe, fe]
  have c (k : Fin 4) : Continuous (fun t => weights t k) := by
    fin_cases k <;> simp [weights] <;> fun_prop
  have single (k : Fin 4) : gram k k = squareWeights k := by
    have h : gram k k = integrated (e k 0) (e k 1) (e k 2) (e k 3) := by
      unfold gram integrated
      congr 1
      funext t
      change weights t k * weights t k = form (e k) t ^ 2
      rw [fe,sq]
    rw [h]
    fin_cases k <;> simp [e,squareWeights,gq,gp,gr,gs]
  by_cases h : i = j
  · subst j
    simpa using single i
  rw [ite_eq_right h]
  have h' : integrated (e i 0 + e j 0) (e i 1 + e j 1)
      (e i 2 + e j 2) (e i 3 + e j 3) =
      gram i i + gram j j + 2 * gram i j := by
    have f : (fun t => form (e i + e j) t ^ 2) =
        fun t => weights t i * weights t i + weights t j * weights t j +
          2 * (weights t i * weights t j) := by
      funext t
      rw [fa]
      ring
    change (∫ t in (0:ℝ)..pulseT, form (e i + e j) t ^ 2) = _
    have ci : IntervalIntegrable (fun t => weights t i * weights t i)
        MeasureTheory.volume 0 pulseT := ((c i).mul (c i)).intervalIntegrable _ _
    have cj : IntervalIntegrable (fun t => weights t j * weights t j)
        MeasureTheory.volume 0 pulseT := ((c j).mul (c j)).intervalIntegrable _ _
    have cij : IntervalIntegrable (fun t => 2 * (weights t i * weights t j))
        MeasureTheory.volume 0 pulseT := (((c i).mul (c j)).const_mul 2).intervalIntegrable _ _
    rw [f, integral_add (ci.add cj) cij, integral_add ci cj, integral_const_mul]
    rfl
  rw [generator_form, single i, single j] at h'
  have val (k : Fin 4) : (e i k + e j k)^2 = e i k + e j k := by
    by_cases hi : k = i <;> by_cases hj : k = j
    · exact (h (hi.symm.trans hj)).elim
    all_goals simp [e,hi,hj,h,Ne.symm h]
  rw [val, val, val, val] at h'
  have v (k : Fin 4) :
      gq * e k 0 + gp * e k 1 + gr * e k 2 + gs * e k 3 = squareWeights k := by
    fin_cases k <;> simp [e,squareWeights]
  linarith only [h',v i,v j]

abbrev LadderPoly := MvPolynomial (Fin 4) ℂ

-- Variable order is incident optical, incident mechanical, outgoing optical,
-- outgoing mechanical. The identity exponential is exp(X0*X2 + X1*X3).
private def destroy (j : Fin 2) (p : LadderPoly) :=
  pderiv (j.natAdd 2) p + X (j.castAdd 2) * p

private def create (j : Fin 2) (p : LadderPoly) := X (j.natAdd 2) * p

def identityPoly : LadderPoly := X 0 * X 2 + X 1 * X 3

/-- §3. Bargmann annihilation is the actual derivative in an outgoing
label, with the two-mode coherent identity exponential factored out. -/
theorem bargmann_annihilation (j : Fin 2) (p : LadderPoly) :
    slotD (j.natAdd 2) (fun x => eval x p * exp (eval x identityPoly)) =
      fun x => eval x (destroy j p) * exp (eval x identityPoly) := by
  rw [slot_gaussian]
  have e : pderiv (j.natAdd 2) identityPoly = (X (j.castAdd 2) : LadderPoly) := by
    fin_cases j <;> simp [identityPoly,pderiv_X]
  rw [e,mul_comm p]
  rfl

/-- §3. The canonical ladder commutator after factoring the identity
coherent exponential, including the diagonal vacuum contraction. -/
theorem bargmann_commutator (j k : Fin 2) (p : LadderPoly) :
    destroy j (create k p) - create k (destroy j p) =
      if j = k then p else 0 := by
  classical
  have h : j.natAdd 2 = k.natAdd 2 ↔ j = k := (Fin.natAdd_injective 2 2).eq_iff
  unfold destroy create
  rw [pderiv_mul, pderiv_X]
  by_cases e : j = k
  · subst k
    simp
    ring
  · have ne : k.addNat 2 ≠ j.addNat 2 := by
      intro eq
      have hv := congrArg Fin.val eq
      apply e
      apply Fin.ext
      simp only [Fin.val_addNat] at hv
      omega
    simp [e,ne]
    ring

private def modeOp (c d k : ℂ) (p : LadderPoly) : LadderPoly :=
  C k * (destroy 0 p + C c * create 0 p + C d * (destroy 1 p + C c * create 1 p))

private def qOp : Fin 4 → LadderPoly → LadderPoly :=
  ![modeOp 1 1 (1/2), modeOp (-1) 1 (-I/2),
    modeOp 1 (-1) (1/2), modeOp (-1) (-1) (-I/2)]

/-- §3. The integrated interaction acting on the coherent identity kernel,
with its identity exponential factored out. -/
def interactionSymbol : LadderPoly :=
  ∑ i : Fin 4, ∑ j : Fin 4, C (gram i j : ℂ) * qOp i (qOp j 1)

/-- §3. Coefficientwise integration and canonical operator ordering yield the
normal-ordered generator, with its constant terms fixed by the commutator. -/
theorem interaction_symbol (x : Fin 4 → ℂ) :
    eval x interactionSymbol = normalG (x 0) (x 1) (x 2) (x 3) := by
  unfold interactionSymbol
  have one (i : Fin 4) :
      (∑ j : Fin 4, C (gram i j : ℂ) * qOp i (qOp j 1)) =
        C (squareWeights i : ℂ) * qOp i (qOp i 1) := by
    rw [sum_eq_single i]
    · simp [integrated_gram]
    · intro j _ hj
      simp [integrated_gram,hj.symm]
    · simp
  simp_rw [one]
  simp [Fin.sum_univ_succ, qOp, modeOp, destroy, create, squareWeights, normalG]
  ring_nf
  simp only [I_sq]
  ring
end P038Cert

