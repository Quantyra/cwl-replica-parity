import FirstVariation
import PolynomialJets

/-! Scope — §§2–3. Analytic first jets of all four Bogoliubov blocks,
including the unit-modulus phase restoring the vacuum contraction of iG.
The positive prefactor of §2 alone has zero derivative. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Complex ContDiff MvPolynomial

structure AJ (f : ℝ → ℂ) (v w : ℂ) : Prop where
  reg : AnalyticAt ℝ f 0
  val : f 0 = v
  der : HasDerivAt f w 0

variable {f g : ℝ → ℂ} {v w x y : ℂ}

/-- §3. Product of two analytic block entries. -/
theorem AJ.mul (a : AJ f v w) (b : AJ g x y) :
    AJ (fun t => f t * g t) (v*x) (w*x+v*y) :=
  ⟨a.reg.mul b.reg, by simp [a.val,b.val], by simpa [a.val,b.val] using a.der.fun_mul b.der⟩

/-- §3. Subtraction for minors. -/
theorem AJ.sub (a : AJ f v w) (b : AJ g x y) :
    AJ (fun t => f t - g t) (v-x) (w-y) :=
  ⟨a.reg.sub b.reg, by simp [a.val,b.val], a.der.fun_sub b.der⟩

/-- §3. Negation for the off-diagonal entries of the inverse. -/
theorem AJ.neg (a : AJ f v w) : AJ (fun t => -f t) (-v) (-w) :=
  ⟨a.reg.neg, by simp [a.val], a.der.neg⟩

/-- §3. Quotient by a determinant equal to one at return. -/
theorem AJ.quot (a : AJ f v w) (b : AJ g 1 y) :
    AJ (fun t => f t / g t) v (w-v*y) := by
  have e : g 0 ≠ 0 := by simp [b.val]
  exact ⟨a.reg.div b.reg e, by simp [a.val,b.val],
    by simpa [a.val,b.val] using a.der.fun_div b.der e⟩

/-- §3. A block entry multiplying a fixed quadratic monomial. -/
theorem AJ.term (a : AJ f v w) (p : LadderPoly) :
    PolyJet (fun t => C (f t) * p) (C v * p) (C w * p) :=
  PolyJet.scale f v w p a.reg a.val a.der

def numberG : ℝ := pulseT/8 * (2 + (fplus^2)⁻¹ + (fminus^2)⁻¹)
def ng := I * (numberG:ℂ)
def dg := -I * (alpha:ℂ)
def tg := -I * (beta:ℂ)

private theorem blocksRegular (e t : ℝ) :
    AnalyticAt ℝ (optical e t) 0 ∧ AnalyticAt ℝ (mechanical e t) 0 ∧
    AnalyticAt ℝ (cross e t) 0 ∧ AnalyticAt ℝ (reverseCross e t) 0 := by
  have m : ContDiffAt ℝ ω scaleM 0 := by
    unfold scaleM
    fun_prop (disch := norm_num)
  have z : scaleM 0 ≠ 0 := by simp [scaleM]
  exact ⟨(smoothEntry 1 id unitScale unitScale e t contDiffAt_id contDiffAt_const
    contDiffAt_const one_ne_zero one_ne_zero).analyticAt,
    (smoothEntry 1 (fun h => -h) scaleM scaleM e t (by fun_prop) m m z z).analyticAt,
    (smoothEntry 0 (fun _ => d) unitScale scaleM e t contDiffAt_const contDiffAt_const m
      one_ne_zero z).analyticAt,
    (smoothEntry 0 (fun _ => d) scaleM unitScale e t contDiffAt_const m contDiffAt_const
      z one_ne_zero).analyticAt⟩

/-- §3. Number, conjugate pair and pair jets in both diagonal blocks. -/
theorem diagonalJets :
    (AJ (optical 1 (-1)) 1 (-ng) ∧ AJ (mechanical 1 (-1)) 1 (-ng)) ∧
    (AJ (optical (-1) (-1)) 0 (-dg) ∧ AJ (mechanical (-1) (-1)) 0 (-dg)) ∧
    (AJ (optical (-1) 1) 0 dg ∧ AJ (mechanical (-1) 1) 0 dg) := by
  have a (e t : ℝ) := jdiag e t
  have p := a 1 (-1)
  have q := a (-1) (-1)
  have r := a (-1) 1
  have e : pulseT/8 * (2 + -1 * (fplus^2)⁻¹ + -1 * (fminus^2)⁻¹) = -alpha := by
    rw [← optical_hessian]; ring
  dsimp only at p q r
  rw [e] at q r
  norm_num [neg_mul] at p q r
  have u := blocksRegular 1 (-1)
  have v' := blocksRegular (-1) (-1)
  have w' := blocksRegular (-1) 1
  unfold ng dg numberG
  push_cast
  simp only [neg_mul,neg_neg]
  exact ⟨⟨⟨u.1,p.1.1,p.1.2⟩,⟨u.2.1,p.2.1,p.2.2⟩⟩,
    ⟨⟨v'.1,q.1.1,q.1.2⟩,⟨v'.2.1,q.2.1,q.2.2⟩⟩,
    ⟨⟨w'.1,r.1.1,r.1.2⟩,⟨w'.2.1,r.2.1,r.2.2⟩⟩⟩

/-- §3. All off-diagonal number and pair jets. -/
theorem crossJets :
    (AJ (cross 1 (-1)) 0 (-tg) ∧ AJ (reverseCross 1 (-1)) 0 (-tg)) ∧
    (AJ (cross (-1) (-1)) 0 tg ∧ AJ (reverseCross (-1) (-1)) 0 tg) ∧
    (AJ (cross (-1) 1) 0 (-tg) ∧ AJ (reverseCross (-1) 1) 0 (-tg)) := by
  have p := jcross 1 (-1)
  have q := jcross (-1) (-1)
  have r := jcross (-1) 1
  simp [neg_mul] at p q r
  have u := (blocksRegular 1 (-1)).2.2
  have v' := (blocksRegular (-1) (-1)).2.2
  have w' := (blocksRegular (-1) 1).2.2
  simp only [tg,neg_mul,neg_neg]
  exact ⟨⟨⟨u.1,p.1.1,p.1.2⟩,⟨u.2,p.2.1,p.2.2⟩⟩,
    ⟨⟨v'.1,q.1.1,q.1.2⟩,⟨v'.2,q.2.1,q.2.2⟩⟩,
    ⟨⟨w'.1,r.1.1,r.1.2⟩,⟨w'.2,r.2.1,r.2.2⟩⟩⟩

/-- §3. Determinant of the conjugated number block. -/
theorem detJet : AJ detU 1 (-ng + -ng) := by
  obtain ⟨a,b⟩ := diagonalJets.1
  obtain ⟨c,d'⟩ := crossJets.1
  unfold detU
  simpa using (a.mul b).sub (c.mul d')

def restore (h : ℝ) := exp (ng*h)

/-- §3. Restoring the vacuum contraction changes no squared moduli. -/
theorem restore_norm (h : ℝ) : ‖restore h‖ = 1 := by
  simp [restore,ng,norm_exp]

/-- §§2–3. Analytic vacuum amplitude in the interaction phase. -/
theorem vacuumJet : AJ (fun h => restore h * pref h) 1 ng := by
  have z := detJet.val
  have dr := reCLM.hasFDerivAt.comp_hasDerivAt 0 detJet.der
  have di := imCLM.hasFDerivAt.comp_hasDerivAt 0 detJet.der
  have dn : HasDerivAt (fun h => ‖detU h‖) 0 0 := by
    simp only [Complex.norm_def,Complex.normSq_apply]
    have u := ((dr.mul dr).add (di.mul di)).sqrt (by simp [z])
    simpa [Function.comp_def,z,ng] using u
  have dp : HasDerivAt pref 0 0 := by
    have u := ((dn.sqrt (by simp [z])).inv (by simp [z])).ofReal_comp
    unfold pref
    simpa [Pi.inv_def,z] using u
  have de : AJ restore 1 ng := by
    refine ⟨?_,by simp [restore],?_⟩
    · have he : ContDiffAt ℝ ω restore 0 := by
        have c : ContDiffAt ℝ ω (fun x : ℝ => (x:ℂ)) 0 := ofRealCLM.contDiff.contDiffAt
        unfold restore
        fun_prop
      exact he.analyticAt
    · unfold restore
      simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul ng).cexp
  have pe : AJ pref 1 0 := ⟨pref_regular.1,by simp [pref,z],dp⟩
  simpa using de.mul pe
end P038Cert
