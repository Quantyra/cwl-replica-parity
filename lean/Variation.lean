import Motion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scope — §3. Quadratic symbol of the interaction-picture generator.
The Wronskian integrates the mixed product for arbitrary initial data. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open intervalIntegral

private theorem derivEq {f : ℝ → ℝ} {x a b : ℝ} (h : HasDerivAt f a x) (e : b = a) :
    HasDerivAt f b x := e.symm ▸ h

private theorem rotation (w q p t : ℝ) (hw : w ≠ 0) :
    HasDerivAt (rotQ w q p) (rotP w q p t) t ∧
    HasDerivAt (rotP w q p) (-(w^2)*rotQ w q p t) t := by
  have a := (hasDerivAt_id' t).mul_const w
  constructor
  · refine derivEq ((a.cos.mul_const q).add ((a.sin.div_const w).mul_const p)) ?_
    unfold rotP
    field_simp
    ring
  · refine derivEq ((a.cos.mul_const p).sub ((a.sin.const_mul w).mul_const q)) ?_
    unfold rotQ
    field_simp
    ring


private theorem diagonalIntegral (w q p : ℝ) (hw : w ≠ 0)
    (hc : Real.cos (pulseT*w) = 1) (hs : Real.sin (pulseT*w) = 0) :
    (∫ t in (0:ℝ)..pulseT, rotQ w q p t ^ 2) =
      pulseT/2 * (q^2 + (w^2)⁻¹*p^2) := by
  let F := fun t => (t*(q^2 + (w^2)⁻¹*p^2) - rotQ w q p t*rotP w q p t/w^2)/2
  have hd (t : ℝ) : HasDerivAt F (rotQ w q p t ^ 2) t := by
    obtain ⟨a,b⟩ := rotation w q p t hw
    refine derivEq ((((hasDerivAt_id' t).mul_const (q^2 + (w^2)⁻¹*p^2)).sub
      ((a.mul b).div_const (w^2))).div_const 2) ?_
    unfold rotQ rotP
    field_simp
    nlinarith only [congrArg (fun z => (w^2*q^2+p^2)*z) (Real.sin_sq_add_cos_sq (t*w))]
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => rotQ w q p t ^ 2) by unfold rotQ; fun_prop).intervalIntegrable _ _)]
  simp [F, rotQ, rotP, hc, hs]
  ring

/-- §3. Mixed terms vanish and the integrated mechanical square equals G. -/
theorem interaction_integral (q p r s : ℝ) :
    let X := rotQ fplus q p
    let Y := rotQ fminus r s
    (∫ t in (0:ℝ)..pulseT, X t * Y t) = 0 ∧
    (∫ t in (0:ℝ)..pulseT, ((X t-Y t)/Real.sqrt 2)^2) =
      pulseT/4 * (q^2+(fplus^2)⁻¹*p^2 + (r^2+(fminus^2)⁻¹*s^2)) := by
  have cycle (w : ℝ) (n : ℕ) (e : pulseT*w = n*(2*Real.pi)) :
      Real.cos (pulseT*w) = 1 ∧ Real.sin (pulseT*w) = 0 := by
    have c : Real.cos (pulseT*w) = 1 := by rw [e, Real.cos_nat_mul_two_pi]
    refine ⟨c, ?_⟩
    have a := Real.sin_sq_add_cos_sq (pulseT*w)
    rw [c, one_pow] at a
    exact sq_eq_zero_iff.mp (add_right_cancel (a.trans (zero_add (1 : ℝ)).symm))
  obtain ⟨cp,sp⟩ := cycle fplus 11 (by rw [plus_return]; norm_num; ring)
  obtain ⟨cm,sm⟩ := cycle fminus 10 (by rw [minus_return]; norm_num; ring)

  have a : fplus ≠ 0 := by norm_num [fplus,d]
  have b : fminus ≠ 0 := by norm_num [fminus,d]
  have c : fplus^2-fminus^2 ≠ 0 := by
    rw [fplus,fminus,Real.sq_sqrt (by norm_num [d]),Real.sq_sqrt (by norm_num [d])]
    norm_num [d]
  let X := rotQ fplus q p
  let Y := rotQ fminus r s
  let F := fun t => (X t*rotP fminus r s t - rotP fplus q p t*Y t)/(fplus^2-fminus^2)
  have hd (t : ℝ) : HasDerivAt F (X t*Y t) t := by
    obtain ⟨u,v⟩ := rotation _ q p t a
    obtain ⟨w,z⟩ := rotation _ r s t b
    refine derivEq (((u.mul z).sub (v.mul w)).div_const _) ?_
    rw [eq_div_iff c]
    unfold X Y
    ring
  have cx : Continuous X := by unfold X rotQ; fun_prop
  have cy : Continuous Y := by unfold Y rotQ; fun_prop
  have mix : (∫ t in (0:ℝ)..pulseT, X t*Y t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((cx.mul cy).intervalIntegrable _ _)]
    simp [F,X,Y,rotQ,rotP,cp,sp,cm,sm]
  refine ⟨mix, ?_⟩
  have eq (x y : ℝ) : ((x - y) / Real.sqrt 2) ^ 2 = (x ^ 2 + y ^ 2) / 2 - x * y := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hxy : (fun t => ((X t - Y t) / Real.sqrt 2) ^ 2) =
      fun t => (X t ^ 2 + Y t ^ 2) / 2 - X t * Y t := by
    funext t
    exact eq (X t) (Y t)
  have ix : IntervalIntegrable (fun t => X t ^ 2) MeasureTheory.volume 0 pulseT :=
    (cx.pow 2).intervalIntegrable _ _
  have iy : IntervalIntegrable (fun t => Y t ^ 2) MeasureTheory.volume 0 pulseT :=
    (cy.pow 2).intervalIntegrable _ _
  have isum : IntervalIntegrable (fun t => (X t ^ 2 + Y t ^ 2) / 2)
      MeasureTheory.volume 0 pulseT :=
    (((cx.pow 2).add (cy.pow 2)).div_const 2).intervalIntegrable _ _
  have ixy : IntervalIntegrable (fun t => X t * Y t) MeasureTheory.volume 0 pulseT :=
    (cx.mul cy).intervalIntegrable _ _
  rw [hxy, integral_sub isum ixy, mix, sub_zero, integral_div, integral_add ix iy,
    diagonalIntegral _ q p a cp sp, diagonalIntegral _ r s b cm sm]
  ring
end P038Cert
