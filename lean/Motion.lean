import Projectors

/-! Scope — §2. Explicit normal-mode flow and Hamilton equations. -/
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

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

def component (s h : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ) (x : PhasePoint) (a b t : ℝ) :=
  a * R (freq s h) x.1 x.2.2.1 t + b * R (freq s h) x.2.1 x.2.2.2 t

def row (h : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ) (x : PhasePoint) (a b : ℝ → ℝ → ℝ) (t : ℝ) :=
  component 1 h R x (a 1 h) (b 1 h) t + component (-1) h R x (a (-1) h) (b (-1) h) t

def spectralFlow (h : ℝ) : Flow := fun t x =>
  (row h rotQ x oa om t, row h rotQ x om mm t,
   row h rotP x oa om t, row h rotP x om mm t)


private theorem modeODE (s h : ℝ) (hs : s = 1 ∨ s = -1) (hh : Stable h)
    (x : PhasePoint) (t : ℝ) :
    let Q := component s h rotQ x
    let P := component s h rotP x
    let a := oa s h
    let b := om s h
    let c := mm s h
    HasDerivAt (Q a b) (P a b t) t ∧ HasDerivAt (Q b c) (P b c t) t ∧
    HasDerivAt (P a b) (-(Q a b t + d*Q b c t)) t ∧
    HasDerivAt (P b c) (-(d*Q a b t + (1-2*h)*Q b c t)) t := by
  obtain ⟨hw,A,B,C,D⟩ := eigen s h hs hh
  obtain ⟨q,p⟩ := rotation _ x.1 x.2.2.1 t hw
  obtain ⟨r,u⟩ := rotation _ x.2.1 x.2.2.2 t hw
  dsimp only
  refine ⟨(q.const_mul (oa s h)).add (r.const_mul (om s h)),
    (q.const_mul (om s h)).add (r.const_mul (mm s h)), ?_, ?_⟩
  · refine derivEq ((p.const_mul (oa s h)).add (u.const_mul (om s h))) ?_
    unfold component
    linear_combination rotQ (freq s h) x.1 x.2.2.1 t * A +
      rotQ (freq s h) x.2.1 x.2.2.2 t * B
  · refine derivEq ((p.const_mul (om s h)).add (u.const_mul (mm s h))) ?_
    unfold component
    linear_combination rotQ (freq s h) x.1 x.2.2.1 t * C +
      rotQ (freq s h) x.2.1 x.2.2.2 t * D

/-- §2. Both normal modes together solve all four Hamilton equations at every real time. -/
theorem moving {h : ℝ} (hh : Stable h) (x : PhasePoint) (t : ℝ) :
    Motion h (fun s => spectralFlow h s x) t := by
    obtain ⟨a,b,c,f⟩ := modeODE 1 h (.inl rfl) hh x t
    obtain ⟨i,j,k,l⟩ := modeODE (-1) h (.inr rfl) hh x t
    refine ⟨a.add i,b.add j,?_,?_⟩
    · refine derivEq (c.add k) ?_
      simp only [spectralFlow, row]
      ring
    · refine derivEq (f.add l) ?_
      simp only [spectralFlow, row]
      ring
end P038Cert
