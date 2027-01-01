import Hamilton

/-! Scope — §§2,6. Hamilton equations and symplecticity for variable
dimensionless coupling k, with the same clock and mechanical shift. -/
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert.Adjustable

def radius (k : ℝ) (h : ℝ) := Real.sqrt (h^2 + k^2)
def freq (k : ℝ) (s h : ℝ) := Real.sqrt (1-h+s*radius k h)
def proj (k : ℝ) (s δ : ℝ) (v : ℝ → ℝ) (h : ℝ) := (δ + s*v h / radius k h)/2
def Motion (k : ℝ) (h : ℝ) (z : ℝ → PhasePoint) (t : ℝ) : Prop :=
    let y := z t
    HasDerivAt (fun s => (z s).1) y.2.2.1 t ∧
    HasDerivAt (fun s => (z s).2.1) y.2.2.2 t ∧
    HasDerivAt (fun s => (z s).2.2.1) (-(y.1 + k*y.2.1)) t ∧
    HasDerivAt (fun s => (z s).2.2.2) (-(k*y.1 + (1-2*h)*y.2.1)) t

def Stable (k : ℝ) (h : ℝ) := 0 < k ∧ 0 < 1-h-radius k h

def oa (k : ℝ) (s h : ℝ) := proj k s 1 id h
def om (k : ℝ) (s h : ℝ) := proj k s 0 (fun _ => k) h
def mm (k : ℝ) (s h : ℝ) := proj k s 1 (fun u => -u) h

private theorem eigen_nums (k : ℝ) (s h r : ℝ) (hs2 : s ^ 2 = 1) (rsq : r ^ 2 = h ^ 2 + k ^ 2) :
    (1 - h + s * r) * (r + s * h) = r + s * h + s * k ^ 2 ∧
    (1 - h + s * r) * (s * k) = s * k + k * (r - s * h) ∧
    (1 - h + s * r) * (s * k) = k * (r + s * h) + (1 - 2 * h) * (s * k) ∧
    (1 - h + s * r) * (r - s * h) = s * k ^ 2 + (1 - 2 * h) * (r - s * h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s * rsq + r * h * hs2
  · linear_combination r * k * hs2
  · linear_combination r * k * hs2
  · linear_combination s * rsq - r * h * hs2

private theorem proj_norm (k : ℝ) (s h : ℝ) (hr : radius k h ≠ 0) :
    oa k s h = (radius k h + s * h) / (2 * radius k h) ∧
    om k s h = s * k / (2 * radius k h) ∧
    mm k s h = (radius k h - s * h) / (2 * radius k h) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold oa proj
    simp only [id_eq]
    rw [← div_self hr, ← add_div, div_div, mul_comm (radius k h) 2]
  · unfold om proj
    simp only [zero_add]
    rw [div_div, mul_comm (radius k h) 2]
  · unfold mm proj
    change (1 + s * (-h) / radius k h) / 2 = (radius k h - s * h) / (2 * radius k h)
    rw [show s * (-h) = -(s * h) by ring, ← div_self hr, ← add_div, ← sub_eq_add_neg,
      div_div, mul_comm (radius k h) 2]

/-- §2. Each projector intertwines the potential with its squared frequency. -/
theorem eigen (k : ℝ) (s h : ℝ) (hs : s = 1 ∨ s = -1) (hh : Stable k h) :
    freq k s h ≠ 0 ∧
    freq k s h ^ 2 * oa k s h = oa k s h + k*om k s h ∧
    freq k s h ^ 2 * om k s h = om k s h + k*mm k s h ∧
    freq k s h ^ 2 * om k s h = k*oa k s h + (1-2*h)*om k s h ∧
    freq k s h ^ 2 * mm k s h = k*om k s h + (1-2*h)*mm k s h := by
  have dp := hh.1
  have rp : 0 < radius k h := by unfold radius; positivity
  have rs : radius k h ^ 2 = h^2+k^2 := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have pos : 0 < 1-h+s*radius k h := by
    have low := hh.2
    rcases hs with rfl|rfl <;> linarith
  obtain ⟨nA, nB, nC, nD⟩ := eigen_nums k s h (radius k h) hs2 rs
  obtain ⟨hoa, hom, hmm⟩ := proj_norm k s h rp.ne'
  have ω : freq k s h ^ 2 = 1 - h + s * radius k h := by simp [freq, Real.sq_sqrt pos.le]
  refine ⟨(Real.sqrt_pos.mpr pos).ne', ?_, ?_, ?_, ?_⟩
  all_goals simp only [ω, hoa, hom, hmm, ← mul_div_assoc, ← add_div, nA, nB, nD,
    show s * k ^ 2 = k * (s * k) by ring]

  rw [← nB, nC]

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

def component (k : ℝ) (s h : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ) (x : PhasePoint) (a b t : ℝ) :=
  a * R (freq k s h) x.1 x.2.2.1 t + b * R (freq k s h) x.2.1 x.2.2.2 t

def row (k : ℝ) (h : ℝ) (R : ℝ → ℝ → ℝ → ℝ → ℝ) (x : PhasePoint) (a b : ℝ → ℝ → ℝ) (t : ℝ) :=
  component k 1 h R x (a 1 h) (b 1 h) t + component k (-1) h R x (a (-1) h) (b (-1) h) t

def spectralFlow (k : ℝ) (h : ℝ) : Flow := fun t x =>
  (row k h rotQ x (oa k) (om k) t, row k h rotQ x (om k) (mm k) t,
   row k h rotP x (oa k) (om k) t, row k h rotP x (om k) (mm k) t)


/-- §§2,6. The adjustable flow at the nominal coupling is the exact-return flow. -/
theorem spectralFlow_nominal (h : ℝ) : spectralFlow d h = P038Cert.spectralFlow h := rfl

/-- §§2,6. Stability at the nominal coupling is precisely fixed-pulse stability. -/
theorem stable_nominal (h : ℝ) : Stable d h ↔ P038Cert.Stable h := by
  exact and_iff_right (show 0 < d by norm_num [d])

private theorem modeODE (k : ℝ) (s h : ℝ) (hs : s = 1 ∨ s = -1) (hh : Stable k h)
    (x : PhasePoint) (t : ℝ) :
    let Q := component k s h rotQ x
    let P := component k s h rotP x
    let a := oa k s h
    let b := om k s h
    let c := mm k s h
    HasDerivAt (Q a b) (P a b t) t ∧ HasDerivAt (Q b c) (P b c t) t ∧
    HasDerivAt (P a b) (-(Q a b t + k*Q b c t)) t ∧
    HasDerivAt (P b c) (-(k*Q a b t + (1-2*h)*Q b c t)) t := by
  obtain ⟨hw,A,B,C,D⟩ := eigen k s h hs hh
  obtain ⟨q,p⟩ := rotation _ x.1 x.2.2.1 t hw
  obtain ⟨r,u⟩ := rotation _ x.2.1 x.2.2.2 t hw
  dsimp only
  refine ⟨(q.const_mul (oa k s h)).add (r.const_mul (om k s h)),
    (q.const_mul (om k s h)).add (r.const_mul (mm k s h)), ?_, ?_⟩
  · refine derivEq ((p.const_mul (oa k s h)).add (u.const_mul (om k s h))) ?_
    unfold component
    have hA : freq k s h ^ 2 * oa k s h = oa k s h + k * om k s h := A
    have hB : freq k s h ^ 2 * om k s h = om k s h + k * mm k s h := B
    calc
      -(oa k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
          om k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t +
          k * (om k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
            mm k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t)) =
          -((oa k s h + k * om k s h) * rotQ (freq k s h) x.1 x.2.2.1 t +
            (om k s h + k * mm k s h) * rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        ring
      _ = -(freq k s h ^ 2 * oa k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
            freq k s h ^ 2 * om k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        rw [hA, hB]
      _ = oa k s h * (-(freq k s h ^ 2) * rotQ (freq k s h) x.1 x.2.2.1 t) +
            om k s h * (-(freq k s h ^ 2) * rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        ring
  · refine derivEq ((p.const_mul (om k s h)).add (u.const_mul (mm k s h))) ?_
    unfold component
    have hC : freq k s h ^ 2 * om k s h = k * oa k s h + (1 - 2*h) * om k s h := C
    have hD : freq k s h ^ 2 * mm k s h = k * om k s h + (1 - 2*h) * mm k s h := D
    calc
      -(k * (oa k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
            om k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t) +
          (1 - 2*h) * (om k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
            mm k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t)) =
          -((k * oa k s h + (1 - 2*h) * om k s h) *
              rotQ (freq k s h) x.1 x.2.2.1 t +
            (k * om k s h + (1 - 2*h) * mm k s h) *
              rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        ring
      _ = -(freq k s h ^ 2 * om k s h * rotQ (freq k s h) x.1 x.2.2.1 t +
            freq k s h ^ 2 * mm k s h * rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        rw [hC, hD]
      _ = om k s h * (-(freq k s h ^ 2) * rotQ (freq k s h) x.1 x.2.2.1 t) +
            mm k s h * (-(freq k s h ^ 2) * rotQ (freq k s h) x.2.1 x.2.2.2 t) := by
        ring

/-- §2. Both normal modes together solve all four Hamilton equations at every real time. -/
theorem moving (k : ℝ) {h : ℝ} (hh : Stable k h) (x : PhasePoint) (t : ℝ) :
    Motion k h (fun s => spectralFlow k h s x) t := by
    obtain ⟨a,b,c,f⟩ := modeODE k 1 h (.inl rfl) hh x t
    obtain ⟨i,j,k,l⟩ := modeODE k (-1) h (.inr rfl) hh x t
    refine ⟨a.add i,b.add j,?_,?_⟩
    · refine derivEq (c.add k) ?_
      simp only [spectralFlow, row]
      ring
    · refine derivEq (f.add l) ?_
      simp only [spectralFlow, row]
      ring
private theorem proj_add (k : ℝ) (h : ℝ) (δ : ℝ) (v : ℝ → ℝ) :
    proj k 1 δ v h + proj k (-1) δ v h = δ := by
  unfold proj
  ring

/-- §2. The spectral propagator starts at the identity. -/
theorem flow_zero (k : ℝ) (h : ℝ) (x : PhasePoint) : spectralFlow k h 0 x = x := by
  have A : oa k 1 h + oa k (-1) h = 1 := by simpa [oa] using proj_add k h 1 id
  have B : om k 1 h + om k (-1) h = 0 := by simpa [om] using proj_add k h 0 (fun _ => k)
  have C : mm k 1 h + mm k (-1) h = 1 := by simpa [mm] using proj_add k h 1 (fun u => -u)
  have q (s a b : ℝ) : component k s h rotQ x a b 0 = a * x.1 + b * x.2.1 := by
    simp [component, rotQ]
  have p (s a b : ℝ) : component k s h rotP x a b 0 = a * x.2.2.1 + b * x.2.2.2 := by
    simp [component, rotP]
  simp only [spectralFlow, row]
  apply Prod.ext
  · rw [q 1 (oa k 1 h) (om k 1 h), q (-1) (oa k (-1) h) (om k (-1) h)]
    calc
      oa k 1 h * x.1 + om k 1 h * x.2.1 + (oa k (-1) h * x.1 + om k (-1) h * x.2.1)
          = (oa k 1 h + oa k (-1) h) * x.1 + (om k 1 h + om k (-1) h) * x.2.1 := by ring
      _ = x.1 := by rw [A, B]; ring
  · apply Prod.ext
    · rw [q 1 (om k 1 h) (mm k 1 h), q (-1) (om k (-1) h) (mm k (-1) h)]
      calc
        om k 1 h * x.1 + mm k 1 h * x.2.1 + (om k (-1) h * x.1 + mm k (-1) h * x.2.1)
            = (om k 1 h + om k (-1) h) * x.1 + (mm k 1 h + mm k (-1) h) * x.2.1 := by ring
        _ = x.2.1 := by rw [B, C]; ring
    · apply Prod.ext
      · rw [p 1 (oa k 1 h) (om k 1 h), p (-1) (oa k (-1) h) (om k (-1) h)]
        calc
          oa k 1 h * x.2.2.1 + om k 1 h * x.2.2.2 +
              (oa k (-1) h * x.2.2.1 + om k (-1) h * x.2.2.2)
              = (oa k 1 h + oa k (-1) h) * x.2.2.1 + (om k 1 h + om k (-1) h) * x.2.2.2 := by ring
          _ = x.2.2.1 := by rw [A, B]; ring
      · rw [p 1 (om k 1 h) (mm k 1 h), p (-1) (om k (-1) h) (mm k (-1) h)]
        calc
          om k 1 h * x.2.2.1 + mm k 1 h * x.2.2.2 +
              (om k (-1) h * x.2.2.1 + mm k (-1) h * x.2.2.2)
              = (om k 1 h + om k (-1) h) * x.2.2.1 + (mm k 1 h + mm k (-1) h) * x.2.2.2 := by ring
          _ = x.2.2.2 := by rw [B, C]; ring

/-- §§2,6. Symplecticity throughout and beyond the pulse. -/
theorem timed_symplectic (k : ℝ) {h : ℝ} (hh : Stable k h) (t : ℝ) (x y : PhasePoint) :
    symp (spectralFlow k h t x) (spectralFlow k h t y) = symp x y := by
  let f := fun s => symp (spectralFlow k h s x) (spectralFlow k h s y)
  have df (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨a,b,c,g⟩ := moving k hh x s
    obtain ⟨i,j,k,l⟩ := moving k hh y s
    convert (((a.mul k).add (b.mul l)).sub (c.mul i)).sub (g.mul j) using 1 <;> try rfl
    ring
  have eq (a b : ℝ) (hab : a < b) : f b = f a := by
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (fun s _ => (df s).continuousAt.continuousWithinAt) (fun s _ => df s)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  have e : f t = f 0 := by
    rcases lt_trichotomy t 0 with a|a|a
    · exact (eq _ _ a).symm
    · rw [a]
    · exact eq _ _ a
  simpa only [f,flow_zero k] using e

end P038Cert.Adjustable
