import HamiltonModes
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Scope — §2. Symplectic conservation and uniqueness at the pulse endpoint. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

def symp (x y : PhasePoint) :=
  x.1*y.2.2.1 + x.2.1*y.2.2.2 - x.2.2.1*y.1 - x.2.2.2*y.2.1

private theorem conserve {h : ℝ} {x y : ℝ → PhasePoint}
    (X : ∀ t ∈ Set.Icc 0 pulseT, Motion h x t)
    (Y : ∀ t ∈ Set.Icc 0 pulseT, Motion h y t) :
    symp (x pulseT) (y pulseT) = symp (x 0) (y 0) := by
  let f := fun t => symp (x t) (y t)
  have df (t) (ht : t ∈ Set.Icc 0 pulseT) : HasDerivAt f 0 t := by
    obtain ⟨a,b,c,g⟩ := X t ht
    obtain ⟨i,j,k,l⟩ := Y t ht
    convert (((a.mul k).add (b.mul l)).sub (c.mul i)).sub (g.mul j) using 1 <;> try rfl
    ring
  have pos : 0 < pulseT := by unfold pulseT; positivity
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) pos
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => df t (Set.Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr pos.ne'))

/-- §2. The terminal matrix preserves the canonical symplectic form. -/
theorem terminal_symplectic {h : ℝ} {U : Flow} (sol : PulseODE h U) (x y : PhasePoint) :
    symp (U pulseT x) (U pulseT y) = symp x y := by
  simpa only [sol.1, id_eq] using conserve (x := fun s => U s x) (y := fun s => U s y)
    (sol.2 x) (sol.2 y)

/-- §2. Pair against time-translated normal modes to identify every terminal map. -/
theorem terminal_unique {h : ℝ} (hh : Stable h) {U : Flow} (sol : PulseODE h U) :
    U pulseT = spectralFlow h pulseT := by
  funext x
  have test (y : PhasePoint) :
      symp (U pulseT x) y = symp (spectralFlow h pulseT x) y := by
    let z := fun s => spectralFlow h (s-pulseT) y
    have dz (t) (_ : t ∈ Set.Icc 0 pulseT) : Motion h z t := by
      have translate {f : ℝ → ℝ} {v : ℝ} (df : HasDerivAt f v (t-pulseT)) :
          HasDerivAt (fun s => f (s-pulseT)) v t := by
        simpa only [mul_one, Function.comp_def] using
          df.comp t ((hasDerivAt_id' t).sub_const pulseT)
      obtain ⟨a,b,c,g⟩ := moving hh y (t-pulseT)
      exact ⟨translate a, translate b, translate c, translate g⟩
    have zT : z pulseT = y := by
      change spectralFlow h (pulseT-pulseT) y = y
      rw [sub_self, flow_zero]
    have e := conserve (x := fun s => U s x) (y := z) (sol.2 x) dz
    have r := conserve (x := fun s => spectralFlow h s x) (y := z)
      ((spectral_solution hh).2 x) dz
    change symp (U pulseT x) (z pulseT) = symp (U 0 x) (z 0) at e
    change symp (spectralFlow h pulseT x) (z pulseT) =
      symp (spectralFlow h 0 x) (z 0) at r
    rw [zT, sol.1, id_eq] at e
    rw [zT, flow_zero] at r
    exact e.trans r.symm
  have a := test (0,0,1,0)
  have b := test (0,0,0,1)
  have c := test (1,0,0,0)
  have g := test (0,1,0,0)
  simp [symp] at a b c g
  exact Prod.ext a (Prod.ext b (Prod.ext c g))

end P038Cert
