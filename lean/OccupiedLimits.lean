import PhysicalAssembly
import OccupiedDerivative

/-! Scope — §5. Fixed-shift limits and their ratio for derivatives of
the physical occupied tensor kernels. The size-zero value is immaterial
to the filters at infinity. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset Filter Topology

def darkDerivative (r : Reader) (h : ℝ) (n : ℕ) :=
  if hn : 0 < n then
    mixed univ.toList
      (occupiedKernel (physicalFrame hn) (endpoint r h) (endpoint r 0) (scaleM h))
  else 0

def brightDerivative (r : Reader) (h : ℝ) (n : ℕ) :=
  if hn : 0 < n then
    mixed univ.toList (occupiedKernel (physicalFrame hn)
      (opticalData (endpoint r h)) (opticalData (endpoint r 0)) 1)
  else 0

/-- §5. The actual mechanical derivative equals the diagonal expression,
with exactly one mechanical metric factor per outgoing label. -/
theorem mechanical_width_power {r : Reader} (rule : Conversion r) (h : ℝ)
    (n : ℕ) (hn : 0 < n) :
    let g := endpoint r h
    darkDerivative r h n =
      prefactor g (endpoint r 0) n * (scaleM h : ℂ)^n * n.factorial / (n:ℂ)^n *
        diagonal g.A g.B g.D n := by
  rw [darkDerivative,dite_eq_left hn,(assembled_occupied_derivatives rule h hn (physicalFrame hn)).1]
  unfold mechanicalSector
  dsimp only
  rw [contract_eq]
  exact mechanical_labels _ _ _ _ _ _

/-- §5. The optical derivative produces the falling-factorial correction
sum from the matched identity expansion. -/
theorem optical_matched_correction {r : Reader} (rule : Conversion r) (h : ℝ)
    (n : ℕ) (hn : 0 < n) :
    let g := endpoint r h
    brightDerivative r h n =
      prefactor g (endpoint r 0) n * brightCorrection (diagonal g.A (g.Bo-1) g.Do) n := by
  rw [brightDerivative,dite_eq_left hn,(assembled_occupied_derivatives rule h hn (physicalFrame hn)).2]
  unfold opticalSector
  dsimp only
  simp_rw [contract_eq]
  rw [← optical_labels]
  rfl

/-- §5. Both physical occupied derivatives have rooted limits, and their
ratio tends to the strictly positive dark weight at each small fixed shift. -/
theorem analytic_sector_limits {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      0 < ratio h ∧
      Tendsto (weight (brightDerivative r h)) atTop (𝓝 1) ∧
      Tendsto (weight (darkDerivative r h)) atTop (𝓝 (ratio h)) ∧
      Tendsto (fun n => weight (darkDerivative r h) n / weight (brightDerivative r h) n)
        atTop (𝓝 (ratio h)) := by
  filter_upwards [sector_limits rule] with h e
  obtain ⟨_,_,_,pos,b,m,q⟩ := e
  have he : ∀ᶠ n in atTop, darkDerivative r h n = mechanicalSector r h n ∧
      brightDerivative r h n = opticalSector r h n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [darkDerivative,brightDerivative,dite_eq_left hn,dite_eq_left hn]
    exact assembled_occupied_derivatives rule h hn (physicalFrame hn)
  refine ⟨pos, b.congr' ?_, m.congr' ?_, q.congr' ?_⟩
  · filter_upwards [he] with n hn
    simp [weight, hn.2]
  · filter_upwards [he] with n hn
    simp [weight, hn.1]
  · filter_upwards [he] with n hn
    simp [weight, hn.1, hn.2]
end P038Cert

