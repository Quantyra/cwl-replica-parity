import Blocks

/-! Scope — §§2 and 5. Canonical to Bogoliubov basis change. -/
set_option Elab.async false
noncomputable section
namespace P038Cert

/-- Free scales x,y on output and input. e selects number (+1) or pair (-1),
and t selects the entry (+1) or its conjugate (-1). -/
def bog (Q : Quad) (x y e t : ℝ) : ℂ :=
  ((Q.qq*(x/y) + e*Q.pp*(y/x))/2 : ℝ) +
  Complex.I * (t : ℂ) * ((Q.pq/(x*y) - e*Q.qp*(x*y))/2 : ℝ)

private theorem changeBasis (δ : ℝ) (v x y : ℝ → ℝ) (e t h : ℝ)
    (diag : δ * (x h / y h + e * (y h / x h)) = δ * (1+e)) :
    bog (spectralBlock δ v h) (x h) (y h) e t = entry δ v x y e t h := by
  unfold bog entry
  rw [← Complex.ofReal_add]
  congr 1
  · congr 1
    simp only [spectralBlock, rotQ, rotP, both, block, cc, zeroRow, proj]
    linear_combination diag / 2
  · congr 2
    simp only [spectralBlock, rotQ, rotP, both, block, ff, kk, zeroRow, div_eq_mul_inv,
      mul_inv_rev]
    ring

/-- §§2 and 5. All number, pair and conjugate entries used in DynamicsModes. -/
theorem terminal_bog {h : ℝ} (hs : scaleM h ≠ 0) (e t : ℝ) :
    let M := spectralFlow h pulseT
    bog (aaBlock M) 1 1 e t = optical e t h ∧
    bog (amBlock M) 1 (scaleM h) e t = cross e t h ∧
    bog (maBlock M) (scaleM h) 1 e t = reverseCross e t h ∧
    bog (mmBlock M) (scaleM h) (scaleM h) e t = mechanical e t h := by
  obtain ⟨a,b,c,g⟩ := terminal_blocks h
  dsimp only
  rw [a,b,c,g]
  exact ⟨changeBasis 1 id unitScale unitScale e t h (by simp [unitScale]),
    changeBasis 0 _ unitScale scaleM e t h (by simp),
    changeBasis 0 _ scaleM unitScale e t h (by simp),
    changeBasis 1 _ scaleM scaleM e t h (by simp [div_self hs])⟩

end P038Cert