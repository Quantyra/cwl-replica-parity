import Hamilton

/-! Scope — §§2–3 and 5. Read the four real 2×2 blocks in mode order
from the terminal map. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
namespace P038Cert

structure Quad where
  qq : ℝ
  qp : ℝ
  pq : ℝ
  pp : ℝ

def sample (M : PhasePoint → PhasePoint) (q p : PhasePoint → ℝ)
    (u v : PhasePoint) : Quad := ⟨q (M u), q (M v), p (M u), p (M v)⟩

def aaBlock (M : PhasePoint → PhasePoint) :=
  sample M Prod.fst (fun x => x.2.2.1) (1,0,0,0) (0,0,1,0)
def amBlock (M : PhasePoint → PhasePoint) :=
  sample M Prod.fst (fun x => x.2.2.1) (0,1,0,0) (0,0,0,1)
def maBlock (M : PhasePoint → PhasePoint) :=
  sample M (fun x => x.2.1) (fun x => x.2.2.2) (1,0,0,0) (0,0,1,0)
def mmBlock (M : PhasePoint → PhasePoint) :=
  sample M (fun x => x.2.1) (fun x => x.2.2.2) (0,1,0,0) (0,0,0,1)

def spectralBlock (δ : ℝ) (v : ℝ → ℝ) (h : ℝ) : Quad :=
  let term := fun (R : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ) =>
    proj 1 δ v h * R (freq 1 h) q p pulseT +
    proj (-1) δ v h * R (freq (-1) h) q p pulseT
  ⟨term rotQ 1 0, term rotQ 0 1, term rotP 1 0, term rotP 0 1⟩

/-- §2. The 16 entries of the terminal canonical matrix, in four mode blocks. -/
theorem terminal_blocks (h : ℝ) :
    let M := spectralFlow h pulseT
    aaBlock M = spectralBlock 1 id h ∧
    amBlock M = spectralBlock 0 (fun _ => d) h ∧
    maBlock M = spectralBlock 0 (fun _ => d) h ∧
    mmBlock M = spectralBlock 1 (fun u => -u) h := by
  simp [aaBlock, amBlock, maBlock, mmBlock, sample, spectralFlow, row, component,
    spectralBlock, oa, om, mm, rotQ, rotP]

end P038Cert
