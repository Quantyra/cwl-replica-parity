import Canonical
import Taylor


/-! Scope — §§2–5. The physical kernel identification from quadratic propagation
([5] and the boundary convention of [1]) is an explicit input. All limits
and the passive comparison below are mathematical consequences.
The entire external formula is transcribed in gaussianOf, including
C = |Δ|^(-1/2) with phases suppressed. Choosing gaussianOf itself
inhabits both GaussianIdentification and Replica.Conversion. This algebraic witness does not prove physical identification.
Trajectory and four-label conversion are specified separately. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert


structure KernelData where
  A : ℂ
  B : ℂ
  D : ℂ
  Bo : ℂ
  Do : ℂ
  C : ℂ

def spectralData (h : ℝ) : KernelData :=
  ⟨pairA h, swapB h, pairD h, brightB h, brightD h, pref h⟩

def KernelData.bright (g : KernelData) (n : ℕ) :=
  g.C * brightCorrection (diagonal g.A (g.Bo - 1) g.Do) n

def KernelData.darkPort (g : KernelData) (h : ℝ) :=
  dark g.A g.B g.D g.C (scaleM h)

/-- §5. At fixed small positive shift the dark and bright weights converge
and their quotient tends to the function expanded in ratio_expansion. -/
theorem spectral_ratio :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), let g := spectralData h
      0 < ratio h ∧ Tendsto (weight (g.darkPort h)) atTop (𝓝 (ratio h)) ∧
      Tendsto (weight g.bright) atTop (𝓝 1) ∧
      Tendsto (fun n => weight (g.darkPort h) n / weight g.bright n) atTop (𝓝 (ratio h)) := by
  filter_upwards [spectral_endpoints, ordered_roots, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with h ep gap hp hu
  obtain ⟨root, slope, gap⟩ := gap
  change 0 < h at hp
  have plus : swapB h + h * slopeRoot h = (h:ℂ) * major h := by
    rw [major, mul_add, slope]
  have minus : swapB h - h * slopeRoot h = (h:ℂ) * minor h := by
    rw [minor, mul_sub, slope]
  have sep : ‖swapB h - h * slopeRoot h‖ < ‖swapB h + h * slopeRoot h‖ := by
    rw [plus, minus, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_lt_mul_of_pos_left gap hp
  have td := dark_limit _ _ _ _ _ (scaleM h) ep.1 root sep
  have eq : ‖(scaleM h : ℂ)‖^2 * ‖swapB h + h * slopeRoot h‖^2 /
      Real.exp 1^2 = ratio h := by
    rw [plus, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, ratio, ratioBase]
    ring
  rw [eq] at td
  have tb := ep.2.2.2.1
  refine ⟨?_, td, tb, ?_⟩
  · rw [← eq]
    have hs : 0 < 1 - 2*h := by linarith
    have hk : 0 < scaleM h := by unfold scaleM; positivity
    have hn := (norm_nonneg _).trans_lt sep
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    positivity
  · have tq := td.div tb one_ne_zero
    rw [div_one] at tq
    exact tq



/-- §2, [5]. Phase-fixed Gaussian conversion of an arbitrary canonical map.
The inverse conjugated number matrix supplies the exchange entries. -/
def gaussianOf (h : ℝ) (M : PhasePoint → PhasePoint) : KernelData :=
  let a := bog (aaBlock M) 1 1
  let b := bog (amBlock M) 1 (scaleM h)
  let c := bog (maBlock M) (scaleM h) 1
  let m := bog (mmBlock M) (scaleM h) (scaleM h)
  let Δ := a 1 (-1) * m 1 (-1) - b 1 (-1) * c 1 (-1)
  ⟨(b 1 (-1) * c (-1) (-1) - m 1 (-1) * a (-1) (-1)) / Δ,
    -b 1 (-1) / Δ,
    (m (-1) 1 * a 1 (-1) - c (-1) 1 * b 1 (-1)) / Δ,
    m 1 (-1) / Δ,
    (a (-1) 1 * m 1 (-1) - b (-1) 1 * c 1 (-1)) / Δ,
    ↑(Real.sqrt ‖Δ‖)⁻¹⟩

/-- §§2–5. The spectral kernel follows from the actual terminal quadratures. -/
theorem terminal_kernel {h : ℝ} (hs : scaleM h ≠ 0) :
    gaussianOf h (spectralFlow h pulseT) = spectralData h := by
  obtain ⟨a,b,c,m⟩ := terminal_bog hs 1 (-1)
  obtain ⟨u,_,v,_⟩ := terminal_bog hs (-1) (-1)
  obtain ⟨r,s,t,w⟩ := terminal_bog hs (-1) 1
  unfold gaussianOf
  dsimp only
  rw [a,b,c,m,u,v,r,s,t,w]
  rfl

/-- [5]. Only the quantum conversion rule, independent of the pulse and ODE. -/
def GaussianIdentification (readout : ℝ → (PhasePoint → PhasePoint) → KernelData) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ M : PhasePoint → PhasePoint,
    (∀ x y, symp (M x) (M y) = symp x y) → readout h M = gaussianOf h M

/-- §§2–5. Conditional pulse theorem for any family solving Hamilton's equations. -/
theorem pulse_endpoints (readout : ℝ → (PhasePoint → PhasePoint) → KernelData)
    (kernelIdentification : GaussianIdentification readout)
    (U : ℝ → Flow) (evolution : ∀ᶠ h in 𝓝[>] (0 : ℝ), PulseODE h (U h)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), let g := readout h (U h pulseT)
      (¬ ∃ L, Tendsto (weight (vacuum g.A g.C)) atTop (𝓝 L)) ∧
      Tendsto (fun m => weight (vacuum g.A g.C) (2*m)) atTop (𝓝 (‖g.A‖ / Real.exp 1)) ∧
      0 < ‖g.A‖ / Real.exp 1 ∧ 0 < ratio h ∧
      Tendsto (weight (g.darkPort h)) atTop (𝓝 (ratio h)) ∧
      Tendsto (weight g.bright) atTop (𝓝 1) ∧
      Tendsto (fun n => weight (g.darkPort h) n / weight g.bright n) atTop (𝓝 (ratio h)) := by
  filter_upwards [kernelIdentification, evolution, spectral_endpoints, spectral_ratio,
    stable_near.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h ident sol ep limits hh hu
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  rw [ident _ (terminal_symplectic sol), terminal_unique hh sol, terminal_kernel hs]
  exact ⟨ep.2.2.1, sharp_even_limit _ _ ep.1,
    div_pos (norm_pos_iff.mpr ep.2.1) (Real.exp_pos _), limits⟩

/-- §§2–5. For the constructed pulse the only input is Gaussian conversion [5]. -/
theorem spectral_pulse_endpoints (readout : ℝ → (PhasePoint → PhasePoint) → KernelData)
    (kernelIdentification : GaussianIdentification readout) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), let g := readout h (spectralFlow h pulseT)
      (¬ ∃ L, Tendsto (weight (vacuum g.A g.C)) atTop (𝓝 L)) ∧
      Tendsto (fun m => weight (vacuum g.A g.C) (2*m)) atTop (𝓝 (‖g.A‖ / Real.exp 1)) ∧
      0 < ‖g.A‖ / Real.exp 1 ∧ 0 < ratio h ∧
      Tendsto (weight (g.darkPort h)) atTop (𝓝 (ratio h)) ∧
      Tendsto (weight g.bright) atTop (𝓝 1) ∧
      Tendsto (fun n => weight (g.darkPort h) n / weight g.bright n) atTop (𝓝 (ratio h)) :=
  pulse_endpoints readout kernelIdentification spectralFlow
    ((stable_near.filter_mono nhdsWithin_le_nhds).mono fun _ hh => spectral_solution hh)

/-- §3. Intertwining total parity for a fixed symmetric output channel. -/
def PreservesParity (K : ℕ → ℂ) (input output : ℕ → ℕ) :=
  ∀ n, (-1 : ℂ)^(output n) * K n = (-1 : ℂ)^(input n) * K n

/-- §3. Abstract corollary of parity intertwining. Even occupation per line forbids all odd sectors. -/
theorem symmetric_parity (K : ℕ → ℂ) (a b : ℕ) (he : Even (a+b))
    (hp : PreservesParity K id (fun n => (a+b)*n)) (n : ℕ) (hn : Odd n) :
    K n = 0 := by
  have e := hp n
  simp only [id_eq, pow_mul, he.neg_one_pow, one_pow, hn.neg_one_pow,
    one_mul, neg_one_mul] at e
  linear_combination e / 2

/-- §3. Abstract corollary of parity intertwining. One collective photon has no vacuum component at any sector size. -/
theorem collective_parity (K : ℕ → ℂ)
    (hp : PreservesParity K (fun _ => 1) (fun _ => 0)) (n : ℕ) : K n = 0 := by
  have e := hp n
  simp only [pow_zero, pow_one, one_mul, neg_one_mul] at e
  linear_combination e / 2

def collectiveChannel (z : ℂ) (n : ℕ) :=
  (∑ i : Fin n, ∑ j : Fin n, if i = j then z else 0) / (n : ℂ)

def lineChannel (z : ℂ) (n : ℕ) := ∏ _i : Fin n, z

/-- §3. Normalized double sum and independent product for a passive channel. -/
theorem passive_channels (z : ℂ) (hz : 0 < ‖z‖^2) :
    (∀ n : ℕ, 0 < n → collectiveChannel z n = z ∧ lineChannel z n = z^n ∧
      weight (lineChannel z) n = ‖z‖^2) ∧
    Tendsto (weight (collectiveChannel z)) atTop (𝓝 1) ∧
    Tendsto (weight (lineChannel z)) atTop (𝓝 (‖z‖^2)) := by
  have eq (n : ℕ) (hn : 0 < n) : collectiveChannel z n = z := by
    have ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [collectiveChannel, mul_div_cancel_left₀ _ ne]
  have line (n : ℕ) : lineChannel z n = z^n := by simp [lineChannel]
  have w (n : ℕ) (hn : 0 < n) : weight (lineChannel z) n = ‖z‖^2 := by
    have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [weight, line, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _),
      mul_div_cancel₀ _ ne, Real.rpow_two]
  have pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e
    rw [← e] at hz
    norm_num at hz)
  refine ⟨fun n hn => ⟨eq n hn, line n, w n hn⟩,
    bounded_amplitude_weight_limit _ _ _ pos pos ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [eq n hn]
    exact ⟨le_rfl, le_rfl⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (w n hn).symm

/-- §3. Numerical corollary of passive_channels. The passive 3/4–1/4 example after normalizing the limiting weights. -/
theorem passive_counterexample (u v : ℂ) (hu : ‖u‖^2 = 3/4) (hv : ‖v‖^2 = 1/4) :
    Tendsto (weight (collectiveChannel u)) atTop (𝓝 1) ∧
    Tendsto (weight (collectiveChannel v)) atTop (𝓝 1) ∧
    Tendsto (weight (lineChannel u)) atTop (𝓝 (3/4)) ∧
    Tendsto (weight (lineChannel v)) atTop (𝓝 (1/4)) ∧
    ‖u‖^2/(‖u‖^2+‖v‖^2) = 3/4 ∧
    ‖v‖^2/(‖u‖^2+‖v‖^2) = 1/4 := by
  obtain ⟨_,cu,lu⟩ := passive_channels u (by rw [hu]; norm_num)
  obtain ⟨_,cv,lv⟩ := passive_channels v (by rw [hv]; norm_num)
  rw [hu] at lu
  rw [hv] at lv
  exact ⟨cu,cv,lu,lv,by norm_num [hu,hv],by norm_num [hu,hv]⟩


def returnShare (channel : ℂ → ℕ → ℂ) (u v : ℂ) (n : ℕ) :=
  weight (channel u) n / (weight (channel u) n + weight (channel v) n)

/-- §3. Explicit passive witness with different normalized return limits. -/
theorem passive_witness :
    ∃ u v : ℂ, ‖u‖^2 = 3/4 ∧ ‖v‖^2 = 1/4 ∧
      Tendsto (returnShare collectiveChannel u v) atTop (𝓝 (1/2)) ∧
      Tendsto (returnShare lineChannel u v) atTop (𝓝 (3/4)) := by
  let u : ℂ := ↑(Real.sqrt (3/4))
  let v : ℂ := ↑(Real.sqrt (1/4))
  have hu : ‖u‖^2 = 3/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have hv : ‖v‖^2 = 1/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  obtain ⟨cu,cv,lu,lv,_⟩ := passive_counterexample u v hu hv
  refine ⟨u,v,hu,hv,?_,?_⟩
  · have t := cu.div (cu.add cv) (by norm_num)
    norm_num at t
    exact t
  · have t := lu.div (lu.add lv) (by norm_num)
    norm_num at t
    exact t

end P038Cert
