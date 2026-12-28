import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GammaBounds

open Filter Metric
open scoped Topology ENNReal

noncomputable section
namespace FourVolumeAnalysis.AN17
universe u

def gammaBallInf {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (x : X) (r : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ y ∈ ball x r, F j y

def gammaLower {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, liminf (gammaBallInf F x r) atTop

def gammaUpper {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, limsup (gammaBallInf F x r) atTop

variable {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)

theorem gammaLower_le_upper : gammaLower F ≤ gammaUpper F :=
  fun _ => iSup_mono fun _ => iSup_mono fun _ => liminf_le_limsup

private theorem eventually_ballInf_le {x : X} {s : ℕ → X}
    (hs : Tendsto s atTop (𝓝 x)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop, gammaBallInf F x r j ≤ F j (s j) := by
  filter_upwards [hs (ball_mem_nhds x hr)] with j hj
  exact iInf₂_le (s j) hj

theorem gammaLower_le_liminf {x : X} {s : ℕ → X} (hs : Tendsto s atTop (𝓝 x)) :
    gammaLower F x ≤ liminf (fun j => F j (s j)) atTop :=
  iSup₂_le fun _ hr => liminf_le_liminf (eventually_ballInf_le F hs hr)

theorem gammaUpper_le_limsup {x : X} {s : ℕ → X} (hs : Tendsto s atTop (𝓝 x)) :
    gammaUpper F x ≤ limsup (fun j => F j (s j)) atTop :=
  iSup₂_le fun _ hr => limsup_le_limsup (eventually_ballInf_le F hs hr)

private theorem lsc_of_monotone_limit (L : (ℕ → ℝ≥0∞) → ℝ≥0∞) (hL : Monotone L) :
    LowerSemicontinuous (fun x => ⨆ r : ℝ, ⨆ _ : 0 < r, L (gammaBallInf F x r)) := by
  intro x a ha
  obtain ⟨r, h⟩ := lt_iSup_iff.mp ha
  obtain ⟨hr, hval⟩ := lt_iSup_iff.mp h
  filter_upwards [ball_mem_nhds x hr] with z hz
  obtain ⟨t, ht, hsub⟩ := exists_ball_subset_ball hz
  have hinf : gammaBallInf F x r ≤ gammaBallInf F z t := by
    intro j
    exact le_iInf₂ fun y hy => iInf₂_le y (hsub hy)
  exact lt_of_lt_of_le hval ((hL hinf).trans (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))

theorem lowerSemicontinuous_gammaLower : LowerSemicontinuous (gammaLower F) :=
  lsc_of_monotone_limit F (fun v => liminf v atTop)
    (fun _ _ h => liminf_le_liminf (.of_forall h))

theorem lowerSemicontinuous_gammaUpper : LowerSemicontinuous (gammaUpper F) :=
  lsc_of_monotone_limit F (fun v => limsup v atTop)
    (fun _ _ h => limsup_le_limsup (.of_forall h))

/-- The sequential form of lower semicontinuity used in Chapter 5. -/
theorem gammaEnvelopes_sequential_lsc {x : X} {s : ℕ → X} (hs : Tendsto s atTop (𝓝 x)) :
    gammaLower F x ≤ liminf (gammaLower F ∘ s) atTop ∧
    gammaUpper F x ≤ liminf (gammaUpper F ∘ s) atTop :=
  ⟨((lowerSemicontinuous_gammaLower F).le_liminf x).trans hs.liminf_le_liminf_comp,
   ((lowerSemicontinuous_gammaUpper F).le_liminf x).trans hs.liminf_le_liminf_comp⟩

end FourVolumeAnalysis.AN17
