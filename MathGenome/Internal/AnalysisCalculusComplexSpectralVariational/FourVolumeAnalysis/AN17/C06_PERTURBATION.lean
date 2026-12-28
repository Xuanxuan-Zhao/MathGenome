import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17
universe u

private theorem lowerAdd {a b : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 c)) :
    liminf a atTop + c ≤ liminf (a + b) atTop := by
  -- First approach the liminf of the sum, then extract a limit for its first term.
  obtain ⟨p, hp, hpt⟩ := exists_seq_tendsto_liminf (u := a + b) (f := atTop)
  obtain ⟨q, hq, hqt⟩ := exists_seq_tendsto_liminf (u := a ∘ p) (f := atTop)
  have he : liminf (a ∘ p) atTop + c = liminf (a + b) atTop :=
    tendsto_nhds_unique (hq.add (hb.comp (hpt.comp hqt))) (hp.comp hqt)
  exact (add_le_add_left (hpt.liminf_le_liminf_comp (u := a)) c).trans_eq he

private theorem gammaAddAlong {X : Type u} [MetricSpace X]
    {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞} (hF : GammaConverges F L)
    (h : X → ℝ) (H : ℕ → X → ℝ)
    (ht : ∀ (x : X) (s : ℕ → X), Tendsto s atTop (𝓝 x) →
      Tendsto (fun j => H j (s j)) atTop (𝓝 (h x))) :
    GammaConverges (fun j x => F j x + ENNReal.ofReal (H j x))
      (fun x => L x + ENNReal.ofReal (h x)) := by
  intro x
  constructor
  · intro s hs
    exact (add_le_add_left ((hF x).1 s hs) _).trans
      (lowerAdd (a := fun j => F j (s j)) (ENNReal.tendsto_ofReal (ht x s hs)))
  · obtain ⟨s, hs⟩ := (hF x).2
    exact ⟨s, hs.1, ((recoveryEnergyTendsto hF hs).add
      (ENNReal.tendsto_ofReal (ht x s hs.1))).limsup_eq.le⟩

theorem gammaAddContinuous :
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ h : X → ℝ, Continuous h → (∀ x, 0 ≤ h x) →
      GammaConverges (fun j x => F j x + ENNReal.ofReal (h x))
        (fun x => L x + ENNReal.ofReal (h x)) := by
  intro X inst F L hF h hc _
  exact gammaAddAlong hF h (fun _ => h) fun x _ hs => (hc.tendsto x).comp hs

theorem gammaAddUniformOnCompacts :
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ (h : X → ℝ) (H : ℕ → X → ℝ),
      Continuous h → (∀ x, 0 ≤ h x) → (∀ j, Continuous (H j)) → (∀ j x, 0 ≤ H j x) →
      (∀ K : Set X, IsCompact K → TendstoUniformlyOn H h atTop K) →
      GammaConverges (fun j x => F j x + ENNReal.ofReal (H j x))
        (fun x => L x + ENNReal.ofReal (h x)) := by
  intro X inst F L hF h H hc _ _ _ hu
  apply gammaAddAlong hF h H
  intro x s hs
  apply (hu _ hs.isCompact_insert_range).tendsto_comp hc.continuousWithinAt
  exact tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun j =>
    Set.mem_insert_of_mem _ (Set.mem_range_self j)⟩

theorem gammaOfUniformError :
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ (G : ℕ → X → ℝ≥0∞) (ε : ℕ → ℝ),
      Antitone ε → Tendsto ε atTop (𝓝 0) →
      (∀ j x, F j x ≤ G j x + ENNReal.ofReal (ε j)) →
      (∀ j x, G j x ≤ F j x + ENNReal.ofReal (ε j)) →
      GammaConverges G L := by
  intro X inst F L hF G ε _ hε hFG hGF x
  let e := fun j => ENNReal.ofReal (ε j)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hε
  constructor
  · intro s hs
    apply ((hF x).1 s hs).trans
    apply le_trans _ (ENNReal.liminf_add_of_right_tendsto_zero he (fun j => G j (s j))).le
    exact liminf_le_liminf (Eventually.of_forall fun j => hFG j (s j))
  · obtain ⟨s, hs⟩ := (hF x).2
    refine ⟨s, hs.1, le_trans ?_ hs.2⟩
    apply le_trans _ (ENNReal.limsup_add_of_right_tendsto_zero he (fun j => F j (s j))).le
    exact limsup_le_limsup (Eventually.of_forall fun j => hGF j (s j))

end FourVolumeAnalysis.AN17
