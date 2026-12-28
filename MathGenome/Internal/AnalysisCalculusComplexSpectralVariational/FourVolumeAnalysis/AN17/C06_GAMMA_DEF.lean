import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17

def IsRecovery {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (G : X → ℝ≥0∞) (x : X) (s : ℕ → X) : Prop :=
  Tendsto s atTop (𝓝 x) ∧ limsup (fun j => F j (s j)) atTop ≤ G x

def GammaConverges {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (G : X → ℝ≥0∞) : Prop :=
  ∀ x : X, (∀ s : ℕ → X, Tendsto s atTop (𝓝 x) →
    G x ≤ liminf (fun j => F j (s j)) atTop) ∧ ∃ s, IsRecovery F G x s


theorem recoveryEnergyTendsto {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞}
    {G : X → ℝ≥0∞} {x : X} {s : ℕ → X} (h : GammaConverges F G)
    (hs : IsRecovery F G x s) :
    Tendsto (fun j => F j (s j)) atTop (𝓝 (G x)) :=
  tendsto_of_le_liminf_of_limsup_le ((h x).1 s hs.1) hs.2

theorem shiftInequalities (b : ℝ) (a : EReal) (v : ℕ → EReal)
    (ha : ↑b ≤ a) (hv : ∀ j, ↑b ≤ v j) :
    ((a ≤ liminf v atTop) ↔
      (a - ↑b).toENNReal ≤ liminf (fun j => (v j - ↑b).toENNReal) atTop) ∧
    ((limsup v atTop ≤ a) ↔
      limsup (fun j => (v j - ↑b).toENNReal) atTop ≤ (a - ↑b).toENNReal) := by
  let f := fun x : EReal => (x - ↑b).toENNReal
  have hm : Monotone f := fun _ _ h =>
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub h le_rfl)
  have hc : Continuous f := by
    apply EReal.continuous_toENNReal.comp (f := fun x : EReal => x - ↑b)
    rw [continuous_iff_continuousAt]
    intro x
    exact (EReal.continuousAt_add (p := (x, -(b : EReal)))
      (.inr (by simp)) (.inr (by simp))).comp (f := fun z : EReal => (z, -(b : EReal)))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  have restore (x : EReal) (hx : ↑b ≤ x) : (f x : EReal) + ↑b = x := by
    have hn : 0 ≤ x - ↑b :=
      (EReal.sub_nonneg (.inr (by simp)) (.inr (by simp))).mpr hx
    unfold f
    rw [EReal.coe_toENNReal hn, EReal.sub_add_cancel]
  have compare {x y : EReal} (hx : ↑b ≤ x) (hy : ↑b ≤ y) :
      x ≤ y ↔ f x ≤ f y := by
    refine ⟨fun h => hm h, fun h => ?_⟩
    exact (restore x hx) ▸ (restore y hy) ▸
      add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) (b : EReal)
  have hi : ↑b ≤ liminf v atTop := le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hv)
  have hs : ↑b ≤ limsup v atTop := hi.trans liminf_le_limsup
  change (a ≤ liminf v atTop ↔ f a ≤ liminf (f ∘ v) atTop) ∧
    (limsup v atTop ≤ a ↔ limsup (f ∘ v) atTop ≤ f a)
  rw [← hm.map_liminf_of_continuousAt v hc.continuousAt,
    ← hm.map_limsup_of_continuousAt v hc.continuousAt]
  exact ⟨compare ha hi, compare hs ha⟩

end FourVolumeAnalysis.AN17
