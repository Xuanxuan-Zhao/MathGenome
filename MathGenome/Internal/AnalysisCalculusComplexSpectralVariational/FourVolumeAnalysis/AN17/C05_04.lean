import Mathlib.Tactic.FieldSimp
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DescentField
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BoundedFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

open Set
namespace FourVolumeAnalysis.AN17

private lemma energyBounds (E D : ℝ → ℝ) (c δ σ : ℝ) (hd : 0 < δ) (hs : 0 < σ)
    (der : ∀ t, 0 ≤ t → HasDerivAt E (D t) t)
    (dec : ∀ t, D t ≤ 0) (fast : ∀ t, |E t - c| ≤ δ → D t ≤ -(σ / 2)) :
    (∀ t, 0 ≤ t → E t ≤ E 0) ∧
    (E 0 ≤ c + δ / 2 → E (2 * δ / σ) ≤ c - δ / 2) := by
  have bound {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
      (hk : ∀ t ∈ Ioo a b, D t ≤ k) : E b - E a ≤ k * (b - a) := by
    rcases hab.eq_or_lt with rfl | h
    · simp
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope E D h
      (fun s hmem => (der s (ha.trans hmem.1)).continuousAt.continuousWithinAt)
      (fun s hmem => der s (ha.trans hmem.1.le))
    exact (div_le_iff₀ (sub_pos.mpr h)).mp (he ▸ hk t ht : (E b - E a) / (b - a) ≤ k)
  have anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : E b ≤ E a := by
    have h := bound ha hab (fun t _ => dec t)
    simpa using h
  refine ⟨fun _ ht => anti le_rfl ht, ?_⟩
  intro h0
  by_contra! hlast
  -- If the endpoint misses the target, the entire segment stays in the inner band.
  have hT : 0 < 2 * δ / σ := div_pos (by linarith) hs
  have drop := bound le_rfl hT.le (k := -(σ / 2)) (by
    intro t ht
    apply fast
    have hi := anti le_rfl ht.1.le
    have lo := anti ht.1.le ht.2.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have heq : -(σ / 2) * (2 * δ / σ - 0) = -δ := by
    rw [sub_zero]
    field_simp
  rw [heq] at drop
  linarith

theorem quantitativeDeformation :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (J : X → ℝ) (_ : ContDiff ℝ 1 J)
    (c δ σ : ℝ) (_ : 0 < δ) (_ : 0 < σ)
    (_ : ∀ x, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖),
    ∃ η : ℝ × X → X, ContinuousOn η (Icc 0 (2 * δ / σ) ×ˢ univ) ∧
      (∀ x, η (0, x) = x) ∧
      (∀ t ∈ Icc 0 (2 * δ / σ), ∀ x,
        (3 * δ / 2 ≤ |J x - c| → η (t, x) = x) ∧
        ‖η (t, x) - x‖ ≤ t ∧ J (η (t, x)) ≤ J x) ∧
      ∀ x, J x ≤ c + δ / 2 → J (η (2 * δ / σ, x)) ≤ c - δ / 2 := by
  intro X _ _ _ _ J hJ c δ σ hd hs hband
  obtain ⟨W, hl, hw⟩ := descentField J hJ c δ σ hd hs hband
  obtain ⟨F, hc, hf⟩ := boundedFlow W hl (fun x => (hw x).1)
  have energy (x : X) : (∀ t, 0 ≤ t → J (F x t) ≤ J x) ∧
      (J x ≤ c + δ / 2 → J (F x (2 * δ / σ)) ≤ c - δ / 2) := by
    have h := energyBounds (J ∘ F x)
      (fun t => -(fderiv ℝ J (F x t) (W (F x t)))) c δ σ hd hs
      (fun t ht => by
        simpa only [map_neg] using
          ((hJ.differentiable one_ne_zero (F x t)).hasFDerivAt.comp_hasDerivAt t
            ((hf x).2 t ht).1))
      (fun t => neg_nonpos.mpr (hw (F x t)).2.2.1)
      (fun t ht => neg_le_neg ((hw (F x t)).2.2.2 ht))
    simpa only [Function.comp_apply, (hf x).1] using h
  refine ⟨fun p => F p.2 p.1, ?_, fun x => (hf x).1, ?_, fun x => (energy x).2⟩
  · exact hc.comp continuous_swap.continuousOn (fun p hp => ⟨mem_univ _, hp.1.1⟩)
  · intro t ht x
    obtain ⟨_, hdist, hfix⟩ := (hf x).2 t ht.1
    exact ⟨fun h => hfix ((hw x).2.1 h), hdist, (energy x).1 t ht.1⟩

end FourVolumeAnalysis.AN17
