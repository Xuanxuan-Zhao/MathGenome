import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCuspMeasure

namespace LocalUniformity.Eisenstein.WeakInfinityEndSpec

open Set MeasureTheory ZQuotientSpec ZEnergySpec ZEnergyCuspMeasureSpec
open scoped Topology ContDiff
open KubSpec (Group)

/-- The cusp decomposition can be chosen with the original coordinates at infinity. -/
def hasInfinityEndStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}, Geometry H m → m ≠ 0 → 2 ≤ T →
    ∃ (e : Ends H m T) (i : Fin e.count), (e.endAt i).representative = 1

/-- A compact smooth height test strictly above the cutoff with nontrivial
support in the height measure. -/
def positiveHeightBandStatement : Prop :=
  ∀ {T : ℝ}, 2 ≤ T →
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioi (2 * T) ∧ ∃ᶠ y in ae (heightVolume T), φ y.val ≠ 0

end LocalUniformity.Eisenstein.WeakInfinityEndSpec
