import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Equicoercive

open scoped ENNReal

namespace FourVolumeAnalysis.AN17
universe u

/-- At every finite level, one compact set contains the sublevels of all energies. -/
def Equicoercive {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, ∃ K : Set X, IsCompact K ∧
    (⋃ j, {x | (F j x : EReal) ≤ (t : EReal)}) ⊆ K

theorem sublevels_eq_empty_of_neg {X : Type u} (F : ℕ → X → ℝ≥0∞)
    {t : ℝ} (ht : t < 0) :
    (⋃ j, {x | (F j x : EReal) ≤ (t : EReal)}) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  exact ht.not_ge (EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg (F j x)).trans hj))

end FourVolumeAnalysis.AN17
