import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Majorants
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ImplicitAnalytic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.AnalyticODE

namespace FourVolumes.EQ01.D01_02
open FourVolumes.EQ01.Series.Spec

private lemma below {K D : Type} [RCLike K] {f : Scalar D K} {F : Scalar D ℝ}
    (h : Majorized f F) (α : D →₀ ℕ) : Majorants.Spec.Below α f F :=
  fun β _ => h β

theorem arithmetic : Spec.arithmeticType := by
  intro K D _ f g F G h k
  have bound (α : D →₀ ℕ) := Majorants.arithmetic α f g F G (below h α) (below k α)
  exact ⟨fun α => (bound α).1 α le_rfl, fun α => (bound α).2 α le_rfl⟩

theorem derivative : Spec.derivativeType := by
  intro K D _ i f F h α
  exact Majorants.derivative α i f F (below h _) α le_rfl

theorem composition : Spec.compositionType := by
  intro K D J _ _ f g F G h k hz hZ α
  exact Majorants.formal α f g F G h (fun j => below (k j) α) hz hZ α le_rfl

theorem vector : Spec.vectorType := by
  refine ⟨?_, ?_, ?_⟩
  · intro K D I _ f g F G h k
    exact ⟨fun i => (arithmetic _ _ _ _ (h i) (k i)).1,
      fun i => (arithmetic _ _ _ _ (h i) (k i)).2⟩
  · intro K D I _ i f F h j
    exact derivative i _ _ (h j)
  · intro K D I J _ _ f g F G h k hz hZ i
    exact composition _ g _ G (h i) k hz hZ

theorem result : Spec.resultType :=
  ⟨Majorants.common, Majorants.value, Majorants.absolute, arithmetic, derivative,
    composition, vector, ImplicitAnalytic.branch, AnalyticODE.realODE, AnalyticODE.complexODE⟩

end FourVolumes.EQ01.D01_02
