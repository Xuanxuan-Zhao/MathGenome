import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_01

namespace JointAnalysis.AN08.D03_03Spec
open _root_.Specs.JointAnalysis.AN07 _root_.Specs.JointAnalysis.AN08
universe k x y u v

/-- The components are exactly the series-defined operators with their cost infimum.
The quotient statement uses the same predicate and norm. -/
def nuclearIdeal : Prop :=
  NuclearQuotientSpec.identification.{k,x,y} ∧
  ∀ (𝕜 : Type k) [RCLike 𝕜], ∃ I : IdealFamily.{k,x,y} 𝕜,
    Specs.IsBanachOperatorIdeal I ∧
    ∀ (X : Type x) (Y : Type y)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      (∀ T, T ∈ (I X Y).space ↔ IsNuclearMap T) ∧
      ∀ T : (I X Y).space, ‖T.val‖ ≤ (I X Y).α T ∧
        T.val ∈ Specs.approximable 𝕜 X Y ∧
        ∃ h : IsNuclearMap T.val, (I X Y).α T = nuclearNorm ⟨T.val,h⟩

def composition : Prop :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y} {U : Type u} {V : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    (T : X →L[𝕜] Y) (h : IsNuclearMap T) (A : U →L[𝕜] X) (B : Y →L[𝕜] V),
    ∃ g : IsNuclearMap (B.comp (T.comp A)),
      nuclearNorm ⟨B.comp (T.comp A), g⟩ ≤ ‖B‖ * nuclearNorm ⟨T,h⟩ * ‖A‖

end JointAnalysis.AN08.D03_03Spec
