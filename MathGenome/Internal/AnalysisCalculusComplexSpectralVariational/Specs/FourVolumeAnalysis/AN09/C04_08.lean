import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.FriedrichsExtension

open ExpandedFA.Unbounded ExpandedFA.Unbounded.FriedrichsExtension UniformSpace
namespace FourVolumeAnalysis.AN09.FriedrichsSpec

/-- The source uses the linear slot first. The image of j is the form domain. -/
def represents {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (j : V →L[ℂ] H) (B : Operator ℂ H H) : Prop :=
  ∀ u f : H, (u, f) ∈ B.graph ↔
    ∃ x : V, j x = u ∧ ∀ v : V, inner ℂ v x = inner ℂ (j v) f

/-- EnergySpace is the original domain with the form norm. The first
identity specifies its completed inner product on the original domain. -/
def friedrichs :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Operator ℂ H H) (m : ℝ), SymmetricSpec.symmetric S →
    (∀ x : S.domain, m * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (S x)).re) →
    ∃ h : SemiboundedSymmetric S m,
      let Q := operatorForm S m h
      let V := Completion Q.EnergySpace
      (∀ x y : Q.EnergySpace, inner ℂ (y : V) (x : V) =
        inner ℂ (Q.toDomain y : H) (realShift S (1 - m) (Q.toDomain x))) ∧
      ∃ j : V →L[ℂ] H, Function.Injective j ∧ DenseRange j ∧
        (∀ x, ‖j x‖ ≤ ‖x‖) ∧ (∀ x : Q.EnergySpace, j (x : V) = (Q.toDomain x : H)) ∧
        ∃ T : Operator ℂ H H, S ≤ T ∧ SymmetricSpec.selfAdjoint T ∧
          (∀ x : T.domain, m * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (T x)).re) ∧
          represents j (realShift T (1 - m)) ∧
          ∀ B : Operator ℂ H H, represents j B → B = realShift T (1 - m)

end FourVolumeAnalysis.AN09.FriedrichsSpec
