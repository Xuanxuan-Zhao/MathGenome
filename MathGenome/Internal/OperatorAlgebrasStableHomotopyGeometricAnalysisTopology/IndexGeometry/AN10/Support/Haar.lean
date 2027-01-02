import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar

noncomputable section
namespace IndexGeometry.AN10.Haar
open MeasureTheory D11.Ch21
open scoped ENNReal
universe u v

abbrev LeftHaar : Spec.LeftHaarType.{u} := Spec.LeftHaar
abbrev delta : Spec.deltaType.{u} := Spec.delta
abbrev Cc : Spec.CcType.{u} := Spec.Cc
abbrev ScalarLp : Spec.ScalarLpType.{u} := Spec.ScalarLp
abbrev leftTranslation : Spec.leftTranslationType.{u} := Spec.leftTranslation
abbrev rightTranslation : Spec.rightTranslationType.{u} := Spec.rightTranslation
abbrev UnitaryRep : Spec.UnitaryRepType.{u,v} := Spec.UnitaryRep
abbrev StronglyContinuous : Spec.StronglyContinuousType.{u,v} := Spec.StronglyContinuous
abbrev Representation : Spec.RepresentationType.{u,v} := Spec.Representation
abbrev Cyclic : Spec.CyclicType.{u,v} := Spec.Cyclic
abbrev leftRegular : Spec.leftRegularType.{u} := Spec.leftRegular

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]

theorem exists_leftHaar (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    ∃ μ : Measure G, LeftHaar μ := haar_existence G

variable (μ : Measure G) (hμ : LeftHaar μ)

include hμ in
theorem full_support : μ.support = Set.univ := by
  rw [← D11.Ch18.RadonSupport.support_eq_measureSupport]
  exact HaarPositiveOpen.full_support μ (.inl hμ)

include hμ in
theorem delta_spec (t : G) :
    0 < delta μ t ∧ ∀ E : Set G, MeasurableSet E →
      μ ((fun x => x * t) '' E) = ENNReal.ofReal (delta μ t) * μ E :=
  ModularFunction.modularFunction_spec μ hμ t

theorem leftTranslation_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : G) (f : ScalarLp μ p) :
    leftTranslation μ hμ p t f =ᵐ[μ] fun x => f (t⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f _

theorem leftRegular_apply (t : G) (f : ScalarLp μ 2) :
    leftRegular μ hμ t f = leftTranslation μ hμ 2 t f := rfl

theorem rightTranslation_ae (t : G) (f : ScalarLp μ 1) :
    rightTranslation μ hμ t f =ᵐ[μ] fun x => (delta μ t)⁻¹ • f (x * t⁻¹) :=
  by
    unfold rightTranslation Spec.rightTranslation
    exact MemLp.coeFn_toLp _

end IndexGeometry.AN10.Haar
