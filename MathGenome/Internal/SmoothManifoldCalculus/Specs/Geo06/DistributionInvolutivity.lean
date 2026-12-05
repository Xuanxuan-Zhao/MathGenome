import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InvariantExteriorDerivative
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.DistributionTests

/-! The involutivity and exterior ideal criteria of GEO-06 C06.08. -/

set_option autoImplicit false
set_option linter.checkUnivs false
noncomputable section

namespace Specs.Geo06.DistributionInvolutivity

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.DistributionData
  _root_.SmoothManifolds.VectorFieldData

universe u v

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}

/-- An integral immersion uses the given atlas of the source, possibly of finite
regularity or with boundary. Its differential acts on the full coordinate fiber. -/
def IsIntegralImmersion {a : ModelKind} {N : Type v} [TopologicalSpace N]
    (D : SmoothDistribution C k) (A : Set (ModelChart k a N)) (f : N → M) : Prop :=
  let B := S.smoothStructure.val
  T2Space N ∧ SecondCountableTopology N ∧
  ∃ s : ℕ∞, 1 ≤ s ∧ ∃ hA : IsContDiffAtlas s A,
    ManifoldContDiff 1 A B f ∧ Specs.Geo06.ManifoldMapClasses.IsImmersionValue A B f ∧
    ∀ x, ∃ (F : FiberModel A x) (G : FiberModel B (f x)),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      ∃ E : CoordinateTangent B (f x) ≃ₗ[ℝ] TangentSpace S (f x),
        Specs.Geo06.FiniteRegularityTangent.IsSmoothFiberComparison S (f x) G E ∧
        LinearMap.range (E.toLinearMap.comp
          (Specs.Geo06.FiniteRegularityTangent.coordinateDifferentialValue
            hA.1 S.smoothStructure.property.1.1 f x F G)) = D.fiber (f x)

abbrev IsIntegralImmersionType := type_of% @IsIntegralImmersion
def IsIntegralImmersionValue : IsIntegralImmersionType.{u,v} := @IsIntegralImmersion

/-- The pointwise coverage condition keeps the source manifold, atlas and map
as witnesses, without identifying the image with an embedded submanifold. -/
def HasIntegralImmersionThrough (D : SmoothDistribution C k) (p : M) : Prop :=
  ∃ (N : Type v) (t : TopologicalSpace N) (a : ModelKind)
    (A : Set (@ModelChart k a N t)) (f : N → M) (x : N),
      @IsIntegralImmersion _ _ _ _ _ _ _ _ t D A f ∧ f x = p

abbrev HasIntegralImmersionThroughType := type_of% @HasIntegralImmersionThrough
def HasIntegralImmersionThroughValue : HasIntegralImmersionThroughType.{u} :=
  @HasIntegralImmersionThrough.{u,v}

def integral_immersions_involutiveType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k),
    (∀ p, HasIntegralImmersionThrough.{u,v} D p) → IsInvolutive D

/-- On smooth endpoints, the image test recovers the range of the intrinsic
germ differential under the two canonical chartwise comparisons. -/
def smooth_image_comparisonType : Prop :=
  ∀ {n k : ℕ} {M : Type u} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {a : ModelKind} (T : SmoothManifold k a N)
    {A : Set (ModelChart k a N)} (hA : IsAtlas A), A ⊆ T.smoothStructure.val →
    ∀ (f : N → M) (hf : IsSmoothMap T S f) (x : N)
      (F : FiberModel A x) (G : FiberModel S.smoothStructure.val (f x)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∀ (E : CoordinateTangent S.smoothStructure.val (f x) ≃ₗ[ℝ] TangentSpace S (f x)),
    Specs.Geo06.FiniteRegularityTangent.IsSmoothFiberComparison S (f x) G E →
    LinearMap.range (E.toLinearMap.comp
      (Specs.Geo06.FiniteRegularityTangent.coordinateDifferentialValue
        hA S.smoothStructure.property.1.1 f x F G)) =
      LinearMap.range (Specs.Geo06.TangentDifferential.differentialValue T S f hf x)

/-- For the given maximal smooth source atlas, the coordinate predicate is
equivalent to the intrinsic germ-differential immersion and image tests. -/
def smooth_integral_immersion_iffType : Prop :=
  ∀ {n k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    {a : ModelKind} (T : SmoothManifold k a N) (D : SmoothDistribution C k)
    (f : N → M) (hf : IsSmoothMap T S f),
    IsIntegralImmersion D T.smoothStructure.val f ↔
      ∀ x, let df := Specs.Geo06.TangentDifferential.differentialValue T S f hf x
        Function.Injective df ∧ LinearMap.range df = D.fiber (f x)

/-- A section over the open domain that is smooth in the ambient tangent bundle
and takes its values in the distribution there. -/
def IsLocalSectionValue (D : SmoothDistribution C k) (U : Set M) (X : Section S) : Prop :=
  IsLocalField C.tangent U X ∧ ValuesIn D U X

abbrev IsLocalSectionType := type_of% @IsLocalSectionValue

/-- The degree-j component of the global ideal inside the smooth forms. -/
def vanishingIdealValue (D : SmoothDistribution C k) {j : ℕ}
    (B : FormBundle C j) : Set (Field S j) :=
  {ω | IsForm B ω ∧ VanishesOn D Set.univ ω}

abbrev vanishingIdealType := type_of% @vanishingIdealValue

abbrev SmoothDistributionType := Specs.SmoothManifolds.Ch08.DistributionTests.SmoothDistributionType.{u}
def SmoothDistributionValue : SmoothDistributionType.{u} := @_root_.SmoothManifolds.DistributionData.SmoothDistribution

abbrev IsInvolutiveType := Specs.SmoothManifolds.Ch08.DistributionTests.IsInvolutiveType.{u}
def IsInvolutiveValue : IsInvolutiveType.{u} := @_root_.SmoothManifolds.DistributionData.IsInvolutive

abbrev IsLocalFieldType := type_of% @_root_.SmoothManifolds.DistributionData.IsLocalField
def IsLocalFieldValue : IsLocalFieldType.{u} := @_root_.SmoothManifolds.DistributionData.IsLocalField

abbrev VanishesOnType := type_of% @_root_.SmoothManifolds.DistributionData.VanishesOn
def VanishesOnValue : VanishesOnType.{u} := @_root_.SmoothManifolds.DistributionData.VanishesOn

abbrev GlobalIdealStableType := type_of% @_root_.SmoothManifolds.DistributionData.GlobalIdealStable
def GlobalIdealStableValue : GlobalIdealStableType.{u} := @_root_.SmoothManifolds.DistributionData.GlobalIdealStable

abbrev annihilatorType := Specs.SmoothManifolds.Ch08.DistributionTests.annihilatorType.{u}
def annihilatorValue : annihilatorType.{u} := @_root_.SmoothManifolds.DistributionData.annihilator

abbrev local_bracket_existsType := Specs.SmoothManifolds.Ch08.DistributionTests.local_bracket_existsType.{u}
abbrev local_derivative_existsType := Specs.SmoothManifolds.Ch08.DistributionTests.local_derivative_existsType.{u}
abbrev local_frame_existsType := Specs.SmoothManifolds.Ch08.DistributionTests.local_frame_existsType.{u}
abbrev annihilator_subbundleType := Specs.SmoothManifolds.Ch08.DistributionTests.annihilator_subbundleType.{u}
abbrev annihilator_separatesType := Specs.SmoothManifolds.Ch08.DistributionTests.annihilator_separatesType.{u}
abbrev annihilator_testType := Specs.SmoothManifolds.Ch08.DistributionTests.annihilator_testType.{u}
abbrev frame_testType := Specs.SmoothManifolds.Ch08.DistributionTests.frame_testType.{u}
abbrev ideal_testType := Specs.SmoothManifolds.Ch08.DistributionTests.ideal_testType.{u}
abbrev vanishing_linearType := Specs.SmoothManifolds.Ch08.DistributionTests.vanishing_linearType.{u}
abbrev vanishing_wedgeType := Specs.SmoothManifolds.Ch08.DistributionTests.vanishing_wedgeType.{u}
abbrev extreme_ranksType := Specs.SmoothManifolds.Ch08.DistributionTests.extreme_ranksType.{u}

/-- Global stability implies preservation on every open set, in every degree. -/
def ideal_localizationType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (B : ∀ j, FormBundle C j),
    GlobalIdealStable D B →
    ∀ (U : Set M), IsOpen U → ∀ (j : ℕ) (ω : Field S j) (η : Field S (j+1)),
      IsLocalForm (B j) U ω → HasLocalExteriorDerivative (C := C) U ω η →
      VanishesOn D U ω → VanishesOn D U η

end Specs.Geo06.DistributionInvolutivity
