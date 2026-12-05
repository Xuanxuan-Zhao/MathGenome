import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Models
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.HadamardLocal

/-! The germ algebra and derivation tangent fiber of GEO-06 C02.01. -/

namespace Specs.Geo06.TangentDerivations

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.TangentData
open Set Filter
open scoped Topology BigOperators

universe u v

abbrev smoothGermAlgebraType := Specs.SmoothManifolds.Tangent.Models.smoothGermAlgebraType.{u}
noncomputable def smoothGermAlgebraValue : smoothGermAlgebraType.{u} := @Specs.SmoothManifolds.Tangent.Models.smoothGermAlgebraValue.{u}
abbrev SmoothGermType := Specs.SmoothManifolds.Tangent.Models.SmoothGermType.{u}
noncomputable def SmoothGermValue : SmoothGermType.{u} := @Specs.SmoothManifolds.Tangent.Models.SmoothGermValue.{u}
abbrev germEvaluationType := Specs.SmoothManifolds.Tangent.Models.germEvaluationType.{u}
noncomputable def germEvaluationValue : germEvaluationType.{u} := @Specs.SmoothManifolds.Tangent.Models.germEvaluationValue.{u}
abbrev pointDerivationsType := Specs.SmoothManifolds.Tangent.Models.pointDerivationsType.{v}
noncomputable def pointDerivationsValue : pointDerivationsType.{v} := @Specs.SmoothManifolds.Tangent.Models.pointDerivationsValue.{v}
abbrev PointDerivationType := Specs.SmoothManifolds.Tangent.Models.PointDerivationType.{u}
noncomputable def PointDerivationValue : PointDerivationType.{u} := @Specs.SmoothManifolds.Tangent.Models.PointDerivationValue.{u}
abbrev TangentSpaceType := Specs.SmoothManifolds.Tangent.Models.TangentSpaceType.{u}
noncomputable def TangentSpaceValue : TangentSpaceType.{u} := @Specs.SmoothManifolds.Tangent.Models.TangentSpaceValue.{u}
abbrev vanishingIdealType := Specs.SmoothManifolds.Tangent.Models.vanishingIdealType.{v}
noncomputable def vanishingIdealValue : vanishingIdealType.{v} := @Specs.SmoothManifolds.Tangent.Models.vanishingIdealValue.{v}
abbrev squareInIdealType := Specs.SmoothManifolds.Tangent.Models.squareInIdealType.{v}
noncomputable def squareInIdealValue : squareInIdealType.{v} := @Specs.SmoothManifolds.Tangent.Models.squareInIdealValue.{v}
abbrev CotangentQuotientType := Specs.SmoothManifolds.Tangent.Models.CotangentQuotientType.{v}
noncomputable def CotangentQuotientValue : CotangentQuotientType.{v} := @Specs.SmoothManifolds.Tangent.Models.CotangentQuotientValue.{v}
abbrev cotangentClassType := Specs.SmoothManifolds.Tangent.Models.cotangentClassType.{v}
noncomputable def cotangentClassValue : cotangentClassType.{v} := @Specs.SmoothManifolds.Tangent.Models.cotangentClassValue.{v}
abbrev GermChartExtensionType := Specs.SmoothManifolds.Tangent.Models.GermChartExtensionType.{u}
noncomputable def GermChartExtensionValue : GermChartExtensionType.{u} := @Specs.SmoothManifolds.Tangent.Models.GermChartExtensionValue.{u}
abbrev mem_smoothGermAlgebra_iffType := Specs.SmoothManifolds.Tangent.Models.mem_smoothGermAlgebra_iffType.{u}
abbrev derivation_kills_constantsType := Specs.SmoothManifolds.Tangent.Models.derivation_kills_constantsType.{v}
abbrev derivation_kills_squareType := Specs.SmoothManifolds.Tangent.Models.derivation_kills_squareType.{v}
/-- The duality is restriction in one direction and evaluation on the
class of the centered element in the other direction. -/
def exists_derivationCotangentEquivType :=
  ∀ {B : Type v} [CommRing B] [Algebra ℝ B] (ε : B →ₐ[ℝ] ℝ),
    ∃ e : pointDerivations ε ≃ₗ[ℝ] Module.Dual ℝ (CotangentQuotient ε),
      (∀ (D : pointDerivations ε) (f : vanishingIdeal ε),
        e D (cotangentClass ε f) = D.val f) ∧
      ∀ (φ : Module.Dual ℝ (CotangentQuotient ε)) (f : B),
        (e.symm φ).val f =
          φ (cotangentClass ε ⟨f - algebraMap ℝ B (ε f),
            by simp [vanishingIdeal, RingHom.mem_ker]⟩)
abbrev tangent_dimensionType := Specs.SmoothManifolds.Tangent.Models.tangent_dimensionType.{u}
abbrev tangent_zeroType := Specs.SmoothManifolds.Tangent.Models.tangent_zeroType.{u}
abbrev smooth_hadamard_localType := Specs.SmoothManifolds.Tangent.HadamardLocal.smooth_hadamard_localType

section Charts

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- Every smooth germ has an ambient representative in every chart through the point. -/
def exists_germChartExtensionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n a M),
    e ∈ S.smoothStructure.val → p ∈ e.source →
    ∀ g : SmoothGerm S p, ∃ F, GermChartExtension S p e g F

/-- Two ambient representatives of the same germ have the same full first derivative. -/
def germChartExtension_fderiv_eqType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n a M),
    p ∈ e.source → ∀ (g : SmoothGerm S p) (F G : Euclidean n → ℝ),
    GermChartExtension S p e g F → GermChartExtension S p e g G →
    fderiv ℝ F (e p).val = fderiv ℝ G (e p).val

/-- The chart isomorphism evaluates coordinate germs and its inverse acts on a
germ by the full directional derivative of any ambient representative. -/
def coordinate_tangent_modelType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n a M),
    e ∈ S.smoothStructure.val → p ∈ e.source →
    ∃ (coords : Fin n → SmoothGerm S p)
      (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
      (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      (∀ i, (coords i).val = Germ.ofFun (fun y => (e y).val i)) ∧
      (∀ D i, E D i = D.val (coords i)) ∧
      (∀ i, E (b i) = Pi.single i 1) ∧
      ∀ (v : Euclidean n) (g : SmoothGerm S p) (F : Euclidean n → ℝ),
        GermChartExtension S p e g F →
        (E.symm v).val g = fderiv ℝ F (e p).val v

/-- A local ambient representative of the transition from e to d. -/
def ChartChangeExtension {b : ModelKind} (p : M) (e : ModelChart n a M)
    (d : ModelChart n b M) (F : Euclidean n → Euclidean n) :
    Prop :=
  (∃ U : Set (Euclidean n), IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) ∧
    (fun q => F (e q).val) =ᶠ[𝓝 p] (fun q => (d q).val)

def ChartChangeExtensionType := type_of% @ChartChangeExtension
def ChartChangeExtensionValue : ChartChangeExtensionType := @ChartChangeExtension

def exists_chartChangeExtensionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e d : ModelChart n a M),
    e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
    p ∈ e.source → p ∈ d.source → ∃ F, ChartChangeExtension p e d F

/-- Any coordinate isomorphisms satisfying the germ evaluation rule change
by the Jacobian of every ambient representative of the transition. -/
def tangent_coordinates_changeType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e d : ModelChart n a M),
    e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
    p ∈ e.source → p ∈ d.source →
    ∀ (coordsE coordsD : Fin n → SmoothGerm S p)
      (E J : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      (∀ i, (coordsE i).val = Germ.ofFun (fun y => (e y).val i)) →
      (∀ i, (coordsD i).val = Germ.ofFun (fun y => (d y).val i)) →
      (∀ D i, E D i = D.val (coordsE i)) →
      (∀ D i, J D i = D.val (coordsD i)) →
      ∀ (F : Euclidean n → Euclidean n), ChartChangeExtension p e d F →
        ∀ v : Euclidean n, J (E.symm v) = fderiv ℝ F (e p).val v

/-- An ambient representative of a germ in a chart of either model kind. -/
def ChartGermExtension {b : ModelKind} (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (g : SmoothGerm S p) (F : Euclidean n → ℝ) : Prop :=
  (∃ U : Set (Euclidean n), IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) ∧
    Germ.ofFun (fun y => F (e y).val) = g.val

def ChartGermExtensionType := type_of% @ChartGermExtension
def ChartGermExtensionValue : ChartGermExtensionType := @ChartGermExtension

/-- A chart through the point is smoothly compatible there if its transition
in each direction to a chart of the given structure has an ambient extension. -/
def CompatibleChartAt {b : ModelKind} (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) : Prop :=
  p ∈ e.source ∧ ∃ d ∈ S.smoothStructure.val, p ∈ d.source ∧
    (∃ F, ChartChangeExtension p e d F) ∧ (∃ G, ChartChangeExtension p d e G)

def CompatibleChartAtType := type_of% @CompatibleChartAt
def CompatibleChartAtValue : CompatibleChartAtType := @CompatibleChartAt

def exists_chartGermExtensionType :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M),
    CompatibleChartAt S p e →
    ∀ g : SmoothGerm S p, ∃ F, ChartGermExtension S p e g F

def coordinate_tangent_model_of_compatible_chartType :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M),
    CompatibleChartAt S p e →
    ∃ (coords : Fin n → SmoothGerm S p)
      (basis : Module.Basis (Fin n) ℝ (TangentSpace S p))
      (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      (∀ i, (coords i).val = Germ.ofFun (fun y => (e y).val i)) ∧
      (∀ D i, E D i = D.val (coords i)) ∧
      (∀ i, E (basis i) = Pi.single i 1) ∧
      ∀ (v : Euclidean n) (g : SmoothGerm S p) (F : Euclidean n → ℝ),
        ChartGermExtension S p e g F →
        (E.symm v).val g = fderiv ℝ F (e p).val v

def exists_chartChangeExtension_of_compatible_chartsType :=
  ∀ {n : ℕ} {a b c : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M) (d : ModelChart n c M),
    CompatibleChartAt S p e → CompatibleChartAt S p d →
    ∃ F, ChartChangeExtension p e d F

def tangent_coordinates_change_of_compatible_chartsType :=
  ∀ {n : ℕ} {a b c : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M) (d : ModelChart n c M),
    CompatibleChartAt S p e → CompatibleChartAt S p d →
    ∀ (coordsE coordsD : Fin n → SmoothGerm S p)
      (E J : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      (∀ i, (coordsE i).val = Germ.ofFun (fun y => (e y).val i)) →
      (∀ i, (coordsD i).val = Germ.ofFun (fun y => (d y).val i)) →
      (∀ D i, E D i = D.val (coordsE i)) →
      (∀ D i, J D i = D.val (coordsD i)) →
      ∀ (F : Euclidean n → Euclidean n), ChartChangeExtension p e d F →
        ∀ v : Euclidean n, J (E.symm v) = fderiv ℝ F (e p).val v

/-- The original charts of a mixed atlas remain valid for the canonical
germ tangent space when their converted charts lie in the half-space structure. -/
def chartToHalfSpace_compatibleType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .halfSpace M)
    (T : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)),
    T.source = univ → Specs.Geo06.SmoothAtlases.ModelTransitionContDiff (⊤ : ℕ∞) T →
    ∀ (c : Specs.Geo06.ManifoldModels.MixedModelChartValue n M),
      Specs.Geo06.SmoothAtlases.chartToHalfSpace T c ∈ S.smoothStructure.val →
      ∀ p ∈ c.2.source, CompatibleChartAt S p c.2


/-- For the uniform maximal structure associated to a mixed atlas, the original
charts are compatible and test exactly the same scalar germs. -/
def mixed_atlas_germ_modelType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .halfSpace M)
    (T : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)),
    T.source = univ → Specs.Geo06.SmoothAtlases.ModelTransitionContDiff (⊤ : ℕ∞) T →
    ∀ (A : Set (Specs.Geo06.ManifoldModels.MixedModelChartValue n M)),
      Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas (⊤ : ℕ∞) A →
      S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (Specs.Geo06.SmoothAtlases.chartToHalfSpace T '' A) →
      (∀ c ∈ A, ∀ p ∈ c.2.source, CompatibleChartAt S p c.2) ∧
      ∀ (p : M) (f : M → ℝ),
        ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f p ↔
        ContinuousAt f p ∧ ∀ c ∈ A, p ∈ c.2.source →
          ∃ U : Set (Euclidean n), IsOpen U ∧ (c.2 p).val ∈ U ∧
            ∃ F : Euclidean n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
              (fun q => F (c.2 q).val) =ᶠ[𝓝 p] f

end Charts

def germ_eq_constant_zero_dimensionType :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold 0 a M) (p : M) (g : SmoothGerm S p),
    g = algebraMap ℝ (SmoothGerm S p) (germEvaluation S p g)

end Specs.Geo06.TangentDerivations
