import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.VectorFieldDerivations

/-! GEO-06 C03.01. Smooth fields are sections of the canonical germ tangent bundle. -/
namespace Specs.Geo06.VectorFieldsAsDerivations

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.TangentDerivations (CompatibleChartAt)
open Set Filter
open scoped Topology

universe u

abbrev correspondenceType :=
  Specs.SmoothManifolds.Ch06.VectorFieldDerivations.correspondenceType.{u}

abbrev localityType :=
  Specs.SmoothManifolds.Ch06.VectorFieldDerivations.localityType.{u}

abbrev local_actionType :=
  Specs.SmoothManifolds.Ch06.VectorFieldDerivations.local_actionType.{u}

abbrev chart_coefficientsType :=
  Specs.SmoothManifolds.Ch06.VectorFieldDerivations.chart_coefficientsType.{u}

abbrev related_iffType :=
  Specs.SmoothManifolds.Ch06.VectorFieldDerivations.related_iffType.{u}

/-- A local scalar germ is represented by a globally smooth function. -/
def exists_global_extensionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (r : M → ℝ),
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val r p →
    ∃ g : GlobalSmooth S, g.val =ᶠ[𝓝 p] r

/-- The coefficient formula holds in the original charts of a mixed atlas.
The coordinate isomorphism is characterized by evaluation on the chart germs. -/
def chart_coefficients_of_compatible_chartType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) (D : RealDerivation S), Represents X D →
    ∀ (e : ModelChart n b M) (p : M), CompatibleChartAt S p e →
      ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∧
        ∃ g : Fin n → GlobalSmooth S,
          (∀ i, EqOn (g i).val (fun y => (e y).val i) U) ∧
          ∀ q ∈ U, ∃ (coords : Fin n → SmoothGerm S q)
            (E : TangentSpace S q ≃ₗ[ℝ] Euclidean n),
            (∀ i, (coords i).val = Germ.ofFun (fun y => (e y).val i)) ∧
            (∀ v i, E v i = v.val (coords i)) ∧
            ∀ i, E (X.val q) i = (D (g i)).val q

/-- The related-field identity with the canonical fiber differential. -/
def related_iff_canonicalType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (B : TangentBundleStructure S) (C : TangentBundleStructure T)
    (f : M → N) (hf : IsSmoothMap S T f)
    (X : SmoothField B) (Y : SmoothField C)
    (D : RealDerivation S) (E : RealDerivation T),
    Represents X D → Represents Y E →
    ((∀ p, Specs.Geo06.TangentDifferential.differentialValue S T f hf p (X.val p) =
      Y.val (f p)) ↔ FunctionsRelated f D E)

end Specs.Geo06.VectorFieldsAsDerivations
