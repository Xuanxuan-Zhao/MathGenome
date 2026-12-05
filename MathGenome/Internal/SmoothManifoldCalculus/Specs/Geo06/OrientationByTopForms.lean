import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DifferentialForms

/-! The top-form description of orientations in GEO-06, C05.01. -/

set_option autoImplicit false

namespace Specs.Geo06.OrientationByTopForms

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.OrientationData

universe u

abbrev positive_top_formType :=
  _root_.Specs.SmoothManifolds.Orientations.Equivalences.positive_top_formType.{u}

abbrev top_form_quotientType :=
  _root_.Specs.SmoothManifolds.Orientations.Equivalences.top_form_quotientType.{u}

abbrev positive_multipleType :=
  _root_.Specs.SmoothManifolds.Orientations.Equivalences.positive_multipleType.{u}

/-- The globally smooth pointwise ratio of two nowhere vanishing top forms
is positive everywhere exactly when the forms represent the same orientation. -/
def smooth_ratioType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (C : CotangentBundle S) (B : FormBundle C n)
    (α β : NonvanishingTopForm B),
    ∃! f : M → ℝ,
      _root_.SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val f ∧
      (∀ p, β.val.field p = f p • α.val.field p) ∧
      (Quot.mk PositiveMultiple α = Quot.mk PositiveMultiple β ↔ ∀ p, 0 < f p)

/-- The correspondence uses the actual determinant and exterior cotangent
bundles, with their intrinsic chart coordinates, on every ordinary manifold. -/
def realized_correspondenceType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (TB : Specs.Geo06.TangentBundleStructure.TangentBundleStructureValue S)
        (R : TangentRealization TB),
      letI := R.space.topology
      ∃ (E : ExteriorBundle R.space.bundle n) (C : CotangentBundle S) (B : FormBundle C n),
        E.modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n n ∧
        (letI := E.space.topology
         ∀ (c : TangentIndex S) (p : c.val.source) (v : DeterminantLine S p.val),
           ((E.space.bundle.trivialization c) ⟨p.val, v⟩).2 =
             E.modelEquiv (determinantCoordinates TB.fiberCoordinates c.val c.property p v)) ∧
        (letI := (cotangentSpace C).topology
         B.modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n n) ∧
        (letI := (cotangentSpace C).topology
         letI := B.space.topology
         ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (ω : Field S n)
             (p : c.source) (I : Index n n),
           ((B.space.bundle.trivialization ⟨c, hc⟩) (Specs.Geo06.DifferentialForms.sectionMap ω p.val)).2
             (Specs.Geo06.SmoothBundleOperations.exteriorIndex n n I) =
               coefficients C n c hc ω p I) ∧
        ∃ e : Quot (@PositiveMultiple n a M _ S C B) ≃ Orientation S,
          ∀ (ω : NonvanishingTopForm B) (p : M) (v : DeterminantLine S p),
            IsPositive ((e (Quot.mk _ ω)).val p) v ↔ 0 < pairing p (ω.val.field p) v

/-- In dimension zero the sign of the form under the canonical scalar
identification is the sign at the point. Every assignment occurs. -/
def zero_dimensionType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold 0 a M) (C : CotangentBundle S) (B : FormBundle C 0),
    ∃ e : Quot (@PositiveMultiple 0 a M _ S C B) ≃ (M → Bool),
      ∀ (ω : NonvanishingTopForm B) (p : M),
        e (Quot.mk _ ω) p = true ↔
          0 < Specs.Geo06.DifferentialForms.scalarEquivValue S ω.val.field p

/-- On the empty manifold the quotient has the unique empty choice. -/
def emptyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (S : SmoothManifold n a M) (C : CotangentBundle S) (B : FormBundle C n),
    Nonempty (Quot (@PositiveMultiple n a M _ S C B)) ∧
      Subsingleton (Quot (@PositiveMultiple n a M _ S C B))

end Specs.Geo06.OrientationByTopForms
