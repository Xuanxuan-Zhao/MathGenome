import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerFrameComparison

/-! The open cover by positive orthonormal frames and the global normalized Euler form. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Euler.EulerGlobalAssembly

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.EulerFrameComparison
open _root_.Geo0702.FrameData (BundleOrientation)

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The ambient-fiber realization commutes with restriction to a smaller open domain. -/
def ambientField_inclusType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V) {k : ℕ}
    (ω : smoothFormValue (frameDomainValue S V hV).manifold k),
    ambientFieldValue (U := ⟨U, hU⟩) (frameDomainValue S U hU)
      (pullbackValue (inclusValue h) (inclusSmooth hU hV h) k ω) =
    fun p : U =>
      ambientFieldValue (U := ⟨V, hV⟩) (frameDomainValue S V hV) ω (inclusValue h p)

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

/-- An open set equipped with a positive orthonormal frame. -/
abbrev positiveDomainValue (g : SmoothFiberMetric B) (o : BundleOrientation B) :=
  (U : TopologicalSpace.Opens M) ×
    {e : LocalFrame B U U.isOpen // isPositiveOrthonormalValue g o e}

abbrev positiveDomainType := type_of% @positiveDomainValue

def positiveDomain_coverType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (g : SmoothFiberMetric B) (o : BundleOrientation B) (p : M),
    ∃ i : positiveDomainValue g o, p ∈ i.1

end Specs.Geo0702.Euler.EulerGlobalAssembly
