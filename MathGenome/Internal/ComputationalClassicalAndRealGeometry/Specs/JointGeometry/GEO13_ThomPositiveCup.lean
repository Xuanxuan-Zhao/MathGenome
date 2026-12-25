import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomIso

open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Cohomology.Spec (Relative)

namespace JointGeometry.ThomIso.Specs

universe u v

/-- In positive rank, right cup with a fibre-normalized mod-two Thom class
after pullback along the bundle projection gives the Thom isomorphism. -/
def positiveCupIsomorphism_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (d + 1)) E)]
    (B : RealBundleAtlas (d + 1) ι E) (t : Relative F₂ (bundlePair B) (d + 1 : ℕ)),
    Normalized B t → ∀ q : ℕ, Function.Bijective (multiply B q t)

end JointGeometry.ThomIso.Specs
