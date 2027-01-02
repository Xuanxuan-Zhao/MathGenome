import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars

noncomputable section
open scoped ContDiff Manifold
open Set IndexGeometry.GEO12 IndexGeometry.TOP05.CollarSpec
open SmoothManifolds.CollarData
namespace IndexGeometry.TOP08.Assembly
open Structures

abbrev RegularTri {V : Type} (M : Manifold) (K : Complex V) (h : Triangulation K M) :=
  K.faces.Finite ∧ SmoothTriangulation (patches M.presentation.smoothStructure.val) K h

/-- Each simplex of the collar subcomplex maps affinely into a single
original prism. The inverse of the global triangulation identifies this
subcomplex with the entire closed strip. -/
def ProductStrip {V W : Type} {B D : Manifold}
    {K : Complex V} (b : Triangulation K B) (f : B × ℝ → D)
    {L : Complex W} (h : Triangulation L D) (r : ℝ) : Prop :=
  ∃ C S : Complex W, S.faces ⊆ C.faces ∧ C.faces ⊆ L.faces ∧
    (∀ x : ↥(realization L), x.val ∈ realization S ↔ h x ∈ range (fun y => f (y,0))) ∧
    (∀ x : ↥(realization L), x.val ∈ realization C ↔ h x ∈ f '' (univ ×ˢ Icc (-r) r)) ∧
    ∀ s ∈ C.faces, ∃ t ∈ K.faces, ∃ a : (W → ℝ) →ᵃ[ℝ] ((V → ℝ) × ℝ),
      ∀ x : ↥(realization L), x.val ∈ faceSet s →
        ∃ y : ↥(realization K), y.val ∈ faceSet t ∧ (a x.val).1 = y.val ∧
          (a x.val).2 ∈ Icc (-r) r ∧ h x = f (b y, (a x.val).2)

end IndexGeometry.TOP08.Assembly

namespace Specs.IndexGeometry.TOP08.Assembly
open _root_.IndexGeometry.TOP08.Structures _root_.IndexGeometry.TOP08.Assembly

def closed : Prop :=
  ∀ M : Manifold, Closed M →
    ∃ (V : Type) (K : Complex V) (h : Triangulation K M), RegularTri M K h

def double : Prop :=
  ∀ (A : Manifold) [CompactSpace A] (B : Manifold), Closed B →
  ∀ a : Face B A, Function.Surjective a.incl →
  ∀ (V : Type) (K : Complex V) (b : Triangulation K B), RegularTri B K b →
  ∀ c : Collar A,
  ∃ (D : Manifold) (i j : A → D), Closed D ∧ D.dim = A.dim ∧
    Embedding A D i ∧ Embedding A D j ∧ range i ∪ range j = univ ∧
    (∀ x y, i x = j y ↔ ∃ z, (a.incl z).val = x ∧ (a.incl z).val = y) ∧
    ∃ f : B × ℝ → D,
      (∀ x t, f (x, -(t : CollarTime).val) = i (atTime c (a.incl x) t)) ∧
      (∀ x t, f (x, (t : CollarTime).val) = j (atTime c (a.incl x) t)) ∧
      ContMDiffOn (B.model.prod 𝓘(ℝ)) D.model ∞ f (univ ×ˢ Ioo (-1) 1) ∧
      IsOpen (f '' (univ ×ˢ Ioo (-1) 1)) ∧
      (∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
        (mfderiv (B.model.prod 𝓘(ℝ)) D.model f p)) ∧
      ∃ (W : Type) (L : Complex W) (h : Triangulation L D), RegularTri D L h ∧
        ∃ r ∈ Ioo (0:ℝ) 1, ProductStrip b f h r
end Specs.IndexGeometry.TOP08.Assembly
