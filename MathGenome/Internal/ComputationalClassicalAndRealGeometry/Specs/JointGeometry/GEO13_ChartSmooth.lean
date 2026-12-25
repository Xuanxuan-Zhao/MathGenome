import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Products

namespace Specs.JointGeometry.ChartSmooth

open Set
open _root_.JointGeometry.Nash
open _root_.JointGeometry.Smooth (Manifold IsSmoothMap Diffeomorph ambientTangent)
open _root_.SmoothManifolds.ModelData (ModelChart)
open _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.EuclideanTubularData (dotOrthogonal)
open scoped ContDiff

variable {n d k : ℕ} {M : Set (Euclidean n)}

/-- The actual forward and inverse coordinates of an analytic graph chart
in the finite-tuple model of the ordinary smooth atlas. -/
def Represents (c : AnalyticGraphChart M d k) (e : ModelChart d .euclidean M) : Prop :=
  e.source = Subtype.val ⁻¹' c.ambient ∧
  e.target = Subtype.val ⁻¹' ((coordinates d).symm ⁻¹' c.base) ∧
  (∀ x ∈ e.source, (e x).val = coordinates d (c.split x.val).1) ∧
  ∀ a ∈ e.target, (e.symm a).val =
    c.split.symm ((coordinates d).symm a.val, c.height ((coordinates d).symm a.val))

/-- The coordinate image of the derivative of the graph parametrization. -/
noncomputable def graphTangent (c : AnalyticGraphChart M d k) (x : M) :
    Submodule ℝ (RealAffine.Point n) :=
  LinearMap.range (fderiv ℝ
    (fun a => coordinates n (c.split.symm (a, c.height a)))
    (c.split x.val).1).toLinearMap

/-- A smooth atlas containing every graph chart of the prescribed dimension. -/
def IsGraphSmooth (S : Manifold d .euclidean M) : Prop :=
  ∀ {k : ℕ} (c : AnalyticGraphChart M d k),
    c.base.Nonempty → ∃ e ∈ S.smoothStructure.val, Represents c e

def graphTransitionsType : Prop :=
  ∀ {n d k l : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart M d l)
    (e f : ModelChart d .euclidean M), Represents c e → Represents b f →
    ContDiffCompatible ⊤ e f

def embeddedSmoothType : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsEmbeddedAnalyticManifoldOfDim M d →
    ∃ S : Manifold d .euclidean M, IsGraphSmooth S ∧
      ∃ T : Manifold n .euclidean (RealAffine.Point n),
        _root_.SmoothManifolds.EmbeddedData.euclideanChart n ∈ T.smoothStructure.val ∧
        IsSmoothMap S T (fun x => coordinates n x.val) ∧
        ∀ {k : ℕ} (c : AnalyticGraphChart M d k) (x : M), x.val ∈ c.ambient →
          ambientTangent S (fun x => coordinates n x.val) x = graphTangent c x

/-- Points with a graph chart of the specified dimension, with their original
ambient coordinates. -/
def analyticPart {n : ℕ} (M : Set (Euclidean n)) (d : ℕ) : Set (Euclidean n) :=
  {z | ∃ (k : ℕ) (c : AnalyticGraphChart M d k), z ∈ M ∩ c.ambient}

def analyticPartsType : Prop :=
  ∀ {n : ℕ} {M : Set (Euclidean n)}, IsEmbeddedAnalyticManifold M →
    (∀ x : M, ∃! d : ℕ, x.val ∈ analyticPart M d) ∧
    ∀ d, IsEmbeddedAnalyticManifoldOfDim (analyticPart M d) d

/-- The dimension-d part uses the local dimension of the original algebraic
set and the induced Euclidean topology. -/
def algebraicPart {n : ℕ} (X : Set (RealAffine.Point n)) (d : ℕ) :
    Set (Euclidean n) :=
  {z | ∃ x : X, coordinates n z = x.val ∧
    RealAffine.localDimension (RealAffine.evalPoint x) = (d : WithBot ℕ∞)}

def algebraicSmoothType : Prop :=
  ∀ {n d : ℕ} {X : Set (RealAffine.Point n)}, RealAffine.isAlgebraic X →
    RealAffine.isNonsingular X →
    ∃ S : Manifold d .euclidean (algebraicPart X d), IsGraphSmooth S ∧
      ∃ T : Manifold n .euclidean (RealAffine.Point n),
        _root_.SmoothManifolds.EmbeddedData.euclideanChart n ∈ T.smoothStructure.val ∧
        IsSmoothMap S T (fun z => coordinates n z.val) ∧
        ∀ (z : algebraicPart X d) (x : X), coordinates n z.val = x.val →
          ambientTangent S (fun y => coordinates n y.val) z =
            dotOrthogonal (RealAffine.jacobianRows (RealAffine.vanishingIdeal X) x.val)

def analyticSmoothType : Prop :=
  ∀ {n m d e : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (S : Manifold d .euclidean M) (T : Manifold e .euclidean N),
    IsGraphSmooth S → IsGraphSmooth T →
    IsEmbeddedAnalyticManifoldOfDim M d → IsEmbeddedAnalyticManifoldOfDim N e →
    ∀ (f : M → N), IsAnalyticMap f → IsSmoothMap S T f

def nashDiffeomorphType : Prop :=
  ∀ {n m d e : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (S : Manifold d .euclidean M) (T : Manifold e .euclidean N),
    IsGraphSmooth S → IsGraphSmooth T →
    IsEmbeddedAnalyticManifoldOfDim M d → IsEmbeddedAnalyticManifoldOfDim N e →
    ∀ (f : M ≃ N), IsNashDiffeomorphism f →
      ∃ g : Diffeomorph S T, g.toEquiv = f

/-- Concatenation of the two ambient coordinate blocks on the product. -/
noncomputable def cartesianHomeomorph {n m : ℕ} (M : Set (Euclidean n))
    (N : Set (Euclidean m)) : M × N ≃ₜ cartesian M N :=
  (Homeomorph.Set.prod M N).symm.trans
    (((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).toHomeomorph.subtype
      (p := fun z => z ∈ cartesian M N) (q := fun z => z ∈ M ×ˢ N) (fun _ => Iff.rfl)).symm)

def productSmoothType : Prop :=
  ∀ {n m d e : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (S : Manifold d .euclidean M) (T : Manifold e .euclidean N)
    (C : ProductCoordinates d .euclidean e .euclidean .euclidean),
    IsGraphSmooth S → IsGraphSmooth T →
    IsEmbeddedAnalyticManifoldOfDim M d → IsEmbeddedAnalyticManifoldOfDim N e →
    ∃ P : Manifold (d + e) .euclidean (M × N),
      P.smoothStructure.val = maximalExtension ⊤
        (productAtlas C S.smoothStructure.val T.smoothStructure.val) ∧
      (∀ {k l : ℕ} (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart N e l),
        c.base.Nonempty → b.base.Nonempty →
        ∃ u v, Represents c u ∧ Represents b v ∧
          productChart C u v ∈ P.smoothStructure.val) ∧
      ∃ R : Manifold (d + e) .euclidean (cartesian M N), IsGraphSmooth R ∧
        ∃ f : Diffeomorph P R, f.toEquiv = (cartesianHomeomorph M N).toEquiv

end Specs.JointGeometry.ChartSmooth
