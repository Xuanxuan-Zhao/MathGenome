import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBands

noncomputable section
namespace IndexGeometry.TOP08.FramedNullSpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology

def null_diskType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M}
    {P : Space} {S : FramedSumSpec.Sphere P} {n : ℕ}
    (a : Fin n → Core S R b) (c : Core S R b)
    (g : C(Disk P.dim, Total b)), (∀ x, c.lift x = g (S.rim x)) →
    (∀ y, c.fill y = R.f (down (g y))) → SumCore a [] c

def change_detType : Prop :=
  ∀ {M : Space} {k : ℕ} (h : k+k=M.dim)
    (A B : E k →L[ℝ] E M.dim) (D T : E k →L[ℝ] E k),
    (block h (A.comp D) (B.comp T)).det =
      (block h A B).det * ((LinearMap.toMatrix' D.toLinearMap).det *
        (LinearMap.toMatrix' T.toLinearMap).det)

def columnsType := ∀ {k m : ℕ}, (Fin k → E m) → E k →L[ℝ] E m

def columns {k m : ℕ} (u : Fin k → E m) : E k →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    ∑ j, (u j i) • LinearMap.proj j)

def columns_applyType : Prop :=
  ∀ {k m : ℕ} (u : Fin k → E m) (v : E k), columns u v = ∑ i, v i • u i

def frame_det_generalType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M} {P : Space}
    (h : P.dim+P.dim=R.M.dim) {f : C(P,Total b)}
    {N : Fin P.dim → P → E R.M.dim}, Framing f N → ∀ x : P,
    (block h (derivative f x) (columns (fun i => N i x))).det ≠ 0

def disjoint_null_familyType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M}
    {P : Space} {S : FramedSumSpec.Sphere P} {n : ℕ}
    {I : Type} [Finite I] [ConnectedSpace R.M]
    (a : Fin n → Core S R b) (h : P.dim + P.dim = R.M.dim)
    (q : ℕ) (avoid : I → Sheet S R b h),
    ∃ e : Fin q → Sheet S R b h, (∀ i, SumCore a [] (e i).toCore) ∧
      Function.Injective (fun z : Fin q × P => baseMap (e z.1).lift z.2) ∧
      ∀ i j x y, baseMap (e i).lift x ≠ baseMap (avoid j).lift y

end IndexGeometry.TOP08.FramedNullSpec
