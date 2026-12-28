import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.BoundaryClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BBoundaryStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
namespace JointTopology.Bordism
open CategoryTheory P202Specs.SingularChains P202Specs.CupProduct
open P202Specs.RelativeFundamentalClass P202Specs.LocalOrientation
open SmoothManifolds TangentBundleData BundleOperationsData BoundaryOrientationData
open Characteristic ProjectiveFormula
universe w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {R : Type} [CommRing R] {X : TopCat.{w}} {d : ℕ}

/-- A choice of incoming components. It is constant along every singular path. -/
structure Ends (X : TopCat.{w}) where
  incoming : Simplex X 0 → Bool
  constant : ∀ s : Simplex X 1, incoming (face 0 s) = incoming (face 1 s)

def monomial (μ : NaturalCohomologyRing.{0,w} R) (k : ℕ)
    (a : ∀ i, H R X (k*i)) (l : List ℕ) (n : ℕ) : H R X n :=
  letI := (μ.ring X).gradedRing
  ((l.map fun i => DirectSum.of (H R X) (k*i) (a i)).prod : HStar R X) n

def evaluate (a : H R X d) (z : homology R R X (d : ℤ)) : R :=
  P202Specs.UniversalCoefficientsCohomology.evaluation R R (ordinaryComplex R R X) d a z

/-- Multiplying by the degree-zero characteristic functions extends the
two restrictions by zero. Both use the outward boundary class, hence
the incoming number uses its negative. -/
def Agrees (μ : NaturalCohomologyRing.{0,w} R) (a : H R X d)
    (z : homology R R X (d : ℤ)) : Prop :=
  evaluate a z = 0 ∧ ∀ e : Ends X,
    ∃ i j : H R X 0,
      Rep i (fun s => if e.incoming s then 1 else 0) ∧
      Rep j (fun s => if e.incoming s then 0 else 1) ∧
      evaluate ((μ.ring X).product d 0 a i) (-z) =
        evaluate ((μ.ring X).product d 0 a j) z

variable {M : Type w} [TopologicalSpace M]
    (S : JointTopology.Manifold (d+1) .halfSpace M)
    (B : JointTopology.Manifold d .euclidean (JointTopology.boundary S))

def Invariant (μ : NaturalCohomologyRing.{0,w} R)
    (a : H R (TopCat.of (JointTopology.boundary S)) d) : Prop :=
  ∀ (c : Collar (JointTopology.boundary S))
    (A : P202Specs.LocalOrientation.Manifold (d+1) (Interior (JointTopology.boundary S)))
    (o : Orientation R A),
    ∃ b : Orientation R (forgetSmooth B),
      IsOutwardNormalFirst R _ c d o.val b.val ∧
      Agrees μ a (boundaryClass R _ d b.val)

def numbersType : Prop :=
  ∀ {n : ℕ} {W : Type w} [TopologicalSpace W]
    (T : JointTopology.Manifold (n+1) .halfSpace W),
    IsCompact (Set.univ : Set W) →
    let D := JointTopology.boundary T
    Nonempty (Collar D) ∧
    (∃ A : P202Specs.LocalOrientation.Manifold (n+1) (Interior D),
      Nonempty (Orientation (ZMod 2) A)) ∧
    (∃ B : JointTopology.Manifold n .euclidean D, IsNaturalBoundary T B) ∧
    ∀ B : JointTopology.Manifold n .euclidean D, IsNaturalBoundary T B →
    ∀ (U : TangentBundleStructure B) (Q : TangentRealization U),
    letI := Q.space.topology
    ∀ (P : Comparison.Presentation Q.space.bundle) (l : List ℕ),
    (∀ μ : NaturalCohomologyRing.{0,w} (ZMod 2), l.sum = n →
      Invariant T B μ (monomial μ 1 (sw μ P.V) l n)) ∧
    (∀ (μ : NaturalCohomologyRing.{0,w} ℤ) (C : Complexification P.V),
      4*l.sum = n → Invariant T B μ (monomial μ 4 (pontryaginValue μ C) l n))

end JointTopology.Bordism
