import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.ThomLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_6

noncomputable section
namespace JointTopology.ThomCount
open CategoryTheory SmoothManifolds ModelData OrientationData BundleOperationsData AbstractTubularData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.ThomClass
open DetData CountData
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
variable {r n k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : JointTopology.Manifold r .euclidean X} {T : JointTopology.Manifold n .euclidean Y}
  {s : Set Y} {B : JointTopology.Manifold k .euclidean s}

def liftModel (j : ℕ) : localPair (Euclidean j) 0 ⟶ modelPair.{0} j where
  map := TopCat.ofHom ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩
  mapsTo := fun _ h => h

/-- The selected quotient orientation gives the positive generator on which
the fiber cohomology class evaluates to one, including in rank zero. -/
def Compatible (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential)
    (w : P202Specs.ThomClass.Orientation ℤ N r) : Prop :=
  ∀ p : s, ∃ (a : s) (h : p ∈ (normalBundle N).baseSet a) (b : Bool)
      (g : relativeCohomology ℤ ℤ (modelPair.{0} (n-k)) r)
      (z : LocalGroup ℤ (Euclidean (n-k)) 0 (n-k)),
    IsPositive (ν.val p) (signValue b • exteriorPower.ιMulti ℝ (n-k)
      (fun i => (fiberLinearCoordinates N a p h).symm ((Pi.basisFun ℝ (Fin (n-k))) i))) ∧
    LinearSignSpec.Oriented ℤ (OrientationSpec.frame (n-k)) (OrientationSpec.unitSign b) z ∧
    (relativeCohomologyFunctor ℤ ℤ r).map (fiberCoordinates N a p h).op g = w.generator p ∧
    ∃ e : n-k = r, Chains.relativePairing_value ℤ ℤ (modelPair.{0} (n-k)) r g
      ((relativeHomologyFunctor ℤ ℤ r).map (liftModel (n-k)) (e ▸ z)) = 1

def absoluteMap (s : Set Y) (f : C(X,Y)) :
    supportedPair X Set.univ ⟶ ambientPair (@Subtype.val Y s) where
  map := TopCat.ofHom f
  mapsTo := fun x h => (h (Set.mem_univ x)).elim

/-- Forget support and pull back in one map of pairs from (X,∅). -/
def number (R : Type) [CommRing R] (f : C(X,Y))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (z : homology R R (TopCat.of X) r) : R :=
  Chains.relativePairing_value R R (supportedPair X Set.univ) r
    ((relativeCohomologyFunctor R R r).map (absoluteMap s f).op u)
    (absoluteToSupported R X r z)

def formula (R : Type) [CommRing R] (A : JointTopology.Manifold r .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth A))
    (w : P202Specs.ThomClass.Orientation R N r) (count : (X → Y) → R → Prop) : Prop :=
  ∀ u, ThomSpec.embedded R N w u →
    ∀ z, HasLocalValues R o.val Set.univ (absoluteToSupported R X r z) →
    ∀ (f : C(X,Y)), IsSmooth A T f → ∀ d, count f d → d = number R f u z

def thomCountType : Prop :=
  ∀ {r n k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : JointTopology.Manifold r .euclidean X) (T : JointTopology.Manifold n .euclidean Y)
    {s : Set Y} (B : JointTopology.Manifold k .euclidean s),
    IsClosedManifold A → k + r = n → IsClosed s → IsCompact s →
    IsBoundaryless T → IsBoundaryless B → IsSmoothEmbedding B T Subtype.val →
    ∀ (N : NormalBundle B T Subtype.val),
    (∀ o w, formula (ZMod 2) A N o w (IsModTwoCountOfClassValue A T B)) ∧
    ∀ (v : SmoothOrientation A) (ν : Coorientation B T Subtype.val N.differential),
      (∃ w : P202Specs.ThomClass.Orientation ℤ N r, Compatible N ν w) ∧
      ∀ (l : SignedCharts A), RepresentsSignedCharts v.val l →
      ∀ (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth A)),
        OrientationSpec.Matches ℤ l o.val → ∀ w, Compatible N ν w →
          formula ℤ A N o w (IsSignedCountOfClassValue A T B v ν)
end JointTopology.ThomCount
