import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

noncomputable section
open CategoryTheory SmoothManifolds SmoothManifolds.CollarData
open SmoothManifolds.BoundaryRegularLevelData
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.RelativeFundamentalClass
namespace JointTopology.BoundarySpec
open DiskSpec LinearSignSpec
universe u v

def underlying {n : ℕ} {M : Type v} [TopologicalSpace M]
    {S : JointTopology.Manifold n .halfSpace M} (c : SmoothCollar S) :
    Collar (JointTopology.boundary S) :=
  ⟨c.neighborhood, c.isOpen_neighborhood, c.toHomeomorph, c.zero_section⟩

def geometryType : Prop :=
  ∀ (n : ℕ) (M : Type v) [TopologicalSpace M] (S : JointTopology.Manifold n .halfSpace M),
    let B := JointTopology.boundary S
    IsClosed B ∧ Nonempty (P202Specs.LocalOrientation.Manifold n (Interior B)) ∧
    (∃ T : JointTopology.Manifold (n-1) .euclidean B, IsNaturalBoundaryStructure S T) ∧
    (∃ c : SmoothCollar S, ∀ b : B, (underlying c).map (b, collarZero) = b.val) ∧
    (n = 0 → B = ∅)

def interiorType : Prop := P202Specs.RelativeFundamentalClass.Expected.interiorClass.{u,v}

def positiveType : Prop :=
  ∀ (R : Type u) [CommRing R] (q : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M]
    (B : Set M), IsClosed B → ∀ (c : Collar B)
    (AI : P202Specs.LocalOrientation.Manifold (q+1) (Interior B))
    (AB : P202Specs.LocalOrientation.Manifold q B) (o : Orientation R AI),
    IsCompact (Set.univ : Set M) →
    let g := fundamentalClass R B (q+1) o.val
    HasInteriorValues R B (q+1) o.val g ∧
    (∀ a, HasInteriorValues R B (q+1) o.val a → a = g) ∧
    (∃! b : Orientation R AB, IsOutwardNormalFirst R B c q o.val b.val) ∧
    ∀ b : Orientation R AB, IsOutwardNormalFirst R B c q o.val b.val →
      ∃ h : P202Specs.ChainLES.DegreewiseShortExact
        (sequence (ordinaryFunctor R R) (boundaryPair M B)),
        HasLocalValues R b.val Set.univ (absoluteToSupported R B q (boundaryClass R B q b.val)) ∧
        boundaryHomSucc R B h q g = boundaryClass R B q b.val

def canonicalType : Prop := P202Specs.LocalOrientation.Expected.modTwoOrientation.{v}

def emptyType : Prop :=
  P202Specs.RelativeFundamentalClass.Expected.emptyBoundary.{u,v} ∧
  ∀ (R : Type u) [CommRing R] (M : Type v) [TopologicalSpace M] (n : ℕ),
    ∃ h : P202Specs.ChainLES.DegreewiseShortExact
      (sequence (ordinaryFunctor R R) (boundaryPair M ∅)),
      boundaryHom R (∅ : Set M) h n = 0

def zeroType : Prop := P202Specs.RelativeFundamentalClass.Expected.zeroBoundary.{u,v}

/-- Change the normal from inward to outward, allowing any tangential frame change. -/
def outward (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V ≃L[ℝ] V) :
    (ℝ × V) ≃L[ℝ] (ℝ × V) := (ContinuousLinearEquiv.neg ℝ).prodCongr a

open BoundaryOrientation in
def determinantType : Prop :=
  ∀ (R : Type u) [CommRing R] (q : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (_dim : Module.finrank ℝ V = q)
    (a : V ≃L[ℝ] V),
    (LinearEquiv.det (outward V a).toLinearEquiv).val = -(LinearEquiv.det a.toLinearEquiv).val ∧
    ∀ (z : Chains R (TopCat.of (Disk.UnitDisk V)) q) (hz : IsPrismCycle R V q z),
      let H := relativeHomologyFunctor R R ((q+1 : ℕ) : ℤ)
      let x := H.map (NormPrism.toAmbientLocal V) (inwardClass R V q z hz)
      H.map (induced (outward V a)) x =
        (if 0 < (LinearEquiv.det a.toLinearEquiv).val then -x else x)

end JointTopology.BoundarySpec
