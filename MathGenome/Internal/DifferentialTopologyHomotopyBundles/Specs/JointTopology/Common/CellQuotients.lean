import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularComparison

noncomputable section
open CategoryTheory CategoryTheory.Limits P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.CellularChains
universe u v w
namespace JointTopology.CellQuotients
variable {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)

/-- Stage m includes the relative cells of dimensions strictly below m. -/
def stage (m : ℕ) := A.carrier ∪ skeletonLT X m

def layer (j : ℕ) : Pair.{w} :=
  ⟨TopCat.of (stage A (j+1)), {x | x.val ∈ stage A j}⟩

abbrev Index (j : ℕ) := {c : Cell X j // c ∉ A.cells j}

def diskMap (j : ℕ) (c : Index A j) : referenceDiskPair.{w} j ⟶ layer A j :=
  characteristicPairMap j c.val ≫
    ⟨TopCat.ofHom ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ h => Or.inr h⟩

def stagePair (m : ℕ) : Pair.{w} :=
  ⟨TopCat.of (stage A m), {x | x.val ∈ A.carrier}⟩

def toUnion (m : ℕ) : stagePair A m ⟶ (⟨TopCat.of X, A.carrier⟩ : Pair.{w}) :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, fun _ h => h⟩

namespace Expected
def diskSum : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (j q : ℕ),
    ∃ e : (Index A j →₀ relativeHomology R M (referenceDiskPair.{w} j) (q : ℤ)) ≃ₗ[R]
        relativeHomology R M (layer A j) (q : ℤ),
      ∀ c a, e (Finsupp.single c a) =
        (relativeHomologyFunctor R M (q : ℤ)).map (diskMap A j c) a

def vanishing : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (m q : ℕ),
    m ≤ q → IsZero (relativeHomology R M (stagePair A m) (q : ℤ))

def stabilization : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (m q : ℕ),
    q + 2 ≤ m → IsIso ((relativeHomologyFunctor R M (q : ℤ)).map (toUnion A m))
end Expected
end JointTopology.CellQuotients
