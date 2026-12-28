import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRepresentPrisms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWQuotient

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.CohomologyPairs
namespace JointTopology.Homotopy.C3_6.Spec
open HUniversal.Spec HCWQuotient
variable {X Y Z A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [AddCommGroup A] {r : ℕ} {x : X} {y : Y}

abbrev pull (f : PointedMap X Y x y) (a : cohom A r y) : cohom A r x :=
  homologyMap (BCellCoh.pull A (chain f)) ((r+1 : ℕ) : ℤ) a

/-- Surjectivity and the precise fibers give a bijection on based homotopy classes. -/
def classifies (x : X) {T : Type u} (p : PointedMap X Y x y → T) : Prop :=
  Function.Surjective p ∧ ∀ f g, p f = p g ↔ f.map.HomotopicRel g.map {x}

variable [CWStructure X]
def collapseMap (B : Subcomplex X) (b : B) :
    CellChains.total B ⟶ boundaryPair (Collapse B.carrier) {proj B.carrier b.val} :=
  ⟨TopCat.ofHom ⟨proj B.carrier, continuous_quot_mk⟩,
    fun _ ht => Quotient.sound (show (rel B.carrier).r _ b.val from .inr ⟨ht,b.property⟩)⟩

abbrev relativePull (B : Subcomplex X) (b : B) (a : cohom A r y)
    (f : PointedMap (Collapse B.carrier) Y (proj B.carrier b.val) y) :
    relativeCohomology ℤ A (CellChains.total B) ((r+1 : ℕ) : ℤ) :=
  homologyMap (BCellCoh.pull A (BCellCoh.rel.map (collapseMap B b))) _ (pull f a)

def represents (a : cohom A r y) : Prop :=
  (∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X), x ∈ skeleton X 0 →
    classifies x (fun f => pull f a) ∧
    ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (z : Z), z ∈ skeleton Z 0 →
      ∀ (k : PointedMap Z X z x) (f : PointedMap X Y x y),
        pull (f.comp k) a = pull k (pull f a)) ∧
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (B : Subcomplex X) (b : B),
    classifies (proj B.carrier b.val) (relativePull B b a)

def representability : Prop :=
  ∃ h : Hure.{u}, normalized h ∧
  ∀ (A : Type u) [AddCommGroup A] (r : ℕ) (Y : Type u) [TopologicalSpace Y]
    [CWStructure Y] (M : HUniversal.Spec.Model A r Y),
    PathConnectedSpace Y ∧
    (∃ a : cohom A r M.point, realizes h M a ∧
      (∀ c, realizes h M c → c = a) ∧ represents a) ∧
    ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (N : HUniversal.Spec.Model A r Z),
      ∃ (f : PointedMap Y Z M.point N.point) (g : PointedMap Z Y N.point M.point),
        (∀ t, N.label (HPi.Spec.induced r f t) = M.label t) ∧
        (g.map.comp f.map).HomotopicRel (ContinuousMap.id Y) {M.point} ∧
        (f.map.comp g.map).HomotopicRel (ContinuousMap.id Z) {N.point}
end JointTopology.Homotopy.C3_6.Spec
