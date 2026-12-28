import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCylinder

noncomputable section
universe u
open P202.Cellular P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass P202Specs.UniversalCoefficientsCohomology
open scoped unitInterval
namespace JointTopology.Homotopy.HKClass.Spec
open HCG HCG.Spec HReplacements.Spec HPi.Spec HRel.Spec C1_2.Spec
open HDiskClass.Spec HUniversal.Spec C3_6.Spec HTrunc.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E B X Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {e : E} {b : B} (q : basedMap e b)

abbrev F := hofib q.val b
def o : F q := forgetK.symm ⟨constantPath q.val e,q.property⟩
abbrev source (a : F q) := pathSource q.val (forgetK a).val
abbrev arc (a : F q) := forgetK (forgetK (forgetK a).val).val.2
abbrev track (a : E) (t : I) :=
  reduceCylinder q (cylinderPoint q.val (forgetK.symm (a, t)))

/-- The cylinder attaches at coordinate one. Both path coordinates run backwards. -/
def traversal (a : F q) (p : I → reducedCylinder q) : Prop :=
  (∀ t s : I, (s : ℝ) = 1 - 2 * t → p t = reducedTarget q (arc q a s)) ∧
  (∀ t s : I, (s : ℝ) = 2 - 2 * t → p t = track q (source q a) s)

variable {A : Type u} [AddCommGroup A] {n : ℕ}

abbrev Coh (A : Type u) [AddCommGroup A] (n : ℕ) (S : Set X) :=
  (dualChain ℤ A (ordinary ℤ ℤ (boundaryPair X S))).homology ((n+1 : ℕ) : ℤ)

def identityClass (S : Set X) (x : S) (g : Family.{u})
    (G : Group (relativePi (n+1) S x))
    (l : letI := G; relativePi (n+1) S x ≃* Multiplicative A)
    (c : Coh A (n+1) S) : Prop :=
  ∀ a, evaluation ℤ A (ordinary ℤ ℤ (boundaryPair X S)) ((n+2 : ℕ) : ℤ)
    c (g n X S x a) = (l a).toAdd

def represented [CWStructure (reducedCylinder q)] (S : Subcomplex (reducedCylinder q))
    (x : S) {y : Y} (a : cohom A n y) (c : Coh A n S.carrier) : Prop :=
  ∃ (v : PointedMap (HCWQuotient.Collapse S.carrier) Y
        (HCWQuotient.proj S.carrier x.val) y)
    (w : C(reducedCylinder q,Y)) (k : PointedMap B Y b y) (κ : cohom A n b),
    relativePull S x a v = c ∧
    (∀ z, w z = v.map (HCWQuotient.proj S.carrier z)) ∧
    (∀ z ∈ S.carrier, w z = y) ∧ (∀ z, k.map z = w (reducedTarget q z)) ∧
    pull k a = κ ∧
    ∀ v', relativePull S x a v' = c →
      ∀ (w' : C(reducedCylinder q,Y)) (k' : PointedMap B Y b y),
        (∀ z, w' z = v'.map (HCWQuotient.proj S.carrier z)) →
        (∀ z, k'.map z = w' (reducedTarget q z)) →
        w.HomotopicRel w' S.carrier ∧ k.map.HomotopicRel k'.map {b} ∧ pull k' a = κ

/-- n indexes degree n+2 of X. The same volume generators normalize both maps. -/
def construction [CWStructure E] [CWStructure B] (n : ℕ) (l : positivePi (n+1) (F q) (o q) ≃* Multiplicative A) : Prop :=
  ∃ (_ : CWStructure (reducedCylinder q)) (S : Subcomplex (reducedCylinder q)) (x : S),
    HCWCylinder.EndMap (reducedIn q) ∧ HCWCylinder.EndMap (reducedTarget q) ∧
    S.carrier = Set.range (reducedIn q) ∧ x.val = reducedIn q e ∧
    relativeConnected (n+2) S.carrier ∧
    ∃ G : Group (relativePi (n+2) S.carrier x), letI := G
    laws G ∧ Function.Bijective (boundary (x := x) (n+1)) ∧
    ∃ d : positivePi (n+1) (F q) (o q) ≃* relativePi (n+2) S.carrier x,
      (∀ f : CubeMap (n+2) (o q), ∃ r : relativeCube (n+2) S.carrier x,
        (∀ z, traversal q (f.val z) (fun t => r.val (z,t))) ∧ d (cubeClass f) = cls r) ∧
      ∃ (h : Hure.{u}) (z : ∀ j, Volume.{u} (j+1)) (g : Family.{u}) (f : Absolute.{u}),
        normalized h ∧ formula z g ∧ specializes g f ∧
        (∀ (j : ℕ) (Z : Type u) [TopologicalSpace Z] [PathConnectedSpace Z] (p : Z)
          (a : positivePi (j+1) Z p), h (j+1) Z p a = project (j+1) p (f j Z p a)) ∧
        Function.Bijective (g (n+1) _ S.carrier x) ∧
        Subsingleton ((R (n+2)).obj (boundaryPair _ S.carrier)) ∧
        ∃ c : Coh A (n+2) S.carrier,
          identityClass S.carrier x g G (d.symm.trans l) c ∧
          (∀ c', identityClass S.carrier x g G (d.symm.trans l) c' → c' = c) ∧
          ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
            (M : Model A (n+2) Y) (a : cohom A (n+2) M.point),
            realizes h M a ∧ represents a ∧ represented q S x a c

def kClass : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X), x ∈ skeleton X 0 → Subsingleton (positivePi 0 X x) →
    ∃ (P : ∀ n, Stage x 0 n) (q : ∀ r, C((P (r+1)).space,(P r).space)),
      (∀ r, Cellular (q r) ∧ (q r).comp (P (r+1)).i = (P r).i ∧
        C3_11.Spec.fiberType (F := hofib (q r) (q r ((P (r+1)).i x)))
          (forgetK.symm ⟨constantPath (q r) ((P (r+1)).i x),rfl⟩) x r) ∧
      ∀ n : ℕ,
        let e := (P (n+2)).i x
        let Q : basedMap e (q (n+1) e) := ⟨q (n+1),rfl⟩
        ∀ l : positivePi (n+1) (F Q) (o Q) ≃* positivePi (n+1) X x,
          construction (A := additivePi (n+1) X x) Q n l

end JointTopology.Homotopy.HKClass.Spec
