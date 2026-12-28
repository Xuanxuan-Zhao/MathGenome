import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPullbackLES
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_7

universe u
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.C5_8.Spec
open HPi.Spec HCG HCG.Spec HLocalData.Spec C5_1.Spec HPullbackLES.Spec

variable {X U V D : Type u} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace D] {x : X} {a : U} {b : V} {d : D}

/-- Comparison with the two-endpoint path model, including its track,
the induced diagonal and the comparison on any based CW approximation. -/
def cartesian (i : PointedMap X U x a) (j : PointedMap X V x b)
    (f : PointedMap U D a d) (g : PointedMap V D b d) : Prop :=
  ∃ (H : (f.comp i).BasedHomotopy (g.comp j))
    (he : Continuous (ends (D := D))) (ha : Continuous (along f g))
    (c : PointedMap X (triples f g he ha) x (origin f g he ha)),
    (∀ z, projection f g he ha (c.map z) = pair (i.map z) (j.map z)) ∧
    (∀ z t, forgetK (forgetK (c.map z)).val.1 t = H (t,z)) ∧
    (∀ n w, onGroups f g he ha n (induced n c w) = (induced n i w, induced n j w)) ∧
    weakEquivalence c.map ∧
    ∀ {W : Type u} [TopologicalSpace W] [CWStructure W] (w : ↥(skeleton W 0))
      (q : PointedMap W _ w.val (origin f g he ha)), cwApproximation q →
      ∃ k : PointedMap X W x w.val, Nonempty ((q.comp k).BasedHomotopy c) ∧
        ∃ l : PointedMap W X w.val x,
          Nonempty ((l.comp k).BasedHomotopy (PointedMap.id x)) ∧
          Nonempty ((k.comp l).BasedHomotopy (PointedMap.id w.val))

def rationalization [CWStructure X] [CWStructure V] (b : ↥(skeleton V 0))
    (j : PointedMap X V x b.val) : Prop :=
  rLocal Set.univ b ∧ homologyEquivalence (localRing Set.univ) j ∧
    C5_6.Spec.universal Set.univ j

def fracture : Prop :=
  ∀ (p : Nat.Primes) {X : Type u} [TopologicalSpace X] [CWStructure X]
    (x : ↥(skeleton X 0)), rLocal {q | q ≠ p} x →
    (∀ r : ℕ, ∃ _ : Module (atPrime p) (additivePi (r+1) X x.val),
        Module.Finite (atPrime p) (additivePi (r+1) X x.val)) →
    ∃ (U V D : Type u) (_ : TopologicalSpace U) (_ : TopologicalSpace V)
      (_ : TopologicalSpace D) (_ : CWStructure U) (_ : CWStructure V) (_ : CWStructure D)
      (a : ↥(skeleton U 0)) (b : ↥(skeleton V 0)) (d : ↥(skeleton D 0))
      (i : PointedMap X U x.val a.val) (j : PointedMap X V x.val b.val)
      (f : PointedMap U D a.val d.val) (g : PointedMap V D b.val d.val),
      SimplyConnectedSpace U ∧ pCompletion p (x := x) (y := a) i ∧
      rationalization b j ∧ rationalization d f ∧ cartesian i j f g

end JointTopology.Homotopy.C5_8.Spec
