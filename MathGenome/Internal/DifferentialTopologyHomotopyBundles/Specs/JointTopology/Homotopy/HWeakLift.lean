import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelWeak

open P202.Cellular
universe u v
namespace JointTopology.Homotopy.HWeakLift.Spec
open HPi.Spec HCG.Spec

def lift : Prop :=
  ∀ {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X,Y)),
    weakEquivalence p →
    ∀ (W : Type u) [TopologicalSpace W] [CWStructure W] (A : Subcomplex W)
      (h : C(W,Y)) (a : C(A,X)), (∀ z : A, p (a z) = h z.val) →
      ∃ g : C(W,X), (∀ z : A, g z.val = a z) ∧ h.HomotopicRel (p.comp g) A.carrier

def freeSetoid (W X : Type u) [TopologicalSpace W] [TopologicalSpace X] :
    Setoid C(W,X) where
  r := ContinuousMap.Homotopic
  iseqv := ⟨ContinuousMap.Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

def free : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X,Y)),
    weakEquivalence p →
    ∀ (W : Type u) [TopologicalSpace W] [CWStructure W],
      ∃ F : Quotient (freeSetoid W X) → Quotient (freeSetoid W Y),
        Function.Bijective F ∧ ∀ g : C(W,X), F (Quotient.mk (freeSetoid W X) g) = Quotient.mk (freeSetoid W Y) (p.comp g)

def pointed : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (p : basedMap x y), weakEquivalence p.val →
    ∀ (W : Type u) [TopologicalSpace W] [CWStructure W] (w : W),
      CWSpec.pair W {w} →
      ∃ F : basedClasses w x → basedClasses w y,
        Function.Bijective F ∧ ∀ g : basedMap w x,
          F (Quotient.mk (basedSetoid w x) g) =
            Quotient.mk (basedSetoid w y) ⟨p.val.comp g.val, (congrArg p.val g.property).trans p.property⟩

end JointTopology.Homotopy.HWeakLift.Spec
