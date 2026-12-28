import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_2

noncomputable section
universe u
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.HPairLow.Spec
open HRel.Spec C1_2.Spec

variable {X : Type u} [TopologicalSpace X] {A : Set X} {x a : A}

def rep (x : A) {a : A} (p : Path x.val a.val) : relativePi 0 A x :=
  cls ⟨⟨fun z => p z.2, p.continuous.comp continuous_snd⟩, by
    constructor
    · rintro ⟨z,t⟩ (⟨i,_⟩|ht)
      · exact Fin.elim0 i
      · change t = 0 at ht
        subst t
        exact p.source
    · rintro ⟨z,t⟩ ht
      change t = 1 at ht
      subst t
      exact p.target.symm ▸ a.property⟩

def tail : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A),
    (∀ j : HigherPi 1 X x.val → relativePi 0 A x, includes j →
      ∀ r, r ∈ Set.range j ↔ endpoint r = ZerothHomotopy.mk x) ∧
    (∀ c : PathComponents A, c ∈ Set.range (endpoint (x := x)) ↔
      componentMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X)) c =
        ZerothHomotopy.mk x.val) ∧
    ∃ act : Pi1 X x.val → relativePi 0 A x → relativePi 0 A x,
      (∀ r, act 1 r = r) ∧
      (∀ g h r, act (g * h) r = act g (act h r)) ∧
      (∀ (l : Path x.val x.val) (a : A) (p : Path x.val a.val),
        act (loopClass l) (rep x p) = rep x (l.trans p)) ∧
      (∀ r s, endpoint r = endpoint s ↔ ∃ g, act g r = s) ∧
      ∀ (a : A) (p : Path x.val a.val) (g : Pi1 X x.val),
        act g (rep x p) = rep x p ↔
          ∃ d : Path a a, g = loopClass ((p.trans (d.map continuous_subtype_val)).trans p.symm)

end JointTopology.Homotopy.HPairLow.Spec
