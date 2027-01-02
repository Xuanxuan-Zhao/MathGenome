import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_4

noncomputable section
namespace IndexGeometry.TOP05.PTOperationsSpec
open BordismSpec StructuredZeroSpec Result44Spec

def common_stage : Prop :=
  ∀ {G : StructureGroup} (_ : G ≠ .framed) {n : ℕ} {X : TopCat.{0}} [T2Space X]
    (x y : Stem G n X), ∃ (K : Labels) (i : C(K.K,X)) (r q d : ℕ)
    (h : d = n+r) (a : Admissible G r q) (_ : Fin d) (f g : Map G r q d K.K),
    entry ⟨K,i,r,q,d,h,a,f⟩ = x ∧ entry ⟨K,i,r,q,d,h,a,g⟩ = y

def smash_total : Prop :=
  ∀ {G : StructureGroup} (_ : G ≠ .framed) {n m : ℕ} {X Y : TopCat.{0}}
    [T2Space X] [T2Space Y] (x : Stem G n X) (y : Stem G m Y), ∃ z, Smash x y z

def smash_regular : Prop :=
  ∀ {G : StructureGroup} (_ : G ≠ .framed) {n m : ℕ} {X Y : TopCat.{0}}
    [T2Space X] [T2Space Y] {x : Stem G n X} {y : Stem G m Y}
    {z : Stem G (n+m) (TopCat.of (X × Y))}, Smash x y z →
    ∃ (s : Stage G n X) (t : Stage G m Y), Even s.r ∧ Even t.r ∧
      Regular s.rep ∧ Regular t.rep ∧ entry s = x ∧ entry t = y ∧
      ∃ p, Block s t p ∧ ∃ h a,
        entry ⟨pairLabels s.labels t.labels,s.i.prodMap t.i,s.r+t.r,s.q+t.q,s.d+t.d,h,a,p⟩ = z

end IndexGeometry.TOP05.PTOperationsSpec
