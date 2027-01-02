import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FrameLaws
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_02

namespace PC2D1.FND04.Modal

universe u

theorem schemeCorrespondence (s : Scheme) (F : Frame.{u}) :
    (∀ A, F.Valid (s.apply A)) ↔ s.condition F :=
  frameCorrespondence s F

theorem atomCorrespondence (s : Scheme) (F : Frame.{u}) (p : Atom) :
    F.Valid (s.apply (.atom p)) ↔ s.condition F := by
  refine ⟨fun valid => ?_, fun h => (frameCorrespondence s F).mpr h (.atom p)⟩
  by_contra bad
  obtain ⟨V, x, fail⟩ := frameCountervaluation s F bad p
  exact fail (valid V x)

variable {E : Set Formula}

private theorem diamondOfEdge {x y : CanonicalWorld E} {A : Formula}
    (xy : canonicalRel x y) (ha : A ∈ y.val) : A.dia ∈ x.val := by
  apply (x.property.neg_mem A.neg.box).mpr
  intro box
  exact (y.property.neg_mem A).mp ((canonicalBox x A.neg).mp box y xy) ha

private theorem boxExcludesDiamondNeg {y : CanonicalWorld E} {A : Formula}
    (box : A.box ∈ y.val) : A.neg.dia ∉ y.val := by
  intro dia
  obtain ⟨z, yz, hz⟩ := canonicalSuccessor y A.neg dia
  exact (z.property.neg_mem A).mp hz ((canonicalBox y A).mp box z yz)

theorem canonicalCondition (hc : Consistent E ∅) (s : Scheme)
    (hs : ∀ A, TheoremProof E (s.apply A)) :
    ∃ hn : Nonempty (CanonicalWorld E), s.condition (canonicalModel E hn).toFrame := by
  have hn := canonicalNonempty hc
  refine ⟨hn, ?_⟩
  have inst (x : CanonicalWorld E) (A : Formula) : s.apply A ∈ x.val :=
    closed x.property (.thm (hs A))
  cases s <;> simp only [Scheme.condition, canonicalModel]
  · intro x
    have box : Formula.top.box ∈ x.val :=
      (canonicalBox x .top).mpr fun y _ => (booleanMembership y.property).2.1
    have dia := (x.property.imp_mem Formula.top.box Formula.top.dia).mp (inst x .top) box
    obtain ⟨y, xy, _⟩ := canonicalSuccessor x .top dia
    exact ⟨y, xy⟩
  · intro x A box
    exact (x.property.imp_mem A.box A).mp (inst x A) box
  · intro x y xy A box
    by_contra missing
    have neg := (x.property.neg_mem A).mpr missing
    have b := (x.property.imp_mem A.neg A.neg.dia.box).mp (inst x A.neg) neg
    exact boxExcludesDiamondNeg (y := y) (A := A) box
      ((canonicalBox x A.neg.dia).mp b y xy)
  · intro x y z xy yz A box
    have b := (x.property.imp_mem A.box A.box.box).mp (inst x A) box
    exact (canonicalBox y A).mp ((canonicalBox x A.box).mp b y xy) z yz
  · intro x y z xy xz A box
    by_contra missing
    have dia := diamondOfEdge xz ((z.property.neg_mem A).mpr missing)
    have b := (x.property.imp_mem A.neg.dia A.neg.dia.box).mp (inst x A.neg) dia
    exact boxExcludesDiamondNeg (y := y) (A := A) box
      ((canonicalBox x A.neg.dia).mp b y xy)

end PC2D1.FND04.Modal
