import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Partition

namespace PC2D1.FND04.C01_09.Expected
open FirstOrder FOL Sequents Partition
universe u v

def partitionK : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {Γ Δ : Context L}, Nonempty (LK true Γ Δ) →
    ∀ G D H E, LKPartition Γ Δ G D H E → ∃ I, LKInterpolant G D H E I

def partitionJ : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {Γ : Context L} {C : Pure L}, Nonempty (LJ true Γ C) →
    ∀ G H, LJPartition Γ C G H → ∃ I, LJInterpolant G H C I

def factorK : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {A B : Pure L}, Nonempty (LK true ∅ {A.imp B}) →
    ∃ I, Nonempty (LK true ∅ {A.imp I}) ∧ Nonempty (LK true ∅ {I.imp B}) ∧
      V I ⊆ V A ∩ V B ∧ I.fv ⊆ A.fv ∩ B.fv

def factorJ : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {A B : Pure L}, Nonempty (LJ true ∅ (A.imp B)) →
    ∃ I, Nonempty (LJ true ∅ (A.imp I)) ∧ Nonempty (LJ true ∅ (I.imp B)) ∧
      V I ⊆ V A ∩ V B ∧ I.fv ⊆ A.fv ∩ B.fv

end PC2D1.FND04.C01_09.Expected
