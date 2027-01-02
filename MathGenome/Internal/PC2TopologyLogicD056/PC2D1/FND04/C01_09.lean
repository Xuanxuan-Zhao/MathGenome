import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.InterpolateJ
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.InterpolateK
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C01_09
open FirstOrder FOL Sequents Partition
open private idK idJ from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_02
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]

theorem partitionK {Γ Δ : Context L} (p : Nonempty (LK true Γ Δ))
    (G D H E : Context L) (h : LKPartition Γ Δ G D H E) :
    ∃ I, LKInterpolant G D H E I :=
  p.elim fun d => InterpolateK.interpolate d G D H E h

theorem partitionJ {Γ : Context L} {C : Pure L} (p : Nonempty (LJ true Γ C))
    (G H : Context L) (h : LJPartition Γ C G H) : ∃ I, LJInterpolant G H C I :=
  InterpolateJ.signedInterpolation p G H h

variable {A B I : Pure L}

private theorem common (s : Shared {A} ∅ ∅ {B} I) :
    V I ⊆ V A ∩ V B ∧ I.fv ⊆ A.fv ∩ B.fv := by
  obtain ⟨v,f⟩ := s
  constructor
  · rintro ⟨r,t⟩ h
    have m := v h
    cases t <;> simpa [U, contextV, reverseSigns, Sign.flip] using m
  · simpa [F, params] using f

/-- In LK the principal implication stays in the premise of right introduction. -/
private theorem dischargeK (p : LK true {A} {B}) :
    Nonempty (LK true ∅ {A.imp B}) := by
  obtain ⟨w,_⟩ := Structural.weakenK (Ξ := insert A ∅) (Λ := insert B {A.imp B})
    p ∅ (by simp) (by simp)
  exact ⟨.impR (by simp) w⟩

theorem factorK (p : Nonempty (LK true ∅ {A.imp B})) :
    ∃ I, Nonempty (LK true ∅ {A.imp I}) ∧ Nonempty (LK true ∅ {I.imp B}) ∧
      V I ⊆ V A ∩ V B ∧ I.fv ⊆ A.fv ∩ B.fv := by
  obtain ⟨d⟩ := p
  have app : LK true (insert (A.imp B) {A}) {B} :=
    .impL (A := A) (B := B) (by simp)
      (idK (A := A) (by simp) (by simp)).some
      (idK (A := B) (by simp) (by simp)).some
  have ab := LK.cut (Δ := ∅) (Ξ := {A}) rfl (A.imp B) d app
  rw [Finset.empty_union, Finset.empty_union] at ab
  obtain ⟨I,⟨l⟩,⟨r⟩,s⟩ := partitionK ⟨ab⟩ {A} ∅ ∅ {B} (by simp [LKPartition])
  exact ⟨I, dischargeK l, dischargeK r, common s⟩

theorem factorJ (p : Nonempty (LJ true ∅ (A.imp B))) :
    ∃ I, Nonempty (LJ true ∅ (A.imp I)) ∧ Nonempty (LJ true ∅ (I.imp B)) ∧
      V I ⊆ V A ∩ V B ∧ I.fv ⊆ A.fv ∩ B.fv := by
  obtain ⟨d⟩ := p
  have app : LJ true (insert (A.imp B) {A}) B :=
    .impL (A := A) (B := B) (by simp)
      (idJ (by simp)).some (idJ (by simp)).some
  have ab := LJ.cut (Ξ := {A}) rfl (A.imp B) d app
  rw [Finset.empty_union] at ab
  obtain ⟨I,⟨l⟩,⟨r⟩,s⟩ := partitionJ ⟨ab⟩ {A} ∅ (by simp [LJPartition, LKPartition])
  exact ⟨I, ⟨.impR l⟩, ⟨.impR r⟩, common s⟩

end PC2D1.FND04.C01_09
