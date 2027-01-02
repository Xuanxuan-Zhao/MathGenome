import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Invert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Invert
open FirstOrder PC2D1.FND04.FOL Sequents Structural Function
open private invall changeVar from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] {Γ Δ Ξ Λ : Context L} {C D : Pure L}

private theorem growK (p : LKFree Γ Δ) (l : Γ ⊆ Ξ) (r : Δ ⊆ Λ) :
    ∃ q : LKFree Ξ Λ, q.height ≤ p.height := by
  obtain ⟨q,h,_⟩ := weakenK p ∅ l r
  exact ⟨q,h.le⟩

private theorem growJ (p : LJFree Γ C) (l : Γ ⊆ Ξ) :
    ∃ q : LJFree Ξ C, q.height ≤ p.height := by
  obtain ⟨q,h,_⟩ := weakenJ p ∅ l
  exact ⟨q,h.le⟩

local notation "V" => Language.Term.var

private theorem renameInstance {A : Pure L} {x a : Nat}
    (ha : a ∉ params Γ ∪ (Formula.all x A).fv)
    (p : LJFree Γ (A.inst x (.var a))) (b : Nat) :
    ∃ q : LJFree Γ (A.inst x (.var b)), q.height = p.height := by
  have l := (coversId (Γ := Γ) (Ξ := Γ) (Finset.Subset.refl _)).change
    (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
  have e : ((Formula.all x A).subst V).Alpha (Formula.all x A) := by
    rw [SubProof.identity]; rfl
  have r := changeVar e (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
  obtain ⟨y,B,h,z⟩ := invall r
  cases h
  specialize z (V a)
  simp only [Language.Term.subst,update_self] at z
  obtain ⟨q,hq,_⟩ := transportJ p _ ∅ l z
  exact ⟨q,hq⟩

/-- For implication the antecedent has already been added by weakening. -/
private inductive Projection : Pure L → Context L → Pure L → Prop
  | fst {A B Γ} : Projection (.conj A B) Γ A
  | snd {A B Γ} : Projection (.conj A B) Γ B
  | applyImp {A B Γ} (h : A ∈ Γ) : Projection (.imp A B) Γ B
  | specialize {x A Γ} (a : Nat) : Projection (.all x A) Γ (A.inst x (.var a))

private theorem Projection.add (r : Projection C Γ D) (A : Pure L) :
    Projection C (insert A Γ) D := by
  cases r with
  | fst => exact .fst
  | snd => exact .snd
  | applyImp h => exact .applyImp (Finset.mem_insert_of_mem h)
  | specialize a => exact .specialize a

private theorem projectAux (p : LJFree Γ C) (r : Projection C Γ D)
    (f : ∀ a ∈ eigenJ p, a ∉ D.fv) :
    ∃ q : LJFree Γ D, q.height ≤ p.height := by
  induction p with
  | leaf h =>
    rcases h with h | ⟨A,_,atA,m⟩
    · exact ⟨.leaf (.inl h),le_rfl⟩
    rw [Finset.mem_singleton.mp m] at atA
    cases r <;> contradiction
  | conjL h p ip =>
    obtain ⟨q,hq⟩ := ip ((r.add _).add _) (by simpa only [eigenJ] using f)
    exact ⟨.conjL h q,by simp only [LJ.height]; omega⟩
  | disjL h p q ip iq =>
    simp only [eigenJ,List.mem_append] at f
    obtain ⟨s,hs⟩ := ip (r.add _) (fun a m => f a (.inl m))
    obtain ⟨t,ht⟩ := iq (r.add _) (fun a m => f a (.inr m))
    exact ⟨.disjL h s t,by simp only [LJ.height]; omega⟩
  | impL h p q _ iq =>
    simp only [eigenJ,List.mem_append] at f
    obtain ⟨t,ht⟩ := iq (r.add _) (fun a m => f a (.inr m))
    exact ⟨.impL h p t,by simp only [LJ.height]; omega⟩
  | allL h t p ip =>
    obtain ⟨q,hq⟩ := ip (r.add _) (by simpa only [eigenJ] using f)
    exact ⟨.allL h t q,by simp only [LJ.height]; omega⟩
  | exL h a ha p ip =>
    simp only [eigenJ,List.mem_cons] at f
    obtain ⟨q,hq⟩ := ip (r.add _) (fun b m => f b (.inr m))
    refine ⟨.exL h a ?_ q,?_⟩
    · intro m
      rcases Finset.mem_union.mp m with m | m
      · exact ha (Finset.mem_union_left _ m)
      · exact f a (.inl rfl) m
    · simp only [LJ.height]; omega
  | conjR p q _ _ =>
    cases r with
    | fst => exact ⟨p,by simp only [LJ.height]; omega⟩
    | snd => exact ⟨q,by simp only [LJ.height]; omega⟩
  | impR p _ =>
    cases r with
    | applyImp h =>
      obtain ⟨q,hq⟩ := growJ p (Finset.insert_subset h (Finset.Subset.refl _))
      exact ⟨q,by simp only [LJ.height]; omega⟩
  | allR a ha p _ =>
    cases r with
    | specialize b =>
      obtain ⟨q,hq⟩ := renameInstance ha p b
      exact ⟨q,by simp only [LJ.height]; omega⟩
  | disjR₁ | disjR₂ | exR => cases r
  | cut ok => contradiction

private theorem project (p : LJFree Γ C) (r : Projection C Γ D) :
    ∃ q : LJFree Γ D, q.height ≤ p.height := by
  obtain ⟨s,hs,_,f⟩ := weakenJ p D.fv (Finset.Subset.refl _)
  rw [← hs]
  exact projectAux s r f

private theorem addTwo (A B : Pure L) (Γ : Context L) :
    Γ ⊆ insert A (insert B Γ) :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)

theorem lkConjL : Expected.lkConjL.{u,v} := by
  intro L _ Γ Δ A B p _
  exact growK p (addTwo A B Γ) (Finset.Subset.refl _)

theorem lkConjR : Expected.lkConjR.{u,v} := by
  intro L _ Γ Δ A B p _
  exact ⟨growK p (Finset.Subset.refl _) (Finset.subset_insert A Δ),
    growK p (Finset.Subset.refl _) (Finset.subset_insert B Δ)⟩

theorem lkDisjL : Expected.lkDisjL.{u,v} := by
  intro L _ Γ Δ A B p _
  exact ⟨growK p (Finset.subset_insert A Γ) (Finset.Subset.refl _),
    growK p (Finset.subset_insert B Γ) (Finset.Subset.refl _)⟩

theorem lkDisjR : Expected.lkDisjR.{u,v} := by
  intro L _ Γ Δ A B p _
  exact growK p (Finset.Subset.refl _) (addTwo A B Δ)

theorem lkImpL : Expected.lkImpL.{u,v} := by
  intro L _ Γ Δ A B p _
  exact ⟨growK p (Finset.Subset.refl _) (Finset.subset_insert A Δ),
    growK p (Finset.subset_insert B Γ) (Finset.Subset.refl _)⟩

theorem lkImpR : Expected.lkImpR.{u,v} := by
  intro L _ Γ Δ A B p _
  exact growK p (Finset.subset_insert A Γ) (Finset.subset_insert B Δ)

theorem lkAllL : Expected.lkAllL.{u,v} := by
  intro L _ Γ Δ x A p _ t
  exact growK p (Finset.subset_insert _ Γ) (Finset.Subset.refl _)

theorem lkAllR : Expected.lkAllR.{u,v} := by
  intro L _ Γ Δ x A p _ a _
  exact growK p (Finset.Subset.refl _) (Finset.subset_insert _ Δ)

theorem lkExL : Expected.lkExL.{u,v} := by
  intro L _ Γ Δ x A p _ a _
  exact growK p (Finset.subset_insert _ Γ) (Finset.Subset.refl _)

theorem lkExR : Expected.lkExR.{u,v} := by
  intro L _ Γ Δ x A p _ t
  exact growK p (Finset.Subset.refl _) (Finset.subset_insert _ Δ)

theorem ljConjL : Expected.ljConjL.{u,v} := by
  intro L _ Γ C A B p _
  exact growJ p (addTwo A B Γ)

theorem ljConjR : Expected.ljConjR.{u,v} := by
  intro L _ Γ A B p
  exact ⟨project p .fst, project p .snd⟩

theorem ljDisjL : Expected.ljDisjL.{u,v} := by
  intro L _ Γ C A B p _
  exact ⟨growJ p (Finset.subset_insert A Γ), growJ p (Finset.subset_insert B Γ)⟩

theorem ljImpL : Expected.ljImpL.{u,v} := by
  intro L _ Γ C A B p _
  exact growJ p (Finset.subset_insert B Γ)

theorem ljImpR : Expected.ljImpR.{u,v} := by
  intro L _ Γ A B p
  obtain ⟨s,hs⟩ := growJ p (Finset.subset_insert A Γ)
  obtain ⟨q,hq⟩ := project s (.applyImp (Finset.mem_insert_self ..))
  exact ⟨q,hq.trans hs⟩

theorem ljAllL : Expected.ljAllL.{u,v} := by
  intro L _ Γ C x A p _ t
  exact growJ p (Finset.subset_insert _ Γ)

theorem ljAllR : Expected.ljAllR.{u,v} := by
  intro L _ Γ x A p a _
  exact project p (.specialize a)

theorem ljExL : Expected.ljExL.{u,v} := by
  intro L _ Γ C x A p _ a _
  exact growJ p (Finset.subset_insert _ Γ)

end PC2D1.FND04.Invert
