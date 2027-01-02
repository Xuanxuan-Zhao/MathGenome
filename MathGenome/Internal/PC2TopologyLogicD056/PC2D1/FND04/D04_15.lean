import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_15
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BoxSystem
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_14

namespace PC2D1.FND04.Guarded
open Modal Formula
open BoxSystem hiding subst
local notation "sub" => BoxSystem.subst

def algorithm := compute

private theorem below {a : Atom} {A : Formula} (ha : a ∈ A.atoms) : a < bound A := by
  induction A with
  | atom b => simp [atoms] at ha; simp [bound, ha]
  | bot | top => simp [atoms] at ha
  | neg C i | box C i => exact i ha
  | conj C D i j | disj C D i j | imp C D i j | iff C D i j =>
    rw [bound, lt_max_iff]
    exact (Finset.mem_union.mp ha).imp i j

private theorem fresh {a : Atom} {A : Formula} (ha : a ∈ A.atoms) : a ∉ names A :=
  fun h => (Nat.not_le_of_lt (below ha)) (List.mem_range'_1.mp h).1

private theorem key_mem {A B : Formula} (h : B ∈ bodies A) : key A B ∈ names A :=
  List.mem_range'_1.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.idxOf_lt_length_of_mem h) _⟩

private theorem body_atoms {A B : Formula} (h : B ∈ bodies A) : B.atoms ⊆ A.atoms := by
  induction A with
  | atom _ | top | bot => simp [bodies] at h
  | neg C i => exact i h
  | box C => simp [bodies] at h; subst B; exact Finset.Subset.refl _
  | conj C D i j | disj C D i j | imp C D i j | iff C D i j =>
    rcases List.mem_append.mp h with h | h
    · exact fun _ ha => Finset.mem_union.mpr (.inl (i h ha))
    · exact fun _ ha => Finset.mem_union.mpr (.inr (j h ha))

private theorem skeleton_atoms {p a : Atom} {A C : Formula} (g : guarded p C)
    (ha : a ∈ (skeleton A C).atoms) :
    (a ≠ p ∧ a ∈ C.atoms) ∨ ∃ B ∈ bodies C, a = key A B := by
  induction C with
  | atom b => simp [skeleton, atoms] at ha; subst a; exact .inl ⟨g, by simp [atoms]⟩
  | bot | top => simp [skeleton, atoms] at ha
  | neg C i => exact i g ha
  | box C => exact .inr ⟨C, by simp [bodies], by simpa [skeleton, atoms] using ha⟩
  | conj C D i j | disj C D i j | imp C D i j | iff C D i j =>
    rw [guarded] at g
    simp only [skeleton, atoms, Finset.mem_union] at ha
    simp only [atoms, Finset.mem_union, bodies, List.mem_append]
    rcases ha with h | h
    · rcases i g.1 h with ⟨n,m⟩ | ⟨B,m,e⟩
      · exact .inl ⟨n, .inl m⟩
      · exact .inr ⟨B, .inl m, e⟩
    · rcases j g.2 h with ⟨n,m⟩ | ⟨B,m,e⟩
      · exact .inl ⟨n, .inr m⟩
      · exact .inr ⟨B, .inr m, e⟩

private theorem remaining {p a : Atom} {A : Formula} (g : guarded p A)
    (hn : a ∉ names A) (ha : a ∈ (skeleton A A).atoms) : a ≠ p ∧ a ∈ A.atoms := by
  rcases skeleton_atoms g ha with h | ⟨B,m,rfl⟩
  · exact h
  · exact (hn (key_mem m)).elim

theorem compute_atoms {p a : Atom} {A : Formula} (g : guarded p A)
    (ha : a ∈ (compute p A).atoms) : a ≠ p ∧ a ∈ A.atoms := by
  obtain ⟨i,hi,h⟩ := atom_of_subst _ _ _ ha
  by_cases m : i ∈ names A
  · obtain ⟨hn,j,_,hj⟩ := support _ _ _ m _ h
    unfold equation at hj
    obtain ⟨b,hb,hab⟩ := atom_of_subst _ _ _ hj
    by_cases e : b = p
    · apply remaining g hn
      simpa [replaceAtom, e] using hab
    · simp [replaceAtom, e, atoms] at hab
      subst a
      refine ⟨e, ?_⟩
      cases he : (bodies A)[j - bound A]? with
      | none => simp [he, atoms] at hb
      | some B =>
        rw [he] at hb
        exact body_atoms (List.mem_of_getElem? he) hb
  · rw [parameters _ _ _ m] at h
    simp [atoms] at h
    subst a
    exact remaining g m hi


private theorem sub_eq {σ τ : Atom → Formula} {B : Formula}
    (h : ∀ a ∈ B.atoms, σ a = τ a) : sub σ B = B.subst τ := by
  induction B with
  | atom a => exact h a (by simp [atoms])
  | bot | top => rfl
  | neg C i | box C i => simp only [BoxSystem.subst, Formula.subst, i h]
  | conj C D i j | disj C D i j | imp C D i j | iff C D i j =>
    have l := i (fun a m => h a (Finset.mem_union.mpr (.inl m)))
    have r := j (fun a m => h a (Finset.mem_union.mpr (.inr m)))
    simp only [BoxSystem.subst, Formula.subst, l, r]

private theorem at_key (p : Atom) {A B : Formula} (h : B ∈ bodies A) :
    sub (solve (names A) (equation p A)) (equation p A (key A B)) =
      B.subst (replaceAtom p (compute p A)) := by
  have e : equation p A (key A B) = sub (replaceAtom p (skeleton A A)) B := by
    simp [equation, key, List.getElem?_idxOf h]
  rw [e, subst_comp]
  apply sub_eq
  intro a ha
  by_cases eq : a = p
  · simp [replaceAtom, eq, compute]
  · simp [replaceAtom, eq, BoxSystem.subst, parameters _ _ _ (fresh (body_atoms h ha))]

private theorem rebuild (F : Frame) (hf : GLFrame F) (V : Atom → Set F.W) (x : F.W)
    {p : Atom} {A C : Formula} (g : guarded p C)
    (s : C.atoms ⊆ A.atoms) (t : ∀ B ∈ bodies C, B ∈ bodies A) :
    (Model.mk F V).Sat x (sub (solve (names A) (equation p A)) (skeleton A C)) ↔
    (Model.mk F V).Sat x (C.subst (replaceAtom p (compute p A))) := by
  induction C with
  | atom a =>
    have ne : a ≠ p := g
    have m : a ∈ A.atoms := s (by simp [atoms])
    simp [skeleton, BoxSystem.subst, Formula.subst, replaceAtom, ne, parameters _ _ _ (fresh m)]
  | top | bot => rfl
  | neg C i =>
    simp only [skeleton, BoxSystem.subst, Formula.subst, Model.Sat, i g s t]
  | box B =>
    have m := t B (by simp [bodies])
    have nd : (names A).Nodup := List.nodup_range' 1
    have h := simultaneous F hf _ nd (equation p A) _ (key_mem m) V x
    rw [at_key p m, Model.Sat] at h
    exact h
  | conj C D i j | disj C D i j | imp C D i j | iff C D i j =>
    rw [guarded] at g
    have l := i g.1 (fun _ m => s (Finset.mem_union.mpr (.inl m)))
      (fun B m => t B (List.mem_append.mpr (.inl m)))
    have r := j g.2 (fun _ m => s (Finset.mem_union.mpr (.inr m)))
      (fun B m => t B (List.mem_append.mpr (.inr m)))
    simp only [skeleton, BoxSystem.subst, Formula.subst, Model.Sat, l, r]

theorem correct (p : Atom) (A : Formula) (g : guarded p A) :
    (∀ a ∈ (algorithm p A).atoms, a ≠ p ∧ a ∈ A.atoms) ∧ solution p A (algorithm p A) := by
  refine ⟨fun _ => compute_atoms g, (glFiniteCompleteness.{0} _).mpr ?_⟩
  intro F hf ht hi V x
  rw [Model.Sat]
  exact rebuild F ⟨hf, fun {_ _ _} => ht _ _ _, hi⟩ V x g (Finset.Subset.refl A.atoms)
    (fun _ m => m)


/-- A guarded formula only needs agreement strictly above x. For an unguarded
subformula reached through a box we also have agreement at its own point. -/
private theorem agree (M : Model) (ht : ∀ x y z, M.R x y → M.R y z → M.R x z)
    (p : Atom) (H K A : Formula) (x : M.W)
    (here : guarded p A ∨ (M.Sat x H ↔ M.Sat x K))
    (above : ∀ y, M.R x y → (M.Sat y H ↔ M.Sat y K)) :
    M.Sat x (A.subst (replaceAtom p H)) ↔ M.Sat x (A.subst (replaceAtom p K)) := by
  induction A generalizing x with
  | atom a =>
    by_cases e : a = p
    · subst a
      simpa [Formula.subst, replaceAtom] using here.resolve_left
        (show ¬ guarded p (atom p) from fun h => h rfl)
    · simp [Formula.subst, replaceAtom, e]
  | top | bot => rfl
  | box A i =>
    simp only [Formula.subst, Model.Sat]
    exact forall_congr' fun y => forall_congr' fun e =>
      i y (.inr (above y e)) (fun z f => above z (ht x y z e f))
  | neg A i => simp only [Formula.subst, Model.Sat, i x here above]
  | conj A B i j | disj A B i j | imp A B i j | iff A B i j =>
    rw [guarded] at here
    have l := i x (here.imp_left And.left) above
    have r := j x (here.imp_left And.right) above
    simp only [Formula.subst, Model.Sat, l, r]

theorem unique (p : Atom) (A : Formula) (g : guarded p A)
    (H K : Formula) (_h : p ∉ H.atoms) (_k : p ∉ K.atoms)
    (h : solution p A H) (k : solution p A K) : TheoremProof GL (iff H K) := by
  apply (glFiniteCompleteness.{0} _).mpr
  intro F hf ht hi V w
  let r : F.W → F.W → Prop := fun y x => F.R x y
  have : IsTrans F.W r := ⟨fun _ _ _ e f => ht _ _ _ f e⟩
  have : Std.Irrefl r := ⟨hi⟩
  rw [Model.Sat]
  induction w using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h x ih =>
    have a := glSound h F hf ht hi V x
    have b := glSound k F hf ht hi V x
    rw [Model.Sat] at a b
    exact a.trans ((agree (Model.mk F V) ht p H K A x (.inl g) ih).trans b.symm)

end PC2D1.FND04.Guarded
