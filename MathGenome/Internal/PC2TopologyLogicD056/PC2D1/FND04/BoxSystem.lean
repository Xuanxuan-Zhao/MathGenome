import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoxSystem

namespace PC2D1.FND04.BoxSystem
open Modal Formula
universe u

def solver := solve

theorem sat_subst (M : Model) (σ : Atom → Formula) (A : Formula) (w : M.W) :
    M.Sat w (subst σ A) ↔
      (Model.mk M.toFrame (fun p => {x | M.Sat x (σ p)})).Sat w A := by
  induction A generalizing w <;> simp_all only [subst, Model.Sat]
  all_goals rfl

theorem uniform (F : Frame) (A : Formula) (σ : Atom → Formula)
    (h : F.Valid A) : F.Valid (subst σ A) := by
  intro V w
  exact (sat_subst (Model.mk F V) σ A w).mpr (h _ w)

private theorem inheritBox (M : Model) (h : GLFrame M.toFrame) {x y : M.W}
    (e : M.R x y) {A : Formula} (hx : M.Sat x (box A)) : M.Sat y (box A) := by
  rw [Model.Sat] at hx ⊢
  exact fun z f => hx z (h.2.1 e f)

private theorem agree (M : Model) (h : GLFrame M.toFrame) (p : Atom)
    (C A : Formula) (x : M.W) (hx : M.Sat x (box C)) :
    M.Sat x (subst (replaceAtom p (box C)) A) ↔
    M.Sat x (subst (replaceAtom p top) A) := by
  induction A generalizing x with
  | atom q =>
    by_cases e : q = p
    · simp only [subst, replaceAtom, ite_eq_left e, hx, Model.Sat]
    · simp [subst, replaceAtom, e]
  | box A ih =>
    simp only [subst, Model.Sat]
    exact forall_congr' fun y => forall_congr' fun e => ih y (inheritBox M h e hx)
  | neg A ih => simp only [subst, Model.Sat, ih x hx]
  | conj A B i j | disj A B i j | imp A B i j | iff A B i j =>
    simp only [subst, Model.Sat, i x hx, j x hx]
  | bot | top => simp only [subst]

theorem single (F : Frame) (h : GLFrame F) (p : Atom) (B : Formula) :
    F.Valid (iff (fixedBox p B) (box (subst (replaceAtom p (fixedBox p B)) B))) := by
  intro V w
  let M := Model.mk F V
  let C := subst (replaceAtom p top) B
  let D := subst (replaceAtom p (box C)) B
  rw [Model.Sat]
  change M.Sat w (box C) ↔ M.Sat w (box D)
  have : Finite F.W := h.1
  let r : F.W → F.W → Prop := fun y x => F.R x y
  have : IsTrans F.W r := ⟨fun _ _ _ e f => h.2.1 f e⟩
  have : Std.Irrefl r := ⟨h.2.2⟩
  induction w using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h x ih =>
    constructor
    · intro hx
      rw [Model.Sat]
      intro y e
      apply (agree M h p C B y (inheritBox M h e hx)).mpr
      rw [Model.Sat] at hx
      exact hx y e
    · intro hx
      rw [Model.Sat]
      intro y e
      have hy := (ih y e).mpr (inheritBox M h e hx)
      apply (agree M h p C B y hy).mp
      rw [Model.Sat] at hx
      exact hx y e

theorem subst_comp (τ σ : Atom → Formula) (A : Formula) :
    subst τ (subst σ A) = subst (fun i => subst τ (σ i)) A := by
  induction A <;> simp_all only [subst]

theorem simultaneous (F : Frame) (h : GLFrame F) (ps : List Atom) (nd : ps.Nodup)
    (B : Atom → Formula) (i : Atom) (hi : i ∈ ps) :
    F.Valid (iff (solve ps B i) (box (subst (solve ps B) (B i)))) := by
  induction ps generalizing B i with
  | nil => simp at hi
  | cons p ps ih =>
    let σ := replaceAtom p (fixedBox p (B p))
    let B' := fun j => subst σ (B j)
    let τ := solve ps B'
    change F.Valid (iff (subst τ (σ i)) (box (subst (fun j => subst τ (σ j)) (B i))))
    rw [← subst_comp]
    rcases List.mem_cons.mp hi with e | hi
    · subst i
      rw [show σ p = fixedBox p (B p) by simp [σ, replaceAtom]]
      simpa only [subst] using uniform F _ τ (single F h p (B p))
    · have ne : i ≠ p := fun e => (List.nodup_cons.mp nd).1 (e ▸ hi)
      rw [show σ i = atom i by simp [σ, replaceAtom, ne], subst]
      exact ih (List.nodup_cons.mp nd).2 B' i hi

theorem empty (B : Atom → Formula) : solve [] B = atom := rfl

theorem parameters (ps : List Atom) (B : Atom → Formula) (i : Atom)
    (hi : i ∉ ps) : solve ps B i = atom i := by
  induction ps generalizing B with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [solve, replaceAtom, hi.1, subst, ih _ hi.2]

theorem atom_of_subst (σ : Atom → Formula) (A : Formula) (a : Atom)
    (ha : a ∈ (subst σ A).atoms) : ∃ b ∈ A.atoms, a ∈ (σ b).atoms := by
  induction A with
  | atom b => exact ⟨b, by simp [Formula.atoms], ha⟩
  | top | bot => simp [subst, Formula.atoms] at ha
  | neg A ih | box A ih => exact ih ha
  | conj A B i j | disj A B i j | imp A B i j | iff A B i j =>
    simp only [subst, Formula.atoms, Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · obtain ⟨b,hb,hab⟩ := i ha
      exact ⟨b, Or.inl hb, hab⟩
    · obtain ⟨b,hb,hab⟩ := j ha
      exact ⟨b, Or.inr hb, hab⟩

theorem fixedBox_atoms (p : Atom) (B : Formula) (a : Atom)
    (ha : a ∈ (fixedBox p B).atoms) : a ≠ p ∧ a ∈ B.atoms := by
  obtain ⟨b,hb,h⟩ := atom_of_subst (replaceAtom p top) B a ha
  by_cases e : b = p
  · simp [replaceAtom, e, Formula.atoms] at h
  · simp [replaceAtom, e, Formula.atoms] at h
    exact h.symm ▸ And.intro e hb

theorem support (ps : List Atom) (B : Atom → Formula) (i : Atom) (hi : i ∈ ps)
    (a : Atom) (ha : a ∈ (solve ps B i).atoms) :
    a ∉ ps ∧ ∃ j ∈ ps, a ∈ (B j).atoms := by
  induction ps generalizing B i with
  | nil => simp at hi
  | cons p ps ih =>
    let σ := replaceAtom p (fixedBox p (B p))
    let B' := fun j => subst σ (B j)
    let τ := solve ps B'
    have step (j : Atom) (hj : j ∈ ps) (h : a ∈ (τ j).atoms) :
        a ∉ p :: ps ∧ ∃ k ∈ p :: ps, a ∈ (B k).atoms := by
      obtain ⟨hn,k,hk,hak⟩ := ih B' j hj h
      obtain ⟨b,hb,hab⟩ := atom_of_subst σ (B k) a hak
      by_cases e : b = p
      · have hf : a ∈ (fixedBox p (B p)).atoms := by simpa [σ, replaceAtom, e] using hab
        obtain ⟨ne,hm⟩ := fixedBox_atoms p (B p) a hf
        exact ⟨by simp [ne, hn], p, by simp, hm⟩
      · simp [σ, replaceAtom, e, Formula.atoms] at hab
        exact ⟨by simp [hab ▸ hn, hab, e], k, List.mem_cons_of_mem _ hk, hab.symm ▸ hb⟩
    change a ∈ (subst τ (σ i)).atoms at ha
    by_cases e : i = p
    · rw [show σ i = fixedBox p (B p) by simp [σ, replaceAtom, e]] at ha
      obtain ⟨b,hb,hab⟩ := atom_of_subst τ _ a ha
      by_cases hm : b ∈ ps
      · exact step b hm hab
      · rw [show τ b = atom b from parameters ps B' b hm] at hab
        simp [Formula.atoms] at hab
        subst a
        obtain ⟨ne,hf⟩ := fixedBox_atoms p (B p) b hb
        exact ⟨by simp [ne, hm], p, by simp, hf⟩
    · rw [show σ i = atom i by simp [σ, replaceAtom, e], subst] at ha
      exact step i ((List.mem_cons.mp hi).resolve_left e) ha

end PC2D1.FND04.BoxSystem
