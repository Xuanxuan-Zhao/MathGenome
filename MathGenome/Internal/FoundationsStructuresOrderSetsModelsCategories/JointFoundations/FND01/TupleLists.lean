import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TupleLists

namespace JointFoundations.FND01.TupleLists

universe u v

variable {A : Type u}

@[simp] theorem length_listEquiv (t : Tuple A) : (listEquiv A t).length = t.1 :=
  List.length_ofFn

@[simp] theorem listEquiv_nil : listEquiv A nil = [] :=
  List.ofFn_zero (f := Fin.elim0)

@[simp] theorem listEquiv_prepend (a : A) (t : Tuple A) :
    listEquiv A (prepend a t) = a :: listEquiv A t := by
  change List.ofFn (Fin.cons a t.2) = a :: List.ofFn t.2
  simp [List.ofFn_succ]

theorem correspondence : ∀ (A : Type u),
    (∀ t : Tuple A, (listEquiv A t).length = t.1) ∧
    listEquiv A nil = [] ∧
    (∀ (a : A) (t : Tuple A), listEquiv A (prepend a t) = a :: listEquiv A t) :=
  fun _ => ⟨length_listEquiv, listEquiv_nil, listEquiv_prepend⟩

theorem prepend_ne_nil (a : A) (t : Tuple A) : prepend a t ≠ nil :=
  fun eq => Nat.succ_ne_zero t.1 (congrArg Sigma.fst eq)

theorem decomposition : ∀ (A : Type u),
    (∀ (a : A) (t : Tuple A), prepend a t ≠ nil) ∧
    (∀ t : Tuple A, t = nil ∨ ∃! p : A × Tuple A, t = prepend p.1 p.2) := by
  intro A
  refine ⟨prepend_ne_nil, fun t => ?_⟩
  cases ht : listEquiv A t with
  | nil => exact Or.inl ((listEquiv A).injective (ht.trans listEquiv_nil.symm))
  | cons a l =>
    right
    refine ⟨(a, (listEquiv A).symm l), ?_, ?_⟩
    · apply (listEquiv A).injective
      simp [ht]
    · rintro ⟨b, s⟩ hs
      change t = prepend b s at hs
      rw [hs, listEquiv_prepend] at ht
      obtain ⟨rfl, rfl⟩ := List.cons.inj ht
      simp

theorem recursion : ∀ (A : Type u) (B : Type v) (e : B) (h : A × B → B),
    ∃! f : Tuple A → B, f nil = e ∧ ∀ a t, f (prepend a t) = h (a, f t) := by
  intro A B e h
  let f : Tuple A → B := fun t => (listEquiv A t).foldr (fun a b => h (a, b)) e
  have base : f nil = e := by simp [f]
  have step (a : A) (t : Tuple A) : f (prepend a t) = h (a, f t) := by simp [f]
  refine ⟨f, ⟨base, step⟩, ?_⟩
  rintro g ⟨gbase, gstep⟩
  funext t
  suffices ∀ l : List A, ∀ s : Tuple A, listEquiv A s = l → g s = f s from
    this _ t rfl
  intro l
  induction l with
  | nil =>
    intro s hs
    have eq := (listEquiv A).injective (hs.trans listEquiv_nil.symm)
    rw [eq, gbase, base]
  | cons a l ih =>
    intro s hs
    have eq : s = prepend a ((listEquiv A).symm l) := by
      apply (listEquiv A).injective
      simp [hs]
    rw [eq, gstep, step, ih _ ((listEquiv A).apply_symm_apply l)]

end JointFoundations.FND01.TupleLists
