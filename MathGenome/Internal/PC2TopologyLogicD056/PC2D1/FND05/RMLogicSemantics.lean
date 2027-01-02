import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogicSemantics
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND05.RMLogic.Semantics
open PC2D1.FND04 TwoSort Function
open FOL.SubProof (termDep)
open FOL.Formula (leafCode)
universe w
variable {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S]

theorem dep (a : Formula) {ρ ρ' : Nat → M} {η η' : Nat → S}
    (h : ∀ i ∈ a.fv, ρ i = ρ' i) (k : ∀ i ∈ a.fs, η i = η' i) :
    a.Realize S ρ η ↔ a.Realize S ρ' η' := by
  induction a generalizing ρ ρ' η η' with
  | equal s t =>
    simp only [Formula.Realize]
    rw [termDep s ρ ρ' (fun i hi => h i (Finset.mem_union_left _ hi)),
        termDep t ρ ρ' (fun i hi => h i (Finset.mem_union_right _ hi))]
  | setEq u v =>
    simp only [Formula.Realize]
    rw [k u (by simp [Formula.fs]), k v (by simp [Formula.fs])]
  | mem t u =>
    simp only [Formula.Realize]
    rw [termDep t ρ ρ' h, k u (by simp [Formula.fs])]
  | neg a ih => exact not_congr (ih h k)
  | imp a b ia ib =>
    exact imp_congr (ia (fun i hi => h i (Finset.mem_union_left _ hi))
      (fun i hi => k i (Finset.mem_union_left _ hi)))
      (ib (fun i hi => h i (Finset.mem_union_right _ hi))
      (fun i hi => k i (Finset.mem_union_right _ hi)))
  | all x a ih =>
    simp only [Formula.Realize]
    refine forall_congr' fun m => ih ?_ k
    intro i hi
    by_cases e : i = x
    · simp [e]
    rw [update_of_ne e, update_of_ne e]
    exact h i (Finset.mem_erase.mpr ⟨e,hi⟩)
  | allSet u a ih =>
    simp only [Formula.Realize]
    refine forall_congr' fun U => ih h ?_
    intro i hi
    by_cases e : i = u
    · simp [e]
    rw [update_of_ne e, update_of_ne e]
    exact k i (Finset.mem_erase.mpr ⟨e,hi⟩)

private theorem fresh (x : Nat) (s : Finset Nat) : Formula.binder x s ∉ s := by
  unfold Formula.binder
  split
  · exact fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  · assumption

theorem substitution : ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) (ρ : Nat → M) (η : Nat → S),
  (a.subst σ τ).Realize S ρ η ↔ a.Realize S (fun i => (σ i).realize ρ) (η ∘ τ) := by
  intro M _ _ S _ a σ τ ρ η
  induction a generalizing σ τ ρ η with
  | all x a ih =>
    simp only [Formula.subst, Formula.Realize, ih]
    refine forall_congr' fun m => dep S a ?_ (fun _ _ => rfl)
    intro i hi
    by_cases e : i = x
    · simp [e]
    rw [update_of_ne e, update_of_ne e]
    apply termDep
    intro j hj
    apply update_of_ne
    intro he
    exact fresh x _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_erase.mpr ⟨e,hi⟩, he ▸ hj⟩)
  | allSet u a ih =>
    simp only [Formula.subst, Formula.Realize, ih]
    refine forall_congr' fun U => dep S a (fun _ _ => rfl) ?_
    intro i hi
    by_cases e : i = u
    · simp [e]
    simp only [comp_apply, update_of_ne e]
    apply update_of_ne
    intro he
    exact fresh u _ (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨e,hi⟩, he⟩)
  | _ => simp_all [Formula.subst, Formula.Realize]

/-- Enter a binder in a coded assignment. Even slots always denote free names. -/
private def push {A : Type w} (r : Nat → A) (m : A) (i : Nat) :=
  if i % 2 = 0 then r i else if i = 1 then m else r (i - 2)

private theorem push_comp {A : Type w} (r : Nat → A) (m : A) (x : Nat) (xs : List Nat) :
    push r m ∘ leafCode (x :: xs) = update (r ∘ leafCode xs) x m := by
  funext i
  by_cases e : i = x
  · simp [e, leafCode, push]
  rw [update_of_ne e]
  by_cases hi : i ∈ xs
  · simp only [comp_apply, leafCode, List.mem_cons, e, false_or, hi, ite_true,
      List.idxOf_cons, beq_iff_eq, Ne.symm e, ite_false, push]
    split
    · omega
    split
    · omega
    congr 1
  · simp [leafCode, push, hi, e]

private def evalCode : Formula → (Nat → M) → (Nat → S) → Prop
  | .equal s t, ρ, _ => s.realize ρ = t.realize ρ
  | .setEq u v, _, η => η u = η v
  | .mem t u, ρ, η => t.realize ρ ∈ (η u).val
  | .neg a, ρ, η => ¬ evalCode a ρ η
  | .imp a b, ρ, η => evalCode a ρ η → evalCode b ρ η
  | .all _ a, ρ, η => ∀ m, evalCode a (push ρ m) η
  | .allSet _ a, ρ, η => ∀ U, evalCode a ρ (push η U)

private theorem code_correct (a : Formula) (xs us : List Nat) (ρ : Nat → M) (η : Nat → S) :
    evalCode S (a.alphaCode xs us) ρ η ↔
      a.Realize S (ρ ∘ leafCode xs) (η ∘ leafCode us) := by
  induction a generalizing xs us ρ η <;>
    simp [Formula.alphaCode, evalCode, Formula.Realize, *, push_comp]

theorem alpha : ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] {a b : Formula}, a.Alpha b → ∀ ρ η, a.Realize S ρ η ↔ b.Realize S ρ η := by
  intro M _ _ S _ a b h ρ η
  have aux (c : Formula) :
      evalCode S (c.alphaCode [] []) (fun i => ρ (i / 2)) (fun i => η (i / 2)) ↔
      c.Realize S ρ η := by
    rw [code_correct]
    simp [Function.comp_def, leafCode]
  rw [← aux a, ← aux b, show a.alphaCode [] [] = b.alphaCode [] [] from h]

theorem realizeInst {a b : Formula} {x : Nat} {t : Tm}
    (h : (a.inst x t).Alpha b) (ρ : Nat → M) (η : Nat → S) :
    b.Realize S ρ η ↔ a.Realize S (update ρ x (t.realize ρ)) η := by
  rw [← alpha S h, Formula.inst, substitution]
  refine dep S a ?_ (fun _ _ => rfl)
  intro i _
  by_cases e : i = x <;> simp [FOL.single, e]

theorem realizeInstSet {a b : Formula} {u v : Nat}
    (h : (a.instSet u v).Alpha b) (ρ : Nat → M) (η : Nat → S) :
    b.Realize S ρ η ↔ a.Realize S ρ (update η u (η v)) := by
  rw [← alpha S h, Formula.instSet, substitution]
  refine dep S a (fun _ _ => rfl) ?_
  intro i _
  by_cases e : i = u <;> simp [e]

theorem updateSet (a : Formula) {u : Nat} (h : u ∉ a.fs)
    (ρ : Nat → M) (η : Nat → S) (U : S) :
    a.Realize S ρ (update η u U) ↔ a.Realize S ρ η :=
  dep S a (fun _ _ => rfl) fun i hi => update_of_ne (fun (e : i = u) => h (e ▸ hi)) U η

private theorem taut {n : Nat} (p : HilbertSyntax.Pattern n) (f : Fin n → Formula)
    (h : ∀ v, p.eval v = true) : Valid S (fill p f) := by
  classical
  intro ρ η
  let v := fun i => decide ((f i).Realize S ρ η)
  have aux (q : HilbertSyntax.Pattern n) :
      (fill q f).Realize S ρ η ↔ q.eval v = true := by
    induction q with
    | letter => simp [fill, HilbertSyntax.Pattern.eval, v]
    | neg a ih =>
      simp [fill, Formula.Realize, HilbertSyntax.Pattern.eval, ih]
    | imp a b ia ib =>
      simp [fill, Formula.Realize, HilbertSyntax.Pattern.eval, ia, ib]
      grind
  exact (aux p).mpr (h v)

theorem sound : ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] {T : Theory} {a : Formula}, Models S T → Derives T a → Valid S a := by
  intro M _ _ S _ T a H d
  obtain ⟨d⟩ := d
  induction d with
  | premise s h => exact H s h
  | taut p f h => exact taut S p f h
  | inst x a t b h =>
    intro ρ η
    simp only [Formula.Realize, realizeInst S h]
    exact fun ha => ha _
  | instSet u a v b h =>
    intro ρ η
    simp only [Formula.Realize, realizeInstSet S h]
    exact fun ha => ha _
  | dist x a b h =>
    intro ρ η
    simp only [Formula.Realize]
    intro hab ha m
    apply hab m
    exact (dep S a (fun i hi => update_of_ne (fun (e : i = x) => h (e ▸ hi)) m ρ)
      (fun _ _ => rfl)).mpr ha
  | distSet u a b h =>
    intro ρ η
    simp only [Formula.Realize]
    exact fun hab ha U => hab U ((updateSet S a h ρ η U).mpr ha)
  | refl | reflSet => simp [Valid, Formula.Realize]
  | replace x a s t b c hs ht =>
    intro ρ η
    simp only [Formula.Realize, realizeInst S hs, realizeInst S ht]
    intro e
    rw [e]
    exact id
  | replaceSet w a u v b c hu hv =>
    intro ρ η
    simp only [Formula.Realize, realizeInstSet S hu, realizeInstSet S hv]
    intro e
    rw [e]
    exact id
  | mp _ _ major minor =>
    intro ρ η
    have h := major ρ η
    rw [Formula.Realize] at h
    exact h (minor ρ η)
  | gen x _ ih =>
    intro ρ η
    rw [Formula.Realize]
    exact fun m => ih _ _
  | genSet u _ ih =>
    intro ρ η
    rw [Formula.Realize]
    exact fun U => ih _ _

theorem validClose (a : Formula) : Valid S (close a).val ↔ Valid S a := by
  have hn (l : List Nat) : Valid S (l.foldr Formula.all a) ↔ Valid S a := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      refine Iff.trans ?_ ih
      simp only [List.foldr, Valid, Formula.Realize]
      exact ⟨fun h ρ η => by simpa using h ρ η (ρ x), fun h ρ η m => h _ _⟩
  have hs (b : Formula) (l : List Nat) :
      Valid S (l.foldr Formula.allSet b) ↔ Valid S b := by
    induction l with
    | nil => rfl
    | cons u us ih =>
      refine Iff.trans ?_ ih
      simp only [List.foldr, Valid, Formula.Realize]
      exact ⟨fun h ρ η => by simpa using h ρ η (η u), fun h ρ η U => h _ _⟩
  unfold close
  exact (hs _ _).trans (hn _)

private theorem realizeIff (a b : Formula) (ρ : Nat → M) (η : Nat → S) :
    (a.iff b).Realize S ρ η ↔ (a.Realize S ρ η ↔ b.Realize S ρ η) := by
  simp only [Formula.iff, Formula.conj, Formula.Realize]
  grind

theorem comprehend : ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (a : Formula) (x u : Nat), u ∉ a.fs → (Valid S (comprehension x u a).val ↔
    ∀ ρ η, ∃ U : S, ∀ m, m ∈ U.val ↔ a.Realize S (update ρ x m) η) := by
  intro M _ _ S _ a x u hu
  rw [comprehension, validClose]
  simp only [Valid, Formula.exSet, Formula.Realize, realizeIff,
    FirstOrder.Language.Term.realize_var, update_self, updateSet S a hu, not_forall, not_exists, not_not]

end PC2D1.FND05.RMLogic.Semantics
