import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.FiniteProjectionAssignments
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorIdentity
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ByContra

/-! Simultaneous projection interpretations for finite families of identities (TC11). -/

namespace TopicsUA.Tame

open UniversalAlgebra

universe s w u

variable {S : Signature.{s}} {K : SetAlgClass.{s, w} S}

private theorem eval_diagonal {n : Nat} (t : IdempotentTerm K n)
    {B : SetAlg.{s, w} S} (hB : K B) (a : B.Carrier) :
    t.val.eval B.algebra (fun _ => a) = a :=
  ((isIdempotentTerm_iff_eval B.algebra t.val).mp ⟨t.property.1, t.property.2 B hB⟩).2 a

private theorem idempotent_of_eval {n : Nat} {t : Term S (Fin n)} (hn : 0 < n)
    (h : ∀ B : SetAlg.{s, w} S, K B → ∀ a : B.Carrier,
      t.eval B.algebra (fun _ => a) = a) :
    IsIdempotentTermIn K t := by
  refine ⟨hn, fun B hB => ?_⟩
  exact ((isIdempotentTerm_iff_eval B.algebra t).mpr ⟨hn, h B hB⟩).2

/-- Apply the inner term to each row and the outer term to the row outputs. -/
private def matrixTerm {m n : Nat} (outer : Term S (Fin m)) (inner : Term S (Fin n)) :
    Term S (Fin (m * n)) :=
  outer.subst fun i => inner.rename fun j => finProdFinEquiv (i, j)

private theorem eval_matrixTerm {m n : Nat} (outer : Term S (Fin m)) (inner : Term S (Fin n))
    {A : Type u} (M : Algebra S A) (a : Fin (m * n) → A) :
    (matrixTerm outer inner).eval M a =
      outer.eval M (fun i => inner.eval M (fun j => a (finProdFinEquiv (i, j)))) := by
  simp only [matrixTerm, Term.eval_subst, Term.eval_rename, Function.comp_def]

private theorem eval_matrixTerm_minor {m n : Nat}
    (outer : Term S (Fin m)) (inner : Term S (Fin n))
    {X : Type} (word : Fin m → Fin n → X) {A : Type u} (M : Algebra S A) (a : X → A) :
    ((matrixTerm outer inner).rename
        (fun k => word (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).eval M a =
      outer.eval M (fun i => inner.eval M (fun j => a (word i j))) := by
  simp only [Term.eval_rename, eval_matrixTerm, Function.comp_apply, Equiv.symm_apply_apply]

private def idempotentMatrix {m n : Nat}
    (outer : IdempotentTerm K m) (inner : IdempotentTerm K n) : IdempotentTerm K (m * n) :=
  ⟨matrixTerm outer.val inner.val,
    idempotent_of_eval (Nat.mul_pos outer.property.1 inner.property.1) (by
      intro B hB a
      simp only [eval_matrixTerm, eval_diagonal inner hB, eval_diagonal outer hB])⟩

private def IsMinor {m n : Nat} (h : IdempotentTerm K m) (t : IdempotentTerm K n)
    (word : Fin m → Fin n) : Prop :=
  K.SatisfiesIdentity (h.val.rename word) t.val

private theorem matrix_outer_minor {m n : Nat}
    (outer : IdempotentTerm K m) (inner : IdempotentTerm K n) :
    IsMinor (idempotentMatrix outer inner) outer (Prod.fst ∘ finProdFinEquiv.symm) := by
  intro B hB a
  change ((matrixTerm outer.val inner.val).rename
    (fun k => (finProdFinEquiv.symm k).1)).eval B.algebra a = _
  rw [eval_matrixTerm_minor outer.val inner.val (fun i _ => i)]
  simp only [eval_diagonal inner hB]

private theorem matrix_inner_minor {m n : Nat}
    (outer : IdempotentTerm K m) (inner : IdempotentTerm K n) :
    IsMinor (idempotentMatrix outer inner) inner (Prod.snd ∘ finProdFinEquiv.symm) := by
  intro B hB a
  change ((matrixTerm outer.val inner.val).rename
    (fun k => (finProdFinEquiv.symm k).2)).eval B.algebra a = _
  rw [eval_matrixTerm_minor outer.val inner.val (fun _ j => j)]
  exact eval_diagonal outer hB _

private theorem IsMinor.trans {m n p : Nat}
    {h : IdempotentTerm K m} {t : IdempotentTerm K n} {u : IdempotentTerm K p}
    {word : Fin m → Fin n} {minor : Fin n → Fin p}
    (ht : IsMinor h t word) (hu : IsMinor t u minor) :
    IsMinor h u (minor ∘ word) := by
  intro B hB a
  simpa only [Term.eval_rename, Function.comp_assoc] using
    (ht B hB (a ∘ minor)).trans (by simpa only [Term.eval_rename] using hu B hB a)

private abbrev PackedTerm (K : SetAlgClass.{s, w} S) := Σ n : Nat, IdempotentTerm K n

private theorem exists_common_minor (terms : List (PackedTerm K)) :
    ∃ (m : Nat) (h : IdempotentTerm K m),
      ∀ t ∈ terms, ∃ word, IsMinor h t.2 word := by
  induction terms with
  | nil =>
      exact ⟨1, ⟨.var 0, ⟨by decide, fun _ _ _ => rfl⟩⟩,
        fun _ hmem => (List.not_mem_nil hmem).elim⟩
  | cons t terms ih =>
      obtain ⟨m, h, hminor⟩ := ih
      refine ⟨t.1 * m, idempotentMatrix t.2 h, fun p hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨_, matrix_outer_minor _ h⟩
      · obtain ⟨word, hw⟩ := hminor p hmem
        exact ⟨_, (matrix_inner_minor t.2 h).trans hw⟩

private theorem exists_identity_coordinate
    (noTaylor : ¬ ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn K t)
    {n : Nat} (t : IdempotentTerm K n) :
    ∃ k : Fin n, ∀ {X : Type} (left right : Fin n → X),
      K.SatisfiesIdentity (t.val.rename left) (t.val.rename right) → left k = right k := by
  classical
  have h : ∃ k : Fin n, ∀ left right : Fin n → Bool,
      K.SatisfiesIdentity (t.val.rename left) (t.val.rename right) → left k = right k := by
    by_contra! h
    refine noTaylor ⟨n, t.val, t.property, fun k => ?_⟩
    obtain ⟨left, right, heq, hne⟩ := h k
    exact ⟨left, right, hne, heq⟩
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun {X} left right heq => ?_⟩
  by_contra hne
  let cut : X → Bool := fun x => decide (x = left k)
  have hcut := hk (cut ∘ left) (cut ∘ right) (by
    intro B hB a
    simpa only [Term.eval_rename, Function.comp_assoc] using heq B hB (a ∘ cut))
  have heq' : right k = left k := by simpa [cut] using hcut
  exact hne heq'.symm

private noncomputable def expand {n : Nat} (t : Term (idempotentTermSignature K) (Fin n)) :
    Term S (Fin n) :=
  t.eval ⟨fun σ children => (Quotient.out σ.2).val.subst children⟩ Term.var

private theorem eval_expand {n : Nat} (t : Term (idempotentTermSignature K) (Fin n))
    {A : Type u} (M : Algebra S A) (a : Fin n → A) :
    (expand t).eval M a = t.eval (idempotentTermAlgebra K M) a := by
  induction t with
  | var => rfl
  | app σ children ih =>
      let p := (Quotient.out σ.2).val
      exact (Term.eval_subst M a (fun j => expand (children j)) p).trans
        (congrArg (fun v => p.eval M v) (funext ih))

private theorem context_pos {n : Nat} (t : Term (idempotentTermSignature K) (Fin n)) : 0 < n := by
  induction t with
  | var i => exact Nat.zero_lt_of_lt i.isLt
  | app σ _ ih => exact ih ⟨0, (Quotient.out σ.2).property.1⟩

private theorem eval_diagonal_expand {n : Nat} (t : Term (idempotentTermSignature K) (Fin n))
    {B : SetAlg.{s, w} S} (hB : K B) (a : B.Carrier) :
    (expand t).eval B.algebra (fun _ => a) = a := by
  rw [eval_expand]
  induction t with
  | var => rfl
  | app σ _ ih =>
      exact (congrArg (fun v => (Quotient.out σ.2).val.eval B.algebra v) (funext ih)).trans
        (eval_diagonal (Quotient.out σ.2) hB a)

private noncomputable abbrev pack {n : Nat} (t : Term (idempotentTermSignature K) (Fin n)) :
    PackedTerm K :=
  ⟨n, ⟨expand t, idempotent_of_eval (context_pos t) (fun _ hB a => eval_diagonal_expand t hB a)⟩⟩

/-- Keep the operation of every subexpression, and the representative of each operation
symbol used to form one. -/
private noncomputable def occurringTerms {n : Nat}
    (t : Term (idempotentTermSignature K) (Fin n)) : List (PackedTerm K) :=
  match t with
  | .var i => [pack (.var i)]
  | .app σ children =>
      pack (.app σ children) :: ⟨σ.1, Quotient.out σ.2⟩ ::
        (List.ofFn fun j => occurringTerms (children j)).flatten

private theorem pack_mem_occurringTerms {n : Nat}
    (t : Term (idempotentTermSignature K) (Fin n)) :
    pack t ∈ occurringTerms t := by
  cases t <;> simp [occurringTerms]

/-- In a member of the class, a symbol evaluates as any representative of its class. -/
theorem idempotentTermAlgebra_op_mk {n : Nat} (t : IdempotentTerm K n)
    {B : SetAlg.{s, w} S} (hB : K B) (a : Fin n → B.Carrier) :
    (idempotentTermAlgebra K B.algebra).op ⟨n, Quotient.mk (idempotentTermSetoid K n) t⟩ a =
      t.val.eval B.algebra a := by
  let c := Quotient.mk (idempotentTermSetoid K n) t
  have h : (idempotentTermSetoid K n).r (Quotient.out c) t :=
    Quotient.exact (Quotient.out_eq c)
  exact h B hB a

private theorem eval_projection_representative {n : Nat} (j : Fin n)
    {B : SetAlg.{s, w} S} (hB : K B) (a : Fin n → B.Carrier) :
    (Quotient.out (idempotentProjection K j)).val.eval B.algebra a = a j :=
  idempotentTermAlgebra_op_mk ⟨.var j, ⟨Nat.zero_lt_of_lt j.isLt, fun _ _ _ => rfl⟩⟩ hB a

private def matrixWord {m : Nat} {X : Type} (word : Fin m → Fin m → X) : Fin (m * m) → X :=
  fun k => word (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Simultaneously realize a finite family of valid equations by projections on Bool. -/
theorem finiteProjectionAssignments (K : SetAlgClass.{s, w} S)
    (noTaylor : ¬ ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn K t)
    (E : Finset (ContextualIdentity (idempotentTermSignature K)))
    (valid : ∀ e ∈ E, ValidIdempotentIdentity K e) :
    ∃ pick : ProjectionAssignment K,
      (∀ (n : Nat) (j : Fin n), pick n (idempotentProjection K j) = j) ∧
      ∀ e ∈ E, (projectionAlgebra K pick).SatisfiesContextualIdentity e := by
  classical
  let terms := E.toList.flatMap fun e => occurringTerms e.2.1 ++ occurringTerms e.2.2
  obtain ⟨m, h, hminor⟩ := exists_common_minor terms
  let L := idempotentMatrix h h
  obtain ⟨k, hk⟩ := exists_identity_coordinate noTaylor L
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  have diagonal : i = j := by
    apply hk (Prod.fst ∘ finProdFinEquiv.symm) (Prod.snd ∘ finProdFinEquiv.symm)
    intro B hB a
    exact (matrix_outer_minor h h B hB a).trans (matrix_inner_minor h h B hB a).symm
  have selected {n : Nat} (left right : Fin m → Fin m → Fin n)
      (heq : K.SatisfiesIdentity (L.val.rename (matrixWord left))
        (L.val.rename (matrixWord right))) : left i i = right i i := by
    have h := hk _ _ heq
    change left i j = right i j at h
    rwa [← diagonal] at h
  let word (p : PackedTerm K) : Fin m → Fin p.1 :=
    if hp : ∃ word, IsMinor h p.2 word then Classical.choose hp
    else fun _ => ⟨0, p.2.property.1⟩
  have minorEval (p : PackedTerm K) (hp : ∃ w, IsMinor h p.2 w)
      (B : SetAlg.{s, w} S) (hB : K B) (a : Fin p.1 → B.Carrier) :
      h.val.eval B.algebra (a ∘ word p) = p.2.val.eval B.algebra a := by
    simpa only [word, dite_eq_left hp, Term.eval_rename] using (Classical.choose_spec hp) B hB a
  have matrixEval {n : Nat} (w : Fin m → Fin m → Fin n)
      (B : SetAlg.{s, w} S) (a : Fin n → B.Carrier) :
      (L.val.rename (matrixWord w)).eval B.algebra a =
        h.val.eval B.algebra (fun a₁ => h.val.eval B.algebra (fun a₂ => a (w a₁ a₂))) :=
    eval_matrixTerm_minor h.val h.val w B.algebra a
  have rowEval (p : PackedTerm K) (hp : ∃ w, IsMinor h p.2 w)
      (B : SetAlg.{s, w} S) (hB : K B) (a : Fin p.1 → B.Carrier) :
      (L.val.rename (matrixWord (fun a₁ _ => word p a₁))).eval B.algebra a =
        p.2.val.eval B.algebra a := by
    rw [matrixEval, show (fun a₁ => h.val.eval B.algebra (fun _ => a (word p a₁))) =
      a ∘ word p from funext fun a₁ => eval_diagonal h hB _]
    exact minorEval p hp B hB a
  have projectionIndex (p : PackedTerm K) (z : Fin p.1)
      (proj : ∀ B : SetAlg.{s, w} S, K B → ∀ a : Fin p.1 → B.Carrier,
        p.2.val.eval B.algebra a = a z) : word p i = z := by
    have hp : ∃ w, IsMinor h p.2 w := by
      refine ⟨fun _ => z, fun B hB a => ?_⟩
      rw [Term.eval_rename]
      exact (eval_diagonal h hB (a z)).trans (proj B hB a).symm
    apply selected (fun a₁ _ => word p a₁) (fun _ _ => z)
    intro B hB a
    rw [rowEval p hp B hB a, matrixEval, proj B hB]
    simp only [eval_diagonal h hB]
  let pick : ProjectionAssignment K := fun n c => word ⟨n, Quotient.out c⟩ i
  refine ⟨pick, fun n z => projectionIndex ⟨n, Quotient.out (idempotentProjection K z)⟩
    z (fun _ hB a => eval_projection_representative z hB a), ?_⟩
  -- For each subexpression the chosen coordinate agrees with recursive projection evaluation.
  have evalAt {n : Nat} (t : Term (idempotentTermSignature K) (Fin n))
      (ht : ∀ p ∈ occurringTerms t, ∃ w, IsMinor h p.2 w) (a : Fin n → Bool) :
      t.eval (projectionAlgebra K pick) a = a (word (pack t) i) := by
    induction t with
    | var z =>
        change a z = a (word (pack (.var z)) i)
        rw [projectionIndex (pack (.var z)) z (fun _ _ _ => rfl)]
    | app σ children ih =>
        let p : PackedTerm K := ⟨σ.1, Quotient.out σ.2⟩
        let sub := fun z => pack (children z)
        let root := pack (.app σ children)
        have hroot := ht root (by simp [root, occurringTerms])
        have hp := ht p (by simp [p, occurringTerms])
        have hsub (z : Fin σ.1) (q) (hq : q ∈ occurringTerms (children z)) :
            ∃ w, IsMinor h q.2 w :=
          ht q (by
            apply List.mem_cons_of_mem
            apply List.mem_cons_of_mem
            exact List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨z, rfl⟩) hq)
        have hs (z : Fin σ.1) := hsub z (sub z) (pack_mem_occurringTerms (children z))
        have index : word root i = word (sub (word p i)) i := by
          apply selected (fun a₁ _ => word root a₁) (fun a₁ a₂ => word (sub (word p a₁)) a₂)
          intro B hB v
          rw [rowEval root hroot B hB v, matrixEval (fun a₁ a₂ => word (sub (word p a₁)) a₂) B v]
          have inner (a₁ : Fin m) :
              h.val.eval B.algebra (v ∘ word (sub (word p a₁))) =
                (expand (children (word p a₁))).eval B.algebra v :=
            minorEval _ (hs _) B hB v
          let childrenEval := fun z => (expand (children z)).eval B.algebra v
          calc
            _ = p.2.val.eval B.algebra childrenEval :=
              Term.eval_subst B.algebra v (fun z => expand (children z)) p.2.val
            _ = h.val.eval B.algebra (childrenEval ∘ word p) :=
              (minorEval p hp B hB childrenEval).symm
            _ = _ := congrArg (fun v => h.val.eval B.algebra v) (funext inner).symm
        change (children (word p i)).eval (projectionAlgebra K pick) a = a (word root i)
        rw [ih (word p i) (hsub (word p i)), index]
  intro e he a
  let left := pack e.2.1
  let right := pack e.2.2
  have leftMinor (p) (hp : p ∈ occurringTerms e.2.1) := hminor p
    (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr he, List.mem_append_left _ hp⟩)
  have rightMinor (p) (hp : p ∈ occurringTerms e.2.2) := hminor p
    (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr he, List.mem_append_right _ hp⟩)
  have index : word left i = word right i := by
    apply selected (fun a₁ _ => word left a₁) (fun a₁ _ => word right a₁)
    intro B hB v
    have hleft := rowEval left (leftMinor left (pack_mem_occurringTerms _)) B hB v
    have hright := rowEval right (rightMinor right (pack_mem_occurringTerms _)) B hB v
    have expanded : (expand e.2.1).eval B.algebra v = (expand e.2.2).eval B.algebra v := by
      simpa only [eval_expand] using valid e he B hB v
    exact hleft.trans (expanded.trans hright.symm)
  change e.2.1.eval (projectionAlgebra K pick) a = e.2.2.eval (projectionAlgebra K pick) a
  rw [evalAt e.2.1 leftMinor a, evalAt e.2.2 rightMinor a]
  exact congrArg a index

end TopicsUA.Tame
