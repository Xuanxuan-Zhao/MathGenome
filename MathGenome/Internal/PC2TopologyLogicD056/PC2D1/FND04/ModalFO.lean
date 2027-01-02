import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalFO

namespace PC2D1.FND04.ModalFO
open FirstOrder FirstOrder.Language Modal
universe u v

noncomputable def signature : Expected.signatureType := @lang
noncomputable def ofModal : Expected.ofModalType := @interpret
noncomputable def toModal : Expected.toModalType := @readModel
noncomputable def languageMap : Expected.languageMapType := @inclusion
noncomputable def standardTranslation : Expected.standardTranslationType := @st
noncomputable def namePoint : Expected.namePointType := @named

private theorem over_pair (S : Set Atom) (A B : Formula) :
    (∀ p ∈ A.atoms ∪ B.atoms, p ∈ S) ↔ A.over S ∧ B.over S := by
  simp only [Formula.over, Finset.mem_union, or_imp, forall_and]

private theorem aux (S : Set Atom) (M : Model.{u}) [I : (lang S).Structure M.W]
    (hr : ∀ a b, I.RelMap (edge S) ![a,b] ↔ M.R a b)
    (hp : ∀ (p : S) a, I.RelMap (predSym p) ![a] ↔ a ∈ M.val p)
    {α : Type v} (v : α → M.W) (A : Formula) (h : A.over S)
    {n : ℕ} (x : α ⊕ Fin n) (xs : Fin n → M.W) :
    (translateAux S A x).Realize v xs ↔ M.Sat (Sum.elim v xs x) A := by
  classical
  induction A generalizing n with
  | atom p =>
    have h' := h p (by simp [Formula.atoms])
    rw [translateAux, dite_eq_left h', BoundedFormula.realize_rel₁, Model.Sat]
    exact hp ⟨p,h'⟩ _
  | bot => simp only [translateAux, BoundedFormula.realize_bot, Model.Sat]
  | top => simp [translateAux, Model.Sat]
  | neg A ih =>
    rw [translateAux, BoundedFormula.realize_not, Model.Sat, ih (by simpa [Formula.over, Formula.atoms] using h)]
  | conj A B ia ib | disj A B ia ib | imp A B ia ib | iff A B ia ib =>
    have hh : A.over S ∧ B.over S := (over_pair S A B).mp (by simpa only [Formula.over, Formula.atoms] using h)
    simp only [translateAux, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, Model.Sat, ia hh.1, ib hh.2]
  | box A ih =>
    have ha : A.over S := by simpa [Formula.over, Formula.atoms] using h
    rw [translateAux, BoundedFormula.realize_all, Model.Sat]
    apply forall_congr'
    intro y
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_rel₂, ih ha, hr]
    cases x <;> simp

theorem truth : Expected.truth.{u,v} := by
  intro S M α x v A h
  let inst := interpret S M
  exact aux S M (fun _ _ => .rfl) (fun _ _ => .rfl) v A h (.inl x) Fin.elim0

private theorem pred_read (S : Set Atom) (X : Type u) [Nonempty X] [I : (lang S).Structure X]
    (p : S) (a : X) : I.RelMap (predSym p) ![a] ↔ a ∈ (readModel S X).val p :=
  ⟨fun h => ⟨p.property, h⟩, fun ⟨_,h⟩ => h⟩

theorem truthStructure : Expected.truthStructure.{u,v} := by
  intro S X ne I α x v A h
  exact aux S (readModel S X) (I := I) (fun _ _ => .rfl) (pred_read S X) v A h (.inl x) Fin.elim0

theorem reductTruth : Expected.reductTruth.{u} := by
  intro S T h X ne I x A ha
  let inst := (inclusion h).reduct X
  refine (truthStructure S X Unit () (fun _ => x) A ha).symm.trans ?_
  exact aux S (readModel T X) (I := inst) (fun _ _ => .rfl)
    (fun p => pred_read T X ⟨p.val,h p.property⟩) (fun _ : Unit => x) A ha (.inl ()) Fin.elim0

theorem naming : Expected.naming.{u} := by
  intro S X I x φ
  let inst := constantsOn.structure (fun _ : Unit => x)
  exact Language.Formula.realize_equivSentence X φ

end PC2D1.FND04.ModalFO
