import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Relativize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Membership

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02

section
variable {M : Type w} (E : M → M → Prop) (S : Set M)
    {α β : Type} (D : Form (Option β)) (f : α → β)
    (s : α → S) (v : β → M)
    (hv : ∀ i, v (f i) = (s i).val)
    (hD : ∀ a, Core.truth E D (fun i => i.elim a v) ↔ a ∈ S)

include hv in
private theorem termValue {n : ℕ} (b : Fin n → S) (t : L.Term (α ⊕ Fin n)) :
    letI := Core.interpret E
    letI := Core.interpret (fun x y : S => E x.val y.val)
    (t.subst (Sum.elim (Term.relabel Sum.inl ∘ (fun i => Term.var (f i)))
      (Term.var ∘ Sum.inr))).realize (Sum.elim v (Subtype.val ∘ b)) =
    (t.realize (Sum.elim s b)).val := by
  cases t with
  | var i => cases i with
    | inl i => exact hv i
    | inr i => rfl
  | func r => exact nomatch r

include hv hD in
private theorem guardedTruth {n : ℕ} (p : L.BoundedFormula α n) (b : Fin n → S) :
    letI := Core.interpret E
    letI := Core.interpret (fun x y : S => E x.val y.val)
    p.Realize s b ↔ (Core.guarded D (p.subst (fun i => .var (f i)))).Realize v
      (Subtype.val ∘ b) := by
  let _ := Core.interpret E
  let _ := Core.interpret (fun x y : S => E x.val y.val)
  induction p with
  | falsum => rfl
  | equal t u =>
    change t.realize (Sum.elim s b) = u.realize (Sum.elim s b) ↔
      (t.subst _).realize (Sum.elim v (Subtype.val ∘ b)) =
      (u.subst _).realize (Sum.elim v (Subtype.val ∘ b))
    rw [termValue E S f s v hv, termValue E S f s v hv, Subtype.val_inj]
  | rel r ts =>
    let i := Fin.cast r.down.symm 0
    let j := Fin.cast r.down.symm 1
    exact iff_of_eq (congrArg₂ E (termValue E S f s v hv b (ts i)).symm
      (termValue E S f s v hv b (ts j)).symm)
  | imp p q ih iq => exact imp_congr (ih b) (iq b)
  | @all n p ih =>
    change (∀ a : S, p.Realize s (Fin.snoc b a)) ↔
      ∀ a : M, (BoundedFormula.relabel (n := n+1)
        (fun i => i.elim (.inr (Fin.last n)) Sum.inl) D).Realize v
          (Fin.snoc (Subtype.val ∘ b) a) →
        (Core.guarded D (p.subst (fun i => .var (f i)))).Realize v
          (Fin.snoc (Subtype.val ∘ b) a)
    simp_rw [guardSlot, show ∀ a, Formula.Realize D (fun i => i.elim a v) ↔ a ∈ S from hD]
    constructor
    · intro h a ha
      have k := (ih (Fin.snoc b ⟨a,ha⟩)).mp (h ⟨a,ha⟩)
      rw [Fin.comp_snoc] at k
      exact k
    · intro h a
      apply (ih (Fin.snoc b a)).mpr
      rw [Fin.comp_snoc]
      exact h a.val a.property

end

theorem interpretation {M : Type w} (E : M → M → Prop) (S : Set M)
    {α β : Type} (D : Form (Option β)) (f : α → β) (p : Form α)
    (s : α → S) (v : β → M) (hv : ∀ i, v (f i) = (s i).val)
    (hD : ∀ a, Core.truth E D (fun i => i.elim a v) ↔ a ∈ S) :
    Core.inside E S p s ↔ Core.truth E (Core.translate D f p) v := by
  have h := guardedTruth E S D f s v hv hD p (default : Fin 0 → S)
  rw [show Subtype.val ∘ (default : Fin 0 → S) = (default : Fin 0 → M) from
    Subsingleton.elim _ _] at h
  exact h

theorem classInterpretation {M : Type w} [Nonempty M] (E : M → M → Prop)
    (c : ClassCode M) {α : Type} (p : Form α) (s : α → Core.classSet E c) :
    Core.inside E (Core.classSet E c) p s ↔
      Core.truth E (Core.translate (Formula.relabel (Option.map Sum.inr) c.predicate)
        Sum.inl p) (Sum.elim (Subtype.val ∘ s) c.params) := by
  apply interpretation E _ _ _ _ _ _ (fun _ => rfl)
  intro a
  let _ := Core.interpret E
  unfold Core.truth
  rw [Formula.realize_relabel]
  change Formula.Realize _ _ ↔ Formula.Realize c.predicate (fun i => i.elim a c.params)
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

theorem setInterpretation {M : Type w} (E : M → M → Prop) (a : M)
    {α : Type} (p : Form α) (s : α → {x : M | E x a}) :
    Core.inside E {x | E x a} p s ↔
      Core.truth E (Core.translate (Core.mem none (some none)) some p) (fun i => i.elim a (Subtype.val ∘ s)) :=
  interpretation E _ _ _ _ _ _ (fun _ => rfl) (fun _ => Iff.rfl)

theorem restrictedQuantifiers {M : Type w} (E : M → M → Prop) (S : Set M)
    {α : Type} (p : Form (Option α)) (s : α → S) :
    (Core.inside E S (Core.univ p) s ↔ ∀ a : M, ∀ h : a ∈ S,
      Core.inside E S p (fun i => i.elim ⟨a,h⟩ s)) ∧
    (Core.inside E S (Core.exist p) s ↔ ∃ a : M, ∃ h : a ∈ S,
      Core.inside E S p (fun i => i.elim ⟨a,h⟩ s)) := by
  let _ := Core.interpret (fun x y : S => E x.val y.val)
  exact ⟨(univClause s p).trans Subtype.forall, (existClause s p).trans Subtype.exists⟩

private theorem ballTruth {M : Type w} (E : M → M → Prop) {α : Type}
    (y : α) (p : Form (Option α)) (s : α → M) :
    Core.truth E (Core.ball y p) s ↔
      ∀ a, E a (s y) → Core.truth E p (fun i => i.elim a s) := by
  let _ := Core.interpret E
  exact univClause s ((Core.mem none (some y)).imp p)

private theorem bexTruth {M : Type w} (E : M → M → Prop) {α : Type}
    (y : α) (p : Form (Option α)) (s : α → M) :
    Core.truth E (Core.bex y p) s ↔
      ∃ a, E a (s y) ∧ Core.truth E p (fun i => i.elim a s) := by
  let _ := Core.interpret E
  exact (existClause s (Core.mem none (some y) ⊓ p)).trans
    (exists_congr fun _ => Formula.realize_inf)

theorem deltaZeroAbsolute {M : Type w} (E : M → M → Prop) (S : Set M)
    (hS : ∀ x y, E x y → y ∈ S → x ∈ S) {α : Type} (p : Form α) (hp : DeltaZero p)
    (s : α → S) : Core.inside E S p s ↔ Core.truth E p (Subtype.val ∘ s) := by
  have extend : ∀ {β : Type} (t : β → S) (a : S),
      Subtype.val ∘ (fun i : Option β => i.elim a t) =
        fun i : Option β => i.elim a.val (Subtype.val ∘ t) := by
    intro β t a
    funext i
    cases i <;> rfl
  induction hp with
  | bot => rfl
  | eq x y => exact Subtype.val_inj.symm
  | mem => rfl
  | imp _ _ ih iq => exact imp_congr (ih s) (iq s)
  | ball y _ ih =>
    unfold Core.inside at *
    rw [ballTruth, ballTruth]
    constructor
    · intro h a ha
      let b : S := ⟨a, hS a _ ha (s y).property⟩
      have k := (ih (fun i => i.elim b s)).mp (h b ha)
      rw [extend] at k
      exact k
    · intro h a ha
      apply (ih (fun i => i.elim a s)).mpr
      rw [extend]
      exact h a.val ha
  | bex y _ ih =>
    unfold Core.inside at *
    rw [bexTruth, bexTruth]
    constructor
    · rintro ⟨a,ha,h⟩
      have k := (ih (fun i => i.elim a s)).mp h
      rw [extend] at k
      exact ⟨a.val,ha,k⟩
    · rintro ⟨a,ha,h⟩
      let b : S := ⟨a, hS a _ ha (s y).property⟩
      refine ⟨b,ha,(ih (fun i => i.elim b s)).mpr ?_⟩
      rw [extend]
      exact h

end JointFoundations.FND02
