import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Craig

open FirstOrder FirstOrder.Language
universe u v w
namespace JointFoundations.FND03
theorem jointConsistency : Specs.JointFoundations.FND03.robinson_type := @robinson
theorem interpolation : Specs.JointFoundations.FND03.craig_type := @craig

namespace Beth
variable {L : Language.{u,v}} {n : ℕ}

theorem bethReverse : Specs.JointFoundations.FND03.bethReverse_type.{u,v,w} := by
  intro L n T h M _ s t e hs ht
  obtain ⟨φ, hφ⟩ := h
  apply Structure.ext
  · exact congrArg (fun a : L.Structure M => @Structure.funMap L M a) e
  · funext k r x
    cases r with
    | inl r => exact congrArg (fun a : L.Structure M => a.RelMap r x) e
    | inr h =>
      obtain ⟨rfl⟩ := h
      apply propext
      exact (hφ M s hs x).trans ((congrArg (fun a : L.Structure M =>
        let := a; φ.Realize x) e).to_iff.trans (hφ M t ht x).symm)

section
variable {A K : Language.{u,v}}

private def fragment (p : A →ᴸ K) {S : A.Theory} (F : Finset S) : K.Theory :=
  {τ | ∃ σ ∈ F, p.onSentence σ.val = τ}

private noncomputable def conjOf {S : A.Theory} (F : Finset S) : A.Sentence :=
  Formula.iInf fun x : F => x.val.val

private theorem conjOf_true {S : A.Theory} (F : Finset S)
    (M : Type*) [A.Structure M] [M ⊨ S] : M ⊨ conjOf F :=
  Formula.realize_iInf.mpr fun x => Theory.realize_sentence_of_mem S x.val.property

private theorem fragment_true (p : A →ᴸ K) {S : A.Theory} (F : Finset S)
    (M : Type*) [K.Structure M] (h : M ⊨ p.onSentence (conjOf F)) :
    M ⊨ fragment p F := by
  let := p.reduct M
  have hs : ∀ x : F, M ⊨ x.val.val :=
    Formula.realize_iInf.mp ((p.realize_onSentence M _).mp h)
  apply (fragment p F).model_iff.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  exact (p.realize_onSentence M _).mpr (hs ⟨σ,hσ⟩)

/-- Compactness on pairs of finite fragments, followed by Craig interpolation. -/
private theorem separate (i : L →ᴸ A) (p q : A →ᴸ K)
    (hp : p.Injective) (hq : q.Injective)
    (hf : ∀ {k} (x y : A.Functions k), p.onFunction x = q.onFunction y →
      ∃ z : L.Functions k, i.onFunction z = x ∧ i.onFunction z = y)
    (hr : ∀ {k} (x y : A.Relations k), p.onRelation x = q.onRelation y →
      ∃ z : L.Relations k, i.onRelation z = x ∧ i.onRelation z = y)
    (S U : A.Theory) (h : ¬ (p.onTheory S ∪ q.onTheory U).IsSatisfiable) :
    ∃ θ : L.Sentence, S ⊨ᵇ i.onSentence θ ∧ U ⊨ᵇ (i.onSentence θ).not := by
  classical
  let D := fun f : Finset S × Finset U => fragment p f.1 ∪ fragment q f.2
  have hd : Monotone D := by
    intro a b hab τ ht
    rcases ht with ⟨σ,hs,rfl⟩ | ⟨σ,hs,rfl⟩
    · exact Or.inl ⟨σ, hab.1 hs, rfl⟩
    · exact Or.inr ⟨σ, hab.2 hs, rfl⟩
  have hn : ¬ Theory.IsSatisfiable (⋃ f, D f) := by
    intro H
    apply h
    apply H.mono
    rintro _ (⟨σ,hs,rfl⟩ | ⟨σ,hs,rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨({⟨σ,hs⟩}, ∅), Or.inl ⟨⟨σ,hs⟩, by simp, rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨(∅, {⟨σ,hs⟩}), Or.inr ⟨⟨σ,hs⟩, by simp, rfl⟩⟩
  rw [Theory.isSatisfiable_directed_union_iff hd.directed_le] at hn
  obtain ⟨f,hf'⟩ := not_forall.mp hn
  have he : ({p.onSentence (conjOf f.1)} : K.Theory) ⊨ᵇ q.onSentence (conjOf f.2).not := by
    apply Theory.models_sentence_iff.mpr
    intro M
    let := q.reduct M
    apply (q.realize_onSentence M _).mpr
    apply (Sentence.realize_not M).mpr
    intro hu
    have : M ⊨ D f := (fragment_true p f.1 M (Theory.model_singleton_iff.mp M.is_model)).union
      (fragment_true q f.2 M ((q.realize_onSentence M _).mpr hu))
    exact hf' (Theory.Model.isSatisfiable M)
  obtain ⟨θ,ha,hb⟩ := Craig.interpolate i i p q hp hq hf hr _ _ he
  refine ⟨θ, Theory.models_sentence_iff.mpr ?_, Theory.models_sentence_iff.mpr ?_⟩
  · intro M
    have : M ⊨ ({conjOf f.1} : A.Theory) := Theory.model_singleton_iff.mpr (conjOf_true f.1 M)
    exact ha.realize_sentence M
  · intro M
    apply (Sentence.realize_not M).mpr
    intro ht
    have : M ⊨ ({i.onSentence θ} : A.Theory) := Theory.model_singleton_iff.mpr ht
    exact (Sentence.realize_not M).mp (hb.realize_sentence M) (conjOf_true f.2 M)
end

/-- The two copies share all old symbols and all tuple constants. -/
private def both (L : Language.{u,v}) (n : ℕ) : Language.{u,v} where
  Functions := L[[Fin n]].Functions
  Relations k := L.Relations k ⊕ (PLift (n = k) × Bool)

private def side (L : Language.{u,v}) (n : ℕ) (b : Bool) :
    (extend L n)[[Fin n]] →ᴸ both L n where
  onFunction := fun _ => id
  onRelation := fun _ r => match r with
    | .inl (.inl a) => .inl a
    | .inl (.inr e) => .inr (e,b)
    | .inr e => Empty.elim e

private theorem side_inj (b : Bool) : (side L n b).Injective := by
  refine ⟨fun h => h, ?_⟩
  intro k x y h
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp [side] at h <;> try contradiction
  · cases Sum.inl.inj h; rfl
  · cases congrArg Prod.fst (Sum.inr.inj h); rfl

private theorem overlap {k} (x y : (extend L n)[[Fin n]].Relations k)
    (h : (side L n false).onRelation x = (side L n true).onRelation y) :
    ∃ z : L[[Fin n]].Relations k,
      ((incl L n).addConstants (Fin n)).onRelation z = x ∧
      ((incl L n).addConstants (Fin n)).onRelation z = y := by
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp [side] at h <;> try contradiction
  cases Sum.inl.inj h
  exact ⟨.inl x,rfl,rfl⟩
  cases congrArg Prod.snd (Sum.inr.inj h)

private def atom (L : Language.{u,v}) (n : ℕ) : (extend L n)[[Fin n]].Sentence :=
  let R : (extend L n)[[Fin n]].Relations n := .inl (.inr ⟨rfl⟩)
  R.formula fun j => ((extend L n).con j).term

private abbrev names (L : Language.{u,v}) (n : ℕ) := (extend L n).lhomWithConstants (Fin n)

@[instance_reducible] private def view (L : Language.{u,v}) (n : ℕ) (b : Bool)
    (M : Type*) [(both L n).Structure M] : (extend L n).Structure M :=
  let := (side L n b).reduct M
  (names L n).reduct M

private theorem project (T : (extend L n).Theory) (b : Bool)
    (M : Type*) [(both L n).Structure M]
    (h : M ⊨ (side L n b).onTheory ((names L n).onTheory T ∪
      {if b then (atom L n).not else atom L n})) :
    models (view L n b M) T ∧
    (let := (side L n b).reduct M
     M ⊨ (if b then (atom L n).not else atom L n)) := by
  let := (side L n b).reduct M
  let := (names L n).reduct M
  obtain ⟨hm,ha⟩ := Theory.model_union_iff.mp (((side L n b).onTheory_model _).mp h)
  let := LHom.isExpansionOn_reduct (names L n) M
  exact ⟨((names L n).onTheory_model _).mp hm, Theory.model_singleton_iff.mp ha⟩

/-- The two reducts have identical bases, so they cannot disagree at the named tuple. -/
private theorem incompatible (T : (extend L n).Theory)
    (h : UniqueExpansion.{u,v,max u v} T) :
    ¬ ((side L n false).onTheory ((names L n).onTheory T ∪ {atom L n}) ∪
       (side L n true).onTheory ((names L n).onTheory T ∪ {(atom L n).not})).IsSatisfiable := by
  rintro ⟨M⟩
  obtain ⟨hl,hr⟩ := Theory.model_union_iff.mp M.is_model
  obtain ⟨hs,ha⟩ := project T false M hl
  obtain ⟨ht,hb⟩ := project T true M hr
  have e := h M (view L n false M) (view L n true M) rfl hs ht
  let x : Fin n → M := fun j =>
    let := (side L n false).reduct M
    ((extend L n).con j : M)
  have hx : holds (view L n false M) x := by
    let := (side L n false).reduct M
    change M ⊨ atom L n at ha
    have H := Formula.realize_rel.mp ha
    simp only [Term.realize_constants] at H
    exact H
  rw [e] at hx
  let := (side L n true).reduct M
  change M ⊨ (atom L n).not at hb
  apply (Sentence.realize_not M).mp hb
  apply Formula.realize_rel.mpr
  simp only [Term.realize_constants]
  exact hx

theorem bethForward : Specs.JointFoundations.FND03.bethForward_type.{u,v,w} := by
  intro L n T h
  let i := (incl L n).addConstants (Fin n)
  obtain ⟨θ,hl,hr⟩ := separate i (side L n false) (side L n true)
    (side_inj _) (side_inj _) (fun x y e => by
      change x = y at e
      subst y
      cases x with
      | inl f => exact ⟨.inl f,rfl,rfl⟩
      | inr c => exact ⟨.inr c,rfl,rfl⟩) overlap _ _ (incompatible T h)
  refine ⟨Formula.equivSentence.symm θ, ?_⟩
  intro M _ s hs x
  let := s
  let := (incl L n).reduct M
  let := constantsOn.structure x
  have ht : M ⊨ (names L n).onTheory T :=
    ((names L n).onTheory_model _).mpr hs
  have ha : M ⊨ atom L n ↔ holds s x := Formula.realize_rel
  have he : M ⊨ i.onSentence θ ↔ (Formula.equivSentence.symm θ).Realize x :=
    (i.realize_onSentence M θ).trans (Formula.realize_equivSentence_symm M θ x).symm
  constructor
  · intro hx
    have : M ⊨ (names L n).onTheory T ∪ {atom L n} :=
      ht.union (Theory.model_singleton_iff.mpr (ha.mpr hx))
    exact he.mp (hl.realize_sentence M)
  · intro hθ
    by_contra hn
    have : M ⊨ (names L n).onTheory T ∪ {(atom L n).not} :=
      ht.union (Theory.model_singleton_iff.mpr ((Sentence.realize_not M).mpr (hn ∘ ha.mp)))
    exact (Sentence.realize_not M).mp (hr.realize_sentence M) (he.mpr hθ)

end Beth
end JointFoundations.FND03
