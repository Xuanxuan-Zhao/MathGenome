import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Craig
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Robinson
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Compactness

open FirstOrder FirstOrder.Language
universe u v a b c d e f
namespace JointFoundations.FND03
namespace Craig
variable {L : Language.{u,v}} {A : Language.{a,b}} {B : Language.{c,d}}
  {K : Language.{e,f}}

/-- Pull finite support back through a language map, choosing one preimage
per sentence. The conjunction over an empty index type is true. -/
private theorem finiteSupport (i : L →ᴸ A) (S : L.Theory) (σ : A.Sentence)
    (h : i.onTheory S ⊨ᵇ σ) :
    ∃ θ : L.Sentence, S ⊨ᵇ θ ∧ ({i.onSentence θ} : A.Theory) ⊨ᵇ σ := by
  obtain ⟨F, hF, hf, he⟩ := (finiteConsequence _ _).mp h
  let := hf.to_subtype
  choose g hg eg using fun x : F => LHom.mem_onTheory.mp (hF x.property)
  refine ⟨Formula.iInf g, Theory.models_sentence_iff.mpr ?_, Theory.models_sentence_iff.mpr ?_⟩
  · intro M
    exact Formula.realize_iInf.mpr fun x => Theory.realize_sentence_of_mem S (hg x)
  · intro M
    let := i.reduct M
    have ht := (i.realize_onSentence M (Formula.iInf g)).mp
      (Theory.model_singleton_iff.mp M.is_model)
    have hall : ∀ x, M ⊨ g x := Formula.realize_iInf.mp ht
    have : M ⊨ F := by
      apply F.model_iff.mpr
      intro τ hτ
      rw [← show i.onSentence (g ⟨τ,hτ⟩) = τ from eg ⟨τ,hτ⟩]
      exact (i.realize_onSentence M _).mpr (hall _)
    exact he.realize_sentence M

private theorem consistent (i : L →ᴸ A) (φ : A.Sentence)
    (M : Type*) [L.Structure M] [Nonempty M]
    (h : ∀ θ : L.Sentence, ({φ} : A.Theory) ⊨ᵇ i.onSentence θ → M ⊨ θ) :
    (i.onTheory (L.completeTheory M) ∪ {φ}).IsSatisfiable := by
  by_contra hn
  have he : i.onTheory (L.completeTheory M) ⊨ᵇ φ.not := by
    apply Theory.models_sentence_iff.mpr
    intro N
    apply (Sentence.realize_not N).mpr
    intro hp
    have : N ⊨ i.onTheory (L.completeTheory M) ∪ {φ} :=
      N.is_model.union (Theory.model_singleton_iff.mpr hp)
    exact hn (Theory.Model.isSatisfiable N)
  obtain ⟨θ, ht, hc⟩ := finiteSupport i _ _ he
  apply (Sentence.realize_not M).mp (h θ.not ?_) (ht.realize_sentence M)
  apply Theory.models_sentence_iff.mpr
  intro N
  let := i.reduct N
  apply (i.realize_onSentence N _).mpr
  apply (Sentence.realize_not N).mpr
  intro ht'
  have : N ⊨ ({i.onSentence θ} : A.Theory) :=
    Theory.model_singleton_iff.mpr ((i.realize_onSentence N _).mpr ht')
  exact (Sentence.realize_not N).mp (hc.realize_sentence N)
    (Theory.model_singleton_iff.mp N.is_model)

/-- Interpolation between two mapped sentences, with the implications
expressed separately in their own languages. -/
theorem interpolate (i : L →ᴸ A) (j : L →ᴸ B) (p : A →ᴸ K) (q : B →ᴸ K)
    (hp : p.Injective) (hq : q.Injective)
    (hf : ∀ {n} (x : A.Functions n) (y : B.Functions n), p.onFunction x = q.onFunction y →
      ∃ z : L.Functions n, i.onFunction z = x ∧ j.onFunction z = y)
    (hr : ∀ {n} (x : A.Relations n) (y : B.Relations n), p.onRelation x = q.onRelation y →
      ∃ z : L.Relations n, i.onRelation z = x ∧ j.onRelation z = y)
    (φ : A.Sentence) (ψ : B.Sentence)
    (h : ({p.onSentence φ} : K.Theory) ⊨ᵇ q.onSentence ψ) :
    ∃ θ : L.Sentence, ({φ} : A.Theory) ⊨ᵇ i.onSentence θ ∧
      ({j.onSentence θ} : B.Theory) ⊨ᵇ ψ := by
  let S : L.Theory := {θ | ({φ} : A.Theory) ⊨ᵇ i.onSentence θ}
  have hs : j.onTheory S ⊨ᵇ ψ := by
    apply Theory.models_sentence_iff.mpr
    intro M
    by_contra hn
    let := j.reduct M
    let U := L.completeTheory M
    have : M ⊨ S := (j.onTheory_model S).mp M.is_model
    have ha := consistent i φ M fun θ ht =>
      Theory.realize_sentence_of_mem S (M := M) (show θ ∈ S from ht)
    have hb : M ⊨ j.onTheory U ∪ {ψ.not} :=
      ((j.onTheory_model U).mpr (U.model_iff.mpr fun _ hU => hU)).union
        (Theory.model_singleton_iff.mpr hn)
    obtain ⟨N⟩ := robinson i j p q hp hq hf hr U _ _ (completeTheory.isComplete L M)
      Set.subset_union_left Set.subset_union_left ha (Theory.Model.isSatisfiable M (T := j.onTheory U ∪ {ψ.not}))
    obtain ⟨na, nb⟩ := Theory.model_union_iff.mp N.is_model
    have hpφ : N ⊨ ({p.onSentence φ} : K.Theory) :=
      Theory.model_singleton_iff.mpr (na.realize_of_mem _ ⟨φ, Or.inr rfl, rfl⟩)
    let := q.reduct N
    have hnψ := nb.realize_of_mem _ (show q.onSentence ψ.not ∈ q.onTheory (j.onTheory U ∪ {ψ.not})
      from ⟨ψ.not, Or.inr rfl, rfl⟩)
    exact (Sentence.realize_not N).mp ((q.realize_onSentence N _).mp hnψ)
      ((q.realize_onSentence N _).mp (h.realize_sentence N))
  obtain ⟨θ, ht, he⟩ := finiteSupport j S ψ hs
  refine ⟨θ, Theory.models_sentence_iff.mpr ?_, he⟩
  intro M
  let := i.reduct M
  have : M ⊨ S := S.model_iff.mpr fun τ hτ =>
    (i.realize_onSentence M τ).mp
      ((show ({φ} : A.Theory) ⊨ᵇ i.onSentence τ from hτ).realize_sentence M)
  exact (i.realize_onSentence M θ).mpr (ht.realize_sentence M)

variable {α : Type*}

private theorem liftTerm (S : Set K.Symbols) (t : K.Term α) (h : termSymbols t ⊆ S) :
    ∃ t' : (restrict S).Term α, (inclusion S).onTerm t' = t := by
  induction t with
  | var x => exact ⟨.var x, rfl⟩
  | func f ts ih =>
    rw [termSymbols, Set.insert_subset_iff, Set.iUnion_subset_iff] at h
    choose g eg using fun i => ih i (h.2 i)
    refine ⟨.func ⟨f, h.1⟩ g, ?_⟩
    change Term.func f ((inclusion S).onTerm ∘ g) = _
    rw [show (inclusion S).onTerm ∘ g = ts from funext eg]

theorem liftFormula (S : Set K.Symbols) {n} (φ : K.BoundedFormula α n)
    (h : symbols φ ⊆ S) :
    ∃ φ' : (restrict S).BoundedFormula α n, (inclusion S).onBoundedFormula φ' = φ := by
  induction φ with
  | falsum => exact ⟨.falsum, rfl⟩
  | equal t s =>
    rw [symbols, Set.union_subset_iff] at h
    obtain ⟨t', et⟩ := liftTerm S t h.1
    obtain ⟨s', es⟩ := liftTerm S s h.2
    exact ⟨.equal t' s', by rw [LHom.onBoundedFormula, et, es]; rfl⟩
  | rel r ts =>
    rw [symbols, Set.insert_subset_iff, Set.iUnion_subset_iff] at h
    choose g eg using fun i => liftTerm S (ts i) (h.2 i)
    refine ⟨.rel ⟨r, h.1⟩ g, ?_⟩
    change BoundedFormula.rel r ((inclusion S).onTerm ∘ g) = _
    rw [show (inclusion S).onTerm ∘ g = ts from funext eg]
  | imp p q ihp ihq =>
    rw [symbols, Set.union_subset_iff] at h
    obtain ⟨p', ep⟩ := ihp h.1
    obtain ⟨q', eq⟩ := ihq h.2
    exact ⟨.imp p' q', by rw [LHom.onBoundedFormula, ep, eq]⟩
  | all p ih =>
    obtain ⟨p', ep⟩ := ih h
    exact ⟨.all p', by rw [LHom.onBoundedFormula, ep]⟩

def submap {S T : Set K.Symbols} (h : S ⊆ T) : restrict S →ᴸ restrict T where
  onFunction := fun _ x => ⟨x.val, h x.property⟩
  onRelation := fun _ x => ⟨x.val, h x.property⟩

theorem inclusion_injective (S : Set K.Symbols) : (inclusion S).Injective :=
  ⟨fun h => Subtype.ext h, fun h => Subtype.ext h⟩

private theorem transfer (p : A →ᴸ K) {φ ψ : A.Sentence} (h : ({φ} : A.Theory) ⊨ᵇ ψ) :
    ({p.onSentence φ} : K.Theory) ⊨ᵇ p.onSentence ψ := by
  apply Theory.models_sentence_iff.mpr
  intro M
  let := p.reduct M
  have : M ⊨ ({φ} : A.Theory) := Theory.model_singleton_iff.mpr
    ((p.realize_onSentence M _).mp (Theory.model_singleton_iff.mp M.is_model))
  exact (p.realize_onSentence M _).mpr (h.realize_sentence M)

private theorem lift_eq {S T : Set K.Symbols} (h : S ⊆ T) (θ : (restrict S).Sentence) :
    (inclusion T).onSentence ((submap h).onSentence θ) = (inclusion S).onSentence θ :=
  (congrFun (LHom.comp_onBoundedFormula (inclusion T) (submap h)) θ).symm

end Craig
open Craig

theorem craig {K : Language.{u,v}} (φ ψ : K.Sentence) (h : ({φ} : K.Theory) ⊨ᵇ ψ) :
    ∃ θ : (restrict (symbols φ ∩ symbols ψ)).Sentence,
      ({φ} : K.Theory) ⊨ᵇ (inclusion (symbols φ ∩ symbols ψ)).onSentence θ ∧
      ({(inclusion (symbols φ ∩ symbols ψ)).onSentence θ} : K.Theory) ⊨ᵇ ψ := by
  let S := symbols φ
  let T := symbols ψ
  obtain ⟨x, ex⟩ := liftFormula S φ Set.Subset.rfl
  obtain ⟨y, ey⟩ := liftFormula T ψ Set.Subset.rfl
  change (inclusion S).onSentence x = φ at ex
  change (inclusion T).onSentence y = ψ at ey
  let hi : S ∩ T ⊆ S := Set.inter_subset_left
  let hj : S ∩ T ⊆ T := Set.inter_subset_right
  rw [← ex, ← ey] at h
  obtain ⟨θ, ha, hb⟩ := interpolate (submap hi) (submap hj) (inclusion S) (inclusion T)
    (inclusion_injective S) (inclusion_injective T)
    (fun a b e => ⟨⟨a.val, a.property, by rw [show a.val = b.val from e]; exact b.property⟩,
      rfl, Subtype.ext e⟩)
    (fun a b e => ⟨⟨a.val, a.property, by rw [show a.val = b.val from e]; exact b.property⟩,
      rfl, Subtype.ext e⟩) x y h
  have h₁ := transfer (inclusion S) ha
  have h₂ := transfer (inclusion T) hb
  rw [ex, lift_eq] at h₁
  rw [ey, lift_eq] at h₂
  exact ⟨θ, h₁, h₂⟩

end JointFoundations.FND03
