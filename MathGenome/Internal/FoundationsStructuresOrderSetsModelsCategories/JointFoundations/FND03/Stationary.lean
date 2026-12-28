import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stationary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w t
namespace JointFoundations.FND03
open BF Relative Witness
open private paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open private closureRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
namespace Stationarity
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B : Set M} {α : Type t} {n : ℕ}
  {q : (namedTheory L (univ : Set M)).CompleteType α}

/-- Any finite fragment of a global type is realized in the ambient model. -/
lemma fullTrace (r : (namedTheory L (univ : Set M)).CompleteType α) :
    FinitelySatisfiedIn univ r := by
  classical
  intro d hd
  let ψ := Formula.iInf fun i : d => Formula.equivSentence.symm i.val
  obtain ⟨N,b,hb⟩ := Theory.exists_modelType_is_realized_in _ r
  have hn : N ⊨ ψ.exClosure := by
    refine (closureRealize N ψ).mpr ⟨b,Formula.realize_iInf.mpr fun i => ?_⟩
    rw [← Theory.CompleteType.mem_typeOf (T := namedTheory L (univ : Set M)), hb]
    exact hd i.property
  have hc := (completeTheory.isMaximal L[[(univ : Set M)]] M).isComplete
  obtain ⟨a,ha⟩ := (closureRealize M ψ).mp
    ((hc.realize_sentence_iff _ M).mpr ((hc.realize_sentence_iff _ N).mp hn))
  refine ⟨fun j => ⟨a j,mem_univ _⟩,fun σ hσ => ?_⟩
  rw [Theory.CompleteType.mem_typeOf]
  exact Formula.realize_iInf.mp ha ⟨σ,hσ⟩

lemma test (B : Set M) (σ : L[[B]][[α]].Sentence)
    (τ : L[[(univ : Set M)]][[α]].Sentence)
    (h : ∀ x : α → M, σ ∈ (namedTheory L B).typeOf x ↔
      τ ∈ (namedTheory L (univ : Set M)).typeOf x) :
    σ ∈ restrictParameters (subset_univ B) q ↔ τ ∈ q := by
  let g := (L.lhomWithConstantsMap (Set.inclusion (subset_univ B))).addConstants α
  change g.onSentence σ ∈ q ↔ _
  apply (fullTrace q).trace_congr
  intro a
  change σ ∈ restrictParameters (subset_univ B)
    ((namedTheory L (univ : Set M)).typeOf (Subtype.val ∘ a)) ↔ _
  rw [restrict_typeOf]
  exact h _

lemma modelMem (h : A ⊆ B) (φ : L.Formula (α ⊕ (A ⊕ Fin n))) (b : Fin n → B)
    (x : α → M) :
    modelInstance h φ b ∈ (namedTheory L B).typeOf x ↔
      φ.Realize (pack A x (Subtype.val ∘ b)) := by
  unfold modelInstance
  rw [Theory.CompleteType.formula_mem_typeOf,paramRealize,Equiv.apply_symm_apply,
    Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (funext fun j => by rcases j with _|(_|_) <;> rfl))

/-- Compress the tuple and the fixed model names into one finite block for stable definability. -/
lemma trace (hm : IsAmbient T M κ) (hs : Stable T) (D : Set M)
    (φ : L.Formula (α ⊕ (A ⊕ Fin n))) (x : α → M) :
    ∃ ψ : L[[D]].Formula (Fin n), ∀ b : Fin n → D,
      ψ.Realize (Subtype.val ∘ b) ↔ φ.Realize (pack A x (Subtype.val ∘ b)) := by
  have : M ⊨ T := hm.2.1
  let f : α ⊕ (A ⊕ Fin n) → Fin n ⊕ (α ⊕ A) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl)
  obtain ⟨m,j,θ,hθ⟩ := compress (M := M) (φ.relabel f)
  let y := Sum.elim x (Subtype.val : A → M)
  obtain ⟨ψ,hψ⟩ := stableExternalTrace hm.1 hs (Theory.ModelType.of T M) D
    (ElementaryEmbedding.refl L M) (θ.relabel Sum.swap) (y ∘ j)
  refine ⟨ψ,fun b => (hψ b).trans ?_⟩
  let z := Subtype.val ∘ b
  change (θ.relabel Sum.swap).Realize (Sum.elim (y ∘ j) z) ↔ _
  rw [Formula.realize_relabel,show Sum.elim (y ∘ j) z ∘ Sum.swap = Sum.elim z (y ∘ j)
    by funext i; cases i <;> rfl,hθ,Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (funext fun i => by rcases i with _|(_|_) <;> rfl))

lemma finiteSmall (hm : IsAmbient T M κ) (β : Type*) [Finite β] : Below κ β := by
  unfold Below
  exact (lift_lt.mpr (lt_aleph0_of_finite β)).trans (by simpa using hm.2.2.1)

abbrev past (A : Set M) (s : ℕ → Fin n → M) (i : ℕ) :=
  A ∪ ⋃ j < i, range (s j)

lemma sequence (hm : IsAmbient T M κ) (ha : #A < κ) (b : Fin n → M)
    (r : (namedTheory L (univ : Set M)).CompleteType (Fin n))
    (hr : restrictParameters (subset_univ A) r = (namedTheory L A).typeOf b) :
    ∃ s : ℕ → Fin n → M, s 0 = b ∧ ∀ i, (namedTheory L (past A s i)).typeOf (s i) =
      restrictParameters (subset_univ _) r := by
  classical
  let B (i : ℕ) (f : ∀ j, j < i → Fin n → M) := A ∪ ⋃ j, ⋃ h : j < i, range (f j h)
  have ex (i : ℕ) (f : ∀ j, j < i → Fin n → M) :
      ∃ x : Fin n → M, (i = 0 → x = b) ∧ (namedTheory L (B i f)).typeOf x =
        restrictParameters (subset_univ _) r := by
    by_cases hi : i = 0
    · subst i
      refine ⟨b,fun _ => rfl,?_⟩
      have empty : B 0 f = A := by ext x; simp [B]
      rw [empty,hr]
    let g : Fin i × Fin n → M := fun z => f z.1 z.1.isLt z.2
    have small : #(B i f) < κ := by
      apply lt_of_le_of_lt _ (enlarge hm ha (finiteSmall hm _) g)
      apply mk_le_mk_of_subset
      apply union_subset_union_right
      intro x hx
      obtain ⟨j,h,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨k,rfl⟩ := hx
      exact ⟨(⟨j,h⟩,k),rfl⟩
    obtain ⟨x,hx⟩ := hm.2.2.2.1.realizeSmallTuple small (finiteSmall hm (Fin n))
      (restrictParameters (subset_univ _) r)
    exact ⟨x,fun h => (hi h).elim,hx⟩
  choose F hF using ex
  let s := Nat.lt_wfRel.wf.fix (C := fun _ => Fin n → M) F
  have eq (i) : s i = F i (fun j _ => s j) := WellFounded.fix_eq _ _ _
  refine ⟨s,(eq 0).trans ((hF _ _).1 rfl),fun i => ?_⟩
  rw [eq i]
  exact (hF i (fun j _ => s j)).2

open private finiteNames finiteNamesRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork

/-- The definition uses only finitely many sequence entries. Test it at a later
entry and use finite satisfiability of the coheir to move that entry into A. -/
lemma reflectTrace {s : ℕ → Fin n → M}
    {r : (namedTheory L (univ : Set M)).CompleteType (Fin n)}
    (fs : FinitelySatisfiedIn A r)
    (hr : ∀ i, (namedTheory L (past A s i)).typeOf (s i) =
      restrictParameters (subset_univ _) r)
    (ψ : L[[↥(A ∪ range (Function.uncurry s))]].Formula (Fin n))
    (hp : ∀ i, ψ.Realize (s i)) :
    ∃ m : Fin n → A, ψ.Realize (Subtype.val ∘ m) := by
  classical
  let D := A ∪ range (Function.uncurry s)
  let θ : L.Formula (D ⊕ Fin n) := BoundedFormula.constantsVarsEquiv ψ
  obtain ⟨k,d,f,hf⟩ := finiteNames θ
  have bound (j) : ∃ i, ∀ l > i, (d j).val ∈ past A s l := by
    rcases (d j).property with h|⟨⟨i,t⟩,h⟩
    · exact ⟨0,fun _ _ => Or.inl h⟩
    · exact ⟨i,fun l hl => Or.inr (mem_iUnion₂.mpr ⟨i,hl,t,h⟩)⟩
  choose u hu using bound
  obtain ⟨i,hi⟩ := (finite_range u).bddAbove
  let c : Fin k → past A s (i+1) := fun j =>
    ⟨(d j).val,hu j _ (Nat.lt_succ_of_le (hi (mem_range_self j)))⟩
  let σ := instanceSentence (θ.restrictFreeVar f : L.Formula (Fin n ⊕ Fin k)) c
  have eval (x : Fin n → M) :
      σ ∈ (namedTheory L (past A s (i+1))).typeOf x ↔ ψ.Realize x :=
    (Relative.mem _ _).trans ((finiteNamesRealize θ hf (Subtype.val : D → M) x).trans
      (paramRealize ψ x).symm)
  have h := (eval _).mpr (hp (i+1))
  rw [hr] at h
  let g := (L.lhomWithConstantsMap (Set.inclusion (subset_univ (past A s (i+1))))).addConstants (Fin n)
  obtain ⟨m,hm⟩ := fs {g.onSentence σ} (by
    simp only [Finset.coe_singleton,singleton_subset_iff]; exact h)
  refine ⟨m,(eval _).mp ?_⟩
  rw [← restrict_typeOf (subset_univ _) ]
  exact hm (g.onSentence σ) (Finset.mem_singleton_self _)

/-- Relative indiscernibility gives a common realization along the sequence.
Its stable trace reflects the instance back to the original type. -/
lemma moveIntoModel (hm : IsAmbient T M κ) (hs : Stable T)
    (S : L.ElementarySubstructure M) (ha : #(S : Set M) < κ)
    (hx : Below κ α) (a : α → M) (b : Fin n → M)
    (nd : ¬ TypeDividesOver L κ (S : Set M)
      ((namedTheory L ((S : Set M) ∪ range b)).typeOf a))
    (φ : L.Formula (α ⊕ ((S : Set M) ⊕ Fin n)))
    (hp : φ.Realize (pack (S : Set M) a b)) :
    ∃ m : Fin n → (S : Set M), φ.Realize (pack (S : Set M) a (Subtype.val ∘ m)) := by
  let A : Set M := S
  obtain ⟨r,hr,fs⟩ := exists_coheir S ((namedTheory L A).typeOf b)
  obtain ⟨s,h0,hr'⟩ := sequence hm ha b r hr
  have ind := coheir_indiscernible fs s hr'
  let d := fun i : ULift.{w} ℕ => s i.down
  have hd : IsIndiscernibleOver L A d := fun k x y hx hy =>
    ind k (ULift.down ∘ x) (ULift.down ∘ y) (fun _ _ h => hx h) (fun _ _ h => hy h)
  have hi : #(ULift.{w} ℕ) < κ := by simpa using hm.2.2.1
  obtain ⟨x,hx'⟩ := common hm ha hx (finiteSmall hm _) nd hi d ⟨0⟩
    (fun _ => Nat.zero_le _) h0 hd
  let D := A ∪ range (Function.uncurry s)
  obtain ⟨ψ,hψ⟩ := trace hm hs D φ x
  obtain ⟨m,hmem⟩ := reflectTrace fs hr' ψ (fun i =>
    (hψ (fun j => ⟨s i j,Or.inr ⟨(i,j),rfl⟩⟩)).mpr ((hx' ⟨i⟩ φ).mpr hp))
  have h := (hψ (fun j => ⟨(m j).val,Or.inl (m j).property⟩)).mp hmem
  let f : α ⊕ (A ⊕ Fin n) → α ⊕ (A ⊕ Fin n) :=
    Sum.map id (Sum.elim Sum.inl (Sum.inl ∘ m))
  have eq (a : α → M) (b : Fin n → M) :
      pack A a b ∘ f = pack A a (Subtype.val ∘ m) := by
    funext j; rcases j with _|(_|_) <;> rfl
  have e := (hx' ⟨0⟩).comp f φ
  rw [eq,eq] at e
  exact ⟨m,e.mp h⟩

lemma localRealization (hm : IsAmbient T M κ) (ha : #A < κ)
    (hx : Below κ α) (nf : ¬ TypeForksOver L κ A q) (b : Fin n → M) :
    ∃ a : α → M, (namedTheory L (A ∪ range b)).typeOf a =
      restrictParameters (subset_univ _) q ∧
      ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a) := by
  obtain ⟨a,h⟩ := hm.2.2.2.1.realizeSmallTuple (enlarge hm ha (finiteSmall hm _) b) hx
    (restrictParameters (subset_univ _) q)
  refine ⟨a,h,?_⟩
  rw [h]
  rintro ⟨k,φ,c,hc,div⟩
  apply nf
  refine ⟨k,φ,Set.inclusion (subset_univ _) ∘ c,?_,1,fun _ => k,fun _ => φ,
    fun _ => Subtype.val ∘ c,fun _ => div,fun _ h => ⟨0,h⟩⟩
  exact (test _ _ _ (fun x => by rw [Relative.mem,Relative.mem]; rfl)).mp hc

lemma smaller (h : A ⊆ B) {a : α → M}
    (e : (namedTheory L B).typeOf a = restrictParameters (subset_univ _) q) :
    (namedTheory L A).typeOf a = restrictParameters (subset_univ _) q := by
  rw [← restrict_typeOf h,e]
  apply SetLike.ext
  intro σ
  let g := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants α
  let f := (L.lhomWithConstantsMap (Set.inclusion (subset_univ A))).addConstants α
  change g.onSentence σ ∈ restrictParameters (subset_univ B) q ↔ f.onSentence σ ∈ q
  apply test
  intro x
  change σ ∈ restrictParameters h ((namedTheory L B).typeOf x) ↔
    σ ∈ restrictParameters (subset_univ A) ((namedTheory L (univ : Set M)).typeOf x)
  rw [restrict_typeOf,restrict_typeOf]

lemma atGlobal {b : Fin n → (univ : Set M)} {a : α → M}
    (e : (namedTheory L (A ∪ range (Subtype.val ∘ b))).typeOf a =
      restrictParameters (subset_univ _) q)
    (φ : L.Formula (α ⊕ (A ⊕ Fin n))) :
    modelInstance (subset_univ A) φ b ∈ q ↔ φ.Realize (pack A a (Subtype.val ∘ b)) := by
  let h : A ⊆ A ∪ range (Subtype.val ∘ b) := subset_union_left
  let c : Fin n → ↥(A ∪ range (Subtype.val ∘ b)) :=
    fun j => ⟨(b j).val,Or.inr (mem_range_self j)⟩
  rw [← show modelInstance h φ c ∈ restrictParameters (subset_univ _) q ↔
      modelInstance (subset_univ A) φ b ∈ q from
        test _ _ _ (fun x => by rw [modelMem,modelMem]; rfl),← e,modelMem]
  rfl

/-- Every sentence testing a global type uses just finitely many extra names. -/
lemma globalExt {r : (namedTheory L (univ : Set M)).CompleteType α}
    (h : ∀ {n : ℕ} (φ : L.Formula (α ⊕ (A ⊕ Fin n))) (b : Fin n → (univ : Set M)),
      modelInstance (subset_univ A) φ b ∈ q ↔ modelInstance (subset_univ A) φ b ∈ r) :
    q = r := by
  classical
  apply SetLike.ext
  intro σ
  obtain ⟨χ,rfl⟩ := Formula.equivSentence.surjective σ
  let θ : L.Formula ((univ : Set M) ⊕ α) := BoundedFormula.constantsVarsEquiv χ
  obtain ⟨k,b,f,hf⟩ := finiteNames θ
  let ρ : L.Formula (α ⊕ Fin k) := θ.restrictFreeVar f
  let φ : L.Formula (α ⊕ (A ⊕ Fin k)) := ρ.relabel (Sum.map id Sum.inr)
  have eq (x : α → (univ : Set M)) :
      Formula.equivSentence χ ∈ (namedTheory L (univ : Set M)).typeOf (Subtype.val ∘ x) ↔
      modelInstance (subset_univ A) φ b ∈
        (namedTheory L (univ : Set M)).typeOf (Subtype.val ∘ x) := by
    rw [Theory.CompleteType.formula_mem_typeOf,paramRealize,modelMem]
    unfold φ
    rw [Formula.realize_relabel,show pack A (Subtype.val ∘ x) (Subtype.val ∘ b) ∘
      Sum.map id Sum.inr = Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ b) by
        funext i; cases i <;> rfl]
    exact (finiteNamesRealize θ hf (Subtype.val : ↥(univ : Set M) → M) _).symm
  exact ((fullTrace q).trace_congr eq).trans ((h φ b).trans ((fullTrace r).trace_congr eq).symm)

end Stationarity
open Stationarity

/-- FND03-D01-03, stationarity over a model, with the defining scheme and heir property. -/
theorem modelStationarity :
    Specs.JointFoundations.FND03.modelStationarity_type.{u,v,w,t} := by
  intro L T M str ne κ hm hs S ha α hx p
  let A : Set M := S
  change IsAmbient T M κ at hm
  change Stable T at hs
  have scheme (q : (namedTheory L (univ : Set M)).CompleteType α)
      (hq : restrictParameters (subset_univ A) q = p) (nf : ¬ TypeForksOver L κ A q)
      {n : ℕ} (φ : L.Formula (α ⊕ (A ⊕ Fin n))) :
      (∀ b : Fin n → (univ : Set M), modelInstance (subset_univ A) φ b ∈ q →
        ∃ m : Fin n → A, modelInstance (Subset.refl A) φ m ∈ p) ∧
      (let Defines := fun ψ : L[[A]].Formula (Fin n) =>
         ∀ m : Fin n → A, ψ.Realize (Subtype.val ∘ m) ↔ modelInstance (Subset.refl A) φ m ∈ p
       (∃ ψ, Defines ψ) ∧ ∀ ψ, Defines ψ → ∀ b : Fin n → (univ : Set M),
         ψ.Realize (Subtype.val ∘ b) ↔ modelInstance (subset_univ A) φ b ∈ q) := by
    refine ⟨?_,?_,?_⟩
    · intro b hb
      obtain ⟨a,e,nd⟩ := localRealization hm ha hx nf (Subtype.val ∘ b)
      obtain ⟨m,hm'⟩ := moveIntoModel hm hs S ha hx a _ nd φ ((atGlobal e φ).mp hb)
      refine ⟨m,?_⟩
      rw [← hq,← smaller subset_union_left e,modelMem]
      exact hm'
    · obtain ⟨x,he⟩ := hm.2.2.2.1.realizeSmallTuple ha hx p
      obtain ⟨ψ,hψ⟩ := Stationarity.trace hm hs A φ x
      refine ⟨ψ,fun m => ?_⟩
      rw [← he,modelMem]
      exact hψ m
    · intro ψ defn b
      obtain ⟨a,e,nd⟩ := localRealization hm ha hx nf (Subtype.val ∘ b)
      rw [atGlobal e]
      let δ : L.Formula (α ⊕ (A ⊕ Fin n)) :=
        Formula.relabel Sum.inr (BoundedFormula.constantsVarsEquiv ψ)
      have ed (c : Fin n → M) : δ.Realize (pack A a c) ↔ ψ.Realize c := by
        unfold δ
        rw [Formula.realize_relabel,paramRealize]
        rfl
      rw [← ed,← Formula.realize_iff]
      by_contra bad
      obtain ⟨m,hm'⟩ := moveIntoModel hm hs S ha hx a _ nd (δ.iff φ).not
        (Formula.realize_not.mpr bad)
      apply Formula.realize_not.mp hm'
      rw [Formula.realize_iff,ed,defn,← hq,← smaller subset_union_left e,modelMem]
  refine ⟨?_,fun q hq nf => scheme q hq nf⟩
  obtain ⟨q,hq,fs⟩ := exists_coheir S p
  have nf := coheir_nonforking fs κ
  refine ⟨q,⟨hq,nf⟩,?_⟩
  rintro r ⟨hr,nr⟩
  apply globalExt (A := A)
  intro n φ b
  obtain ⟨ψ,d⟩ := (scheme q hq nf φ).2.1
  exact ((scheme r hr nr φ).2.2 ψ d b).symm.trans ((scheme q hq nf φ).2.2 ψ d b)

end JointFoundations.FND03
