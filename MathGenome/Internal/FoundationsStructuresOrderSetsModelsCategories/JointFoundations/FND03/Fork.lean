import Mathlib.Data.Finset.Sort
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Indisc

open FirstOrder FirstOrder.Language Cardinal
universe u v w t

namespace JointFoundations.FND03

def GlobalType (L : Language.{u,v}) (M : Type w) [L.Structure M] (α : Type t) : Type (max u v w t) :=
  (namedTheory L (Set.univ : Set M)).CompleteType α

/- Choose the degree κ large enough for countable witnesses and the sets at hand. -/
def IsAmbient {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) : Prop :=
  CompleteWithInfiniteModel T ∧ (M ⊨ T) ∧ ℵ₀ < κ ∧ IsSaturated L M κ ∧
  ∀ A : Set M, #A < κ → ∀ f : A → M, IsPartialElementary L A f →
    ∃ e : M ≃[L] M, ∀ a : A, e a.val = f a

def instanceSentence {L : Language.{u,v}} {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) {B : Type w} (b : Fin n → B) : L[[B]][[α]].Sentence :=
  Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b))))

/- Use the uniform finite inconsistency formulation of L10129–31. A finite conjunction
with parameters in M has a realization in an elementary extension iff it has one in M.
The index order can be transported to the universe of M since its size is below κ. -/
def DividesOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) : Prop :=
  ∃ (I : Type w) (_ : LinearOrder I) (_ : Infinite I), #I < κ ∧
    ∃ (s : I → Fin n → M) (i₀ : I), (∀ i, i₀ ≤ i) ∧ s i₀ = b ∧
      IsIndiscernibleOver L A s ∧
      ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))

def ForksOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) : Prop :=
  ∃ (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M),
    (∀ i, DividesOver L κ A (ψ i) (c i)) ∧
    ∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ i, (ψ i).Realize (Sum.elim a (c i))

def TypeDividesOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → B),
    instanceSentence φ b ∈ p ∧ DividesOver L κ A φ (fun i => (b i).val)

def TypeForksOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → B),
    instanceSentence φ b ∈ p ∧ ForksOver L κ A φ (fun i => (b i).val)

def IndependentOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (a : α → M) (B : Set M) : Prop :=
  ∀ (n : ℕ) (j : Fin n → α),
    ¬ TypeForksOver L κ A ((namedTheory L (A ∪ B)).typeOf (a ∘ j))

def SetsIndependentOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) (X B : Set M) : Prop :=
  IndependentOver L κ A (fun x : X => x.val) B

def IsMorleySequence (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) {α : Type t} (s : ℕ → α → M) : Prop :=
  IsIndiscernibleOver L A s ∧
  ∀ i, ¬ TypeDividesOver L κ A
    ((namedTheory L (A ∪ ⋃ j < i, Set.range (s j))).typeOf (s i))

def IsStationary (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w}) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) : Prop :=
  ∃! q : GlobalType L M α,
    restrictParameters (Set.subset_univ B) q = p ∧ ¬ TypeForksOver L κ B q

def SimpleTheory {L : Language.{u,v}} (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] (κ : Cardinal.{max u v}),
    IsAmbient T M κ → ∀ B : Set M, #B < κ →
    ∀ (n : ℕ) (p : TypesOver L B n), ∃ A : Set M, A ⊆ B ∧ #A ≤ tau L ∧
      ¬ TypeDividesOver L κ A p

def Superstable {L : Language.{u,v}} (T : L.Theory) : Prop :=
  Stable T ∧
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] (κ : Cardinal.{max u v}),
    IsAmbient T M κ → ∀ B : Set M, #B < κ →
    ∀ (n : ℕ) (p : TypesOver L B n), ∃ A : Set M, A ⊆ B ∧ A.Finite ∧
      ¬ TypeForksOver L κ A p

/- Foundation rank on types over small sets in the chosen ambient model. At zero the
condition is vacuous. At a successor the largest predecessor suffices, and at a limit
the condition collects all earlier bounds. Use in simple theories, or as U in stable ones. -/
def SURankGE (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}) : Prop :=
  Specs.JointFoundations.FND03.SURankGE_value L κ p δ

def URankGE (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) (δ : Ordinal.{w}) : Prop :=
  SURankGE L κ p δ

def HasInfiniteSURank (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) : Prop :=
  ∀ δ : Ordinal.{w}, SURankGE L κ p δ

def HasInfiniteURank (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (κ : Cardinal.{w})
    {n : ℕ} {B : Set M} (p : TypesOver L B n) : Prop :=
  ∀ δ : Ordinal.{w}, URankGE L κ p δ

section Rank
open Order
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {n : ℕ} {B : Set M} {p : TypesOver L B n} {δ β : Ordinal.{w}}

theorem suRankGE_iff : SURankGE L κ p δ ↔
    ∀ γ < δ, ∃ (C : Set M) (h : B ⊆ C) (q : TypesOver L C n),
      #C < κ ∧ restrictParameters h q = p ∧ TypeForksOver L κ B q ∧
        SURankGE L κ q γ := by
  unfold SURankGE
  rw [Specs.JointFoundations.FND03.SURankGE_value]
  rfl

theorem SURankGE.mono (h : SURankGE L κ p δ) (hle : β ≤ δ) : SURankGE L κ p β :=
  suRankGE_iff.mpr fun γ hγ => suRankGE_iff.mp h γ (hγ.trans_le hle)

theorem suRankGE_zero : SURankGE L κ p 0 :=
  suRankGE_iff.mpr fun _ h => (not_lt_of_ge zero_le h).elim

theorem suRankGE_succ : SURankGE L κ p (succ δ) ↔
    ∃ (C : Set M) (h : B ⊆ C) (q : TypesOver L C n),
      #C < κ ∧ restrictParameters h q = p ∧ TypeForksOver L κ B q ∧ SURankGE L κ q δ := by
  refine ⟨fun h => suRankGE_iff.mp h δ (lt_succ δ), ?_⟩
  rintro ⟨C, h, q, hs, hr, hf, hq⟩
  exact suRankGE_iff.mpr fun _ hb => ⟨C, h, q, hs, hr, hf, hq.mono (lt_succ_iff.mp hb)⟩

theorem suRankGE_limit (hd : IsSuccLimit δ) :
    SURankGE L κ p δ ↔ ∀ γ < δ, SURankGE L κ p γ := by
  exact ⟨fun h _ hb => h.mono hb.le, fun h => suRankGE_iff.mpr fun γ hg =>
    suRankGE_succ.mp (h _ (hd.succ_lt hg))⟩

end Rank

section Inconsistency
open FirstOrder.Language.Structure
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {α : Type t} {n : ℕ}

private noncomputable def instF (φ : L.Formula (α ⊕ Fin n)) {B : Type*}
    (b : Fin n → B) : L[[B]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b)))

omit [Nonempty M] in
private theorem realizeInst (φ : L.Formula (α ⊕ Fin n)) {B : Type*}
    [L[[B]].Structure M] [(L.lhomWithConstants B).IsExpansionOn M]
    (b : Fin n → B) (a : α → M) :
    (instF φ b).Realize a ↔ φ.Realize (Sum.elim a (fun i => (L.con (b i) : M))) := by
  unfold instF Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  apply Formula.realize_relabel.trans
  apply iff_of_eq
  congr 1
  funext x
  cases x <;> rfl

private theorem closureRealize (M : Type w) [L.Structure M] [Nonempty M]
    [DecidableEq α] (ψ : L.Formula α) :
    ψ.exClosure.Realize M ↔ ∃ a : α → M, ψ.Realize a := by
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
  apply exists_congr
  intro a
  let := constantsOn.structure a
  simpa only [Equiv.symm_apply_apply] using
    (Formula.realize_equivSentence_symm M (Formula.equivSentence ψ) a).symm

private theorem finiteRealizations (M : Type w) [L.Structure M] [Nonempty M]
    {I : Type*} [Nonempty I] (f : I → L.Formula α) :
    ((L.lhomWithConstants α).onTheory (L.completeTheory M) ∪
      Set.range (fun i => Formula.equivSentence (f i))).IsSatisfiable ↔
    ∀ d : Finset I, ∃ a : α → M, ∀ i ∈ d, (f i).Realize a := by
  classical
  let T := (L.lhomWithConstants α).onTheory (L.completeTheory M)
  constructor
  · rintro ⟨N⟩ d
    let := (L.lhomWithConstants α).reduct N
    let ψ := Formula.iInf (fun i : d => f i)
    have hN : N ⊨ ψ.exClosure := by
      refine (closureRealize N ψ).mpr ⟨fun a => (L.con a : N), Formula.realize_iInf.mpr ?_⟩
      intro i
      exact (Formula.realize_equivSentence N (f i)).mp
        ((Theory.model_iff _).mp N.is_model _ (Or.inr ⟨i.val, rfl⟩))
    have hM : M ⊨ ψ.exClosure := by
      by_contra hn
      have h : N ⊨ T := (Theory.model_iff _).mpr fun _ h =>
        (Theory.model_iff _).mp N.is_model _ (Or.inl h)
      have : N ⊨ L.completeTheory M := (LHom.onTheory_model _ _).mp h
      exact (Sentence.realize_not N).mp
        (Theory.realize_sentence_of_mem (L.completeTheory M)
          (mem_completeTheory.mpr ((Sentence.realize_not M).mpr hn))) hN
    obtain ⟨a, ha⟩ := (closureRealize M ψ).mp hM
    exact ⟨a, fun i hi => Formula.realize_iInf.mp ha ⟨i, hi⟩⟩
  · intro h
    let U : I → L[[α]].Theory := fun i => T ∪ {Formula.equivSentence (f i)}
    have hu : (⋃ i, U i) = T ∪ Set.range (fun i => Formula.equivSentence (f i)) := by
      ext σ
      simp [U, eq_comm, exists_or, or_comm]
    rw [← hu, Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset]
    intro d
    obtain ⟨a, ha⟩ := h d
    let := constantsOn.structure a
    have hT : M ⊨ T := (LHom.onTheory_model _ _).mpr inferInstance
    have : M ⊨ ⋃ i ∈ d, U i := by
      apply (Theory.model_iff _).mpr
      intro σ hσ
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
      obtain ⟨hid, ht | he⟩ := Set.mem_iUnion.mp hi
      · exact Theory.realize_sentence_of_mem T ht
      · rw [Set.mem_singleton_iff.mp he]
        exact (Formula.realize_equivSentence M _).mpr (ha i hid)
    exact Theory.Model.isSatisfiable M

private theorem transfer {I : Type w} [LinearOrder I] {A : Set M}
    {s : I → Fin n → M} (φ : L.Formula (α ⊕ Fin n))
    (hs : IsIndiscernibleOver L A s) {k : ℕ} {x y : Fin k → I}
    (hx : StrictMono x) (hy : StrictMono y) :
    (∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (x r)))) ↔
    (∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (y r)))) := by
  classical
  let ψ := Formula.iInf (fun r : Fin k =>
    instF ((L.lhomWithConstants A).onFormula φ) (fun i => (r,i)))
  have h (z : Fin k → I) :
      ψ.exClosure ∈ (namedTheory L A).typeOf (subtuple s z) ↔
      ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (z r))) := by
    let := constantsOn.structure (subtuple s z)
    change M ⊨ ψ.exClosure ↔ _
    rw [closureRealize]
    apply exists_congr
    intro a
    rw [Formula.realize_iInf]
    apply forall_congr'
    intro r
    rw [realizeInst, LHom.realize_onFormula]
    rfl
  rw [← h x, ← h y, hs k x y hx hy]

/-- The uniform obstruction on the original indiscernible sequence, with all
ambient parameters named. No saturation or finiteness of α is required. -/
theorem inconsistent_iff_uniform {I : Type w} [LinearOrder I] [Infinite I]
    {A : Set M} {s : I → Fin n → M} (φ : L.Formula (α ⊕ Fin n))
    (hs : IsIndiscernibleOver L A s) :
    (¬ ((L[[(Set.univ : Set M)]].lhomWithConstants α).onTheory
        (namedTheory L (Set.univ : Set M)) ∪
        Set.range (fun i => instanceSentence φ
          (fun r => (⟨s i r, Set.mem_univ _⟩ : (Set.univ : Set M))))).IsSatisfiable) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r))) := by
  classical
  let f := fun i => instF φ (fun r => (⟨s i r, Set.mem_univ _⟩ : (Set.univ : Set M)))
  have hf (i : I) (a : α → M) : (f i).Realize a ↔ φ.Realize (Sum.elim a (s i)) :=
    realizeInst φ _ a
  refine (not_congr (finiteRealizations M f)).trans ?_
  simp only [hf, not_forall]
  constructor
  · rintro ⟨d, hd⟩
    have hp : 0 < d.card := by
      by_contra h
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      subst d
      exact hd ⟨fun _ => Classical.choice inferInstance, by simp⟩
    refine ⟨d.card, hp, ?_⟩
    intro j hj hjr
    let e := Finset.univ.image j
    have he : e.card = d.card := by
      unfold e
      rw [Finset.card_image_of_injective _ hj, Finset.card_univ,
        Fintype.card_fin]
    apply hd
    have hr : ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (e.orderEmbOfFin he r))) := by
      obtain ⟨a, ha⟩ := hjr
      refine ⟨a, fun r => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.orderEmbOfFin_mem he r)
      rw [← hi]
      exact ha i
    obtain ⟨a, ha⟩ := (transfer φ hs (e.orderEmbOfFin he).strictMono
      (d.orderEmbOfFin rfl).strictMono).mp hr
    refine ⟨a, fun i hi => ?_⟩
    obtain ⟨r, rfl⟩ := (show i ∈ Set.range (d.orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]; exact hi)
    exact ha r
  · rintro ⟨k, _, hk⟩
    let j : Fin k → I := fun i => Infinite.natEmbedding I i.val
    refine ⟨Finset.univ.image j, ?_⟩
    rintro ⟨a, ha⟩
    exact hk j ((Infinite.natEmbedding I).injective.comp Fin.val_injective)
      ⟨a, fun r => ha _ (Finset.mem_image_of_mem j (Finset.mem_univ r))⟩

end Inconsistency
end JointFoundations.FND03
