import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ChangeParam
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D01_04

open FirstOrder FirstOrder.Language Cardinal Order Set
universe u t z w
namespace JointFoundations.FND03
open BF Witness Relative Simple
namespace IndependentAmalgam
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B C : Set M} {α : Type t} {β : Type z} {γ : Type w}

abbrev holds (φ : L.Formula (A ⊕ (γ ⊕ α))) (x : γ → M) (a : α → M) :=
  φ.Realize (Sum.elim Subtype.val (Sum.elim x a))

lemma same {x y : γ → M} {a : α → M}
    (h : ∀ φ : L.Formula (A ⊕ (γ ⊕ α)), holds φ x a → holds φ y a) :
    (namedTheory L (A ∪ range a)).typeOf y = (namedTheory L (A ∪ range a)).typeOf x := by
  apply over.mpr
  intro θ
  choose p hp using param A a
  let f : A ⊕ α → A ⊕ (γ ⊕ α) := Sum.map id Sum.inr
  let g := Sum.elim (f ∘ p) (Sum.inr ∘ Sum.inl : γ → A ⊕ (γ ⊕ α))
  have eq (v : γ → M) : holds (θ.relabel g) v a ↔
      θ.Realize (Sum.elim Subtype.val v) := by
    unfold holds
    rw [Formula.realize_relabel]
    have E : Sum.elim (Subtype.val : A → M) (Sum.elim v a) ∘ g =
        Sum.elim (Subtype.val : ↥(A ∪ range a) → M) v := by
      funext j
      cases j with
      | inr => rfl
      | inl m =>
        change Sum.elim _ _ (f (p m)) = m.val
        rw [← hp m]
        cases p m <;> rfl
    rw [E]
  rw [← eq,← eq]
  refine ⟨fun hy => ?_, h _⟩
  by_contra hx
  exact Formula.realize_not.mp (h _ (Formula.realize_not.mpr hx)) hy

omit [Nonempty M] in
lemma size (inf : ℵ₀ ≤ μ) (ha : #A ≤ μ) (hb : #B ≤ μ) : #(A ∪ B : Set M) ≤ μ :=
  (mk_union_le _ _).trans (add_le_of_le inf ha hb)

variable (hm : IsAmbient T M κ) (simple : SimpleTheory T) (ht : tau L ≤ μ)
  (hk : μ < κ) (hs : succ (tau L) < κ) (hl : extractionLength (2 ^ μ) ≤ κ)
include hm simple ht hk hs hl

lemma flip {a : α → M} {b : β → M} (ha : #A ≤ μ)
    (hx : lift.{u} (#α) ≤ lift.{t} μ) (hy : lift.{u} (#β) ≤ lift.{z} μ)
    (h : IndependentOver L κ A a (range b)) : IndependentOver L κ A b (range a) :=
  independent_range.mpr (independent_symm hm simple ht hk hs hl ha
    (rangeCard_le a hx) (rangeCard_le b hy) (independent_range.mp h))

lemma joinRight {a : α → M} (ha : #A ≤ μ) (hb : #B ≤ μ) (hc : #C ≤ μ)
    (hx : lift.{u} (#α) ≤ lift.{t} μ)
    (h : IndependentOver L κ A a B) (g : IndependentOver L κ (A ∪ B) a C) :
    IndependentOver L κ A a (B ∪ C) := by
  have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
  have ab := size inf ha hb
  have h' : IndependentOver L κ A a (A ∪ B) := by
    apply independent_iff_nonforking.mpr
    rw [union_eq_self_of_subset_left subset_union_left]
    exact independent_iff_nonforking.mp h
  have g' : IndependentOver L κ (A ∪ B) a (A ∪ B ∪ C) := by
    apply independent_iff_nonforking.mpr
    rw [union_eq_self_of_subset_left subset_union_left]
    exact independent_iff_nonforking.mp g
  have r := independent_trans hm simple ht hk hs hl subset_union_left subset_union_left
    ab (size inf ab hc) hx a h' g'
  rw [union_assoc] at r
  exact independent_mono r subset_union_right id

lemma compatible (S : L.ElementarySubstructure M) (hS : #(S : Set M) ≤ μ)
    (ha : lift.{u} (#α) ≤ lift.{t} μ) (hb : lift.{u} (#β) ≤ lift.{z} μ)
    (hc : lift.{u} (#γ) ≤ lift.{w} μ) (a : α → M) (b : β → M) (c d : γ → M)
    (ab : IndependentOver L κ (S : Set M) a (range b))
    (ca : IndependentOver L κ (S : Set M) c (range a))
    (db : IndependentOver L κ (S : Set M) d (range b))
    (cd : (namedTheory L (S : Set M)).typeOf c = (namedTheory L (S : Set M)).typeOf d)
    (φ : L.Formula ((S : Set M) ⊕ (γ ⊕ α))) (ψ : L.Formula ((S : Set M) ⊕ (γ ⊕ β)))
    (hφ : holds φ c a) (hψ : holds ψ d b) :
    NonforkingConjunction L κ (S : Set M) φ a ψ b := by
  let D := (S : Set M) ∪ range c
  have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
  have ma := rangeCard_le a ha
  have mb := rangeCard_le b hb
  have mc := rangeCard_le c hc
  have md : #D ≤ μ := size inf hS mc
  obtain ⟨f,hf,fc⟩ := move hm (hS.trans_lt hk) (hc.trans_lt (lift_lt.mpr hk)) cd.symm
  -- Extend the transported type of b over Sc, then use homogeneity over Sc.
  have sm := (size inf md (size inf ma mb)).trans_lt hk
  obtain ⟨q,hq,nf⟩ := extend_nonforking (subset_union_left (s := D) (t := range a ∪ range b))
    _ (extensionBase hm simple ((namedTheory L D).typeOf (⇑f ∘ b)))
  have sb : Below κ β := hb.trans_lt (lift_lt.mpr hk)
  obtain ⟨b',rfl⟩ := IsSaturated.realizeSmallTuple hm.2.2.2.1 sm sb q
  rw [restrict_typeOf] at hq
  obtain ⟨g,hg,gb⟩ := move hm (md.trans_lt hk) sb hq.symm
  let e := g.comp f
  have fix : ∀ x ∈ (S : Set M), e x = x := by
    intro x h
    change g (f x) = x
    rw [hf x h,hg x (.inl h)]
  have ec : ⇑e ∘ d = c := by
    change ⇑g ∘ (⇑f ∘ d) = c
    rw [fc]
    exact funext fun i => hg _ (.inr (mem_range_self i))
  have eb : ⇑e ∘ b = b' := gb
  have cb : IndependentOver L κ (S : Set M) c (range b') := by
    have h := (independent_map e).mp db
    rwa [fixImage e fix,ec,← range_comp,eb] at h
  have ind : IndependentOver L κ D b' (range a ∪ range b) := independent_iff_nonforking.mpr nf
  have mb' := rangeCard_le b' hb
  have ac := IndependentAmalgam.flip hm simple ht hk hs hl hS hc ha ca
  have acb := joinRight hm simple ht hk hs hl hS mc mb' ha ac
    (IndependentAmalgam.flip hm simple ht hk hs hl md hb ha
      (show IndependentOver L κ D b' (range a) from independent_mono ind subset_union_left id))
  have cab : IndependentOver L κ (S : Set M) c (range a ∪ range b') := by
    rw [union_comm]
    apply joinRight hm simple ht hk hs hl hS mb' ma hc cb
    apply IndependentAmalgam.flip hm simple ht hk hs hl (size inf hS mb') ha hc
    exact independent_mono (independent_base acb subset_union_left
      (union_subset_union_right _ subset_union_right)) subset_union_left id
  have total := joinRight hm simple ht hk hs hl hS mc (size inf ma mb) hb
    (IndependentAmalgam.flip hm simple ht hk hs hl hS hc hb cb) ind
  have abb : IndependentOver L κ (S : Set M) a (range b' ∪ range b) := by
    rw [union_comm]
    apply joinRight hm simple ht hk hs hl hS mb mb' ha ab
    apply IndependentAmalgam.flip hm simple ht hk hs hl (size inf hS mb) hb ha
    exact independent_mono (independent_base total subset_union_left
      (union_subset_union_right _ (subset_union_right.trans subset_union_right)))
      (subset_union_left.trans subset_union_right) id
  apply changeParamModel hm simple ht hk hs hl S hS ha hb a b' b
    (byAuto e fix eb).symm abb hc φ ψ
  apply Change.escape a b' subset_union_left subset_union_right φ ψ c cab hφ
  have eq : ⇑e ∘ Sum.elim (Subtype.val : ↥(S : Set M) → M) (Sum.elim d b) =
      Sum.elim Subtype.val (Sum.elim c b') := by
    funext j
    rcases j with j|(j|j)
    · exact fix _ j.property
    · exact congrFun ec j
    · exact congrFun eb j
  rw [← eq,StrongHomClass.realize_formula]
  exact hψ

end IndependentAmalgam
open IndependentAmalgam

theorem independenceTheorem :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ (S : L.ElementarySubstructure M), #(S : Set M) ≤ μ →
    ∀ {α : Type t} {β : Type z} {γ : Type w},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ → lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (a : α → M) (b : β → M) (c d : γ → M),
    IndependentOver L κ (S : Set M) a (range b) →
    IndependentOver L κ (S : Set M) c (range a) →
    IndependentOver L κ (S : Set M) d (range b) →
    (namedTheory L (S : Set M)).typeOf c = (namedTheory L (S : Set M)).typeOf d →
    ∃ e : γ → M, IndependentOver L κ (S : Set M) e (range a ∪ range b) ∧
      (namedTheory L ((S : Set M) ∪ range a)).typeOf e =
        (namedTheory L ((S : Set M) ∪ range a)).typeOf c ∧
      (namedTheory L ((S : Set M) ∪ range b)).typeOf e =
        (namedTheory L ((S : Set M) ∪ range b)).typeOf d := by
  classical
  intro L T M _ _ κ μ hm simple ht hk hs hl S hS α β γ ha hb hc a b c d ab ca db cd
  let A : Set M := S
  let B := A ∪ (range a ∪ range b)
  -- Work in one language with constants for both sides. Each condition
  -- is implied by a pair of formulas from the two prescribed types.
  let p : Set (L[[B]].Formula γ) := {θ |
    ∃ (φ : L.Formula (A ⊕ (γ ⊕ α))) (ψ : L.Formula (A ⊕ (γ ⊕ β))),
      holds φ c a ∧ holds ψ d b ∧ ∀ x : γ → M, holds φ x a → holds ψ x b → θ.Realize x}
  have pack (F : Finset p) :
      ∃ (φ : L.Formula (A ⊕ (γ ⊕ α))) (ψ : L.Formula (A ⊕ (γ ⊕ β))),
        holds φ c a ∧ holds ψ d b ∧ ∀ x : γ → M, holds φ x a → holds ψ x b →
          ∀ θ ∈ F, θ.val.Realize x := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨⊤,⊤,Formula.realize_top.mpr trivial,Formula.realize_top.mpr trivial,
        fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert θ F _ ih =>
      obtain ⟨φ,ψ,hφ,hψ,h⟩ := ih
      obtain ⟨φ',ψ',hφ',hψ',g⟩ := θ.property
      refine ⟨φ ⊓ φ',ψ ⊓ ψ',Formula.realize_inf.mpr ⟨hφ,hφ'⟩,
        Formula.realize_inf.mpr ⟨hψ,hψ'⟩,?_⟩
      intro x u v χ hχ
      obtain ⟨u₁,u₂⟩ := Formula.realize_inf.mp u
      obtain ⟨v₁,v₂⟩ := Formula.realize_inf.mp v
      rcases Finset.mem_insert.mp hχ with rfl|hχ
      · exact g x u₂ v₂
      · exact h x u₁ v₁ χ hχ
  have avoid : ∀ (F : Finset p) (n : ℕ) (m : Fin n → ℕ) (θ : ∀ i, L.Formula (γ ⊕ Fin (m i)))
      (r : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (θ i) (r i)) →
      ∃ x : γ → M, (∀ χ ∈ F, χ.val.Realize x) ∧ ∀ i, ¬ (θ i).Realize (Sum.elim x (r i)) := by
    intro F n m θ r hd
    obtain ⟨φ,ψ,hφ,hψ,g⟩ := pack F
    obtain ⟨x,u,v,h⟩ := compatible hm simple ht hk hs hl S hS ha hb hc a b c d
      ab ca db cd φ ψ hφ hψ n m θ r hd
    exact ⟨x,g x u v,h⟩
  obtain ⟨q,hq,nf⟩ := complete_nonforking (Subset.refl B) p avoid
  have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
  have sm : #B ≤ μ := IndependentAmalgam.size inf hS
    (IndependentAmalgam.size inf (rangeCard_le a ha) (rangeCard_le b hb))
  obtain ⟨e,rfl⟩ := IsSaturated.realizeSmallTuple hm.2.2.2.1 (sm.trans_lt hk)
    (hc.trans_lt (lift_lt.mpr hk)) q
  have real (θ : L[[B]].Formula γ) (h : θ ∈ p) : θ.Realize e := by
    have g := hq θ h
    rwa [restrict_typeOf,Theory.CompleteType.formula_mem_typeOf] at g
  refine ⟨e,independent_iff_nonforking.mpr nf,same ?_,same ?_⟩
  · intro φ hφ
    obtain ⟨θ,hθ⟩ := Change.specialize (B := B) subset_union_left a
      (subset_union_left.trans subset_union_right) φ
    exact (hθ e).mp (real θ ⟨φ,⊤,hφ,Formula.realize_top.mpr trivial,
      fun x u _ => (hθ x).mpr u⟩)
  · intro ψ hψ
    obtain ⟨θ,hθ⟩ := Change.specialize (B := B) subset_union_left b
      (subset_union_right.trans subset_union_right) ψ
    exact (hθ e).mp (real θ ⟨⊤,ψ,Formula.realize_top.mpr trivial,hψ,
      fun x _ v => (hθ x).mpr v⟩)

end JointFoundations.FND03
