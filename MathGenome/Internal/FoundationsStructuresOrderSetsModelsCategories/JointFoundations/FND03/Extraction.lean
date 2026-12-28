import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Indisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ramsey
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import Mathlib.Data.Finset.Sort

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe u v w t i j z b
namespace JointFoundations.FND03

private theorem sampling {I : Type i} [LinearOrder I] [Infinite I]
    (J : Type j) [LinearOrder J] {T : Type z} (arity : T → ℕ)
    (test : ∀ q, (Fin (arity q) → I) → Prop) :
    ∃ (U : Ultrafilter (Finset J × Finset T)) (f : Finset J × Finset T → J → I),
      (∀ n (x : Fin n → J), StrictMono x → ∀ᶠ d in U, StrictMono (f d ∘ x)) ∧
      ∀ q (x y : Fin (arity q) → J), StrictMono x → StrictMono y →
        ∀ᶠ d in U, test q (f d ∘ x) ↔ test q (f d ∘ y) := by
  classical
  let D := Finset J × Finset T
  let U := Ultrafilter.of (atTop : Filter D)
  have step (d : D) : ∃ g : J → I, StrictMonoOn g (↑d.1) ∧
      ∀ q ∈ d.2, ∀ x y : Fin (arity q) → J, StrictMono x → StrictMono y →
        (∀ a, x a ∈ d.1) → (∀ a, y a ∈ d.1) →
        (test q (g ∘ x) ↔ test q (g ∘ y)) := by
    let Q := {q : ↥d.2 // 0 < arity q.val}
    let c (q : Q) (s : Finset I) (h : s.card = arity q.val.val) : Bool :=
      decide (test q.val.val (s.orderEmbOfFin h))
    obtain ⟨H, _, hH, hc⟩ := simultaneousRamsey (β := fun _ : Q => Bool)
      (fun q : Q => arity q.val.val) (fun q => q.property) c
    obtain ⟨S,hS,hs⟩ := hH.exists_subset_card_eq d.1.card
    let emb : ↥d.1 ↪o I := (d.1.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (S.orderEmbOfFin hs)
    let g (a : J) := if h : a ∈ d.1 then emb ⟨a,h⟩ else Classical.arbitrary I
    have hg : StrictMonoOn g (↑d.1) := by
      intro a ha b hb hab
      simp only [g, dite_eq_left (show a ∈ d.1 from ha), dite_eq_left (show b ∈ d.1 from hb)]
      exact emb.strictMono (show (⟨a,ha⟩ : ↥d.1) < ⟨b,hb⟩ from hab)
    refine ⟨g, hg, ?_⟩
    intro q hq x y hx hy mx my
    by_cases hp : 0 < arity q
    · let l : Q := ⟨⟨q,hq⟩,hp⟩
      obtain ⟨b,hb⟩ := hc l
      have aux (x : Fin (arity q) → J) (hx : StrictMono x) (mx : ∀ a, x a ∈ d.1) :
          test q (g ∘ x) ↔ b = true := by
        have hm : StrictMono (g ∘ x) := fun a a' h => hg (mx a) (mx a') (hx h)
        let R := Finset.univ.image (g ∘ x)
        have hr : R.card = arity q := by rw [Finset.card_image_of_injective _ hm.injective, Finset.card_fin]
        have sub : ↑R ⊆ H := by
          intro a ha
          obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
          apply hS
          simp only [Function.comp_apply, g, dite_eq_left (mx k)]
          exact S.orderEmbOfFin_mem hs _
        rw [← hb R hr sub, Finset.orderEmbOfFin_unique (f := g ∘ x) hr (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hm]
        exact (decide_eq_true_iff).symm
      exact (aux x hx mx).trans (aux y hy my).symm
    · have : x = y := funext fun a => False.elim (hp (Nat.zero_le a.val |>.trans_lt a.isLt))
      rw [this]
  choose f hf using step
  have mem (n) (x : Fin n → J) : ∀ᶠ d in (U : Filter D), ∀ a, x a ∈ d.1 := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((Finset.univ.image x, ∅) : D)] with d hd a
    exact hd.1 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  refine ⟨U,f,?_,?_⟩
  · intro n x hx
    filter_upwards [mem n x] with d h a b hab
    exact (hf d).1 (h a) (h b) (hx hab)
  · intro q x y hx hy
    have hq : ∀ᶠ d in (U : Filter D), q ∈ d.2 := by
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop ((∅, {q}) : D)] with d hd
      exact hd.2 (Finset.mem_singleton_self q)
    filter_upwards [hq, mem _ x, mem _ y] with d h m m'
    exact (hf d).2 q h x y hx hy m m'

private theorem paramRealize {L : Language.{u,v}} {N : Type w} [L.Structure N]
    {B : Set N} {β : Type b} (φ : L[[B]].Formula β) (x : β → N) :
    φ.Realize x ↔ Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
      (Sum.elim (fun a : B => (a : N)) x) :=
  BoundedFormula.realize_constantsVarsEquiv.symm

private theorem namedLos {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {D : Type z} (U : Ultrafilter D) (A : Set M)
    (e : M ↪ₑ[L] Filter.Product (U : Filter D) (fun _ => M))
    (he : ∀ m, e m = ((fun _ : D => m) : Filter.Product (U : Filter D) (fun _ => M)))
    {β : Type b} (φ : L[[e '' A]].Formula β) :
    ∃ ψ : L[[A]].Formula β, ∀ x : β → D → M,
      (φ.Realize (M := Filter.Product (U : Filter D) (fun _ => M)) (fun a => (x a : Filter.Product (U : Filter D) (fun _ => M))) ↔
        ∀ᶠ d in (U : Filter D), ψ.Realize (fun a => x a d)) := by
  classical
  let N := Filter.Product (U : Filter D) (fun _ => M)
  have pre (a : ↥(e '' A)) : ∃ b : A, e b.val = a.val := by
    obtain ⟨b,h,hb⟩ := a.property
    exact ⟨⟨b,h⟩,hb⟩
  choose g hg using pre
  let θ : L.Formula (↥(e '' A) ⊕ β) := BoundedFormula.constantsVarsEquiv φ
  let χ := θ.relabel (Sum.map g id)
  refine ⟨BoundedFormula.constantsVarsEquiv.symm χ, fun x => ?_⟩
  let y : (A ⊕ β) → D → M := Sum.elim (fun a _ => a.val) x
  have eq : (fun a => (y a : N)) ∘ Sum.map g id =
      Sum.elim (fun a : ↥(e '' A) => (L.con a : N)) (fun a => (x a : N)) := by
    funext a
    cases a with
    | inl a => exact (he (g a).val).symm.trans (hg a)
    | inr a => rfl
  have h := Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) χ y
  unfold χ at h
  rw [Formula.realize_relabel, eq] at h
  refine Iff.trans (paramRealize φ _) (h.trans ?_)
  apply eventually_congr
  filter_upwards with d
  have ey : (fun a => y a d) =
      Sum.elim (fun a : A => (L.con a : M)) (fun a => x a d) := by
    funext a; cases a <;> rfl
  rw [ey]
  have hh := BoundedFormula.realize_constantsVarsEquiv
    (φ := BoundedFormula.constantsVarsEquiv.symm χ) (v := fun a => x a d) (xs := default)
  rw [Equiv.apply_symm_apply] at hh
  exact hh

private theorem typeEq {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {β : Type b} {x y : β → M}
    (h : ∀ φ : L[[A]].Formula β, φ.Realize x ↔ φ.Realize y) :
    (namedTheory L A).typeOf x = (namedTheory L A).typeOf y := by
  apply SetLike.ext
  intro σ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact h _

private theorem ofTypeEq {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {β : Type b} {x y : β → M}
    (h : (namedTheory L A).typeOf x = (namedTheory L A).typeOf y)
    (φ : L[[A]].Formula β) : φ.Realize x ↔ φ.Realize y := by
  have he : Formula.equivSentence φ ∈ (namedTheory L A).typeOf x ↔
      Formula.equivSentence φ ∈ (namedTheory L A).typeOf y := by rw [h]
  simpa only [Theory.CompleteType.formula_mem_typeOf] using he

private theorem stretchSample {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {D : Type z} (U : Ultrafilter D) (A : Set M)
    (e : M ↪ₑ[L] Filter.Product (U : Filter D) (fun _ => M))
    (he : ∀ m, e m = ((fun _ : D => m) : Filter.Product (U : Filter D) (fun _ => M)))
    {I : Type i} [LinearOrder I] {J : Type j} [LinearOrder J]
    (f : D → J → I)
    (hf : ∀ n (x : Fin n → J), StrictMono x → ∀ᶠ d in (U : Filter D), StrictMono (f d ∘ x))
    {β : Type b} (s : I → β → M) (hs : IsIndiscernibleOver L A s) :
    IsStretchOver L (e '' A) (fun i => e ∘ s i)
      (fun j a => ((fun d => s (f d j) a) : Filter.Product (U : Filter D) (fun _ => M))) := by
  intro n y hy
  obtain ⟨d,hd⟩ := (hf n y hy).exists
  refine ⟨⟨_,hd⟩, fun x hx => typeEq ?_⟩
  intro φ
  obtain ⟨ψ,hψ⟩ := namedLos U A e he φ
  refine (hψ (fun p d => s (f d (y p.1)) p.2)).trans ?_
  have ec : subtuple (fun i => e ∘ s i) x =
      (fun p : Fin n × β => ((fun _ : D => s (x p.1) p.2) :
        Filter.Product (U : Filter D) (fun _ => M))) := funext fun p => he _
  rw [ec]
  refine Iff.trans ?_ (hψ (fun p _ => s (x p.1) p.2)).symm
  apply eventually_congr
  filter_upwards [hf n y hy] with a ha
  exact ofTypeEq (hs n _ _ ha hx) ψ

theorem extractIndiscernible (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] [Infinite I]
    (s : I → α → M) (J : Type j) [LinearOrder J] [Infinite J] :
    ∃ (N : Type (max u v w t j)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (r : J → α → N),
      IsIndiscernibleOver L (e '' A) r ∧
      IsFinitelyBasedOver L (e '' A) (fun i => e ∘ s i) r ∧
      (∀ a : α, Function.Injective (fun i => s i a) → Function.Injective (fun j => r j a)) ∧
      (IsIndiscernibleOver L A s →
        IsStretchOver L (e '' A) (fun i => e ∘ s i) r) ∧
      ∀ (k : ℕ) (p : Fin k → α),
        IsIndiscernibleOver L A (fun i => s i ∘ p) →
        IsStretchOver L (e '' A) (fun i => e ∘ s i ∘ p) (fun j => r j ∘ p) := by
  classical
  let T := Σ n : ℕ, L[[A]].Formula (Fin n × α)
  let D := Finset J × Finset T
  obtain ⟨U,f,hf,ht⟩ := sampling (I := I) J (fun q : T => q.1)
    (fun q x => q.2.Realize (subtuple s x))
  let N := Filter.Product (U : Filter D) (fun _ => M)
  let diag : M → N := fun m => ((fun _ : D => m) : N)
  let e : M ↪ₑ[L] N := {
    toFun := diag
    map_formula' := by
      intro n φ a
      exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
        φ (fun i _ => a i)).trans eventually_const }
  let r : J → α → N := fun j a => ((fun d : D => s (f d j) a) : N)
  refine ⟨N, inferInstance, inferInstance, e, r, ?_, ?_, ?_,
    stretchSample U A e (fun _ => rfl) f hf s,
    fun k p => stretchSample U A e (fun _ => rfl) f hf (fun i => s i ∘ p)⟩
  · intro n x y hx hy
    apply typeEq
    intro φ
    obtain ⟨ψ,hψ⟩ := namedLos U A e (fun _ => rfl) φ
    refine (hψ (fun p d => s (f d (x p.1)) p.2)).trans ?_
    refine Iff.trans ?_ (hψ (fun p d => s (f d (y p.1)) p.2)).symm
    exact eventually_congr (ht ⟨n,ψ⟩ x y hx hy)
  · intro n y hy Δ hΔ
    have all : ∀ᶠ d in (U : Filter D), ∀ l ∈ Δ.toFinset,
        l.1.Realize (subtuple (fun i => e ∘ s i) (f d ∘ y)) ↔ l.2 = true := by
      apply (eventually_all_finset _).mpr
      intro l hl
      obtain ⟨ψ,hψ⟩ := namedLos U A e (fun _ => rfl) l.1
      have truth := (hψ (fun p d => s (f d (y p.1)) p.2)).symm.trans
        (hΔ l (List.mem_toFinset.mp hl))
      have pt (d : D) : l.1.Realize (subtuple (fun i => e ∘ s i) (f d ∘ y)) ↔
          ψ.Realize (subtuple s (f d ∘ y)) :=
        (hψ (fun p _ => s (f d (y p.1)) p.2)).trans eventually_const
      by_cases h : l.2 = true
      · filter_upwards [truth.mpr h] with d hd
        exact iff_of_true ((pt d).mpr hd) h
      · filter_upwards [Ultrafilter.eventually_not.mpr (mt truth.mp h)] with d hd
        exact iff_of_false (mt (pt d).mp hd) h
    obtain ⟨d,hd,hall⟩ := ((hf n y hy).and all).exists
    exact ⟨_,hd,fun l hl => hall l (List.mem_toFinset.mpr hl)⟩
  · intro a ha
    have ne (j k : J) (h : j < k) : r j a ≠ r k a := by
      let x : Fin 2 → J := ![j,k]
      have hx : StrictMono x := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        have : i = 0 := Subsingleton.elim _ _
        rw [this]
        exact h
      intro heq
      have eq : ∀ᶠ d in (U : Filter D), s (f d j) a = s (f d k) a :=
        Quotient.exact heq
      obtain ⟨d,hd,he⟩ := ((hf 2 x hx).and eq).exists
      exact (hd (show (0 : Fin 2) < 1 by decide)).ne (ha he)
    intro j k h
    exact le_antisymm (le_of_not_gt fun h' => ne k j h' h.symm)
      (le_of_not_gt fun h' => ne j k h' h)

end JointFoundations.FND03
