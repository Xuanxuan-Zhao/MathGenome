import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Types
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_02
import Mathlib.SetTheory.Cardinal.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z t i
namespace JointFoundations.FND03
namespace BF
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
  {R S : Set (M × N)}

/-- A graph preserves formulas on all finite lists of its pairs. Equality then gives
functionality in both directions, even when a list repeats a coordinate. -/
def Good (L : Language.{u,v}) [L.Structure M] [L.Structure N] (R : Set (M × N)) : Prop :=
  ∀ ⦃n : ℕ⦄ (a : Fin n → M) (b : Fin n → N), (∀ j, (a j,b j) ∈ R) →
    ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b

lemma Good.all {α : Type i} (h : Good L R) (a : α → M) (b : α → N)
    (hab : ∀ j, (a j,b j) ∈ R) (φ : L.Formula α) : φ.Realize a ↔ φ.Realize b := by
  classical
  let e := Fintype.equivFin φ.freeVarFinset
  have hh := h (a ∘ Subtype.val ∘ e.symm) (b ∘ Subtype.val ∘ e.symm)
    (fun j => hab _) (φ.restrictFreeVar e)
  exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := e) a
    (by simp)).symm.trans (hh.trans (BoundedFormula.realize_restrictFreeVar b (by simp)))

lemma Good.eq (h : Good L R) {x x' : M} {y y' : N} (a : (x,y) ∈ R) (b : (x',y') ∈ R) :
    x = x' ↔ y = y' := by
  have e := h.all (fun i : Bool => if i then x else x') (fun i => if i then y else y')
    (by intro j; cases j <;> simp [a,b]) ((Term.var true).equal (Term.var false))
  simpa using e

lemma Good.flip (h : Good L R) : Good L (Prod.swap ⁻¹' R) :=
  fun {_} a b hab φ => (h b a hab φ).symm

def Below (κ : Cardinal.{t}) (α : Type i) := lift.{t} (#α) < lift.{i} κ

lemma Below.surj {α : Type w} {β : Type z} (h : Below κ α)
    {f : α → β} (hf : Function.Surjective f) : Below κ β := by
  unfold Below at *
  apply lift_lt.{_,w} |>.mp
  have e := lift_le.{t,_}.mpr (lift_mk_le_lift_mk_of_surjective hf)
  have d := lift_lt.{_,z}.mpr h
  simp only [lift_lift] at e d ⊢
  exact e.trans_lt d

lemma Below.ins {α : Type w} {A : Set α} (h : Below κ A) (hk : ℵ₀ ≤ κ) (x : α) :
    Below κ ↥(insert x A) := by
  apply (lift_le.mpr mk_insert_le).trans_lt
  rw [lift_add, lift_one]
  exact add_one_lt_of_lt (by simpa using lift_le.{w}.mpr hk) h

/-- Name the second projection of the graph in both models, using the unique
corresponding source elements. The source then models the named target theory.
Realize the type of x and turn names back into variables to test the enlarged graph. -/
lemma Good.add (h : Good L R) (hN : IsSaturated L N κ) (hr : Below κ R) (x : M) :
    ∃ y : N, Good L (insert (x,y) R) := by
  let B := Prod.snd '' R
  have hb : Below κ B := hr.surj (f := fun p : R => (⟨p.val.2, p.val,p.property,rfl⟩ : B))
    (by rintro ⟨_,p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩)
  have ex : ∀ b : B, ∃ a : M, (a,b.val) ∈ R := by
    rintro ⟨_,⟨a,b⟩,hp,rfl⟩
    exact ⟨a,hp⟩
  choose a ha using ex
  let := constantsOn.structure a
  have : M ⊨ namedTheory L B := by
    constructor
    intro φ hφ
    exact (Formula.realize_equivSentence_symm_con M φ).mp
      ((h.all a Subtype.val ha (Formula.equivSentence.symm φ)).mpr
        ((Formula.realize_equivSentence_symm_con N φ).mpr hφ))
  let c : Fin 1 → M := fun _ => x
  obtain ⟨d,hd⟩ := hN.2 B hb ((namedTheory L B).typeOf c)
  refine ⟨d 0, ?_⟩
  intro n s t hst φ
  have ex' : ∀ j, ∃ k : B ⊕ Fin 1, Sum.elim a c k = s j ∧
      Sum.elim (Subtype.val : B → N) d k = t j := by
    intro j
    rcases mem_insert_iff.mp (hst j) with e | e
    · exact ⟨.inr 0,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
    · let b : B := ⟨t j,_,e,rfl⟩
      exact ⟨.inl b,(h.eq (ha b) e).mpr rfl,rfl⟩
  choose k hk hk' using ex'
  let ψ : L[[B]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (φ.relabel k)
  have E : ψ.Realize c ↔ ψ.Realize d := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L B),
        ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L B), hd]
  have F : (φ.relabel k).Realize (Sum.elim a c) ↔
      (φ.relabel k).Realize (Sum.elim (Subtype.val : B → N) d) :=
    (variablesToNames (L := L) c default (φ.relabel k)).symm.trans
      (E.trans (variablesToNames (L := L) d default (φ.relabel k)))
  rw [Formula.realize_relabel, Formula.realize_relabel, show Sum.elim a c ∘ k = s from funext hk,
      show Sum.elim (Subtype.val : B → N) d ∘ k = t from funext hk'] at F
  exact F

lemma Below.image {α : Type w} {β : Type z} {A : Set α} (h : Below κ A) (f : α → β) :
    Below κ ↥(f '' A) :=
  h.surj (f := fun p : A => (⟨f p,p.val,p.property,rfl⟩ : f '' A))
    (by rintro ⟨_,p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩)

lemma Good.back (h : Good L R) (hM : IsSaturated L M κ) (hr : Below κ R) (y : N) :
    ∃ x : M, Good L (insert (x,y) R) := by
  have e : Prod.swap ⁻¹' R = Prod.swap '' R := by
    ext p
    exact ⟨fun hp => ⟨p.swap,hp,rfl⟩, by rintro ⟨q,hq,rfl⟩; exact hq⟩
  obtain ⟨x,hx⟩ := h.flip.add hM (by rw [e]; exact hr.image _) y
  refine ⟨x, fun {_} a b hab => hx.flip a b ?_⟩
  intro j
  rcases mem_insert_iff.mp (hab j) with hj|hj
  · rw [hj]; exact mem_insert _ _
  · exact mem_insert_of_mem _ hj

def graph {A : Set M} (f : A → N) := range fun a : A => (a.val, f a)

lemma graph_good {A : Set M} {f : A → N} (h : IsPartialElementary L A f) :
    Good L (graph f) := by
  intro n a b hab φ
  choose s hs using hab
  rw [← show (fun j => (s j).val) = a from funext fun j => congrArg Prod.fst (hs j),
      ← show f ∘ s = b from funext fun j => congrArg Prod.snd (hs j)]
  exact h n s φ

lemma Below.rng {α : Type w} {β : Type z} (h : Below κ α) (f : α → β) :
    Below κ (range f) := h.surj (f := rangeFactorization f) rangeFactorization_surjective

lemma restrict {A : Set M} {f : A → N} {x : M} {y : N}
    (h : Good L (insert (x,y) (graph f))) :
    ∃ g : ↥(insert x A) → N, IsPartialElementary L (insert x A) g ∧
      (∀ a : A, g ⟨a, Set.mem_insert_of_mem x a.property⟩ = f a) ∧ g ⟨x, Set.mem_insert x A⟩ = y := by
  have ex : ∀ a : ↥(insert x A), ∃ b, (a.val,b) ∈ insert (x,y) (graph f) := by
    rintro ⟨a,ha⟩
    rcases mem_insert_iff.mp ha with rfl|ha
    · exact ⟨y,mem_insert _ _⟩
    · exact ⟨f ⟨a,ha⟩,mem_insert_of_mem _ ⟨⟨a,ha⟩,rfl⟩⟩
  choose g hg using ex
  exact ⟨g, fun _ a => h _ _ (fun j => hg (a j)), fun a =>
    (h.eq (hg _) (mem_insert_of_mem _ (show (a.val,f a) ∈ graph f from ⟨a,rfl⟩))).mp rfl,
    (h.eq (hg _) (mem_insert _ _)).mp rfl⟩

end BF
open BF

theorem IsPartialElementary.forth {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hN : IsSaturated L N κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary L A f)
    (hA : lift.{t} (#A) < lift.{w} κ) (x : M) :
    ∃ g : ↥(insert x A) → N, IsPartialElementary L (insert x A) g ∧
      ∀ a : A, g ⟨a, Set.mem_insert_of_mem x a.property⟩ = f a := by
  obtain ⟨_,h⟩ := (graph_good hf).add hN (Below.rng hA _) x
  obtain ⟨g,hg,e,_⟩ := restrict h
  exact ⟨g,hg,e⟩

theorem IsPartialElementary.back {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hM : IsSaturated L M κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary L A f)
    (hA : lift.{t} (#A) < lift.{w} κ) (y : N) :
    ∃ (x : M) (g : ↥(insert x A) → N), IsPartialElementary L (insert x A) g ∧
      (∀ a : A, g ⟨a, Set.mem_insert_of_mem x a.property⟩ = f a) ∧ g ⟨x, Set.mem_insert x A⟩ = y := by
  obtain ⟨x,h⟩ := (graph_good hf).back hM (Below.rng hA _) y
  exact ⟨x,restrict h⟩

namespace BF
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
  {R S : Set (M × N)}

lemma Good.many (hN : IsSaturated L N κ) {n : ℕ} (a : Fin n → M)
    (h : Good L R) (hr : Below κ R) :
    ∃ (S : Set (M × N)) (b : Fin n → N), Good L S ∧ R ⊆ S ∧ ∀ j, (a j,b j) ∈ S := by
  induction n generalizing R with
  | zero => exact ⟨R,Fin.elim0,h,Subset.rfl,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := h.add hN hr (a 0)
    obtain ⟨S,b,hS,hs,hb⟩ := ih (fun i => a i.succ) hy (hr.ins hN.1 _)
    refine ⟨S,Fin.cons y b,hS,(subset_insert _ _).trans hs,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using hs (mem_insert (a 0,y) R)
    | succ i => simpa using hb i

lemma named {A : Set N} [L[[A]].Structure M] [(L.lhomWithConstants A).IsExpansionOn M]
    [M ⊨ namedTheory L A] :
    Good L (range fun a : A => ((L.con a : M),a.val)) := by
  intro n a b hab φ
  choose s hs using hab
  let ψ := Formula.equivSentence (φ.relabel s)
  have e := ((completeTheory.isComplete L[[A]] N).realize_sentence_iff ψ M).trans
    ((completeTheory.isComplete L[[A]] N).realize_sentence_iff ψ N).symm
  unfold ψ at e
  rw [Formula.realize_equivSentence, Formula.realize_equivSentence,
      Formula.realize_relabel, Formula.realize_relabel] at e
  rwa [show (fun i : A => (L.con i : M)) ∘ s = a from funext fun j => congrArg Prod.fst (hs j),
    show (fun i : A => (L.con i : N)) ∘ s = b from funext fun j => congrArg Prod.snd (hs j)] at e

lemma matchType {A : Set N} [L[[A]].Structure M] [(L.lhomWithConstants A).IsExpansionOn M]
    [M ⊨ namedTheory L A] (hN : IsSaturated L N κ) (hA : Below κ A)
    {n : ℕ} (a : Fin n → M) :
    ∃ b : Fin n → N, (namedTheory L A).typeOf b = (namedTheory L A).typeOf a := by
  obtain ⟨S,b,hS,hs,hb⟩ := Good.many hN a (named (A := A)) (hA.rng _)
  refine ⟨b, SetLike.ext fun φ => ?_⟩
  obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective φ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  apply Iff.symm
  refine (namesToVariables (L := L) a default ψ).symm.trans (Iff.trans ?_
    (namesToVariables (L := L) b default ψ))
  apply hS.all
  rintro (i|i)
  · exact hs ⟨i,rfl⟩
  · exact hb i
end BF

theorem IsSaturated.realizeTuple {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {κ : Cardinal.{t}} (hM : IsSaturated L M κ)
    (A : Set M) (hA : lift.{t} (#A) < lift.{w} κ)
    (n : ℕ) (p : TypesOver L A n) :
    ∃ a : Fin n → M, (namedTheory L A).typeOf a = p := by
  obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let := (L.lhomWithConstants A).reduct P
  exact matchType hM hA a

namespace BF
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
  {R S : Set (M × N)}

lemma Below.union (hk : ℵ₀ ≤ κ) (h : Below κ R) (g : Below κ S) : Below κ ↥(R ∪ S) := by
  apply (lift_le.mpr (mk_union_le _ _)).trans_lt
  rw [lift_add]
  exact add_lt_of_lt (by simpa using lift_le.{max w z}.mpr hk) h g

variable {I : Type i} [LinearOrder I]

/-- Every finite test in the union is covered by one stage, by taking an upper
bound among the indices of its finitely many pairs. -/
lemma Good.limit (h : Good L R) (p : I → M × N) (D : Set I)
    (hs : ∀ j ∈ D, Good L (insert (p j) (R ∪ p '' Iio j))) :
    Good L (R ∪ p '' D) := by
  rcases D.eq_empty_or_nonempty with e|e
  · simpa [e] using h
  intro n a b hab φ
  have : Nonempty D := e.to_subtype
  have ex : ∀ j, ∃ k : D, (a j,b j) ∈ R ∨ (a j,b j) = p k := by
    intro j
    rcases hab j with hj|⟨k,hk,hj⟩
    · exact ⟨Classical.arbitrary _,.inl hj⟩
    · exact ⟨⟨k,hk⟩,.inr hj.symm⟩
  choose k hk using ex
  obtain ⟨m,hm⟩ := (directed_id : Directed (· ≤ ·) (id : D → D)).finite_le k
  apply hs m m.property a b _ φ
  intro j
  rcases hk j with hj|hj
  · exact mem_insert_of_mem _ (.inl hj)
  · rw [hj]
    rcases (show (k j).val ≤ m.val from hm j).eq_or_lt with he|he
    · rw [he]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (.inr ⟨_,he,rfl⟩)

def Covers (s : M ⊕ N) (p : M × N) : Prop :=
  Sum.elim (fun x => p.1 = x) (fun y => p.2 = y) s

/-- Schedule both kinds of requests in a single well-order. Each step contributes
just one pair, so even at singular κ the earlier graph is small by the bound
on the initial segment. The recursive choice is arbitrary on inconsistent histories. -/
lemma run [WellFoundedLT I] (e : I ≃ M ⊕ N) (hi : ∀ i : I, Below κ ↥(Iio i))
    (hM : IsSaturated L M κ) (hN : IsSaturated L N κ) (h : Good L R) (hr : Below κ R) :
    ∃ S : Set (M × N), Good L S ∧ R ⊆ S ∧ (∀ x, ∃ y, (x,y) ∈ S) ∧ (∀ y, ∃ x, (x,y) ∈ S) := by
  classical
  have step : ∀ (i : I) (q : ∀ j : I, j < i → M × N), ∃ p : M × N,
      let T := R ∪ range (fun j : Iio i => q j j.property)
      Good L T → Good L (insert p T) ∧ Covers (e i) p := by
    intro i q
    let T := R ∪ range (fun j : Iio i => q j j.property)
    by_cases ht : Good L T
    · have bt : Below κ T := Below.union hM.1 hr ((hi i).rng _)
      cases he : e i with
      | inl x =>
        obtain ⟨y,hy⟩ := ht.add hN bt x
        exact ⟨(x,y),fun _ => ⟨hy,rfl⟩⟩
      | inr y =>
        obtain ⟨x,hx⟩ := ht.back hM bt y
        exact ⟨(x,y),fun _ => ⟨hx,rfl⟩⟩
    · exact ⟨Classical.arbitrary _,fun g => (ht g).elim⟩
  choose F hF using step
  let p := wellFounded_lt.fix (C := fun _ : I => M × N) F
  have hs : ∀ i, Good L (insert (p i) (R ∪ p '' Iio i)) ∧ Covers (e i) (p i) := by
    intro i
    refine wellFounded_lt.induction (C := fun j => Good L (insert (p j) (R ∪ p '' Iio j)) ∧ Covers (e j) (p j)) i ?_
    intro i ih
    have g := h.limit p (Iio i) (fun j hj => (ih j hj).1)
    have a := hF i (fun j _ => p j)
    dsimp only at a
    rw [show range (fun j : Iio i => p j) = p '' Iio i from
      Set.image_eq_range p (Iio i) |>.symm,
      ← show p i = F i (fun j _ => p j) from wellFounded_lt.fix_eq F i] at a
    exact a g
  refine ⟨R ∪ p '' univ,h.limit p univ (fun j _ => (hs j).1),subset_union_left,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := e.surjective (.inl x)
    have a := (hs i).2
    rw [hi] at a
    exact ⟨(p i).2,.inr ⟨i,mem_univ _,Prod.ext a rfl⟩⟩
  · intro y
    obtain ⟨i,hi⟩ := e.surjective (.inr y)
    have a := (hs i).2
    rw [hi] at a
    exact ⟨(p i).1,.inr ⟨i,mem_univ _,Prod.ext rfl a⟩⟩

/-- The disjoint union has size κ, so its elements can be scheduled in initial ordinal order. -/
lemma enumeration (hk : ℵ₀ ≤ κ)
    (m : lift.{t} (#M) = lift.{w} κ) (n : lift.{t} (#N) = lift.{z} κ) :
    Nonempty (κ.ord.ToType ≃ M ⊕ N) := by
  apply lift_mk_eq.{t,max w z,0}.mp
  rw [mk_toType,card_ord,mk_sum,lift_add,lift_lift,lift_lift]
  have a := congrArg (lift.{z}) m
  have b := congrArg (lift.{w}) n
  simp only [lift_lift] at a b
  rw [a,b,add_eq_self (by simpa using lift_le.{max w z}.mpr hk)]
end BF

theorem IsPartialElementary.extendEquiv {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hM : IsSaturated L M κ) (hN : IsSaturated L N κ)
    (m : lift.{t} (#M) = lift.{w} κ) (n : lift.{t} (#N) = lift.{z} κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary L A f)
    (hA : lift.{t} (#A) < lift.{w} κ) :
    ∃ e : M ≃[L] N, ∀ a : A, e a = f a := by
  obtain ⟨e⟩ := enumeration hM.1 m n
  have hi : ∀ i : κ.ord.ToType, Below κ ↥(Iio i) := by
    intro i
    unfold Below
    rw [lift_lt]
    simpa using mk_Iio_lt i (by simp)
  obtain ⟨S,hS,hg,hx,hy⟩ := BF.run e hi hM hN (graph_good hf) (Below.rng hA _)
  choose g h using hx
  let E : M ↪ₑ[L] N := ⟨g,fun {_} φ a => (hS a (g ∘ a) (fun i => h _) φ).symm⟩
  have bij : Function.Bijective g := by
    refine ⟨E.injective,fun y => ?_⟩
    obtain ⟨x,hxy⟩ := hy y
    exact ⟨x,(hS.eq (h x) hxy).mp rfl⟩
  let iso : M ≃[L] N := ⟨_root_.Equiv.ofBijective g bij,
    fun {_} => E.toEmbedding.map_fun,fun {_} => E.toEmbedding.map_rel⟩
  exact ⟨iso,fun a => (hS.eq (h a) (hg (show (a.val,f a) ∈ graph f from ⟨a,rfl⟩))).mp rfl⟩

end JointFoundations.FND03
