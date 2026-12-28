import Mathlib.Order.Filter.Ultrafilter.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AclLaws
import Mathlib.ModelTheory.Ultraproducts
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Filter
open private boundedFiber boundedFiber_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AclLaws
universe u v w
namespace JointFoundations.FND03
noncomputable section
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {n k : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M}

private def Covered (m : ℕ) (s : Set M) := ∃ t : Fin m → M, s ⊆ Set.range t

omit [Nonempty M] in
private theorem Covered.fin {m : ℕ} {s : Set M} (h : Covered m s) : s.Finite := by
  obtain ⟨t,ht⟩ := h
  exact (Set.finite_range t).subset ht

omit [Nonempty M] in
private theorem finiteCover {s : Set M} (h : s.Finite) : ∃ m, Covered m s := by
  classical
  let := h.fintype
  let e := Fintype.equivFin s
  exact ⟨_,fun i => (e.symm i).val,fun x hx => ⟨e ⟨x,hx⟩,by simp⟩⟩

private theorem Covered.increase {s : Set M} {m r : ℕ} (h : Covered m s) (le : m ≤ r) :
    Covered r s := by
  classical
  obtain ⟨t,ht⟩ := h
  refine ⟨fun i => if hi : i.val < m then t ⟨i.val,hi⟩ else Classical.arbitrary M, ?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := ht hx
  exact ⟨i.castLE le,by simp⟩

section
variable {α : Type} [Fintype α]

private def pack (p : L.Formula (Option α)) : TupleFormula L (Fintype.card α + 1) :=
  Formula.relabel (fun i => i.elim 0 (fun j => ((Fintype.equivFin α) j).succ)) p

omit [Nonempty M] in
private theorem pack_spec (p : L.Formula (Option α)) (a : α → M) :
    unarySolutions (pack p) (a ∘ (Fintype.equivFin α).symm) =
      {x | p.Realize (fun i => i.elim x a)} := by
  ext x
  change (pack p).Realize _ ↔ p.Realize _
  rw [pack, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp

private def bound (p : L.Formula (Option α)) (m : ℕ) : L.Formula α :=
  boundedFiber (pack p) (Fintype.equivFin α).symm m

omit [Nonempty M] in
private theorem bound_spec (p : L.Formula (Option α)) (m : ℕ) (a : α → M) :
    (bound p m).Realize a ↔ Covered m {x | p.Realize (fun i => i.elim x a)} := by
  rw [bound, boundedFiber_iff, pack_spec]
  rfl
end

private def cut (δ : TupleFormula L (n+1)) (ψ : TupleFormula L (k+1)) (neg : Bool) :
    L.Formula (Option (Fin n ⊕ Fin k)) :=
  let q := Formula.relabel (Fin.cons none (some ∘ Sum.inr)) ψ
  Formula.relabel (Fin.cons none (some ∘ Sum.inl)) δ ⊓ (if neg then q.not else q)

private def side (D S : Set M) (neg : Bool) := if neg then D \ S else D ∩ S

omit [Nonempty M] in
private theorem cut_spec (ψ : TupleFormula L (k+1)) (d : Fin k → M) (neg : Bool) (m : ℕ) :
    (bound (cut δ ψ neg) m).Realize (Sum.elim c d) ↔
      Covered m (side (unarySolutions δ c) (unarySolutions ψ d) neg) := by
  rw [bound_spec]
  cases neg <;> simp [cut,side,Formula.realize_relabel,Fin.comp_cons] <;> rfl

/-- Compactness via a nonprincipal ultrapower of the given structure. -/
private theorem uniformCut (h : StronglyMinimal δ c) (ψ : TupleFormula L (k+1)) :
    ∃ m, ∀ d : Fin k → M, ∃ b, Covered m (side (unarySolutions δ c) (unarySolutions ψ d) b) := by
  classical
  by_contra! bad
  choose d hd using bad
  let U := hyperfilter ℕ
  let N := (U : Filter ℕ).Product (fun _ => M)
  let e : M ↪ₑ[L] N := {
    toFun := fun x => ((fun _ : ℕ => x) : N)
    map_formula' := by
      intro r φ a
      exact (Ultraproduct.realize_formula_cast (M := fun _ => M) (u := U) φ
        (fun i _ => a i)).trans eventually_const }
  let t : Fin k → N := fun i => ((fun j => d j i) : N)
  have small : ∃ b, (side (unarySolutions δ (e ∘ c)) (unarySolutions ψ t) b).Finite :=
    (h.inExtension e ψ t).elim (fun hf => ⟨false,hf⟩) (fun hf => ⟨true,hf⟩)
  obtain ⟨b,hb⟩ := small
  obtain ⟨m,hm⟩ := finiteCover hb
  let f := bound (cut δ ψ b) m
  let x : Fin n ⊕ Fin k → ℕ → M := fun i j => Sum.elim c (d j) i
  have eq : (fun i => (x i : N)) = Sum.elim (e ∘ c) t := by
    funext i
    cases i <;> rfl
  have hf := Ultraproduct.realize_formula_cast (M := fun _ => M) (u := U) f x
  rw [eq] at hf
  have he := hf.mp ((cut_spec ψ t b m).mpr hm)
  have hl : ∀ᶠ j in (U : Filter ℕ), m ≤ j :=
    (eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨j,hj,hj'⟩ := (he.and hl).exists
  exact hd j b (((cut_spec (δ := δ) (c := c) ψ (d j) b m).mp hj).increase hj')

theorem uniformFiniteSides (h : StronglyMinimal δ c) (ψ : TupleFormula L (k+1)) :
    ∃ m : ℕ, ∀ d : Fin k → M,
    let D := unarySolutions δ c
    let S := unarySolutions ψ d
    ((D ∩ S).Finite → ∃ t : Fin m → M, D ∩ S ⊆ Set.range t) ∧
    ((D \ S).Finite → ∃ t : Fin m → M, D \ S ⊆ Set.range t) := by
  obtain ⟨m,hm⟩ := uniformCut h ψ
  refine ⟨m,fun d => ?_⟩
  have absurdBoth (hf : (unarySolutions δ c ∩ unarySolutions ψ d).Finite)
      (hg : (unarySolutions δ c \ unarySolutions ψ d).Finite) : False :=
    h.1 ((hf.union hg).subset fun x hx => (Classical.em (x ∈ unarySolutions ψ d)).imp
      (fun hy => ⟨hx,hy⟩) (fun hy => ⟨hx,hy⟩))
  obtain ⟨b,hb⟩ := hm d
  cases b
  · exact ⟨fun _ => hb,fun hg => (absurdBoth hb.fin hg).elim⟩
  · exact ⟨fun hf => (absurdBoth hf hb.fin).elim,fun _ => hb⟩

theorem definableCofinite (h : StronglyMinimal δ c) (ψ : TupleFormula L (k+1)) :
    ∃ χ : L.Formula (Fin n ⊕ Fin k), ∀ d : Fin k → M,
      χ.Realize (Sum.elim c d) ↔ (unarySolutions δ c \ unarySolutions ψ d).Finite := by
  obtain ⟨m,hm⟩ := uniformFiniteSides h ψ
  refine ⟨bound (cut δ ψ true) m,fun d => ?_⟩
  rw [cut_spec]
  exact ⟨fun h => h.fin,(hm d).2⟩

omit [Nonempty M] in
private theorem finiteRows {D : Set M} (hD : D.Infinite) (R : M → Set M) (m : ℕ)
    (cols : ∀ y, Covered m {x | y ∈ R x}) :
    {x | (D \ R x).Finite}.Finite := by
  classical
  by_contra inf
  let e := Set.Infinite.natEmbedding _ inf
  let f : Fin (m+1) → M := fun i => (e i.val).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have hu : (⋃ i, D \ R (f i)).Finite := Set.finite_iUnion fun i => (e i.val).property
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (fun hs => hD (hu.subset hs))
  obtain ⟨t,ht⟩ := cols y
  have ex (i) : ∃ j, t j = f i := ht (show y ∈ R (f i) from
    by_contra fun h => hn (Set.mem_iUnion.mpr ⟨i,hy,h⟩))
  choose g hg using ex
  have inj : Function.Injective g := fun i j h => hf ((hg i).symm.trans
    ((congrArg t h).trans (hg j)))
  simpa using Fintype.card_le_of_injective g inj

section
variable {α : Type} [Fintype α]

private theorem algebraicPack {A : Set M} (p : L.Formula (Option α)) (a : α → M)
    (ha : ∀ i, a i ∈ A) {x : M} (hx : p.Realize (fun i => i.elim x a))
    (hf : {z | p.Realize (fun i => i.elim z a)}.Finite) : x ∈ acl L A := by
  refine ⟨_, pack p, a ∘ (Fintype.equivFin α).symm,
    Set.range_subset_iff.mpr (fun i => ha _),?_⟩
  rw [pack_spec]
  exact ⟨hx,hf⟩

private theorem exchangeFamily (h : StronglyMinimal δ c) {A : Set M}
    (s : α → M) (hs : ∀ i, s i ∈ A) (j : Fin n → α) (hj : s ∘ j = c)
    (q : L.Formula (Option (Option α))) (m : ℕ)
    (R : M → Set M)
    (spec : ∀ x y, q.Realize (fun i => i.elim y (fun l => l.elim x s)) ↔ y ∈ R x)
    (cols : ∀ y, Covered m {x | y ∈ R x}) {a b : M}
    (hb : b ∈ unarySolutions δ c) (hab : b ∈ R a) (ha : a ∉ acl L A) :
    b ∈ acl L (insert a A) := by
  classical
  let u (x : M) : Option α → M := fun i => i.elim x s
  let E := (Fintype.equivFin (Option α)).symm
  have row (x) : unarySolutions (pack q) (u x ∘ E) = R x := by
    rw [pack_spec]
    exact Set.ext (spec x)
  obtain ⟨χ,hχ⟩ := definableCofinite h (pack q)
  let p := Formula.relabel (Sum.elim (some ∘ j) E) χ
  have hp (x) : p.Realize (u x) ↔ (unarySolutions δ c \ R x).Finite := by
    unfold p
    rw [Formula.realize_relabel, Sum.comp_elim,
      show u x ∘ (some ∘ j) = c from hj,hχ,row]
  rcases h.inExtension (ElementaryEmbedding.refl L M) (pack q) (u a ∘ E) with hf|hf
  · change (unarySolutions δ c ∩ unarySolutions (pack q) (u a ∘ E)).Finite at hf
    rw [row] at hf
    let r := Formula.relabel (Fin.cons none (some ∘ some ∘ j)) δ ⊓ q
    have hr (y) : r.Realize (fun i => i.elim y (u a)) ↔
        y ∈ unarySolutions δ c ∩ R a := by
      rw [Formula.realize_inf, Formula.realize_relabel, Fin.comp_cons]
      rw [show (fun i : Option (Option α) => i.elim y (u a)) ∘ (some ∘ some ∘ j) = c from hj]
      exact and_congr Iff.rfl (spec a y)
    refine algebraicPack r (u a) ?_ ((hr b).mpr ⟨hb,hab⟩) (hf.subset fun y hy => (hr y).mp hy)
    rintro (_|i)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs i)
  · change (unarySolutions δ c \ unarySolutions (pack q) (u a ∘ E)).Finite at hf
    rw [row] at hf
    exact (ha (algebraicPack p s hs ((hp a).mpr hf)
      ((finiteRows h.1 R m cols).subset fun x hx => (hp x).mp hx))).elim
end

/-- Replace all occurrences of b by a variable and require the original
finite bound on each column. The remaining indices only name elements of A. -/
theorem StronglyMinimal.exchange (h : StronglyMinimal δ c) {A : Set M}
    (hc : Set.range c ⊆ A) {a b : M} (hb : b ∈ unarySolutions δ c)
    (hab : a ∈ acl L (insert b A)) (ha : a ∉ acl L A) : b ∈ acl L (insert a A) := by
  classical
  obtain ⟨r,φ,d,hd,hx,hfin⟩ := hab
  obtain ⟨m,hm⟩ := finiteCover hfin
  let α := Fin n ⊕ {i : Fin r // d i ≠ b}
  let s : α → M := Sum.elim c (fun i => d i.val)
  have hs : ∀ i, s i ∈ A := by
    rintro (i|i)
    · exact hc ⟨i,rfl⟩
    · exact (hd ⟨i.val,rfl⟩ : d i.val = b ∨ d i.val ∈ A).resolve_left i.property
  let g : Fin r → Option (Option α) := fun i =>
    if hi : d i = b then none else some (some (.inr ⟨i,hi⟩))
  let t (y : M) : Fin r → M := fun i => if d i = b then y else d i
  let q := Formula.relabel (Fin.cons (some none) g) φ ⊓ boundedFiber φ g m
  let R (x : M) := {y | x ∈ unarySolutions φ (t y) ∧ Covered m (unarySolutions φ (t y))}
  refine exchangeFamily h s hs Sum.inl rfl q m R ?_ ?_ hb ?_ ha
  · intro x y
    have he : (fun i : Option (Option α) => i.elim y (fun l => l.elim x s)) ∘ g = t y := by
      funext i
      by_cases hi : d i = b <;> simp [g,t,hi,s]
    rw [Formula.realize_inf,Formula.realize_relabel,Fin.comp_cons,boundedFiber_iff,he]
    rfl
  · intro y
    by_cases hy : Covered m (unarySolutions φ (t y))
    · obtain ⟨f,hf⟩ := hy
      exact ⟨f,fun _ h => hf h.1⟩
    · exact ⟨fun _ => b,fun _ h => (hy h.2).elim⟩
  · have ht : t b = d := by
      funext i
      by_cases hi : d i = b <;> simp [t,hi]
    simp only [R,Set.mem_ofPred_eq,ht]
    exact ⟨hx,hm⟩

theorem aclPregeometry (h : StronglyMinimal δ c) (C : Set M) (hc : Set.range c ⊆ C) :
    let D := unarySolutions δ c
    let cl := fun X : Set M => acl L (X ∪ C) ∩ D
    (∀ X, cl X ⊆ D) ∧ (∀ X, X ⊆ D → X ⊆ cl X) ∧ Monotone cl ∧
    (∀ X, cl (cl X) = cl X) ∧
    (∀ X x, x ∈ cl X ↔ ∃ Y : Set M, Y.Finite ∧ Y ⊆ X ∧ x ∈ cl Y) ∧
    (∀ X a b, b ∈ D → a ∈ cl (insert b X) → a ∉ cl X → b ∈ cl (insert a X)) := by
  intro D cl
  have ext (X : Set M) (hx : X ⊆ D) : X ⊆ cl X :=
    fun _ hy => ⟨subset_acl L _ (.inl hy),hx hy⟩
  have mono : Monotone cl := fun _ _ hxy _ hx =>
    ⟨acl_mono L (Set.union_subset_union hxy Set.Subset.rfl) hx.1,hx.2⟩
  refine ⟨fun _ => Set.inter_subset_right,ext,mono,?_,?_,?_⟩
  · intro X
    refine Set.Subset.antisymm ?_ (ext _ Set.inter_subset_right)
    have sub : cl X ∪ C ⊆ acl L (X ∪ C) :=
      Set.union_subset Set.inter_subset_left (fun _ hy => subset_acl L _ (.inr hy))
    have hh := acl_mono L sub
    rw [acl_idem] at hh
    exact fun _ hy => ⟨hh hy.1,hy.2⟩
  · intro X x
    constructor
    · rintro ⟨hx,hD⟩
      obtain ⟨B,hB,hs,hx'⟩ := (acl_finite_character L _ _).mp hx
      refine ⟨B ∩ X,hB.inter_of_left _,Set.inter_subset_right,acl_mono L ?_ hx',hD⟩
      intro y hy
      exact (hs hy).imp_left (fun h => ⟨hy,h⟩)
    · rintro ⟨Y,_,hs,hx⟩
      exact mono hs hx
  · rintro X a b hb ⟨hx,hD⟩ ha
    change a ∈ acl L (insert b X ∪ C) at hx
    rw [Set.insert_union] at hx
    refine ⟨?_,hb⟩
    rw [Set.insert_union]
    exact h.exchange (hc.trans Set.subset_union_right) hb hx (fun hy => ha ⟨hy,hD⟩)

end
end JointFoundations.FND03
