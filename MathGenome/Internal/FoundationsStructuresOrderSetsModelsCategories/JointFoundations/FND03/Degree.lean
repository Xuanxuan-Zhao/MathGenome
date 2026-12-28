import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankTree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Degree
import Mathlib.Order.Disjointed
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Order.Interval.Finset.Fin

open FirstOrder Set
universe u v w z
namespace JointFoundations.FND03

private theorem infiniteBelow {B : Type w} [BooleanAlgebra B] {x : B}
    (h : (Iic x).Infinite) : ∃ y < x, (Iic y).Infinite := by
  classical
  by_contra! hf
  obtain ⟨y, hy, hn⟩ := h.exists_notMem_finset ({⊥, x} : Finset B)
  simp at hn
  have lt : y < x := lt_of_le_of_ne hy hn.2
  apply h
  apply (((hf y lt).prod (hf _ (sdiff_lt lt.le hn.1))).image
    (fun p : B × B => p.1 ⊔ p.2)).subset
  intro a ha
  exact ⟨(a ⊓ y, a \ y), ⟨inf_le_right, sdiff_le_sdiff_right ha⟩, sup_inf_sdiff a y⟩

theorem infiniteBooleanDisjoint (B : Type w) [BooleanAlgebra B] [Infinite B] :
    ∃ f : ℕ → B, (∀ i, f i ≠ ⊥) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) := by
  classical
  let S := {x : B // (Iic x).Infinite}
  have step (x : S) : ∃ y : S, y.val < x.val := by
    obtain ⟨y, lt, h⟩ := infiniteBelow x.property
    exact ⟨⟨y, h⟩, lt⟩
  choose g hg using step
  let a : ℕ → S := Nat.rec ⟨⊤, by simpa using (infinite_univ (α := B))⟩ (fun _ s => g s)
  let b (i : ℕ) := (a i).val
  have dec : StrictAnti b := strictAnti_nat_of_succ_lt fun i => hg (a i)
  refine ⟨fun i => b i \ b (i+1), fun i => ?_, ?_⟩
  · exact mt sdiff_eq_bot_iff.mp (dec (Nat.lt_succ_self i)).not_ge
  · have aux {i j : ℕ} (h : i < j) : Disjoint (b i \ b (i+1)) (b j \ b (j+1)) :=
      disjoint_sdiff_self_left.mono_right (sdiff_le.trans (dec.antitone h))
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim aux (fun h => (aux h).symm)

theorem disjointRepresentatives {A : Type w} {B : Type z} [BooleanAlgebra A] [BooleanAlgebra B]
    {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (q : BoundedLatticeHom A B) (f : ι → A)
    (h : Pairwise (fun i j => Disjoint (q (f i)) (q (f j)))) :
    ∃ g : ι → A, (∀ i, g i ≤ f i ∧ q (g i) = q (f i)) ∧
      Pairwise (fun i j => Disjoint (g i) (g j)) := by
  refine ⟨disjointed f, fun i => ⟨disjointed_le f i, ?_⟩, disjoint_disjointed f⟩
  rw [disjointed_apply, map_sdiff', map_finset_sup]
  exact disjointed_eq_self (f := q ∘ f) (fun j hj => h hj.ne)

/-- Realize an ideal as the kernel via the associated Boolean ring. -/
private theorem booleanQuotient {A : Type w} [BooleanAlgebra A] (P : A → Prop)
    (zero : P ⊥) (down : ∀ {a b}, a ≤ b → P b → P a)
    (join : ∀ {a b}, P a → P b → P (a ⊔ b)) :
    ∃ (B : Type w) (_ : BooleanAlgebra B) (q : BoundedLatticeHom A B),
      Function.Surjective q ∧ ∀ a, q a = ⊥ ↔ P a := by
  let I : Ideal (AsBoolRing A) :=
    { carrier := {a | P (ofBoolRing a)}
      zero_mem' := zero
      add_mem' := fun {a b} ha hb => down (symmDiff_le_sup (a := ofBoolRing a)
        (b := ofBoolRing b)) (join ha hb)
      smul_mem' := fun r a ha => down (inf_le_right (a := ofBoolRing r)) ha }
  let _ : BooleanRing (AsBoolRing A ⧸ I) :=
    { (inferInstance : CommRing (AsBoolRing A ⧸ I)) with
      isIdempotentElem := by
        intro x
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact show Ideal.Quotient.mk I a * Ideal.Quotient.mk I a = _ by
          rw [← map_mul, BooleanRing.mul_self] }
  let e := (OrderIso.asBoolAlgAsBoolRing A).symm
  let q := (Ideal.Quotient.mk I).asBoolAlg.comp (e : BoundedLatticeHom A (AsBoolAlg (AsBoolRing A)))
  refine ⟨_, inferInstance, q, ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ofBoolAlg b)
    exact ⟨ofBoolRing a, congrArg toBoolAlg ha⟩
  · intro a
    exact Ideal.Quotient.eq_zero_iff_mem (I := I) (a := toBoolRing a)

private theorem atomBound {B : Type w} [BooleanAlgebra B] [Finite B]
    {k : ℕ} (f : Fin k → B) (h : ∀ i, f i ≠ ⊥)
    (p : Pairwise (fun i j => Disjoint (f i) (f j))) :
    k ≤ Nat.card {b : B // IsAtom b} := by
  choose a ha le using fun i => (eq_bot_or_exists_atom_le (f i)).resolve_left (h i)
  suffices Function.Injective (fun i => (⟨a i, ha i⟩ : {b : B // IsAtom b})) by
    simpa using Nat.card_le_card_of_injective _ this
  intro i j eq
  have e : a i = a j := congrArg Subtype.val eq
  by_contra ne
  exact (ha i).1 (le_bot_iff.mp ((p ne) (le i) (e.symm ▸ le j)))

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    {X : Set (Fin n → M)} {α : Ordinal.{w}}

private theorem liftFamily {B : Type w} [BooleanAlgebra B]
    (r : HasMorleyRank L X α)
    (q : BoundedLatticeHom (L.DefinableSet (univ : Set M) (Fin n)) B)
    (sur : ∀ b, ∃ Y : L.DefinableSet (univ : Set M) (Fin n),
      (Y : Set (Fin n → M)) ⊆ X ∧ q Y = b)
    (ker : ∀ Y, q Y = ⊥ ↔ ¬ morleyRankGE L ((Y : Set (Fin n → M)) ∩ X) α)
    {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (f : ι → B) (h : ∀ i, f i ≠ ⊥)
    (p : Pairwise (fun i j => Disjoint (f i) (f j))) :
    ∃ D : ι → Set (Fin n → M),
      (∀ i, D i ⊆ X ∧ (univ : Set M).Definable L (D i) ∧ HasMorleyRank L (D i) α) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
  choose a sub eq using fun i => sur (f i)
  obtain ⟨g, hg, pg⟩ := disjointRepresentatives q a (by simpa only [eq] using
    (show Pairwise (fun i j => Disjoint (f i) (f j)) from p))
  refine ⟨fun i => (g i).val, fun i => ?_, fun i j ne => ?_⟩
  · have s : (g i).val ⊆ X := Set.Subset.trans (hg i).1 (sub i)
    refine ⟨s, (g i).property, ?_, fun t => r.2 (morleyRankGE_mono s t)⟩
    by_contra t
    apply h i
    rw [← eq i, ← (hg i).2, ker]
    exact fun u => t (morleyRankGE_mono inter_subset_left u)
  · exact disjoint_iff.mpr (congrArg Subtype.val (pg ne).eq_bot)

private theorem emptySmall : ¬ morleyRankGE (M := M) (n := n) L ∅ α :=
  fun t => not_nonempty_empty ((morleyRankGE_zero ..).1 (morleyRankGE_anti bot_le t))

theorem morleyDegreeQuotient
    (dx : (univ : Set M).Definable L X) (r : HasMorleyRank L X α) :
    ∃ (B : Type w) (_ : BooleanAlgebra B)
      (q : BoundedLatticeHom (L.DefinableSet (univ : Set M) (Fin n)) B),
      (∀ b, ∃ Y : L.DefinableSet (univ : Set M) (Fin n), (Y : Set (Fin n → M)) ⊆ X ∧ q Y = b) ∧
      (∀ Y, q Y = ⊥ ↔ ¬ morleyRankGE L ((Y : Set (Fin n → M)) ∩ X) α) ∧
      Finite B ∧ 0 < Nat.card {b : B // IsAtom b} ∧
      HasMorleyDegree L X α (Nat.card {b : B // IsAtom b}) := by
  let A := L.DefinableSet (univ : Set M) (Fin n)
  let x : A := ⟨X, dx⟩
  let P := fun Y : A => ¬ morleyRankGE L ((Y : Set (Fin n → M)) ∩ X) α
  have zero : P ⊥ := fun t => emptySmall (morleyRankGE_mono inter_subset_left t)
  have down {a b : A} (h : a ≤ b) (hb : P b) : P a :=
    fun t => hb (morleyRankGE_mono (inter_subset_inter h (Subset.refl X)) t)
  have join {a b : A} (ha : P a) (hb : P b) : P (a ⊔ b) := by
    change ¬ morleyRankGE L ((a.val ∪ b.val) ∩ X) α
    rw [union_inter_distrib_right, morleyRankGE_union (a.property.inter dx) (b.property.inter dx)]
    exact fun h => h.elim ha hb
  obtain ⟨B, inst, q, onto, ker⟩ := booleanQuotient P zero down join
  have top : q x = ⊤ := by
    have c : q xᶜ = ⊥ := by
      rw [ker]
      change ¬ morleyRankGE L (Xᶜ ∩ X) α
      rw [compl_inter_self]
      exact emptySmall
    rwa [map_compl', compl_eq_bot] at c
  have sur (b : B) : ∃ Y : A, (Y : Set (Fin n → M)) ⊆ X ∧ q Y = b := by
    obtain ⟨y, rfl⟩ := onto b
    exact ⟨y ⊓ x, inter_subset_right, by rw [map_inf, top, inf_top_eq]⟩
  have fin : Finite B := by
    by_contra h
    let _ : Infinite B := ⟨h⟩
    obtain ⟨f, hf, p⟩ := infiniteBooleanDisjoint B
    obtain ⟨D, d, pair⟩ := liftFamily r q sur ker f hf p
    exact r.2 ((morleyRankGE_add_one ..).2 ⟨D,
      fun i => ⟨(d i).1, (d i).2.1, (d i).2.2.1⟩, pair⟩)
  have nz : q x ≠ ⊥ := by
    rw [ne_eq, ker]
    change ¬¬ morleyRankGE L (X ∩ X) α
    rw [inter_self]
    exact not_not.mpr r.1
  have nt : Nontrivial B := ⟨q x, ⊥, nz⟩
  obtain ⟨a, ha⟩ := IsAtomic.exists_atom (α := B)
  have ne : Nonempty {b : B // IsAtom b} := ⟨⟨a, ha⟩⟩
  refine ⟨B, inst, q, sur, ker, fin, Nat.card_pos, r, ?_, ?_⟩
  · let e := (Finite.equivFin {b : B // IsAtom b}).symm
    exact liftFamily r q sur ker (fun i => (e i).val) (fun i => (e i).property.1)
      (fun i j hij => (e i).property.disjoint_of_ne (e j).property
        (fun eq => hij (e.injective (Subtype.ext eq))))
  · rintro k ⟨D, d, p⟩
    let f : Fin k → A := fun i => ⟨D i, (d i).2.1⟩
    apply atomBound (fun i => q (f i))
    · intro i
      rw [ne_eq, ker]
      change ¬¬ morleyRankGE L (D i ∩ X) α
      rw [inter_eq_self_of_subset_left (d i).1]
      exact not_not.mpr (d i).2.2.1
    · intro i j hij
      apply Disjoint.map
      exact disjoint_iff.mpr (Subtype.ext (p hij).eq_bot)

end JointFoundations.FND03
