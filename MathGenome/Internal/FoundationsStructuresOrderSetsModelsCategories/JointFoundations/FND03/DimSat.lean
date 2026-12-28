import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SmallSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D03_01

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open Specs.JointFoundations.FND03
universe u v w r
namespace JointFoundations.FND03
namespace DimSat

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {T : L.Theory} {n : ℕ}

open private onLocus ontoLocus from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimClass

lemma satDim [M ⊨ T] (h : UnidimensionalHyp.{u,v,w} T) (hm : #M = ℵ₀)
    {δ : TupleFormula L (n+1)} {b : Fin n → M} (hd : StronglyMinimal δ b)
    (hs : IsSaturated L M (ℵ₀ : Cardinal.{0})) : HasDim δ b ℵ₀ := by
  obtain ⟨B,hB⟩ := (minimalGeometry hd _ Subset.rfl).2.1
  refine ⟨hd,Subset.rfl,B,hB,le_antisymm ((mk_set_le _).trans hm.le) ?_⟩
  by_contra! hf
  let A := B ∪ range b
  have fa : A.Finite := (Set.finite_coe_iff.mp (mk_lt_aleph0_iff.mp hf)).union (finite_range b)
  have sm : BF.Below (ℵ₀ : Cardinal.{0}) A := by
    simpa [BF.Below] using (mk_lt_aleph0_iff.mpr fa.to_subtype)
  have : Infinite M := aleph0_le_mk_iff.mp hm.ge
  obtain ⟨N,⟨e⟩,hn⟩ := upwardExact (M := M) (L := L) (ℵ₁ : Cardinal.{w})
    ((lift_le_aleph0.mpr h.2.1).trans (aleph0_le_lift.mpr aleph0_lt_aleph_one.le))
    (by simp [hm,aleph0_lt_aleph_one.le])
  have : Nonempty N := Nonempty.map e inferInstance
  have : N ⊨ T := (e.theory_model_iff T).mp inferInstance
  have inf : (unarySolutions δ (e ∘ b)).Infinite :=
    (hd.1.image e.injective.injOn).mono (image_subset_iff.mpr fun x hx =>
      (onLocus e δ b x).mpr hx)
  apply (show (ℵ₀ : Cardinal.{w}) < ℵ₁ from aleph0_lt_aleph_one).not_ge
  rw [← hn,← hm]
  refine mk_le_of_surjective (f := e) ?_
  apply ontoLocus h e inf (range_comp_subset_range _ _)
  intro y hy
  let f : A → N := fun x => e x.val
  have good : IsPartialElementary L A f := fun _ a φ =>
    (e.map_formula φ (fun j => (a j).val)).symm
  obtain ⟨x,hx⟩ := (BF.graph_good good).back hs (sm.rng _) y
  have test {k : ℕ} (p : TupleFormula L (k+1)) (a : Fin k → M) (ha : range a ⊆ A) :
      x ∈ unarySolutions p a ↔ y ∈ unarySolutions p (e ∘ a) := by
    apply hx (Fin.cons x a) (Fin.cons y (e ∘ a)) _ p
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ]
      exact mem_insert_of_mem _ ⟨⟨a j,ha ⟨j,rfl⟩⟩,rfl⟩
  obtain ⟨k,p,a,ha,hx',fin⟩ := (hB.2.2 ((test δ b subset_union_right).mpr hy)).1
  have yy := (test p a ha).mp hx'
  rw [← finiteSolutions_image L e p a fin] at yy
  exact image_subset_range _ _ yy

lemma satIso {N : Type w} [L.Structure N] [Nonempty N] (e : M ≃[L] N)
    (hs : IsSaturated L M (ℵ₀ : Cardinal.{0})) :
    IsSaturated L N (ℵ₀ : Cardinal.{0}) := by
  have st : SmallSat.Step e.toElementaryEmbedding := by
    intro A ha p
    obtain ⟨a,rfl⟩ := hs.2 A (by simpa using lt_aleph0_iff_set_finite.mpr ha) p
    refine ⟨e ∘ a,fun φ hp => ?_⟩
    rw [Theory.CompleteType.formula_mem_typeOf] at hp
    have hh := (namesToVariables (L := L) a default φ).mpr hp
    have g := (e.toElementaryEmbedding.map_formula (BoundedFormula.constantsVarsEquiv φ)
      (Sum.elim (fun x : A => x.val) a)).mpr hh
    rw [Sum.comp_elim] at g
    exact g
  refine ⟨le_rfl,fun A ha => SmallSat.realizeAt st A
    (lt_aleph0_iff_set_finite.mp (by simpa using ha)) (fun x _ => e.surjective x)⟩

lemma satAtomicCat [Countable L.Symbols] [M ⊨ T] (ht : CompleteWithInfiniteModel T)
    (hs : IsSaturated L M (ℵ₀ : Cardinal.{0})) (A : Set M) (ha : A.Finite)
    (atA : ∀ k (a : Fin k → M), IsIsolatedType (tupleTypeOver L A a)) :
    CategoricalIn T (ℵ₀ : Cardinal.{max u v}) := by
  apply (engelerRyllNardzewskiSvenonius T ht).1.mpr
  intro k
  apply (isolated_iff_finite_types T k).mpr
  have : Finite (TypesOver L A k) := by
    apply (isolated_iff_finite_types (namedTheory L A) k).mp
    intro p
    obtain ⟨a,rfl⟩ := hs.realizeTuple A (by simpa using lt_aleph0_iff_set_finite.mpr ha) k p
    exact atA k a
  have reps : ∀ p : TypeSpace T k, ∃ a : Fin k → M, T.typeOf a = p := by
    intro p
    obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
    obtain ⟨R,b,hR,_,hb⟩ := BF.Good.many hs a (SmallSat.emptyGood ht.1 P M)
      (by simp [BF.Below,aleph0_pos])
    refine ⟨b,SetLike.ext fun φ => ?_⟩
    rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
    exact (hR a b hb _).symm
  choose f hf using reps
  apply Finite.of_injective (fun p => (namedTheory L A).typeOf (f p))
  intro p q he
  dsimp only at he
  rw [← hf p,← hf q]
  apply SetLike.ext
  intro σ
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf]
  let ψ := (L.lhomWithConstants A).onFormula φ
  have eq : ψ.Realize (f p) ↔ ψ.Realize (f q) := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),
      ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),he]
  simpa only [ψ,LHom.realize_onFormula] using eq

end DimSat
open DimSat

theorem dimensionSaturation : dimensionSaturation_type.{u,v,w,r} := by
  intro L cnt T ht cat P _ _ _ hp n δ c hc M _ _ _ hm b hb
  have mor := morleyCategoricity.{u,v,w,r} T ht
  have h := mor.2.mp (mor.1.mp cat)
  have cl := ((morleyPointed.{u,v,w,w} T ht h).2 hp hc).2
  have bm := (cl M).2 b hb
  have forward : HasDim δ b ℵ₀ → IsSaturated L M (ℵ₀ : Cardinal.{0}) := by
    intro dim
    have small : ∀ (Y : Theory.ModelType.{u,v,w} T) (A : Set Y), A.Finite →
        Countable (TypesOver L A 1) := by
      intro Y A ha
      apply mk_le_aleph0_iff.mp
      exact typesBoundOfTT (h.2.2.1 Y)
        (lift_le_aleph0.mpr (max_le h.2.1 le_rfl)) A
        (lift_le_aleph0.mpr (lt_aleph0_iff_set_finite.mpr ha).le) 1
    obtain ⟨Y,hy,sy⟩ := SmallSat.build h.2.1 ht.2 small
    obtain ⟨d,hd⟩ := (cl Y).1
    have dy := satDim h hy ((cl Y).2 d hd).1 sy
    obtain ⟨e,_⟩ := bm.2.2.2 Y d hd ℵ₀ dim dy
    exact satIso e.symm sy
  refine ⟨⟨forward,satDim h hm bm.1⟩,?_⟩
  intro nc A ha pr
  obtain ⟨B,hB⟩ := (minimalGeometry (δ := δ) (c := b) bm.1 _ Subset.rfl).2.1
  have fin : #B < ℵ₀ := by
    by_contra! big
    have eq := le_antisymm ((mk_set_le B).trans hm.le) big
    have sat := forward ⟨bm.1,Subset.rfl,B,hB,eq⟩
    apply nc
    apply satAtomicCat ht sat A ha
    have atA := primeOverAtomic h.2.1 (h.2.2.1 M) A M Subtype.val pr
    rw [Subtype.range_coe] at atA
    exact atA
  obtain ⟨k,hk⟩ := lt_aleph0.mp fin
  exact ⟨k,bm.1,Subset.rfl,B,hB,hk⟩

end JointFoundations.FND03
