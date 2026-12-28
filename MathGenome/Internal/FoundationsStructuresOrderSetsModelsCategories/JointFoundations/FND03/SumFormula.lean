import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SumFormula
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial Module
universe u w
variable {K H M N Ω : Type u} [Field K] [Field H] [Field M] [Field N] [Field Ω]
  {A : ValuationSubring K} {B : ValuationSubring H} {C : ValuationSubring M}
  {D : ValuationSubring N} {W : ValuationSubring Ω}

-- Only the two side degrees are needed, so the towers may be infinite.
private theorem through_immediate [Algebra K H] [Algebra H N] [Algebra K N]
    [IsScalarTower K H N] (a : IsValuedEmbedding A B (algebraMap K H))
    (b : IsValuedEmbedding B D (algebraMap H N))
    (c : IsValuedEmbedding A D (algebraMap K N)) :
    ramificationIndex c = ramificationIndex a * ramificationIndex b ∧
    residueDegree c = residueDegree a * residueDegree b := by
  have hc : valueMap c = valueMap b ∘ valueMap a ∧
      residueMap c = (residueMap b).comp (residueMap a) := by
    generalize he : algebraMap K N = f at c ⊢
    rw [IsScalarTower.algebraMap_eq K H N] at he
    subst f
    exact side_comp a b c
  constructor
  · have hr : (valueHom c).range = (valueHom a).range.map (valueHom b) := by
      ext z
      change (∃ x, valueMap c x = z) ↔ ∃ y, (∃ x, valueMap a x = y) ∧ valueMap b y = z
      rw [hc.1]
      exact ⟨fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩, fun ⟨_,⟨x,rfl⟩,hx⟩ => ⟨x,hx⟩⟩
    unfold ramificationIndex
    rw [hr, AddSubgroup.index_map_of_injective _ (f := valueHom b) (side_embeddings b).1]
  · let := (residueMap a).toAlgebra
    let := (residueMap b).toAlgebra
    let := (residueMap c).toAlgebra
    let : IsScalarTower (Residue A) (Residue B) (Residue D) :=
      IsScalarTower.of_algebraMap_eq' hc.2
    exact (finrank_mul_finrank (Residue A) (Residue B) (Residue D)).symm

private theorem immediate_one [Algebra K H] (a : IsValuedEmbedding A B (algebraMap K H))
    (hi : Immediate a) : ramificationIndex a = 1 ∧ residueDegree a = 1 := by
  constructor
  · unfold ramificationIndex
    rw [AddMonoidHom.range_eq_top.mpr (show Function.Surjective (valueHom a) from hi.1),
      AddSubgroup.index_top]
  · let := (residueMap a).toAlgebra
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(residueMap a).injective,hi.2⟩

private theorem immediate_sub [Algebra M N] [Algebra M Ω]
    (a : IsValuedEmbedding C D (algebraMap M N))
    (b : IsValuedEmbedding C W (algebraMap M Ω))
    (hi : Immediate b) (f : N →ₐ[M] Ω) (hf : IsValuedEmbedding D W f.toRingHom) :
    Immediate a := by
  have e : f.toRingHom.comp (algebraMap M N) = algebraMap M Ω := RingHom.ext f.commutes
  have h : Immediate (embedding_comp a hf) := by
    have aux : ∀ (g : M →+* Ω) (hg : IsValuedEmbedding C W g), g = algebraMap M Ω → Immediate hg := by
      rintro _ _ rfl
      exact hi
    exact aux _ _ e
  unfold Immediate at h
  rw [(side_comp a hf _).1,(side_comp a hf _).2] at h
  constructor
  · intro x
    obtain ⟨y,hy⟩ := h.1 (valueMap hf x)
    exact ⟨y,(side_embeddings hf).1 hy⟩
  · intro x
    obtain ⟨y,hy⟩ := h.2 (residueMap hf x)
    exact ⟨y,(residueMap hf).injective hy⟩

private theorem hens_props [Algebra K H] (h : IsHenselization.{u,u,w} A B) :
    Immediate h.2.1 ∧ Algebra.IsSeparable K H := by
  obtain ⟨V,hv⟩ := exists_extension A (algebraMap K (AlgebraicClosure K))
  obtain ⟨T,ht,⟨a,ha⟩,hs,_⟩ := henselization_exists.{u,u,u} hv
  obtain ⟨f,⟨hf,ef⟩,_⟩ := h.extend_unique ht.2.2.2.1 a
  let g : H →ₐ[K] T := ⟨f,DFunLike.congr_fun ef⟩
  exact ⟨immediate_sub h.2.1 a ha g hf, Algebra.IsSeparable.of_algHom K T g⟩

private theorem extend_alg [Algebra K M] [Algebra.IsAlgebraic K M] [IsAlgClosed Ω]
    (a : IsValuedEmbedding A C (algebraMap K M))
    {j : K →+* Ω} (hj : IsValuedEmbedding A W j) :
    ∃ g : M →+* Ω, IsValuedEmbedding C W g ∧ g.comp (algebraMap K M) = j := by
  let L := AlgebraicClosure M
  let : IsAlgClosure K L := ⟨inferInstance, Algebra.IsAlgebraic.trans K M L⟩
  obtain ⟨V,hv⟩ := exists_extension C (algebraMap M L)
  obtain ⟨f,hf,ef⟩ := extend_valued_embedding (K := K) (L := L) (embedding_comp a hv) hj
  exact ⟨_,embedding_comp hv hf,RingHom.ext ef⟩

section
variable [Algebra K H] [Algebra K M] [Algebra K N] [Algebra H N] [Algebra M N]
  [IsScalarTower K H N] [IsScalarTower K M N]

-- In a valued closure of N, uniqueness places H inside the henselization of M.
-- The generation hypothesis then places all of N there.
private theorem generated_props [FiniteDimensional H N] [FiniteDimensional K M]
    (h : IsHenselization.{u,u,w} A B)
    (a : IsValuedEmbedding A C (algebraMap K M))
    (b : IsValuedEmbedding B D (algebraMap H N))
    (c : IsValuedEmbedding C D (algebraMap M N))
    (gen : adjoin H (Set.range (algebraMap M N)) = ⊤) :
    Immediate c ∧ Algebra.IsSeparable M N := by
  let := h.1
  let := Algebra.IsAlgebraic.trans K H N
  let := Algebra.IsAlgebraic.tower_top (K := K) M (A := N)
  let L := AlgebraicClosure N
  let : IsAlgClosure M L := ⟨inferInstance, Algebra.IsAlgebraic.trans M N L⟩
  obtain ⟨V,hv⟩ := exists_extension D (algebraMap N L)
  have l : IsValuedEmbedding C V (algebraMap M L) := embedding_comp c hv
  obtain ⟨T,ht,⟨t,hi⟩,hs,_⟩ := henselization_exists.{u,u,u} l
  have ht' : IsValuedEmbedding (V.comap T.val.toRingHom) V (algebraMap T L) :=
    extends_iff_comap.mpr rfl
  obtain ⟨g,⟨hg,eg⟩,_⟩ := h.extend_unique ht.2.2.2.1 (embedding_comp a t)
  have hh : (algebraMap T L).comp g = (algebraMap N L).comp (algebraMap H N) := by
    apply (h.extend_unique (henselian_algebraic ht.2.2.2.1 ht') (embedding_comp a l)).unique
    · refine ⟨embedding_comp hg ht',?_⟩
      rw [RingHom.comp_assoc,eg]
      rfl
    · refine ⟨embedding_comp b hv,?_⟩
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K H N,
        IsScalarTower.algebraMap_eq K M N]
      rfl
  let E : IntermediateField H N := {
    T.toSubfield.comap (algebraMap N L) with
    algebraMap_mem' := fun x => by
      change algebraMap N L (algebraMap H N x) ∈ T
      exact (show (g x : L) = _ from DFunLike.congr_fun hh x) ▸ (g x).property }
  have le : ⊤ ≤ E := gen ▸ (show adjoin H (Set.range (algebraMap M N)) ≤ E from
    adjoin_le_iff.mpr (by rintro _ ⟨x,rfl⟩; exact T.algebraMap_mem x))
  let f : N →ₐ[M] T := (IsScalarTower.toAlgHom M N L).codRestrict T.toSubalgebra
    (fun x => le (show x ∈ (⊤ : IntermediateField H N) from trivial))
  have hf : IsValuedEmbedding D (V.comap T.val.toRingHom) f.toRingHom :=
    extends_iff_comap.mpr (show V.comap (algebraMap N L) = D from extends_iff_comap.mp hv)
  exact ⟨immediate_sub c t hi f hf,Algebra.IsSeparable.of_algHom M T f⟩

variable [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω] [IsAlgClosure H Ω]

private theorem all_valued [Algebra.IsAlgebraic H N] (hh : Henselian B)
    (b : IsValuedEmbedding B D (algebraMap H N))
    (l : IsValuedEmbedding B W (algebraMap H Ω)) (f : N →ₐ[H] Ω) :
    IsValuedEmbedding D W f.toRingHom := by
  have := IsAlgClosure.isAlgClosed H (K := Ω)
  obtain ⟨g,hg,eg⟩ := extend_alg b l
  let t : N →ₐ[H] Ω := ⟨g,DFunLike.congr_fun eg⟩
  intro x y
  rw [hg]
  change W.valuation (t y) ≤ W.valuation (t x) ↔ W.valuation (f y) ≤ W.valuation (f x)
  rw [← value_le_iff, ← value_le_iff, conjugate_values hh l t f x, conjugate_values hh l t f y]

private theorem fix_hens (h : IsHenselization.{u,u,w} A B)
    (b : IsValuedEmbedding B D (algebraMap H N))
    (l : IsValuedEmbedding B W (algebraMap H Ω))
    {g : N →+* Ω} (hg : IsValuedEmbedding D W g)
    (eg : g.comp (algebraMap K N) = algebraMap K Ω) :
    g.comp (algebraMap H N) = algebraMap H Ω := by
  apply (h.extend_unique (henselian_algebraic h.2.2.1 l) (embedding_comp h.2.1 l)).unique
  · refine ⟨embedding_comp b hg,?_⟩
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K H N, eg,
      IsScalarTower.algebraMap_eq K H Ω]
  · exact ⟨l,rfl⟩

omit [IsAlgClosure H Ω] in
private theorem agree_adjoin {s : Set N} (f g : N →ₐ[H] Ω)
    (hs : ∀ x ∈ s, f x = g x) (x : N) (hx : x ∈ adjoin H s) : f x = g x := by
  refine adjoin_induction H (motive := fun z _ => f z = g z) hs
    (fun z => (f.commutes z).trans (g.commutes z).symm) ?_ ?_ ?_ hx
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,map_mul,ha,hb]

-- Compare both towers over K, counting H-embeddings by restriction to M.
private theorem generated_degree [FiniteDimensional H N] [FiniteDimensional K M]
    (h : IsHenselization.{u,u,w} A B)
    (l : IsValuedEmbedding B W (algebraMap H Ω))
    (v : Prolongations A M)
    (b : IsValuedEmbedding B D (algebraMap H N))
    (c : IsValuedEmbedding v.val D (algebraMap M N))
    (gen : adjoin H (Set.range (algebraMap M N)) = ⊤) :
    Field.finInsepDegree H N = Field.finInsepDegree K M ∧
    finrank H N = localDegree W v ∧ ramificationIndex b = ramificationIndex v.property ∧
    residueDegree b = residueDegree v.property := by
  have := IsAlgClosure.isAlgClosed H (K := Ω)
  obtain ⟨ih,sh⟩ := hens_props h
  obtain ⟨ic,sc⟩ := generated_props h v.property b c gen
  have ie := (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K H N).trans
    (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K M N).symm
  rw [Algebra.IsSeparable.finInsepDegree_eq K H,Algebra.IsSeparable.finInsepDegree_eq M N,
    one_mul,mul_one] at ie
  refine ⟨ie,?_,?_⟩
  · let r : (N →ₐ[H] Ω) → {σ : M →ₐ[K] Ω // IsValuedEmbedding v.val W σ.toRingHom} :=
      fun f => ⟨(f.restrictScalars K).comp (IsScalarTower.toAlgHom K M N),
        embedding_comp c (all_valued h.2.2.1 b l f)⟩
    have bij : Function.Bijective r := by
      constructor
      · intro f g e
        apply AlgHom.ext
        intro x
        apply agree_adjoin (s := Set.range (algebraMap M N)) f g _ x (by rw [gen]; trivial)
        rintro _ ⟨y,rfl⟩
        exact DFunLike.congr_fun (congrArg Subtype.val e) y
      · rintro ⟨σ,hσ⟩
        let := h.1
        let := Algebra.IsAlgebraic.trans K H N
        let := Algebra.IsAlgebraic.tower_top (K := K) M (A := N)
        obtain ⟨g,hg,eg⟩ := extend_alg c hσ
        have ek : g.comp (algebraMap K N) = algebraMap K Ω := by
          rw [IsScalarTower.algebraMap_eq K M N, ← RingHom.comp_assoc,eg]
          exact RingHom.ext σ.commutes
        exact ⟨⟨g,DFunLike.congr_fun (fix_hens h b l hg ek)⟩,Subtype.ext
          (AlgHom.ext (fun x => by exact DFunLike.congr_fun eg x))⟩
    rw [← Field.finSepDegree_mul_finInsepDegree,ie,Field.finSepDegree_eq_of_isAlgClosed H N Ω,
      Nat.card_congr (Equiv.ofBijective r bij)]
    rfl
  · have d : IsValuedEmbedding A D (algebraMap K N) := by
      rw [IsScalarTower.algebraMap_eq K H N]
      exact embedding_comp h.2.1 b
    obtain ⟨e,f⟩ := through_immediate h.2.1 b d
    obtain ⟨i,j⟩ := through_immediate v.property c d
    obtain ⟨p,q⟩ := immediate_one _ ih
    obtain ⟨s,t⟩ := immediate_one _ ic
    simpa only [p,q,s,t,one_mul,mul_one] using And.intro (e.symm.trans i) (f.symm.trans j)
end

section
variable [Algebra K Ω] [Algebra K M]

private def prolongOf (a : IsValuedEmbedding A W (algebraMap K Ω))
    (σ : M →ₐ[K] Ω) : Prolongations A M :=
  ⟨W.comap σ.toRingHom, extends_iff_comap.mpr (by
    ext x
    change σ (algebraMap K M x) ∈ W ↔ x ∈ A
    rw [σ.commutes,a.mem_iff])⟩

private theorem prolong_iff (a : IsValuedEmbedding A W (algebraMap K Ω))
    (σ : M →ₐ[K] Ω) (v : Prolongations A M) :
    prolongOf a σ = v ↔ IsValuedEmbedding v.val W σ.toRingHom :=
  Subtype.ext_iff.trans extends_iff_comap.symm

variable [FiniteDimensional K M] [IsAlgClosed Ω]
private theorem realize (a : IsValuedEmbedding A W (algebraMap K Ω))
    (v : Prolongations A M) : ∃ σ : M →ₐ[K] Ω, IsValuedEmbedding v.val W σ.toRingHom := by
  obtain ⟨f,hf,e⟩ := extend_alg v.property a
  exact ⟨⟨f,DFunLike.congr_fun e⟩,hf⟩

private theorem count_local (a : IsValuedEmbedding A W (algebraMap K Ω)) :
    ∃ _ : Fintype (Prolongations A M),
      (∑ v : Prolongations A M, localDegree W v) = finrank K M := by
  classical
  let r := prolongOf (M := M) a
  have sur : Function.Surjective r := by
    intro v
    obtain ⟨σ,hσ⟩ := realize a v
    exact ⟨σ,(prolong_iff a σ v).mpr hσ⟩
  let := Finite.of_surjective r sur
  let := Fintype.ofFinite (Prolongations A M)
  refine ⟨inferInstance,?_⟩
  unfold localDegree
  rw [← Finset.sum_mul,← Field.finSepDegree_mul_finInsepDegree,
    Field.finSepDegree_eq_of_isAlgClosed K M Ω,← Nat.card_congr (Equiv.sigmaFiberEquiv r),
    Nat.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun σ => (prolong_iff a σ v).symm))
end

private theorem basis_gen (K M : Type u) [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] : ∃ s : Set M, s.Finite ∧ adjoin K s = ⊤ := by
  let b := Module.finBasis K M
  refine ⟨Set.range b,Set.finite_range _,toSubalgebra_injective
    (Subalgebra.toSubmodule_injective (top_unique ?_))⟩
  exact (Basis.span_eq b).ge.trans ((Algebra.span_le_adjoin K _).trans
    (algebra_adjoin_le_adjoin _ _))

private theorem finite_composite [Algebra K M] [Algebra K H] [Algebra K Ω] [Algebra H Ω]
    [IsScalarTower K H Ω] [Algebra.IsAlgebraic H Ω] [FiniteDimensional K M]
    (σ : M →ₐ[K] Ω) : FiniteDimensional H (adjoin H (Set.range σ)) := by
  obtain ⟨s,hs,he⟩ := basis_gen K M
  have eq : adjoin H (Set.range σ) = adjoin H (σ '' s) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      have le : adjoin K (σ '' s) ≤ (adjoin H (σ '' s)).restrictScalars K :=
        adjoin_le_iff.mpr (subset_adjoin H _)
      rw [← adjoin_map,he] at le
      rintro _ ⟨x,rfl⟩
      exact le (show σ x ∈ (⊤ : IntermediateField K M).map σ from ⟨x,trivial,rfl⟩)
    · exact adjoin.mono _ _ _ (Set.image_subset_range _ _)
  rw [eq]
  let := (hs.image σ).to_subtype
  exact finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

private theorem base_valued [Algebra K H] [Algebra H Ω] [Algebra K Ω] [IsScalarTower K H Ω]
    (h : IsHenselization.{u,u,w} A B) (l : IsValuedEmbedding B W (algebraMap H Ω)) :
    IsValuedEmbedding A W (algebraMap K Ω) := by
  rw [IsScalarTower.algebraMap_eq K H Ω]
  exact embedding_comp h.2.1 l

theorem local_degrees : Laws.local_degrees.{u,w} := by
  intro K H M Ω _ _ _ _ _ _ _ _ _ _ _ A B W h l
  have := IsAlgClosure.isAlgClosed H (K := Ω)
  have a := base_valued (K := K) (Ω := Ω) h l
  refine ⟨count_local a,realize a,?_⟩
  intro σ v hv
  let N := adjoin H (Set.range σ)
  let D := W.comap (algebraMap N Ω)
  let f : M →ₐ[K] N := σ.codRestrict (N.restrictScalars K).toSubalgebra
    (fun x => subset_adjoin H (Set.range σ) (Set.mem_range_self x))
  let : Algebra M N := f.toRingHom.toAlgebra
  let : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (f.commutes x).symm)
  have b : IsValuedEmbedding B D (algebraMap H N) := extends_iff_comap.mpr
    (show W.comap (algebraMap H Ω) = B from extends_iff_comap.mp l)
  have c : IsValuedEmbedding v.val D (algebraMap M N) := extends_iff_comap.mpr
    (show W.comap σ.toRingHom = v.val from extends_iff_comap.mp hv)
  have gen : adjoin H (Set.range (algebraMap M N)) = ⊤ := by
    apply map_injective N.val
    rw [adjoin_map]
    have e : N.val '' Set.range (algebraMap M N) = Set.range σ := by
      rw [← Set.range_comp]
      rfl
    rw [e]
    apply le_antisymm
    · exact fun x hx => ⟨⟨x,hx⟩,trivial,rfl⟩
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
  have hn : FiniteDimensional H N := finite_composite (H := H) σ
  exact ⟨b,hn,generated_degree h l v b c gen⟩

theorem exists_separable_generator (K M : Type u) [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] : ∃ x : M, K⟮x⟯ = separableClosure K M := by
  let S := separableClosure K M
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K S
  refine ⟨x,?_⟩
  have e := congrArg (IntermediateField.map S.val) hx
  rw [adjoin_map,Set.image_singleton] at e
  refine e.trans ?_
  apply le_antisymm
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · exact fun y hy => ⟨⟨y,hy⟩,trivial,rfl⟩

theorem factor_prolongations : Laws.factor_prolongations.{u,w} := by
  classical
  intro K H M Ω _ _ _ _ _ _ _ _ _ _ _ A B W h l x hx
  have := IsAlgClosure.isAlgClosed H (K := Ω)
  let := h.1
  let : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans K H Ω⟩
  have a := base_valued (K := K) (Ω := Ω) h l
  choose s hs using (realize (M := M) a)
  let P := {q : H[X] // q.Monic ∧ Irreducible q ∧ q ∣ (minpoly K x).map (algebraMap K H)}
  let F : Prolongations A M → P := fun v =>
    ⟨minpoly H (s v x), minpoly.monic (Algebra.IsIntegral.isIntegral _),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral _),
      minpoly.dvd H _ (by rw [aeval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero])⟩
  have spec (v : Prolongations A M) (σ : M →ₐ[K] Ω)
      (hσ : IsValuedEmbedding v.val W σ.toRingHom) :
      (F v).val = minpoly H (σ x) := by
    let : Algebra M Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower K M Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun y => (σ.commutes y).symm)
    let : IsAlgClosure M Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) M⟩
    obtain ⟨g,hg,eg⟩ := extend_valued_embedding (K := M) (L := Ω) hσ (hs v)
    have ek : g.comp (algebraMap K Ω) = algebraMap K Ω := by
      ext y
      change g (algebraMap K Ω y) = _
      rw [← σ.commutes]
      exact (eg (algebraMap K M y)).trans (((s v).commutes y).trans (σ.commutes y).symm)
    let t : Ω →ₐ[H] Ω := ⟨g,DFunLike.congr_fun (fix_hens h l l hg ek)⟩
    change minpoly H (s v x) = _
    rw [← show t (σ x) = s v x from eg x,minpoly.algHom_eq t t.injective]
  suffices Function.Bijective F from ⟨Equiv.ofBijective F this,spec⟩
  constructor
  · intro v z e
    have hc : IsConjRoot H (s v x) (s z x) := congrArg Subtype.val e
    obtain ⟨g,eg⟩ := hc.exists_algEquiv
    let t := (g.toAlgHom.restrictScalars K).comp (s z)
    have eq : t.toRingHom = (s v).toRingHom := by
      apply IsPurelyInseparable.injective_comp_algebraMap (separableClosure K M) M Ω
      ext y
      exact agree_adjoin t (s v) (s := {x}) (by rintro _ rfl; exact eg)
        y (by rw [hx]; exact y.property)
    have hv : IsValuedEmbedding z.val W (s v).toRingHom := by
      rw [← eq]
      exact embedding_comp (hs z) (all_valued h.2.2.1 l l g.toAlgHom)
    exact ((prolong_iff a _ _).mpr (hs v)).symm.trans ((prolong_iff a _ _).mpr hv)
  · rintro ⟨q,hq,iq,dq⟩
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible iq).ne'
    have ey := aeval_eq_zero_of_dvd_aeval_eq_zero dq hy
    rw [aeval_map_algebraMap] at ey
    let σ : M →ₐ[K] Ω := IsAlgClosed.lift
    have hc : IsConjRoot K y (σ x) :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
        ey (minpoly.monic (Algebra.IsIntegral.isIntegral x))).symm.trans
        (minpoly.algHom_eq σ σ.injective x).symm
    obtain ⟨g,eg⟩ := hc.exists_algEquiv
    let t := g.toAlgHom.comp σ
    refine ⟨prolongOf a t,Subtype.ext ?_⟩
    rw [spec _ t ((prolong_iff a t _).mp rfl),show t x = y from eg]
    exact (minpoly.eq_of_irreducible_of_monic iq hy hq).symm

private theorem local_equality [Algebra K H] [Algebra K M] [Algebra K Ω] [Algebra H Ω]
    [IsScalarTower K H Ω] [IsAlgClosure H Ω] [FiniteDimensional K M]
    (h : IsHenselization.{u,u,w} A B) (l : IsValuedEmbedding B W (algebraMap H Ω))
    (hs : SumFormula A) (v : Prolongations A M) :
    ramificationIndex v.property * residueDegree v.property = localDegree W v := by
  obtain ⟨⟨i,e⟩,r,d⟩ := local_degrees (M := M) h l
  have le (z : Prolongations A M) (_ : z ∈ Finset.univ) :
      ramificationIndex z.property * residueDegree z.property ≤ localDegree W z := by
    obtain ⟨σ,hσ⟩ := r z
    obtain ⟨b,hf,_,eq,er,fr⟩ := d σ z hσ
    rw [← eq,← er,← fr]
    exact (fundamental_inequality b hf).2.2
  obtain ⟨j,ej⟩ := hs M
  cases Subsingleton.elim j i
  exact (Finset.sum_eq_sum_iff_of_le le).mp (ej.symm.trans e.symm) v (Finset.mem_univ _)

theorem sum_formula_iff : Laws.sum_formula_iff.{u,w} := by
  intro K H _ _ _ A B h
  let Ω := AlgebraicClosure H
  obtain ⟨W,l⟩ := exists_extension B (algebraMap H Ω)
  constructor
  · intro hs N _ _ D b hn
    let : Algebra K N := ((algebraMap H N).comp (algebraMap K H)).toAlgebra
    let : IsScalarTower K H N := IsScalarTower.of_algebraMap_eq' rfl
    let := h.1
    let := Algebra.IsAlgebraic.trans K H N
    obtain ⟨s,fin,gen⟩ := basis_gen H N
    let M := adjoin K s
    let := fin.to_subtype
    have hm : FiniteDimensional K M :=
      finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    have genM : adjoin H (Set.range (algebraMap M N)) = ⊤ := by
      apply top_unique
      rw [← gen]
      exact adjoin.mono H _ _ fun x hx => ⟨⟨x,subset_adjoin K s hx⟩,rfl⟩
    let v := prolongOf (base_valued h b) M.val
    have c : IsValuedEmbedding v.val D (algebraMap M N) := extends_iff_comap.mpr rfl
    obtain ⟨_,eq,er,fr⟩ := generated_degree h l v b c genM
    unfold DegreeEquality
    rw [eq,er,fr,local_equality h l hs v]
  · intro hd M _ _ _
    obtain ⟨⟨i,e⟩,r,d⟩ := local_degrees (M := M) h l
    refine ⟨i,e.symm.trans (Finset.sum_congr rfl ?_)⟩
    intro v _
    obtain ⟨σ,hσ⟩ := r v
    obtain ⟨b,hf,_,eq,er,fr⟩ := d σ v hσ
    rw [← eq,← er,← fr]
    exact hd _ _ b hf

end JointFoundations.FND03.Valued
