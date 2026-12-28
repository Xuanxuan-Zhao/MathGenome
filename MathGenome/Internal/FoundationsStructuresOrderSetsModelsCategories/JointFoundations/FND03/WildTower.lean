import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.KummerPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.WildTower
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

private theorem makeChain (R : IntermediateField K L → IntermediateField K L → Prop)
    (F M : IntermediateField K L) [FiniteDimensional K M] (le : F ≤ M)
    (step : ∀ G, F ≤ G → G < M → ∃ H, G < H ∧ H ≤ M ∧ R G H) :
    Relation.ReflTransGen R F M := by
  classical
  let P := fun n => ∃ G, F ≤ G ∧ G ≤ M ∧ Relation.ReflTransGen R F G ∧ Module.finrank K G = n
  have bound {G : IntermediateField K L} (h : G ≤ M) :=
    LinearMap.finrank_le_finrank_of_injective (f := (inclusion h).toLinearMap) (inclusion h).injective
  obtain ⟨G,fg,gm,c,e⟩ := Nat.findGreatest_spec (P := P) (bound le) ⟨F,le_rfl,le,.refl,rfl⟩
  rcases gm.eq_or_lt with rfl|lt
  · exact c
  obtain ⟨H,gh,hm,r⟩ := step G fg lt
  have b := Nat.le_findGreatest (P := P) (bound hm) ⟨H,fg.trans gh.le,hm,c.tail r,rfl⟩
  rw [← e] at b
  have : FiniteDimensional K H := Module.Finite.of_injective (inclusion hm).toLinearMap (inclusion hm).injective
  exact (gh.ne (eq_of_le_of_finrank_eq gh.le (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (inclusion gh.le).toLinearMap) (inclusion gh.le).injective) b))).elim

private theorem cyclicChain [IsGalois K L] [FiniteDimensional K L]
    {p : ℕ} [Fact p.Prime] (pg : IsPGroup p (L ≃ₐ[K] L)) (M : IntermediateField K L) :
    Relation.ReflTransGen (Laws.CyclicStep p) ⊥ M := by
  apply makeChain _ _ _ bot_le
  intro G _ lt
  let J := IntermediateField.extendScalars lt.le
  have gp := (pg.to_subgroup G.fixingSubgroup).of_equiv G.fixingSubgroupEquiv
  have := gp.isNilpotent
  rcases eq_top_or_exists_le_coatom J.fixingSubgroup with e|⟨H,hm,hj⟩
  · have eq := IsGalois.fixedField_fixingSubgroup J
    rw [e,IsGalois.fixedField_top] at eq
    apply False.elim
    apply lt.not_ge
    intro x hx
    have h : x ∈ J := hx
    rw [← eq, mem_bot] at h
    obtain ⟨a,rfl⟩ := h
    exact a.property
  have hn := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hm
  let U := fixedField H
  have rank : Module.finrank G U = p := by
    rw [finrank_eq_fixingSubgroup_index L, fixingSubgroup_fixedField]
    exact gp.isCoatom_iff_index_eq_prime.mp hm
  have gu : G ≤ U.restrictScalars K := fun x hx => U.algebraMap_mem (⟨x,hx⟩ : G)
  have uj : U ≤ J := (fixedField_le hj).trans_eq (IsGalois.fixedField_fixingSubgroup J)
  refine ⟨U.restrictScalars K, lt_of_le_of_ne gu ?_, uj, gu, rank, ?_, ?_⟩
  · intro e
    have ub : U = ⊥ := by
      apply bot_unique
      intro x hx
      have xg : x ∈ G := e.symm ▸ (show x ∈ U.restrictScalars K from hx)
      exact mem_bot.mpr ⟨⟨x,xg⟩,rfl⟩
    exact (Fact.out : p.Prime).ne_one (rank.symm.trans (finrank_eq_one_iff.mpr ub))
  · exact inferInstanceAs (IsGalois G U)
  · exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank G U).trans rank)


variable {A : ValuationSubring K} {B : ValuationSubring L}

private theorem wildKernel [FiniteDimensional K L] [IsGalois K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian A) :
    ∃ P : Subgroup (L ≃ₐ[K] L),
      (∀ σ, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a)) ∧
      (∀ p : ℕ, Nat.Prime p → CharP (Residue A) p → IsPGroup p P) ∧
      (CharZero (Residue A) → P = ⊥) ∧
      DegreeEquality (restrict_extension h (fixedField P)) ∧
      Laws.StableDegree.{u,v,v,v} (restrict_extension h (fixedField P)) := by
  obtain ⟨_,_,_,_,_,_,χ,_,_,hp,hg,hz⟩ := inertia h hh
  obtain ⟨_,_,_,_,P,he,_,_,_,_,_,_,_,hd,hs⟩ := tame_part.{u,v,v,v} h hh
  refine ⟨P,he,?_⟩
  have e : P = _ := Subgroup.ext (fun σ => (he σ).trans (hp σ).symm)
  exact ⟨e.symm ▸ hg,e.symm ▸ hz,hd,hs⟩

open private degree_one degree_trans from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart

private theorem galoisZero [FiniteDimensional K L] [IsGalois K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian A)
    (hz : CharZero (Residue A)) : DegreeEquality h := by
  obtain ⟨P,_,_,e,d,_⟩ := wildKernel h hh
  have j : IsValuedEmbedding (B.comap (fixedField P).val.toRingHom) B
      (algebraMap (fixedField P) L) := extends_iff_comap.mpr rfl
  apply degree_trans _ j h d
  apply degree_one
  rw [finrank_fixedField_eq_card,e hz]
  simp

private theorem baseZero (hz : CharZero (Residue A)) : CharZero K := by
  constructor
  intro a b e
  have h : (a : A) = b := A.subtype_injective (by simpa using e)
  apply Nat.cast_injective (R := Residue A)
  simpa using congrArg (IsLocalRing.residue A) h

theorem charZero_degree : Laws.charZero_degree.{u,v} := by
  intro K _ L _ _ A B h hh hz hf
  have := baseZero hz
  let Ω := AlgebraicClosure L
  let N := normalClosure K L Ω
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  have : Normal K Ω := inferInstance
  obtain ⟨C,j⟩ := exists_extension B (algebraMap L N)
  have hn : IsValuedEmbedding A C (algebraMap K N) := by
    rw [IsScalarTower.algebraMap_eq K L N]
    exact embedding_comp h j
  have d := galoisZero hn hh hz
  have fn : FiniteDimensional L N := Module.Finite.right K L N
  obtain ⟨e,f,_⟩ := tower_degrees h j hn hf fn
  unfold DegreeEquality at d ⊢
  rw [← Module.finrank_mul_finrank K L N,e,f,mul_mul_mul_comm] at d
  refine le_antisymm ?_ (fundamental_inequality h hf).2.2
  apply Nat.le_of_mul_le_mul_right _ (Module.finrank_pos (R := L) (M := N))
  rw [d]
  exact Nat.mul_le_mul_left _ (fundamental_inequality j fn).2.2


private theorem pureChain [Algebra.IsAlgebraic K L] (D E : IntermediateField K L)
    [FiniteDimensional K D] [FiniteDimensional K E] {p : ℕ} (hp : Nat.Prime p)
    (hc : CharP (Residue A) p) :
    Relation.ReflTransGen (Laws.PureStep p) (D ⊔ (separableClosure K E).map E.val) (D ⊔ E) := by
  have se : (separableClosure K E).map E.val ≤ E := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  apply makeChain _ _ _ (sup_le_sup_left se _)
  intro G fg lt
  have ng : ¬ E ≤ G := fun eg => lt.not_ge (sup_le (le_sup_left.trans fg) eg)
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (E : Set L) ⊆ G from ng)
  let y : E := ⟨x,hx⟩
  have sg : (separableClosure K E).map E.val ≤ G := le_sup_right.trans fg
  obtain ⟨q,hq⟩ := CharP.exists K
  by_cases z : q = 0
  · subst q
    have := CharP.charP_to_charZero K
    exact (nx (sg ⟨y,mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable K y),rfl⟩)).elim
  have ca : CharP A q := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff K q n, ← A.subtype_injective.eq_iff (a := (n : A))]
    simp
  have ep := CharP.eq (Residue A) (CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) q z) hc
  subst q
  have : Fact p.Prime := ⟨hp⟩
  have cl := (Algebra.charP_iff K L p).mp hq
  have cs := (Algebra.charP_iff K (separableClosure K E) p).mp hq
  obtain ⟨n,a,ha⟩ := IsPurelyInseparable.pow_mem (separableClosure K E) p y
  have hn : x ^ p ^ n ∈ G := by
    apply sg
    exact ⟨y ^ p ^ n, ha ▸ a.property, map_pow E.val y _⟩
  have ex : ∃ t : L, t ∈ E ∧ t ∉ G ∧ t ^ p ∈ G := by
    clear ha
    induction n with
    | zero => simp at hn; exact (nx hn).elim
    | succ n ih =>
      by_cases b : x ^ p ^ n ∈ G
      · exact ih b
      exact ⟨_,pow_mem (show x ∈ E from hx) (p ^ n),b,by rwa [pow_succ,pow_mul] at hn⟩
  obtain ⟨t,te,tg,tp⟩ := ex
  let b : G := ⟨t ^ p,tp⟩
  have irr := X_pow_sub_C_irreducible_of_prime hp (a := b) (by
    intro c e
    have et : (c : L) = t := frobenius_inj L p (by
      change (c : L) ^ p = t ^ p
      simpa [b] using congrArg G.val e)
    exact tg (et ▸ c.property))
  have eq : G⟮t⟯.restrictScalars K = G ⊔ K⟮t⟯ := by
    rw [restrictScalars_adjoin,adjoin_union,adjoin_self]
  have gt : G ≤ G⟮t⟯.restrictScalars K := eq.symm ▸ le_sup_left
  refine ⟨_,lt_of_le_of_ne gt ?_,?_,gt,?_,?_,t,tp,eq⟩
  · intro e
    exact tg (e.symm ▸ (show t ∈ G⟮t⟯.restrictScalars K from mem_adjoin_simple_self G t))
  · rw [eq]
    exact sup_le lt.le (adjoin_simple_le_iff.mpr ((show E ≤ D ⊔ E from le_sup_right) te))
  · change Module.finrank G G⟮t⟯ = p
    have : Algebra.IsAlgebraic G L := Algebra.IsAlgebraic.tower_top (K := K) G
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral t),
      ← minpoly.eq_of_irreducible_of_monic irr (by simp [b]) (Polynomial.monic_X_pow_sub_C b hp.ne_zero),
      Polynomial.natDegree_X_pow_sub_C]
  · have : CharP G p := (Algebra.charP_iff K G p).mp hq
    change IsPurelyInseparable G G⟮t⟯
    apply (isPurelyInseparable_adjoin_simple_iff_pow_mem G L p).mpr
    exact ⟨1, by rw [pow_one]; exact ⟨b,rfl⟩⟩


private theorem compositum_defect (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (N E : IntermediateField K L) [FiniteDimensional K E]
    (T : IntermediateField K N)
    (st : Laws.StableDegree.{u,v,v,v} (restrict_extension (restrict_extension h N) T)) :
    let D := T.map N.val
    ∃ f : T →ₐ[K] ↥(D ⊔ E), (∀ t, (f t : L) = N.val (T.val t)) ∧
      let _ := f.toAlgebra
      ∃ b : IsValuedEmbedding ((B.comap N.val.toRingHom).comap T.val.toRingHom)
        (B.comap (D ⊔ E).val.toRingHom) (algebraMap T ↥(D ⊔ E)),
        defect b = defect (restrict_extension h E) := by
  let D := T.map N.val
  let W := D ⊔ E
  let f := (inclusion (show D ≤ W from le_sup_left)).comp (T.equivMap N.val).toAlgHom
  refine ⟨f,fun _ => rfl,?_⟩
  let _ := f.toAlgebra
  let g := inclusion (show E ≤ W from le_sup_right)
  let _ := g.toAlgebra
  have : IsScalarTower K E W := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : IsScalarTower K T W := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have j : IsValuedEmbedding (B.comap E.val.toRingHom) (B.comap W.val.toRingHom)
      (algebraMap E W) := extends_iff_comap.mpr rfl
  have k : IsValuedEmbedding ((B.comap N.val.toRingHom).comap T.val.toRingHom)
      (B.comap W.val.toRingHom) (algebraMap T W) := extends_iff_comap.mpr rfl
  refine ⟨k,?_⟩
  let U := IntermediateField.adjoin E (Set.range (algebraMap T W))
  have gen : U = ⊤ := by
    have le : W ≤ (U.restrictScalars K).map W.val := by
      apply sup_le
      · rintro _ ⟨a,ha,rfl⟩
        let t : T := ⟨a,ha⟩
        exact ⟨f t,IntermediateField.subset_adjoin E _ ⟨t,rfl⟩,rfl⟩
      · intro x hx
        let e : E := ⟨x,hx⟩
        exact ⟨g e,U.algebraMap_mem e,rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,ey⟩ := le x.property
    exact (show y = x from Subtype.ext ey) ▸ hy
  have a := restrict_extension h E
  exact ((st a j k (henselian_algebraic hh a) gen).2.2 inferInstance).2

theorem wild_tower : Laws.wild_tower.{u,v} := by
  intro K _ L _ _ _ A B h hh p hp hc E he
  have : Fact p.Prime := ⟨hp⟩
  let S := (separableClosure K E).map E.val
  let e := (separableClosure K E).equivMap E.val
  have : FiniteDimensional K S := e.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable K S := AlgEquiv.Algebra.isSeparable e
  let N := normalClosure K S L
  obtain ⟨P,ker,pg,_,_,st⟩ := wildKernel (restrict_extension h N) hh
  let T := fixedField P
  let D := T.map N.val
  have : FiniteDimensional K D := (T.equivMap N.val).toLinearEquiv.finiteDimensional
  have l : T ≤ T ⊔ IntermediateField.comap N.val S := le_sup_left
  let M := IntermediateField.extendScalars l
  have eq : (M.restrictScalars K).map N.val = D ⊔ S := by
    rw [extendScalars_restrictScalars,IntermediateField.map_sup,map_comap_eq_self]
    · rw [fieldRange_val]
      exact S.le_normalClosure
  exact ⟨P,pg p hp hc,ker,M,eq,
    cyclicChain ((pg p hp hc).of_equiv (subgroupEquivAlgEquiv P)) M,
    pureChain D E hp hc,restrict_extension h E,compositum_defect h hh N E T st⟩

section
variable {M : Type w} [Field M] {C : ValuationSubring M}
    {f : K →+* L} {g : L →+* M}

omit [Algebra K L] in
private theorem immediateComposite (h : IsValuedEmbedding A B f) (j : IsValuedEmbedding B C g)
    (a : Immediate h) (b : Immediate j) : Immediate (embedding_comp h j) := by
  obtain ⟨v,r⟩ := side_comp h j (embedding_comp h j)
  unfold Immediate
  rw [v,r]
  exact ⟨b.1.comp a.1,b.2.comp a.2⟩

omit [Algebra K L] in
private theorem immediateFactors (h : IsValuedEmbedding A B f) (j : IsValuedEmbedding B C g)
    (a : Immediate (embedding_comp h j)) : Immediate h ∧ Immediate j := by
  obtain ⟨v,r⟩ := side_comp h j (embedding_comp h j)
  unfold Immediate at a
  rw [v,r] at a
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x
    obtain ⟨y,e⟩ := a.1 (valueMap j x)
    exact ⟨y,(side_embeddings j).1 e⟩
  · intro x
    obtain ⟨y,e⟩ := a.2 (residueMap j x)
    exact ⟨y,(residueMap j).injective e⟩
  · intro x
    obtain ⟨y,e⟩ := a.1 x
    exact ⟨_,show valueMap j (valueMap h y) = x from e⟩
  · intro x
    obtain ⟨y,e⟩ := a.2 x
    exact ⟨_,show residueMap j (residueMap h y) = x from e⟩

private theorem zeroMaximal [Algebra.IsAlgebraic K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (ha : Henselian A)
    (hz : CharZero (Residue A)) (hi : Immediate h) : Function.Surjective (algebraMap K L) := by
  intro x
  let E := K⟮x⟯
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have j : IsValuedEmbedding (B.comap E.val.toRingHom) B E.val.toRingHom := extends_iff_comap.mpr rfl
  have a := restrict_extension h E
  have im := (immediateFactors a j hi).1
  have e : ramificationIndex a = 1 := AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr im.1)
  have r : residueDegree a = 1 := by
    let _ := (residueMap a).toAlgebra
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(residueMap a).injective,im.2⟩
  have d := charZero_degree a ha hz inferInstance
  unfold DegreeEquality at d
  rw [e,r,one_mul] at d
  have m : x ∈ E := mem_adjoin_simple_self K x
  rw [finrank_eq_one_iff.mp d] at m
  exact mem_bot.mp m
end

open private closure_hens from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization

private theorem zeroHenselization [IsAlgClosure K L] (h : IsValuedEmbedding A B (algebraMap K L))
    (hz : CharZero (Residue A)) (H : IntermediateField K L)
    (hi : Immediate (restrict_extension h H)) (hh : Henselian (B.comap H.val.toRingHom)) :
    IsHenselization.{u,v,0} A (B.comap H.val.toRingHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨J,hj,_⟩ := henselization_exists.{u,v,0} h
  have le : J ≤ H := henselization_le (closure_hens B) hj.2 hh
  let U := IntermediateField.extendScalars le
  have j : IsValuedEmbedding (B.comap J.val.toRingHom) (B.comap H.val.toRingHom)
      (algebraMap J U) := extends_iff_comap.mpr rfl
  have a := restrict_extension h J
  have im := (immediateFactors a j hi).2
  have cz := charZero_of_injective_ringHom (residueMap a).injective
  have : Algebra.IsAlgebraic J L := Algebra.IsAlgebraic.tower_top (K := K) J
  have s := zeroMaximal (L := U) j hj.2.2.2.1 cz im
  have e : H = J := by
    refine le_antisymm ?_ le
    intro x hx
    obtain ⟨y,hy⟩ := s ⟨x,hx⟩
    have eq : (y : L) = x := congrArg U.val hy
    exact eq ▸ y.property
  rw [e]
  exact hj.2

theorem charZero_generation : Laws.charZero_generation.{u,v,w} := by
  intro K _ F _ _ A B h hz im _ tr x hx L _ _ _ C H hh
  have ai : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have tb := ai.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [tr])
  have alg : Algebra.IsAlgebraic K⟮x⟯ F := by
    have er : Set.range (fun _ : Unit => x) = {x} := by ext; simp
    have ht := tb.isAlgebraic_field
    rw [er] at ht
    exact ht
  let P := K⟮x⟯
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨U,hu,iu,_⟩ := henselization_exists.{v,w,0} hh.1
  have e : H = U := le_antisymm
    (henselization_le (closure_hens C) hh.2 hu.2.2.2.1)
    (henselization_le (closure_hens C) hu.2 hh.2.2.2.1)
  subst H
  obtain ⟨b,ib⟩ := iu
  have j : IsValuedEmbedding (B.comap P.val.toRingHom) B (algebraMap P F) :=
    extends_iff_comap.mpr rfl
  have a := restrict_extension h P
  have cz := charZero_of_injective_ringHom (residueMap a).injective
  have ij := (immediateFactors a j im).2
  have i := immediateComposite j b ij ib
  have : IsAlgClosure P L := ⟨inferInstance,Algebra.IsAlgebraic.trans P F L⟩
  exact zeroHenselization (K := P) (embedding_comp j hh.1) cz (U.restrictScalars P) i hu.2.2.2.1

end JointFoundations.FND03.Valued
