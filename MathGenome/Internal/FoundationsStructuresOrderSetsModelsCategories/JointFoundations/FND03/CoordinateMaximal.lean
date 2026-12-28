import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateMaximal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EqualCoordinate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MixedCoordinate
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Module
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private immediateFactors immediateComposite wildKernel from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
open private index_degree from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
universe u v
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

namespace CoordinateMaximal
variable {F L : Type v} [Field F] [Field L] [Algebra F L]
  {B : ValuationSubring F} {C : ValuationSubring L}
  (j : IsValuedEmbedding B C (algebraMap F L)) {p : ℕ}

lemma sides (h : Immediate j) : ramificationIndex j = 1 ∧ residueDegree j = 1 := by
  letI := (residueMap j).toAlgebra
  exact ⟨AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr h.1),
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(residueMap j).injective,h.2⟩⟩

lemma subImmediate (h : Immediate j) (E : IntermediateField F L) :
    Immediate (restrict_extension j E) := by
  have k : IsValuedEmbedding (C.comap E.val.toRingHom) C E.val.toRingHom :=
    extends_iff_comap.mpr rfl
  exact (immediateFactors (restrict_extension j E) k h).1

lemma primeFree {G R : Type*} [CommGroup G] [Field R] [CharP R p]
    (hp : p.Prime) (S : Subgroup (G →* Rˣ)) [Finite S] : (Nat.card S).Coprime p := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro d
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p d
  have e : a = 1 := by
    apply Subtype.ext
    ext x
    apply frobenius_inj R p
    change (a.val x : R) ^ p = (1 : R) ^ p
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, ← Subgroup.coe_pow, ← ha,
      pow_orderOf_eq_one]
    simp
  exact hp.ne_one (ha.symm.trans (by rw [e,orderOf_one]))

lemma sepPrime {R S : Type*} [Field R] [Field S] [Algebra R S] [FiniteDimensional R S]
    [ExpChar R p] (hp : p.Prime) (h : (finrank R S).Coprime p) :
    Algebra.IsSeparable R S := by
  apply (isSeparable_iff_finInsepDegree_eq_one R S).mpr
  obtain ⟨n,e⟩ := finInsepDegree_eq_pow R S p
  rw [← Field.finSepDegree_mul_finInsepDegree R S,e] at h
  rw [e]
  cases n with
  | zero => simp
  | succ n => exact (hp.coprime_iff_not_dvd.mp h.symm
      (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) _)).elim

/-- Above the inertia field the degree is the order of a group of characters.
It is prime to p, so the extra residue extension is separable. -/
lemma tameFixed [FiniteDimensional F L] [IsGalois F L] (hh : Henselian B)
    (hp : p.Prime) (hc : CharP (Residue B) p)
    (P : Subgroup (L ≃ₐ[F] L))
    (ker : ∀ σ, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value C a < value C (σ a - a))
    (hd : DegreeEquality (restrict_extension j (fixedField P))) :
    FiniteTameConditions (restrict_extension j (fixedField P)) := by
  letI := (residueMap j).toAlgebra
  haveI : ExpChar (Residue B) p := .prime hp
  haveI := expChar_of_injective_ringHom (residueMap j).injective p
  haveI := (Algebra.charP_iff (Residue B) (Residue C) p).mp hc
  obtain ⟨x,hu,_,k,range,_,χ,_,_,hk,_⟩ := inertia j hh
  let I := F⟮(x : L)⟯
  have eq : P = χ.ker.map I.fixingSubgroup.subtype :=
    Subgroup.ext fun σ => (ker σ).trans (hk σ).symm
  subst P
  let T := fixedField (χ.ker.map I.fixingSubgroup.subtype)
  have sub : I ≤ T := by
    apply (IntermediateField.le_iff_le _ I).mpr
    rintro _ ⟨σ,_,rfl⟩
    exact σ.property
  letI := (inclusion sub).toAlgebra
  haveI : IsScalarTower F I T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional I T := Module.Finite.of_restrictScalars_finite F I T
  have co : (finrank I T).Coprime p := by
    change (finrank I (extendScalars sub)).Coprime p
    rw [index_degree I χ sub]
    haveI : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
    exact primeFree hp _
  obtain ⟨a,ea,fa,_⟩ := hu.2.2
  let D := C.comap I.val.toRingHom
  let V := C.comap T.val.toRingHom
  have b : IsValuedEmbedding D V (algebraMap I T) := extends_iff_comap.mpr rfl
  have c : IsValuedEmbedding B V (algebraMap F T) := restrict_extension j T
  change DegreeEquality c at hd
  change FiniteTameConditions c
  obtain ⟨e,f,_⟩ := tower_degrees a b c inferInstance inferInstance
  rw [ea,one_mul] at e
  rw [fa] at f
  have d : finrank I T = ramificationIndex b * residueDegree b := by
    apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := F) (M := I))
    rw [finrank_mul_finrank, hd,e,f,mul_left_comm]
  rw [d] at co
  refine ⟨?_,?_,hd⟩
  · rw [ringExpChar.eq (Residue B) p,e]
    exact co.of_dvd_left (dvd_mul_right _ _)
  · letI := (residueMap a).toAlgebra
    letI := (residueMap b).toAlgebra
    letI := (residueMap c).toAlgebra
    letI : IsScalarTower (Residue B) (Residue D) (Residue V) :=
      IsScalarTower.of_algebraMap_eq' (side_comp a b c).2
    haveI := expChar_of_injective_ringHom (residueMap a).injective p
    haveI : FiniteDimensional (Residue D) (Residue V) := (fundamental_inequality b inferInstance).2.1
    haveI : Algebra.IsSeparable (Residue D) (Residue V) :=
      sepPrime hp (co.of_dvd_left (dvd_mul_left _ _))
    haveI : Algebra.IsSeparable (Residue B) (Residue D) := by
      let g : Residue D →ₐ[Residue B] Residue C :=
        ⟨residueMap k, fun y => DFunLike.congr_fun (side_comp a k j).2.symm y⟩
      constructor
      intro y
      apply (isSeparable_map_iff g g.injective).mp
      have hy : residueMap k y ∈ Set.range (residueMap k) := ⟨y,rfl⟩
      rw [range] at hy
      exact mem_separableClosure_iff.mp hy
    exact Algebra.IsSeparable.trans (Residue B) (Residue D) (Residue V)

/-- The fundamental inequality over E and the degree bound for the compositum
force TE over T to be immediate of the original degree. -/
lemma baseChange [FiniteDimensional F L] (E T : IntermediateField F L)
    (he : Immediate (restrict_extension j E)) (ht : DegreeEquality (restrict_extension j T)) :
    let W := extendScalars (show T ≤ T ⊔ E from le_sup_left)
    let k : IsValuedEmbedding (C.comap T.val.toRingHom) C (algebraMap T L) :=
      extends_iff_comap.mpr rfl
    Immediate (restrict_extension k W) ∧ finrank T W = finrank F E := by
  let U := T ⊔ E
  letI := (inclusion (show T ≤ U from le_sup_left)).toAlgebra
  letI := (inclusion (show E ≤ U from le_sup_right)).toAlgebra
  haveI : IsScalarTower F E U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional T U := Module.Finite.of_restrictScalars_finite F T U
  haveI : FiniteDimensional E U := Module.Finite.of_restrictScalars_finite F E U
  have a : IsValuedEmbedding (C.comap T.val.toRingHom) (C.comap U.val.toRingHom)
      (algebraMap T U) := extends_iff_comap.mpr rfl
  have b : IsValuedEmbedding (C.comap E.val.toRingHom) (C.comap U.val.toRingHom)
      (algebraMap E U) := extends_iff_comap.mpr rfl
  have h := restrict_extension j U
  obtain ⟨e,f,_⟩ := tower_degrees (restrict_extension j T) a h inferInstance inferInstance
  obtain ⟨e',f',_⟩ := tower_degrees (restrict_extension j E) b h inferInstance inferInstance
  obtain ⟨x,y⟩ := sides _ he
  rw [x,one_mul] at e'
  rw [y,one_mul] at f'
  have le := (fundamental_inequality b inferInstance).2.2
  erw [← e',← f',e,f,mul_mul_mul_comm,← ht] at le
  have bound : finrank E U ≤ finrank F T := by
    apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := F) (M := E))
    rw [finrank_mul_finrank,mul_comm (finrank F E)]
    exact finrank_sup_le T E
  have lt := finrank_pos (R := F) (M := T)
  have one : ramificationIndex a * residueDegree a = 1 := by
    have nz := (fundamental_inequality a inferInstance).1
    haveI := nz
    letI := (residueMap a).toAlgebra
    haveI := (fundamental_inequality a inferInstance).2.1
    have ep : 0 < ramificationIndex a := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    have fp : 0 < residueDegree a := finrank_pos
    exact le_antisymm (Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact le.trans bound) lt)
      (Nat.mul_pos ep fp)
  erw [one,mul_one] at le
  change Immediate a ∧ finrank T U = finrank F E
  refine ⟨?_,Nat.eq_of_mul_eq_mul_left lt ?_⟩
  · have ea : ramificationIndex a = 1 := Nat.eq_one_of_dvd_one ⟨_,one.symm⟩
    have fa : residueDegree a = 1 := by rwa [ea,one_mul] at one
    letI := (residueMap a).toAlgebra
    exact ⟨AddMonoidHom.range_eq_top.mp (AddSubgroup.index_eq_one.mp ea),
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp fa).2⟩
  · rw [finrank_mul_finrank,← finrank_mul_finrank F E U,le_antisymm bound le,mul_comm]

variable {K : Type u} [Field K] [Algebra K F] {A : ValuationSubring K}
  (i : IsValuedEmbedding A B (algebraMap K F)) {t : F}

lemma charCases (hc : CharP (Residue B) p) : CharZero F ∨ CharP F p := by
  obtain ⟨q,hq⟩ := CharP.exists F
  by_cases z : q = 0
  · subst q
    exact .inl (CharP.charP_to_charZero F)
  have ca : CharP B q := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff F q n, ← B.subtype_injective.eq_iff (a := (n : B))]
    simp
  have ep := CharP.eq (Residue B) (CharP.of_ringHom_of_ne_zero (IsLocalRing.residue B) q z) hc
  exact .inr (ep ▸ hq)

/-- A proper intermediate field would contain a cyclic degree-p subfield. -/
lemma noWild [FiniteDimensional F L] [IsGalois F L]
    (h : ValueCoordinate i p t ∨ ResidueCoordinate i p t)
    (gp : IsPGroup p (L ≃ₐ[F] L)) (M : IntermediateField F L)
    (im : Immediate (restrict_extension j M)) : finrank F M = 1 := by
  have base : CoordinateBase i p := h.elim (·.1) (·.1)
  haveI : Fact p.Prime := ⟨base.1⟩
  haveI := gp.isNilpotent
  rcases eq_top_or_exists_le_coatom M.fixingSubgroup with e|⟨H,hm,hj⟩
  · have eq := IsGalois.fixedField_fixingSubgroup M
    rw [e,IsGalois.fixedField_top] at eq
    exact finrank_eq_one_iff.mpr eq.symm
  haveI := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hm
  let U := fixedField H
  have rank : finrank F U = p := by
    rw [finrank_eq_fixingSubgroup_index L, fixingSubgroup_fixedField]
    exact gp.isCoatom_iff_index_eq_prime.mp hm
  haveI : IsCyclic (U ≃ₐ[F] U) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank F U).trans rank)
  have le : U ≤ M := (fixedField_le hj).trans_eq (IsGalois.fixedField_fixingSubgroup M)
  have a := restrict_extension j U
  have b : IsValuedEmbedding (C.comap U.val.toRingHom) (C.comap M.val.toRingHom)
      (inclusion le).toRingHom := extends_iff_comap.mpr rfl
  obtain ⟨e,f⟩ := sides a (immediateFactors a b im).1
  exfalso
  apply base.1.ne_one
  rcases charCases (F := F) base.2.1 with hz|hc
  · rcases mixedCoordinate i p t h a rank with r|r
    · exact r.symm.trans e
    · exact r.symm.trans f
  · have d := equalCyclic i p t h a rank
    unfold DegreeEquality at d
    rw [e,f,one_mul] at d
    exact rank.symm.trans d

lemma galoisCase [FiniteDimensional F L] [IsGalois F L]
    (h : ValueCoordinate i p t ∨ ResidueCoordinate i p t)
    (E : IntermediateField F L) (he : Immediate (restrict_extension j E)) :
    finrank F E = 1 := by
  have base : CoordinateBase i p := h.elim (·.1) (·.1)
  have hh := base.2.2.2.1
  obtain ⟨P,ker,pg,_,hd,_⟩ := wildKernel j hh
  have ht := tameFixed j hh base.1 base.2.1 P ker hd
  let T := fixedField P
  let V := C.comap T.val.toRingHom
  have a := restrict_extension j T
  letI := ((algebraMap F T).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F T := IsScalarTower.of_algebraMap_eq' rfl
  have b : IsValuedEmbedding A V (algebraMap K T) := embedding_comp i a
  have ex : ∃ x : T, ValueCoordinate b p x ∨ ResidueCoordinate b p x := by
    rcases h with h|h
    · obtain ⟨x,hx,_⟩ := valueCoordinate_tame i a b p t h inferInstance ht
      exact ⟨x,.inl hx⟩
    · exact ⟨_,.inr (residueCoordinate_tame i a b p t h inferInstance ht)⟩
  obtain ⟨x,hx⟩ := ex
  have c : IsValuedEmbedding V C (algebraMap T L) := extends_iff_comap.mpr rfl
  obtain ⟨im,d⟩ := baseChange j E T he hd
  exact d.symm.trans (noWild c b hx ((pg p base.1 base.2.1).of_equiv
    (subgroupEquivAlgEquiv P)) _ im)

lemma surjImmediate {M : Type v} [Field M] {V : ValuationSubring M} {f : F →+* M}
    (a : IsValuedEmbedding B V f) (s : Function.Surjective f) : Immediate a := by
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := finiteValue_surjective V x
    obtain ⟨z,hz⟩ := s y
    have nz : z ≠ 0 := fun e => y.ne_zero (hz.symm.trans (by rw [e,map_zero]))
    refine ⟨finiteValue B (Units.mk0 z nz),?_⟩
    rw [valueMap_finiteValue]
    exact congrArg (finiteValue V) (Units.ext hz)
  · intro x
    obtain ⟨y,rfl⟩ := residue_surj V x
    obtain ⟨z,rfl⟩ := s y
    exact ⟨_,residueMap_residue a z⟩

lemma sepCase [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (h : ValueCoordinate i p t ∨ ResidueCoordinate i p t)
    (im : Immediate j) : finrank F L = 1 := by
  let Ω := AlgebraicClosure L
  let N := normalClosure F L Ω
  haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  haveI : Normal F Ω := inferInstance
  obtain ⟨V,a⟩ := exists_extension C (algebraMap L N)
  have b : IsValuedEmbedding B V (algebraMap F N) := by
    rw [IsScalarTower.algebraMap_eq F L N]
    exact embedding_comp j a
  let f := IsScalarTower.toAlgHom F L N
  let E := f.fieldRange
  let g := f.equivFieldRange
  have c : IsValuedEmbedding C (V.comap E.val.toRingHom) g.toAlgHom.toRingHom := by
    intro x y
    exact (a x y).trans ((show IsValuedEmbedding (V.comap E.val.toRingHom) V
      E.val.toRingHom from extends_iff_comap.mpr rfl) (g x) (g y)).symm
  have ie := immediateComposite j c im (surjImmediate c g.surjective)
  have eq : g.toAlgHom.toRingHom.comp (algebraMap F L) = algebraMap F E :=
    RingHom.ext fun x => g.commutes x
  have imE : Immediate (restrict_extension b E) := by
    have aux {f g : F →+* E} (e : f = g)
        {a : IsValuedEmbedding B (V.comap E.val.toRingHom) f}
        {b : IsValuedEmbedding B (V.comap E.val.toRingHom) g} : Immediate a → Immediate b := by
      subst g
      exact id
    exact aux eq ie
  exact g.toLinearEquiv.finrank_eq.trans (galoisCase b i h E imE)

/-- A p-th root outside the field would generate an immediate pure step. -/
lemma powDescent [Algebra.IsAlgebraic F L] [Fact p.Prime] [CharP F p]
    (h : ValueCoordinate i p t ∨ ResidueCoordinate i p t)
    (im : Immediate j) (x : L) (hx : x ^ p ∈ (algebraMap F L).range) :
    x ∈ (algebraMap F L).range := by
  by_contra nx
  haveI := (Algebra.charP_iff F L p).mp (inferInstance : CharP F p)
  have hp : p.Prime := Fact.out
  obtain ⟨b,hb⟩ := hx
  have irr := X_pow_sub_C_irreducible_of_prime hp (a := b) (by
    intro c e
    apply nx
    exact ⟨c,frobenius_inj L p (by change (algebraMap F L c) ^ p = x ^ p
                                   rw [← map_pow,e,hb])⟩)
  let E := F⟮x⟯
  haveI : FiniteDimensional F E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  haveI : IsPurelyInseparable F E :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem F L p).mpr ⟨1,by rw [pow_one]; exact ⟨b,hb⟩⟩
  have rank : finrank F E = p := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      ← minpoly.eq_of_irreducible_of_monic irr (by simp [hb]) (Polynomial.monic_X_pow_sub_C b hp.ne_zero),
      Polynomial.natDegree_X_pow_sub_C]
  have a := restrict_extension j E
  obtain ⟨e,f⟩ := sides a (subImmediate j im E)
  have d := (equalPure i p t h a rank).2.1
  unfold DegreeEquality at d
  rw [e,f,one_mul] at d
  exact hp.ne_one (rank.symm.trans d)

end CoordinateMaximal
open CoordinateMaximal

theorem coordinateMaximal : Laws.coordinateMaximal.{u,v} := by
  intro K _ F _ _ A B i p t h L _ _ C j alg im
  have sep (x : L) (hx : IsSeparable F x) : x ∈ (algebraMap F L).range := by
    haveI : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    haveI : Algebra.IsSeparable F F⟮x⟯ := (isSeparable_adjoin_simple_iff_isSeparable F L).mpr hx
    have d := sepCase (restrict_extension j F⟮x⟯) i h (subImmediate j im _)
    have m := mem_adjoin_simple_self F x
    rw [finrank_eq_one_iff.mp d] at m
    exact mem_bot.mp m
  intro x
  have base : CoordinateBase i p := h.elim (·.1) (·.1)
  rcases charCases (F := F) base.2.1 with hz|hc
  · exact sep x (Algebra.IsSeparable.isSeparable F x)
  haveI : Fact p.Prime := ⟨base.1⟩
  haveI := (Algebra.charP_iff F (separableClosure F L) p).mp hc
  obtain ⟨n,a,ha⟩ := IsPurelyInseparable.pow_mem (separableClosure F L) p x
  have hn := sep (x ^ p ^ n) (mem_separableClosure_iff.mp (ha ▸ a.property))
  clear ha
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ,pow_mul] at hn
    exact ih (powDescent j i h im _ hn)

end JointFoundations.FND03.Valued
