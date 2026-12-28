import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.FieldTheory.SeparablyGenerated
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankOneDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateMaximal
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Module
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private degree_one degree_trans from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
open private wildKernel cyclicChain pureChain from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
universe u v
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
namespace RankOneDegree
variable {K : Type u} [Field K] {F L : Type v} [Field F] [Field L]
  {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring L}
  {p : ℕ}

/-- Degree equality for wild steps over every finite valued extension. -/
def Steps (B : ValuationSubring F) (p : ℕ) : Prop :=
  ∀ {M : Type v} [Field M] [Algebra F M] [FiniteDimensional F M]
    {D : ValuationSubring M}, IsValuedEmbedding B D (algebraMap F M) →
    ∀ {N : Type v} [Field N] [Algebra M N] [FiniteDimensional M N]
      {V : ValuationSubring N} (j : IsValuedEmbedding D V (algebraMap M N)),
      finrank M N = p → (IsGalois M N ∧ IsCyclic (N ≃ₐ[M] N)) ∨
        IsPurelyInseparable M N → DegreeEquality j

lemma stepsOfCoordinates [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (all : ∀ {M : Type v} [Field M] [Algebra F M] {D : ValuationSubring M}
      (a : IsValuedEmbedding B D (algebraMap F M)), FiniteDimensional F M →
      letI := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
      let b : IsValuedEmbedding A D (algebraMap K M) := embedding_comp i a
      ∃ t : M, ValueCoordinate b p t ∨ ResidueCoordinate b p t) : Steps B p := by
  intro M _ _ fm D a N _ _ fn V j rank kind
  letI := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  have b : IsValuedEmbedding A D (algebraMap K M) := embedding_comp i a
  obtain ⟨t,h⟩ := all a fm
  have base : CoordinateBase b p := h.elim (·.1) (·.1)
  haveI : Fact p.Prime := ⟨base.1⟩
  rcases CoordinateMaximal.charCases (F := M) base.2.1 with hz|hc
  · rcases kind with ⟨hg,cy⟩|pure
    · obtain ⟨fi,fr,le⟩ := fundamental_inequality j fn
      letI := (residueMap j).toAlgebra
      haveI : FiniteDimensional (Residue D) (Residue V) := fr
      have re : 0 < ramificationIndex j := Nat.card_pos (α := Gamma V ⧸ (valueHom j).range)
      have rf : 0 < residueDegree j := finrank_pos
      refine le_antisymm ?_ le
      rw [rank]
      rcases mixedCoordinate b p t h j rank with e|e
      · exact e ▸ Nat.le_mul_of_pos_right (ramificationIndex j) rf
      · exact e ▸ Nat.le_mul_of_pos_left (residueDegree j) re
    · exact degree_one j (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
        (IsPurelyInseparable.bijective_algebraMap_of_isSeparable M N))
  · rcases kind with ⟨hg,cy⟩|pure
    · exact equalCyclic b p t h j rank
    · exact (equalPure b p t h j rank).2.1

variable [Algebra F L] (j : IsValuedEmbedding B C (algebraMap F L))

include j in
lemma stepsUp [FiniteDimensional F L] (s : Steps B p) : Steps C p := by
  intro M _ _ fm D a
  letI := ((algebraMap L M).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : FiniteDimensional F M := Module.Finite.trans L M
  exact @s M _ _ _ D (embedding_comp j a)

lemma chain [FiniteDimensional F L] (s : Steps B p)
    (R : IntermediateField F L → IntermediateField F L → Prop)
    (step : ∀ X Y, R X Y → Laws.CyclicStep p X Y ∨ Laws.PureStep p X Y)
    (X Y : IntermediateField F L) (start : DegreeEquality (restrict_extension j X))
    (path : Relation.ReflTransGen R X Y) : DegreeEquality (restrict_extension j Y) := by
  induction path with
  | refl => exact start
  | @tail U W _ link ih =>
    have ex : ∃ le : U ≤ W, letI := (inclusion le).toAlgebra
        finrank U W = p ∧ ((IsGalois U W ∧ IsCyclic (W ≃ₐ[U] W)) ∨ IsPurelyInseparable U W) := by
      rcases step U W link with ⟨le,r,g,c⟩|⟨le,r,h,_⟩
      · exact ⟨le,r,.inl ⟨g,c⟩⟩
      · exact ⟨le,r,.inr h⟩
    obtain ⟨le,r,kind⟩ := ex
    letI := (inclusion le).toAlgebra
    haveI : IsScalarTower F U W := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : FiniteDimensional U W := Module.Finite.right F U W
    have a : IsValuedEmbedding (C.comap U.val.toRingHom) (C.comap W.val.toRingHom)
        (algebraMap U W) := extends_iff_comap.mpr rfl
    exact degree_trans _ a _ ih (s (restrict_extension j U) a r kind)

lemma finishTop [FiniteDimensional F L]
    (d : DegreeEquality (restrict_extension j ⊤)) : DegreeEquality j := by
  have a : IsValuedEmbedding (C.comap (⊤ : IntermediateField F L).val.toRingHom) C
      (algebraMap (⊤ : IntermediateField F L) L) := extends_iff_comap.mpr rfl
  exact degree_trans _ a j d (degree_one a IntermediateField.finrank_top)

/-- Start with the fixed field of the wild kernel, then traverse the cyclic tower. -/
lemma galois [FiniteDimensional F L] [IsGalois F L]
    (hh : Henselian B) (hp : p.Prime) (hc : CharP (Residue B) p)
    (s : Steps B p) : DegreeEquality j := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,_,pg,_,d,_⟩ := wildKernel j hh
  let T := fixedField P
  have a : IsValuedEmbedding (C.comap T.val.toRingHom) C (algebraMap T L) :=
    extends_iff_comap.mpr rfl
  apply degree_trans _ a j d
  apply finishTop a
  exact chain a (stepsUp (restrict_extension j T) s) (Laws.CyclicStep p)
    (fun _ _ e => .inl e) ⊥ ⊤ (degree_one _ (finrank_eq_one_iff.mpr rfl))
    (cyclicChain ((pg p hp hc).of_equiv (subgroupEquivAlgEquiv P)) ⊤)

lemma separable [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hh : Henselian B) (hp : p.Prime) (hc : CharP (Residue B) p)
    (s : Steps B p) : DegreeEquality j := by
  let Ω := AlgebraicClosure L
  let N := normalClosure F L Ω
  haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  haveI : Normal F Ω := inferInstance
  obtain ⟨V,a⟩ := exists_extension C (algebraMap L N)
  have b : IsValuedEmbedding B V (algebraMap F N) := by
    rw [IsScalarTower.algebraMap_eq F L N]
    exact embedding_comp j a
  haveI : FiniteDimensional L N := Module.Finite.right F L N
  obtain ⟨e,f,_⟩ := tower_degrees j a b inferInstance inferInstance
  have d := galois b hh hp hc s
  refine le_antisymm ?_ (fundamental_inequality j inferInstance).2.2
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := L) (M := N))
  calc
    _ = finrank F N := finrank_mul_finrank F L N
    _ = _ := d
    _ = (ramificationIndex j * residueDegree j) *
        (ramificationIndex a * residueDegree a) := by rw [e,f,mul_mul_mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (fundamental_inequality a inferInstance).2.2

/-- Separate off the maximal separable subextension before handling pure steps. -/
lemma defectlessOfSteps (hh : Henselian B) (hp : p.Prime) (hc : CharP (Residue B) p)
    (s : Steps B p) : Defectless B := by
  intro M _ _ D a fm
  let E : IntermediateField F M := ⊤
  let S := (separableClosure F E).map E.val
  haveI : Algebra.IsSeparable F S :=
    AlgEquiv.Algebra.isSeparable ((separableClosure F E).equivMap E.val)
  have path : Relation.ReflTransGen (Laws.PureStep p) S E := by
    simpa using pureChain (⊥ : IntermediateField F M) E hp hc
  apply finishTop a
  exact chain a s (Laws.PureStep p) (fun _ _ e => .inr e) S E
    (separable (restrict_extension a S) hh hp hc s) path

open private transUp saturated closedResidue notBoth rrPos sidesTower hensImmediate
  hensModel moveHenselization pullEmbedding from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

section Parameters
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

/-- Saturation makes the finitely generated quotient free over the integers. -/
lemma valueParameter [IsAlgClosed K] (fg : AddGroup.FG (Gamma B ⧸ (valueHom i).range))
    (r : rationalRank i = 1) :
    ∃ t : Fˣ, ValueTranscendental i t ∧
      ∀ g : Gamma B, ∃ n : ℤ, g - n • finiteValue B t ∈ (valueHom i).range := by
  let D := (valueHom i).range
  let Q := Gamma B ⧸ D
  haveI : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr fg
  haveI : Module.IsTorsionFree ℤ Q := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro n x hx
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D x
    rw [← map_zsmul] at hx
    have m : n • g ∈ D := (QuotientAddGroup.eq_zero_iff _).mp hx
    refine or_iff_not_imp_left.mpr fun hn => (QuotientAddGroup.eq_zero_iff _).mpr ?_
    apply saturated i g n.natAbs (Int.natAbs_pos.mpr hn)
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
    rcases abs_choice n with e|e
    · rwa [e]
    · rw [e,neg_smul]; exact D.neg_mem m
  have rank : Module.rank ℤ Q = 1 := by
    change Module.rank ℚ (TensorProduct ℤ ℚ Q) = 1 at r
    simpa [Module.rank_baseChange] using r
  obtain ⟨x,hx,gen⟩ := rank_eq_one_iff.mp rank
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D x
  obtain ⟨t,rfl⟩ := finiteValue_surjective B g
  refine ⟨t,⟨t.ne_zero,fun n hn h => hx ((QuotientAddGroup.eq_zero_iff _).mpr
    (saturated i _ n hn (by simpa using h)))⟩,?_⟩
  intro y
  obtain ⟨n,e⟩ := gen (QuotientAddGroup.mk' D y)
  refine ⟨n,(QuotientAddGroup.eq_zero_iff (N := D) _).mp ?_⟩
  change QuotientAddGroup.mk' D (y - n • finiteValue B t) = 0
  rw [map_sub,map_zsmul,e,sub_self]

end Parameters

open private fgQuot fgField from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect

def FiniteSides [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F)) : Prop :=
  AddGroup.FG (Gamma B ⧸ (valueHom i).range) ∧
    (letI := (residueMap i).toAlgebra
     (⊤ : IntermediateField (Residue A) (Residue B)).FG)

section Transfer
variable [Algebra K F] [Algebra K L] [IsScalarTower K F L]
    (i : IsValuedEmbedding A B (algebraMap K F))
    (k : IsValuedEmbedding A C (algebraMap K L))

include j in
/-- Finite value index and finite residue degree preserve finite generation on both sides. -/
lemma finiteSidesUp (fg : FiniteSides i) (fi : (valueHom j).range.FiniteIndex)
    (fr : letI := (residueMap j).toAlgebra
          FiniteDimensional (Residue B) (Residue C)) : FiniteSides k := by
  obtain ⟨v,r⟩ := sidesTower i j k
  letI := (residueMap i).toAlgebra
  letI := (residueMap j).toAlgebra
  letI := (residueMap k).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' r
  constructor
  · let D := (valueHom i).range
    let q := QuotientAddGroup.mk' D
    choose f hf using QuotientAddGroup.mk'_surjective D
    obtain ⟨S,gen,fin⟩ := AddGroup.fg_iff.mp fg.1
    let X := (valueHom j ∘ f) '' S
    let T := (valueHom k).range ⊔ AddSubgroup.closure X
    have sub : D ≤ T.comap (valueHom j) := by
      rintro _ ⟨a,rfl⟩
      exact (show (valueHom k).range ≤ T from le_sup_left) ⟨a,congrFun v a⟩
    let m := QuotientAddGroup.map D T (valueHom j) sub
    have ker : ⊤ ≤ m.ker := by
      rw [← gen]
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change m x = 0
      rw [← hf x]
      apply (QuotientAddGroup.eq_zero_iff (N := T) (valueHom j (f x))).mpr
      exact (show AddSubgroup.closure X ≤ T from le_sup_right)
        (AddSubgroup.subset_closure ⟨x,hx,rfl⟩)
    apply fgQuot _ (valueHom j).range X (fin.image _)
    rintro _ ⟨g,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mp (show m (q g) = 0 from ker trivial)
  · obtain ⟨X,hX,e⟩ := fg_def.mp fg.2
    let a := IsScalarTower.toAlgHom (Residue A) (Residue B) (Residue C)
    apply fgField (S := Residue B) (a '' X) (hX.image _)
    intro x
    rw [← adjoin_map,e]
    exact ⟨x,mem_top,rfl⟩

end Transfer

section
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

lemma dichotomy (td : Algebra.trdeg K F = 1) (nd : NoTranscendenceDefect i) :
    letI := (residueMap i).toAlgebra
    rationalRank i = 1 ∨ Algebra.trdeg (Residue A) (Residue B) = 1 := by
  letI := (residueMap i).toAlgebra
  change Algebra.trdeg K F = rationalRank i + Algebra.trdeg (Residue A) (Residue B) at nd
  rw [td] at nd
  by_cases z : rationalRank i = 0
  · exact .inr (by simpa [z] using nd.symm)
  exact .inl (le_antisymm ((le_self_add).trans_eq nd.symm)
    (Cardinal.one_le_iff_pos.mpr (pos_of_ne_zero z)))

lemma residueParameter [IsAlgClosed K] (fg : FiniteSides i)
    (tr : letI := (residueMap i).toAlgebra
          Algebra.trdeg (Residue A) (Residue B) = 1) :
    letI := (residueMap i).toAlgebra
    ∃ t : F, ResidueTranscendental i t ∧
      FiniteDimensional (Residue A)⟮residue B t⟯ (Residue B) ∧
      Algebra.IsSeparable (Residue A)⟮residue B t⟯ (Residue B) := by
  letI := (residueMap i).toAlgebra
  haveI := residue_isAlgClosed A
  haveI := fg_top_iff.mp fg.2
  obtain ⟨s,h,sep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField (Residue A) (Residue B)
  have card : s.card = 1 := by
    have e := h.cardinalMk_eq_trdeg.trans tr
    simpa using e
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp card
  have ta : Transcendental (Residue A) a := h.1.transcendental ⟨a,by simp [ha]⟩
  obtain ⟨t,rfl⟩ := residue_surj B a
  refine ⟨t,⟨(residue_ne_zero_iff B t).mp ta.ne_zero,ta⟩,?_⟩
  haveI := Algebra.EssFiniteType.of_comp (Residue A) (adjoin (Residue A) (s : Set (Residue B))) (Residue B)
  have fd : FiniteDimensional (adjoin (Residue A) (s : Set (Residue B))) (Residue B) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  subst s
  rw [← Finset.coe_singleton]
  exact ⟨fd,sep⟩

end

section Parameter
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

lemma parameterBase [IsAlgClosed K] (hp : p.Prime) (hc : CharP (Residue B) p)
    (hh : Henselian B) (hr : valuationRank B = 1) (td : Algebra.trdeg K F = 1)
    {t : F} (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    CoordinateBase i p := by
  letI := (residueMap i).toAlgebra
  refine ⟨hp,hc,inferInstance,hh,hr,td,le_antisymm ?_ (Gauss.inequality i)⟩
  rw [td]
  apply Cardinal.one_le_iff_pos.mpr
  rcases ht with ⟨hn,h⟩|h
  · have ne := h 1 Nat.one_pos
    rw [one_smul] at ne
    exact lt_of_lt_of_le (rrPos i ne) le_self_add
  · have pos : 0 < Algebra.trdeg (Residue A) (Residue B) := by
      refine pos_of_ne_zero fun e => h.2 ?_
      exact (trdeg_eq_zero_iff.mp e).isAlgebraic _
    exact lt_of_lt_of_le pos le_add_self

lemma parameterAlgebraic [IsAlgClosed K] (td : Algebra.trdeg K F = 1)
    {t : F} (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    Algebra.IsAlgebraic K⟮t⟯ F := by
  have tr : Transcendental K t := by
    intro alg
    haveI := isAlgebraic_adjoin_simple alg.isIntegral
    obtain ⟨x,ex⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := K⟮t⟯)).2 ⟨t,mem_adjoin_simple_self K t⟩
    have et : algebraMap K F x = t := congrArg Subtype.val ex
    rw [← et] at ht
    rcases ht with ⟨hn,h⟩|h
    · have nx : x ≠ 0 := fun e => hn (by rw [e,map_zero])
      apply h 1 Nat.one_pos
      rw [one_smul]
      refine ⟨finiteValue A (Units.mk0 x nx),?_⟩
      exact (valueMap_finiteValue i _).trans (congrArg _ (Units.ext rfl))
    · letI := (residueMap i).toAlgebra
      apply h.2
      rw [← residueMap_residue i]
      exact isAlgebraic_algebraMap (A := Residue B) (residue A x)
  have ai : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr tr
  have tb := ai.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [td])
  have e : Set.range (fun _ : Unit => t) = {t} := by ext; simp
  have h := tb.isAlgebraic_field
  rw [e] at h
  exact h

variable [Algebra K L] [IsScalarTower K F L] (k : IsValuedEmbedding A C (algebraMap K L))

include i j in
lemma baseUp [IsAlgClosed K] [Algebra.IsAlgebraic F L]
    (hp : p.Prime) (hc : CharP (Residue B) p) (hr : valuationRank B = 1)
    (td : Algebra.trdeg K F = 1) (nd : NoTranscendenceDefect i)
    (fg : FiniteSides i) (hh : Henselian C) : CoordinateBase k p := by
  letI := (residueMap i).toAlgebra
  letI := (residueMap j).toAlgebra
  letI := (residueMap k).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower i j k).2
  have ch := (Algebra.charP_iff (Residue B) (Residue C) p).mp hc
  have tr : Algebra.trdeg K L = 1 := by
    rw [← trdeg_add_eq K F, trdeg_eq_zero (R := F), add_zero,td]
  have rank := (algebraicRank j).trans hr
  rcases dichotomy i td nd with r|r
  · obtain ⟨t,ht,_⟩ := valueParameter i fg.1 r
    exact parameterBase k hp ch hh rank tr (.inl (transUp i j k ht))
  · obtain ⟨t,ht,_⟩ := residueParameter i fg r
    apply parameterBase k hp ch hh rank tr (t := algebraMap F L t)
    right
    refine ⟨?_,?_⟩
    · rw [← (side_embeddings j).2.2.2.2.2.2.1,ht.1]
      exact congrArg WithTop.some (side_embeddings j).2.2.1
    · rw [← residueMap_residue j]
      let f := IsScalarTower.toAlgHom (Residue A) (Residue B) (Residue C)
      exact fun e => ht.2 ((isAlgebraic_algHom_iff f f.injective).mp e)
end Parameter

lemma hensInside {E : Type v} [Field E] [Algebra E F] (hh : Henselian B) :
    ∃ H : IntermediateField E F,
      IsHenselization.{v,v,v} (B.comap (algebraMap E F)) (B.comap (algebraMap H F)) := by
  let U := B.comap (algebraMap E F)
  have w : IsValuedEmbedding U B (algebraMap E F) := extends_iff_comap.mpr rfl
  obtain ⟨M,_,_,V,h,_⟩ := hensModel U
  obtain ⟨g,⟨hg,eg⟩,_⟩ := h.extend_unique hh w
  let H : IntermediateField E F :=
    { g.fieldRange with algebraMap_mem' := fun z => ⟨algebraMap E M z,DFunLike.congr_fun eg z⟩ }
  let a := g.codRestrict H (fun x => ⟨x,rfl⟩)
  have sa : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := show (y : F) ∈ g.fieldRange from y.property
    exact ⟨x,Subtype.ext hx⟩
  have ha := pullEmbedding hg (Gauss.incl B H) a (fun _ => rfl)
  exact ⟨H,moveHenselization h (RingHom.id E) a (fun z => ⟨z,rfl⟩) sa (embedding_id U) ha
    (fun x => Subtype.ext (DFunLike.congr_fun eg x))⟩

section Rational
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

lemma rationalResidue {t : F} (ht : ResidueTranscendental i t) :
    letI := (residueMap i).toAlgebra
    residue B '' (K⟮t⟯ : Set F) = ((Residue A)⟮residue B t⟯ : Set (Residue B)) := by
  letI := (residueMap i).toAlgebra
  let x : Empty → Fˣ := Empty.elim
  let y : Unit → F := fun _ => t
  have ai : Gauss.Independent i x y :=
    ⟨linearIndependent_empty_type,algebraicIndependent_unique_type_iff.mpr ht.2⟩
  have e : Set.range (Gauss.family x y) = {t} := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      cases a with
      | inl a => exact a.elim
      | inr a => rfl
    · rintro rfl
      exact ⟨.inr (),rfl⟩
  have r : Set.range (residue B ∘ y) = {residue B t} := by ext; simp [y,eq_comm]
  have h := (Gauss.sides i x y ai).2
  rw [e,r] at h
  exact h

lemma hensResidue {t : F} (ht : ResidueTranscendental i t)
    (H : IntermediateField K⟮t⟯ F)
    (h : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) (B.comap (algebraMap H F))) :
    letI := (residueMap i).toAlgebra
    Set.range (residueMap (Gauss.incl B H)) =
      ((Residue A)⟮residue B t⟯ : Set (Residue B)) := by
  letI := (residueMap i).toAlgebra
  let E := K⟮t⟯
  rw [← rationalResidue i ht]
  have a := Gauss.incl B H
  have b := Gauss.incl B E
  have eq := (side_comp h.2.1 a b).2
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (hensImmediate h).2 y
    obtain ⟨w,rfl⟩ := residue_surj _ x
    exact ⟨w,w.property,(residueMap_residue b w).symm.trans (DFunLike.congr_fun eq _)⟩
  · rintro ⟨x,hx,rfl⟩
    let w : E := ⟨x,hx⟩
    exact ⟨_,(DFunLike.congr_fun eq _).symm.trans (residueMap_residue b w)⟩

end Rational

open private sideSurj liftGenerator from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

lemma rationalCoordinate [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (b : CoordinateBase i p) {t : F} (ht : ResidueTranscendental i t)
    (h : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B) :
    ResidueCoordinate i p t := by
  let E := K⟮t⟯
  let H : IntermediateField E F := ⊤
  let V := B.comap (algebraMap H F)
  have a : IsValuedEmbedding V B (algebraMap H F) := Gauss.incl B H
  have sa : Function.Surjective (algebraMap H F) := fun x => ⟨⟨x,mem_top⟩,rfl⟩
  let g := (RingHom.id F).codRestrict H (fun _ => mem_top)
  have hg : IsValuedEmbedding B V g := pullEmbedding (embedding_id B) a g (fun _ => rfl)
  have hh : IsHenselization.{v,v,v} (B.comap (algebraMap E F)) V :=
    moveHenselization h (RingHom.id E) g (fun z => ⟨z,rfl⟩) (fun z => ⟨z,rfl⟩)
      (embedding_id _) hg (fun _ => rfl)
  have im := sideSurj a sa
  letI := (residueMap a).toAlgebra
  have sep : Algebra.IsSeparable (Residue V) (Residue B) := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := im.2 x
    exact isSeparable_algebraMap (F := Residue V) y
  haveI : FiniteDimensional H F := Module.Finite.of_surjective
    (Algebra.linearMap H F) sa
  have d := degree_one a IntermediateField.finrank_top
  have e := (CoordinateMaximal.sides a im).1
  exact ⟨b,ht,H,hh,liftGenerator a b.2.2.2.1 e d sep,inferInstance,a,e,d,sep,
    hensResidue i ht H hh⟩

section Inside
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
  {t : F} (H : IntermediateField K⟮t⟯ F)

lemma changeParameter
    (h : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) (B.comap (algebraMap H F)))
    (s : H) (es : (s : F) = t) :
    let V := B.comap (algebraMap H F)
    IsHenselization.{v,v,v} (V.comap (algebraMap K⟮s⟯ H)) V := by
  let E := K⟮t⟯
  let D := K⟮s⟯
  haveI : IsScalarTower K H F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := IsScalarTower.toAlgHom K H F
  have eq : D.map f = E := by
    unfold D E
    rw [adjoin_map,Set.image_singleton,show f s = t from es]
  let a := (algebraMap E H).codRestrict D (by
    intro z
    have mem : (z : F) ∈ D.map f := eq.symm ▸ z.property
    obtain ⟨x,hx,ex⟩ := mem
    exact (show x = algebraMap E H z from f.injective ex) ▸ hx)
  have sa : Function.Surjective a := by
    intro y
    have mem : f y ∈ E := eq ▸ (show f y ∈ D.map f from ⟨y,y.property,rfl⟩)
    exact ⟨⟨f y,mem⟩,rfl⟩
  have ha := pullEmbedding h.2.1 (Gauss.incl (B.comap (algebraMap H F)) D) a (fun _ => rfl)
  exact moveHenselization h a (RingHom.id H) sa (fun z => ⟨z,rfl⟩) ha (embedding_id _) (fun _ => rfl)

end Inside

section Down
variable [Algebra K F] [Algebra K L] [IsScalarTower K F L]
    (i : IsValuedEmbedding A B (algebraMap K F))
    (k : IsValuedEmbedding A C (algebraMap K L))

include j k in
lemma parameterDown {s : F} :
    (ValueTranscendental k (algebraMap F L s) → ValueTranscendental i s) ∧
    (ResidueTranscendental k (algebraMap F L s) → ResidueTranscendental i s) := by
  obtain ⟨v,r⟩ := sidesTower i j k
  constructor
  · rintro ⟨hn,h⟩
    have ns : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    refine ⟨ns,?_⟩
    rintro n hn' ⟨g,hg⟩
    apply h n hn'
    refine ⟨g,(congrFun v g).trans ?_⟩
    change valueHom j (valueHom i g) = _
    rw [hg,map_nsmul,show valueHom j _ = _ from valueMap_finiteValue j (Units.mk0 s ns)]
    exact congrArg (fun z : Lˣ => n • finiteValue C z) (Units.ext rfl)
  · letI := (residueMap i).toAlgebra
    letI := (residueMap j).toAlgebra
    letI := (residueMap k).toAlgebra
    haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' r
    intro h
    have tr : Transcendental (Residue A) (residue B s) := by
      let f := IsScalarTower.toAlgHom (Residue A) (Residue B) (Residue C)
      intro e
      apply h.2
      rw [← residueMap_residue j]
      exact (isAlgebraic_algHom_iff f f.injective).mpr e
    exact ⟨(residue_ne_zero_iff B s).mp tr.ne_zero,tr⟩

include j k in
lemma baseDown [Algebra.IsAlgebraic F L] (b : CoordinateBase k p) (hh : Henselian B)
    {s : F} (hs : ValueTranscendental i s ∨ ResidueTranscendental i s) : CoordinateBase i p := by
  obtain ⟨hp,hc,ha,_,hr,td,_⟩ := b
  letI := (residueMap j).toAlgebra
  rw [← trdeg_add_eq K F, trdeg_eq_zero (R := F), add_zero] at td
  exact parameterBase i hp ((Algebra.charP_iff (Residue B) (Residue C) p).mpr hc) hh
    ((algebraicRank j).symm.trans hr) td hs
end Down

/-- The chosen value generates modulo constants, so the extension of the rational
    henselization is immediate and hence trivial. -/
lemma valueCase [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (b : CoordinateBase i p) (t : Fˣ) (ht : ValueTranscendental i t)
    (gen : ∀ g : Gamma B, ∃ n : ℤ, g - n • finiteValue B t ∈ (valueHom i).range) :
    ValueCoordinate i p t := by
  haveI := b.2.2.1
  let E := K⟮(t : F)⟯
  obtain ⟨H,h⟩ := hensInside (E := E) b.2.2.2.1
  haveI := parameterAlgebraic i b.2.2.2.2.2.1 (.inl ht)
  haveI : Algebra.IsAlgebraic H F := Algebra.IsAlgebraic.tower_top (K := E) H
  haveI : IsScalarTower K H F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := B.comap (algebraMap H F)
  have a : IsValuedEmbedding V B (algebraMap H F) := Gauss.incl B H
  have c : IsValuedEmbedding A V (algebraMap K H) := restrict_extension i (H.restrictScalars K)
  let s := algebraMap E H ⟨t,mem_adjoin_simple_self K (t : F)⟩
  have hs := (parameterDown a c i (s := s)).1 ht
  have bs := baseDown a c i b h.2.2.1 (.inl hs)
  have vs : ValueCoordinate c p s := ⟨bs,hs,changeParameter H h s rfl⟩
  have im : Immediate a := by
    obtain ⟨v,r⟩ := sidesTower c a i
    constructor
    · have mem : finiteValue B t ∈ (valueHom a).range := by
        let z := Units.mk0 s hs.choose
        exact ⟨finiteValue V z,(valueMap_finiteValue a z).trans
          (congrArg (finiteValue B) (Units.ext rfl))⟩
      intro g
      obtain ⟨n,x,hx⟩ := gen g
      have sub : g - n • finiteValue B t ∈ (valueHom a).range :=
        ⟨valueHom c x,(congrFun v x).symm.trans hx⟩
      exact (sub_add_cancel g (n • finiteValue B t)) ▸
        (valueHom a).range.add_mem sub ((valueHom a).range.zsmul_mem mem n)
    · intro x
      obtain ⟨y,rfl⟩ := closedResidue i b ht x
      exact ⟨_,(DFunLike.congr_fun r y).symm⟩
  have sur := coordinateMaximal c p s (.inl vs) F B a inferInstance im
  exact ⟨b,ht,moveHenselization h (RingHom.id E) (algebraMap H F)
    (fun z => ⟨z,rfl⟩) sur (embedding_id _) a (fun _ => rfl)⟩

lemma finiteSepOfRange {R S T : Type*} [Field R] [Field S] [Field T]
    [Algebra R T] [Algebra S T] (D : IntermediateField R T)
    (e : Set.range (algebraMap S T) = (D : Set T))
    (fd : FiniteDimensional D T) (sep : Algebra.IsSeparable D T) :
    FiniteDimensional S T ∧ Algebra.IsSeparable S T := by
  let a := (algebraMap S T).codRestrict D
    (fun s => show algebraMap S T s ∈ (D : Set T) by rw [← e]; exact ⟨s,rfl⟩)
  have sa : Function.Surjective a := by
    intro x
    obtain ⟨y,ey⟩ := show (x : T) ∈ Set.range (algebraMap S T) by rw [e]; exact x.property
    exact ⟨y,Subtype.ext ey⟩
  letI := a.toAlgebra
  haveI : IsScalarTower S D T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional S D := Module.Finite.of_surjective (Algebra.linearMap S D) sa
  haveI : Algebra.IsSeparable S D := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := sa x
    exact isSeparable_algebraMap (F := S) y
  exact ⟨Module.Finite.trans D T, Algebra.IsSeparable.trans S D T⟩

section Lift
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

include i in
lemma unramifiedLift [Algebra.IsAlgebraic F L] {t : F} (ht : ResidueCoordinate i p t)
    (hh : Henselian C) (e : ramificationIndex j = 1)
    (f : letI := (residueMap j).toAlgebra
         FiniteDimensional (Residue B) (Residue C) ∧ Algebra.IsSeparable (Residue B) (Residue C)) :
    (∃ x : L, F⟮x⟯ = ⊤) ∧ FiniteDimensional F L ∧ DegreeEquality j := by
  letI := (residueMap j).toAlgebra
  obtain ⟨fd,sep⟩ := f
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (Residue B) (Residue C)
  obtain ⟨_,_,_,x,hx,_,hu⟩ := lift_minimal_residue j a hh (Algebra.IsSeparable.isSeparable _ _)
  let M := F⟮(x : L)⟯
  let V := C.comap (algebraMap M L)
  obtain ⟨fm,_,b,eb,fb,c,rc⟩ := hu
  have d : DegreeEquality b := by unfold DegreeEquality; rw [eb,fb,one_mul]
  letI : Algebra (Residue B) (Residue V) := (residueMap b).toAlgebra
  letI : Algebra (Residue V) (Residue C) := (residueMap c).toAlgebra
  haveI : IsScalarTower (Residue B) (Residue V) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower b c j).2
  have sb : Algebra.IsSeparable (Residue B) (Residue V) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (Residue B) (Residue V) (Residue C)
  have tame : FiniteTameConditions b :=
    ⟨by rw [eb]; exact Nat.coprime_one_left _,sb,d⟩
  letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq' rfl
  have k : IsValuedEmbedding A V (algebraMap K M) := embedding_comp i b
  have hm := residueCoordinate_tame i b k p t ht fm tame
  have im : Immediate c := by
    constructor
    · intro g
      obtain ⟨y,hy⟩ := AddMonoidHom.range_eq_top.mp (AddSubgroup.index_eq_one.mp e) g
      exact ⟨_,(congrFun (sidesTower b c j).1 y).symm.trans hy⟩
    · rw [hx,ha] at rc
      exact Set.range_eq_univ.mp rc
  haveI : Algebra.IsAlgebraic M L := Algebra.IsAlgebraic.tower_top (K := F) M
  have sur := coordinateMaximal k p _ (.inr hm) L C c inferInstance im
  have top : M = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨z,rfl⟩ := sur y
    exact z.property
  haveI : FiniteDimensional M L := Module.Finite.of_surjective (Algebra.linearMap M L) sur
  have dc := degree_one (show IsValuedEmbedding V C (algebraMap M L) from c)
    (finrank_eq_one_iff_eq_top.mpr top)
  exact ⟨⟨x,top⟩,Module.Finite.trans M L,degree_trans b _ j d dc⟩

end Lift

open private residueIndex from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

/-- Lift a separating residue parameter and compare with the unramified extension
    of the corresponding rational henselization. -/
lemma residueCase [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (b : CoordinateBase i p) (t : F) (ht : ResidueTranscendental i t)
    (f : letI := (residueMap i).toAlgebra
         FiniteDimensional (Residue A)⟮residue B t⟯ (Residue B) ∧
         Algebra.IsSeparable (Residue A)⟮residue B t⟯ (Residue B)) :
    ResidueCoordinate i p t := by
  haveI := b.2.2.1
  letI := (residueMap i).toAlgebra
  let E := K⟮t⟯
  obtain ⟨H,h⟩ := hensInside (E := E) b.2.2.2.1
  haveI := parameterAlgebraic i b.2.2.2.2.2.1 (.inr ht)
  haveI : Algebra.IsAlgebraic H F := Algebra.IsAlgebraic.tower_top (K := E) H
  haveI : IsScalarTower K H F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := B.comap (algebraMap H F)
  have a : IsValuedEmbedding V B (algebraMap H F) := Gauss.incl B H
  have c : IsValuedEmbedding A V (algebraMap K H) := restrict_extension i (H.restrictScalars K)
  let s := algebraMap E H ⟨t,mem_adjoin_simple_self K t⟩
  have hs := (parameterDown a c i (s := s)).2 ht
  have bs := baseDown a c i b h.2.2.1 (.inr hs)
  have rs := rationalCoordinate c bs hs (changeParameter H h s rfl)
  have e := residueIndex c a i b (t := s) ht
  have r := hensResidue i ht H h
  letI := (residueMap a).toAlgebra
  have g := finiteSepOfRange (S := Residue V) (Residue A)⟮residue B t⟯ r f.1 f.2
  obtain ⟨gen,fd,d⟩ := unramifiedLift a c rs b.2.2.2.1 e g
  exact ⟨b,ht,H,h,gen,fd,a,e,d,g.2,r⟩

lemma classify [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (b : CoordinateBase i p) (fg : FiniteSides i) :
    ∃ t : F, ValueCoordinate i p t ∨ ResidueCoordinate i p t := by
  haveI := b.2.2.1
  rcases dichotomy i b.2.2.2.2.2.1 b.2.2.2.2.2.2 with r|r
  · obtain ⟨t,h,g⟩ := valueParameter i fg.1 r
    exact ⟨t,.inl (valueCase i b t h g)⟩
  · obtain ⟨t,h,g⟩ := residueParameter i fg r
    exact ⟨t,.inr (residueCase i b t h g)⟩

lemma classifyFinite [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (b : CoordinateBase i p) (fg : FiniteSides i) :
    ∀ {M : Type v} [Field M] [Algebra F M] {D : ValuationSubring M}
      (a : IsValuedEmbedding B D (algebraMap F M)), FiniteDimensional F M →
      letI := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
      let c : IsValuedEmbedding A D (algebraMap K M) := embedding_comp i a
      ∃ t : M, ValueCoordinate c p t ∨ ResidueCoordinate c p t := by
  intro M _ _ D a fm
  letI := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' rfl
  have c : IsValuedEmbedding A D (algebraMap K M) := embedding_comp i a
  obtain ⟨hp,hc,ha,hh,hr,td,nd⟩ := b
  obtain ⟨fi,fr,_⟩ := fundamental_inequality a fm
  exact classify c (baseUp a i c hp hc hr td nd fg (henselian_algebraic hh a))
    (finiteSidesUp a i c fg fi fr)

end RankOneDegree

open RankOneDegree
open private hensImmediate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
theorem rankOneDegree : Laws.rankOneDegree.{u,v} := by
  intro K _ _ F H _ _ _ _ A B C i p hp hc hr fg td nd h
  letI := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F H := IsScalarTower.of_algebraMap_eq' rfl
  haveI := h.1
  have j : IsValuedEmbedding B C (algebraMap F H) := h.2.1
  have k : IsValuedEmbedding A C (algebraMap K H) := embedding_comp i j
  have sides : FiniteSides i := finiteSides i fg nd
  have b := baseUp j i k hp hc hr td nd sides h.2.2.1
  have im : Immediate j := hensImmediate h
  have fi : (valueHom j).range.FiniteIndex :=
    ⟨ne_of_eq_of_ne (CoordinateMaximal.sides j im).1 one_ne_zero⟩
  letI := (residueMap j).toAlgebra
  have fr : FiniteDimensional (Residue B) (Residue C) :=
    Module.Finite.of_surjective (Algebra.linearMap (Residue B) (Residue C)) im.2
  have sh := finiteSidesUp j i k sides fi fr
  exact ⟨classify k b sh,classifyFinite k b sh,
    defectlessOfSteps h.2.2.1 hp b.2.1 (stepsOfCoordinates k (classifyFinite k b sh))⟩

end JointFoundations.FND03.Valued
