import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EmbedFinite
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SeparatingBasis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DegreeEquality
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField
universe u v w
open private hensModel sidesTower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private finite_composite immediate_one from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

namespace FiniteEmbedding

variable {E F H M : Type v} [Field E] [Field F] [Field H] [Field M]
    {L : Type w} [Field L] {U : ValuationSubring E} {V : ValuationSubring F}
    {W : ValuationSubring H} {Z : ValuationSubring M} {C : ValuationSubring L}

/-- Lift a primitive residue generator. The extension above the lift is immediate,
so defectlessness of the finite intermediate field forces degree one. -/
private lemma finish [Algebra M H] [FiniteDimensional M H]
    (j : IsValuedEmbedding Z W (algebraMap M H))
    (hz : Henselian Z) (dz : Defectless Z) (hw : Henselian W) (hc : Henselian C)
    (sv : Function.Surjective (valueMap j))
    (sep : let := (residueMap j).toAlgebra
           Algebra.IsSeparable (Residue Z) (Residue W))
    (f : M →+* L) (hf : IsValuedEmbedding Z C f)
    (g : Gamma W →+ Gamma C) (r : Residue W →+* Residue C)
    (sg : StrictMono g)
    (hv : ∀ z, WithTop.map g (value W (algebraMap M H z)) = value C (f z))
    (hr : ∀ z, r (residue W (algebraMap M H z)) = residue C (f z)) :
    ∃ l : H →+* L, (∀ z, l (algebraMap M H z) = f z) ∧
      (∀ z, WithTop.map g (value W z) = value C (l z)) ∧
      (∀ z, r (residue W z) = residue C (l z)) := by
  let := (residueMap j).toAlgebra
  have : Algebra.IsSeparable (Residue Z) (Residue W) := sep
  have : FiniteDimensional (Residue Z) (Residue W) := (fundamental_inequality j inferInstance).2.1
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (Residue Z) (Residue W)
  obtain ⟨x,hx,l,el,vl,rl,_,_⟩ := extend_residue_embedding j f hf r g hw hc sg hv hr a
    (.inr (Algebra.IsSeparable.isSeparable _ _))
  let N := M⟮(x : H)⟯
  have b := restrict_extension j N
  have c : IsValuedEmbedding (W.comap N.val.toRingHom) W (algebraMap N H) := Gauss.incl W N
  have eq := sidesTower b c j
  have im : Immediate c := by
    constructor
    · intro d
      obtain ⟨t,rfl⟩ := sv d
      exact ⟨_,(congrFun eq.1 t).symm⟩
    · let P : IntermediateField (Residue Z) (Residue W) :=
        { (residueMap c).fieldRange with
          algebraMap_mem' := fun t => ⟨residueMap b t,(DFunLike.congr_fun eq.2 t).symm⟩ }
      have all : ⊤ ≤ P := by
        rw [← ha,adjoin_simple_le_iff]
        let y : N := ⟨x,mem_adjoin_simple_self M _⟩
        refine ⟨residue _ y,?_⟩
        rw [residueMap_residue]
        exact (residue_integral W x).trans hx
      exact fun d => all (show d ∈ (⊤ : IntermediateField (Residue Z) (Residue W)) from trivial)
  have deg := defectless_finite b inferInstance hz dz H W c inferInstance
  obtain ⟨e,d⟩ := immediate_one c im
  change Module.finrank N H = ramificationIndex c * residueDegree c at deg
  rw [e,d,one_mul] at deg
  let h := RingEquiv.ofBijective (algebraMap N H)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp deg)
  refine ⟨l.comp h.symm.toRingHom,?_,?_,?_⟩
  · intro z
    exact (congrArg l (h.symm_apply_apply (algebraMap M N z))).trans (el z)
  · intro z
    obtain ⟨y,rfl⟩ := h.surjective z
    exact (vl y).trans (congrArg (fun t => value C (l t)) (h.symm_apply_apply y).symm)
  · intro z
    obtain ⟨y,rfl⟩ := h.surjective z
    exact (rl y).trans (congrArg (fun t => residue C (l t)) (h.symm_apply_apply y).symm)


/-- The compositum of M = Eʰ and F inside H = Fʰ is finite over M. It is
henselian, hence the inclusion into H is onto by uniqueness for H. -/
private lemma finiteHens [Algebra E F] [Algebra E M] [Algebra E H] [Algebra F H]
    [Algebra M H] [IsScalarTower E F H] [IsScalarTower E M H] [FiniteDimensional E F]
    (hh : IsHenselization.{v,v,v} V W)
    (j : IsValuedEmbedding Z W (algebraMap M H)) (hz : Henselian Z) :
    FiniteDimensional M H := by
  have := hh.1
  have := Algebra.IsAlgebraic.trans E F H
  have := Algebra.IsAlgebraic.tower_top (K := E) M (A := H)
  let σ := IsScalarTower.toAlgHom E F H
  let N := adjoin M (Set.range σ)
  have : FiniteDimensional M N := finite_composite (H := M) σ
  let R := W.comap N.val.toRingHom
  have hR : Henselian R := henselian_algebraic hz (restrict_extension j N)
  let f := (algebraMap F H).codRestrict N (fun x =>
    subset_adjoin M (Set.range σ) (Set.mem_range_self x))
  have hf : IsValuedEmbedding V R f := extends_iff_comap.mpr
    (show W.comap (algebraMap F H) = V from extends_iff_comap.mp hh.2.1)
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.extend_unique hR hf
  have id : N.val.toRingHom.comp g = RingHom.id H := by
    apply (hh.extend_unique hh.2.2.1 hh.2.1).unique
    · exact ⟨embedding_comp hg (Gauss.incl W N),by rw [RingHom.comp_assoc,eg]; rfl⟩
    · exact ⟨embedding_id W,rfl⟩
  exact Module.Finite.of_surjective N.val.toLinearMap (fun y => ⟨g y,DFunLike.congr_fun id y⟩)

private lemma vmap {K D : Type*} [Field K] [Field D]
    {A : ValuationSubring K} {B : ValuationSubring D} {f : K →+* D}
    (h : IsValuedEmbedding A B f) (x : K) :
    WithTop.map (valueMap h) (value A x) = value B (f x) :=
  (side_embeddings h).2.2.2.2.2.2.1 x

private lemma mono {K D : Type*} [Field K] [Field D]
    {A : ValuationSubring K} {B : ValuationSubring D} {f : K →+* D}
    (h : IsValuedEmbedding A B f) : StrictMono (valueHom h) :=
  fun _ _ e => lt_of_le_not_ge ((valueMap_le_iff h _ _).mpr e.le)
    (fun q => e.not_ge ((valueMap_le_iff h _ _).mp q))

/-- Compatibility on the two sides descends to the base of an immediate extension. -/
private lemma agree [Algebra E M] [Algebra M H]
    (a : IsValuedEmbedding U Z (algebraMap E M)) (ia : Immediate a)
    (j : IsValuedEmbedding Z W (algebraMap M H))
    {f : M →+* L} (hf : IsValuedEmbedding Z C f)
    (g : Gamma W →+ Gamma C) (r : Residue W →+* Residue C)
    (hv : ∀ z, g (valueMap j (valueMap a z)) = valueMap hf (valueMap a z))
    (hr : ∀ z, r (residueMap j (residueMap a z)) = residueMap hf (residueMap a z)) :
    (∀ z, WithTop.map g (value W (algebraMap M H z)) = value C (f z)) ∧
    (∀ z, r (residue W (algebraMap M H z)) = residue C (f z)) := by
  constructor
  · intro z
    rw [← vmap j,← vmap hf,WithTop.map_map]
    exact congrArg (fun t => WithTop.map t (value Z z))
      (funext fun x => by obtain ⟨y,rfl⟩ := ia.1 x; exact hv y)
  · intro z
    rw [← residueMap_residue j,← residueMap_residue hf]
    obtain ⟨y,e⟩ := ia.2 (residue Z z)
    rw [← e]
    exact hr y

/-- Transport the prescribed maps across the immediate henselizations of E and F,
apply the unramified lifting argument there, and restrict back to F. -/
private lemma extendFinite [Algebra E F] [FiniteDimensional E F]
    (i : IsValuedEmbedding U V (algebraMap E F))
    (defect : ∀ {T : Type v} [Field T] [Algebra E T] {R : ValuationSubring T},
      IsHenselization.{v,v,v} U R → Defectless R)
    (sv : Function.Surjective (valueMap i))
    (sep : let := (residueMap i).toAlgebra
           Algebra.IsSeparable (Residue U) (Residue V))
    (hc : Henselian C) (f : E →+* L) (hf : IsValuedEmbedding U C f)
    (g : Gamma V →+ Gamma C) (r : Residue V →+* Residue C)
    (sg : StrictMono g)
    (hv : valueMap hf = g ∘ valueMap i)
    (hr : residueMap hf = r.comp (residueMap i)) :
    ∃ l : F →+* L, (∀ z, l (algebraMap E F z) = f z) ∧
      (∀ z, WithTop.map g (value V z) = value C (l z)) ∧
      (∀ z, r (residue V z) = residue C (l z)) := by
  obtain ⟨H,_,_,W,hh,b,ib⟩ := hensModel V
  obtain ⟨M,_,_,Z,hm,a,ia⟩ := hensModel U
  obtain ⟨t,⟨ht,et⟩,_⟩ := hm.extend_unique hh.2.2.1 (embedding_comp i b)
  obtain ⟨p,⟨hp,ep⟩,_⟩ := hm.extend_unique hc hf
  let := t.toAlgebra
  let := ((algebraMap F H).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F H := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E M H := IsScalarTower.of_algebraMap_eq' et.symm
  have j : IsValuedEmbedding Z W (algebraMap M H) := ht
  have : FiniteDimensional M H := finiteHens (E := E) hh j hm.2.2.1
  have sc := sidesTower a j (embedding_comp i b)
  have sb := side_comp i b (embedding_comp i b)
  have ev : valueMap j ∘ valueMap a = valueMap b ∘ valueMap i := sc.1.symm.trans sb.1
  have er := sc.2.symm.trans sb.2
  have sj : Function.Surjective (valueMap j) := by
    intro d
    obtain ⟨z,rfl⟩ := (ib.1.comp sv) d
    exact ⟨_,congrFun ev z⟩
  let ea := RingEquiv.ofBijective (residueMap a) ⟨(residueMap a).injective,ia.2⟩
  let eb := RingEquiv.ofBijective (residueMap b) ⟨(residueMap b).injective,ib.2⟩
  have se : let := (residueMap j).toAlgebra
            Algebra.IsSeparable (Residue Z) (Residue W) := by
    let := (residueMap i).toAlgebra
    let := (residueMap j).toAlgebra
    have : Algebra.IsSeparable (Residue U) (Residue V) := sep
    exact Algebra.IsSeparable.of_equiv_equiv ea eb er
  let e := AddEquiv.ofBijective (valueHom b) ⟨(side_embeddings b).1,ib.1⟩
  let G := g.comp e.symm.toAddMonoidHom
  let R := r.comp eb.symm.toRingHom
  have mg : StrictMono G := by
    intro x y h
    apply sg
    apply (mono b).lt_iff_lt.mp
    change e (e.symm x) < e (e.symm y)
    simpa using h
  have eg (d) : G (valueMap b d) = g d := congrArg g (e.symm_apply_apply d)
  have eq (d) : R (residueMap b d) = r d := congrArg r (eb.symm_apply_apply d)
  have sp : valueMap hf = valueMap hp ∘ valueMap a ∧
      residueMap hf = (residueMap hp).comp (residueMap a) := by
    subst f
    exact side_comp a hp hf
  have av : ∀ z, G (valueMap j (valueMap a z)) = valueMap hp (valueMap a z) := by
    intro z
    rw [show valueMap j (valueMap a z) = valueMap b (valueMap i z) from congrFun ev z,eg]
    exact congrFun (hv.symm.trans sp.1) z
  have ar : ∀ z, R (residueMap j (residueMap a z)) = residueMap hp (residueMap a z) := by
    intro z
    rw [show residueMap j (residueMap a z) = residueMap b (residueMap i z) from
      DFunLike.congr_fun er z,eq]
    exact DFunLike.congr_fun (hr.symm.trans sp.2) z
  obtain ⟨vg,rg⟩ := agree a ia j hp G R av ar
  obtain ⟨l,el,vl,rl⟩ := finish j hm.2.2.1 (defect hm) hh.2.2.1 hc sj se p hp G R mg vg rg
  refine ⟨l.comp (algebraMap F H),?_,?_,?_⟩
  · intro z
    exact (congrArg l (DFunLike.congr_fun et.symm z)).trans
      ((el _).trans (DFunLike.congr_fun ep z))
  · intro z
    rw [RingHom.comp_apply,← vl,← vmap b,WithTop.map_map,show G ∘ valueMap b = ⇑g from funext eg]
  · intro z
    rw [RingHom.comp_apply,← rl,← residueMap_residue b,eq]

variable {K : Type u} [Field K] {A : ValuationSubring K}

private lemma generate {G : Type v} [AddCommGroup G] (D : AddSubgroup G)
    {I : Type v} (b : Module.Basis I ℤ (G ⧸ D)) (x : I → G)
    (hx : ∀ i, QuotientAddGroup.mk' D (x i) = b i) (g : G) :
    g ∈ D ⊔ AddSubgroup.closure (Set.range x) := by
  let q := QuotientAddGroup.mk' D
  have h : q g ∈ (AddSubgroup.closure (Set.range x)).map q := by
    rw [AddMonoidHom.map_closure,← Set.range_comp,show q ∘ x = ⇑b from funext hx,
      ← Submodule.span_int_eq_addSubgroupClosure,b.span_eq]
    trivial
  obtain ⟨y,hy,e⟩ := h
  have he : g - y ∈ D := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (g - y) = 0
    rw [map_sub,e,sub_self]
  exact AddSubgroup.mem_sup.mpr ⟨_,he,_,hy,sub_add_cancel _ _⟩

private lemma sepTransfer {k : Type u} {R S : Type v} [Field k] [Field R] [Field S]
    [Algebra k S] (P : IntermediateField k S) [Algebra.IsSeparable P S]
    (f : R →+* S) (h : Set.range f = (P : Set S)) :
    let := f.toAlgebra
    Algebra.IsSeparable R S := by
  let := f.toAlgebra
  let g := f.codRestrict P (fun x => by change f x ∈ (P : Set S); rw [← h]; exact Set.mem_range_self x)
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := (show y.val ∈ Set.range f by rw [h]; exact y.property)
    exact ⟨x,Subtype.ext hx⟩
  let e := RingEquiv.ofBijective g ⟨g.injective,sur⟩
  exact (Algebra.IsSeparable.iff_of_equiv_equiv e (RingEquiv.refl S) rfl).mpr inferInstance

private lemma rangeRes [Algebra K F] (E : IntermediateField K F) (V : ValuationSubring F) :
    Set.range (residueMap (Gauss.incl V E)) = residue V '' (E : Set F) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := residue_surj _ x
    exact ⟨y.val,y.property,(residueMap_residue (Gauss.incl V E) y).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,residueMap_residue (Gauss.incl V E) ⟨x,hx⟩⟩

private lemma surjVal [Algebra K F] (E : IntermediateField K F) (V : ValuationSubring F)
    (h : ∀ g, ∃ z : Fˣ, (z : F) ∈ E ∧ finiteValue V z = g) :
    Function.Surjective (valueMap (Gauss.incl V E)) := by
  intro g
  obtain ⟨z,hz,rfl⟩ := h g
  let t := Units.mk0 (⟨z,hz⟩ : E) (fun e => z.ne_zero (congrArg Subtype.val e))
  refine ⟨_, (valueMap_finiteValue (Gauss.incl V E) t).trans ?_⟩
  exact congrArg (finiteValue V) (Units.ext rfl)

open Gauss

/-- Lift an integral basis of the value quotient and a separating residue basis.
D06.2 makes the combined family a transcendence basis, and the tower equality
allows degree stability to be applied to its rational function field. -/
private lemma embedField [Algebra K F] [Algebra K L]
    (degree : Laws.degreeEquality.{u,v})
    (i : IsValuedEmbedding A V (algebraMap K F))
    (k : IsValuedEmbedding A C (algebraMap K L))
    (ha : Henselian A) (da : Defectless A) [PerfectField (Residue A)] (hc : Henselian C)
    [Module.IsTorsionFree ℤ (Gamma V ⧸ (valueHom i).range)]
    (g : Gamma V →+ Gamma C) (r : Residue V →+* Residue C) (sg : StrictMono g)
    (hv : ∀ z, g (valueMap i z) = valueMap k z)
    (hr : ∀ z, r (residueMap i z) = residueMap k z)
    (fg : ValuedFunctionField i) (eq : NoTranscendenceDefect i) :
    ∃ l : F →ₐ[K] L, (∀ z, WithTop.map g (value V z) = value C (l z)) ∧
      (∀ z, r (residue V z) = residue C (l z)) := by
  let := (residueMap i).toAlgebra
  obtain ⟨fgv,fgr⟩ := finiteSides i fg eq
  have := fg_top_iff.mp fg
  have := fg_top_iff.mp fgr
  let D := (valueHom i).range
  let Q := Gamma V ⧸ D
  have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr fgv
  let I := Module.Free.ChooseBasisIndex ℤ Q
  let b := Module.Free.chooseBasis ℤ Q
  choose t ht using fun a : I => QuotientAddGroup.mk'_surjective D (b a)
  choose x hx using fun a => finiteValue_surjective V (t a)
  obtain ⟨s,hs,_,sep⟩ := separatingBasis (Residue A) (Residue V)
  choose y hy using fun a : s => residue_surj V a.val
  have hq (a : I) : QuotientAddGroup.mk' D (finiteValue V (x a)) = b a := by
    rw [hx,ht]
  have ind : Independent i x y := by
    constructor
    · have e : (fun a => rationalize i (finiteValue V (x a))) = ⇑(b.baseChange ℚ) := by
        funext a
        rw [Module.Basis.baseChange_apply,← hq]
        rfl
      rw [e]
      exact (b.baseChange ℚ).linearIndependent
    · rw [show residue V ∘ y = Subtype.val from funext hy]
      exact hs.1
  have card : Algebra.trdeg K F ≤ Cardinal.mk (I ⊕ ↥s) := by
    have br := (b.baseChange ℚ).mk_eq_rank
    rw [Cardinal.lift_id,Cardinal.lift_id] at br
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,hs.cardinalMk_eq_trdeg,br]
    exact le_of_eq eq
  have tb := (formula i x y ind).1.isTranscendenceBasis_of_trdeg_le (trdeg_lt_aleph0 K F) card
  let T := adjoin K (Set.range (family x y))
  have : Algebra.EssFiniteType T F := Algebra.EssFiniteType.of_comp K T F
  have : Algebra.IsAlgebraic T F := tb.isAlgebraic_field
  have : FiniteDimensional T F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have a := restrict_extension i T
  have j : IsValuedEmbedding (V.comap T.val.toRingHom) V (algebraMap T F) := incl V T
  have nd := (towerEquality a j i fg eq).1
  have ft : ValuedFunctionField a := by
    have := finite_of_isTranscendenceBasis tb
    have gen : T.FG := fg_def.mpr ⟨_,Set.finite_range (family x y),rfl⟩
    exact fg_top_iff.mpr (essFiniteType_iff.mpr gen)
  obtain ⟨vs,rs⟩ := Gauss.sides i x y ind
  have sv : Function.Surjective (valueMap j) :=
    surjVal T V (fun d => (vs d).mpr (generate D b (finiteValue V ∘ x) hq d))
  have se : let := (residueMap j).toAlgebra
            Algebra.IsSeparable (Residue (V.comap T.val.toRingHom)) (Residue V) := by
    apply sepTransfer (adjoin (Residue A) (s : Set (Residue V))) (residueMap j)
    rw [show residue V ∘ y = Subtype.val from funext hy,Subtype.range_val] at rs
    exact (rangeRes T V).trans rs
  obtain ⟨f,hf,vf,rf⟩ := Gauss.realize ind k g r sg hv hr
  obtain ⟨l,el,vl,rl⟩ := extendFinite j (fun h => degree a ha da ft nd h)
    sv se hc f.toRingHom hf g r sg vf rf
  exact ⟨{ l with commutes' := fun z => (el (algebraMap K T z)).trans (f.commutes z) },vl,rl⟩

/-- The relative value quotient for an intermediate field injects into the ambient quotient. -/
private lemma torsion [Algebra K F]
    (i : IsValuedEmbedding A V (algebraMap K F))
    (tf : Module.IsTorsionFree ℤ (Gamma V ⧸ (valueHom i).range))
    (T : IntermediateField K F)
    (a : IsValuedEmbedding A (V.comap T.val.toRingHom) (algebraMap K T)) :
    Module.IsTorsionFree ℤ (Gamma (V.comap T.val.toRingHom) ⧸ (valueHom a).range) := by
  let j := Gauss.incl V T
  have sc := side_comp a j i
  have e (x : Gamma A) : valueHom i x = valueHom j (valueHom a x) := congrFun sc.1 x
  let q := QuotientAddGroup.map (valueHom a).range (valueHom i).range (valueHom j)
    (by rintro _ ⟨x,rfl⟩; exact ⟨x,e x⟩)
  have inj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro z hz
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom a).range z
    obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff (N := (valueHom i).range)
      (valueHom j g)).mp hz
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,(side_embeddings j).1 ((e x).symm.trans hx)⟩
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n z h
  have hq : n • q z = 0 := by rw [← map_zsmul,h,map_zero]
  exact ((Module.isTorsionFree_iff_smul_eq_zero.mp tf) n _ hq).imp_right
    (fun hz => inj (hz.trans (map_zero q).symm))

end FiniteEmbedding

open FiniteEmbedding in
theorem embedFinite_conditional (degree : Laws.degreeEquality.{u,v}) :
    Laws.embedFinite.{u,v,w} := by
  intro K _ D _ L _ _ _ A B C i k ha da pa hc tf σ τ sm hv hr F j fg eq
  have := torsion i tf F j
  let b := Gauss.incl B F
  have sc := side_comp j b i
  let g := σ.comp (valueHom b)
  let r := τ.comp (residueMap b)
  have vg (z) : g (valueMap j z) = valueMap k z :=
    (congrArg σ (congrFun sc.1 z).symm).trans (hv z)
  have rg (z) : r (residueMap j z) = residueMap k z :=
    (congrArg τ (DFunLike.congr_fun sc.2 z).symm).trans (hr z)
  have mg : StrictMono g := sm.comp (FiniteEmbedding.mono b)
  obtain ⟨f,vf,rf⟩ := embedField degree j k ha da hc g r mg vg rg fg eq
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    rw [divides_iff_value_le,divides_iff_value_le]
    change _ ↔ value C (f x) ≤ value C (f y)
    rw [← vf,← vf,mg.withTop_map.le_iff_le]
  · intro z
    rw [← vf,← show WithTop.map (valueMap b) (value _ z) = value B z.val from vmap b z,
      WithTop.map_map]
    rfl
  · intro z
    rw [← rf,← show residueMap b (residue _ z) = residue B z.val from residueMap_residue b z]
    rfl

end JointFoundations.FND03.Valued

universe v8_closure_005c9505f870cbbc_u0 v8_closure_005c9505f870cbbc_u1 v8_closure_005c9505f870cbbc_u2
theorem _root_.«JointFoundations».«FND03».«Valued».«embedFinite» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«embedFinite».{v8_closure_005c9505f870cbbc_u0, v8_closure_005c9505f870cbbc_u1, v8_closure_005c9505f870cbbc_u2} :=
  @_root_.«JointFoundations».«FND03».«Valued».«embedFinite_conditional».{v8_closure_005c9505f870cbbc_u0, v8_closure_005c9505f870cbbc_u1, v8_closure_005c9505f870cbbc_u2} (@_root_.«JointFoundations».«FND03».«Valued».«degreeEquality».{v8_closure_005c9505f870cbbc_u0, v8_closure_005c9505f870cbbc_u1})
