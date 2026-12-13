import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaCanonical
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BIR03
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Birational GeoVolumeTwo.FranciaCanonical
open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
open private universal transportProjective from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
universe u
noncomputable section
namespace GeoVolumeTwo.BIR03

lemma projectiveIso {X S T : Scheme.{u}} (f : X ⟶ S) (b : S ≅ T)
    (hf : ClassicallyProjective f) : ClassicallyProjective (f ≫ b.hom) := by
  obtain ⟨n,i,hi,hw⟩ := hf
  obtain ⟨_,_,_,hs⟩ := universal S n
  obtain ⟨_,_,_,ht⟩ := universal T n
  obtain ⟨r,hr,_⟩ := transportProjective hs ht b
  exact ⟨n,i ≫ r.hom,by infer_instance,by rw [Category.assoc,hr,← Category.assoc,hw]⟩

variable {k : Type u} [Field k] {s : Bool}

lemma closedVertex (k : Type u) [Field k] : IsClosed (Set.range (vertex k)) := by
  have h : IsClosedImmersion (vertex k) := by
    apply IsClosedImmersion.spec_of_surjective
    intro a
    exact ⟨algebraMap k (A k) a, MvPolynomial.constantCoeff_C (Fin 4) a⟩
  exact (vertex k).isClosedEmbedding.isClosed_range

lemma nonIso {X : Scheme.{u}} (p : X ⟶ base k)
    (hd : schemeDimension (pullback p (vertex k)) = 1) : ¬ IsIso p := by
  intro h
  have le := (pullback.snd p (vertex k)).isOpenEmbedding.isInducing.topologicalKrullDim_le
  change schemeDimension (pullback p (vertex k)) ≤ schemeDimension (Spec (.of k)) at le
  rw [hd,show schemeDimension (Spec (.of k)) = _ from
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k,ringKrullDim_eq_zero_of_field] at le
  exact absurd le (by norm_num)

def punctured (k : Type u) [Field k] : (base k).Opens :=
  ⟨_,(closedVertex k).isOpen_compl⟩

lemma small [IsAlgClosed k] [CharZero k] (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) [IsDominant (contraction S e)] :
    SmallContraction (contraction S e) (punctured k) := by
  obtain ⟨hi,_,_,ho,_,hd,hc⟩ := FranciaCharts.modelGeometry s S e he
  have hp := ((FranciaGrading.result k).2.2.2.2.1 s S).2.2.1
  have hn : contraction S e (genericPoint (Proj S.gr)) ∈ punctured k := by
    rintro ⟨q,hq⟩
    have hr : contraction S e (genericPoint (Proj S.gr)) ∈
        PrimeSpectrum.basicOpen (pivot k 0 false) := referencePoint S e
    rw [← hq] at hr
    apply hr
    change MvPolynomial.constantCoeff (x k 0 * y k) ∈
      (show PrimeSpectrum k from q).asIdeal
    simp [x,y]
  refine ⟨projectiveIso _ (Scheme.Spec.mapIso e.symm.toCommRingCatIso.op) hp,
    nonIso _ hd, (punctured k).isOpen.dense ⟨_,hn⟩,
    (contraction S e ⁻¹ᵁ punctured k).isOpen.dense ⟨_,hn⟩,
    ho _ disjoint_compl_left, ?_⟩
  intro t ht h
  have H := hc t h
  rw [ringKrullDim_stalk_eq_coheight,ht] at H
  exact absurd H (by norm_num)

open private plus minus from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaGrading

lemma normalBase [IsIntegrallyClosed (A k)] [Algebra.FiniteType k (A k)] :
    NormalVariety (baseMap k) := by
  refine ⟨by infer_instance,?_,?_,by unfold baseMap; infer_instance,by unfold baseMap; infer_instance⟩
  · intro q
    let i := (Spec.stalkIso (CommRingCat.of (A k)) q).commRingCatIsoToRingEquiv
    change PrimeSpectrum (A k) at q
    let : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
      isIntegrallyClosed_of_isLocalization _ _ q.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨i.injective.isDomain i,IsIntegrallyClosed.of_equiv i.symm⟩
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)

lemma normalModel [IsAlgClosed k] [CharZero k] (S : Side k s) (e : S.gr 0 ≃+* A k)
    (hb : NormalVariety (baseMap k)) :
    NormalVariety (contraction S e ≫ baseMap k) := by
  obtain ⟨_,_,ht,hq,hs⟩ := hb
  obtain ⟨hX,hN⟩ := FranciaCharts.normalModels s S
  have hf : Algebra.FiniteType (S.gr 0) S.ring := by
    cases s
    · exact (plus S).2.2
    · exact (minus S).2.2
  let b := Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
  change NormalVariety ((Proj.toSpecZero S.gr ≫ b.hom) ≫ baseMap k)
  exact ⟨hX,fun q => ⟨inferInstance,hN q⟩,inferInstance,inferInstance,inferInstance⟩

set_option maxHeartbeats 800000 in
theorem result : Specs.GeoVolumeTwo.BIR03.result.{u} := by
  intro k _ _ _
  obtain ⟨ha,hd,hi,hs,hg,_⟩ := FranciaGrading.result k
  have ft : Algebra.FiniteType k (A k) := by
    rw [ha]
    exact Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨hd,hi,ft,hs,fun s S => (hg s S).1,?_⟩
  intro M P e d he hd'
  obtain ⟨hm,hq⟩ := (FranciaCharts.result k).2.2 M e he
  refine ⟨hm,FranciaCharts.modelGeometry false P d hd',hq,?_⟩
  obtain ⟨hz,a,t,h⟩ := FranciaCanonical.result k
  obtain ⟨ix,nx,df,D,C,hD,hC,l,_,hl⟩ := h true M e he
  obtain ⟨iy,ny,dg,E,B,hE,hB,r,_,hr⟩ := h false P d hd'
  have hf := small M e he
  have hg' := small P d hd'
  have dense := hf.2.2.2.1
  have iso := hg'.2.2.2.2.1
  have hb := normalBase (k := k)
  refine ⟨_,hb,normalModel M e hb,normalModel P d hb,punctured k,rfl,hf,hg',dense,iso,rfl,hz,ix,iy,nx,ny,df,dg,a,t,D,E,
    hD,hE,⟨2,C,hC,l,hl⟩,⟨2,B,hB,r,hr⟩⟩
end GeoVolumeTwo.BIR03
