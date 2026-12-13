import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalProjectiveLineGluing
import Mathlib.Algebra.MvPolynomial.Division
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SignQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaGrading

open AlgebraicGeometry MvPolynomial HomogeneousLocalization
open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
open GeoVolumeTwo.SignQuotient
universe u
noncomputable section
namespace GeoVolumeTwo.FranciaCharts
variable {k : Type u} [Field k] {s : Bool}
private abbrev D := Fin 4 →₀ ℕ
private abbrev E := Fin 3 →₀ ℕ

private def triple (a b c : ℕ) : E := Finsupp.equivFunOnFinite.symm ![a,b,c]
private def four (a b c d : ℕ) : D := Finsupp.equivFunOnFinite.symm ![a,b,c,d]

private def dropVar (i : Fin 4) (p : D) : E :=
  ![triple (p 1) (p 2) (p 3), triple (p 0) (p 2) (p 3),
    triple (p 0) (p 1) (p 3), triple (p 0) (p 1) (p 2)] i

private def ev (k : Type u) [Field k] : Fin 4 → R k →ₐ[k] P k :=
  ![plusEval k 0, plusEval k 1, yEval k, zEval k]

private lemma ev_mono (i : Fin 4) (p : D) (a : k) :
    ev k i (monomial p a) = monomial (dropVar i p) a := by
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, Fin.prod_univ_three]
  fin_cases i <;> simp [ev, plusEval, yEval, zEval, dropVar, triple]

private lemma wt (p : D) :
    Finsupp.weight w p = (p 0 : ℤ) + p 1 - p 2 - 2 * p 3 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]
  simp [w]
  ring

private lemma recover (i : Fin 4) (p q : D) (h : Finsupp.weight w p = Finsupp.weight w q)
    (e : dropVar i p = dropVar i q) : p = q := by
  rw [wt,wt] at h
  have a := DFunLike.congr_fun e 0
  have b := DFunLike.congr_fun e 1
  have c := DFunLike.congr_fun e 2
  fin_cases i <;> simp [dropVar,triple] at a b c <;>
    ext j <;> fin_cases j <;> simp <;> omega

private lemma ev_zero (i : Fin 4) {m : ℤ} (f : R k) (hf : IsWeightedHomogeneous w f m)
    (h : ev k i f = 0) : f = 0 := by
  classical
  by_contra ne
  obtain ⟨p,hp⟩ := support_nonempty.mpr ne
  apply mem_support_iff.mp hp
  have H := congrArg (fun t : P k => t.coeff (dropVar i p)) h
  rw [as_sum f, map_sum, coeff_sum, Finset.sum_eq_single_of_mem p hp] at H
  · simpa [ev_mono] using H
  · intro q hq hne
    have hn : dropVar i q ≠ dropVar i p :=
      fun e => hne (recover i q p ((hf (mem_support_iff.mp hq)).trans
        (hf (mem_support_iff.mp hp)).symm) e)
    simp [ev_mono,coeff_monomial,hn]

private def negSide : Fin 4 → Bool := ![false,false,true,true]
private def degVar : Fin 4 → ℕ := ![1,1,1,2]

private lemma liftExp (i : Fin 4) (p : E) (hp : i = 3 → Even p.degree) :
    ∃ (n : ℕ) (q : D), Finsupp.weight w q = degree (negSide i) (n • degVar i) ∧
      dropVar i q = p := by
  have he : triple (p 0) (p 1) (p 2) = p := by ext j; fin_cases j <;> rfl
  fin_cases i
  · refine ⟨p 0, four (p 1 + 2*p 2) (p 0) (p 1) (p 2), ?_, he⟩
    simp [wt,four,degree,negSide,degVar]; ring
  · refine ⟨p 0, four (p 0) (p 1 + 2*p 2) (p 1) (p 2), ?_, he⟩
    simp [wt,four,degree,negSide,degVar]; ring
  · refine ⟨2*p 2, four (p 0) (p 1) (p 0+p 1) (p 2), ?_, he⟩
    simp [wt,four,degree,negSide,degVar]
  · obtain ⟨d,hd⟩ := hp rfl
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd
    refine ⟨p 2, four (p 0) (p 1) (p 2) d, ?_, he⟩
    simp [wt,four,degree,negSide,degVar]; omega

section
variable (i : Fin 4) (S : Side k (negSide i)) {a : S.ring}
  (ha : a ∈ S.gr (degVar i)) (h : ev k i a.val = 1)

private def chartHom (a : S.ring) (h : ev k i a.val = 1) : Away S.gr a →+* P k :=
  (Localization.awayLift ((ev k i).toRingHom.comp S.ring.subtype) a
    (show IsUnit (ev k i a.val) from h.symm ▸ isUnit_one)).comp
      (algebraMap (Away S.gr a) (Localization.Away a))

include ha h in
private lemma chartHom_mk (n : ℕ) (b : S.ring) (hb : b ∈ S.gr (n • degVar i)) :
    chartHom i S a h (Away.mk S.gr ha n b hb) = ev k i b.val := by
  have eq := Localization.awayLift_mk ((ev k i).toRingHom.comp S.ring.subtype) a b
    1 ((mul_one _).trans h) n
  simp only [one_pow,mul_one] at eq
  exact eq

include ha h in
private lemma chartHom_inj : Function.Injective (chartHom i S a h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective S.gr ha t
  rw [chartHom_mk i S ha h] at ht
  have he : b = 0 := Subtype.ext (ev_zero i b.val (m := degree (negSide i) (n • degVar i)) hb ht)
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, he,Localization.mk_zero,HomogeneousLocalization.val_zero]

include ha h in
private lemma chartHom_range (f : P k)
    (hf : i = 3 → ∀ p ∈ f.support, Even p.degree) : f ∈ (chartHom i S a h).range := by
  rw [as_sum f]
  apply Subring.sum_mem
  intro p hp
  obtain ⟨n,q,hq,eq⟩ := liftExp i p (fun e => hf e p hp)
  have hm := isWeightedHomogeneous_monomial w q (f.coeff p) hq
  let b : S.ring := ⟨_, S.contains _ _ hm⟩
  exact ⟨Away.mk S.gr ha n b hm,(chartHom_mk i S ha h n b hm).trans
    ((ev_mono i q _).trans (by rw [eq]))⟩

include ha h in
private lemma compute (hi : i ≠ 3) : ∃ e, Computes S ha (ev k i) e := by
  have sur : Function.Surjective (chartHom i S a h) :=
    fun f => chartHom_range i S ha h f (fun he => (hi he).elim)
  exact ⟨RingEquiv.ofBijective _ ⟨chartHom_inj i S ha h,sur⟩,chartHom_mk i S ha h⟩
end

private lemma lands [IsAlgClosed k] [CharZero k] (S : Side k (negSide 3)) {a : S.ring}
    (ha : a ∈ S.gr (degVar 3)) (h : ev k 3 a.val = 1) (t : Away S.gr a) :
    chartHom 3 S a h t ∈ invRing k := by
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective S.gr ha t
  rw [chartHom_mk 3 S ha h, as_sum b.val, map_sum]
  apply Subalgebra.sum_mem
  intro p hp
  rw [ev_mono, SignQuotient.invariants k]
  intro q hq
  have eq : p.weight w = degree (negSide 3) (n • degVar 3) :=
    (show IsWeightedHomogeneous w b.val _ from hb) (mem_support_iff.mp hp)
  have he : dropVar 3 p = q := by
    by_contra ne
    exact mem_support_iff.mp hq (by simp [coeff_monomial,ne])
  subst q
  simp [wt,degree,negSide,degVar] at eq
  simp [Finsupp.degree_eq_sum,Fin.sum_univ_three,dropVar,triple,Even]
  exact ⟨p 2 + p 3 - n,by omega⟩

set_option backward.isDefEq.respectTransparency false in
theorem coordinateRings : Specs.GeoVolumeTwo.FranciaCharts.coordinateRings.{u} := by
  intro k _ _ _
  refine ⟨?_,?_,?_⟩
  · intro S i a ha he
    fin_cases i
    · exact compute 0 S ha (by rw [he]; simp [ev,x,plusEval]) (by decide)
    · exact compute 1 S ha (by rw [he]; simp [ev,x,plusEval]) (by decide)
  · intro S b hb he
    exact compute 2 S hb (by rw [he]; simp [ev,y,yEval]) (by decide)
  · intro S c hc he
    have h : ev k 3 c.val = 1 := by rw [he]; simp [ev,z,zEval]
    let g :=
      (chartHom 3 S c h).codRestrict (invRing k).toSubring (lands S hc h)
    have inj : Function.Injective g :=
      fun _ _ heq => chartHom_inj 3 S hc h (congrArg Subtype.val heq)
    have sur : Function.Surjective g := by
      intro f
      obtain ⟨t,ht⟩ := chartHom_range 3 S hc h f.val
        (fun _ => (SignQuotient.invariants k f.val).mp f.property)
      exact ⟨t,Subtype.ext ht⟩
    exact ⟨RingEquiv.ofBijective g ⟨inj,sur⟩,chartHom_mk 3 S hc h⟩


private lemma swapRatio {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    {a b : B} (ha : a ∈ G 1) (hb : b ∈ G 1) :
    awayMap G hb (show a*b = a*b from rfl) (Away.isLocalizationElem ha hb) *
    awayMap G ha (mul_comm a b) (Away.isLocalizationElem hb ha) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul,val_one,Away.isLocalizationElem,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  exact ⟨1,by simp; ring⟩

private lemma localizeEquiv {B C D' : Type u} [CommRing B] [CommRing C] [CommRing D']
    (f : B →+* C) (e : D' ≃+* B) (t : D') (b : B) (he : e t = b)
    (hl : letI := f.toAlgebra; IsLocalization.Away b C) :
    letI := (f.comp e.toRingHom).toAlgebra
    IsLocalization.Away t C := by
  let := f.toAlgebra
  let := (f.comp e.toRingHom).toAlgebra
  let : IsLocalization (Submonoid.powers b) C := hl
  exact IsLocalization.of_ringEquiv_left e (M₁ := Submonoid.powers b)
    (by rw [Submonoid.map_powers,he]) (fun _ => rfl)

private lemma onInvariant (S : Side k false) {a b : S.ring}
    (ha : a ∈ S.gr 1) (hb : b ∈ S.gr 1)
    (e : Away S.gr a ≃+* P k) (f : Away S.gr b ≃+* P k)
    (he : Computes S ha (plusEval k 0) e) (hf : Computes S hb (plusEval k 1) f)
    (p : R k) (hp : IsWeightedHomogeneous w p 0) :
    awayMap S.gr ha (mul_comm a b) (f.symm (plusEval k 1 p)) =
    awayMap S.gr hb (show a*b = a*b from rfl) (e.symm (plusEval k 0 p)) := by
  let t : S.ring := ⟨p,S.contains 0 p hp⟩
  have ht : t ∈ S.gr (0 • (1 : ℕ)) := hp
  rw [show plusEval k 1 p = _ from (hf 0 t ht).symm,
      show plusEval k 0 p = _ from (he 0 t ht).symm,
      RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  apply HomogeneousLocalization.val_injective
  simp [awayMap_mk]

set_option maxHeartbeats 800000 in
theorem totalSpace [IsAlgClosed k] [CharZero k] (S : Side k false)  :
    plusCharts S := by
  obtain ⟨a,ha,_,_,hcov⟩ := (FranciaGrading.result k).2.2.2.2.2.1 S
  let h := fun i => (ha i).2
  choose e he using fun i => (coordinateRings k).1 S i (a i) (h i) (ha i).1
  refine ⟨a,h,e,fun i => ⟨(ha i).1,he i⟩,hcov,?_⟩
  have ht : (e 0).symm (X 0) = Away.isLocalizationElem (h 0) (h 1) := by
    apply (e 0).injective
    rw [RingEquiv.apply_symm_apply,Away.isLocalizationElem,he 0]
    simp [(ha 1).1,plusEval,x]
  have hu : (e 1).symm (X 0) = Away.isLocalizationElem (h 1) (h 0) := by
    apply (e 1).injective
    rw [RingEquiv.apply_symm_apply,Away.isLocalizationElem,he 1]
    simp [(ha 0).1,plusEval,x]
  refine ⟨localizeEquiv _ (e 0).symm _ _ ht
    (Away.isLocalization_mul (h 0) (h 1) rfl (by decide)),?_,?_,?_⟩
  · simpa only [← ht, ← hu] using! swapRatio S.gr (h 0) (h 1)
  · have hy : IsWeightedHomogeneous w (y k) (-1) := isWeightedHomogeneous_X k w 2
    have hx : IsWeightedHomogeneous w (x k 1) 1 := isWeightedHomogeneous_X k w 1
    have eq := onInvariant S (h 0) (h 1) _ _ (he 0) (he 1) _ (hx.mul hy)
    simpa [plusEval,x,y] using eq
  · have hz : IsWeightedHomogeneous w (z k) (-2) := isWeightedHomogeneous_X k w 3
    have hx : IsWeightedHomogeneous w (x k 1) 1 := isWeightedHomogeneous_X k w 1
    have eq := onInvariant S (h 0) (h 1) _ _ (he 0) (he 1) _ ((hx.mul hx).mul hz)
    simpa [plusEval,x,z,pow_two] using eq


open CategoryTheory

private lemma normalOpen {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    {a : B} {d : ℕ} (ha : a ∈ G d) (hd : 0 < d)
    {C : Type u} [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    (e : Away G a ≃+* C) (x : Proj G) (hx : x ∈ Proj.basicOpen G a) :
    IsDomain ((Proj G).presheaf.stalk x) ∧ IsIntegrallyClosed ((Proj G).presheaf.stalk x) := by
  rw [← Proj.opensRange_awayι G a ha hd] at hx
  obtain ⟨q,rfl⟩ := hx
  change PrimeSpectrum (Away G a) at q
  let j := Proj.awayι G a ha hd
  have hj : IsIso (j.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion j)).2 q
  let i := (asIso (j.stalkMap q) ≪≫ Spec.stalkIso (CommRingCat.of (Away G a)) q).commRingCatIsoToRingEquiv
  let : IsDomain (Away G a) := e.injective.isDomain e
  let : IsIntegrallyClosed (Away G a) := IsIntegrallyClosed.of_equiv e.symm
  let : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ q.asIdeal.primeCompl_le_nonZeroDivisors
  have hD := i.injective.isDomain i
  exact ⟨hD,IsIntegrallyClosed.of_equiv i.symm⟩

private lemma irreducibleProj {B : Type u} [CommRing B] [IsDomain B]
    (G : ℕ → AddSubgroup B) [GradedRing G] {a : B} (ha : a ∈ G 1) (hne : a ≠ 0) :
    IrreducibleSpace (Proj G) := by
  let η : ProjectiveSpectrum G := ⟨⊥,show (⊥ : Ideal B).IsPrime from inferInstance,
    fun H => hne (show a ∈ (⊥ : Ideal B) from H
      (HomogeneousIdeal.mem_irrelevant_of_mem G Nat.one_pos ha))⟩
  have h : closure ({η} : Set (ProjectiveSpectrum G)) = Set.univ :=
    Set.eq_univ_of_forall fun t => (ProjectiveSpectrum.le_iff_mem_closure G η t).mp
      (show η.asHomogeneousIdeal ≤ t.asHomogeneousIdeal from bot_le)
  have hu := (isIrreducible_singleton (x := η)).closure
  rw [h] at hu
  let : PreirreducibleSpace (Proj G) := ⟨hu.isPreirreducible⟩
  exact ⟨⟨η⟩⟩

theorem normalModels [IsAlgClosed k] [CharZero k] (s : Bool) (S : Side k s) :
    IsIntegral (Proj S.gr) ∧ ∀ t : Proj S.gr, IsIntegrallyClosed ((Proj S.gr).presheaf.stalk t) := by
  suffices IrreducibleSpace (Proj S.gr) ∧ ∀ t : Proj S.gr,
      IsDomain ((Proj S.gr).presheaf.stalk t) ∧ IsIntegrallyClosed ((Proj S.gr).presheaf.stalk t) by
    obtain ⟨hir,hs⟩ := this
    have hr : AlgebraicGeometry.IsReduced (Proj S.gr) := by
      apply +allowSynthFailures isReduced_of_isReduced_stalk
      intro t
      have := (hs t).1
      infer_instance
    exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _,fun t => (hs t).2⟩
  cases s
  · obtain ⟨a,h,e,he,hcov,_⟩ := totalSpace S
    refine ⟨irreducibleProj S.gr (h 0) ?_,?_⟩
    · intro H
      exact X_ne_zero _ ((he 0).1.symm.trans (congrArg Subtype.val H))
    · intro t
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ t))
      exact normalOpen S.gr (h i) Nat.one_pos (e i) t hi
  · obtain ⟨b,c,_,eb,hb,ec,hc,_,_,hcov⟩ := (FranciaGrading.result k).2.2.2.2.2.2 S
    refine ⟨irreducibleProj S.gr hb ?_,?_⟩
    · intro H
      exact X_ne_zero _ (eb.symm.trans (congrArg Subtype.val H))
    · intro t
      rcases (show t ∈ Proj.basicOpen S.gr b ∨ t ∈ Proj.basicOpen S.gr c from
        hcov.ge (Set.mem_univ t)) with ht|ht
      · obtain ⟨e,_⟩ := (coordinateRings k).2.1 S b hb eb
        exact normalOpen S.gr hb Nat.one_pos e t ht
      · obtain ⟨e,_⟩ := (coordinateRings k).2.2 S c hc ec
        have := (SignQuotient.finiteNormal k).1
        exact normalOpen S.gr hc (by decide) e t ht

open private ringKrullDim_eq_of_integral_injection from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension

private def ThreeChart (X : Scheme.{u}) (x : X) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f ∧ schemeDimension Y = 3

private lemma dimensionOfCharts (X : Scheme.{u}) [Nonempty X] (h : ∀ x : X, ThreeChart X x) :
    schemeDimension X = 3 := by
  apply le_antisymm
  · unfold schemeDimension topologicalKrullDim
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro Z
    obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
    obtain ⟨Y,f,hf,⟨y,rfl⟩,hd⟩ := h x
    let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding f f.isOpenEmbedding
    let W := e.symm ⟨Z,⟨y,hx⟩⟩
    have eq := congrArg Subtype.val (e.apply_symm_apply ⟨Z,⟨y,hx⟩⟩)
    have hc := f.isOpenEmbedding.coheight_map W
    have heq : Order.coheight Z = Order.coheight W := (congrArg Order.coheight eq.symm).trans hc
    rw [heq]
    exact (Order.coheight_le_krullDim W).trans hd.le
  · obtain ⟨Y,f,hf,_,hd⟩ := h (Classical.arbitrary X)
    exact hd.ge.trans f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private lemma dimOpen {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    {a : B} {d : ℕ} (ha : a ∈ G d) (hd : 0 < d)
    {C : Type u} [CommRing C] (e : Away G a ≃+* C) (hc : ringKrullDim C = 3)
    (x : Proj G) (hx : x ∈ Proj.basicOpen G a) : ThreeChart (Proj G) x := by
  rw [← Proj.opensRange_awayι G a ha hd] at hx
  exact ⟨_,Proj.awayι G a ha hd,inferInstance,hx,
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Away G a)).trans (e.ringKrullDim.trans hc)⟩

theorem dimension [IsAlgClosed k] [CharZero k] (s : Bool) (S : Side k s) :
    schemeDimension (Proj S.gr) = 3 := by
  have := (normalModels s S).1
  have hp : ringKrullDim (P k) = 3 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
    simp
  apply dimensionOfCharts
  intro t
  cases s
  · obtain ⟨a,h,e,_,hcov,_⟩ := totalSpace S
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ t))
    exact dimOpen S.gr (h i) Nat.one_pos (e i) hp t hi
  · obtain ⟨b,c,_,eb,hb,ec,hc,_,_,hcov⟩ := (FranciaGrading.result k).2.2.2.2.2.2 S
    rcases (show t ∈ Proj.basicOpen S.gr b ∨ t ∈ Proj.basicOpen S.gr c from
      hcov.ge (Set.mem_univ t)) with ht|ht
    · obtain ⟨e,_⟩ := (coordinateRings k).2.1 S b hb eb
      exact dimOpen S.gr hb Nat.one_pos e hp t ht
    · obtain ⟨e,_⟩ := (coordinateRings k).2.2 S c hc ec
      have := (SignQuotient.finiteNormal k).2.1
      have eq := ringKrullDim_eq_of_integral_injection (algebraMap (invRing k) (P k))
        (fun x => IsIntegral.of_finite _ x) (fun _ _ h => Subtype.ext h)
      exact dimOpen S.gr hc (by decide) e (eq.symm.trans hp) t ht

section charts
variable (S : Side k s) {a : S.ring} {d : ℕ} (ha : a ∈ S.gr d) (hd : 0 < d)
  {B : Type u} [CommRing B] [Algebra k B] (g : Away S.gr a ≃+* B)
  (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))

private abbrev chart :=
  Spec.map g.toCommRingCatIso.hom ≫ Proj.awayι S.gr a ha hd

omit [Algebra k B] in
private lemma chartRange : (chart S ha hd g).opensRange = Proj.basicOpen S.gr a := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

include he in
private lemma chartOver
    (hg : ∀ (b : S.ring) (hb : b ∈ S.gr (0 • d)) (r : k), b.val = C r →
      g (Away.mk S.gr ha 0 b hb) = algebraMap k B r) :
    chart S ha hd g ≫ contraction S e ≫ baseMap k =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [chart,contraction,baseMap,Category.assoc,Category.assoc,Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let t := e.symm (algebraMap k (A k) r)
  have ht : (t.val : R k) = C r := by rw [← he t]; simp [t]
  change g (fromZeroRingHom S.gr (.powers a) t) = _
  have hb : t.val ∈ S.gr (0 • d) := by simp
  have eq : fromZeroRingHom S.gr (.powers a) t = Away.mk S.gr ha 0 t.val hb := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk,pow_zero]; rfl
  rw [eq]
  exact hg _ _ _ ht

include he in
private lemma polyOver (f : Away S.gr a ≃+* P k) (v : R k →ₐ[k] P k)
    (hf : Computes S ha v f) :
    chart S ha hd f ≫ contraction S e ≫ baseMap k =
      Spec.map (CommRingCat.ofHom (algebraMap k (P k))) := by
  apply chartOver S ha hd f e he
  intro b hb r hr
  rw [hf,hr]
  exact v.commutes r
end charts

private lemma polySmooth (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (P k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem smoothPositive [IsAlgClosed k] [CharZero k] (S : Side k false)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k)) :
    Smooth (contraction S e ≫ baseMap k) := by
  obtain ⟨a,h,f,hf,hcov,_⟩ := totalSpace S
  let : IsZariskiLocalAtSource (@Smooth.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (fun i => Proj.basicOpen S.gr (a i)) hcov ?_
  intro i
  let j := Spec.map (f i).toCommRingCatIso.hom ≫ (Proj.basicOpenIsoSpec S.gr (a i) (h i) Nat.one_pos).inv
  have hh : Smooth (j ≫ (Proj.basicOpen S.gr (a i)).ι ≫ contraction S e ≫ baseMap k) := by
    rw [← Category.assoc]
    change Smooth (chart S (h i) Nat.one_pos (f i) ≫ _)
    rw [polyOver S (h i) Nat.one_pos e he _ _ (hf i).2]
    exact polySmooth k
  simpa using smooth_comp (inv j) (j ≫ (Proj.basicOpen S.gr (a i)).ι ≫ contraction S e ≫ baseMap k)

private lemma smoothChart {X Y Z : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Z)
    (x : X) : (f.stalkMap (j x)).hom.FormallySmooth ↔ ((j ≫ f).stalkMap x).hom.FormallySmooth := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (asIso (j.stalkMap x)) (by simp))

set_option backward.isDefEq.respectTransparency false in
private lemma smoothSpec {B : Type u} [CommRing B] [Algebra k B] (q : PrimeSpectrum B) :
    ((Spec.map (CommRingCat.ofHom (algebraMap k B))).stalkMap q).hom.FormallySmooth ↔
      Algebra.IsSmoothAt k q.asIdeal := by
  let p := (q.comap (algebraMap k B)).asIdeal
  have : q.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  trans Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q.asIdeal)
  · rw [← RingHom.formallySmooth_algebraMap]
    exact RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap k B)) q)
  · exact Algebra.FormallySmooth.iff_restrictScalars.symm

private lemma isolated {X Y Z : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Z)
    (U : Y.Opens) (cov : U ⊔ j.opensRange = ⊤)
    (q : X) (hq : IsClosed ({q} : Set X))
    (hu : ∀ y ∈ U, (f.stalkMap y).hom.FormallySmooth)
    (hj : ∀ x : X, ((j ≫ f).stalkMap x).hom.FormallySmooth ↔ x ≠ q) :
    IsClosed ({j q} : Set Y) ∧ ∀ y : Y, (f.stalkMap y).hom.FormallySmooth ↔ y ≠ j q := by
  have hs (x : X) := (smoothChart j f x).trans (hj x)
  have hn : ¬ (f.stalkMap (j q)).hom.FormallySmooth := fun h => (hs q).mp h rfl
  have hcov (y : Y) : y ∈ U ∨ y ∈ Set.range j := cov.ge (Set.mem_univ y)
  constructor
  · have eq : ({j q} : Set Y)ᶜ = (U : Set Y) ∪ j '' ({q} : Set X)ᶜ := by
      ext y
      change y ≠ j q ↔ y ∈ U ∨ y ∈ j '' _
      constructor
      · intro h
        rcases hcov y with hy|⟨x,rfl⟩
        · exact Or.inl hy
        · exact Or.inr ⟨x,fun e => h (congrArg j e),rfl⟩
      · rintro (hy|⟨x,hx,rfl⟩) eq
        · exact hn (hu _ (eq ▸ hy))
        · exact hx (j.isOpenEmbedding.injective eq)
    apply isOpen_compl_iff.mp
    rw [eq]
    exact U.2.union (j.isOpenMap _ hq.isOpen_compl)
  · intro y
    refine ⟨fun h e => hn (e ▸ h),fun h => ?_⟩
    rcases hcov y with hy|⟨x,rfl⟩
    · exact hu _ hy
    · exact (hs x).mpr (fun e => h (congrArg j e))

set_option maxHeartbeats 800000 in
theorem quotientPoint [IsAlgClosed k] [CharZero k] (S : Side k true)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k)) :
    negativeCharts S e := by
  obtain ⟨b,c,_,eb,hb,ec,hc,_,_,hcov⟩ := (FranciaGrading.result k).2.2.2.2.2.2 S
  obtain ⟨f,hf⟩ := (coordinateRings k).2.1 S b hb eb
  obtain ⟨g,hg⟩ := (coordinateRings k).2.2 S c hc ec
  obtain ⟨hm,_,hs⟩ := SignQuotient.singularity k
  let q : PrimeSpectrum (invRing k) := ⟨origin k,hm.isPrime⟩
  refine ⟨b,c,hb,hc,f,g,eb,ec,hcov,hf,hg,q,rfl,?_⟩
  refine isolated (chart S hc (by decide) g) (contraction S e ≫ baseMap k)
    (Proj.basicOpen S.gr b) (by rw [chartRange,hcov]) q
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hm) ?_ ?_
  · intro t ht
    rw [← chartRange S hb Nat.one_pos f] at ht
    obtain ⟨p,rfl⟩ := ht
    rw [smoothChart,polyOver S hb Nat.one_pos e he _ _ hf]
    exact (smoothSpec (k := k) (B := P k) p).mpr inferInstance
  · intro p
    have hov := chartOver S hc (by decide) g e he (by
      intro t ht r hr
      apply Subtype.ext
      rw [hg,hr]
      exact (zEval k).commutes r)
    rw [hov,smoothSpec (k := k) (B := invRing k) p,hs p]
    exact not_congr ⟨fun h => PrimeSpectrum.ext h,fun h => congrArg PrimeSpectrum.asIdeal h⟩


private lemma baseVal {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    (f : B) (r : G 0) : (algebraMap (G 0) (Away G f) r).val =
    algebraMap B (Localization.Away f) r.val := by
  exact Localization.mk_one_eq_algebraMap _

/-- The extra factor t in the chart denominator enforces invertibility of t.
The complementary factor c need only belong to the ambient Laurent grading. -/
theorem chartLocalization (S : Side k s) (t : S.gr 0) (a : S.ring) {d : ℕ}
    (ha : a ∈ S.gr d) (c : R k) (hc : IsWeightedHomogeneous w c (-degree s d))
    (ht : (t.val : R k) = a.val * c) (hne : (t.val : R k) ≠ 0) :
    IsLocalization.Away t (Away S.gr (a * t.val)) := by
  let f := a * t.val
  have hf : f ∈ S.gr d := by
    simpa using SetLike.mul_mem_graded ha t.property
  have ne : f ≠ 0 := by
    have h1 : a.val ≠ 0 := fun e => hne (by rw [ht,e,zero_mul])
    exact mul_ne_zero (fun h => h1 (congrArg Subtype.val h)) (fun h => hne (congrArg Subtype.val h))
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨Away.mk S.gr hf 1 a (by simpa),?_⟩
    apply HomogeneousLocalization.val_injective
    rw [val_mul,baseVal,Away.val_mk,val_one,← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul,← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    exact ⟨1,by simp [mul_comm]⟩
  · intro z
    obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective S.gr hf z
    have hb' : IsWeightedHomogeneous w b.val (degree s (n • d)) := hb
    have H : IsWeightedHomogeneous w (b.val * c ^ n) (degree s 0) := by
      convert hb'.mul (hc.pow n) using 1
      cases s <;> simp [degree]
    let r : S.gr 0 := ⟨⟨_,S.contains _ _ H⟩,H⟩
    have eq : b * t.val ^ (2*n) = r.val * f ^ n := by
      apply Subtype.ext
      change b.val * (t.val.val) ^ (2*n) = b.val * c ^ n * (a.val * t.val.val) ^ n
      rw [ht,pow_mul]
      simp only [mul_pow]
      ring
    refine ⟨2*n,r,?_⟩
    apply HomogeneousLocalization.val_injective
    rw [val_mul,val_pow,baseVal,baseVal,Away.val_mk,← map_pow,← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap,Localization.mk_mul,Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1,by simpa [mul_comm] using eq⟩
  · intro r b h
    have H := congrArg HomogeneousLocalization.val h
    rw [baseVal,baseVal] at H
    have h' := IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors ne) H
    exact ⟨0,by rw [Subtype.ext h']⟩


set_option backward.isDefEq.respectTransparency false in
private lemma memBase {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    (t : G 0) (x : Proj G) : t ∈ (Proj.toSpecZero G x).asIdeal ↔ t.val ∈ x.asHomogeneousIdeal := by
  let y : (Proj.basicOpen G 1).toScheme :=
    ((Scheme.topIso _).inv ≫ (Scheme.isoOfEq _ (Proj.basicOpen_one G)).inv) x
  have eq : (Proj.basicOpen G 1).ι y = x := by
    unfold y
    rw [← Scheme.Hom.comp_apply,Category.assoc,Scheme.isoOfEq_inv_ι,Scheme.toIso_inv_ι]; rfl
  have h := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply G (f := 1) y
    ⟨0,t,1,one_mem _⟩
  have hy : t ∈ (Proj.toSpecZero G x).asIdeal ↔ t.val ∈ ((Proj.basicOpen G 1).ι y).asHomogeneousIdeal :=
    h
  rwa [eq] at hy

private lemma basicEq (S : Side k s) (t : S.gr 0) (a : S.ring) {d : ℕ}
    (c : R k) (hc : IsWeightedHomogeneous w c (-degree s d))
    (ht : (t.val : R k) = a.val * c) :
    Proj.basicOpen S.gr (a * t.val) = Proj.basicOpen S.gr t.val := by
  rw [Proj.basicOpen_mul,inf_eq_right]
  intro p hp
  rw [Proj.mem_basicOpen] at hp ⊢
  intro hap
  apply p.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant S.gr).toAddSubmonoid ≤
    p.asHomogeneousIdeal.toAddSubmonoid
  rw [HomogeneousIdeal.irrelevant_eq_iSup]
  refine iSup₂_le fun n hn b hb => ?_
  have hb' : IsWeightedHomogeneous w b.val (degree s n) := hb
  have H : IsWeightedHomogeneous w (b.val ^ d * c ^ n) (degree s 0) := by
    convert (hb'.pow d).mul (hc.pow n) using 1
    cases s <;> simp [degree] <;> ring
  let r : S.ring := ⟨_,S.contains _ _ H⟩
  have eq : b ^ d * t.val ^ n = r * a ^ n := by
    apply Subtype.ext
    change b.val ^ d * t.val.val ^ n = b.val ^ d * c ^ n * a.val ^ n
    rw [ht,mul_pow]; ring
  have hmem : b ^ d * t.val ^ n ∈ p.asHomogeneousIdeal.toIdeal := by
    rw [eq]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hap _ hn)
  have hd : d ≠ 0 := by
    intro h
    subst d
    have hc' : c ∈ S.ring := S.contains 0 c (by simpa [degree] using hc)
    exact hp (show t.val ∈ p.asHomogeneousIdeal.toIdeal from
      (show t.val = a * (⟨c,hc'⟩ : S.ring) from Subtype.ext ht).symm ▸
        Ideal.mul_mem_right _ _ hap)
  exact (p.isPrime.pow_mem_iff_mem d (Nat.pos_of_ne_zero hd)).mp
    ((p.isPrime.mem_or_mem hmem).resolve_right (fun h => hp ((p.isPrime.pow_mem_iff_mem n hn).mp h)))

private lemma restrictionIso {X Y Z : Scheme.{u}} (j : Z ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion (j ≫ f)] (U : Y.Opens)
    (hj : j.opensRange = f ⁻¹ᵁ U) (hf : (j ≫ f).opensRange = U) : IsIso (f ∣_ U) := by
  let i := IsOpenImmersion.isoOfRangeEq j (f ⁻¹ᵁ U).ι
    (congrArg SetLike.coe (hj.trans (Scheme.Opens.opensRange_ι _).symm))
  let e := IsOpenImmersion.isoOfRangeEq (j ≫ f) U.ι
    (congrArg SetLike.coe (hf.trans (Scheme.Opens.opensRange_ι _).symm))
  have eq : i.hom ≫ f ∣_ U = e.hom := by
    rw [← cancel_mono U.ι, Category.assoc,morphismRestrict_ι,← Category.assoc]
    exact (congrArg (· ≫ f) (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)).trans
      (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
  rw [← isIso_comp_left_iff i.hom,eq]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem localizedContraction (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (r : A k) (a : S.ring) {d : ℕ}
    (hd : 0 < d) (ha : a ∈ S.gr d) (c : R k) (hc : IsWeightedHomogeneous w c (-degree s d))
    (hr : r.val = a.val * c) (hne : r.val ≠ 0) :
    IsIso (contraction S e ∣_ PrimeSpectrum.basicOpen r) := by
  let t := e.symm r
  have ht : t.val.val = r.val := by rw [← he t]; simp [t]
  let f := a * t.val
  have hf : f ∈ S.gr d := by simpa using SetLike.mul_mem_graded ha t.property
  let j := Proj.awayι S.gr f hf hd
  let m := (fromZeroRingHom S.gr (.powers f)).comp e.symm.toRingHom
  let := m.toAlgebra
  have hl : IsLocalization.Away r (Away S.gr f) :=
    localizeEquiv (fromZeroRingHom S.gr (.powers f)) e.symm r t rfl
      (chartLocalization S t a ha c hc (ht.trans hr) (ht.symm ▸ hne))
  have eq : j ≫ contraction S e =
      Spec.map (CommRingCat.ofHom (algebraMap (A k) (Away S.gr f))) := by
    rw [contraction,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
    rfl
  have hj : IsOpenImmersion (j ≫ contraction S e) := by
    rw [eq]
    exact IsOpenImmersion.of_isLocalization r
  apply restrictionIso j
  · rw [Proj.opensRange_awayι,show f = a * t.val from rfl,basicEq S t a c hc (ht.trans hr)]
    ext x
    exact (memBase S.gr t x).not.symm
  · apply SetLike.ext'
    change Set.range (j ≫ contraction S e) = _
    rw [eq]
    exact PrimeSpectrum.localization_away_comap_range (Away S.gr f) r

private lemma localUnion {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : ∀ y ∈ U, ∃ V : Y.Opens, y ∈ V ∧ IsIso (f ∣_ V)) : IsIso (f ∣_ U) := by
  let P := MorphismProperty.isomorphisms Scheme.{u}
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := MorphismProperty.isomorphisms _)
  intro y
  obtain ⟨V,hy,hV⟩ := h y.val y.property
  refine ⟨U.ι ⁻¹ᵁ V,hy,?_⟩
  change P (f ∣_ U ∣_ U.ι ⁻¹ᵁ V)
  rw [P.arrow_mk_iso_iff (morphismRestrictRestrict f U _),
    Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_comm,
    ← Scheme.Opens.opensRange_ι V,← Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← P.arrow_mk_iso_iff (morphismRestrictRestrict f V _)]
  exact IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms _) hV _

private lemma findInvariant [IsAlgClosed k] [CharZero k] (p : PrimeSpectrum (A k))
    (hp : p ∉ Set.range (vertex k)) : ∃ r : A k, r.val ∈ invariants k ∧ r ∉ p.asIdeal := by
  by_contra! hn
  let ε : A k →+* k := constantCoeff.comp (A k).val.toRingHom
  let q := Ideal.Quotient.mk p.asIdeal
  have aux (b : R k) (hb : b ∈ Algebra.adjoin k (invariants k)) :
      ∃ r : A k, r.val = b ∧ q r = q (algebraMap k (A k) (constantCoeff b)) := by
    induction hb using Algebra.adjoin_induction with
    | mem b h =>
      let r : A k := ⟨b,(FranciaGrading.result k).1.symm ▸ Algebra.subset_adjoin h⟩
      have hc : constantCoeff b = 0 := by
        rcases h with ⟨i,rfl⟩|⟨⟨i,j⟩,rfl⟩ <;> simp [x,y,z]
      refine ⟨r,rfl,?_⟩
      rw [hc,map_zero,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hn r h)
    | algebraMap a =>
      exact ⟨algebraMap k (A k) a,rfl,by simp [MvPolynomial.algebraMap_eq]⟩
    | add b c _ _ hb hc =>
      obtain ⟨r,rfl,hr⟩ := hb
      obtain ⟨t,rfl,ht⟩ := hc
      exact ⟨r+t,rfl,by rw [map_add,map_add,map_add,map_add,hr,ht]⟩
    | mul b c _ _ hb hc =>
      obtain ⟨r,rfl,hr⟩ := hb
      obtain ⟨t,rfl,ht⟩ := hc
      exact ⟨r*t,rfl,by rw [map_mul,map_mul,map_mul,map_mul,hr,ht]⟩
  have hm := RingHom.ker_isMaximal_of_surjective ε
    (fun a => ⟨algebraMap k (A k) a,constantCoeff_C _ _⟩)
  apply hp
  refine ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum k), PrimeSpectrum.ext ?_⟩
  change RingHom.ker ε = p.asIdeal
  apply hm.eq_of_le p.isPrime.ne_top
  intro r hr
  obtain ⟨t,ht,he⟩ := aux r.val (by rw [← (FranciaGrading.result k).1]; exact r.property)
  have et : t = r := Subtype.ext ht
  change constantCoeff r.val = 0 at hr
  rw [et,hr,map_zero,map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

private lemma invariantFactor (S : Side k s) (r : A k) (hr : r.val ∈ invariants k) :
    ∃ (d : ℕ) (a : S.ring) (c : R k), 0 < d ∧ a ∈ S.gr d ∧
      IsWeightedHomogeneous w c (-degree s d) ∧ r.val = a.val * c := by
  have hx (i : Fin 2) : IsWeightedHomogeneous w (x k i) 1 := by
    fin_cases i
    · exact isWeightedHomogeneous_X k w 0
    · exact isWeightedHomogeneous_X k w 1
  have hy : IsWeightedHomogeneous w (y k) (-1) := isWeightedHomogeneous_X k w 2
  have hz : IsWeightedHomogeneous w (z k) (-2) := isWeightedHomogeneous_X k w 3
  rcases hr with ⟨i,hi⟩|⟨⟨i,j⟩,hi⟩
  · cases s
    · exact ⟨1,⟨_,S.contains 1 _ (hx i)⟩,_,Nat.one_pos,hx i,hy,hi.symm⟩
    · exact ⟨1,⟨_,S.contains 1 _ hy⟩,x k i,Nat.one_pos,hy,by simpa [degree] using hx i,
        hi.symm.trans (mul_comm _ _)⟩
  · change x k i * x k j * z k = r.val at hi
    cases s
    · exact ⟨2,⟨_,S.contains 2 _ ((hx i).mul (hx j))⟩,_,by decide,(hx i).mul (hx j),hz,hi.symm⟩
    · exact ⟨2,⟨_,S.contains 2 _ hz⟩,x k i * x k j,by decide,hz,
        by simpa [degree] using (hx i).mul (hx j),hi.symm.trans (mul_comm _ _)⟩

theorem offVertex [IsAlgClosed k] [CharZero k] (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (U : (Spec (CommRingCat.of (A k))).Opens)
    (h : Disjoint (U : Set _) (Set.range (vertex k))) : IsIso (contraction S e ∣_ U) := by
  apply localUnion
  intro p hp
  obtain ⟨r,hr,hn⟩ := findInvariant (k := k) p (Set.disjoint_left.mp h hp)
  obtain ⟨d,a,c,hd,ha,hc,ht⟩ := invariantFactor S r hr
  exact ⟨PrimeSpectrum.basicOpen r,hn,localizedContraction S e he r a hd ha c hc ht
    (fun h0 => hn ((show r = 0 from Subtype.ext h0).symm ▸ p.asIdeal.zero_mem))⟩

private lemma heightTwo {B : Type u} [CommRing B] [Algebra B (P k)]
    [Algebra.IsIntegral B (P k)] (Q : Ideal (P k)) [Q.IsPrime]
    (i j : Fin 3) (hne : i ≠ j) (hi : X i ∈ Q) (hj : X j ∈ Q) :
    2 ≤ (Q.under B).height := by
  let I := Ideal.span ({X i} : Set (P k))
  have hI : I.IsPrime := (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime
  have h0 : (⊥ : Ideal (P k)) < I :=
    bot_lt_iff_ne_bot.mpr (by simp [I])
  have h1 : I < Q := by
    refine lt_of_le_not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)) (fun h => ?_)
    exact hne (X_dvd_X.mp (Ideal.mem_span_singleton.mp (h hj)))
  have h := Ideal.height_add_one_le_of_lt_of_isPrime
    (show (⊥ : Ideal (P k)).under B < I.under B from Ideal.IsIntegral.under_lt_under h0)
  have hh := Ideal.height_add_one_le_of_lt_of_isPrime
    (show I.under B < Q.under B from Ideal.IsIntegral.under_lt_under h1)
  have h2 : 1 ≤ (I.under B).height := (le_add_self).trans h
  exact le_trans (show (2 : ENat) ≤ (I.under B).height + 1 by simpa [one_add_one_eq_two] using add_le_add_left h2 1) hh

private lemma stalkHeight {B : Type u} [CommRing B] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j] (q : PrimeSpectrum B)
    (hq : 2 ≤ q.asIdeal.height) : 2 ≤ ringKrullDim (Y.presheaf.stalk (j q)) := by
  have hj : IsIso (j.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion j)).2 q
  let i := (asIso (j.stalkMap q) ≪≫ Spec.stalkIso (CommRingCat.of B) q).commRingCatIsoToRingEquiv
  rw [i.ringKrullDim]
  change 2 ≤ ringKrullDim (Localization.AtPrime q.asIdeal)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal]
  exact WithBot.coe_le_coe.mpr hq

private lemma chartVanish (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k))
    {a : S.ring} {d : ℕ} (ha : a ∈ S.gr d) (hd : 0 < d)
    {B : Type u} [CommRing B] (g : Away S.gr a ≃+* B)
    (q : PrimeSpectrum B) (hq : contraction S e (chart S ha hd g q) ∈ Set.range (vertex k))
    (p : R k) (hp : IsWeightedHomogeneous w p 0) (hz : constantCoeff p = 0) :
    ∃ (b : S.ring) (hb : b ∈ S.gr (0 • d)), b.val = p ∧ g (Away.mk S.gr ha 0 b hb) ∈ q.asIdeal := by
  let r : A k := ⟨p,hp⟩
  let t := e.symm r
  have ht : t.val.val = p := by rw [← he t]; simp [t,r]
  have hb : t.val ∈ S.gr (0 • d) := by simp
  refine ⟨t.val,hb,ht,?_⟩
  have eq : fromZeroRingHom S.gr (.powers a) t = Away.mk S.gr ha 0 t.val hb := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk,pow_zero]; rfl
  rw [← eq]
  obtain ⟨w,hw⟩ := hq
  have h : r ∈ (contraction S e (chart S ha hd g q)).asIdeal := by
    rw [← hw]
    exact (show constantCoeff p ∈ w.asIdeal from hz.symm ▸ w.asIdeal.zero_mem)
  change r ∈ ((chart S ha hd g ≫ contraction S e) q).asIdeal at h
  rw [chart,contraction,Category.assoc,Proj.awayι_toSpecZero_assoc] at h
  exact h

private lemma polyHeight (q : PrimeSpectrum (P k)) (i j : Fin 3) (hne : i ≠ j)
    (hi : X i ∈ q.asIdeal) (hj : X j ∈ q.asIdeal) :
    2 ≤ q.asIdeal.height := heightTwo (B := P k) q.asIdeal i j hne hi hj

set_option maxHeartbeats 1000000 in
theorem codimension [IsAlgClosed k] [CharZero k] (s : Bool) (S : Side k s)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))
    (t : Proj S.gr) (ht : contraction S e t ∈ Set.range (vertex k)) :
    2 ≤ ringKrullDim ((Proj S.gr).presheaf.stalk t) := by
  have hx (i : Fin 2) : IsWeightedHomogeneous w (x k i) 1 := by
    fin_cases i
    · exact isWeightedHomogeneous_X k w 0
    · exact isWeightedHomogeneous_X k w 1
  have hy : IsWeightedHomogeneous w (y k) (-1) := isWeightedHomogeneous_X k w 2
  have hz : IsWeightedHomogeneous w (z k) (-2) := isWeightedHomogeneous_X k w 3
  cases s
  · obtain ⟨a,h,f,hf,hcov,_⟩ := totalSpace S
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ t))
    rw [← chartRange S (h i) Nat.one_pos (f i)] at hi
    obtain ⟨q,rfl⟩ := hi
    apply stalkHeight (chart S (h i) Nat.one_pos (f i)) q
    apply polyHeight _ 1 2 (by decide)
    · obtain ⟨b,hb,eb,hm⟩ := chartVanish S e he (h i) Nat.one_pos (f i) q ht _
        ((hx i).mul hy) (by simp [x,y])
      rw [(hf i).2,eb] at hm
      fin_cases i <;> simpa [plusEval,x,y] using hm
    · obtain ⟨b,hb,eb,hm⟩ := chartVanish S e he (h i) Nat.one_pos (f i) q ht _
        (((hx i).mul (hx i)).mul hz) (by simp [x,z])
      rw [(hf i).2,eb] at hm
      fin_cases i <;> simpa [plusEval,x,z] using hm
  · obtain ⟨b,c,hb,hc,f,g,_,_,hcov,hf,hg,_⟩ := quotientPoint S e he
    rw [← chartRange S hb Nat.one_pos f,← chartRange S hc (by decide) g] at hcov
    rcases (show t ∈ Set.range (chart S hb Nat.one_pos f) ∨
        t ∈ Set.range (chart S hc (by decide) g) from hcov.ge (Set.mem_univ t)) with ⟨q,rfl⟩|⟨q,rfl⟩
    · apply stalkHeight (chart S hb Nat.one_pos f) q
      apply polyHeight _ 0 1 (by decide)
      · obtain ⟨r,hr,er,hm⟩ := chartVanish S e he hb Nat.one_pos f q ht _
          ((hx 0).mul hy) (by simp [x,y])
        rw [hf,er] at hm
        simpa [yEval,x,y] using hm
      · obtain ⟨r,hr,er,hm⟩ := chartVanish S e he hb Nat.one_pos f q ht _
          ((hx 1).mul hy) (by simp [x,y])
        rw [hf,er] at hm
        simpa [yEval,x,y] using hm
    · apply stalkHeight (chart S hc (by decide) g) q
      change PrimeSpectrum (invRing k) at q
      have := (SignQuotient.finiteNormal k).2.1
      have hi : (algebraMap (invRing k) (P k)).IsIntegral := fun x => IsIntegral.of_finite _ x
      obtain ⟨Q,rfl⟩ := hi.comap_surjective (fun _ _ h => Subtype.ext h) q
      apply heightTwo (B := invRing k) Q.asIdeal 0 1 (by decide)
      · obtain ⟨r,hr,er,hm⟩ := chartVanish S e he hc (by decide) g _ ht _
          (((hx 0).mul (hx 0)).mul hz) (by simp [x,z])
        change (g _).val ∈ Q.asIdeal at hm
        rw [hg,er] at hm
        apply (Q.isPrime.pow_mem_iff_mem 2 (by decide)).mp
        simpa [zEval,x,z,pow_two] using hm
      · obtain ⟨r,hr,er,hm⟩ := chartVanish S e he hc (by decide) g _ ht _
          (((hx 1).mul (hx 1)).mul hz) (by simp [x,z])
        change (g _).val ∈ Q.asIdeal at hm
        rw [hg,er] at hm
        apply (Q.isPrime.pow_mem_iff_mem 2 (by decide)).mp
        simpa [zEval,x,z,pow_two] using hm


open CategoryTheory.Limits

private abbrev augA (k : Type u) [Field k] : A k →+* k :=
  constantCoeff.comp (A k).val.toRingHom

private def LineReduction {B : Type u} [CommRing B] (f : A k →+* B) (r : B) : Prop :=
  ∃ π : B →+* Polynomial k, π r = Polynomial.X ∧
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (augA k))
      (CommRingCat.ofHom π) (CommRingCat.ofHom Polynomial.C)

private lemma lineReduction {B : Type u} [CommRing B] (f : A k →+* B) (r : B)
    (π : B →+* Polynomial k) (hr : π r = Polynomial.X)
    (hc : ∀ x, π (f x) = Polynomial.C (augA k x))
    (hh : ∀ (T : Type u) [CommRing T] (g h : B →+* T),
      (∀ x, g (f x) = h (f x)) → g r = h r → g = h) : LineReduction f r := by
  let F := CommRingCat.ofHom f
  let G := CommRingCat.ofHom (augA k)
  let p := CommRingCat.ofHom π
  let i := CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)
  have eq : F ≫ p = G ≫ i := CommRingCat.hom_ext (RingHom.ext hc)
  let l (z : PushoutCocone F G) := Polynomial.eval₂RingHom z.inr.hom (z.inl r)
  have hl (z : PushoutCocone F G) : p ≫ CommRingCat.ofHom (l z) = z.inl := by
    apply CommRingCat.hom_ext
    apply hh
    · intro x
      change l z (π (f x)) = z.inl (f x)
      rw [hc]
      have he : z.inl (f x) = z.inr (augA k x) := congrArg (fun m => m x) z.condition
      simp [l,he]
    · change l z (π r) = z.inl r
      simp [hr,l]
  refine ⟨π,hr,⟨⟨eq⟩,⟨PushoutCocone.IsColimit.mk eq (fun z => CommRingCat.ofHom (l z)) hl ?_ ?_⟩⟩⟩
  · intro z
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change l z (Polynomial.C x) = _
    simp [l]
  · intro z m h₁ h₂
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change m (Polynomial.C x) = l z (Polynomial.C x)
      have he : m (Polynomial.C x) = z.inr x := congrArg (fun a => a x) h₂
      simp [he,l]
    · change m Polynomial.X = l z Polynomial.X
      have he : m (π r) = z.inl r := congrArg (fun a => a r) h₁
      rw [hr] at he
      simp [he,l]

private lemma augCheck [IsAlgClosed k] [CharZero k] {B : Type u} [CommRing B] [Algebra k B]
    (f : A k →+* B) (hC : ∀ a, f (algebraMap k (A k) a) = algebraMap k B a)
    (π : B →ₐ[k] Polynomial k) (hz : ∀ x : A k, x.val ∈ invariants k → π (f x) = 0) :
    ∀ x, π (f x) = Polynomial.C (augA k x) := by
  have aux (b : R k) (hb : b ∈ Algebra.adjoin k (invariants k)) :
      ∃ r : A k, r.val = b ∧ π (f r) = Polynomial.C (constantCoeff b) := by
    induction hb using Algebra.adjoin_induction with
    | mem b h =>
      let r : A k := ⟨b,(FranciaGrading.result k).1.symm ▸ Algebra.subset_adjoin h⟩
      refine ⟨r,rfl,?_⟩
      rw [hz r h]
      rcases h with ⟨i,rfl⟩|⟨⟨i,j⟩,rfl⟩ <;> simp [x,y,z]
    | algebraMap a =>
      exact ⟨algebraMap k (A k) a,rfl,by rw [hC,π.commutes];simp [MvPolynomial.algebraMap_eq]⟩
    | add b c _ _ hb hc =>
      obtain ⟨r,rfl,hr⟩ := hb
      obtain ⟨t,rfl,ht⟩ := hc
      exact ⟨r+t,rfl,by simp only [map_add,hr,ht]⟩
    | mul b c _ _ hb hc =>
      obtain ⟨r,rfl,hr⟩ := hb
      obtain ⟨t,rfl,ht⟩ := hc
      exact ⟨r*t,rfl,by simp only [map_mul,hr,ht]⟩
  intro x
  obtain ⟨r,hr,h⟩ := aux x.val (by rw [← (FranciaGrading.result k).1];exact x.property)
  exact (show r = x from Subtype.ext hr) ▸ h

private lemma criterion [IsAlgClosed k] [CharZero k] {B D : Type u}
    [CommRing B] [CommRing D] [Algebra k D] (f : A k →+* B) (r : B)
    (g : B ≃+* D) (π : D →ₐ[k] Polynomial k)
    (hC : ∀ a, g (f (algebraMap k (A k) a)) = algebraMap k D a)
    (hz : ∀ x : A k, x.val ∈ invariants k → π (g (f x)) = 0)
    (hr : π (g r) = Polynomial.X)
    (hh : ∀ (T : Type u) [CommRing T] (m n : D →+* T),
      (∀ x, m (g (f x)) = n (g (f x))) → m (g r) = n (g r) → m = n) : LineReduction f r := by
  apply lineReduction f r (π.toRingHom.comp g.toRingHom) hr
    (augCheck (g.toRingHom.comp f) hC π hz)
  intro T _ m n hm hr
  have eq := hh T (m.comp g.symm.toRingHom) (n.comp g.symm.toRingHom)
    (fun x => by simpa using hm x) (by simpa using hr)
  exact RingHom.ext fun b => by simpa using DFunLike.congr_fun eq (g b)

private lemma polyCriterion [IsAlgClosed k] [CharZero k] {B : Type u} [CommRing B]
    (f : A k →+* B) (r : B) (g : B ≃+* P k) (v : R k →ₐ[k] P k)
    (hv : ∀ t, g (f t) = v t.val)
    (i : Fin 3) (hr : g r = X i)
    (hz : ∀ t : A k, t.val ∈ invariants k →
      aeval (fun j => if j = i then (Polynomial.X : Polynomial k) else 0) (v t.val) = 0)
    (hgen : ∀ j : Fin 3, j ≠ i → ∃ t : A k, v t.val = X j) : LineReduction f r := by
  apply criterion f r g (aeval fun j => if j = i then Polynomial.X else 0)
  · intro a
    rw [hv];exact v.commutes a
  · intro t ht
    rw [hv];exact hz t ht
  · simp [hr]
  intro T _ m n hm he
  apply MvPolynomial.ringHom_ext
  · intro a
    have eq := hm (algebraMap k (A k) a)
    rw [hv,show ((algebraMap k (A k) a).val) = _ from (rfl : _ = algebraMap k (R k) a),v.commutes] at eq
    exact eq
  · intro j
    by_cases h : j = i
    · rw [hr] at he; exact h.symm ▸ he
    obtain ⟨t,ht⟩ := hgen j h
    simpa only [hv,ht] using hm t

private def fromA (S : Side k s) (e : S.gr 0 ≃+* A k) (a : S.ring) :
    A k →+* Away S.gr a := (fromZeroRingHom S.gr (.powers a)).comp e.symm.toRingHom

private lemma fromA_mk (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k))
    {a : S.ring} {d : ℕ} (ha : a ∈ S.gr d) (t : A k) :
    ∃ (b : S.ring) (hb : b ∈ S.gr (0 • d)), b.val = t.val ∧
      fromA S e a t = Away.mk S.gr ha 0 b hb := by
  let u := e.symm t
  refine ⟨u.val,by simp,by rw [← he u];simp [u],?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk,pow_zero];rfl

private lemma fromA_poly (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k))
    {a : S.ring} {d : ℕ} (ha : a ∈ S.gr d) {g : Away S.gr a ≃+* P k}
    {v : R k →ₐ[k] P k} (hg : Computes S ha v g) (t : A k) :
    g (fromA S e a t) = v t.val := by
  obtain ⟨b,hb,ht,eq⟩ := fromA_mk S e he ha t
  rw [eq,hg,ht]

private lemma wtX (k : Type u) [Field k] (i : Fin 2) :
    IsWeightedHomogeneous w (x k i) 1 := by
  fin_cases i
  · exact isWeightedHomogeneous_X k w 0
  · exact isWeightedHomogeneous_X k w 1
private def xy (k : Type u) [Field k] (i : Fin 2) : A k :=
  ⟨x k i * y k,(wtX k i).mul (show IsWeightedHomogeneous w (y k) (-1) from
    isWeightedHomogeneous_X k w 2)⟩
private def xxz (k : Type u) [Field k] (i j : Fin 2) : A k :=
  ⟨x k i * x k j * z k,((wtX k i).mul (wtX k j)).mul
    (show IsWeightedHomogeneous w (z k) (-2) from isWeightedHomogeneous_X k w 3)⟩

private lemma positiveLine [IsAlgClosed k] [CharZero k] (S : Side k false)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))
    {a b : S.ring} (ha : a ∈ S.gr 1) (hb : b ∈ S.gr 1)
    (i j : Fin 2) (hne : i ≠ j) (eb : b.val = x k j)
    {g : Away S.gr a ≃+* P k} (hg : Computes S ha (plusEval k i) g) :
    LineReduction (fromA S e a) (Away.isLocalizationElem ha hb) := by
  apply polyCriterion _ _ g _ (fromA_poly S e he ha hg) 0
  · rw [Away.isLocalizationElem,hg]
    fin_cases i <;> fin_cases j <;> simp_all [plusEval,x]
  · intro t ht
    rcases ht with ⟨l,hl⟩|⟨⟨l,m⟩,hl⟩ <;> rw [← hl] <;>
      fin_cases i <;> simp [plusEval,y,z]
  · intro l hl
    fin_cases l
    · exact (hl rfl).elim
    · exact ⟨xy k i,by fin_cases i <;> simp [xy,plusEval,x,y]⟩
    · exact ⟨xxz k i i,by fin_cases i <;> simp [xxz,plusEval,x,z]⟩

private lemma yLine [IsAlgClosed k] [CharZero k] (S : Side k true)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))
    {b c : S.ring} (hb : b ∈ S.gr 1) (hc : c ∈ S.gr 2) (ec : c.val = z k)
    {g : Away S.gr b ≃+* P k} (hg : Computes S hb (yEval k) g) :
    LineReduction (fromA S e b) (Away.isLocalizationElem hb hc) := by
  apply polyCriterion _ _ g _ (fromA_poly S e he hb hg) 2
  · rw [Away.isLocalizationElem,hg]
    simp [ec,yEval,z]
  · intro t ht
    rcases ht with ⟨l,hl⟩|⟨⟨l,m⟩,hl⟩ <;> rw [← hl] <;>
      fin_cases l <;> simp [yEval,x,y,z]
  · intro l hl
    fin_cases l
    · exact ⟨xy k 0,by simp [xy,yEval,x,y]⟩
    · exact ⟨xy k 1,by simp [xy,yEval,x,y]⟩
    · exact (hl rfl).elim
set_option maxHeartbeats 800000 in
private lemma zLine [IsAlgClosed k] [CharZero k] (S : Side k true)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))
    {b c : S.ring} (hb : b ∈ S.gr 1) (hc : c ∈ S.gr 2) (eb : b.val = y k)
    {g : Away S.gr c ≃+* invRing k}
    (hg : ∀ n (t : S.ring) (ht : t ∈ S.gr (n • 2)),
      (g (Away.mk S.gr hc n t ht)).val = zEval k t.val) :
    LineReduction (fromA S e c) (Away.isLocalizationElem hc hb) := by
  let F := fun t => g (fromA S e c t)
  have hv (t : A k) : (F t).val = zEval k t.val := by
    obtain ⟨a,ha,ht,eq⟩ := fromA_mk S e he hc t
    unfold F
    rw [eq,hg,ht]
  have hC (a : k) : F (algebraMap k (A k) a) = algebraMap k (invRing k) a := by
    apply Subtype.ext
    rw [hv]
    exact (zEval k).commutes a
  have h1 (i : Fin 2) : F (xy k i) = quad k (i.castLE (by decide)) 2 := by
    apply Subtype.ext
    rw [hv]
    fin_cases i <;> simp [xy,x,y,quad,zEval]
  have h2 (i j : Fin 2) : F (xxz k i j) = quad k (i.castLE (by decide)) (j.castLE (by decide)) := by
    apply Subtype.ext
    rw [hv]
    fin_cases i <;> fin_cases j <;> simp [xxz,x,z,quad,zEval]
  have hr : g (Away.isLocalizationElem hc hb) = quad k 2 2 := by
    apply Subtype.ext
    rw [Away.isLocalizationElem,hg]
    simp [quad,zEval,eb,y,pow_two]
  obtain ⟨π,hπ⟩ := rank_one (k := k) (Polynomial.X : Polynomial k) ![0,0,1]
  apply criterion _ _ g π hC
  · intro t ht
    change π (F t) = 0
    rcases ht with ⟨i,hi⟩|⟨⟨i,j⟩,hi⟩
    · rw [show t = xy k i from Subtype.ext hi.symm,h1,hπ]
      fin_cases i <;> simp
    · rw [show t = xxz k i j from Subtype.ext hi.symm,h2,hπ]
      fin_cases i <;> simp
  · rw [hr,hπ];simp
  intro T _ m n hm heq
  change ∀ t, m (F t) = n (F t) at hm
  rw [hr] at heq
  have hq (i j : Fin 3) : m (quad k i j) = n (quad k i j) := by
    have hh (l : Fin 2) := h1 l ▸ hm (xy k l)
    have hh' (l l' : Fin 2) := h2 l l' ▸ hm (xxz k l l')
    have sym (l : Fin 3) : quad k 2 l = quad k l 2 := Subtype.ext (mul_comm _ _)
    fin_cases i <;> fin_cases j
    · exact hh' 0 0
    · exact hh' 0 1
    · exact hh 0
    · exact hh' 1 0
    · exact hh' 1 1
    · exact hh 1
    · change m (quad k 2 0) = n (quad k 2 0); rw [sym]; exact hh 0
    · change m (quad k 2 1) = n (quad k 2 1); rw [sym]; exact hh 1
    · exact heq
  apply RingHom.ext
  exact invariant_induction (fun x => m x = n x)
    (fun a => by rw [← hC]; exact hm _) (fun x y hx hy => by rw [map_add,map_add,hx,hy])
    (fun x i j hx => by rw [map_mul,map_mul,hx,hq])

open private normalizeChart from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
open Specs.SchemeFoundations.GluedAffineLines (affineLine puncturedOpen)

private lemma fractionsInverse {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    {a b : B} {d e : ℕ} (ha : a ∈ G d) (hb : b ∈ G e) :
    awayMap G hb (show a*b = a*b from rfl) (Away.isLocalizationElem ha hb) *
    awayMap G ha (mul_comm a b) (Away.isLocalizationElem hb ha) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul,val_one,Away.isLocalizationElem,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  exact ⟨1,by simp [mul_pow];ring⟩

open Opposite
private abbrev res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op

private lemma sectionsInverse {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    {a b : B} {d e : ℕ} (ha : a ∈ G d) (hb : b ∈ G e)
    (W : (Proj G).Opens) (hw : W = Proj.basicOpen G a ⊓ Proj.basicOpen G b)
    (hl : W ≤ Proj.basicOpen G a) (hr : W ≤ Proj.basicOpen G b) :
    res hl (Proj.awayToSection G a (Away.isLocalizationElem ha hb)) *
    res hr (Proj.awayToSection G b (Away.isLocalizationElem hb ha)) = 1 := by
  rw [← Proj.basicOpen_mul] at hw
  subst W
  have h := congrArg (fun z => Proj.awayToSection G (a*b) z) (fractionsInverse G ha hb)
  rw [map_one,map_mul] at h
  change (Proj.awayToSection G a ≫ res hl) _ * (Proj.awayToSection G b ≫ res hr) _ = 1
  unfold res
  rw [← Proj.awayMap_awayToSection G hb rfl,← Proj.awayMap_awayToSection G ha (mul_comm a b)]
  exact h

private lemma rangePB {X Y U V : Scheme.{u}} {f : X ⟶ Y} {g : U ⟶ V}
    {i : U ⟶ X} {j : V ⟶ Y} [IsOpenImmersion j] (h : IsPullback g i j f) :
    ∃ _hi : IsOpenImmersion i, i.opensRange = f ⁻¹ᵁ j.opensRange := by
  have hi : IsOpenImmersion i := h.isoPullback_hom_snd ▸
    (inferInstance : IsOpenImmersion (h.isoPullback.hom ≫ pullback.snd j f))
  refine ⟨hi,?_⟩
  simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h ⊤

private lemma coordPull {X Y : Scheme.{u}} {R T : CommRingCat.{u}}
    (u : Spec R ⟶ X) (i : Y ⟶ X) (j : Spec T ⟶ Y) (π : R ⟶ T)
    (h : j ≫ i = Spec.map π ≫ u) (U : X.Opens) (V : Y.Opens) (hv : V ≤ i ⁻¹ᵁ U)
    (hj : ⊤ ≤ j ⁻¹ᵁ V) (hu : ⊤ ≤ u ⁻¹ᵁ U) (s : Γ(X,U)) (r : R)
    (hr : u.appLE U ⊤ hu s = (Scheme.ΓSpecIso R).inv r) :
    j.appLE V ⊤ hj (res hv (i.app U s)) = (Scheme.ΓSpecIso T).inv (π r) := by
  change (i.app U ≫ Y.presheaf.map (homOfLE hv).op ≫ j.appLE V ⊤ hj) s = _
  rw [Scheme.Hom.map_appLE,← Scheme.Hom.comp_appLE j i U ⊤ (hj.trans (j.preimage_mono hv))]
  have eq (m n : Spec T ⟶ X) (he : m = n) (hm : ⊤ ≤ m ⁻¹ᵁ U) (hn : ⊤ ≤ n ⁻¹ᵁ U) :
      m.appLE U ⊤ hm = n.appLE U ⊤ hn := by subst n; rfl
  rw [eq _ _ h _ (by rw [Scheme.Hom.comp_preimage,top_le_iff.mp hu];simp),
    ← Scheme.Hom.appLE_comp_appLE (Spec.map π) u U ⊤ ⊤ hu (by simp)]
  have ht : (Spec.map π).appLE ⊤ ⊤ (by simp) = (Spec.map π).appTop :=
    ((Spec.map π).app_eq_appLE (U := ⊤)).symm
  rw [ht,CommRingCat.comp_apply,hr,← CommRingCat.comp_apply,← Scheme.ΓSpecIso_inv_naturality]
  rfl

private lemma fiberChart (S : Side k s) (e : S.gr 0 ≃+* A k)
    {a b : S.ring} {d m : ℕ} (ha : a ∈ S.gr d) (hb : b ∈ S.gr m) (hd : 0 < d) (hm : 0 < m)
    (h : LineReduction (fromA S e a) (Away.isLocalizationElem ha hb))
    {Y : Scheme.{u}} (i : Y ⟶ Proj S.gr) (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : IsPullback i p (contraction S e) (vertex k)) :
    ∃ j : affineLine k ⟶ Y, ∃ _hj : IsOpenImmersion j,
      j.opensRange = i ⁻¹ᵁ Proj.basicOpen S.gr a ∧
      j ≫ p = Spec.map (CommRingCat.ofHom Polynomial.C) ∧
      j ⁻¹ᵁ i ⁻¹ᵁ Proj.basicOpen S.gr b = puncturedOpen k ∧
      ∀ h : ⊤ ≤ j ⁻¹ᵁ i ⁻¹ᵁ Proj.basicOpen S.gr a,
        j.appLE _ ⊤ h (i.app _ (Proj.awayToSection S.gr a (Away.isLocalizationElem ha hb))) =
          (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X := by
  obtain ⟨π,hπ,hpo⟩ := h
  let u := Proj.awayι S.gr a ha hd
  let v := Spec.map (CommRingCat.ofHom π)
  let l := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
  have hpb : IsPullback v l (u ≫ contraction S e) (vertex k) := by
    rw [contraction,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  let j := hp.lift (v ≫ u) l (by rw [Category.assoc];exact hpb.w)
  have hji : j ≫ i = v ≫ u := hp.lift_fst ..
  have hjp : j ≫ p = l := hp.lift_snd ..
  have hs : IsPullback v j u i := hpb.of_bot' hp
  obtain ⟨hj,hr⟩ := rangePB hs
  rw [Proj.opensRange_awayι] at hr
  refine ⟨j,hj,hr,hjp,?_,?_⟩
  · rw [← Scheme.Hom.comp_preimage,hji,Scheme.Hom.comp_preimage,Proj.awayι_preimage_basicOpen S.gr ha hd hb hm]
    exact (PrimeSpectrum.comap_basicOpen π _).trans (congrArg PrimeSpectrum.basicOpen hπ)
  · intro H
    have hu : ⊤ ≤ u ⁻¹ᵁ Proj.basicOpen S.gr a := by rw [← Proj.opensRange_awayι S.gr a ha hd];simp [u]
    have hc := congrArg (fun m => m (Away.isLocalizationElem ha hb)) (normalizeChart S.gr ha hd hu)
    have hq := coordPull u i j (CommRingCat.ofHom π) hji (Proj.basicOpen S.gr a) _ le_rfl H hu _ _ hc
    simpa [res,hπ] using! hq
private lemma pullInverse {X Y : Scheme.{u}} (i : Y ⟶ X) {U V : X.Opens}
    (a : Γ(X,U)) (b : Γ(X,V))
    (h : res (inf_le_right : U ⊓ V ≤ V) b * res (inf_le_left : U ⊓ V ≤ U) a = 1) :
    res (inf_le_right : i ⁻¹ᵁ U ⊓ i ⁻¹ᵁ V ≤ i ⁻¹ᵁ V) (i.app V b) *
    res (inf_le_left : i ⁻¹ᵁ U ⊓ i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U) (i.app U a) = 1 := by
  have hw : i ⁻¹ᵁ U ⊓ i ⁻¹ᵁ V ≤ i ⁻¹ᵁ (U ⊓ V) := by rw [Scheme.Hom.preimage_inf]
  have eq := congrArg (i.appLE _ _ hw) h
  rw [map_mul,map_one] at eq
  have aux {O : X.Opens} (l : U ⊓ V ≤ O) (r : Γ(X,O)) :
      i.appLE _ _ hw (res l r) = res (hw.trans (i.preimage_mono l)) (i.app O r) := by
    change (X.presheaf.map (homOfLE l).op ≫ i.appLE _ _ hw) r = _
    rw [Scheme.Hom.map_appLE];rfl
  rw [aux,aux] at eq
  exact eq

private lemma lineDimension (Y : Scheme.{u}) (j : Bool → (affineLine k ⟶ Y))
    [∀ b, IsOpenImmersion (j b)] (h : ∀ y : Y, y ∈ Set.range (j false) ∨ y ∈ Set.range (j true)) :
    GeoVolumeTwo.schemeDimension Y = 1 := by
  have hd : GeoVolumeTwo.schemeDimension (affineLine k) = 1 := by
    rw [show GeoVolumeTwo.schemeDimension (affineLine k) = _ from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k),
      Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
  refine le_antisymm ?_ (hd.ge.trans (j false).isOpenEmbedding.isInducing.topologicalKrullDim_le)
  unfold GeoVolumeTwo.schemeDimension topologicalKrullDim
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro Z
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨b,y,hy⟩ : ∃ b y, j b y = x := (h x).elim
    (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  subst x
  let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding (j b) (j b).isOpenEmbedding
  let W := e.symm ⟨Z,⟨y,hx⟩⟩
  have eq := congrArg Subtype.val (e.apply_symm_apply ⟨Z,⟨y,hx⟩⟩)
  have heq : Order.coheight Z = Order.coheight W :=
    (congrArg Order.coheight eq.symm).trans ((j b).isOpenEmbedding.coheight_map W)
  rw [heq]
  exact (Order.coheight_le_krullDim W).trans hd.le

private abbrev fiberObj (S : Side k s) (e : S.gr 0 ≃+* A k) :=
  (GeoVolumeTwo.baseChange (vertex k)).obj (Over.mk (contraction S e))

private def FiberResult (S : Side k s) (e : S.gr 0 ≃+* A k) : Prop :=
  Nonempty (fiberObj S e ≅ LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace
    k (ULift.{u} (Fin 2))) ∧ GeoVolumeTwo.schemeDimension (fiberObj S e).left = 1

set_option maxHeartbeats 800000 in
private lemma glueLines (S : Side k s) (e : S.gr 0 ≃+* A k)
    (a : Bool → S.ring) (d : Bool → ℕ) (ha : ∀ b, a b ∈ S.gr (d b))
    (hd : ∀ b, 0 < d b) (hcov : Proj.basicOpen S.gr (a false) ⊔ Proj.basicOpen S.gr (a true) = ⊤)
    (red : ∀ b, LineReduction (fromA S e (a b)) (Away.isLocalizationElem (ha b) (ha (!b)))) :
    FiberResult S e := by
  let Y := (fiberObj S e).left
  let p := (fiberObj S e).hom
  let i : Y ⟶ Proj S.gr := pullback.fst (contraction S e) (vertex k)
  have hp : IsPullback i p (contraction S e) (vertex k) := IsPullback.of_hasPullback _ _
  let V := fun b => Proj.basicOpen S.gr (a b)
  let t := fun b => Proj.awayToSection S.gr (a b) (Away.isLocalizationElem (ha b) (ha (!b)))
  choose j hj hJ hOver hOpp hCoord using
    fun b => fiberChart S e (ha b) (ha (!b)) (hd b) (hd (!b)) (red b) i p hp
  let U := fun b => (j b).opensRange
  have cover (y : Y) : y ∈ Set.range (j false) ∨ y ∈ Set.range (j true) := by
    change y ∈ U false ∨ y ∈ U true
    exact Or.imp (fun hy => (hJ false).ge hy) (fun hy => (hJ true).ge hy)
      (show i y ∈ V false ∨ i y ∈ V true from hcov.ge (Set.mem_univ (i y)))
  refine ⟨?_,lineDimension Y j cover⟩
  have inter (b : Bool) : j b ⁻¹ᵁ (U false ⊓ U true) = puncturedOpen k := by
    rw [Scheme.Hom.preimage_inf]
    cases b
    · rw [show U true = _ from hJ true];simp [U];exact hOpp false
    · rw [show U false = _ from hJ false];simp [U];exact hOpp true
  let r : ∀ b, Γ(Y,U b) := fun b => res (hJ b).le (i.app _ (t b))
  have coord (b : Bool) (h : ⊤ ≤ j b ⁻¹ᵁ U b) :
      (j b).appLE _ ⊤ h (r b) = (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X := by
    change (Y.presheaf.map (homOfLE (hJ b).le).op ≫ (j b).appLE _ ⊤ h) (i.app _ (t b)) = _
    rw [Scheme.Hom.map_appLE]
    exact hCoord b _
  have recip : res (inf_le_right : U false ⊓ U true ≤ U true) (r true) *
      res (inf_le_left : U false ⊓ U true ≤ U false) (r false) = 1 := by
    have h : res (inf_le_right : V false ⊓ V true ≤ V true) (t true) *
        res (inf_le_left : V false ⊓ V true ≤ V false) (t false) = 1 :=
      sectionsInverse S.gr (ha true) (ha false) _ (inf_comm _ _) _ _
    have hh := pullInverse i _ _ h
    have aux (L M : Y.Opens) (hl : L = i ⁻¹ᵁ V false) (hm : M = i ⁻¹ᵁ V true) :
        res (inf_le_right : L ⊓ M ≤ M) (res hm.le (i.app _ (t true))) *
        res (inf_le_left : L ⊓ M ≤ L) (res hl.le (i.app _ (t false))) = 1 := by
      subst L M
      simpa [res] using hh
    exact aux _ _ (hJ false) (hJ true)
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of k)) 1
  obtain ⟨E,hw,_⟩ := SchemeFoundations.ExceptionalProjectiveLineGluing.twoChartProjectiveLine
    k Y p j hOver cover inter r (fun b => coord b _) recip C
  obtain ⟨L⟩ := SchemeFoundations.RelativeProjectiveSpace.fieldModel k 1
  exact ⟨(Over.isoMk E hw) ≪≫ L⟩

private lemma fiberLines [IsAlgClosed k] [CharZero k] (s : Bool) (S : Side k s)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k)) :
    FiberResult S e := by
  cases s
  · obtain ⟨a,h,g,hg,hcov,_⟩ := totalSpace S
    let idx : Bool → Fin 2 := fun b => if b then 1 else 0
    refine glueLines S e (fun b => a (idx b)) (fun _ => 1) (fun b => h (idx b))
      (fun _ => Nat.one_pos) ?_ ?_
    · apply top_unique
      rw [← hcov]
      apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    · intro b
      exact positiveLine S e he (h (idx b)) (h (idx (!b))) _ _
        (show idx b ≠ idx (!b) by cases b <;> decide) (hg _).1 (hg _).2
  · obtain ⟨b,c,hb,hc,f,g,eb,ec,hcov,hf,hg,_⟩ := quotientPoint S e he
    let a : Bool → S.ring := fun l => if l then c else b
    let d : Bool → ℕ := fun l => if l then 2 else 1
    have ha : ∀ l, a l ∈ S.gr (d l) := by
      rintro (_ | _)
      · exact hb
      · exact hc
    apply glueLines S e a d ha (by rintro (_ | _) <;> decide) hcov
    rintro (_ | _)
    · exact yLine S e he hb hc ec hf
    · exact zLine S e he hb hc eb hg

theorem modelGeometry [IsAlgClosed k] [CharZero k] (s : Bool) (S : Side k s)
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k)) :
    geometry S e := by
  obtain ⟨hi,hn⟩ := normalModels s S
  obtain ⟨hf,hd⟩ := fiberLines s S e he
  exact ⟨hi,dimension s S,hn,offVertex S e he,hf,hd,codimension s S e he⟩

theorem result : Specs.GeoVolumeTwo.FranciaCharts.result.{u} := by
  intro k _ _ _
  exact ⟨totalSpace,fun S e h => ⟨modelGeometry false S e h,smoothPositive S e h⟩,
    fun S e h => ⟨modelGeometry true S e h,quotientPoint S e h⟩⟩

end GeoVolumeTwo.FranciaCharts
