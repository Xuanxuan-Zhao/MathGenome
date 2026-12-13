import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaResidueFreeLift
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Lifts

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial IntermediateField
open scoped IntermediateField
universe u
namespace GeoVolumeTwo.EtaResidueFreeLift

variable {A K E : Type u} [CommRing A] [IsLocalRing A] [Field K] [Field E]

-- Subtract a lifted polynomial multiple of p before reducing the coefficients.
private lemma reduction (a : A →+* K) (ha : Function.Surjective a)
    (p : A[X]) (q : K[X]) (hp : p.map a = q) :
    ∃ b : AdjoinRoot p →+* AdjoinRoot q, Function.Surjective b ∧
      (∀ t, b (algebraMap A _ t) = algebraMap K _ (a t)) ∧
      RingHom.ker b ≤ (maximalIdeal A).map (algebraMap A _) := by
  let b := AdjoinRoot.map a p q (dvd_of_eq hp.symm)
  have hb : b.comp (AdjoinRoot.mk p) = (AdjoinRoot.mk q).comp (mapRingHom a) := by
    ext <;> simp [b, AdjoinRoot.mk_X]
  have h (r : A[X]) : b (AdjoinRoot.mk p r) = AdjoinRoot.mk q (r.map a) :=
    DFunLike.congr_fun hb r
  refine ⟨b, ?_, fun t => AdjoinRoot.map_of .., ?_⟩
  · intro y
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨s,rfl⟩ := Polynomial.map_surjective a ha r
    exact ⟨_, h s⟩
  · intro y hy
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [RingHom.mem_ker, h, AdjoinRoot.mk_eq_zero] at hy
    obtain ⟨s,hs⟩ := hy
    obtain ⟨t,rfl⟩ := Polynomial.map_surjective a ha s
    have ht : r - p*t ∈ RingHom.ker (mapRingHom a) := by
      change (r - p*t).map a = 0
      rw [Polynomial.map_sub, Polynomial.map_mul, hp, hs, sub_self]
    rw [ker_mapRingHom, IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective a ha)] at ht
    have H := Ideal.mem_map_of_mem (AdjoinRoot.mk p) ht
    rw [Ideal.map_map, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero] at H
    exact H

private lemma localStep {B L : Type u} [CommRing B] [Field L] [Algebra A B]
    [Module.Finite A B] (b : B →+* L) (hb : Function.Surjective b)
    (hk : RingHom.ker b ≤ (maximalIdeal A).map (algebraMap A B)) :
    ∃ _ : IsLocalRing B, (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
  have h := RingHom.ker_isMaximal_of_surjective b hb
  have le (I : Ideal B) [I.IsMaximal] : (maximalIdeal A).map (algebraMap A B) ≤ I :=
    Ideal.map_le_iff_le_comap.mpr (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) I)).symm.le
  let : (RingHom.ker b).IsMaximal := h
  have he := h.eq_of_le (ne_top_of_le_ne_top h.ne_top (le _)) hk
  let : IsLocalRing B := IsLocalRing.of_unique_max_ideal
    ⟨_, h, fun I hI => (h.eq_of_le hI.ne_top (hk.trans (le I))).symm⟩
  exact ⟨inferInstance, he.symm.trans (IsLocalRing.eq_maximalIdeal h)⟩

private lemma simpleStep [Algebra K E] (a : A →+* K) (ha : Function.Surjective a)
    (x : E) (hx : IsIntegral K x) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra A B)
      (_ : Module.Finite A B) (_ : Module.Free A B) (b : B →+* K⟮x⟯),
      (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ∧
      Function.Surjective b ∧ ∀ t, b (algebraMap A B t) = algebraMap K _ (a t) := by
  obtain ⟨p,hp,-,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := a) _).mpr (Polynomial.map_surjective a ha (minpoly K x))) (minpoly.monic hx)
  obtain ⟨c,hc,hca,hk⟩ := reduction a ha p _ hp
  let e := adjoinRootEquivAdjoin K hx
  let b := e.toRingEquiv.toRingHom.comp c
  have hb : Function.Surjective b := e.surjective.comp hc
  have hbk : RingHom.ker b ≤ RingHom.ker c := by
    intro y hy
    apply e.injective
    exact (show e (c y) = 0 from hy).trans (map_zero e).symm
  let : Module.Finite A (AdjoinRoot p) := hm.finite_adjoinRoot
  obtain ⟨hl,he⟩ := localStep b hb (hbk.trans hk)
  refine ⟨_, inferInstance, hl, inferInstance, inferInstance, hm.free_adjoinRoot, b, he, hb, ?_⟩
  intro t
  change e (c _) = _
  rw [hca, e.commutes]

variable {D : Type u} [CommRing D] [IsLocalRing D]

-- Keep the triangle in E throughout, so restriction of scalars preserves it.
private lemma tower [Algebra K E] [FiniteDimensional K E] (r : D →+* K)
    (hr : Function.Surjective r) (L : IntermediateField K E) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra D A)
      (_ : Module.Finite D A) (_ : Module.Free D A) (a : A →+* L),
      (maximalIdeal D).map (algebraMap D A) = maximalIdeal A ∧
      Function.Surjective a ∧ ∀ t, (a (algebraMap D A t) : E) = algebraMap K E (r t) := by
  induction L using IntermediateField.induction_on_adjoin with
  | bot =>
    let e := (botEquiv K E).symm
    refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      e.toRingEquiv.toRingHom.comp r, Ideal.map_id _, e.surjective.comp hr, ?_⟩
    intro t
    change (e (r t) : E) = _
    rw [show e (r t) = algebraMap K _ (r t) from e.commutes (r t)]
    rfl
  | adjoin_simple L x ih =>
    obtain ⟨A,_,_,_,_,_,a,hm,ha,he⟩ := ih
    obtain ⟨B,_,_,_,_,_,b,hn,hb,hba⟩ := simpleStep a ha x (Algebra.IsIntegral.isIntegral x)
    let : Algebra D B := Algebra.compHom B (algebraMap D A)
    have : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨B, inferInstance, inferInstance, inferInstance, Module.Finite.trans A B,
      Module.Free.trans (S := A), b, ?_, hb, ?_⟩
    · rw [IsScalarTower.algebraMap_eq D A B, ← Ideal.map_map, hm, hn]
    · intro t
      change (b (algebraMap D B t) : E) = _
      rw [IsScalarTower.algebraMap_apply D A B, hba]
      exact he t

private lemma baseResidue (p : Spec (.of D)) (hp : p = closedPoint D) :
    ∃ r : D →+* (Spec (.of D)).residueField p, Function.Surjective r ∧
      Spec.map (CommRingCat.ofHom r) = (Spec (.of D)).fromSpecResidueField p := by
  have : p.asIdeal.IsMaximal := by
    rw [hp]
    exact (inferInstance : (maximalIdeal D).IsMaximal)
  let e := Scheme.Spec.residueFieldIso (.of D) p
  refine ⟨e.inv.hom.comp (algebraMap D p.asIdeal.ResidueField),
    e.commRingCatIsoToRingEquiv.symm.surjective.comp
      (Ideal.algebraMap_residueField_surjective p.asIdeal), ?_⟩
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap D p.asIdeal.ResidueField))
    e.inv).trans (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of D) p)

theorem liftResidue {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (x : X.left) (hx : X.hom x = closedPoint D) (hf : (X.hom.residueFieldMap x).hom.Finite) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : Algebra D A) (_ : Module.Finite D A) (_ : Module.Free D A)
      (a : A →+* X.left.residueField x),
      (maximalIdeal D).map (algebraMap D A) = maximalIdeal A ∧
      Function.Surjective a ∧
      Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (algebraMap D A)) =
        X.left.fromSpecResidueField x ≫ X.hom := by
  obtain ⟨r,hr,he⟩ := baseResidue (D := D) _ hx
  let K := (Spec (.of D)).residueField (X.hom x)
  let E := X.left.residueField x
  let f := X.hom.residueFieldMap x
  let : Algebra K E := f.hom.toAlgebra
  have : Module.Finite K E := hf
  obtain ⟨A,_,_,_,_,_,a,hm,ha,hae⟩ := tower r hr (⊤ : IntermediateField K E)
  let e := IntermediateField.topEquiv (F := K) (E := E)
  let b := e.toRingEquiv.toRingHom.comp a
  refine ⟨A, inferInstance, inferInstance, IsNoetherianRing.of_finite D A,
    inferInstance, inferInstance, inferInstance, b, hm, e.surjective.comp ha, ?_⟩
  have hc : CommRingCat.ofHom (algebraMap D A) ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom r ≫ f := by
    ext t
    exact hae t
  rw [← Spec.map_comp, hc, Spec.map_comp, he]
  exact X.hom.SpecMap_residueFieldMap_fromSpecResidueField x

end GeoVolumeTwo.EtaResidueFreeLift
