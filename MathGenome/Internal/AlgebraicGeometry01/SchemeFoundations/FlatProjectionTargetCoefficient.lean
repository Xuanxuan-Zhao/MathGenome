import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatProjectionTargetCoefficient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StalkPrimeFiltrationMultiplicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Algebraic.Integral
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FlatProjectionTargetCoefficient

open ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.FlatProjectionTargetCoefficient
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler)
open IsLocalRing

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

open private flat_fromSpecStalk isIso_stalkMap_of_flat_preimmersion residueDegree_comp
  residueFinrank_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private residueDegree_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

/-- Pullback to a stalk preserves integrality when its image contains the generic point. -/
private theorem stalkPullback_domain_and_generic {Y V : Scheme.{u}} [IsIntegral V]
    (g : V ⟶ Y) (z : Y) {S : CommRingCat.{u}} (a : Y.presheaf.stalk z ⟶ S)
    (i : Spec S ⟶ V) (hi : IsPullback i (Spec.map a) g (Y.fromSpecStalk z))
    (hz : z ∈ closure ({g (genericPoint V)} : Set Y)) :
    ∃ hS : IsDomain S, letI := hS
      i (⊥ : PrimeSpectrum S) = genericPoint V := by
  haveI : IsPreimmersion i :=
    MorphismProperty.of_isPullback hi.flip (inferInstance : IsPreimmersion (Y.fromSpecStalk z))
  haveI : Flat i := MorphismProperty.of_isPullback hi.flip (flat_fromSpecStalk Y z)
  obtain ⟨p, hp⟩ : g (genericPoint V) ∈ Set.range (Y.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr hz
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback hi (genericPoint V) p hp.symm
  have hgen : IsGenericPoint w (Set.univ : Set (Spec S)) := by
    rw [isGenericPoint_iff_specializes]
    intro v
    refine iff_of_true (i.isEmbedding.toIsInducing.specializes_iff.mp ?_) (Set.mem_univ _)
    rw [hw]
    exact genericPoint_specializes (i v)
  haveI : IrreducibleSpace (Spec S) :=
    (irreducibleSpace_def (Spec S)).mpr (by
      change IsIrreducible (Set.univ : Set (Spec S))
      rw [← hgen.def]
      exact isIrreducible_singleton.closure)
  haveI (x : Spec S) : IsIso (i.stalkMap x) := isIso_stalkMap_of_flat_preimmersion i x
  haveI (x : Spec S) : _root_.IsReduced ((Spec S).presheaf.stalk x) :=
    isReduced_of_injective (inv (i.stalkMap x)).hom (ConcreteCategory.bijective_of_isIso _).1
  haveI : IsReduced (Spec S) := isReduced_of_isReduced_stalk _
  have hS : IsDomain S :=
    (affine_isIntegral_iff S).mp (isIntegral_of_irreducibleSpace_of_isReduced _)
  letI := hS
  refine ⟨hS, ?_⟩
  rw [← genericPoint_eq_bot_of_affine S]
  exact (congrArg i (hgen.eq (genericPoint_spec (Spec S))).symm).trans hw

private theorem specMap_residueDegree_eq_inertia {A S : CommRingCat.{u}} (a : A ⟶ S)
    (w : PrimeSpectrum S) :
    letI : Algebra A S := a.hom.toAlgebra
    (Spec.map a).residueDegree w = w.asIdeal.inertiaDeg A := by
  letI : Algebra A S := a.hom.toAlgebra
  let p : PrimeSpectrum A := (Spec.map a) w
  letI : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal w.asIdeal
  let e := (Spec.stalkIso A p).commRingCatIsoToRingEquiv
  let d := (Spec.stalkIso S w).commRingCatIsoToRingEquiv
  let f := ((Spec.map a).stalkMap w).hom
  let g := Localization.localRingHom p.asIdeal w.asIdeal a.hom rfl
  haveI : IsLocalHom f := (Spec.map a).toLRSHom.prop w
  haveI : IsLocalHom g := Localization.isLocalHom_localRingHom _ _ _ _
  have h : g.comp e.toRingHom = d.toRingHom.comp f := by
    ext x
    apply d.symm.injective
    change d.symm (g (e x)) = d.symm (d (f x))
    rw [RingEquiv.symm_apply_apply]
    exact localRingHom_comp_stalkIso_apply a w x
  haveI : IsLocalRing ((Spec S).presheaf.stalk w) := (Spec S).toLocallyRingedSpace.isLocalRing w
  haveI : IsLocalRing ((Spec A).presheaf.stalk p) := (Spec A).toLocallyRingedSpace.isLocalRing p
  rw [Ideal.inertiaDeg_eq p.asIdeal w.asIdeal]
  refine (residueFinrank_congr f g e d h).trans ?_
  let P := Localization.AtPrime p.asIdeal
  let Q := Localization.AtPrime w.asIdeal
  haveI : IsLocalHom (algebraMap P Q) := ‹IsLocalHom g›
  let al := (ResidueField.map g).toAlgebra
  let m : Module (ResidueField P) (ResidueField Q) := inferInstance
  apply congrArg (fun m => @Module.finrank (ResidueField P) (ResidueField Q) _ _ m)
  apply Module.ext' al.toModule m
  intro r x
  obtain ⟨r, rfl⟩ := residue_surjective r
  obtain ⟨x, rfl⟩ := residue_surjective x
  change ResidueField.map g (residue P r) * residue Q x =
    residue Q (algebraMap P Q r * x)
  rw [ResidueField.map_residue, map_mul]
  rfl


/-- A nonzero element of the finite domain divides a nonzero scalar from the image.
This allows localization at the image scalars to invert every nonzero element. -/
private theorem finiteDomain_genericLocalization {A S : Type*} [CommRing A] [CommRing S]
    [IsDomain S] [Algebra A S] [Module.Finite A S] :
    let p := RingHom.ker (algebraMap A S)
    letI : p.IsPrime := RingHom.ker_isPrime (algebraMap A S)
    IsLocalization (p.primeCompl.map (algebraMap A S)) (Localization.AtPrime (⊥ : Ideal S)) := by
  intro p
  let a := algebraMap A S
  let Q := Localization.AtPrime (⊥ : Ideal S)
  letI : p.IsPrime := RingHom.ker_isPrime a
  letI : Algebra (A ⧸ p) S := (Ideal.Quotient.lift p a (fun _ hx => hx)).toAlgebra
  haveI : IsScalarTower A (A ⧸ p) S :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (A ⧸ p) S := Module.Finite.of_restrictScalars_finite A _ _
  apply (IsLocalization.iff_of_le_of_exists_dvd (S := Q)
    (p.primeCompl.map a) (⊥ : Ideal S).primeCompl ?_ ?_).mpr inferInstance
  · rintro _ ⟨x, hx, rfl⟩
    simpa [p, Ideal.mem_primeCompl_iff, Ideal.mem_bot, RingHom.mem_ker] using hx
  · intro s hs
    have hs' : s ≠ 0 := by simpa [Ideal.mem_primeCompl_iff, Ideal.mem_bot] using hs
    obtain ⟨r, hr, hdvd⟩ := (Algebra.IsIntegral.isIntegral (R := A ⧸ p) s).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hs')
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨a x, ⟨x, fun h => hr (Ideal.Quotient.eq_zero_iff_mem.mpr h), rfl⟩, hdvd⟩

private theorem finiteDomain_genericLength {A S : Type*} [CommRing A] [CommRing S]
    [IsDomain S] [Algebra A S] [Module.Finite A S] :
    let p := RingHom.ker (algebraMap A S)
    letI : p.IsPrime := RingHom.ker_isPrime (algebraMap A S)
    letI : (⊥ : Ideal S).LiesOver p := ⟨rfl⟩
    letI := Localization.AtPrime.algebraOfLiesOver p (⊥ : Ideal S)
    Module.length (Localization.AtPrime p) (Localization.AtPrime (⊥ : Ideal S)) =
      ((⊥ : Ideal S).inertiaDeg A : ℕ∞) := by
  intro p
  letI : p.IsPrime := RingHom.ker_isPrime (algebraMap A S)
  letI : (⊥ : Ideal S).LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p (⊥ : Ideal S)
  let P := Localization.AtPrime p
  let Q := Localization.AtPrime (⊥ : Ideal S)
  letI : IsLocalization (p.primeCompl.map (algebraMap A S)) Q := finiteDomain_genericLocalization
  let j : S →ₗ[A] Q := (IsScalarTower.toAlgHom A S Q).toLinearMap
  haveI : IsLocalizedModule p.primeCompl j := isLocalizedModule_iff_isLocalization.mpr finiteDomain_genericLocalization
  haveI : Module.Finite P Q := Module.Finite.of_isLocalizedModule p.primeCompl j
  letI : IsLocalHom (algebraMap P Q) := by
    rw [Localization.AtPrime.algebraMap_eq p (⊥ : Ideal S)]
    infer_instance
  have hmax : maximalIdeal Q = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := (⊥ : Ideal S)), Ideal.map_bot]
  have he : Function.Bijective (Algebra.ofId Q (ResidueField Q)) := by
    refine ⟨?_, residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Ideal.mem_bot.mp (hmax ▸ (residue_eq_zero_iff x).mp hx)
  let e := AlgEquiv.ofBijective (Algebra.ofId Q (ResidueField Q)) he
  haveI : Module.Finite P (ResidueField Q) :=
    Module.Finite.of_surjective (e.toLinearEquiv.restrictScalars P).toLinearMap
      e.surjective
  haveI : Module.Finite (ResidueField P) (ResidueField Q) :=
    Module.Finite.of_restrictScalars_finite P _ _
  rw [Ideal.inertiaDeg_eq p (⊥ : Ideal S)]
  exact (e.toLinearEquiv.restrictScalars P).length_eq.trans
    ((Module.length_eq_of_surjective (R := ResidueField P) residue_surjective).trans
      (Module.length_eq_finrank _ _))

open private localizedFiltrationLength from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StalkPrimeFiltrationMultiplicity

private theorem support_algebra {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Module.Finite A S] (p : PrimeSpectrum A) :
    p ∈ Module.support A S ↔ RingHom.ker (algebraMap A S) ≤ p.asIdeal := by
  have hAnn : Module.annihilator A S = RingHom.ker (algebraMap A S) := by
    ext a
    rw [Module.mem_annihilator, RingHom.mem_ker]
    refine ⟨fun h => ?_, fun h m => ?_⟩
    · simpa [Algebra.smul_def] using h 1
    · simp [Algebra.smul_def, h]
  rw [Module.support_eq_zeroLocus, hAnn]
  exact PrimeSpectrum.mem_zeroLocus _ _

private theorem support_quotient {A : Type*} [CommRing A] (a b : PrimeSpectrum A) :
    b ∈ Module.support A (A ⧸ a.asIdeal) ↔ a ≤ b := by
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  exact PrimeSpectrum.mem_zeroLocus _ _

private theorem finiteDomain_primeFiltration_count {A S : Type*} [CommRing A] [CommRing S]
    [IsDomain S] [Algebra A S] [Module.Finite A S]
    (F : CommutativeAlgebraNotes.PrimeFiltration A S) :
    let p := PrimeSpectrum.comap (algebraMap A S) (⊥ : PrimeSpectrum S)
    (by classical exact ∑ j : Fin F.length, if F.prime j = p then 1 else 0 : ℕ) =
      (⊥ : Ideal S).inertiaDeg A := by
  classical
  intro p
  let P := Localization.AtPrime p.asIdeal
  let Q := Localization.AtPrime (⊥ : Ideal S)
  letI : (⊥ : Ideal S).LiesOver p.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal (⊥ : Ideal S)
  let j : S →ₗ[A] Q := (IsScalarTower.toAlgHom A S Q).toLinearMap
  haveI : IsLocalizedModule p.asIdeal.primeCompl j :=
    isLocalizedModule_iff_isLocalization.mpr finiteDomain_genericLocalization
  have hmin (p' : PrimeSpectrum A) (hp' : p' ∈ Module.support A S) (hle : p' ≤ p) :
      p' = p := le_antisymm hle ((support_algebra p').mp hp')
  have h := (localizedFiltrationLength (S := P) F p j hmin).symm.trans
    (finiteDomain_genericLength (A := A) (S := S))
  have hc : ((∑ j : Fin F.length, if F.prime j = p then 1 else 0 : ℕ) : ℕ∞) =
      ∑ j : Fin F.length, if F.prime j = p then 1 else 0 := by
    push_cast
    exact Finset.sum_congr rfl fun j _ => by split <;> rfl
  exact_mod_cast hc.trans h

open private reducedClosure_stalkPrime reducedClosure_range pointDim_lt_of_strictSpecialization
  primePairEuler_eq_zero_of_lower_grade torCoefficient_reducedClosures_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private mem_genericPoints_of_specializes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private sum_prime_quotients_left intersectionEuler_congr_left from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.PrimeQuotientReduction
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (intersectionEuler)

private theorem generization_eq_of_bound {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    {d : ℤ} (z : CyclePoint Y d) {w : Y} (hw : w ⤳ z.val)
    (hb : pointDim w ≤ dimBound d) : w = z.val := by
  by_contra hne
  have hlt := pointDim_lt_of_strictSpecialization q hw (Ne.symm hne)
  have hdim : pointDim z.val = dimBound d := z.prop.2.trans (ite_eq_left z.prop.1).symm
  exact (not_lt_of_ge (hdim.symm ▸ hb)) hlt

/-- At a proper target intersection the finite stalk model has Euler coefficient
given by the intersection with the reduced image, weighted by the generic degree. -/
theorem finite_model_euler_eq_image_coefficient : finiteModelEulerEqImageCoefficientType.{u} := by
  classical
  intro k _ _ Y V _ _ _ q _ _ _ ny hny g _ r s y η h d hh hbound z hz S a ha i hi A
  letI : Algebra A S := a.hom.toAlgebra
  haveI : Module.Finite A S := ha
  haveI : IsRegularLocalRing A := ProperIntersectionTorCycle.smoothStalks q z.val
  obtain ⟨hS, hgeneric⟩ := stalkPullback_domain_and_generic g z.val a i hi hz.1
  letI := hS
  let w : PrimeSpectrum S := ⊥
  let p : PrimeSpectrum A := (Spec.map a) w
  have hp : Y.fromSpecStalk z.val p = h := by
    have hw := congrArg (fun f : Spec S ⟶ Y => f w) hi.w
    exact hw.symm.trans (congrArg g hgeneric)
  obtain ⟨b, hb⟩ : ∃ b : PrimeSpectrum A, Y.fromSpecStalk z.val b = y.val := by
    change y.val ∈ Set.range (Y.fromSpecStalk z.val)
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr hz.2
  have hdegree : (⊥ : Ideal S).inertiaDeg A = g.residueDegree η := by
    haveI : IsPreimmersion i :=
      MorphismProperty.of_isPullback hi.flip (inferInstance : IsPreimmersion (Y.fromSpecStalk z.val))
    have heq := congrArg (fun f : Spec S ⟶ Y => f.residueDegree w) hi.w
    rw [residueDegree_comp i g w, residueDegree_comp (Spec.map a) (Y.fromSpecStalk z.val) w,
      residueDegree_preimmersion i w, residueDegree_preimmersion (Y.fromSpecStalk z.val) _,
      mul_one, one_mul] at heq
    change g.residueDegree (i (⊥ : PrimeSpectrum S)) = (Spec.map a).residueDegree w at heq
    rw [hgeneric, specMap_residueDegree_eq_inertia] at heq
    exact heq.symm
  let N := ModuleCat.of A (A ⧸ b.asIdeal)
  have hisolated : ∀ t : PrimeSpectrum A, p ≤ t → b ≤ t → t = closedPoint A := by
    intro t hpt hbt
    let v := Y.fromSpecStalk z.val t
    have hmem : v ∈ closure ({h} : Set Y) ∩ closure ({y.val} : Set Y) := by
      constructor
      · rw [← hp]
        exact (((PrimeSpectrum.le_iff_specializes _ _).mp hpt).map
          (Y.fromSpecStalk z.val).continuous).mem_closure
      · rw [← hb]
        exact (((PrimeSpectrum.le_iff_specializes _ _).mp hbt).map
          (Y.fromSpecStalk z.val).continuous).mem_closure
    apply (Y.fromSpecStalk z.val).isEmbedding.injective
    rw [Scheme.fromSpecStalk_closedPoint]
    have hv : v ⤳ z.val := by
      change v ∈ {v | v ⤳ z.val}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨t, rfl⟩
    exact generization_eq_of_bound q z hv (hbound v hmem)
  have hsupport : Module.support A S ∩ Module.support A N ⊆ {closedPoint A} := by
    intro t ht
    exact hisolated t ((support_algebra t).mp ht.1) ((support_quotient b t).mp ht.2)
  have htest : Nonempty (ModuleStalk (closedModule (reducedClosureι y.val)) z.val
      ≃ₗ[A] (A ⧸ b.asIdeal)) := hb ▸ reducedClosure_stalkPrime z.val b
  obtain ⟨etest⟩ := htest
  have hright :
      cutoffEuler (ModuleCat.of A S) (stalkModule (closedModule (reducedClosureι y.val)) z.val)
        (maximalIdeal A).spanFinrank = intersectionEuler (ModuleCat.of A S) N := by
    exact (CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler_symm _ _ _).trans
      ((intersectionEuler_congr_left (M' := N) etest _).trans
        (CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler_symm _ _ _))
  obtain ⟨F⟩ := CommutativeAlgebraNotes.PrimeFiltration.exists_filtration A S
  have hcoeff : intersectionCycle d (reducedClosureι h) (reducedClosureι y.val) z =
      intersectionEuler (ModuleCat.of A (A ⧸ p.asIdeal)) N := by
    let U : Set Y := closure ({h} : Set Y) ∩ closure ({y.val} : Set Y)
    have hU : IsClosed U := isClosed_closure.inter isClosed_closure
    letI : TopologicalSpace ↥U := instTopologicalSpaceSubtype (X := Y)
    haveI : QuasiSober ↥U := (IsClosedEmbedding.subtypeVal (X := Y) hU).quasiSober
    have hzgen : z.val ∈ genericPointsIn U := by
      refine ⟨⟨z.val, hz⟩, mem_genericPoints_of_specializes ?_, rfl⟩
      intro v hv
      exact Subtype.ext (generization_eq_of_bound q z (hv.map continuous_subtype_val)
        (hbound v.val v.prop))
    have hrange : IntersectionSupport (reducedClosureι h) (reducedClosureι y.val) = U := by
      unfold IntersectionSupport
      rw [reducedClosure_range, reducedClosure_range]
    change (if z.val ∈ genericPointsIn _ then _ else 0) = _
    rw [ite_eq_left (hrange.symm ▸ hzgen)]
    exact (hp ▸ hb ▸ torCoefficient_reducedClosures_eq z.val p b)
  -- Every factor away from the generic image has strictly smaller dimension.
  have hfactors (j : Fin F.length) :
      intersectionEuler (ModuleCat.of A (A ⧸ (F.prime j).asIdeal)) N =
        if F.prime j = p then intersectionEuler (ModuleCat.of A (A ⧸ p.asIdeal)) N else 0 := by
    split
    · rename_i heq
      rw [heq]
    · rename_i hne
      have hF := F.factor_support_subset j ((support_quotient (F.prime j) (F.prime j)).mpr le_rfl)
      have hle : p ≤ F.prime j := (support_algebra _).mp hF
      have hspec := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map
        (Y.fromSpecStalk z.val).continuous
      have hstrict := pointDim_lt_of_strictSpecialization q hspec
        (fun e => hne ((Y.fromSpecStalk z.val).isEmbedding.injective e))
      have hdimH : pointDim (Y.fromSpecStalk z.val p) = dimBound r :=
        hp.symm ▸ hh.2.trans (ite_eq_left hh.1).symm
      have hdimY : pointDim (Y.fromSpecStalk z.val b) = dimBound s :=
        hb.symm ▸ y.prop.2.trans (ite_eq_left y.prop.1).symm
      exact primePairEuler_eq_zero_of_lower_grade q ny hny r s z (F.prime j) b
        (hstrict.le.trans_eq hdimH) hdimY.le (Or.inl (hstrict.trans_eq hdimH))
        ((Set.inter_subset_inter_left _ (F.factor_support_subset j)).trans hsupport)
  rw [hright, sum_prime_quotients_left _ N F hsupport, hcoeff]
  simp_rw [hfactors]
  let c := intersectionEuler (ModuleCat.of A (A ⧸ p.asIdeal)) N
  calc
    (∑ j : Fin F.length, if F.prime j = p then c else 0) =
        (∑ j : Fin F.length, if F.prime j = p then 1 else 0 : ℤ) * c := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          split <;> simp_all
    _ = (g.residueDegree η : ℤ) * c := by
      have hcount : (∑ j : Fin F.length, if F.prime j = p then 1 else 0 : ℕ) =
          (⊥ : Ideal S).inertiaDeg A := finiteDomain_primeFiltration_count F
      rw [← hdegree, ← hcount]
      push_cast
      apply congrArg (· * c)
      exact Finset.sum_congr rfl fun j _ => by split <;> rfl

end
end SchemeFoundations.FlatProjectionTargetCoefficient
