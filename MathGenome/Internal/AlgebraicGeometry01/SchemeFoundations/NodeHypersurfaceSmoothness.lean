import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NodeHypersurfaceSmoothness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Ideal

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open Specs.SchemeFoundations.NodeHypersurfaceSmoothness
open scoped TensorProduct

universe u

namespace SchemeFoundations.NodeHypersurfaceSmoothness

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A derivation taking a generator of the kernel to a unit splits the conormal map. -/
private theorem formallySmooth_of_unit_direction {k A B : Type u}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FormallySmooth k A]
    (hs : Function.Surjective (algebraMap A B)) (g : A)
    (h : RingHom.ker (algebraMap A B) = Ideal.span {g})
    (D : Derivation k A B) (hD : IsUnit (D g)) : Algebra.FormallySmooth k B := by
  let J := RingHom.ker (algebraMap A B)
  let gJ : J := ⟨g, by change g ∈ RingHom.ker (algebraMap A B); rw [h]; exact Ideal.mem_span_singleton_self g⟩
  obtain ⟨v, hv⟩ := hD
  let T := B ⊗[A] Ω[A⁄k]
  let L : T →ₗ[A] B := (D.liftKaehlerDifferential.liftBaseChange B).restrictScalars A
  let m : A →ₗ[A] J.Cotangent := LinearMap.toSpanSingleton A _ (J.toCotangent gJ)
  have hm : LinearMap.ker (Algebra.linearMap A B) ≤ LinearMap.ker m := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    change a • J.toCotangent gJ = 0
    exact Ideal.Cotangent.smul_eq_zero_of_mem (I := J) (LinearMap.mem_ker.mp ha)
      (J.toCotangent gJ)
  let Q : B →ₗ[A] J.Cotangent := (Algebra.linearMap A B).liftOfSurjective hs ⟨m, hm⟩
  have hQ (a : A) : Q (algebraMap A B a) = a • J.toCotangent gJ :=
    LinearMap.equivOfSurjective_apply hs hm
  let M : B →ₗ[A] B := (LinearMap.mul B B (↑(v⁻¹) : B)).restrictScalars A
  refine (Algebra.FormallySmooth.iff_split_injection hs).mpr ⟨Q ∘ₗ M ∘ₗ L, ?_⟩
  ext z
  obtain ⟨r, rfl⟩ := J.toCotangent_surjective z
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (show r.val ∈ Ideal.span {g} from h ▸ r.2)
  have hr : r = a • gJ := Subtype.ext ha.symm
  rw [hr, map_smul, map_smul]
  congr 1
  change Q (M (L (kerCotangentToTensor k A B (J.toCotangent gJ)))) = _
  have hLg : L (kerCotangentToTensor k A B (J.toCotangent gJ)) = D g := by
    change D.liftKaehlerDifferential.liftBaseChange B (1 ⊗ₜ[A] (KaehlerDifferential.D k A g)) = D g
    rw [LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  have hMg : M (D g) = 1 := by
    change (↑(v⁻¹) : B) * D g = 1
    rw [← hv, Units.inv_mul]
  rw [hLg, hMg, ← map_one (algebraMap A B), hQ, one_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem extendDerivation {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (d : Derivation k A A) :
    ∃ D : Derivation k B B, ∀ x, D (algebraMap A B x) = algebraMap A B (d x) := by
  let l := (Algebra.linearMap A B).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale k A B
  let m := (l.liftBaseChange B).comp e.symm.toLinearMap
  refine ⟨m.compDer (KaehlerDifferential.D k B), fun x => ?_⟩
  change l.liftBaseChange B (e.symm ((KaehlerDifferential.D k B) (algebraMap A B x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  change algebraMap A B (d.liftKaehlerDifferential (KaehlerDifferential.D k A x)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

set_option backward.isDefEq.respectTransparency false in
private theorem quotientSmoothAfterInvertingDirection {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [Algebra.Smooth k B] (d : Derivation k B B) (g : B) :
    let A := Localization.Away (d g)
    Algebra.Smooth k (A ⧸ Ideal.span {algebraMap B A g}) := by
  let A := Localization.Away (d g)
  let g' := algebraMap B A g
  let J : Ideal A := Ideal.span {g'}
  let Q := A ⧸ J
  let : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away (d g)
  let : Algebra.Smooth k A := Algebra.Smooth.comp k B A
  let : Algebra.FormallyEtale B A := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (d g))
  obtain ⟨D, hD⟩ := extendDerivation (B := A) d
  have hu : IsUnit (Ideal.Quotient.mk J (D g')) := by
    have h : D g' = algebraMap B A (d g) := hD g
    rw [h]
    exact (IsLocalization.Away.algebraMap_isUnit (d g)).map (Ideal.Quotient.mk J)
  let : Algebra.FormallySmooth k Q :=
    formallySmooth_of_unit_direction Ideal.Quotient.mk_surjective g' Ideal.mk_ker
      ((Algebra.linearMap A Q).compDer D) hu
  let : Algebra.FinitePresentation k Q := Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_singleton g'))
  exact ⟨inferInstance, inferInstance⟩

private theorem localizedHypersurface_isLocalization {k B : Type u}
    [CommRing k] [CommRing B] [Algebra k B] (d : Derivation k B B) (g : B) :
    letI := (localizedHypersurfaceMap d g).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({g} : Set B)) (d g))
      (LocalizedHypersurface d g) := by
  let A := Localization.Away (d g)
  let I : Ideal B := Ideal.span {g}
  let J : Ideal A := Ideal.span {algebraMap B A g}
  let : Algebra (Hypersurface g) (LocalizedHypersurface d g) :=
    (localizedHypersurfaceMap d g).toRingHom.toAlgebra
  change IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (d g))) (A ⧸ J)
  rw [← Submonoid.map_powers (Ideal.Quotient.mk I)]
  apply IsLocalization.of_surjective (Submonoid.powers (d g)) A
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  · rfl
  · rw [Ideal.mk_ker, Ideal.mk_ker]
    simp [I, J, Ideal.map_span]

/-- The principal open where the image of the directional derivative is invertible is smooth
over the ground field and has the canonical localized hypersurface presentation. -/
theorem smoothDirectionOpen : smoothDirectionOpenType.{u} := by
  intro k B _ _ _ _ d g
  dsimp only
  let H := Hypersurface g
  let Q := LocalizedHypersurface d g
  let h : H := Ideal.Quotient.mk (Ideal.span ({g} : Set B)) (d g)
  let U := directionOpen d g
  let f := localizedHypersurfaceMap d g
  let : Algebra H Q := f.toRingHom.toAlgebra
  let : IsLocalization.Away h Q := localizedHypersurface_isLocalization d g
  let j : Spec (.of Q) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom f.toRingHom)
  let : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (S := Q) h
  have hRange : Set.range U.ι = Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact (PrimeSpectrum.localization_away_comap_range Q h).symm
  let e := IsOpenImmersion.isoOfRangeEq U.ι j hRange
  have hH : e.hom ≫ j = U.ι := IsOpenImmersion.isoOfRangeEq_hom_fac U.ι j hRange
  have hScalar : f.toRingHom.comp (algebraMap k H) = algebraMap k Q :=
    f.comp_algebraMap
  have hFactor : j ≫ Spec.algebraMap k H = Spec.algebraMap k Q := by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap k H = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hScalar]
  have hk : e.hom ≫ Spec.algebraMap k Q = U.ι ≫ Spec.algebraMap k H := by
    rw [← hFactor, ← Category.assoc, hH]
  have hQ : Smooth (Spec.algebraMap k Q) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 <|
      RingHom.smooth_algebraMap.mpr (quotientSmoothAfterInvertingDirection d g)
  refine ⟨?_, e, hH, hk⟩
  rw [← hk]
  exact HasRingHomProperty.comp_of_isOpenImmersion (@Smooth) e.hom (Spec.algebraMap k Q) hQ

/-- The derivative is one modulo the exceptional coordinate, so it avoids every prime
of the hypersurface containing that coordinate. -/
theorem directionalReduction : directionalReductionType.{u} := by
  intro k B _ _ _ d a t g ha ht hg
  let J : Ideal B := Ideal.span {a}
  let q := Ideal.Quotient.mk J
  have hdiff : g - t ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hg, sub_self]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hdiff
  have hg' : g = t + a * r := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp hr
  have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hDerivative : q (d g) = 1 := by
    rw [hg', map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero, add_zero,
      map_add, map_mul, hqa, zero_mul, add_zero, ht, map_one]
  refine ⟨hDerivative, fun p hpa => ?_⟩
  apply (PrimeSpectrum.mem_basicOpen _ p).mpr
  intro hdg
  let P := p.asIdeal.comap (Ideal.Quotient.mk (Ideal.span ({g} : Set B)))
  have hJP : J ≤ P := Ideal.span_le.mpr ((Set.singleton_subset_iff).mpr hpa)
  have hdiffP : d g - 1 ∈ P := hJP <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub, hDerivative, map_one, sub_self]
  have hone : (1 : B) ∈ P := by
    simpa using P.sub_mem hdg hdiffP
  exact p.asIdeal.ne_top_iff_one.mp p.isPrime.ne_top (by simpa [P] using hone)

end

end SchemeFoundations.NodeHypersurfaceSmoothness
