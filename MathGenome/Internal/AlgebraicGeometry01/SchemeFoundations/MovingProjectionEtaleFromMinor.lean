import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionEtaleFromMinor
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.Fiber

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.MovingProjectionEtaleFromMinor

open Specs.SchemeFoundations.MovingProjectionEtaleFromMinor

noncomputable section

private theorem awayEvaluation_algebraMap {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] (f : B →ₐ[k] k) (g : B) (hg : f g ≠ 0) (b : B) :
    awayEvaluation f g hg (algebraMap B (Localization.Away g) b) = f b :=
  IsLocalization.Away.lift_eq g (isUnit_iff_ne_zero.mpr hg) b

private theorem rationalResidueField_surjective {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] (f : R →ₐ[k] k) :
    Function.Surjective (algebraMap k (rationalPoint f).asIdeal.ResidueField) := by
  let p := (rationalPoint f).asIdeal
  have hf : Function.Surjective f := fun x => ⟨algebraMap k R x, f.commutes x⟩
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  let quotientEquiv : (R ⧸ p) ≃ₐ[k] k := Ideal.quotientKerAlgEquivOfSurjective hf
  have hquotient : Function.Surjective (algebraMap k (R ⧸ p)) := by
    intro x
    refine ⟨quotientEquiv x, ?_⟩
    rw [← quotientEquiv.symm.commutes, Algebra.algebraMap_self_apply]
    exact quotientEquiv.symm_apply_apply x
  rw [IsScalarTower.algebraMap_eq k (R ⧸ p) p.ResidueField]
  exact p.bijective_algebraMap_quotient_residueField.surjective.comp hquotient

private def rationalResidueFieldEquiv {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] (f : R →ₐ[k] k) :
    k ≃ₐ[k] (rationalPoint f).asIdeal.ResidueField :=
  AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨RingHom.injective _, rationalResidueField_surjective f⟩

/-- The coordinate identities and the spanning condition give unramifiedness
at the rational point of the localized chart. -/
theorem unramifiedAt_of_coordinate_minor : unramifiedAtOfCoordinateMinorType := by
  intro k A B _ _ _ _ _ f g hg ψ hfinite n G a hratio hgen
  let F := Localization.Away g
  let eval := awayEvaluation f g hg
  let p := (rationalPoint (eval.comp ψ)).asIdeal
  let q := (rationalPoint eval).asIdeal
  let : Algebra A F := ψ.toRingHom.toAlgebra
  change Algebra.IsUnramifiedAt A q
  have : Algebra.FiniteType A F := RingHom.finiteType_algebraMap.mp hfinite
  have : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  have : q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  refine (Algebra.isUnramifiedAt_iff_map_eq A p q).mpr ⟨?_, ?_⟩
  · let ep : k ≃ₐ[k] p.ResidueField := rationalResidueFieldEquiv (eval.comp ψ)
    let eq : k ≃ₐ[k] q.ResidueField := rationalResidueFieldEquiv eval
    have hsurj : Function.Surjective (algebraMap p.ResidueField q.ResidueField) := by
      intro x
      obtain ⟨c, rfl⟩ := eq.surjective x
      refine ⟨ep c, ?_⟩
      exact (IsScalarTower.algebraMap_apply k p.ResidueField q.ResidueField c).symm
    constructor
    intro x
    obtain ⟨c, rfl⟩ := hsurj x
    exact isSeparable_algebraMap c
  · let T := Localization.AtPrime q
    change p.map (algebraMap A T) = IsLocalRing.maximalIdeal T
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q),
        IsScalarTower.algebraMap_eq A F T, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)
    · have hcontraction : q.comap (algebraMap B F) = (rationalPoint f).asIdeal := by
        ext b
        change eval (algebraMap B F b) = 0 ↔ f b = 0
        rw [awayEvaluation_algebraMap f g hg]
      have compareAt (Q : Ideal B) [Q.IsPrime] (hQ : q.comap (algebraMap B F) = Q) :
          Localization.AtPrime Q ≃ₐ[B] T := by
        subst Q
        exact IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) q
      let comparison := compareAt _ hcontraction
      let minor : Fin n → B :=
        fun r => algebraMap k B (f g) * G r - algebraMap k B (f (G r)) * g
      rw [← IsLocalRing.map_ringEquiv_maximalIdeal comparison.toRingEquiv, ← hgen,
        Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      change comparison (algebraMap B _ (minor r)) ∈ p.map (algebraMap A T)
      rw [comparison.commutes]
      let deviation : A := a r - algebraMap k A (eval (ψ (a r)))
      have hdeviation : deviation ∈ p := by
        change (eval.comp ψ) deviation = 0
        simp [deviation]
      have heval : f g * eval (ψ (a r)) = f (G r) := by
        have h := congrArg (awayEvaluation f g hg) (hratio r)
        simpa only [map_mul, awayEvaluation_algebraMap f g hg] using h
      have hminor : algebraMap B F (minor r) =
          (algebraMap k F (f g) * algebraMap B F g) * ψ deviation := by
        simp only [minor, deviation, map_sub, map_mul, ← IsScalarTower.algebraMap_apply k B F,
          ψ.commutes, mul_sub]
        rw [mul_assoc, hratio r, mul_right_comm (algebraMap k F (f g)) (algebraMap B F g),
          ← map_mul, heval]
      rw [IsScalarTower.algebraMap_apply B F T, hminor, map_mul]
      apply Ideal.mul_mem_left
      change algebraMap F T (algebraMap A F deviation) ∈ p.map (algebraMap A T)
      rw [← IsScalarTower.algebraMap_apply A F T]
      exact Ideal.mem_map_of_mem _ hdeviation

/-- Pass from an unramified affine chart at a point of a finite flat map
to an actual étale open neighborhood in the source. -/
private theorem etale_neighborhood_of_unramified_chart {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π]
    {A B : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    (e : Spec (.of B) ⟶ X) [IsOpenImmersion e] (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (h : e ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (q : PrimeSpectrum B) [Algebra.IsUnramifiedAt A q.asIdeal] :
    ∃ U : X.Opens, e q ∈ U ∧ Etale (U.ι ≫ π) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let v := pullback.lift e g h
  have hv : v ≫ pullback.fst π j = e := pullback.lift_fst _ _ _
  have hv' : v ≫ pullback.snd π j = g := pullback.lift_snd _ _ _
  have : IsOpenImmersion (v ≫ pullback.fst π j) := hv.symm ▸ inferInstanceAs (IsOpenImmersion e)
  have : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst π j)
  have : Flat g := hv' ▸ inferInstanceAs (Flat (v ≫ pullback.snd π j))
  have : LocallyOfFiniteType g := hv' ▸ inferInstanceAs (LocallyOfFiniteType (v ≫ pullback.snd π j))
  have : Algebra.FiniteType A B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap A B))).mp (inferInstanceAs (LocallyOfFiniteType g)))
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)
      (φ := CommRingCat.ofHom (algebraMap A B))).mp (inferInstanceAs (Flat g)))
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsEtaleAt A q.asIdeal := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q.asIdeal
  obtain ⟨s, hs, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) q.asIdeal
  let σ : Spec (.of (Localization.Away s)) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s)))
  let u := σ ≫ e
  have : IsOpenImmersion σ := inferInstance
  have huk : Etale (σ ≫ g) := by
    rw [← Spec.map_comp]
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    change ((algebraMap B (Localization.Away s)).comp (algebraMap A B)).Etale
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.etale_algebraMap.mpr he
  have huπ : Etale (u ≫ π) := by
    change Etale ((σ ≫ e) ≫ π)
    rw [Category.assoc, h, ← Category.assoc]
    infer_instance
  let U := u.opensRange
  have hqs : q ∈ Set.range σ := by
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away s)))
    rwa [PrimeSpectrum.localization_away_comap_range _ s]
  obtain ⟨y, rfl⟩ := hqs
  refine ⟨U, ⟨y, rfl⟩, ?_⟩
  let eu := u.isoOpensRange
  have hcomp' : eu.inv ≫ u = U.ι := Scheme.Hom.isoOpensRange_inv_comp u
  rw [← hcomp', Category.assoc]
  have : Etale (u ≫ π) := huπ
  exact Etale.etale_comp eu.inv (u ≫ π)


/-- The rational point of an unramified projection chart lies in an étale
source open when the projection is finite and flat. -/
theorem etale_neighborhood_of_chart : etaleNeighborhoodOfChartType := by
  intro k A B _ _ _ _ _ _ f g hg ψ X Y π _ _ e _ j _ h
  let : Algebra A (Localization.Away g) := ψ.toRingHom.toAlgebra
  let q := rationalPoint (awayEvaluation f g hg)
  change Algebra.IsUnramifiedAt A q.asIdeal → _
  intro hq
  exact etale_neighborhood_of_unramified_chart π e j h q

end

end SchemeFoundations.MovingProjectionEtaleFromMinor
