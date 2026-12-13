import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEtalePointLift
import Mathlib.RingTheory.RingHom.StandardSmooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
namespace GeoVolumeTwo.EtaEtalePointLift
set_option backward.isDefEq.respectTransparency.types false

private lemma liftCoordinates {R A K : CommRingCat.{u}} {n : ℕ}
    (a : A ⟶ K) (ha : Function.Surjective a.hom) (b : R ⟶ A)
    (v : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ K)
    (hv : CommRingCat.ofHom MvPolynomial.C ≫ v = b ≫ a) :
    ∃ t : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ A,
      CommRingCat.ofHom MvPolynomial.C ≫ t = b ∧ t ≫ a = v := by
  choose z hz using fun i : Fin n => ha (v.hom (MvPolynomial.X i))
  refine ⟨CommRingCat.ofHom (MvPolynomial.eval₂Hom b.hom z), ?_, ?_⟩
  · ext r
    exact MvPolynomial.eval₂Hom_C _ _ _
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change a.hom (MvPolynomial.eval₂Hom b.hom z (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv.symm) r
    · intro i
      change a.hom (MvPolynomial.eval₂Hom b.hom z (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      exact hz i

private lemma pointLocalization {A B K : CommRingCat.{u}} [IsNoetherianRing A]
    (h : A ⟶ B) (hh : h.hom.Etale) (r : B ⟶ K) (q : PrimeSpectrum K) :
    ∃ (p : Ideal B) (_ : p.IsPrime) (E : Type u) (_ : CommRing E) (_ : IsLocalRing E)
      (_ : Algebra B E) (_ : IsLocalization.AtPrime E p) (_ : IsNoetherianRing E),
      PrimeSpectrum.comap (algebraMap B E) (closedPoint E) = PrimeSpectrum.comap r.hom q := by
  let p := PrimeSpectrum.comap r.hom q
  have : IsNoetherianRing B := by
    let := h.hom.toAlgebra
    have : Algebra.Etale A B := hh
    exact Algebra.FiniteType.isNoetherianRing A B
  refine ⟨p.asIdeal, inferInstance, Localization.AtPrime p.asIdeal, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := p.asIdeal))

private lemma pullChart {R A C K : CommRingCat.{u}} {n : ℕ}
    (a : A ⟶ K) (ha : Function.Surjective a.hom) (b : R ⟶ A)
    (v : C ⟶ K) (f : R ⟶ C) (hv : f ≫ v = b ≫ a)
    (g : MvPolynomial (Fin n) R →+* C) (hg : g.comp MvPolynomial.C = f.hom)
    (het : g.Etale) :
    ∃ (B : CommRingCat.{u}) (h : A ⟶ B) (j : C ⟶ B) (r : B ⟶ K),
      h.hom.Etale ∧ f ≫ j = b ≫ h ∧ j ≫ r = v := by
  let w := CommRingCat.ofHom g
  have hw : CommRingCat.ofHom MvPolynomial.C ≫ w = f := CommRingCat.hom_ext hg
  obtain ⟨t, ht, he⟩ := liftCoordinates a ha b (w ≫ v) (by rw [← Category.assoc, hw, hv])
  refine ⟨pushout t w, pushout.inl t w, pushout.inr t w, pushout.desc a v he,
    RingHom.Etale.isStableUnderBaseChange.pushout_inl RingHom.Etale.respectsIso t w het,
    ?_, pushout.inr_desc ..⟩
  rw [← hw, ← ht, Category.assoc, Category.assoc, pushout.condition]

theorem liftPoint : Specs.GeoVolumeTwo.EtaEtalePointLift.liftPoint.{u} := by
  intro D _ _ _ X hs x hx _ A _ _ _ _ _ _ _ a ha hcompat
  obtain ⟨V,hV,U,hU,hxU,e,hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 1) (f := X.hom) x
  obtain ⟨g,hg,het⟩ := hstd.exists_etale_mvPolynomial
  let d := CommRingCat.ofHom (algebraMap D A)
  have hVtop : V = ⊤ := by
    apply closed_point_mem_iff.mp
    rw [← hx]
    exact e hxU
  have hd : Set.range (Spec.map d) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec, hVtop]
    exact Set.subset_univ _
  obtain ⟨b,hb⟩ := Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec (Spec.map d) hd)
  have hb' : Spec.map b ≫ hV.fromSpec = Spec.map d := by rw [hb, IsOpenImmersion.lift_fac]
  have hr : Set.range (X.left.fromSpecResidueField x) ⊆ Set.range hU.fromSpec := by
    rw [Scheme.range_fromSpecResidueField, hU.range_fromSpec]
    exact Set.singleton_subset_iff.mpr hxU
  obtain ⟨v,hv⟩ := Spec.map_surjective
    (IsOpenImmersion.lift hU.fromSpec (X.left.fromSpecResidueField x) hr)
  have hv' : Spec.map v ≫ hU.fromSpec = X.left.fromSpecResidueField x := by
    rw [hv, IsOpenImmersion.lift_fac]
  let f := X.hom.appLE V U e
  have hf : Spec.map f ≫ hV.fromSpec = hU.fromSpec ≫ X.hom :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ _ _ _
  have hc : f ≫ v = b ≫ CommRingCat.ofHom a := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, hf, ← Category.assoc, hv',
      Category.assoc, hb']
    exact hcompat.symm
  obtain ⟨B,h,j,r,hh,hj,hrj⟩ := pullChart (CommRingCat.ofHom a) ha b v f hc g hg het
  obtain ⟨p,hp,E,cE,lE,alg,loc,noeth,hq⟩ :=
    pointLocalization h hh r (closedPoint (X.left.residueField x))
  let i := CommRingCat.ofHom (algebraMap B E)
  refine ⟨B, inferInstance, h.hom, hh, p, hp, E, cE, lE, alg, loc, noeth,
    Spec.map i ≫ Spec.map j ≫ hU.fromSpec, ?_, ?_⟩
  · change _ = Spec.map ((d ≫ h) ≫ i)
    rw [Category.assoc, Category.assoc, ← hf, ← Category.assoc (Spec.map j),
      ← Spec.map_comp, hj, Spec.map_comp, Category.assoc, hb',
      Spec.map_comp, Spec.map_comp]
  · change (Spec.map j ≫ hU.fromSpec) (PrimeSpectrum.comap (algebraMap B E) (closedPoint E)) = x
    rw [hq]
    change (Spec.map r ≫ Spec.map j ≫ hU.fromSpec) (closedPoint (X.left.residueField x)) = x
    rw [← Category.assoc, ← Spec.map_comp, hrj, hv', Scheme.fromSpecResidueField_apply]

end GeoVolumeTwo.EtaEtalePointLift
