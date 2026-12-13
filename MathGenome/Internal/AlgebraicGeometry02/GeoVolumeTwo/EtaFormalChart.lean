import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFormalChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSectionCoordinate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEtaleSectionCompletion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaResidueFreeLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEtalePointLift
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.MvPowerSeries.Ideal

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFormalChart

variable {D E : Type u} [CommRing D] [IsLocalRing D] [CommRing E] [IsLocalRing E]

lemma DepthTwo.map (h : DepthTwo D) (f : D →+* E) [IsLocalHom f]
    (hf : f.FaithfullyFlat) : DepthTwo E := by
  let := f.toAlgebra
  let : Module.FaithfullyFlat D E := hf
  obtain ⟨a,b,ha,hb,hab⟩ := h
  refine ⟨f a, f b, ?_, ?_, hab.of_faithfullyFlat (S := E)⟩
  · exact fun hu => ha (isUnit_of_map_unit f a hu)
  · exact fun hu => hb (isUnit_of_map_unit f b hu)

lemma seriesPrime [IsNoetherianRing D] :
    ((maximalIdeal D).map (algebraMap D (PowerSeries D))).IsPrime := by
  change ((maximalIdeal D).map (MvPowerSeries.C (σ := Unit))).IsPrime
  have h := MvPowerSeries.ker_map_of_fg (σ := Unit) (Ideal.Quotient.mk (maximalIdeal D))
    (IsNoetherian.noetherian _)
  rw [Ideal.mk_ker] at h
  rw [← h]
  exact RingHom.ker_isPrime _

lemma minimal_comap_of_flat {B C : Type u} [CommRing B] [CommRing C]
    (c : B →+* C) (hc : c.Flat) (I : Ideal B) (h : (I.map c).IsPrime) :
    (I.map c).comap c ∈ I.minimalPrimes := by
  let := c.toAlgebra
  have : Module.Flat B C := hc
  let P := I.map c
  have : P.IsPrime := h
  have : (P.under B).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨⟨this, Ideal.le_comap_map⟩, ?_⟩
  intro q hq hle
  have : q.IsPrime := hq.1
  obtain ⟨Q,hQP,_,hQ⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := P.under B) P hle
  have he : q = Q.comap c := Q.over_def q
  have : P ≤ Q := Ideal.map_le_iff_le_comap.mpr (he ▸ hq.2)
  change P.comap c ≤ q
  rw [le_antisymm this hQP]
  exact he.symm.le

lemma chart_of_completion [IsNoetherianRing D] (X : SchemeOverRing D)
    (s : Spec (.of D) ⟶ X.left) (B : Type u) [CommRing B] [Algebra D B]
    [IsNoetherianRing B] (j : Spec (.of B) ⟶ X.left) (r : B →ₐ[D] D)
    [IsOpenImmersion j] (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap D B)))
    (hs : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ j = s)
    (e : AdicCompletion (RingHom.ker r) B ≃ₐ[D] PowerSeries D)
    (he : PowerSeries.constantCoeff.comp (e.toRingEquiv.toRingHom.comp (algebraMap B _)) =
      r.toRingHom) : Chart X s := by
  let c := e.toRingEquiv.toRingHom.comp (algebraMap B _)
  let P := (maximalIdeal D).map (algebraMap D (PowerSeries D))
  have hf : c.Flat := RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective e.bijective)
  have hm : ((maximalIdeal D).map (algebraMap D B)).map c = P := by
    rw [Ideal.map_map]
    have hc : c.comp (algebraMap D B) = algebraMap D (PowerSeries D) := by
      apply RingHom.ext
      intro a
      change e (algebraMap B _ (algebraMap D B a)) = _
      rw [← IsScalarTower.algebraMap_apply, e.commutes]
    rw [hc]
  refine ⟨B, inferInstance, inferInstance, j, r, inferInstance, hj, hs, e, he, hf,
    seriesPrime, ?_, ?_⟩
  · change P.comap c ∈ _
    rw [← hm]
    exact minimal_comap_of_flat c hf _ (hm.symm ▸ seriesPrime)
  · have h : P ≤ (maximalIdeal D).comap PowerSeries.constantCoeff := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      have H : PowerSeries.constantCoeff.comp (algebraMap D (PowerSeries D)) = RingHom.id D :=
        RingHom.ext PowerSeries.constantCoeff_C
      rw [H, Ideal.map_id]
    rw [← he]
    exact Ideal.comap_mono h

lemma Tower.properties {f : D →+* E} (t : Tower D E f) :
    f.Flat ∧ (maximalIdeal D).map f = maximalIdeal E := by
  induction t with
  | refl => exact ⟨RingHom.Flat.id _, Ideal.map_id _⟩
  | step h hm ih =>
    exact ⟨ih.1.comp (RingHom.flat_algebraMap_iff.mpr inferInstance), by
      rw [← Ideal.map_map, ih.2, hm]⟩

lemma Change.properties {f : D →+* E} (hf : Change f) [IsLocalHom f] :
    f.FaithfullyFlat ∧ (maximalIdeal D).map f = maximalIdeal E := by
  obtain ⟨A,_,_,g,t,B,_,h,hh,p,_,_,hl,rfl⟩ := hf
  let k := (algebraMap B E).comp h
  have hf : (k.comp g).Flat := t.properties.1.comp
    ((RingHom.Etale.iff_flat_and_formallyUnramified.mp hh).1.comp
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat E p.primeCompl)))
  constructor
  · let := (k.comp g).toAlgebra
    have : Module.Flat D E := hf
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  · change (maximalIdeal D).map (k.comp g) = _
    rw [← Ideal.map_map, t.properties.2]
    have hk : IsLocalHom k := by
      apply ((local_hom_TFAE k).out 1 3).mpr
      rw [← t.properties.2, Ideal.map_map]
      exact map_maximalIdeal_le _
    let := h.toAlgebra
    let := k.toAlgebra
    have : Algebra.Etale A B := hh
    have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType B E := .of_isLocalization E p.primeCompl
    have : Algebra.EssFiniteType A E := .comp A B E
    have : Algebra.FormallyUnramified B E := .of_isLocalization p.primeCompl
    have : Algebra.FormallyUnramified A E := .comp A B E
    exact Algebra.FormallyUnramified.map_maximalIdeal

lemma Change.closed_fibre {f : D →+* E} (hf : Change f) [IsLocalHom f]
    (p : PrimeSpectrum E) : PrimeSpectrum.comap f p = closedPoint D ↔ p = closedPoint E := by
  constructor
  · intro h
    have hl : maximalIdeal D ≤ p.asIdeal.comap f :=
      (congrArg PrimeSpectrum.asIdeal h).symm.le
    have hm := Ideal.map_le_iff_le_comap.mpr hl
    rw [hf.properties.2] at hm
    exact PrimeSpectrum.ext ((maximalIdeal.isMaximal E).eq_of_le p.isPrime.ne_top hm).symm
  · rintro rfl
    exact PrimeSpectrum.ext (maximalIdeal_comap f)

/-- A composite of finite free local steps with field special fibres can
also be supplied as a single finite free step. -/
lemma lift_of_finite_free_etale (X : SchemeOverRing D) (x : X.left)
    (A : Type u) [CommRing A] [IsLocalRing A] [Algebra D A]
    [Module.Finite D A] [Module.Free D A]
    (hm : (maximalIdeal D).map (algebraMap D A) = maximalIdeal A)
    (B : Type u) [CommRing B] (h : A →+* B) (hh : h.Etale)
    (p : Ideal B) [p.IsPrime] [Algebra B E] [IsLocalization.AtPrime E p]
    [IsNoetherianRing E] (s : Spec (.of E) ⟶ X.left)
    (hs : s ≫ X.hom = Spec.map (CommRingCat.ofHom
      ((algebraMap B E).comp (h.comp (algebraMap D A)))))
    (hx : s (closedPoint E) = x) (hclosed : X.hom x = closedPoint D) :
    ∃ (F : Type u) (_ : CommRing F) (_ : IsLocalRing F) (_ : IsNoetherianRing F)
      (f : D →+* F) (t : Spec (.of F) ⟶ X.left),
      Change f ∧ IsLocalHom f ∧ f.FaithfullyFlat ∧
      t ≫ X.hom = Spec.map (CommRingCat.ofHom f) ∧ t (closedPoint F) = x ∧
      (∀ q : PrimeSpectrum F, PrimeSpectrum.comap f q = closedPoint D ↔ q = closedPoint F) ∧
      (DepthTwo D → DepthTwo F) := by
  let f := (algebraMap B E).comp (h.comp (algebraMap D A))
  have hc : Change f := ⟨A, inferInstance, inferInstance, algebraMap D A,
    Tower.step Tower.refl hm, B, inferInstance, h, hh, p, inferInstance, inferInstance,
    inferInstance, rfl⟩
  have hl : IsLocalHom f := by
    apply ((local_hom_TFAE f).out 1 5).mpr
    have he : PrimeSpectrum.comap f (closedPoint E) = closedPoint D := by
      change (Spec.map (CommRingCat.ofHom f)) (closedPoint E) = _
      rw [← hs]
      exact (congrArg X.hom.base hx).trans hclosed
    exact congrArg PrimeSpectrum.asIdeal he
  exact ⟨E, inferInstance, inferInstance, inferInstance, f, s, hc, hl, hc.properties.1,
    hs, hx, hc.closed_fibre, fun d => d.map f hc.properties.1⟩

/-- Complete along the given section using an étale coordinate vanishing on it. -/
theorem completionChart : Specs.GeoVolumeTwo.EtaFormalChart.completionChart.{u} := by
  intro D _ _ _ X _ s hs
  obtain ⟨B, _, _, _, j, r, g, hj, hjX, hsj, hg, hzero⟩ :=
    EtaSectionCoordinate.sectionCoordinate X s hs
  obtain ⟨e, he⟩ := etaEtaleSectionCompletion r g hg hzero
  exact chart_of_completion X s B j r hjX hsj e he

/-- Make the point rational by a finite free change, then lift it on
an étale neighbourhood localized at the chosen point. -/
theorem liftSection : Specs.GeoVolumeTwo.EtaFormalChart.liftSection.{u} := by
  intro D _ _ _ X _ x hx hfin
  obtain ⟨A, _, _, _, _, _, _, a, hm, ha, hcompat⟩ :=
    EtaResidueFreeLift.liftResidue X x hx hfin
  obtain ⟨B, _, h, hh, p, _, E, _, _, _, _, _, s, hs, hsx⟩ :=
    EtaEtalePointLift.liftPoint X x hx hfin A hm a ha hcompat
  exact lift_of_finite_free_etale X x A hm B h hh p s hs hsx hx

end GeoVolumeTwo.EtaFormalChart
