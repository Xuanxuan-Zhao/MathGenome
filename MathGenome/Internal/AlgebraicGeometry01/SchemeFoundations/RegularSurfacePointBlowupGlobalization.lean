import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfacePointBlowupGlobalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.Flat.Localization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularSurfacePointBlowupGlobalization

open Specs.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open private blowup_isIso_of_cartier from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pointIdeal_support {Y : Scheme.{u}} {p : Y} (hc : IsClosed ({p} : Set Y)) :
    ((pointIdeal Y p).support : Set Y) = {p} := by
  have : IsClosedImmersion (Y.fromSpecResidueField p) := isClosed_singleton_iff_isClosedImmersion.mp hc
  rw [pointIdeal, Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hc.closure_eq]

private theorem pointIdeal_affine_prime {Y : Scheme.{u}} {p : Y} (hc : IsClosed ({p} : Set Y))
    (U : Y.affineOpens) (hp : p ∈ U.1) :
    (pointIdeal Y p).ideal U = (U.2.primeIdealOf ⟨p, hp⟩).asIdeal := by
  let I := pointIdeal Y p
  let y := U.2.primeIdealOf ⟨p, hp⟩
  have hZ : PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(Y, U)) = {y} := by
    apply U.2.fromSpec.isOpenEmbedding.injective.image_injective
    rw [U.2.fromSpec_image_zeroLocus, ← I.coe_support_inter, pointIdeal_support hc,
      Set.image_singleton, U.2.fromSpec_primeIdealOf]
    exact Set.singleton_inter_of_mem hp
  have hrad : (I.ideal U).IsRadical := by
    have : IsClosedImmersion (Y.fromSpecResidueField p) :=
      isClosed_singleton_iff_isClosedImmersion.mp hc
    change ((pointIdeal Y p).ideal U).IsRadical
    rw [pointIdeal, Scheme.Hom.ker_apply]
    intro x h
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
    change (Y.fromSpecResidueField p).app U.1 (x ^ n) = 0 at hn
    rw [map_pow] at hn
    exact IsNilpotent.eq_zero ⟨n, hn⟩
  have h := congrArg PrimeSpectrum.vanishingIdeal hZ
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hrad.radical,
    PrimeSpectrum.vanishingIdeal_singleton] at h
  exact h

/-- A closed point of height one on an integral regular Noetherian surface
is Cartier, so its point blowup is an isomorphism. -/
theorem heightOnePoint {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegularScheme Y) (p : Y) (hc : IsClosed ({p} : Set Y))
    (hd : ringKrullDim (Y.presheaf.stalk p) = 1) :
    IsEffectiveCartier (pointIdeal Y p) ∧ IsIso (blowup Y (pointIdeal Y p)).hom := by
  classical
  let I := pointIdeal Y p
  suffices h : IsEffectiveCartier I from ⟨h, blowup_isIso_of_cartier I h⟩
  intro z
  by_cases he : z = p
  · subst z
    obtain ⟨U, hU, hp, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show p ∈ (⊤ : Y.Opens) from trivial)
    let V : Y.affineOpens := ⟨U, hU⟩
    let R := Γ(Y, V)
    let S := Y.presheaf.stalk p
    let P : Ideal R := (V.2.primeIdealOf ⟨p, hp⟩).asIdeal
    let G := (Y.presheaf.germ V.1 p hp).hom
    let : Algebra R S := G.toAlgebra
    have hP : P.IsPrime := (V.2.primeIdealOf ⟨p, hp⟩).isPrime
    have hloc : IsLocalization.AtPrime S P := V.2.isLocalization_stalk ⟨p, hp⟩
    have hI : I.ideal V = P := pointIdeal_affine_prime hc V hp
    have hR := IsLocallyNoetherian.component_noetherian V
    have hS : IsRegularLocalRing S := hreg p
    have hdim : (maximalIdeal S).spanFinrank = 1 := by
      have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).trans hd
      exact_mod_cast h
    obtain ⟨hm, hmne⟩ := (Submodule.spanFinrank_eq_one_iff (maximalIdeal S)).mp hdim
    let : (maximalIdeal S).IsPrincipal := hm
    obtain ⟨t, ht⟩ := Submodule.IsPrincipal.principal (maximalIdeal S)
    have htn : t ≠ 0 := by
      intro htt
      exact hmne (by simp [ht, htt])
    have hmap : P.map (algebraMap R S) = maximalIdeal S := IsLocalization.AtPrime.map_eq_maximalIdeal P S
    have htM : t ∈ Ideal.map (algebraMap R S) P := by
      rw [hmap, ht]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨⟨⟨x, hx⟩, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp htM
    have hxs' : algebraMap R S x = t * algebraMap R S s := hxs.symm
    have hsU := IsLocalization.map_units S s
    have hxs0 : x ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hxs'
      exact htn (hsU.mul_right_cancel (hxs'.symm.trans (zero_mul _).symm))
    have hxspan : (Ideal.span {x}).map (algebraMap R S) = maximalIdeal S := by
      rw [Ideal.map_span, Set.image_singleton, hxs', mul_comm t]
      exact (Ideal.span_singleton_mul_left_unit hsU t).trans ht.symm
    obtain ⟨F, hF⟩ := IsNoetherian.noetherian P
    change Ideal.span (F : Set R) = P at hF
    have hf : ∀ y : F, ∃ c : P.primeCompl, (c : R) * y.val ∈ Ideal.span {x} := by
      intro y
      have hy : y.val ∈ P := hF ▸ Ideal.subset_span y.property
      have hh : algebraMap R S y.val ∈ (Ideal.span {x}).map (algebraMap R S) := by
        rw [hxspan, ← hmap]
        exact Ideal.mem_map_of_mem _ hy
      obtain ⟨c, hc, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S _ _).mp hh
      exact ⟨⟨c, hc⟩, h⟩
    choose c hcle using hf
    let f : R := ((∏ y : F, c y) : P.primeCompl).val
    have hfP : f ∉ P := (∏ y : F, c y : P.primeCompl).property
    let W := Y.affineBasicOpen f
    let γ := (Y.presheaf.map (homOfLE (Y.affineBasicOpen_le f)).op).hom
    have hmem : p ∈ W.1 := by
      have h := V.2.fromSpec_preimage_basicOpen f
      have hx : V.2.primeIdealOf ⟨p, hp⟩ ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen f := by
        rw [h]
        exact hfP
      change V.2.fromSpec (V.2.primeIdealOf ⟨p, hp⟩) ∈ Y.basicOpen f at hx
      rw [V.2.fromSpec_primeIdealOf] at hx
      exact hx
    let : Algebra R Γ(Y, W) := γ.toAlgebra
    have hLoc : IsLocalization.Away f Γ(Y, W) := V.2.isLocalization_basicOpen f
    have hgen : I.ideal W = Ideal.span {γ x} := by
      rw [← I.map_ideal_basicOpen, hI, ← hF, Ideal.map_span]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨y, hy, rfl⟩
        let yy : F := ⟨y, hy⟩
        have hdiv : (c yy : R) ∣ f :=
          map_dvd (Submonoid.subtype P.primeCompl) (Finset.dvd_prod_of_mem c (Finset.mem_univ yy))
        have hu : IsUnit (γ (c yy)) := IsLocalization.Away.isUnit_of_dvd (S := Γ(Y, W)) f hdiv
        change γ y ∈ Ideal.span {γ x}
        apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
        rw [← map_mul, ← Set.image_singleton, ← Ideal.map_span]
        exact Ideal.mem_map_of_mem γ (hcle yy)
      · have hx' : x ∈ Ideal.span (F : Set R) := hF.symm ▸ hx
        exact (Ideal.span_singleton_le_iff_mem _).mpr (by
          rw [← Ideal.map_span]
          exact Ideal.mem_map_of_mem γ hx')
    have : Nonempty W.1 := ⟨⟨p, hmem⟩⟩
    have hinj : Function.Injective γ :=
      map_injective_of_isIntegral Y (homOfLE (Y.affineBasicOpen_le f))
    exact ⟨W, hmem, γ x, mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun hh => hxs0 (hinj (hh.trans (map_zero _).symm))), hgen⟩
  · let O : Y.Opens := ⟨({p} : Set Y)ᶜ, hc.isOpen_compl⟩
    have ho : z ∈ O := he
    obtain ⟨U, hU, hz, hsub⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens ho
    let V : Y.affineOpens := ⟨U, hU⟩
    have hZ : PrimeSpectrum.zeroLocus (I.ideal V : Set Γ(Y, V)) = ∅ := by
      apply V.2.fromSpec.isOpenEmbedding.injective.image_injective
      rw [V.2.fromSpec_image_zeroLocus, ← I.coe_support_inter,
        pointIdeal_support hc, Set.image_empty]
      exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hzV⟩ => (hsub hzV) hz
    exact ⟨V, hz, 1, one_mem _, (PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp hZ).trans
      Ideal.span_singleton_one.symm⟩


private theorem fromSpecStalk_flat (Y : Scheme.{u}) (p : Y) : Flat (Y.fromSpecStalk p) := by
  obtain ⟨U, hU, hp, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show p ∈ (⊤ : Y.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hp, IsAffineOpen.fromSpecStalk]
  letI : Algebra Γ(Y, U) (Y.presheaf.stalk p) := (Y.presheaf.germ U p hp).hom.toAlgebra
  let P := (hU.primeIdealOf ⟨p, hp⟩).asIdeal
  let : P.IsPrime := (hU.primeIdealOf ⟨p, hp⟩).isPrime
  have : IsLocalization.AtPrime (Y.presheaf.stalk p) P := hU.isLocalization_stalk ⟨p, hp⟩
  have : Flat (Spec.map (Y.presheaf.germ U p hp)) := by
    apply Flat.SpecMap_iff.mpr
    exact IsLocalization.flat (Y.presheaf.stalk p) P.primeCompl
  infer_instance

private theorem pointIdeal_fromSpecStalk {Y : Scheme.{u}} {p : Y}
    (hc : IsClosed ({p} : Set Y)) :
    imageIdeal (pointIdeal Y p) (Y.fromSpecStalk p) =
      affineIdeal (Y.presheaf.stalk p) (maximalIdeal (Y.presheaf.stalk p)) := by
  obtain ⟨U, hU, hp, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show p ∈ (⊤ : Y.Opens) from trivial)
  let V : Y.affineOpens := ⟨U, hU⟩
  let R := Y.presheaf.stalk p
  let S := Spec R
  let W : S.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let P : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨p, hp⟩).asIdeal
  let : P.IsPrime := (hU.primeIdealOf ⟨p, hp⟩).isPrime
  letI : Algebra Γ(Y, U) R := (Y.presheaf.germ U p hp).hom.toAlgebra
  have : IsLocalization.AtPrime R P := hU.isLocalization_stalk ⟨p, hp⟩
  have hpre : (Y.fromSpecStalk p) ⁻¹ᵁ U = ⊤ := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hp, IsAffineOpen.fromSpecStalk,
      Scheme.Hom.comp_preimage]
    have h : hU.fromSpec ⁻¹ᵁ U = ⊤ := by
      simpa only [hU.opensRange_fromSpec] using hU.fromSpec.preimage_opensRange
    rw [h, Scheme.Hom.preimage_top]
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (imageIdeal (pointIdeal Y p) (Y.fromSpecStalk p)).ideal W = _
  rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections _ _ V W
      (show W.1 ≤ (Y.fromSpecStalk p) ⁻¹ᵁ V.1 by rw [hpre]),
    pointIdeal_affine_prime hc V hp]
  have happ : (Y.fromSpecStalk p).appLE U W.1
      (show W.1 ≤ (Y.fromSpecStalk p) ⁻¹ᵁ U by rw [hpre]) =
      Y.presheaf.germ U p hp ≫ (Scheme.ΓSpecIso R).inv := by
    have hle : W.1 ≤ (Y.fromSpecStalk p) ⁻¹ᵁ U := by rw [hpre]
    have hres : homOfLE hle ≫ homOfLE le_top = 𝟙 (⊤ : S.Opens) := Subsingleton.elim _ _
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hp, Category.assoc, Category.assoc,
      ← S.presheaf.map_comp, ← op_comp, hres, op_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [happ, CommRingCat.hom_comp, ← Ideal.map_map]
  change (P.map (algebraMap _ R)).map (Scheme.ΓSpecIso R).inv.hom = _
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal]
  simp only [affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [show homOfLE (le_top (a := (⊤ : S.Opens))) = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]

private theorem isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) : IsIso (f.stalkMap x) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat A B := Flat.stalkMap f x
  have : IsLocalHom (algebraMap A B) := f.toLRSHom.prop x
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨FaithfulSMul.algebraMap_injective A B, f.stalkMap_surjective x⟩

private theorem isIso_stalkMap_of_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) [IsIso (f ∣_ U)] (x : X) (hx : f x ∈ U) :
    IsIso (f.stalkMap x) := by
  let z : f ⁻¹ᵁ U := ⟨x, hx⟩
  have h : IsIso (((f ⁻¹ᵁ U).ι ≫ f).stalkMap z) := by
    rw [← morphismRestrict_ι, Scheme.Hom.stalkMap_comp]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h
  change IsIso (f.stalkMap ((f ⁻¹ᵁ U).ι z))
  exact (isIso_comp_right_iff _ ((f ⁻¹ᵁ U).ι.stalkMap z)).mp h

private theorem topologicalKrullDim_eq_iSup_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  simp_rw [ringKrullDim_stalk_eq_coheight]
  exact (irreducibleSetEquivPoints (α := X)).toEquiv.iSup_congr
    (fun c => congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)) c))

private theorem reesChart_noetherian {Y : Scheme.{u}} [IsNoetherian Y]
    {I : Y.IdealSheafData} (M : ReesModel I) (U : Y.affineOpens) :
    IsNoetherian (M.algebra.chart U) := by
  let R := Γ(Y, U)
  let A := M.algebra.ring U.1
  let G := M.algebra.grading U.1
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  obtain ⟨e, _⟩ := SchemeFoundations.BlowupOfIdeal.affineRees M U
  have : Algebra.FiniteType R A := (inferInstance : Algebra.FiniteType R (reesAlgebra (I.ideal U))).equiv e.symm
  let e₀ : R ≃+* G 0 :=
    RingEquiv.ofBijective _ (M.algebra.zero_bijective U.1)
  have : IsNoetherianRing (G 0) := isNoetherianRing_of_ringEquiv R e₀
  have : Algebra.FiniteType (G 0) A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := e₀.toRingHom)
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let f := Proj.toSpecZero G
  exact {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }

private theorem blowup_noetherian (Y : Scheme.{u}) [IsNoetherian Y]
    (I : Y.IdealSheafData) : IsNoetherian (blowup Y I).left := by
  obtain ⟨M, hM⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel Y I
  obtain ⟨G⟩ := hM ▸ SchemeFoundations.RelativeProj.gluing Y M.algebra
  let π := (blowup Y I).hom
  have himm (U : Y.affineOpens) : IsOpenImmersion (G.ι.app U) :=
    MorphismProperty.of_isPullback (G.isPullback U) inferInstance
  have hrange (U : Y.affineOpens) :
      Set.range (G.ι.app U) = ((π ⁻¹ᵁ U.1 : (blowup Y I).left.Opens) : Set (blowup Y I).left) := by
    calc
      Set.range (G.ι.app U) = Set.range (pullback.snd U.1.ι π) := by
        let e := (G.isPullback U).isoPullback
        rw [show G.ι.app U = e.hom ≫ pullback.snd U.1.ι π from
          (G.isPullback U).isoPullback_hom_snd.symm]
        change Set.range ((pullback.snd U.1.ι π) ∘ e.hom) = _
        rw [Set.range_comp, (ConcreteCategory.bijective_of_isIso e.hom.base).surjective.range_eq,
          Set.image_univ]
      _ = _ := by rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]; rfl
  let C : (blowup Y I).left.OpenCover :=
    Scheme.Cover.mkOfCovers Y.affineOpens M.algebra.chart (G.ι.app ·) (by
      intro z
      obtain ⟨U, hU, hz, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show π z ∈ (⊤ : Y.Opens) from trivial)
      let V : Y.affineOpens := ⟨U, hU⟩
      have : z ∈ Set.range (G.ι.app V) := (hrange V).symm ▸ hz
      obtain ⟨w, hw⟩ := this
      exact ⟨V, w, hw⟩) himm
  refine {
    toIsLocallyNoetherian := (isLocallyNoetherian_iff_openCover C).mpr
      (fun U => (reesChart_noetherian M U).toIsLocallyNoetherian)
    toCompactSpace := ?_ }
  have : QuasiCompact π := quasiCompact_iff_forall_isAffineOpen.mpr fun U hU => by
    let V : Y.affineOpens := ⟨U, hU⟩
    let j : M.algebra.chart V ⟶ (blowup Y I).left := G.ι.app V
    rw [← hrange V]
    exact @isCompact_range (M.algebra.chart V) (blowup Y I).left _ _
      (reesChart_noetherian M V).toCompactSpace j j.continuous
  exact QuasiCompact.compactSpace_of_compactSpace π

/-- The blowup of a height-two closed point is a regular Noetherian integral surface,
using the corresponding calculation over the two-dimensional regular local ring. -/
theorem pointBlowupGlobalOfLocal : PointBlowupGlobalOfLocalStatement.{u} := by
  intro localSurface Y _ _ hreg hdim p hpclosed hpdim
  classical
  let I := pointIdeal Y p
  let Z := (blowup Y I).left
  let π : Z ⟶ Y := (blowup Y I).hom
  let R := Y.presheaf.stalk p
  let J := affineIdeal R (maximalIdeal R)
  let B := (blowup (Spec R) J).left
  let ρ : B ⟶ Spec R := (blowup (Spec R) J).hom
  let f := Y.fromSpecStalk p
  have : IsRegularLocalRing R := hreg p
  have : Flat f := fromSpecStalk_flat Y p
  obtain ⟨hBint, _, hBreg, hBdim⟩ := localSurface R hpdim
  change topologicalKrullDim B = 2 at hBdim
  have hcomp : ∃ g : B ⟶ Z, IsPullback g ρ π f := by
    have h : ∃ g : (blowup (Spec R) (imageIdeal I f)).left ⟶ Z,
        IsPullback g (blowup (Spec R) (imageIdeal I f)).hom π f := by
      obtain ⟨_, _, _, _, _, _, _, g, hg, _⟩ :=
        SchemeFoundations.BlowupUniversalProperty.flatBaseChange I f
      exact ⟨g, hg.2⟩
    rwa [pointIdeal_fromSpecStalk hpclosed] at h
  obtain ⟨g, hg⟩ := hcomp
  have : IsIntegral B := hBint
  have : Flat g := MorphismProperty.of_isPullback hg.flip inferInstance
  have : IsPreimmersion g :=
    MorphismProperty.of_isPullback hg.flip (show IsPreimmersion f by dsimp [f]; infer_instance)
  let U := I.support.compl
  let W := π ⁻¹ᵁ U
  have hU (y : Y) : y ∈ U ↔ y ≠ p := by
    change y ∉ (I.support : Set Y) ↔ _
    rw [pointIdeal_support hpclosed]
    rfl
  have : IsIso (π ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter Y I
  have hlift (z : Z) (hz : π z = p) : ∃ b : B, g b = z := by
    obtain ⟨b, hb, _⟩ := Scheme.exists_preimage_of_isPullback hg z (closedPoint R)
      (hz.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact ⟨b, hb⟩
  have eB (b : B) : Z.presheaf.stalk (g b) ≃+* B.presheaf.stalk b :=
    letI := isIso_stalkMap_of_flat_preimmersion g b
    (asIso (g.stalkMap b)).commRingCatIsoToRingEquiv
  have eU (z : Z) (hz : z ∈ W) : Y.presheaf.stalk (π z) ≃+* Z.presheaf.stalk z :=
    letI := isIso_stalkMap_of_restrict π U z hz
    (asIso (π.stalkMap z)).commRingCatIsoToRingEquiv
  have hregZ : IsRegularScheme Z := by
    intro z
    by_cases hz : π z = p
    · obtain ⟨b, rfl⟩ := hlift z hz
      let := hBreg b
      exact IsRegularLocalRing.of_ringEquiv (eB b).symm
    · let := hreg (π z)
      exact IsRegularLocalRing.of_ringEquiv (eU z ((hU _).mpr hz))
  have hdimZ : topologicalKrullDim Z = 2 := by
    rw [topologicalKrullDim_eq_iSup_stalk] at hBdim hdim ⊢
    apply le_antisymm
    · apply iSup_le
      intro z
      by_cases hz : π z = p
      · obtain ⟨b, rfl⟩ := hlift z hz
        rw [ringKrullDim_eq_of_ringEquiv (eB b), ← hBdim]
        exact le_iSup (fun b : B => ringKrullDim (B.presheaf.stalk b)) b
      · rw [← ringKrullDim_eq_of_ringEquiv (eU z ((hU _).mpr hz)), ← hdim]
        exact le_iSup (fun y : Y => ringKrullDim (Y.presheaf.stalk y)) (π z)
    · rw [← hBdim]
      apply iSup_le
      intro b
      rw [← ringKrullDim_eq_of_ringEquiv (eB b)]
      exact le_iSup (fun z : Z => ringKrullDim (Z.presheaf.stalk z)) (g b)
  have hred (z : Z) : _root_.IsReduced (Z.presheaf.stalk z) := by
    by_cases hz : π z = p
    · obtain ⟨b, rfl⟩ := hlift z hz
      exact isReduced_of_injective (eB b).toRingHom (eB b).injective
    · let e := (eU z ((hU _).mpr hz)).symm
      exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced Z := @isReduced_of_isReduced_stalk Z hred
  -- The local blowup meets the open complement over the generic point of Y.
  -- Its generic point specializes to the lifts of all points over p.
  have hη : genericPoint Y ∈ U := (hU _).mpr (by
    intro he
    have h₀ : Order.coheight p = 0 := by
      rw [show p = (⊤ : Y) from he.symm, Order.coheight_top]
    have h := ringKrullDim_stalk_eq_coheight p
    rw [hpdim, h₀] at h
    norm_num at h)
  let y₀ : U := ⟨genericPoint Y, hη⟩
  let z₀ : W := inv (π ∣_ U) y₀
  have hz₀ : π z₀.val = genericPoint Y := by
    have hh : (π ∣_ U) z₀ = y₀ := by
      change ((inv (π ∣_ U)) ≫ (π ∣_ U)) y₀ = _
      simp
    change (W.ι ≫ π) z₀ = _
    rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hh]
    rfl
  have hy₀ : genericPoint Y ∈ Set.range f := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes p
  obtain ⟨s, hs⟩ := hy₀
  obtain ⟨b₀, hb₀, _⟩ := Scheme.exists_preimage_of_isPullback hg z₀.val s (hz₀.trans hs.symm)
  have hgenW : g (genericPoint B) ∈ W :=
    ((genericPoint_specializes b₀).map g.continuous).mem_open W.isOpen (hb₀ ▸ z₀.property)
  have hdense : Dense (W : Set Z) := by
    intro z
    by_cases hz : π z = p
    · obtain ⟨b, rfl⟩ := hlift z hz
      exact closure_mono (Set.singleton_subset_iff.mpr hgenW)
        (((genericPoint_specializes b).map g.continuous).mem_closure)
    · exact subset_closure (show z ∈ W from (hU _).mpr hz)
  have : Nonempty U := ⟨y₀⟩
  have : IrreducibleSpace U := (Scheme.Opens.ι (X := Y) U).isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace (W : Set Z) :=
    (asIso (π ∣_ U)).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  have hIrred := (IsIrreducible.of_subtype (s := (W : Set Z))).closure
  rw [hdense.closure_eq] at hIrred
  have : IrreducibleSpace Z := (irreducibleSpace_def Z).mpr hIrred
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced Z, blowup_noetherian Y I, hregZ, hdimZ⟩

end

end SchemeFoundations.RegularSurfacePointBlowupGlobalization
