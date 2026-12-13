import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open SchemeFoundations AssociatedAffineSheaves QuasiCoherentAffineTest
universe u
noncomputable section
namespace GeoVolumeTwo.QCoh
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem coordinates : Specs.GeoVolumeTwo.QCoh.coordinates.{u} :=
  ⟨module_coordinates, module_morphisms, module_affine_test⟩

theorem comparisons : Specs.GeoVolumeTwo.QCoh.comparisons.{u} :=
  ⟨module_restriction, module_tensor_restriction, module_restriction_compatibility, module_pullback⟩

open private flatAt_on_chart from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
open private relativeFlatAt_iff_base flat_of_isLocalizedModule_source from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRelativeFlatLocus

theorem flat : Specs.GeoVolumeTwo.QCoh.flat.{u} := by
  intro X S f U V hU hV hle F M e
  let := (f.appLE U V hle).hom.toAlgebra
  let := Module.restrictScalars Γ(S, U) Γ(X, V) M
  let := IsScalarTower.restrictScalars Γ(S, U) Γ(X, V) M
  have aux (q : PrimeSpectrum Γ(X, V)) :=
    (flatAt_on_chart f hU hV hle F M e q).trans
      (relativeFlatAt_iff_base (A := Γ(S, U)) (M := M) q)
  constructor
  · intro h
    apply Module.flat_of_isLocalized_maximal Γ(X, V) M _
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M)
    intro P hP
    let q : PrimeSpectrum Γ(X, V) := ⟨P, inferInstance⟩
    exact (aux q).mp (h _ (show hV.fromSpec q ∈ V by
      rw [← SetLike.mem_coe, ← hV.range_fromSpec]
      exact Set.mem_range_self q))
  · intro h x hx
    obtain ⟨q, rfl⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hx
    exact (aux q).mpr (flat_of_isLocalizedModule_source (R := Γ(S, U))
      q.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ M))

private abbrev Frame {X Y : Scheme.{u}} (E : X.Modules) (i : Y ⟶ X)
    [IsOpenImmersion i] (d : ℕ) :=
  Nonempty (E.restrict i ≅ SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin d)))

private lemma shrink {X Y Z : Scheme.{u}} {E : X.Modules} {i : Y ⟶ X} {j : Z ⟶ X}
    [IsOpenImmersion i] [IsOpenImmersion j] {d : ℕ}
    (h : Set.range j ⊆ Set.range i) (e : Frame E i d) : Frame E j d := by
  let k := IsOpenImmersion.lift i j h
  have hk : j = k ≫ i := (IsOpenImmersion.lift_fac i j h).symm
  have : IsOpenImmersion (k ≫ i) := hk ▸ inferInstanceAs (IsOpenImmersion j)
  have := IsOpenImmersion.of_comp k i
  let H := restrictFunctor k
  have : PreservesColimitsOfSize.{u,u} H :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (restrictFunctor k))
  exact ⟨(restrictFunctorCongr hk ≪≫ restrictFunctorComp k i).app E ≪≫
    H.mapIso e.some ≪≫ (SheafOfModules.mapFreeIso H (ULift.{u} (Fin d))
      (restrictUnitIso k).symm).symm⟩

variable {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
private def tensorExt (B : Type u) [CommRing B] [Algebra A B] :
    TensorProduct A B M ≃ₗ[B] (ModuleCat.extendScalars (algebraMap A B)).obj M := by
  let B' := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let e₀ : B ≃ₗ[A] B' :=
    { AddEquiv.refl B with map_smul' := fun a b => Algebra.smul_def a b }
  let e := TensorProduct.congr e₀ (LinearEquiv.refl A M)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro c t
  let W := (ModuleCat.extendScalars (algebraMap A B)).obj M
  change (show W from e (c • t)) = c • (show W from e t)
  induction t using TensorProduct.inductionOn with
  | tmul b m => rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]


private abbrev loc (r : A) := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))

private lemma frame_iff (r : A) (d : ℕ) :
    Frame (tilde M) (loc r) d ↔
      Nonempty (LocalizedModule.Away r M ≃ₗ[Localization.Away r]
        (ULift.{u} (Fin d) →₀ Localization.Away r)) := by
  let B := CommRingCat.of (Localization.Away r)
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.Away r))
  let N := ModuleCat.of B (LocalizedModule.Away r M)
  let e : (ModuleCat.extendScalars φ.hom).obj M ≅ N :=
    ((tensorExt M (Localization.Away r)).symm.trans
      (LocalizedModule.equivTensorProduct (Submonoid.powers r) M).symm).toModuleIso
  let a : (tilde M).restrict (loc r) ≅ tilde N :=
    (restrictFunctorIsoPullback (loc r)).app (tilde M) ≪≫
      (modulePullbackComparison A B φ).app M ≪≫ (tilde.functor B).mapIso e
  let b := tildeFinsupp (R := B) (ULift.{u} (Fin d))
  constructor
  · rintro ⟨t⟩
    exact ⟨((tilde.fullyFaithfulFunctor (R := B)).preimageIso (X := N)
      (Y := ModuleCat.of B (ULift.{u} (Fin d) →₀ B)) (a.symm ≪≫ t ≪≫ b.symm)).toLinearEquiv⟩
  · rintro ⟨t⟩
    exact ⟨a ≪≫ (tilde.functor B).mapIso t.toModuleIso ≪≫ b⟩

private lemma localFrame (p : PrimeSpectrum A) (d : ℕ) (U : (Spec A).Opens)
    (hp : p ∈ U) (h : Frame (tilde M) U.ι d) :
    ∃ r : A, p ∈ PrimeSpectrum.basicOpen r ∧ Frame (tilde M) (loc r) d := by
  obtain ⟨_, ⟨r, rfl⟩, hr, le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hp
  refine ⟨r, hr, shrink ?_ h⟩
  rw [U.range_ι]
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).subset.trans le

private lemma frameAt [Module.Finite A M] [Module.Projective A M] (p : PrimeSpectrum A) :
    ∃ U : (Spec A).Opens, p ∈ U ∧ Frame (tilde M) U.ι (Module.rankAtStalk M p) := by
  have := Module.finitePresentation_of_projective A M
  have hf : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) :=
    show p ∈ Module.freeLocus A M by rw [Module.freeLocus_eq_univ_iff.mpr inferInstance]; trivial
  obtain ⟨r, hr, hfree, heq⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (Localization.AtPrime p.asIdeal)
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen r
  have hne : Nontrivial (Localization.Away r) := by
    obtain ⟨q, _⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ r]
      exact hr
    exact q.nontrivial
  have ht : Frame (tilde M) (loc r) (Module.rankAtStalk M p) := by
    apply (frame_iff M r _).mpr
    exact ⟨((Module.finBasis (Localization.Away r) (LocalizedModule.Away r M)).reindex
      ((finCongr heq).trans Equiv.ulift.symm)).repr⟩
  refine ⟨U, hr, shrink ?_ ht⟩
  rw [U.range_ι]
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm.subset

theorem finiteFree : Specs.GeoVolumeTwo.QCoh.finiteFree.{u} := by
  intro A M
  constructor
  · intro h
    have cover (p : PrimeSpectrum A) : ∃ r : A, p ∈ PrimeSpectrum.basicOpen r ∧
        Module.Finite (Localization.Away r) (LocalizedModule.Away r M) ∧
        Module.Free (Localization.Away r) (LocalizedModule.Away r M) := by
      obtain ⟨U, hp, d, e⟩ := h p
      obtain ⟨r, hr, ht⟩ := localFrame M p d U hp e
      obtain ⟨b⟩ := (frame_iff M r d).mp ht
      exact ⟨r, hr, Module.Finite.equiv b.symm, Module.Free.of_equiv b.symm⟩
    choose r hr hfin hfree using cover
    have hs : Ideal.span (Set.range r) = ⊤ := by
      apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
      exact top_unique fun p _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hr p⟩
    have fp : Module.FinitePresentation A M := by
      apply Module.FinitePresentation.of_localizationSpan (Set.range r) hs
      rintro ⟨_, p, rfl⟩
      have hf := hfree p
      have hp : Module.Projective (Localization.Away (r p)) (LocalizedModule.Away (r p) M) :=
        Module.Projective.of_free
      exact @Module.finitePresentation_of_projective _ _ _ _ _ hp (hfin p)
    refine ⟨inferInstance, Module.freeLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_)⟩
    intro p
    have := hfree p
    exact (Module.basicOpen_subset_freeLocus_iff (M := M) (f := r p)).mpr Module.Projective.of_free (hr p)
  · rintro ⟨hf, hp⟩ p
    obtain ⟨U, hu, he⟩ := frameAt M p
    exact ⟨U, hu, _, he⟩

theorem rank : Specs.GeoVolumeTwo.QCoh.rank.{u} := by
  intro A M d
  constructor
  · intro h
    have fl : IsFiniteLocallyFree (tilde M) := by
      intro p
      obtain ⟨U, hu, e⟩ := h p
      exact ⟨U, hu, d, e⟩
    obtain ⟨hf, hp⟩ := (finiteFree A M).mp fl
    refine ⟨hf, hp, fun p => ?_⟩
    obtain ⟨U, hu, e⟩ := h p
    obtain ⟨r, hr, ht⟩ := localFrame M p d U hu e
    obtain ⟨b⟩ := (frame_iff M r d).mp ht
    have hfree := Module.Free.of_equiv b.symm
    obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ r]
      exact hr
    have := q.nontrivial
    rw [← Module.rankAtStalk_eq, ← hq,
      ← Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (Submonoid.powers r) M),
      Module.rankAtStalk_eq_finrank_of_free]
    change Module.finrank (Localization.Away r) (LocalizedModule.Away r M) = d
    rw [b.finrank_eq]
    simp [Module.finrank_finsupp]
  · rintro ⟨hf, hp, hd⟩ p
    have he := frameAt M p
    rw [Module.rankAtStalk_eq, hd] at he
    exact he

theorem reconstruction : Specs.GeoVolumeTwo.QCoh.reconstruction.{u} :=
  fun _ F => isQuasicoherent_iff_isIso_fromTildeΓ F

theorem relativeFlatness : Specs.GeoVolumeTwo.QCoh.relativeFlatness.{u} := by
  intro X S f F hF
  have aux {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
      (hle : V ≤ f ⁻¹ᵁ U) :=
    let _ : IsIso (F.restrict hV.fromSpec).fromTildeΓ :=
      (module_affine_test X F).2.mp hF V hV
    flat f hU hV hle F _ (asIso (F.restrict hV.fromSpec).fromTildeΓ)
  constructor
  · intro h U V hU hV hle
    exact (aux hU hV hle).mp fun x _ => h x
  · intro h x
    obtain ⟨U, hU, hxU, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show f x ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨V, hV, hxV, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ f ⁻¹ᵁ U from hxU)
    exact (aux hU hV hle).mpr (h hU hV hle) x hxV

end GeoVolumeTwo.QCoh
