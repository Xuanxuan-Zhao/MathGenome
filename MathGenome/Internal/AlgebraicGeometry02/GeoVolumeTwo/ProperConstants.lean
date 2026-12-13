import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProperConstants
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGlobalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.FormalFunctions (globalBaseMap)
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.ProperConstants
set_option backward.isDefEq.respectTransparency false
open private globalBaseMap_eq globalBaseMap_isPushout appLE_top_top from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem constants (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    [GeometricallyIntegral f] : IsIso f.appTop := by
  let K := AlgebraicClosure k
  let φ := CommRingCat.ofHom (algebraMap k K)
  let g := Spec.map φ
  let p := pullback.snd f g
  have : IsIntegral (pullback f g) := GeometricallyIntegral.isIntegral_of_subsingleton p
  have hi : IsIso (Spec.map (globalBaseMap p)) := by
    rw [isIso_SpecMap_iff, globalBaseMap_eq]
    exact SchemeFoundations.ProperGlobalFunctions.schemeConstants K _ p
  have h := globalBaseMap_isPushout (IsPullback.of_hasPullback f (Spec.map φ))
  have hs : Surjective g := ⟨fun y => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hj : IsIso (Spec.map (globalBaseMap f)) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (h.op.map Scheme.Spec) ⟨⟨hs, inferInstance⟩, inferInstance⟩ hi
  rw [isIso_SpecMap_iff] at hj
  have hh : IsIso (globalBaseMap f) := (ConcreteCategory.isIso_iff_bijective _).mpr hj
  rwa [globalBaseMap_eq, isIso_comp_left_iff] at hh

theorem universal : Specs.GeoVolumeTwo.ProperConstants.universal.{u} := by
  intro k _ X f _ _ T g
  let p := pullback.snd f g
  have hi : IsIso (Specs.SchemeFoundations.AssociatedAffineSheaves.structureMap p) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun i : T.affineOpens => i.1)
    · simpa using T.isBasis_affineOpens
    intro V
    change IsIso (p.app V.1)
    have hp := IsPullback.of_hasPullback f g
    have hw : V.1 ≤ g ⁻¹ᵁ ⊤ := le_top
    have hu : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top
    have he : p ⁻¹ᵁ V.1 = (pullback.fst f g) ⁻¹ᵁ ⊤ ⊓ p ⁻¹ᵁ V.1 := by simp
    have h := (isIso_pushoutSection_iff hp hw hu he).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hp hw hu he
        (isAffineOpen_top _) V.2 (f.isCompact_preimage (isAffineOpen_top _).isCompact)
        (f.isQuasiSeparated_preimage (isAffineOpen_top _).isQuasiSeparated))
    rw [appLE_top_top] at h
    rw [← Scheme.Hom.appLE_eq_app]
    exact h.isIso_inr_of_isIso (constants f)
  exact (TopCat.Sheaf.forget CommRingCat T.toTopCat).map_isIso
    (Specs.SchemeFoundations.AssociatedAffineSheaves.structureMap p)

open SchemeFoundations.LineBundles (sectionEquiv restrictFrame)
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open private isIso_sectionMap_iff unitHom_ext_top globalSectionEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {L : X.Modules}

private lemma natural (t : L ⟶ unit X) {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) :
    X.presheaf.map i.op (t.app U s) = t.app V (restrictSection i s) := by
  exact (t.mapPresheaf.naturality_apply i.op s).symm

private lemma generator_ne [IsIntegral X] (t : L ⟶ unit X) (ht : t ≠ 0)
    {U : X.Opens} (hu : (U : Set X).Nonempty) (s : Γ(L, U)) (hs : IsIso (sectionMap s)) :
    t.app U s ≠ 0 := by
  intro hz
  apply ht
  apply Scheme.Modules.hom_ext
  intro V
  ext v
  change (t.app V v : Γ(X, V)) = 0
  by_cases hv : (V : Set X).Nonempty
  · have hw := nonempty_preirreducible_inter U.isOpen V.isOpen hu hv
    let i : U ⊓ V ⟶ U := homOfLE inf_le_left
    let j : U ⊓ V ⟶ V := homOfLE inf_le_right
    apply @map_injective_of_isIntegral X _ _ _ j hw.to_subtype
    rw [natural, map_zero]
    obtain ⟨a, ha⟩ := ((isIso_sectionMap_iff s).mp hs _ inf_le_left).2 (restrictSection j v)
    have h : t.app _ (restrictSection i s) = 0 := by rw [← natural, hz]; exact map_zero _
    rw [← ha, Scheme.Modules.Hom.app_smul, h, smul_zero]
  · exact TopCat.Presheaf.section_ext X.sheaf V _ _ fun x hx => (hv ⟨x,hx⟩).elim

private lemma dual_mono [IsIntegral X] (hL : IsLineBundle L) (t : L ⟶ unit X)
    (ht : t ≠ 0) : Mono t := by
  constructor
  intro M a b hab
  apply Scheme.Modules.hom_ext
  intro V
  ext v
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  apply TopCat.Presheaf.section_ext F V
  intro x hx
  obtain ⟨U, hu, ⟨e⟩⟩ := hL x
  let W := U ⊓ V
  have hw : x ∈ W := ⟨hu,hx⟩
  have : IsDomain Γ(X, W) := @IsIntegral.component_integral X _ W ⟨⟨x,hw⟩⟩
  let s := (sectionEquiv L W).symm (restrictFrame inf_le_left e).inv
  have hs : IsIso (sectionMap s) := by
    change IsIso ((sectionEquiv L W) s)
    rw [Equiv.apply_symm_apply]
    infer_instance
  have hn := generator_ne t ht ⟨x,hw⟩ s hs
  have inj : Function.Injective (t.app W) := by
    intro y z hy
    have sur := ((isIso_sectionMap_iff s).mp hs W le_rfl).2
    obtain ⟨r, rfl⟩ := sur y
    obtain ⟨q, rfl⟩ := sur z
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      SchemeFoundations.LineBundles.restrictSection_self] at hy
    let c : Γ(X, W) := t.app W s
    have he : r * c = q * c := hy
    rw [mul_right_cancel₀ (show c ≠ 0 from hn) he]
  let i : W ⟶ V := homOfLE inf_le_right
  rw [← F.presheaf.germ_res_apply i x hw, ← F.presheaf.germ_res_apply i x hw]
  apply congrArg
  apply inj
  change t.app W (restrictSection i (a.app V v)) = t.app W (restrictSection i (b.app V v))
  rw [← natural, ← natural]
  exact congrArg (X.presheaf.map i.op) (congrArg (fun f : M ⟶ unit X => f.app V v) hab)

private lemma section_of_value (v : Γ(L, ⊤)) :
    ∃ s : unit X ⟶ L, s.app ⊤ (1 : Γ(X, ⊤)) = v :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from L)).trans
    (globalSectionEquiv L)).surjective v

theorem triviality : Specs.GeoVolumeTwo.ProperConstants.triviality.{u} := by
  intro k _ X f _ _ L hL
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  constructor
  · rintro ⟨e⟩
    have hn : 𝟙 (unit X) ≠ 0 := by
      intro h
      exact one_ne_zero (α := Γ(X, ⊤))
        (congrArg (fun a : unit X ⟶ unit X => a.app ⊤ (1 : Γ(X, ⊤))) h)
    constructor
    · exact ⟨e.inv, 0, fun h => hn (by rw [← e.inv_hom_id, h, zero_comp])⟩
    · exact ⟨e.hom, 0, fun h => hn (by rw [← e.inv_hom_id, h, comp_zero])⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨s,hs⟩ := exists_ne (0 : unit X ⟶ L)
    obtain ⟨t,ht⟩ := exists_ne (0 : L ⟶ unit X)
    have : Mono t := dual_mono hL t ht
    let v := s.app ⊤ (1 : Γ(X, ⊤))
    let c : Γ(X, ⊤) := t.app ⊤ v
    have hc : c ≠ 0 := by
      intro h
      apply hs
      apply (cancel_mono t).mp
      rw [zero_comp]
      exact unitHom_ext_top h
    have hu : IsUnit c := by
      have hi := constants f
      let φ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop
      obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 c
      have hn : (a : k) ≠ 0 := by
        intro h
        apply hc
        rw [← ha, h]
        exact map_zero φ.hom
      rw [← ha]
      exact (isUnit_iff_ne_zero.mpr hn).map φ.hom
    obtain ⟨b,hb⟩ := hu.exists_left_inv
    obtain ⟨r,hr⟩ := section_of_value (L := L) (b • v)
    have hrt : r ≫ t = 𝟙 _ := by
      apply unitHom_ext_top
      change t.app ⊤ (r.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤))
      rw [hr, Scheme.Modules.Hom.app_smul]
      exact hb
    have : IsSplitEpi t := ⟨⟨⟨r,hrt⟩⟩⟩
    have := isIso_of_mono_of_isSplitEpi t
    exact ⟨asIso t⟩

end GeoVolumeTwo.ProperConstants
