import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CubeGlue
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFoundations.LineBundleSpecs (unit sectionMap nonvanishing)
open SchemeFoundations.LineBundles (sectionEquiv nonvanishingTrivializes)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)

open private isIso_sectionMap_iff unitSectionMap isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_refl restrictModule_comp restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private pullSection_frame pullSection_restrict pullSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace GeoVolumeTwo.CubeGlue
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {Z T : Scheme.{u}} {M : Z.Modules} {U V : Z.Opens}

private lemma frame_iff (t : Γ(M,U)) :
    IsIso (sectionMap t) ↔ ∀ (V : Z.Opens) (h : V ≤ U),
      Function.Bijective (fun r : Γ(Z,V) => r • restrictModule h t) :=
  isIso_sectionMap_iff t

private lemma frame_self (t : Γ(M,U)) (ht : IsIso (sectionMap t)) :
    Function.Bijective (fun r : Γ(Z,U) => r • t) := by
  simpa only [restrictModule_refl] using (frame_iff t).mp ht U le_rfl

private lemma frame_res (t : Γ(M,U)) (ht : IsIso (sectionMap t)) (h : V ≤ U) :
    IsIso (sectionMap (restrictModule h t)) := by
  apply (frame_iff _).mpr
  intro W k
  simp only [restrictModule_comp]
  exact (frame_iff t).mp ht W (k.trans h)

private lemma frame_mul (t : Γ(M,U)) (ht : IsIso (sectionMap t))
    (a : Γ(Z,U)) (ha : IsUnit a) : IsIso (sectionMap (a • t)) := by
  apply (frame_iff _).mpr
  intro W k
  simp only [restrictModule_smul, smul_smul]
  exact ((frame_iff t).mp ht W k).comp (IsUnit.isUnit_iff_mulRight_bijective.mp (ha.map (Z.presheaf.map (homOfLE k).op).hom))

private lemma section_iso (p : Z ⟶ T) [IsIso p.c] (s : T ⟶ Z) (hs : s ≫ p = 𝟙 _)
    (W : T.Opens) : IsIso (s.app (p ⁻¹ᵁ W)) := by
  have : IsIso (p.app W) := inferInstanceAs (IsIso (p.c.app (.op W)))
  rw [← isIso_comp_left_iff (p.app W), ← Scheme.Hom.comp_app]
  change IsIso ((s ≫ p).app W)
  rw [hs, Scheme.Hom.id_app]
  infer_instance

private lemma coeff_unit (t w : Γ(M,U)) (ht : IsIso (sectionMap t))
    (hw : IsIso (sectionMap w)) (a : Γ(Z,U)) (ha : a • t = w) : IsUnit a := by
  obtain ⟨b, hb⟩ := (frame_self w hw).2 t
  refine isUnit_iff_exists_inv.mpr ⟨b, (frame_self t ht).1 ?_⟩
  change (a * b) • t = (1 : Γ(Z,U)) • t
  rw [mul_comm, mul_smul, ha, one_smul]
  exact hb

private lemma normalize (s : T ⟶ Z) [IsIso (s.app U)] (t : Γ(M,U))
    (ht : IsIso (sectionMap t)) (w : Γ((modulePullback s).obj M,s ⁻¹ᵁ U))
    (hw : IsIso (sectionMap w)) :
    ∃ v : Γ(M,U), IsIso (sectionMap v) ∧ pullSection s v = w := by
  have hp := pullSection_frame s t ht
  obtain ⟨a, ha⟩ := (frame_self _ hp).2 w
  have hu := coeff_unit _ w hp hw a ha
  refine ⟨inv (s.app U) a • t, frame_mul t ht _ (hu.map (inv (s.app U)).hom), ?_⟩
  rw [pullSection_smul, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id]
  exact ha

private lemma unique (s : T ⟶ Z) [IsIso (s.app U)] (t v : Γ(M,U))
    (ht : IsIso (sectionMap t)) (he : pullSection s t = pullSection s v) : t = v := by
  obtain ⟨a, ha⟩ := (frame_self t ht).2 v
  change a • t = v at ha
  subst v
  rw [pullSection_smul] at he
  have h : s.app U a = 1 := (frame_self _ (pullSection_frame s t ht)).1
    (he.symm.trans (one_smul _ _).symm)
  have : a = 1 := (ConcreteCategory.bijective_of_isIso (s.app U)).1
    (h.trans (map_one (s.app U).hom).symm)
  rw [this, one_smul]

private lemma global_frame (t : Γ(M,⊤))
    (h : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧ IsIso (sectionMap (restrictModule (V := U) le_top t))) :
    Nonempty (M ≅ unit Z) := by
  have hi : IsIso (unitSectionMap M t) := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U,hx,hu⟩ := h x
    refine ⟨U,hx,fun V k => ?_⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hb := (frame_iff _).mp hu V k
    simp only [restrictModule_comp] at hb
    exact hb
  exact ⟨(asIso (unitSectionMap M t)).symm⟩

private lemma frame_of_iso (e : M ≅ unit Z) :
    ∃ t : Γ(M,⊤), IsIso (sectionMap t) := by
  let t := e.inv.app ⊤ (1 : Γ(Z,⊤))
  refine ⟨t, (frame_iff _).mpr ?_⟩
  intro W k
  have he : restrictModule k t = e.inv.app W (1 : Γ(Z,W)) := by
    refine (e.inv.mapPresheaf.naturality_apply (homOfLE k).op (1 : Γ(Z,⊤))).symm.trans ?_
    exact congrArg (e.inv.app W) (map_one (Z.presheaf.map (homOfLE k).op).hom)
  rw [he]
  have hfun : (fun r : Γ(Z,W) => r • e.inv.app W (1 : Γ(Z,W))) =
      fun r : Γ(Z,W) => e.inv.app W r := by
    funext r
    rw [← e.inv.app_smul]
    exact congrArg (e.inv.app W) (mul_one r)
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso (e.inv.app W)

/-- Normalize local generators to a fixed generator on the section. On every
overlap the restriction of functions along the section is an isomorphism,
so the normalized generators coincide. -/
theorem glue : Specs.GeoVolumeTwo.CubeGlue.glueType.{u} := by
  intro Z T p _ s hs L hL h
  obtain ⟨e⟩ := hL
  obtain ⟨w,hw⟩ := frame_of_iso e
  choose U hx hU using h
  let V (b : T) := p ⁻¹ᵁ U b
  have hn (b : T) : ∃ v : Γ(L.val,V b), IsIso (sectionMap v) ∧
      pullSection s v = restrictModule le_top w := by
    obtain ⟨d⟩ := hU b
    let E := (Scheme.Modules.restrictFunctorIsoPullback (V b).ι).app L.val ≪≫ d
    let t := (sectionEquiv L.val (V b)).symm E.inv
    have ht : IsIso (sectionMap t) := by
      change IsIso ((sectionEquiv L.val (V b)) t)
      rw [Equiv.apply_symm_apply]
      infer_instance
    have : IsIso (s.app (V b)) := section_iso p s hs (U b)
    exact normalize s t ht _ (frame_res w hw le_top)
  choose v hv he using hn
  have hc : (⊤ : Z.Opens) ≤ iSup V := fun x _ => Opens.mem_iSup.mpr ⟨p x,hx (p x)⟩
  have hm : TopCat.Presheaf.IsCompatible L.val.presheaf V v := by
    intro i j
    have : IsIso (s.app (V i ⊓ V j)) := section_iso p s hs (U i ⊓ U j)
    apply unique s (restrictModule inf_le_left (v i)) (restrictModule inf_le_right (v j))
      (frame_res _ (hv i) _)
    rw [pullSection_restrict, pullSection_restrict, he, he, restrictModule_comp, restrictModule_comp]
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨L.val.presheaf,L.val.isSheaf⟩
    V ⊤ (fun _ => homOfLE le_top) hc v hm
  refine global_frame t fun x => ⟨V (p x), hx (p x), ?_⟩
  have htx : restrictModule (V := V (p x)) le_top t = v (p x) := ht (p x)
  rw [htx]
  exact hv _

end GeoVolumeTwo.CubeGlue
