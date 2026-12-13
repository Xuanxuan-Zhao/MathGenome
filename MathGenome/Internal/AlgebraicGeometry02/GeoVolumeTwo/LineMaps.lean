import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations SchemeFoundations.LineBundleSpecs SchemeFoundations.LineBundles
open Specs.GeoVolumeTwo.LineMaps
open scoped TensorProduct

universe u
noncomputable section
namespace GeoVolumeTwo.LineMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem operations : Specs.GeoVolumeTwo.LineMaps.operations.{u} :=
  ⟨unitIsLineBundle, tensorIsLineBundle, dualIsLineBundle, powerIsLineBundle,
    pullbackIsLineBundle, tensorLaws, dualEvaluation, pullbackUnit, linePullbackTensor,
    picGroup, picFunctorial, generationCover, nonvanishingFiber⟩

theorem projective : Specs.GeoVolumeTwo.LineMaps.projective.{u} :=
  ⟨RelativeProjectiveSpace.standardCharts, RepresentableProjectivePoints.universalTuple,
    RepresentableProjectivePoints.pullbackTuple, RepresentableProjectivePoints.chartMap,
    RepresentableProjectivePoints.representability⟩

variable {X Y : Scheme.{u}}

theorem powerClass (L : LineBundle X) (n : ℤ) :
    LineBundleSpecs.picClass (powerLineBundle L n) = LineBundleSpecs.picClass L ^ n := by
  have aux (M : LineBundle X) (k : ℕ) :
      LineBundleSpecs.picClass (powerLineBundle M (.ofNat k)) =
        LineBundleSpecs.picClass M ^ k := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [pow_succ, ← ih]; rfl
  cases n with
  | ofNat k => simpa using aux L k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact aux (dualLineBundle L) (k + 1)

theorem powers : Specs.GeoVolumeTwo.LineMaps.powers.{u} := by
  intro X Y f L n
  constructor
  · have h : pullbackPic f (LineBundleSpecs.picClass (powerLineBundle L n)) =
        LineBundleSpecs.picClass (powerLineBundle (pullbackLineBundle f L) n) := by
      rw [powerClass, powerClass, map_zpow]
      rfl
    exact Quotient.exact (s := lineBundleIso X)
      (a := pullbackLineBundle f (powerLineBundle L n))
      (b := powerLineBundle (pullbackLineBundle f L) n) h
  · exact Quotient.exact (s := lineBundleIso X)
      (a := pullbackLineBundle f (dualLineBundle L))
      (b := dualLineBundle (pullbackLineBundle f L))
      (map_inv (pullbackPic f) (LineBundleSpecs.picClass L))

open private globalHomEquiv homSectionEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

theorem dualSections : Specs.GeoVolumeTwo.LineMaps.dualSections.{u} := by
  intro X L
  exact ⟨Quotient.exact (s := lineBundleIso X) (a := dualLineBundle (dualLineBundle L))
    (b := L) (inv_inv (LineBundleSpecs.picClass L)),
    ((globalHomEquiv L.val (LineBundleSpecs.unit X)).trans (homSectionEquiv L.val (LineBundleSpecs.unit X)).toEquiv).bijective⟩

open private kernelSheaf idealModuleIsoKernelSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open private isIso_of_affineSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
open private lineBundle_quasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def linear (s : RegularSection X) (U : X.Opens) :
    Γ(s.M.val, U) →ₗ[Γ(X, U)] Γ(X, U) where
  toFun := s.eval.app U
  map_add' := map_add (s.eval.app U).hom
  map_smul' := s.eval.app_smul

private lemma natural (s : RegularSection X) {U V : X.Opens} (h : V ≤ U) (m : Γ(s.M.val, U)) :
    linear s V (s.M.val.presheaf.map (homOfLE h).op m) =
      X.presheaf.map (homOfLE h).op (linear s U m) :=
  ConcreteCategory.congr_hom (s.eval.mapPresheaf.naturality (homOfLE h).op) m

private def imageData (s : RegularSection X) : X.IdealSheafData where
  ideal U := LinearMap.range (linear s U.1)
  map_ideal_basicOpen U f := by
    let V := X.basicOpen f
    let h : V ≤ U.1 := X.basicOpen_le f
    let ρ := (X.presheaf.map (homOfLE h).op).hom
    let J : Ideal Γ(X, V) := Ideal.map ρ (LinearMap.range (linear s U.1))
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      rintro _ ⟨m, rfl⟩
      exact ⟨_, natural s h m⟩
    · rintro _ ⟨m, rfl⟩
      let := ρ.toAlgebra
      obtain ⟨e, he⟩ := QuasiCoherentAffineTest.module_tensor_restriction X s.M.val
        (lineBundle_quasicoherent s.M.property) U.1 V U.2 (U.2.basicOpen f) h
      obtain ⟨t, rfl⟩ := e.surjective m
      change linear s V (e t) ∈ J
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add]; exact J.add_mem ha hb
      | tmul a b =>
        rw [he, map_smul, natural]
        exact J.smul_mem a (Ideal.mem_map_of_mem ρ (LinearMap.mem_range_self _ b))

private lemma effective (s : RegularSection X) : DivisorSpecs.IsEffectiveCartier (imageData s) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := s.M.property x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, h⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  let b := sectionEquiv s.M.val U
  have hi : IsIso (LineBundleSpecs.sectionMap (b.symm e.inv)) := by
    change IsIso (b (b.symm e.inv))
    rw [Equiv.apply_symm_apply]
    infer_instance
  let m := LineBundleSpecs.restrictSection (homOfLE (show V ≤ U from h)) (b.symm e.inv)
  have hm : Function.Bijective (fun r : Γ(X, V) => r • m) :=
    (isIso_sectionMap_iff _).mp hi V h
  refine ⟨⟨V, hV⟩, hxV, linear s V m, mem_nonZeroDivisors_iff_right.mpr ?_, ?_⟩
  · intro r hr
    apply hm.1
    apply s.inj V
    change linear s V (r • m) = linear s V (0 • m)
    rw [map_smul, zero_smul, map_zero]
    exact hr
  · change LinearMap.range (linear s V) = Ideal.span {linear s V m}
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨r, rfl⟩ := hm.2 w
      rw [map_smul]
      exact Submodule.smul_mem _ r (Ideal.mem_span_singleton_self _)
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self _ _)

open Specs.SchemeFoundations.ConormalDifferentialSequence (kernelPower)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)

private lemma kerEq (I : X.IdealSheafData) (U : X.Opens) :
    RingHom.ker (I.subschemeι.app U).hom ^ 1 = idealSections I U := by
  have h := (ClosedSubschemes.structure_sheaf_quotient I.subschemeι).1 U
  change RingHom.ker (I.subschemeι.app U).hom = idealSections I.subschemeι.ker U at h
  rw [pow_one, h, I.ker_subschemeι]

private def canonical (D : EffectiveCartier X) : RegularSection X where
  M := ⟨kernelSheaf D.val, by
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := SmoothCenterBlowupCharts.idealModuleLineBundle D.val D.property x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso
      (idealModuleIsoKernelSheaf D.val).symm ≪≫ e⟩⟩⟩
  eval := ⟨(kernelPower D.val.subschemeι 1).ι⟩
  inj _ := fun _ _ h => Subtype.ext h

private lemma canonicalDefines (D : EffectiveCartier X) : Defines (canonical D) D := by
  intro U a
  have h : RingHom.ker (D.val.subschemeι.app U.1).hom ^ 1 = D.val.ideal U :=
    (kerEq D.val U.1).trans (ClosedSubschemes.ideal_sections_on_affine D.val U)
  rw [← h]
  exact ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.property⟩

private def factor {s : RegularSection X} {D : EffectiveCartier X} (hs : Defines s D) :
    s.M.val ⟶ (canonical D).M.val := by
  let v (U : X.Opens) : Γ(s.M.val, U) →ₗ[Γ(X, U)] Γ((canonical D).M.val, U) :=
    (linear s U).codRestrict (RingHom.ker (D.val.subschemeι.app U).hom ^ 1) (by
      intro m
      rw [kerEq]
      apply (Submodule.mem_iInf _).mpr
      intro V
      apply (Submodule.mem_iInf _).mpr
      intro h
      exact (hs V _).mpr ⟨_, natural s h m⟩)
  exact ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (v U.unop).toAddMonoidHom
      naturality := by
        intro U V f
        apply AddCommGrpCat.ext
        intro m
        exact Subtype.ext (natural s f.unop.le m) }
    (fun U r m => (v U.unop).map_smul r m)⟩

private lemma comparison {s : RegularSection X} {D : EffectiveCartier X} (hs : Defines s D) :
    ∃ e : s.M.val ≅ (canonical D).M.val, e.hom ≫ (canonical D).eval = s.eval := by
  have hi : IsIso (factor hs) := by
    apply isIso_of_affineSections
    intro U hU
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · exact fun _ _ h => s.inj U (congrArg ((canonical D).eval.app U) h)
    · intro m
      let V : X.affineOpens := ⟨U, hU⟩
      obtain ⟨w, hw⟩ := (hs V _).mp ((canonicalDefines D V _).mpr ⟨m, rfl⟩)
      exact ⟨w, (canonical D).inj U hw⟩
  exact ⟨asIso (factor hs), rfl⟩

private lemma sameDivisor {s t : RegularSection X} {D E : EffectiveCartier X}
    (hs : Defines s D) (ht : Defines t E)
    (e : s.M.val ≅ t.M.val) (he : e.hom ≫ t.eval = s.eval) : D = E := by
  apply Subtype.ext
  apply Scheme.IdealSheafData.ext
  funext U
  ext a
  rw [hs U, ht U]
  constructor
  · rintro ⟨m, hm⟩
    rw [← he] at hm
    exact ⟨e.hom.app U.1 m, hm⟩
  · rintro ⟨m, hm⟩
    have he' : e.inv ≫ s.eval = t.eval := by rw [← he, Iso.inv_hom_id_assoc]
    rw [← he'] at hm
    exact ⟨e.inv.app U.1 m, hm⟩

theorem cartier : Specs.GeoVolumeTwo.LineMaps.cartier.{u} := by
  intro X
  refine ⟨?_, fun D => ⟨canonical D, canonicalDefines D⟩, ?_⟩
  · intro s
    let D : EffectiveCartier X := ⟨imageData s, effective s⟩
    have hd : Defines s D := fun _ _ => Iff.rfl
    exact ⟨D, hd, fun E he => sameDivisor he hd (Iso.refl _) (Category.id_comp _)⟩
  · intro s t D E hs ht
    refine ⟨?_, fun ⟨e, he⟩ => sameDivisor hs ht e he⟩
    rintro rfl
    obtain ⟨a, ha⟩ := comparison hs
    obtain ⟨b, hb⟩ := comparison ht
    refine ⟨a ≪≫ b.symm, ?_⟩
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb, Iso.inv_hom_id_assoc, ha]

end GeoVolumeTwo.LineMaps
