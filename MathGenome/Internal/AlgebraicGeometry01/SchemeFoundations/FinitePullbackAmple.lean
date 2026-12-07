import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmpleProjectiveImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FinitePullbackAmple

open LineBundleSpecs
open Specs.SchemeFoundations.FinitePullbackAmple
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

open private isIso_sectionMap_iff nonvanishing_criterion nonvanishing_iso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing_le pullSection_frame pullSection_restrict
  pullSection_smul basicOpen_eq_inf_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private clearedRatios from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmpleProjectiveImmersion

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Y W : Scheme.{u}}

private theorem powerIsLineBundle (L : LineBundle Y) (n : ℕ) :
    IsLineBundle (tensorPower L.val n) :=
  LineBundles.powerIsLineBundle Y L.val L.property (Int.ofNat n)

private def pullbackPowerIso (f : Y ⟶ W) (L : LineBundle W) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (tensorPower L.val n) ≅
      tensorPower (LineBundles.pullbackLineBundle f L).val n :=
  match n with
  | 0 => LineBundles.pullbackUnitIso f
  | n + 1 =>
    letI := LineBundles.isIso_pullbackTensorHom f (powerIsLineBundle L n) L.property
    asIso (LineBundles.pullbackTensorHom f (tensorPower L.val n) L.val) ≪≫
      LineBundles.tensorIso (pullbackPowerIso f L n) (Iso.refl _)

/-- On a trivializing open, formation of the nonvanishing locus reduces to
pullback of the principal open of the section's coefficient. -/
private theorem pullSection_nonvanishing (f : Y ⟶ W) {M : W.Modules}
    (hM : IsLineBundle M) (s : Section M ⊤) :
    nonvanishing (pullSection f s) = f ⁻¹ᵁ nonvanishing s := by
  apply le_antisymm _ (pullSection_nonvanishing_le f s)
  intro y hy
  obtain ⟨V, hyV, ⟨e⟩⟩ := hM (f y)
  let t := (LineBundles.sectionEquiv M V).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv M V) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  have ht' := pullSection_frame f t ht
  obtain ⟨a, ha⟩ := ((isIso_sectionMap_iff t).mp ht V le_rfl).2
    (restrictSection (homOfLE le_top) s)
  rw [LineBundles.restrictSection_self] at ha
  have haModule : a • t = restrictModule le_top s := ha
  have ha' : restrictSection (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)) (pullSection f s) =
      f.app V a • pullSection f t := by
    change restrictModule le_top (pullSection f s) = _
    have h := congrArg (pullSection f) haModule.symm
    simpa only [pullSection_restrict, pullSection_smul] using h
  have hY := nonvanishing_criterion (LineBundles.pullbackIsLineBundle f M hM)
    (pullSection f s) (pullSection f t) ht' le_top le_rfl (f.app V a)
    (by simpa only [LineBundles.restrictSection_self] using ha') y hyV
  have hyD := hY.mp hy
  rw [← f.preimage_basicOpen a] at hyD
  exact (nonvanishing_criterion hM s t ht le_top le_rfl a
    (by simpa only [LineBundles.restrictSection_self] using ha.symm) (f y) hyV).mpr hyD

theorem principalOpens : PrincipalOpens.{u} := by
  intro Y _ _ K r hr s hU a
  let I := PUnit.{u + 1}
  let sections : I → Section (tensorPower K.val r) ⊤ := fun _ => s
  let functions : (i : I) → I → Γ(Y, nonvanishing (sections i)) := fun _ _ => a
  obtain ⟨N, _, t, w, ht, hw⟩ := clearedRatios K r sections functions
  let U := nonvanishing s
  let t₀ := t PUnit.unit
  let w₀ := w PUnit.unit PUnit.unit
  have ht₀ : nonvanishing t₀ = U := ht PUnit.unit
  have hframe : IsIso (sectionMap (restrictModule (V := U) le_top t₀)) := by
    rw [← ht₀]
    exact LineBundles.nonvanishingTrivializes Y _ ⊤ t₀ _
  have hcoeff : restrictModule (V := U) le_top w₀ =
      a • restrictModule (V := U) le_top t₀ := hw PUnit.unit PUnit.unit
  have hD := basicOpen_eq_inf_nonvanishing (powerIsLineBundle K (N * r))
    w₀ t₀ hframe a hcoeff
  -- Multiply by the original section to restrict the nonvanishing locus to U.
  let z := tensorSection _ _ ⊤ w₀ s
  let e := LineBundles.tensorPowerAddIso K.val (N * r) r
  refine ⟨hU.basicOpen a, N * r + r, Nat.add_pos_right _ hr, e.hom.app ⊤ z, ?_⟩
  exact (nonvanishing_iso (LineBundles.tensorIsLineBundle Y _ _
    (powerIsLineBundle K _) (powerIsLineBundle K _)) (powerIsLineBundle K _) e z).trans
    ((LineBundles.nonvanishing_tensor (powerIsLineBundle K _) (powerIsLineBundle K _) w₀ s).trans
      ((inf_comm _ _).trans hD.symm))

theorem pullbackAmple : PullbackAmple.{u} := by
  intro Y W f _ _ L hL
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  let K := LineBundles.pullbackLineBundle f L
  have cover (y : W) : ∃ U ∈ ampleOpens L.val, y ∈ U := by
    obtain ⟨U, hU, hy, _⟩ := Opens.isBasis_iff_nbhd.mp hL (U := ⊤) (x := y) trivial
    exact ⟨U, hU, hy⟩
  have charts (n : ℕ) (s : Section (tensorPower L.val n) ⊤)
      (hs : IsAffineOpen (nonvanishing s)) :
      IsAffineOpen (f ⁻¹ᵁ nonvanishing s) ∧
      nonvanishing ((pullbackPowerIso f L n).hom.app ⊤ (pullSection f s)) =
        f ⁻¹ᵁ nonvanishing s := by
    refine ⟨hs.preimage f, ?_⟩
    exact (nonvanishing_iso (LineBundles.pullbackIsLineBundle f _ (powerIsLineBundle L n))
      (powerIsLineBundle K n) (pullbackPowerIso f L n) (pullSection f s)).trans
      (pullSection_nonvanishing f (powerIsLineBundle L n) s)
  refine ⟨K, rfl, ?_, cover, fun n _ s hs =>
    ⟨(charts n s hs).1, pullbackPowerIso f L n, (charts n s hs).2⟩⟩
  have sourceCover (y : Y) : ∃ U ∈ ampleOpens K.val, y ∈ U := by
    obtain ⟨_, ⟨hs, n, hn, s, rfl⟩, hy⟩ := cover (f y)
    obtain ⟨hU, he⟩ := charts n s hs
    exact ⟨_, ⟨hU, n, hn, _, he⟩, hy⟩
  exact SectionDenominators.ampleBasis Y K sourceCover

private theorem projectiveOfProperAmple (k : Type u) [Field k]
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g] (L : LineBundle Y)
    (hL : letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
          IsAmple L) :
    ∃ (m : ℕ) (j : Over.mk g ⟶ projectiveSpace (Spec (CommRingCat.of k)) m),
      IsClosedImmersion j.left := by
  obtain ⟨m₀, _, hm₀⟩ :=
    AmpleProjectiveImmersion.eventualProjectiveImmersion (CommRingCat.of k) Y g L hL
  obtain ⟨m, _, _, _, j, _, _, _, _, _, hj⟩ := hm₀ m₀ le_rfl
  exact ⟨m, j, hj inferInstance⟩

theorem projectiveOverProperAmple : ProjectiveOverProperAmple.{u} := by
  intro k _ Y W g _ f _ L
  letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace g
  intro hL
  obtain ⟨K, _, hK, _, _⟩ := pullbackAmple f L hL
  exact projectiveOfProperAmple k (f ≫ g) K hK

theorem projectiveSpaceModel : ProjectiveSpaceModel.{u} := by
  intro k _ n Y f _
  let S := Spec (CommRingCat.of k)
  let P := projectiveSpace S n
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨q, hq, hcoord⟩ := RepresentableProjectivePoints.universalTuple S n C
  let K := LineBundles.pullbackLineBundle f q.line
  have hcharts (i : Fin (n + 1)) : nonvanishing (q.sectionAt i) = C.opens i ∧
      IsAffineOpen (f ⁻¹ᵁ C.opens i) ∧
      nonvanishing (pullSection f (q.sectionAt i)) = f ⁻¹ᵁ C.opens i := by
    obtain ⟨hi, _⟩ := hcoord i
    change nonvanishing (q.sectionAt i) = _ at hi
    rw [show (𝟙 P : P ⟶ P).left ⁻¹ᵁ C.opens i = C.opens i by simp] at hi
    obtain ⟨e, _, _⟩ := C.affineCoordinates i
    have hAffine : IsAffineOpen (C.opens i) :=
      IsAffine.of_isIso ((C.affineIso i) ≪≫ e).hom
    refine ⟨hi, hAffine.preimage f, ?_⟩
    rw [pullSection_nonvanishing f q.line.property, hi]
  letI : IsProper P.hom := ProperProjectiveSpace.isProper S n
  letI : IsProper (f ≫ P.hom) := inferInstance
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ P.hom)
  have hK : IsAmple K := by
    apply SectionDenominators.ampleBasis Y K
    intro y
    have hy : f y ∈ (⨆ i, C.opens i) := C.cover.symm ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    let U := f ⁻¹ᵁ C.opens i
    let e := LineBundles.tensorUnitLeft K.val
    let s : Section (tensorPower K.val 1) ⊤ :=
      e.inv.app ⊤ (pullSection f (q.sectionAt i))
    refine ⟨U, ⟨(hcharts i).2.1, 1, Nat.one_pos, s, ?_⟩, hi⟩
    exact (nonvanishing_iso K.property (powerIsLineBundle K 1) e.symm _).trans (hcharts i).2.2
  exact ⟨C, q, K, hq, rfl, hcharts, ⟨inferInstance, hK⟩,
    projectiveOfProperAmple k (f ≫ P.hom) K hK⟩

theorem projectiveOverProjective : ProjectiveOverProjective.{u} := by
  intro k _ Y W g f _ n i hi
  letI : IsClosedImmersion i.left := hi
  obtain ⟨_, _, _, _, _, _, _, h⟩ := projectiveSpaceModel k n Y (f ≫ i.left)
  have heq : (f ≫ i.left) ≫ (projectiveSpace (Spec (CommRingCat.of k)) n).hom = f ≫ g :=
    (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Over.w i))
  exact heq ▸ h

end

end SchemeFoundations.FinitePullbackAmple
