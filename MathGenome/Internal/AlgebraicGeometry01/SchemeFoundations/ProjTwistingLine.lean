import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.ProjTwistingLine

open Specs.SchemeFoundations.ProjTwistingLine
open Specs.SchemeFoundations.RelativeProj
open HomogeneousLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

def twisting : TwistingType.{u} :=
  Specs.SchemeFoundations.ProjTwistingLine.twisting

section Fractions

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
variable (A : ℕ → σ) [GradedRing A]

private theorem mulFrame_apply (f : R) (a : Away A f) :
    mulFrame A f a = a.val * algebraMap R (Localization.Away f) f := rfl

private theorem numeratorFraction_mul_map (f b : R) (n : ℕ) :
    numeratorFraction f b n * algebraMap R (Localization.Away f) f =
      numeratorFraction f (b * f) n := by
  rw [← Localization.mk_one_eq_algebraMap]
  unfold numeratorFraction
  rw [Localization.mk_mul, mul_one]

private theorem numeratorFraction_succ (f b : R) (n : ℕ) :
    numeratorFraction f (b * f) (n + 1) = numeratorFraction f b n := by
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change f ^ n * (b * f) = f ^ (n + 1) * b
  rw [pow_succ]
  ac_rfl

private theorem val_awayMk_degreeOne {f : R} (hf : f ∈ A 1) (b : R)
    (n : ℕ) (hb : b ∈ A (n • (1 : ℕ))) :
    (HomogeneousLocalization.Away.mk A hf n b hb).val = numeratorFraction f b n := rfl

theorem degreeOneFractions : DegreeOneFractionsStatement.{u, v} := by
  intro R _ σ _ _ A _ f hf z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective A hf a
    refine ⟨n, b * f, ?_, ?_⟩
    · exact SetLike.mul_mem_graded (show b ∈ A n from by simpa using hb) hf
    · rw [mulFrame_apply, val_awayMk_degreeOne, numeratorFraction_mul_map]
  · rintro ⟨n, b, hb, rfl⟩
    refine ⟨HomogeneousLocalization.Away.mk A hf (n + 1) b (by simpa using hb), ?_⟩
    rw [mulFrame_apply, val_awayMk_degreeOne, numeratorFraction_mul_map,
      numeratorFraction_succ]

private theorem mulFrame_injective (f : R) : Function.Injective (mulFrame A f) := by
  intro a b e
  apply HomogeneousLocalization.val_injective
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).mul_left_inj.mp e

theorem degreeOneFrame : DegreeOneFrameStatement.{u, v} := by
  intro R _ σ _ _ A _ f hf
  refine ⟨LinearEquiv.ofInjective (mulFrame A f) (mulFrame_injective A f), fun _ => rfl, ?_⟩
  intro g hg
  change mulFrame A f (ratio A hf hg) = _
  rw [mulFrame_apply, ratio, val_awayMk_degreeOne, numeratorFraction_mul_map]
  rw [show (1 : ℕ) = 0 + 1 by rfl, numeratorFraction_succ]
  have hd : (⟨f ^ 0, 0, rfl⟩ : Submonoid.powers f) = 1 := by ext; simp
  unfold numeratorFraction
  rw [hd, Localization.mk_one_eq_algebraMap]

end Fractions

theorem standardCover : CoverStatement.{u} := by
  intro S B hB G
  apply top_unique
  intro x _
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens))
      (x := (relativeProj S B).hom x) (by trivial)
  let V : S.affineOpens := ⟨U, hU⟩
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback V) ⟨_, hx⟩ x rfl
  have hcover : (⨆ f : LocalDegreeOne B V,
      Proj.basicOpen (B.grading V.1) (f : B.ring V.1)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' _ _ (fun f => ⟨1, f.property⟩) (hB V)
  have hymem : y ∈ ⨆ f : LocalDegreeOne B V,
      Proj.basicOpen (B.grading V.1) (f : B.ring V.1) := by rw [hcover]; trivial
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hymem
  exact Opens.mem_iSup.mpr ⟨V, Opens.mem_iSup.mpr ⟨f, ⟨y, hf, hy⟩⟩⟩

theorem chartSheaf : ChartSheafStatement.{u} := by
  intro S B G M d U f
  let A := B.grading U.1
  let a : B.ring U.1 := f
  let e := LinearEquiv.ofInjective (mulFrame A a) (mulFrame_injective A a)
  let e' := (tilde.functor (CommRingCat.of (Away A a))).mapIso e.toModuleIso
  let p := (standardChartIso G U f).hom
  let frame := LineBundleSpecs.sectionMap
    (restrictModule (standardOpen_le G U f) (d.sections U f))
  let hframe : IsIso frame := d.isFrame U f
  exact ⟨(asIso frame).symm ≪≫ (LineBundles.pullbackUnitIso p).symm ≪≫
    (Scheme.Modules.pullback p).mapIso ((tildeSelf (R := CommRingCat.of (Away A a))).symm ≪≫ e')⟩

section Ratios

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
variable (A : ℕ → σ) [GradedRing A]

private theorem ratio_self {f : R} (hf : f ∈ A 1) : ratio A hf hf = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [ratio, val_awayMk_degreeOne, HomogeneousLocalization.val_one]
  change Localization.mk f (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f) = 1
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp

private theorem val_awayMap_ratio {f g k x : R} {d : ℕ} (hf : f ∈ A 1) (hg : g ∈ A 1)
    (hk : k ∈ A d) (hx : x = f * k) :
    (awayMap A hk hx (ratio A hf hg)).val = numeratorFraction x (g * k) 1 := by
  unfold ratio HomogeneousLocalization.Away.mk numeratorFraction
  rw [val_awayMap_mk, pow_one]

private theorem pair_ratios {f g h : R}
    (hf : f ∈ A 1) (hg : g ∈ A 1) (hh : h ∈ A 1) :
    awayMap A hf (mul_comm f g) (ratio A hg hh) *
      awayMap A hg (rfl : f * g = f * g) (ratio A hf hg) =
      awayMap A hg (rfl : f * g = f * g) (ratio A hf hh) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_awayMap_ratio, val_awayMap_ratio, val_awayMap_ratio]
  unfold numeratorFraction
  rw [Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change (f * g) ^ 1 * ((h * f) * (g * g)) =
    ((f * g) ^ 1 * (f * g) ^ 1) * (h * g)
  simp only [pow_one]
  ac_rfl

private theorem restrictRing_comp {Y : Scheme.{u}} {U V W : Y.Opens}
    (e : U ≤ V) (k : V ≤ W) (r : Γ(Y, W)) :
    restrictRing e (restrictRing k r) = restrictRing (e.trans k) r := by
  unfold restrictRing
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem restrictRing_mul {Y : Scheme.{u}} {U V : Y.Opens}
    (e : U ≤ V) (r s : Γ(Y, V)) :
    restrictRing e (r * s) = restrictRing e r * restrictRing e s :=
  (Y.presheaf.map (homOfLE e).op).hom.map_mul r s

private theorem res_chartRatio {S : Scheme.{u}} {B : QCGradedAlgebra S}
    (G : Gluing B (relativeProj S B)) (U : S.affineOpens) (f g : LocalDegreeOne B U)
    {W : (B.chart U).Opens} (hle : W ≤ Proj.basicOpen (B.grading U.1) (f : B.ring U.1)) :
    restrictRing ((G.ι.app U).image_mono hle) (chartRatio G U f g) =
      ((G.ι.app U).appIso W).inv
        (restrictRing hle (Proj.awayToSection (B.grading U.1) (f : B.ring U.1)
          (ratio (B.grading U.1) f.property g.property))) := by
  unfold chartRatio restrictRing
  let j : B.chart U ⟶ X B := G.ι.app U
  let hj : IsOpenImmersion j := chartOpenImmersion G U
  let F := Proj.basicOpen (B.grading U.1) (f : B.ring U.1)
  let r : Γ(B.chart U, F) := Proj.awayToSection (B.grading U.1) (f : B.ring U.1)
    (ratio (B.grading U.1) f.property g.property)
  have e := congrArg (fun m : Γ(B.chart U, F) ⟶ Γ(X B, j ''ᵁ W) => m r)
    (j.appIso_inv_naturality (homOfLE hle).op)
  exact e.symm

private theorem res_absoluteRatio {k f g x : R} {d : ℕ}
    (hf : f ∈ A 1) (hg : g ∈ A 1) (hk : k ∈ A d) (hx : x = f * k) :
    restrictRing (Proj.basicOpen_mono A _ _ ⟨k, hx⟩)
        (Proj.awayToSection A f (ratio A hf hg)) =
      Proj.awayToSection A x (awayMap A hk hx (ratio A hf hg)) := by
  unfold restrictRing
  exact (congrArg (fun m : CommRingCat.of (Away A f) ⟶ Γ(Proj A, Proj.basicOpen A x) =>
    m (ratio A hf hg)) (Proj.awayMap_awayToSection A hk hx)).symm

private theorem ratio_map {R' : Type u} [CommRing R'] {σ' : Type v}
    [SetLike σ' R'] [AddSubgroupClass σ' R'] {A' : ℕ → σ'} [GradedRing A']
    (m : A →+*ᵍ A') {f g : R} (hf : f ∈ A 1) (hg : g ∈ A 1) :
    HomogeneousLocalization.Away.map m f (ratio A hf hg) =
      ratio A' (m.map_mem hf) (m.map_mem hg) := by
  simp only [ratio, HomogeneousLocalization.Away.map_mk]
  rfl


end Ratios

section GradedMaps

variable {R R' σ σ' : Type u} [CommRing R] [CommRing R']
  [SetLike σ R] [AddSubgroupClass σ R] [SetLike σ' R'] [AddSubgroupClass σ' R']
  {A : ℕ → σ} {A' : ℕ → σ'} [GradedRing A] [GradedRing A']

private theorem appLE_ratio
    (m : A →+*ᵍ A') (hm : HomogeneousIdeal.irrelevant A' ≤ (HomogeneousIdeal.irrelevant A).map m)
    {f g : R} (hf : f ∈ A 1) (hg : g ∈ A 1) :
    (Proj.map m hm).appLE (Proj.basicOpen A f) (Proj.basicOpen A' (m f))
      (Proj.map_preimage_basicOpen m hm f).ge
      (Proj.awayToSection A f (ratio A hf hg)) =
    Proj.awayToSection A' (m f) (ratio A' (m.map_mem hf) (m.map_mem hg)) := by
  have e := congrArg (fun φ : CommRingCat.of (Away A f) ⟶ Γ(Proj A', Proj.basicOpen A' (m f)) =>
    φ (ratio A hf hg)) (Proj.awayToSection_comp_appLE m hm hf)
  change _ = Proj.awayToSection A' (m f) (Away.map m f (ratio A hf hg)) at e
  rw [ratio_map] at e
  exact e

end GradedMaps

section RelativeCharts

variable {S : Scheme.{u}} {B : QCGradedAlgebra S}
  (G : Gluing B (relativeProj S B))

private theorem chart_comp {U V : S.affineOpens} (h : V ≤ U) :
    Proj.map (B.res h) (G.hasRestrictions h) ≫ G.ι.app U = G.ι.app V := by
  exact (G.ι.naturality (homOfLE h : V ⟶ U)).trans (Category.comp_id _)

private theorem standardOpen_restrict {U V : S.affineOpens} (h : V ≤ U)
    (f : LocalDegreeOne B U) :
    standardOpen G V (resDegreeOne B h f) = standardOpen G U f ⊓ pullbackOpen B V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨(Proj.map (B.res h) (G.hasRestrictions h)) y, hy, ?_⟩,
      standardOpen_le G V _ ⟨y, hy, rfl⟩⟩
    exact congrArg (fun j : B.chart V ⟶ X B => j y) (chart_comp G h)
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback V)
      ⟨_, hx⟩ (G.ι.app U y) rfl
    refine ⟨z, ?_, hz⟩
    have e := congrArg (fun j : B.chart V ⟶ X B => j z) (chart_comp G h)
    have e' : Proj.map (B.res h) (G.hasRestrictions h) z = y :=
      (Scheme.Hom.injective (G.ι.app U)) (e.trans hz)
    change (Proj.map (B.res h) (G.hasRestrictions h)) z ∈
      Proj.basicOpen (B.grading U.1) (f : B.ring U.1)
    exact e'.symm ▸ hy

private theorem appLE_same {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (e : f = g)
    (U : Z.Opens) (V : Y.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem chartRatio_restrict {U V : S.affineOpens} (h : V ≤ U)
    (f g : LocalDegreeOne B U)
    (hle : standardOpen G V (resDegreeOne B h f) ≤ standardOpen G U f) :
    restrictRing hle (chartRatio G U f g) =
      chartRatio G V (resDegreeOne B h f) (resDegreeOne B h g) := by
  let m := Proj.map (B.res h) (G.hasRestrictions h)
  let F := Proj.basicOpen (B.grading U.1) (f : B.ring U.1)
  let F' := Proj.basicOpen (B.grading V.1) (resDegreeOne B h f : B.ring V.1)
  let j : B.chart U ⟶ X B := G.ι.app U
  let j' : B.chart V ⟶ X B := G.ι.app V
  let hj : IsOpenImmersion j := chartOpenImmersion G U
  let hj' : IsOpenImmersion j' := chartOpenImmersion G V
  have hm : F' ≤ m ⁻¹ᵁ F := (Proj.map_preimage_basicOpen (B.res h) (G.hasRestrictions h) _).ge
  have e : (j.appIso F).hom ≫ m.appLE F F' hm =
      (X B).presheaf.map (homOfLE hle).op ≫ (j'.appIso F').hom := by
    erw [j.appIso_hom', j'.appIso_hom', Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]
    exact appLE_same (chart_comp G h) _ _ _ _
  have H : m.appLE F F' hm ((j.appIso F).hom (chartRatio G U f g)) =
      (j'.appIso F').hom (restrictRing hle (chartRatio G U f g)) :=
    congrArg (fun k : Γ(X B, standardOpen G U f) ⟶ Γ(B.chart V, F') =>
      k (chartRatio G U f g)) e
  apply (ConcreteCategory.bijective_of_isIso (j'.appIso F').hom).1
  rw [← H]
  have h₁ : (j.appIso F).hom (chartRatio G U f g) =
      Proj.awayToSection (B.grading U.1) (f : B.ring U.1)
        (ratio (B.grading U.1) f.property g.property) := by
    exact CommRingCat.hom_inv_apply (j.appIso F) _
  have h₂ : (j'.appIso F').hom (chartRatio G V (resDegreeOne B h f) (resDegreeOne B h g)) =
      Proj.awayToSection (B.grading V.1) (resDegreeOne B h f : B.ring V.1)
        (ratio (B.grading V.1) (resDegreeOne B h f).property (resDegreeOne B h g).property) := by
    exact CommRingCat.hom_inv_apply (j'.appIso F') _
  rw [h₁, h₂]
  exact appLE_ratio (B.res h) (G.hasRestrictions h) f.property g.property

private theorem resDegreeOne_comp {U V W : S.affineOpens}
    (h : V ≤ U) (k : W ≤ V) (f : LocalDegreeOne B U) :
    resDegreeOne B k (resDegreeOne B h f) = resDegreeOne B (k.trans h) f := by
  apply Subtype.ext
  change B.sections.map (homOfLE (show W.1 ≤ V.1 from k)).op
      (B.sections.map (homOfLE (show V.1 ≤ U.1 from h)).op (f : B.ring U.1)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private abbrev AffineRefinement (Z : S.Opens) := {K : S.affineOpens // K.1 ≤ Z}

private theorem affine_refinement_cover {Z : S.Opens} {W : (X B).Opens}
    (h : W ≤ (relativeProj S B).hom ⁻¹ᵁ Z) :
    W ≤ ⨆ K : AffineRefinement Z, W ⊓ pullbackOpen B K.1 := by
  intro x hx
  have hxZ : (relativeProj S B).hom x ∈ Z := h hx
  obtain ⟨U, hU, hxU, hUZ⟩ := exists_isAffineOpen_mem_and_subset hxZ
  exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUZ⟩, hx, hxU⟩

private theorem restrict_eq_on_affine_refinements {Z : S.Opens} {W : (X B).Opens}
    (h : W ≤ (relativeProj S B).hom ⁻¹ᵁ Z) (s t : Γ(X B, W))
    (e : ∀ K : AffineRefinement Z, restrictRing (V := W ⊓ pullbackOpen B K.1) inf_le_left s =
      restrictRing inf_le_left t) : s = t :=
  (X B).sheaf.eq_of_locally_eq' _ _
    (fun _ => homOfLE inf_le_left) (affine_refinement_cover h) s t e


private abbrev RatioDomain (U V : S.affineOpens) (f : LocalDegreeOne B U) :=
  standardOpen G U f ⊓ pullbackOpen B V

private abbrev RatioRefinement (U V : S.affineOpens) := AffineRefinement (U.1 ⊓ V.1)

private theorem ratioRefinement_le_left {U V : S.affineOpens} (K : RatioRefinement U V) :
    K.1 ≤ U := K.2.trans inf_le_left

private theorem ratioRefinement_le_right {U V : S.affineOpens} (K : RatioRefinement U V) :
    K.1 ≤ V := K.2.trans inf_le_right

private theorem le_restricted_chart {U K : S.affineOpens} (h : K ≤ U)
    (f : LocalDegreeOne B U) {W : (X B).Opens}
    (hf : W ≤ standardOpen G U f) (hK : W ≤ pullbackOpen B K) :
    W ≤ standardOpen G K (resDegreeOne B h f) := by
  rw [standardOpen_restrict]
  exact le_inf hf hK

private def ratioPatch {U V : S.affineOpens} (f : LocalDegreeOne B U) (g : LocalDegreeOne B V)
    (K : RatioRefinement U V) :
    Γ(X B, RatioDomain G U V f ⊓ pullbackOpen B K.1) :=
  restrictRing (le_restricted_chart G (ratioRefinement_le_left K) f
    (inf_le_left.trans inf_le_left) inf_le_right)
    (chartRatio G K.1 (resDegreeOne B (ratioRefinement_le_left K) f)
      (resDegreeOne B (ratioRefinement_le_right K) g))

private theorem restrict_chartRatio_congr {U : S.affineOpens} {f f' g g' : LocalDegreeOne B U}
    (ef : f = f') (eg : g = g')
    {W : (X B).Opens} (h : W ≤ standardOpen G U f) (h' : W ≤ standardOpen G U f') :
    restrictRing h (chartRatio G U f g) = restrictRing h' (chartRatio G U f' g') := by
  subst f' g'
  rfl

private theorem ratioPatch_restrict {U V : S.affineOpens} (f : LocalDegreeOne B U)
    (g : LocalDegreeOne B V) {K L : RatioRefinement U V} (h : L.1 ≤ K.1)
    {W : (X B).Opens} (hW : W ≤ RatioDomain G U V f) (hL : W ≤ pullbackOpen B L.1) :
    restrictRing (le_inf hW (hL.trans ((relativeProj S B).hom.preimage_mono h)))
        (ratioPatch G f g K) =
      restrictRing (le_inf hW hL) (ratioPatch G f g L) := by
  unfold ratioPatch
  rw [restrictRing_comp, restrictRing_comp]
  have hKL : standardOpen G L.1
      (resDegreeOne B h (resDegreeOne B (ratioRefinement_le_left K) f)) ≤
      standardOpen G K.1 (resDegreeOne B (ratioRefinement_le_left K) f) := by
    rw [standardOpen_restrict]
    exact inf_le_left
  have e := chartRatio_restrict G h (resDegreeOne B (ratioRefinement_le_left K) f)
    (resDegreeOne B (ratioRefinement_le_right K) g) hKL
  have hW' : W ≤ standardOpen G L.1
      (resDegreeOne B h (resDegreeOne B (ratioRefinement_le_left K) f)) := by
    rw [resDegreeOne_comp]
    exact le_restricted_chart G (ratioRefinement_le_left L) f (hW.trans inf_le_left) hL
  have eq := congrArg (restrictRing hW') e
  rw [restrictRing_comp] at eq
  exact eq.trans (restrict_chartRatio_congr G (resDegreeOne_comp _ _ _)
    (resDegreeOne_comp _ _ _) _ _)

private theorem ratioDomain_le {U V : S.affineOpens} (f : LocalDegreeOne B U) :
    RatioDomain G U V f ≤ (relativeProj S B).hom ⁻¹ᵁ (U.1 ⊓ V.1) :=
  fun _ hx => ⟨standardOpen_le G U f hx.1, hx.2⟩

private theorem ratioPatch_gluing {U V : S.affineOpens} (f : LocalDegreeOne B U)
    (g : LocalDegreeOne B V) :
    ∃! r : Γ(X B, RatioDomain G U V f), ∀ K : RatioRefinement U V,
      restrictRing (V := RatioDomain G U V f ⊓ pullbackOpen B K.1) inf_le_left r =
        ratioPatch G f g K := by
  let O (K : RatioRefinement U V) := RatioDomain G U V f ⊓ pullbackOpen B K.1
  refine (X B).sheaf.existsUnique_gluing' O _ (fun _ => homOfLE inf_le_left)
    (affine_refinement_cover (ratioDomain_le G f)) (ratioPatch G f g) ?_
  intro K L
  have h : O K ⊓ O L ≤ (relativeProj S B).hom ⁻¹ᵁ (K.1.1 ⊓ L.1.1) :=
    fun _ hx => ⟨hx.1.2, hx.2.2⟩
  apply restrict_eq_on_affine_refinements h
  intro N
  let N' : RatioRefinement U V := ⟨N.1, (N.2.trans inf_le_left).trans K.2⟩
  have hNK : N'.1 ≤ K.1 := N.2.trans inf_le_left
  have hNL : N'.1 ≤ L.1 := N.2.trans inf_le_right
  change restrictRing inf_le_left (restrictRing inf_le_left (ratioPatch G f g K)) =
    restrictRing inf_le_left (restrictRing inf_le_right (ratioPatch G f g L))
  rw [restrictRing_comp, restrictRing_comp]
  exact (ratioPatch_restrict G f g hNK ((inf_le_left.trans inf_le_left).trans inf_le_left)
    inf_le_right).trans
    (ratioPatch_restrict G f g hNL ((inf_le_left.trans inf_le_right).trans inf_le_left)
      inf_le_right).symm

/-- The function `g/f` on the part of the chart of `f` lying above the base open
on which `g` is defined. -/
def relativeRatio {U V : S.affineOpens} (f : LocalDegreeOne B U) (g : LocalDegreeOne B V) :
    Γ(X B, RatioDomain G U V f) :=
  Classical.choose (ratioPatch_gluing G f g).exists

private theorem relativeRatio_restrict {U V : S.affineOpens} (f : LocalDegreeOne B U)
    (g : LocalDegreeOne B V) (K : RatioRefinement U V)
    {W : (X B).Opens} (hW : W ≤ RatioDomain G U V f) (hK : W ≤ pullbackOpen B K.1) :
    restrictRing hW (relativeRatio G f g) =
      restrictRing (le_restricted_chart G (ratioRefinement_le_left K) f
        (hW.trans inf_le_left) hK)
        (chartRatio G K.1 (resDegreeOne B (ratioRefinement_le_left K) f)
          (resDegreeOne B (ratioRefinement_le_right K) g)) := by
  have e := congrArg (restrictRing (le_inf hW hK))
    (Classical.choose_spec (ratioPatch_gluing G f g).exists K)
  unfold ratioPatch at e
  rw [restrictRing_comp, restrictRing_comp] at e
  exact e

private theorem resDegreeOne_refl {U : S.affineOpens} (f : LocalDegreeOne B U) :
    resDegreeOne B le_rfl f = f := by
  apply Subtype.ext
  change B.sections.map (𝟙 (op U.1)) (f : B.ring U.1) = _
  simp

private theorem restrict_relativeRatio_same {U : S.affineOpens} (f g : LocalDegreeOne B U)
    {W : (X B).Opens} (hf : W ≤ standardOpen G U f) :
    restrictRing (le_inf hf (hf.trans (standardOpen_le G U f))) (relativeRatio G f g) =
      restrictRing hf (chartRatio G U f g) := by
  let L : RatioRefinement U U := ⟨U, le_inf le_rfl le_rfl⟩
  have hp := hf.trans (standardOpen_le G U f)
  exact (relativeRatio_restrict G f g L (le_inf hf hp) hp).trans
    (restrict_chartRatio_congr G (resDegreeOne_refl f) (resDegreeOne_refl g) _ hf)

private theorem relativeRatio_res_numerator {U V V' : S.affineOpens}
    (f : LocalDegreeOne B U) (g : LocalDegreeOne B V) (h : V' ≤ V)
    {W : (X B).Opens} (hf : W ≤ standardOpen G U f) (hV' : W ≤ pullbackOpen B V') :
    restrictRing (le_inf hf (hV'.trans ((relativeProj S B).hom.preimage_mono h)))
        (relativeRatio G f g) =
      restrictRing (le_inf hf hV') (relativeRatio G f (resDegreeOne B h g)) := by
  apply restrict_eq_on_affine_refinements (Z := U.1 ⊓ V'.1)
    (fun _ hx => ⟨standardOpen_le G U f (hf hx), hV' hx⟩)
  intro K
  let K' : RatioRefinement U V := ⟨K.1, le_inf (K.2.trans inf_le_left)
    ((K.2.trans inf_le_right).trans h)⟩
  rw [restrictRing_comp, restrictRing_comp,
    relativeRatio_restrict G f g K' _ inf_le_right,
    relativeRatio_restrict G f (resDegreeOne B h g) K _ inf_le_right]
  exact restrict_chartRatio_congr G rfl (resDegreeOne_comp h (K.2.trans inf_le_right) g).symm _ _

end RelativeCharts


private theorem standardOpen_mul {S : Scheme.{u}} {B : QCGradedAlgebra S}
    (G : Gluing B (relativeProj S B)) (U : S.affineOpens) (f g : LocalDegreeOne B U) :
    G.ι.app U ''ᵁ Proj.basicOpen (B.grading U.1) ((f : B.ring U.1) * (g : B.ring U.1)) =
      standardOpen G U f ⊓ standardOpen G U g := by
  rw [Proj.basicOpen_mul]
  apply Opens.ext
  exact Set.image_inter (Scheme.Hom.injective (G.ι.app U))

private theorem chartRatio_self {S : Scheme.{u}} {B : QCGradedAlgebra S}
    (G : Gluing B (relativeProj S B)) (U : S.affineOpens) (f : LocalDegreeOne B U) :
    chartRatio G U f f = 1 := by
  unfold chartRatio
  rw [ratio_self]
  exact congrArg ((G.ι.app U).appIso _).inv
    ((Proj.awayToSection (B.grading U.1) (f : B.ring U.1)).hom.map_one) |>.trans
    (((G.ι.app U).appIso _).inv.hom.map_one)

private theorem pair_chartRatios {S : Scheme.{u}} {B : QCGradedAlgebra S}
    (G : Gluing B (relativeProj S B)) (U : S.affineOpens) (f g h : LocalDegreeOne B U) :
    restrictRing (V := standardOpen G U f ⊓ standardOpen G U g) inf_le_right (chartRatio G U g h) *
        restrictRing inf_le_left (chartRatio G U f g) =
      restrictRing inf_le_left (chartRatio G U f h) := by
  let A := B.grading U.1
  let x : B.ring U.1 := (f : B.ring U.1) * (g : B.ring U.1)
  let W := Proj.basicOpen A x
  have hf : W ≤ Proj.basicOpen A (f : B.ring U.1) :=
    Proj.basicOpen_mono A _ _ ⟨g, rfl⟩
  have hg : W ≤ Proj.basicOpen A (g : B.ring U.1) :=
    Proj.basicOpen_mono A _ _ ⟨f, mul_comm _ _⟩
  -- Use the two maps to the common localization at the product.
  have eqPair := standardOpen_mul G U f g
  have cone (P : (X B).Opens) (hPf : P ≤ standardOpen G U f) (hPg : P ≤ standardOpen G U g)
      (eP : P = G.ι.app U ''ᵁ W) :
      restrictRing hPg (chartRatio G U g h) * restrictRing hPf (chartRatio G U f g) =
        restrictRing hPf (chartRatio G U f h) := by
    subst P
    have efg := res_chartRatio G U f g hf
    have efh := res_chartRatio G U f h hf
    have egh := res_chartRatio G U g h hg
    erw [efg, efh, egh]
    erw [res_absoluteRatio A f.property g.property g.property (rfl : x = _),
      res_absoluteRatio A f.property h.property g.property (rfl : x = _),
      res_absoluteRatio A g.property h.property f.property (mul_comm _ _ : x = _)]
    let r := Proj.awayToSection A x ≫ ((G.ι.app U).appIso W).inv
    exact (r.hom.map_mul _ _).symm.trans (congrArg r (pair_ratios A f.property g.property h.property))
  exact cone _ inf_le_left inf_le_right eqPair.symm

section RelativeTransitions

variable {S : Scheme.{u}} {B : QCGradedAlgebra S}
  (G : Gluing B (relativeProj S B))

private theorem relativeRatios_mul {U V Z : S.affineOpens}
    (f : LocalDegreeOne B U) (g : LocalDegreeOne B V) (t : LocalDegreeOne B Z)
    {W : (X B).Opens} (hf : W ≤ standardOpen G U f) (hg : W ≤ standardOpen G V g)
    (ht : W ≤ pullbackOpen B Z) :
    restrictRing (le_inf hf (hg.trans (standardOpen_le G V g))) (relativeRatio G f g) *
        restrictRing (le_inf hg ht) (relativeRatio G g t) =
      restrictRing (le_inf hf ht) (relativeRatio G f t) := by
  apply restrict_eq_on_affine_refinements (Z := U.1 ⊓ (V.1 ⊓ Z.1))
    (fun _ hx => ⟨standardOpen_le G U f (hf hx), standardOpen_le G V g (hg hx), ht hx⟩)
  intro K
  let Kfg : RatioRefinement U V := ⟨K.1, K.2.trans (le_inf inf_le_left (inf_le_right.trans inf_le_left))⟩
  let Kgt : RatioRefinement V Z := ⟨K.1, K.2.trans inf_le_right⟩
  let Kft : RatioRefinement U Z := ⟨K.1, K.2.trans (le_inf inf_le_left (inf_le_right.trans inf_le_right))⟩
  let fK := resDegreeOne B (ratioRefinement_le_left Kfg) f
  let gK := resDegreeOne B (ratioRefinement_le_left Kgt) g
  let tK := resDegreeOne B (ratioRefinement_le_right Kgt) t
  rw [restrictRing_mul, restrictRing_comp, restrictRing_comp, restrictRing_comp,
    relativeRatio_restrict G f g Kfg _ inf_le_right,
    relativeRatio_restrict G g t Kgt _ inf_le_right,
    relativeRatio_restrict G f t Kft _ inf_le_right]
  have hF : W ⊓ pullbackOpen B K.1 ≤ standardOpen G K.1 fK :=
    le_restricted_chart G (ratioRefinement_le_left Kfg) f (inf_le_left.trans hf) inf_le_right
  have hG : W ⊓ pullbackOpen B K.1 ≤ standardOpen G K.1 gK :=
    le_restricted_chart G (ratioRefinement_le_left Kgt) g (inf_le_left.trans hg) inf_le_right
  have e := congrArg (restrictRing (le_inf hF hG)) (pair_chartRatios G K.1 fK gK tK)
  rw [restrictRing_mul, restrictRing_comp, restrictRing_comp, restrictRing_comp, mul_comm] at e
  exact e

end RelativeTransitions

theorem transitions : TransitionStatement.{u} := by
  intro S B G U f g h
  constructor
  · let W := standardOpen G U f ⊓ standardOpen G U g
    let r := restrictRing (V := W) inf_le_left (chartRatio G U f g)
    let s := restrictRing (V := W) inf_le_right (chartRatio G U g f)
    have e := pair_chartRatios G U f g f
    rw [chartRatio_self] at e
    have hunit : s * r = 1 :=
      e.trans ((X B).presheaf.map (homOfLE (inf_le_left : W ≤ standardOpen G U f)).op).hom.map_one
    exact .of_mul_eq_one s (mul_comm _ _ |>.trans hunit)
  · intro W hf hg _
    have e := congrArg (restrictRing (le_inf hf hg)) (pair_chartRatios G U f g h)
    rw [restrictRing_mul, restrictRing_comp, restrictRing_comp, restrictRing_comp] at e
    exact e

section GradedPullback

open scoped TensorProduct

variable {S T : Scheme.{u}} {f : T ⟶ S} {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}

private theorem generated_on_affine_pair (a : SectionMap f B C) (ha : a.IsAffineTensor)
    (hB : GeneratedInDegreeOne B) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    Algebra.adjoin (C.grading V.1 0)
      (Set.range (fun x : LocalDegreeOne C V => (x : C.ring V.1))) = ⊤ := by
  classical
  let D := Algebra.adjoin (C.grading V.1 0)
    (Set.range (fun x : LocalDegreeOne C V => (x : C.ring V.1)))
  have himage (x : B.ring U.1) : a.onPair h x ∈ D := by
    have hx : x ∈ Algebra.adjoin (B.grading U.1 0)
        (Set.range (fun x : LocalDegreeOne B U => (x : B.ring U.1))) :=
      (hB U).symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun x _ => a.onPair h x ∈ D) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨y, rfl⟩
      exact Algebra.subset_adjoin ⟨⟨a.onPair h y, (a.onPair h).map_mem y.property⟩, rfl⟩
    · intro r
      exact D.algebraMap_mem ⟨a.onPair h r, (a.onPair h).map_mem r.property⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact D.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact D.mul_mem hx hy
  have hdegree (n : ℕ) (x : C.grading V.1 n) : (x : C.ring V.1) ∈ D := by
    let _ := (f.appLE U.1 V.1 h).hom.toAlgebra
    obtain ⟨e, he⟩ := ha U V h n
    obtain ⟨b, rfl⟩ := e.surjective x
    induction b using TensorProduct.inductionOn with
    | tmul s b =>
      rw [he]
      refine D.mul_mem ?_ (himage b)
      exact D.algebraMap_mem (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero
        (C.grading V.1) s)
    | add a b ha hb =>
      rw [map_add, Submodule.coe_add]
      exact D.add_mem ha hb
  apply top_unique
  intro x _
  change x ∈ D
  rw [← DirectSum.sum_support_decompose (C.grading V.1) x]
  exact Subalgebra.sum_mem D fun n _ => hdegree n _

private abbrev affineScalars (T : Scheme.{u}) (V W : T.affineOpens) (h : W ≤ V) :
    Algebra Γ(T, V.1) Γ(T, W.1) :=
  (T.presheaf.map (homOfLE (show W.1 ≤ V.1 from h)).op).hom.toAlgebra

private theorem grading_tensor_restriction (V W : T.affineOpens) (h : W ≤ V) (n : ℕ) :
    let _ := affineScalars T V W h
    ∃ e : (Γ(T, W.1) ⊗[Γ(T, V.1)] C.grading V.1 n) ≃ₗ[Γ(T, W.1)] C.grading W.1 n,
      ∀ (s : Γ(T, W.1)) (b : C.grading V.1 n),
        (e (s ⊗ₜ b) : C.ring W.1) = s • (C.res h) (b : C.ring V.1) := by
  let _ := affineScalars T V W h
  obtain ⟨e, he⟩ := QuasiCoherentAffineTest.module_tensor_restriction T (C.degree n)
    (C.qc n) V.1 W.1 V.2 W.2 h
  let eV := C.degreeSections V.1 n
  let eW := C.degreeSections W.1 n
  refine ⟨(eV.symm.baseChange Γ(T, V.1) Γ(T, W.1)) ≪≫ₗ e ≪≫ₗ eW, ?_⟩
  intro s b
  change (eW (e ((eV.symm.baseChange _ _) (s ⊗ₜ b))) : C.ring W.1) = _
  rw [LinearEquiv.baseChange_tmul, he, map_smul, Submodule.coe_smul_of_tower]
  exact congrArg (s • ·) ((C.degreeSections_res h n (eV.symm b)).trans
    (congrArg (fun t : C.grading V.1 n => C.res h (t : C.ring V.1)) (eV.apply_symm_apply b)))

private theorem graded_tensor_restriction (V W : T.affineOpens) (h : W ≤ V) :
    let _ := affineScalars T V W h
    ∃ e : (Γ(T, W.1) ⊗[Γ(T, V.1)] C.ring V.1) ≃ₗ[Γ(T, W.1)] C.ring W.1,
      ∀ (s : Γ(T, W.1)) (b : C.ring V.1), e (s ⊗ₜ b) = s • C.res h b := by
  let _ := affineScalars T V W h
  classical
  choose e he using grading_tensor_restriction (C := C) V W h
  let EV := DirectSum.decomposeLinearEquiv (C.grading V.1)
  let EW := DirectSum.decomposeLinearEquiv (C.grading W.1)
  let E := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(T, W.1) Γ(T, W.1)) EV ≪≫ₗ
    TensorProduct.directSumRight Γ(T, V.1) Γ(T, W.1) Γ(T, W.1) (fun n => C.grading V.1 n) ≪≫ₗ
    DirectSum.congrLinearEquiv e ≪≫ₗ EW.symm
  refine ⟨E, ?_⟩
  intro s b
  rw [← EV.symm_apply_apply b]
  generalize EV b = x
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n t
    change E (s ⊗ₜ[Γ(T, V.1)] (EV.symm (DirectSum.of _ n t))) = _
    rw [show (EV.symm (DirectSum.of _ n t)) = (t : C.ring V.1) from
      DirectSum.decompose_symm_of (C.grading V.1) t]
    dsimp only [E, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply]
    change EW.symm (DirectSum.congrLinearEquiv e
      (TensorProduct.directSumRight Γ(T, V.1) Γ(T, W.1) Γ(T, W.1)
        (fun n => C.grading V.1 n) (s ⊗ₜ[Γ(T, V.1)] (EV t)))) = _
    have eV : EV (t : C.ring V.1) = DirectSum.lof Γ(T, V.1) _ _ n t := by
      apply EV.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact (DirectSum.decomposeLinearEquiv_symm_lof (C.grading V.1) n t).symm
    rw [eV, TensorProduct.directSumRight_tmul_lof,
      DirectSum.lof_eq_of, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rw [← DirectSum.lof_eq_of Γ(T, W.1)]
    exact (DirectSum.decomposeLinearEquiv_symm_lof (C.grading W.1) n _).trans (he n s t)
  · intro a b ha hb
    rw [map_add, TensorProduct.tmul_add, map_add, ha, hb, map_add, smul_add]

private theorem generatedInDegreeOne_baseChange (a : SectionMap f B C)
    (ha : a.IsAffineTensor) (hB : GeneratedInDegreeOne B) :
    GeneratedInDegreeOne C := by
  intro V
  classical
  let A := Γ(T, V.1)
  let Good : Set A := {r | ∃ U : S.affineOpens, T.basicOpen r ≤ f ⁻¹ᵁ U.1}
  have hspan : Ideal.span Good = ⊤ := by
    rw [← V.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := f x) (U := (⊤ : S.Opens)) (by trivial)
    let Q : T.Opens := V.1 ⊓ f ⁻¹ᵁ U
    have hxQ : x ∈ Q := ⟨hx, hxU⟩
    obtain ⟨r, hr, hxr⟩ := V.2.exists_basicOpen_le (⟨x, hxQ⟩ : Q) hx
    exact Opens.mem_iSup.mpr ⟨⟨r, ⟨⟨U, hU⟩, hr.trans inf_le_right⟩⟩, hxr⟩
  let W (r : Good) : T.affineOpens := ⟨T.basicOpen r.1, V.2.basicOpen r.1⟩
  let h (r : Good) : W r ≤ V := T.basicOpen_le r.1
  let A' (r : Good) := Γ(T, (W r).1)
  let (r : Good) : Algebra A (A' r) := affineScalars T V (W r) (h r)
  let (r : Good) : Module A (C.ring (W r).1) :=
    Module.compHom (C.ring (W r).1) (algebraMap A (A' r))
  let (r : Good) : IsScalarTower A (A' r) (C.ring (W r).1) := IsScalarTower.of_compHom A (A' r) (C.ring (W r).1)
  have (r : Good) : IsLocalization.Away r.1 (A' r) := V.2.isLocalization_basicOpen r.1
  choose e he using fun r : Good => graded_tensor_restriction (C := C) V (W r) (h r)
  let F (r : Good) : C.ring V.1 →ₗ[A] C.ring (W r).1 :=
    ((e r).restrictScalars A).toLinearMap.comp (TensorProduct.mk A (A' r) (C.ring V.1) 1)
  have F_def (r : Good) (x : C.ring V.1) : F r x = C.res (h r) x := by
    change e r (1 ⊗ₜ[A] x) = _
    rw [he, one_smul]
  have (r : Good) : IsLocalizedModule.Away r.1 (F r) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r.1) (A' r) (F r)).mpr
      (IsBaseChange.of_equiv (f := F r) (e r) fun _ => rfl)
  let D := Algebra.adjoin A (Set.range (fun x : LocalDegreeOne C V => (x : C.ring V.1)))
  have hD (x : C.ring V.1) : x ∈ D := by
    apply Submodule.mem_of_isLocalized_span Good hspan (fun r => (C.ring (W r).1 : Type u)) F (N := D.toSubmodule)
    intro r
    let E := D.toSubmonoid.map (C.res (h r)).toRingHom.toMonoidHom
    have hloc :
        D.toSubmodule.localized' (A' r) (Submonoid.powers r.1) (F r) =
          (Algebra.adjoin (A' r) (E : Set (C.ring (W r).1))).toSubmodule := by
      rw [Submodule.localized'_eq_span,
        Algebra.adjoin_eq_span (A' r) (E : Set (C.ring (W r).1)), Submonoid.closure_eq]
      congr 1
      ext y
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, (F_def r x).symm.trans hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, hx, (F_def r x).trans hy⟩⟩
    let D' := Algebra.adjoin (A' r) (E : Set (C.ring (W r).1))
    have hdegree (y : C.grading (W r).1 1) : (y : C.ring (W r).1) ∈ D' := by
      obtain ⟨e₁, he₁⟩ := grading_tensor_restriction (C := C) V (W r) (h r) 1
      obtain ⟨z, rfl⟩ := e₁.surjective y
      induction z using TensorProduct.inductionOn with
      | tmul s b =>
        rw [he₁]
        apply D'.smul_mem
        exact Algebra.subset_adjoin ⟨b, Algebra.subset_adjoin ⟨b, rfl⟩, rfl⟩
      | add x y hx hy =>
        rw [map_add, Submodule.coe_add]
        exact D'.add_mem hx hy
    obtain ⟨U, hU⟩ := r.2
    have hgen := generated_on_affine_pair a ha hB U (W r) hU
    have hy (y : C.ring (W r).1) : y ∈ D' := by
      have hm : y ∈ Algebra.adjoin (C.grading (W r).1 0)
          (Set.range (fun x : LocalDegreeOne C (W r) => (x : C.ring (W r).1))) :=
        hgen.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction (p := fun y _ => y ∈ D') ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨y, rfl⟩
        exact hdegree y
      · intro r₀
        obtain ⟨s, hs⟩ := (C.zero_bijective (W r).1).2 r₀
        exact hs ▸ D'.algebraMap_mem s
      · exact fun _ _ _ _ hx hy => D'.add_mem hx hy
      · exact fun _ _ _ _ hx hy => D'.mul_mem hx hy
    change F r x ∈ D.toSubmodule.localized₀ (Submonoid.powers r.1) (F r)
    rw [← Submodule.restrictScalars_localized' (A' r), hloc]
    exact hy (F r x)
  apply top_unique
  intro x _
  refine Algebra.adjoin_induction (p := fun x _ => x ∈ Algebra.adjoin (C.grading V.1 0) _)
    ?_ ?_ ?_ ?_ (hD x)
  · exact fun x hx => Algebra.subset_adjoin hx
  · intro r
    exact (Algebra.adjoin (C.grading V.1 0) _).algebraMap_mem
      (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero (C.grading V.1) r)
  · exact fun _ _ _ _ hx hy => add_mem hx hy
  · exact fun _ _ _ _ hx hy => mul_mem hx hy

theorem existsGradedPullback :
    Specs.SchemeFoundations.ProjTwistingLine.GradedPullbackStatement.{u} := by
  intro S T f B hB
  obtain ⟨C, a, hdeg, htensor⟩ := RelativeProj.existsGradedPullback f B
  exact ⟨C, a, hdeg, htensor, generatedInDegreeOne_baseChange a htensor hB⟩

end GradedPullback

section Cocycle

variable {Y : Scheme.{u}} {ι : Type u} {U : ι → Y.Opens}

/-- The transition coefficients are expressed in the frame of the first chart. -/
structure LineCocycle (U : ι → Y.Opens) where
  coefficient (i j : ι) : Γ(Y, U i ⊓ U j)
  self (i : ι) : coefficient i i = 1
  cocycle (i j k : ι) (W : Y.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    restrictRing (le_inf hi hj) (coefficient i j) *
      restrictRing (le_inf hj hk) (coefficient j k) =
      restrictRing (le_inf hi hk) (coefficient i k)

namespace LineCocycle

variable (c : LineCocycle U)

private def coefficientOn (i j : ι) {W : Y.Opens} (hi : W ≤ U i) (hj : W ≤ U j) : Γ(Y, W) :=
  restrictRing (le_inf hi hj) (c.coefficient i j)

private theorem restrict_coefficientOn (i j : ι) {V W : Y.Opens} (h : V ≤ W)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    restrictRing h (c.coefficientOn i j hi hj) =
      c.coefficientOn i j (h.trans hi) (h.trans hj) :=
  restrictRing_comp h (le_inf hi hj) _

private abbrev overlap (W : Y.Opens) (i j : ι) := (W ⊓ U i) ⊓ (W ⊓ U j)

private def coefficientOverlap (W : Y.Opens) (i j : ι) : Γ(Y, overlap (U := U) W i j) :=
  c.coefficientOn i j (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

private abbrev frameCoordinate (W : Y.Opens) (i : ι) := Γ(Y, W ⊓ U i)

private local instance coordinateModule (W : Y.Opens) (i : ι) :
    Module Γ(Y, W) (frameCoordinate (U := U) W i) :=
  (Y.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op).hom.toModule

private theorem coordinate_smul (W : Y.Opens) (i : ι) (r : Γ(Y, W))
    (x : frameCoordinate (U := U) W i) :
    r • x = restrictRing inf_le_left r * x := rfl

private def matching (W : Y.Opens) :
    Submodule Γ(Y, W) (∀ i : ι, frameCoordinate (U := U) W i) where
  carrier := {s | ∀ i j : ι, restrictRing (V := overlap W i j) inf_le_left (s i) =
    c.coefficientOverlap W i j * restrictRing inf_le_right (s j)}
  zero_mem' := by
    intro i j
    change restrictRing (V := overlap W i j) inf_le_left 0 =
      c.coefficientOverlap W i j * restrictRing inf_le_right 0
    simp [restrictRing]
  add_mem' := by
    intro a b ha hb i j
    change restrictRing (V := overlap W i j) inf_le_left (a i + b i) =
      c.coefficientOverlap W i j * restrictRing inf_le_right (a j + b j)
    have map_add' {V V' : Y.Opens} (h : V' ≤ V) (x y : Γ(Y, V)) :
        restrictRing h (x + y) = restrictRing h x + restrictRing h y :=
      (Y.presheaf.map (homOfLE h).op).hom.map_add x y
    simp only [map_add', mul_add, ha i j, hb i j]
  smul_mem' := by
    intro r a ha i j
    change restrictRing (V := overlap W i j) inf_le_left (r • a i) =
      c.coefficientOverlap W i j * restrictRing inf_le_right (r • a j)
    rw [coordinate_smul, coordinate_smul, restrictRing_mul, restrictRing_mul,
      restrictRing_comp, restrictRing_comp, ha i j]
    exact mul_left_comm _ _ _

private def matchingRestrict {V W : Y.Opens} (h : V ≤ W) (s : c.matching W) : c.matching V :=
  ⟨fun i => restrictRing (inf_le_inf_right (U i) h) (s.val i), by
    intro i j
    let h' : overlap V i j ≤ overlap W i j :=
      inf_le_inf (inf_le_inf_right (U i) h) (inf_le_inf_right (U j) h)
    have e := congrArg (restrictRing h') (s.property i j)
    rw [restrictRing_mul, restrictRing_comp, restrictRing_comp] at e
    have ec : restrictRing h' (c.coefficientOverlap W i j) = c.coefficientOverlap V i j :=
      c.restrict_coefficientOn i j h' (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right)
    rw [ec] at e
    change restrictRing inf_le_left (restrictRing _ (s.val i)) =
      c.coefficientOverlap V i j * restrictRing inf_le_right (restrictRing _ (s.val j))
    rw [restrictRing_comp, restrictRing_comp]
    exact e⟩

private theorem matchingRestrict_val {V W : Y.Opens} (h : V ≤ W) (s : c.matching W) (i : ι) :
    (c.matchingRestrict h s).val i = restrictRing (inf_le_inf_right (U i) h) (s.val i) := rfl

private def matchingPresheaf : Y.PresheafOfModules where
  obj W := ModuleCat.of Γ(Y, W.unop) (c.matching W.unop)
  map {W V} a := ModuleCat.ofHom
    (X := ModuleCat.of Γ(Y, W.unop) (c.matching W.unop))
    (Y := (ModuleCat.restrictScalars (Y.presheaf.map a).hom).obj
      (ModuleCat.of Γ(Y, V.unop) (c.matching V.unop)))
    { toFun := c.matchingRestrict a.unop.le
      map_add' := by
        intro s t
        apply Subtype.ext
        funext i
        exact (Y.presheaf.map (homOfLE (inf_le_inf_right (U i) a.unop.le)).op).hom.map_add _ _
      map_smul' := by
        intro r s
        apply Subtype.ext
        funext i
        change restrictRing (inf_le_inf_right (U i) a.unop.le) (r • s.val i) =
          (restrictRing a.unop.le r) • restrictRing (inf_le_inf_right (U i) a.unop.le) (s.val i)
        rw [coordinate_smul, coordinate_smul, restrictRing_mul, restrictRing_comp, restrictRing_comp] }
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext i
    change restrictRing le_rfl (s.val i) = s.val i
    simp [restrictRing]
  map_comp a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext i
    exact (restrictRing_comp _ _ _).symm

private theorem matchingPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (X := (Y : TopCat.{u})) c.matchingPresheaf.presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro κ V s hs
  let W := ⨆ k, V k
  let h (k : κ) : V k ≤ W := le_iSup V k
  have coordinate_gluing (i : ι) :
      ∃! r : Γ(Y, W ⊓ U i), ∀ k : κ,
        restrictRing (inf_le_inf_right (U i) (h k)) r = (s k).val i := by
    refine Y.sheaf.existsUnique_gluing' (fun k => V k ⊓ U i) _ _ ?_ _ ?_
    · rw [iSup_inf_eq]
    · intro k l
      let O := V k ⊓ V l
      let O' := (V k ⊓ U i) ⊓ (V l ⊓ U i)
      have hO : O' ≤ O ⊓ U i := by
        exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have e := congrArg (fun t : c.matching O => t.val i) (hs k l)
      change restrictRing (inf_le_inf_right (U i) (inf_le_left : O ≤ V k)) ((s k).val i) =
        restrictRing (inf_le_inf_right (U i) (inf_le_right : O ≤ V l)) ((s l).val i) at e
      exact (restrictRing_comp hO _ _).symm.trans
        ((congrArg (restrictRing hO) e).trans (restrictRing_comp hO _ _))
  choose r hr hr_unique using coordinate_gluing
  have hr_mem : r ∈ c.matching W := by
    intro i j
    let O (k : κ) := overlap (U := U) (V k) i j
    let e (k : κ) : O k ≤ overlap (U := U) W i j :=
      inf_le_inf (inf_le_inf_right (U i) (h k)) (inf_le_inf_right (U j) (h k))
    refine Y.sheaf.eq_of_locally_eq' O _ (fun k => homOfLE (e k)) ?_ _ _ ?_
    · have eqO : ∀ Z : Y.Opens, overlap (U := U) Z i j = Z ⊓ (U i ⊓ U j) := by
        intro Z
        simp [inf_assoc, inf_left_comm]
      simp only [O, eqO, iSup_inf_eq, W, le_refl]
    · intro k
      have hk := (s k).property i j
      change restrictRing (e k) (restrictRing inf_le_left (r i)) =
        restrictRing (e k) (c.coefficientOverlap W i j * restrictRing inf_le_right (r j))
      rw [restrictRing_mul, restrictRing_comp, restrictRing_comp]
      have ec : restrictRing (e k) (c.coefficientOverlap W i j) =
          c.coefficientOverlap (V k) i j :=
        c.restrict_coefficientOn i j (e k) (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)
      rw [ec]
      rw [← restrictRing_comp (inf_le_left : O k ≤ V k ⊓ U i)
        (inf_le_inf_right (U i) (h k)),
        ← restrictRing_comp (inf_le_right : O k ≤ V k ⊓ U j)
        (inf_le_inf_right (U j) (h k)), hr i k, hr j k]
      exact hk
  refine ⟨⟨r, hr_mem⟩, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    funext i
    exact hr i k
  · intro t ht
    apply Subtype.ext
    funext i
    apply hr_unique i
    intro k
    exact congrArg (fun x : c.matching (V k) => x.val i) (ht k)

noncomputable def sheaf : Y.Modules :=
  ⟨c.matchingPresheaf, c.matchingPresheaf_isSheaf⟩

private theorem coefficientOn_self (i : ι) {W : Y.Opens} (hi : W ≤ U i) :
    c.coefficientOn i i hi hi = 1 := by
  unfold coefficientOn
  rw [c.self]
  exact (Y.presheaf.map (homOfLE (le_inf hi hi)).op).hom.map_one

private def matchingFrame (i : ι) {W : Y.Opens} (h : W ≤ U i) (r : Γ(Y, W)) :
    c.matching W :=
  ⟨fun j => c.coefficientOn j i inf_le_right (inf_le_left.trans h) *
      restrictRing inf_le_left r, by
    intro j k
    change restrictRing (V := overlap (U := U) W j k) inf_le_left (_ * _) =
      c.coefficientOverlap W j k * restrictRing inf_le_right (_ * _)
    rw [restrictRing_mul, restrictRing_mul, c.restrict_coefficientOn,
      c.restrict_coefficientOn, restrictRing_comp, restrictRing_comp]
    rw [← mul_assoc]
    let O := overlap (U := U) W j k
    have e := c.cocycle j k i O (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right) (inf_le_left.trans (inf_le_left.trans h))
    exact (congrArg (fun a : Γ(Y, O) => a * restrictRing (inf_le_left.trans inf_le_left) r) e).symm⟩

private theorem matchingFrame_bijective (i : ι) {W : Y.Opens} (h : W ≤ U i) :
    Function.Bijective (c.matchingFrame i h) := by
  constructor
  · intro r t e
    have e' := congrArg (fun s : c.matching W => s.val i) e
    change c.coefficientOn i i _ _ * restrictRing inf_le_left r =
      c.coefficientOn i i _ _ * restrictRing inf_le_left t at e'
    simp only [coefficientOn_self, one_mul] at e'
    have e'' := congrArg (restrictRing (le_inf le_rfl h)) e'
    simpa only [restrictRing_comp, show ∀ q : Γ(Y, W), restrictRing le_rfl q = q by
      intro q
      simp [restrictRing]] using e''
  · intro s
    refine ⟨restrictRing (le_inf le_rfl h) (s.val i), Subtype.ext (funext fun j => ?_)⟩
    have hj : W ⊓ U j ≤ W ⊓ U i := inf_le_left.trans (le_inf le_rfl h)
    let k : W ⊓ U j ≤ overlap (U := U) W j i := le_inf le_rfl hj
    have e := congrArg (restrictRing k) (s.property j i)
    rw [restrictRing_mul, restrictRing_comp, restrictRing_comp] at e
    change c.coefficientOn j i inf_le_right (inf_le_left.trans h) *
      restrictRing inf_le_left (restrictRing (le_inf le_rfl h) (s.val i)) = s.val j
    rw [restrictRing_comp]
    have ec : restrictRing k (c.coefficientOverlap W j i) =
        c.coefficientOn j i (inf_le_right : W ⊓ U j ≤ U j) (inf_le_left.trans h) :=
      c.restrict_coefficientOn j i k (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right)
    rw [ec] at e
    exact e.symm.trans (by simp [restrictRing])

/-- The section with coordinate 1 in chart `i`. -/
def frame (i : ι) : Γ(c.sheaf, U i) := c.matchingFrame i le_rfl 1

private theorem smul_restrict_frame (i : ι) {W : Y.Opens} (h : W ≤ U i)
    (r : Γ(Y, W)) : r • restrictModule h (c.frame i) = c.matchingFrame i h r := by
  apply Subtype.ext
  funext j
  change restrictRing inf_le_left r *
    restrictRing (inf_le_inf_right (U j) h) _ = _
  change _ * restrictRing _
    (c.coefficientOn j i inf_le_right (inf_le_left.trans (le_refl (U i))) *
      restrictRing inf_le_left (1 : Γ(Y, U i))) =
    c.coefficientOn j i inf_le_right (inf_le_left.trans h) * restrictRing inf_le_left r
  rw [restrictRing_mul, restrict_coefficientOn, restrictRing_comp]
  have hOne : restrictRing (W := U i) (V := W ⊓ U j) (inf_le_left.trans h) 1 = 1 :=
    (Y.presheaf.map (homOfLE (inf_le_left.trans h)).op).hom.map_one
  rw [hOne, mul_one, mul_comm]

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

theorem isFrame (i : ι) : IsIso (LineBundleSpecs.sectionMap (c.frame i)) := by
  apply (isIso_sectionMap_iff (c.frame i)).mpr
  intro W h
  change Function.Bijective (fun r : Γ(Y, W) => r • restrictModule h (c.frame i))
  simpa only [smul_restrict_frame] using c.matchingFrame_bijective i h

theorem isLineBundle (hU : (⨆ i, U i) = ⊤) : LineBundleSpecs.IsLineBundle c.sheaf := by
  intro x
  have hx : x ∈ ⨆ i, U i := hU.symm ▸ (show x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let h := c.isFrame i
  exact ⟨U i, hi, ⟨(asIso (LineBundleSpecs.sectionMap (c.frame i))).symm⟩⟩

end LineCocycle

end Cocycle

section RelativeTwist

variable {S : Scheme.{u}} {B : QCGradedAlgebra S}
  (G : Gluing B (relativeProj S B))

private abbrev FrameIndex (B : QCGradedAlgebra S) := Σ U : S.affineOpens, LocalDegreeOne B U

private abbrev frameOpen (i : FrameIndex B) := standardOpen G i.1 i.2

private def transitionCoefficient (i j : FrameIndex B) : Γ(X B, frameOpen G i ⊓ frameOpen G j) :=
  restrictRing (le_inf inf_le_left (inf_le_right.trans (standardOpen_le G j.1 j.2)))
    (relativeRatio G i.2 j.2)

private def relativeCocycle : LineCocycle (frameOpen G) where
  coefficient := transitionCoefficient G
  self i := by
    unfold transitionCoefficient
    rw [restrict_relativeRatio_same, chartRatio_self]
    exact ((X B).presheaf.map (homOfLE inf_le_left).op).hom.map_one
  cocycle i j k W hi hj hk := by
    unfold transitionCoefficient
    rw [restrictRing_comp, restrictRing_comp, restrictRing_comp]
    exact relativeRatios_mul G i.2 j.2 k.2 hi hj (hk.trans (standardOpen_le G k.1 k.2))

private def relativeSection (U : S.affineOpens) (g : LocalDegreeOne B U) :
    Γ((relativeCocycle G).sheaf, pullbackOpen B U) :=
  ⟨fun i => restrictRing (le_inf inf_le_right inf_le_left) (relativeRatio G i.2 g), by
    intro i j
    let W : (X B).Opens := (pullbackOpen B U ⊓ frameOpen G i) ⊓ (pullbackOpen B U ⊓ frameOpen G j)
    have hi : W ≤ frameOpen G i := inf_le_left.trans inf_le_right
    have hj : W ≤ frameOpen G j := inf_le_right.trans inf_le_right
    have hU : W ≤ pullbackOpen B U := inf_le_left.trans inf_le_left
    change restrictRing inf_le_left (restrictRing _ (relativeRatio G i.2 g)) =
      restrictRing _ (restrictRing _ (relativeRatio G i.2 j.2)) *
        restrictRing inf_le_right (restrictRing _ (relativeRatio G j.2 g))
    rw [restrictRing_comp, restrictRing_comp, restrictRing_comp]
    exact (relativeRatios_mul G i.2 j.2 g hi hj hU).symm⟩

private theorem relativeSection_restrict {U V : S.affineOpens}
    (h : V ≤ U) (g : LocalDegreeOne B U) :
    restrictModule ((relativeProj S B).hom.preimage_mono h) (relativeSection G U g) =
      relativeSection G V (resDegreeOne B h g) := by
  apply Subtype.ext
  funext i
  change restrictRing _ (restrictRing _ (relativeRatio G i.2 g)) =
    restrictRing _ (relativeRatio G i.2 (resDegreeOne B h g))
  rw [restrictRing_comp]
  exact relativeRatio_res_numerator G i.2 g h inf_le_right inf_le_left

private theorem relativeSection_on_chart (U : S.affineOpens) (f g : LocalDegreeOne B U) :
    restrictModule (standardOpen_le G U f)
      (relativeSection G U g) =
      (relativeCocycle G).matchingFrame (⟨U, f⟩ : FrameIndex B) le_rfl (chartRatio G U f g) := by
  apply Subtype.ext
  funext i
  change restrictRing _ (restrictRing _ (relativeRatio G i.2 g)) =
    restrictRing _ (restrictRing _ (relativeRatio G i.2 f)) *
      restrictRing inf_le_left (chartRatio G U f g)
  rw [restrictRing_comp, restrictRing_comp]
  have e := relativeRatios_mul G i.2 f g
    (W := standardOpen G U f ⊓ frameOpen G i) inf_le_right inf_le_left
    (inf_le_left.trans (standardOpen_le G U f))
  rw [restrict_relativeRatio_same] at e
  exact e.symm

private theorem relativeSection_frame (U : S.affineOpens) (f : LocalDegreeOne B U) :
    restrictModule (standardOpen_le G U f)
      (relativeSection G U f) = (relativeCocycle G).frame ⟨U, f⟩ := by
  rw [relativeSection_on_chart, chartRatio_self]
  rfl

private theorem restrictModule_refl {Y : Scheme.{u}} {M : Y.Modules} {W : Y.Opens} (s : Γ(M, W)) :
    restrictModule le_rfl s = s := by
  simp [restrictModule]

/-- The glued sheaf together with the sections represented by local homogeneous elements. -/
def framedTwisting : TwistingData G (relativeCocycle G).sheaf where
  sections := relativeSection G
  restrict_sections := relativeSection_restrict G
  isFrame U f := by
    rw [relativeSection_frame]
    exact (relativeCocycle G).isFrame ⟨U, f⟩
  value U f g := by
    rw [relativeSection_on_chart, relativeSection_frame]
    have e := (relativeCocycle G).smul_restrict_frame (⟨U, f⟩ : FrameIndex B) le_rfl
      (chartRatio G U f g)
    rw [restrictModule_refl] at e
    exact e.symm

private theorem lineBundle_of_frames (hB : GeneratedInDegreeOne B) {M : (X B).Modules}
    (d : TwistingData G M) : LineBundleSpecs.IsLineBundle M := by
  intro x
  have hx : x ∈ ⨆ (U : S.affineOpens) (f : LocalDegreeOne B U), standardOpen G U f :=
    (standardCover S B hB G).symm ▸ (show x ∈ (⊤ : (X B).Opens) from trivial)
  obtain ⟨U, hu⟩ := Opens.mem_iSup.mp hx
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hu
  let h := d.isFrame U f
  exact ⟨standardOpen G U f, hf,
    ⟨(asIso (LineBundleSpecs.sectionMap
      (restrictModule (standardOpen_le G U f) (d.sections U f)))).symm⟩⟩

private theorem restrictModule_comp {Y : Scheme.{u}} {M : Y.Modules} {U V W : Y.Opens}
    (e : U ≤ V) (k : V ≤ W) (s : Γ(M, W)) :
    restrictModule e (restrictModule k s) = restrictModule (e.trans k) s := by
  unfold restrictModule
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem restrictModule_smul {Y : Scheme.{u}} {M : Y.Modules} {V W : Y.Opens}
    (h : V ≤ W) (r : Γ(Y, W)) (s : Γ(M, W)) :
    restrictModule h (r • s) = restrictRing h r • restrictModule h s :=
  M.map_smul (homOfLE h) r s

private theorem realizes_relativeRatio {M : (X B).Modules} (d : TwistingData G M)
    {U V : S.affineOpens} (f : LocalDegreeOne B U) (g : LocalDegreeOne B V)
    {W : (X B).Opens} (hf : W ≤ standardOpen G U f) (hg : W ≤ pullbackOpen B V) :
    restrictModule hg (d.sections V g) =
      restrictRing (le_inf hf hg) (relativeRatio G f g) •
        restrictModule (hf.trans (standardOpen_le G U f)) (d.sections U f) := by
  let F : TopCat.Sheaf Ab (X B : TopCat.{u}) := ⟨M.presheaf, M.isSheaf⟩
  have hW := (le_inf hf hg).trans (ratioDomain_le G f)
  refine F.eq_of_locally_eq' (fun K : RatioRefinement U V => W ⊓ pullbackOpen B K.1)
    W (fun _ => homOfLE inf_le_left) (affine_refinement_cover hW) _ _ ?_
  intro K
  change restrictModule inf_le_left (restrictModule hg (d.sections V g)) =
    restrictModule inf_le_left (_ • _)
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp, restrictRing_comp,
    relativeRatio_restrict G f g K _ inf_le_right]
  let hU : K.1 ≤ U := ratioRefinement_le_left K
  let hV : K.1 ≤ V := ratioRefinement_le_right K
  let fK := resDegreeOne B hU f
  let gK := resDegreeOne B hV g
  have hK : W ⊓ pullbackOpen B K.1 ≤ standardOpen G K.1 fK :=
    le_restricted_chart G hU f (inf_le_left.trans hf) inf_le_right
  have eq := congrArg (restrictModule hK) (d.value K.1 fK gK)
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at eq
  have eg := congrArg (restrictModule (W := pullbackOpen B K.1)
    (V := W ⊓ pullbackOpen B K.1) inf_le_right) (d.restrict_sections hV g)
  have ef := congrArg (restrictModule (W := pullbackOpen B K.1)
    (V := W ⊓ pullbackOpen B K.1) inf_le_right) (d.restrict_sections hU f)
  rw [restrictModule_comp] at eg ef
  exact eg.trans (eq.trans (congrArg (_ • ·) ef.symm))

private abbrev frameSection {M : (X B).Modules} (d : TwistingData G M) (i : FrameIndex B)
    {W : (X B).Opens} (h : W ≤ frameOpen G i) : Γ(M, W) :=
  restrictModule (h.trans (standardOpen_le G i.1 i.2)) (d.sections i.1 i.2)

open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def frameAction {M : (X B).Modules} (d : TwistingData G M) (i : FrameIndex B)
    {W : (X B).Opens} (h : W ≤ frameOpen G i) :
    Γ(X B, W) ≃ₗ[Γ(X B, W)] Γ(M, W) := by
  refine LinearEquiv.ofBijective
    { toFun := fun r => r • frameSection G d i h
      map_add' := fun r t => add_smul r t _
      map_smul' := fun r t => mul_smul r t _ } ?_
  have e := (isIso_sectionMap_iff (restrictModule (standardOpen_le G i.1 i.2)
    (d.sections i.1 i.2))).mp (d.isFrame i.1 i.2) W h
  change Function.Bijective
    (fun r : Γ(X B, W) => r • restrictModule h (restrictModule (standardOpen_le G i.1 i.2)
      (d.sections i.1 i.2))) at e
  change Function.Bijective (fun r : Γ(X B, W) => r • frameSection G d i h)
  simpa only [restrictModule_comp] using e

private theorem frameAction_apply {M : (X B).Modules} (d : TwistingData G M) (i : FrameIndex B)
    {W : (X B).Opens} (h : W ≤ frameOpen G i) (r : Γ(X B, W)) :
    frameAction G d i h r = r • frameSection G d i h := rfl

private theorem frameAction_restrict {M : (X B).Modules} (d : TwistingData G M)
    (i : FrameIndex B) {V W : (X B).Opens} (k : V ≤ W) (h : W ≤ frameOpen G i)
    (s : Γ(M, W)) :
    restrictRing k ((frameAction G d i h).symm s) =
      (frameAction G d i (k.trans h)).symm (restrictModule k s) := by
  apply (frameAction G d i (k.trans h)).injective
  rw [LinearEquiv.apply_symm_apply]
  have e := congrArg (restrictModule k) ((frameAction G d i h).apply_symm_apply s)
  rw [frameAction_apply, restrictModule_smul, restrictModule_comp] at e
  exact e

private def coordinatesOf {M : (X B).Modules} (d : TwistingData G M)
    (W : (X B).Opens) (s : Γ(M, W)) : (relativeCocycle G).matching W :=
  ⟨fun i => (frameAction G d i inf_le_right).symm (restrictModule inf_le_left s), by
    intro i j
    let O := (W ⊓ frameOpen G i) ⊓ (W ⊓ frameOpen G j)
    let hi : O ≤ frameOpen G i := inf_le_left.trans inf_le_right
    let hj : O ≤ frameOpen G j := inf_le_right.trans inf_le_right
    change restrictRing inf_le_left ((frameAction G d i inf_le_right).symm
      (restrictModule inf_le_left s)) =
      (relativeCocycle G).coefficientOverlap W i j *
        restrictRing inf_le_right ((frameAction G d j inf_le_right).symm
          (restrictModule inf_le_left s))
    rw [frameAction_restrict, frameAction_restrict, restrictModule_comp, restrictModule_comp]
    apply (frameAction G d i hi).injective
    rw [LinearEquiv.apply_symm_apply, frameAction_apply, mul_smul]
    have e : frameSection G d j hj =
        (relativeCocycle G).coefficientOverlap W i j • frameSection G d i hi := by
      change _ = restrictRing (le_inf hi hj) (transitionCoefficient G i j) • _
      unfold transitionCoefficient
      rw [restrictRing_comp]
      exact realizes_relativeRatio G d i.2 j.2 hi (hj.trans (standardOpen_le G j.1 j.2))
    rw [smul_comm, ← e]
    exact ((frameAction G d j hj).apply_symm_apply _).symm⟩

private theorem coordinatesOf_restrict {M : (X B).Modules} (d : TwistingData G M)
    {V W : (X B).Opens} (h : V ≤ W) (s : Γ(M, W)) :
    (relativeCocycle G).matchingRestrict h (coordinatesOf G d W s) =
      coordinatesOf G d V (restrictModule h s) := by
  apply Subtype.ext
  funext i
  change restrictRing _ ((frameAction G d i inf_le_right).symm (restrictModule inf_le_left s)) =
    (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (restrictModule h s))
  rw [frameAction_restrict, restrictModule_comp, restrictModule_comp]

private def coordinatesMap {M : (X B).Modules} (d : TwistingData G M) :
    M ⟶ (relativeCocycle G).sheaf where
  val := {
      app W := ModuleCat.ofHom
        { toFun := coordinatesOf G d W.unop
          map_add' := by
            intro s t
            apply Subtype.ext
            funext i
            change (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (s + t)) =
              (frameAction G d i inf_le_right).symm (restrictModule inf_le_left s) +
              (frameAction G d i inf_le_right).symm (restrictModule inf_le_left t)
            rw [show restrictModule inf_le_left (s + t) =
              restrictModule (V := W.unop ⊓ frameOpen G i) inf_le_left s +
                restrictModule inf_le_left t from
              (M.presheaf.map (homOfLE inf_le_left).op).hom.map_add s t, map_add]
          map_smul' := by
            intro r s
            apply Subtype.ext
            funext i
            change (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (r • s)) =
              restrictRing inf_le_left r *
              (frameAction G d i inf_le_right).symm (restrictModule inf_le_left s)
            rw [restrictModule_smul, map_smul]
            rfl }
      naturality := by
        intro W V a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact (coordinatesOf_restrict G d a.unop.le s).symm }

private theorem coordinatesMap_section {M : (X B).Modules} (d : TwistingData G M)
    (U : S.affineOpens) (g : LocalDegreeOne B U) :
    (coordinatesMap G d).app (pullbackOpen B U) (d.sections U g) = relativeSection G U g := by
  apply Subtype.ext
  funext i
  change (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (d.sections U g)) =
    restrictRing (le_inf inf_le_right inf_le_left) (relativeRatio G i.2 g)
  apply (frameAction G d i inf_le_right).injective
  rw [LinearEquiv.apply_symm_apply, frameAction_apply]
  exact realizes_relativeRatio G d i.2 g inf_le_right inf_le_left

private theorem coordinatesOf_frameAction {M : (X B).Modules} (d : TwistingData G M)
    (i : FrameIndex B) {W : (X B).Opens} (h : W ≤ frameOpen G i) (r : Γ(X B, W)) :
    coordinatesOf G d W (frameAction G d i h r) =
      (relativeCocycle G).matchingFrame i h r := by
  apply Subtype.ext
  funext j
  change (frameAction G d j inf_le_right).symm (restrictModule inf_le_left
    (frameAction G d i h r)) =
      restrictRing (le_inf inf_le_right (inf_le_left.trans h)) (transitionCoefficient G j i) *
        restrictRing inf_le_left r
  apply (frameAction G d j inf_le_right).injective
  rw [LinearEquiv.apply_symm_apply, frameAction_apply, frameAction_apply, restrictModule_smul,
    restrictModule_comp, mul_smul]
  unfold transitionCoefficient
  rw [restrictRing_comp]
  have e := realizes_relativeRatio G d j.2 i.2
    (W := W ⊓ frameOpen G j) inf_le_right
    (inf_le_left.trans (h.trans (standardOpen_le G i.1 i.2)))
  rw [e]
  exact smul_comm _ _ _

private theorem coordinatesMap_isIso (hB : GeneratedInDegreeOne B)
    {M : (X B).Modules} (d : TwistingData G M) : IsIso (coordinatesMap G d) := by
  apply isIso_of_locally_app
  intro x
  have hx : x ∈ ⨆ (U : S.affineOpens) (f : LocalDegreeOne B U), standardOpen G U f :=
    (standardCover S B hB G).symm ▸ (show x ∈ (⊤ : (X B).Opens) from trivial)
  obtain ⟨U, hU⟩ := Opens.mem_iSup.mp hx
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hU
  refine ⟨standardOpen G U f, hf, fun V h => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e := frameAction G d (⟨U, f⟩ : FrameIndex B) h
  change Function.Bijective (coordinatesOf G d V)
  apply (e.bijective.of_comp_iff _).mp
  change Function.Bijective (fun r => coordinatesOf G d V (frameAction G d ⟨U, f⟩ h r))
  simpa only [coordinatesOf_frameAction] using
    ((relativeCocycle G).matchingFrame_bijective ⟨U, f⟩ h)

private theorem moduleHom_naturality {Y : Scheme.{u}} {M N : Y.Modules}
    (φ : M ⟶ N) {V W : Y.Opens} (e : V ≤ W) (s : Γ(M, W)) :
    restrictModule e (φ.app W s) = φ.app V (restrictModule e s) :=
  (φ.mapPresheaf.naturality_apply (homOfLE e).op s).symm

private theorem hom_ext_on_frames {M N : (X B).Modules} (d : TwistingData G M)
    (hB : GeneratedInDegreeOne B) {φ ψ : M ⟶ N}
    (eq : ∀ (U : S.affineOpens) (f : LocalDegreeOne B U),
      φ.app (pullbackOpen B U) (d.sections U f) = ψ.app (pullbackOpen B U) (d.sections U f)) :
    φ = ψ := by
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro s
  let F : TopCat.Sheaf Ab (X B : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  let V (i : FrameIndex B) := W ⊓ frameOpen G i
  have hc : W ≤ ⨆ i, V i := by
    intro x hx
    have e : x ∈ ⨆ (U : S.affineOpens) (f : LocalDegreeOne B U), standardOpen G U f :=
      (standardCover S B hB G).symm ▸ (show x ∈ (⊤ : (X B).Opens) from trivial)
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp e
    obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hU
    exact Opens.mem_iSup.mpr ⟨⟨U, f⟩, hx, hf⟩
  refine F.eq_of_locally_eq' V W (fun _ => homOfLE inf_le_left) hc _ _ ?_
  intro i
  change restrictModule inf_le_left (φ.app W s) = restrictModule inf_le_left (ψ.app W s)
  rw [moduleHom_naturality, moduleHom_naturality]
  obtain ⟨r, hr⟩ := (frameAction G d i (W := V i) inf_le_right).surjective
    (restrictModule inf_le_left s)
  rw [← hr, frameAction_apply, φ.app_smul, ψ.app_smul]
  apply congrArg (r • ·)
  exact (moduleHom_naturality φ _ _).symm.trans
    ((congrArg (restrictModule _) (eq i.1 i.2)).trans (moduleHom_naturality ψ _ _))

theorem uniqueTwisting :
    Specs.SchemeFoundations.ProjTwistingLine.UniquenessStatement.{u} := by
  intro S B hB G M N d e
  let hd := coordinatesMap_isIso G hB d
  let he := coordinatesMap_isIso G hB e
  let i := asIso (coordinatesMap G d) ≪≫ (asIso (coordinatesMap G e)).symm
  have hi (U : S.affineOpens) (g : LocalDegreeOne B U) :
      i.hom.app (pullbackOpen B U) (d.sections U g) = e.sections U g := by
    let O := pullbackOpen B U
    change (coordinatesMap G d ≫ inv (coordinatesMap G e)).app O (d.sections U g) = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, coordinatesMap_section,
      ← coordinatesMap_section G e]
    rw [Scheme.Modules.inv_app]
    have e' := (asIso ((coordinatesMap G e).app O)).hom_inv_id
    exact congrArg (fun k : Γ(N, O) ⟶ Γ(N, O) => k (e.sections U g)) e'
  refine ⟨i, hi, fun j hj => Iso.ext ?_⟩
  exact hom_ext_on_frames G d hB (fun U f => (hj U f).trans (hi U f).symm)

/-- A family of images for the generating sections in a target module. -/
private structure FrameImages (P : (X B).Modules) where
  image (U : S.affineOpens) (g : LocalDegreeOne B U) : Γ(P, pullbackOpen B U)
  value {U V : S.affineOpens} (f : LocalDegreeOne B U) (g : LocalDegreeOne B V)
    {W : (X B).Opens} (hf : W ≤ standardOpen G U f) (hg : W ≤ pullbackOpen B V) :
    restrictModule hg (image V g) =
      restrictRing (le_inf hf hg) (relativeRatio G f g) •
        restrictModule (hf.trans (standardOpen_le G U f)) (image U f)

private theorem frame_cover (hB : GeneratedInDegreeOne B) (W : (X B).Opens) :
    W ≤ ⨆ i : FrameIndex B, W ⊓ frameOpen G i := by
  intro x hx
  have e : x ∈ ⨆ (U : S.affineOpens) (f : LocalDegreeOne B U), standardOpen G U f :=
    (standardCover S B hB G).symm ▸ (show x ∈ (⊤ : (X B).Opens) from trivial)
  obtain ⟨U, hU⟩ := Opens.mem_iSup.mp e
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hU
  exact Opens.mem_iSup.mpr ⟨⟨U, f⟩, hx, hf⟩

private theorem frameImages_gluing (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} (F : FrameImages G P) {M : (X B).Modules} (d : TwistingData G M)
    (W : (X B).Opens) (s : Γ(M, W)) :
    ∃! t : Γ(P, W), ∀ i : FrameIndex B,
      restrictModule (V := W ⊓ frameOpen G i) inf_le_left t =
        (coordinatesOf G d W s).val i • restrictModule
          (inf_le_right.trans (standardOpen_le G i.1 i.2)) (F.image i.1 i.2) := by
  let Q : TopCat.Sheaf Ab (X B : TopCat.{u}) := ⟨P.presheaf, P.isSheaf⟩
  let V (i : FrameIndex B) := W ⊓ frameOpen G i
  refine Q.existsUnique_gluing' V W (fun _ => homOfLE inf_le_left) (frame_cover G hB W) _ ?_
  intro i j
  let O := V i ⊓ V j
  have hi : O ≤ frameOpen G i := inf_le_left.trans inf_le_right
  have hj : O ≤ frameOpen G j := inf_le_right.trans inf_le_right
  let u := coordinatesOf G d W s
  change restrictModule (V := O) inf_le_left (u.val i • restrictModule _ (F.image i.1 i.2)) =
    restrictModule inf_le_right (u.val j • restrictModule _ (F.image j.1 j.2))
  rw [restrictModule_smul, restrictModule_smul, restrictModule_comp, restrictModule_comp,
    F.value i.2 j.2 hi (hj.trans (standardOpen_le G j.1 j.2))]
  have e := u.property i j
  change restrictRing (V := O) inf_le_left (u.val i) =
    restrictRing (le_inf hi hj) (transitionCoefficient G i j) * restrictRing inf_le_right (u.val j) at e
  unfold transitionCoefficient at e
  rw [restrictRing_comp] at e
  rw [e, mul_smul, smul_comm (restrictRing (le_inf hi (hj.trans (standardOpen_le G j.1 j.2)))
    (relativeRatio G i.2 j.2))]

private def gluedImage (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} (F : FrameImages G P) {M : (X B).Modules} (d : TwistingData G M)
    (W : (X B).Opens) (s : Γ(M, W)) : Γ(P, W) :=
  Classical.choose (frameImages_gluing G hB F d W s).exists

private theorem gluedImage_spec (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} (F : FrameImages G P) {M : (X B).Modules} (d : TwistingData G M)
    (W : (X B).Opens) (s : Γ(M, W)) (i : FrameIndex B) :
    restrictModule (V := W ⊓ frameOpen G i) inf_le_left (gluedImage G hB F d W s) =
      (coordinatesOf G d W s).val i • restrictModule
        (inf_le_right.trans (standardOpen_le G i.1 i.2)) (F.image i.1 i.2) :=
  Classical.choose_spec (frameImages_gluing G hB F d W s).exists i

private theorem gluedImage_ext (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} {W : (X B).Opens} {s t : Γ(P, W)}
    (h : ∀ i : FrameIndex B, restrictModule (V := W ⊓ frameOpen G i) inf_le_left s =
      restrictModule inf_le_left t) : s = t := by
  let F : TopCat.Sheaf Ab (X B : TopCat.{u}) := ⟨P.presheaf, P.isSheaf⟩
  exact F.eq_of_locally_eq' _ W (fun i => homOfLE inf_le_left) (frame_cover G hB W) s t h

private theorem restrictModule_add {Y : Scheme.{u}} {M : Y.Modules} {V W : Y.Opens}
    (h : V ≤ W) (s t : Γ(M, W)) :
    restrictModule h (s + t) = restrictModule h s + restrictModule h t :=
  (M.presheaf.map (homOfLE h).op).hom.map_add _ _

private def homOfFrameImages (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} (F : FrameImages G P) {M : (X B).Modules} (d : TwistingData G M) :
    M ⟶ P where
  val := {
    app W := ModuleCat.ofHom {
      toFun := gluedImage G hB F d W.unop
      map_add' := by
        intro s t
        apply gluedImage_ext G hB
        intro i
        rw [restrictModule_add, gluedImage_spec, gluedImage_spec, gluedImage_spec]
        change (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (s + t)) • _ =
          (frameAction G d i inf_le_right).symm (restrictModule inf_le_left s) • _ +
          (frameAction G d i inf_le_right).symm (restrictModule inf_le_left t) • _
        rw [restrictModule_add, map_add, add_smul]
      map_smul' := by
        intro r s
        apply gluedImage_ext G hB
        intro i
        let r' : Γ(X B, W.unop) := r
        change restrictModule inf_le_left (gluedImage G hB F d W.unop (r' • s)) =
          restrictModule inf_le_left (r' • gluedImage G hB F d W.unop s)
        rw [restrictModule_smul, gluedImage_spec, gluedImage_spec]
        change (frameAction G d i inf_le_right).symm (restrictModule inf_le_left (r' • s)) • _ =
          restrictRing inf_le_left r' • ((frameAction G d i inf_le_right).symm
            (restrictModule inf_le_left s) • _)
        rw [restrictModule_smul, map_smul, smul_assoc] }
    naturality := by
      intro W V a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change gluedImage G hB F d V.unop (restrictModule a.unop.le s) =
        restrictModule a.unop.le (gluedImage G hB F d W.unop s)
      apply gluedImage_ext G hB
      intro i
      rw [gluedImage_spec, restrictModule_comp,
        ← restrictModule_comp (inf_le_inf_right (frameOpen G i) a.unop.le)
          (inf_le_left : W.unop ⊓ frameOpen G i ≤ W.unop),
        gluedImage_spec, restrictModule_smul, restrictModule_comp]
      exact congrArg (fun t : (relativeCocycle G).matching V.unop => t.val i • _)
        (coordinatesOf_restrict G d a.unop.le s).symm }

private theorem homOfFrameImages_section (hB : GeneratedInDegreeOne B)
    {P : (X B).Modules} (F : FrameImages G P) {M : (X B).Modules} (d : TwistingData G M)
    (U : S.affineOpens) (g : LocalDegreeOne B U) :
    (homOfFrameImages G hB F d).app (pullbackOpen B U) (d.sections U g) = F.image U g := by
  apply gluedImage_ext G hB
  intro i
  change restrictModule inf_le_left (gluedImage G hB F d _ (d.sections U g)) =
    restrictModule inf_le_left (F.image U g)
  rw [gluedImage_spec]
  have e := congrArg (fun t : (relativeCocycle G).matching (pullbackOpen B U) => t.val i)
    (coordinatesMap_section G d U g)
  change (coordinatesOf G d (pullbackOpen B U) (d.sections U g)).val i =
    restrictRing (le_inf inf_le_right inf_le_left) (relativeRatio G i.2 g) at e
  rw [e]
  exact (F.value i.2 g inf_le_right inf_le_left).symm

private theorem exists_gluingModel :
    ∃ G : Gluing B (relativeProj S B), gluingModel B = some G := by
  classical
  let e := RelativeProj.gluing S B
  exact ⟨Classical.choice e, by simp only [gluingModel, dite_eq_left e]⟩

theorem construction : ConstructionStatement.{u} := by
  intro S B hB
  obtain ⟨G, hG'⟩ := exists_gluingModel (B := B)
  have hex : ∃ M : (X B).Modules, ∃ H : Gluing B (relativeProj S B),
      gluingModel B = some H ∧ Nonempty (TwistingData H M) :=
    ⟨(relativeCocycle G).sheaf, G, hG', ⟨framedTwisting G⟩⟩
  obtain ⟨H, hH, ⟨d⟩⟩ := Classical.epsilon_spec hex
  exact ⟨lineBundle_of_frames H hB d, H, hH, ⟨d⟩⟩

end RelativeTwist

section FramePullback

open LineBundles (pullbackSection pullbackUnitIso)
open private sectionMap_app restrictPullbackSection_hom pullbackSection_comp
  pullbackSection_comp_hom pullbackSection_map pullbackUnitIso_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem pullback_of_frame_to_unit {Y Z : Scheme.{u}} {M : Z.Modules}
    {U : Z.Opens} (s : Γ(M, U)) (hs : IsIso (LineBundleSpecs.sectionMap s))
    (q : Y ⟶ U.toScheme) :
    ∃ e : (Scheme.Modules.pullback (q ≫ U.ι)).obj M ≅ LineBundleSpecs.unit Y,
      e.hom.app ((q ≫ U.ι) ⁻¹ᵁ U) (pullbackSection (q ≫ U.ι) s) =
        (1 : Γ(Y, (q ≫ U.ι) ⁻¹ᵁ U)) := by
  let i := U.ι
  let Q := i ⁻¹ᵁ U
  let k := LineBundleSpecs.sectionMap s
  let hk : IsIso k := hs
  let α := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  let l := (asIso k) ≪≫ α
  have hK : k.app Q (1 : Γ(U.toScheme, Q)) =
      (show Γ(M.restrict i, Q) from restrictModule (M := M) (i.image_preimage_le U) s) := by
    have eq := sectionMap_app s Q (1 : Γ(U.toScheme, Q))
    change (M.restrictAppIso i Q).hom (k.app Q (1 : Γ(U.toScheme, Q))) =
      (i.appIso Q).inv 1 • restrictModule (M := M) (i.image_preimage_le U) s at eq
    rw [(i.appIso Q).inv.hom.map_one, one_smul] at eq
    exact eq
  have hl : l.hom.app Q (1 : Γ(U.toScheme, Q)) = pullbackSection i s := by
    change α.hom.app Q (k.app Q (1 : Γ(U.toScheme, Q))) = _
    rw [hK]
    exact restrictPullbackSection_hom i M U s
  let β := (Scheme.Modules.pullback q).mapIso l
  let e := (Scheme.Modules.pullbackComp q i).symm.app M ≪≫ β.symm ≪≫ pullbackUnitIso q
  refine ⟨e, ?_⟩
  change (pullbackUnitIso q).hom.app (q ⁻¹ᵁ Q) (β.inv.app (q ⁻¹ᵁ Q)
    (((Scheme.Modules.pullbackComp q i).inv.app M).app ((q ≫ i) ⁻¹ᵁ U)
      (pullbackSection (q ≫ i) s))) = _
  rw [pullbackSection_comp, ← hl, ← pullbackSection_map]
  change (pullbackUnitIso q).hom.app (q ⁻¹ᵁ Q)
    (β.inv.app (q ⁻¹ᵁ Q) (β.hom.app (q ⁻¹ᵁ Q) (pullbackSection q (1 : Γ(U.toScheme, Q))))) = _
  let u := pullbackSection (M := LineBundleSpecs.unit U.toScheme) q (1 : Γ(U.toScheme, Q))
  have eq : β.inv.app (q ⁻¹ᵁ Q) (β.hom.app (q ⁻¹ᵁ Q) u) = u :=
    congrArg (fun m : _ ⟶ _ => Scheme.Modules.Hom.app m (q ⁻¹ᵁ Q) u) β.hom_inv_id
  erw [eq, pullbackUnitIso_section]
  exact (q.app Q).hom.map_one

private theorem pullback_frame_bijective {Y Z : Scheme.{u}} (p : Y ⟶ Z) {M : Z.Modules}
    {U : Z.Opens} (s : Γ(M, U)) (hs : IsIso (LineBundleSpecs.sectionMap s))
    {W : Y.Opens} (h : W ≤ p ⁻¹ᵁ U) :
    Function.Bijective (fun r : Γ(Y, W) => r • restrictModule h (pullbackSection p s)) := by
  let j := W.ι
  let q := p.resLE U W h
  let K := j ⁻¹ᵁ (p ⁻¹ᵁ U)
  have eComp : j ≫ p = q ≫ U.ι := (Scheme.Hom.resLE_comp_ι p h).symm
  let FrameToUnit (r : W.toScheme ⟶ Z) : Prop :=
    ∃ e : (Scheme.Modules.pullback r).obj M ≅ LineBundleSpecs.unit W.toScheme,
      e.hom.app (r ⁻¹ᵁ U) (pullbackSection r s) = (1 : Γ(W.toScheme, r ⁻¹ᵁ U))
  have hq : FrameToUnit (q ≫ U.ι) := pullback_of_frame_to_unit s hs q
  have hex : FrameToUnit (j ≫ p) := eComp.symm ▸ hq
  obtain ⟨e, he⟩ := hex
  let P := (Scheme.Modules.pullback p).obj M
  let A := (Scheme.Modules.restrictFunctorIsoPullback j).app P
  let B' := (Scheme.Modules.pullbackComp j p).app M
  let E := A ≪≫ B' ≪≫ e
  let t : Γ(P.restrict j, K) := restrictModule (M := P) (j.image_preimage_le (p ⁻¹ᵁ U))
    (pullbackSection p s)
  have ha : A.hom.app K t = pullbackSection j (pullbackSection p s) :=
    restrictPullbackSection_hom j P (p ⁻¹ᵁ U) (pullbackSection p s)
  have hb' : B'.hom.app K (pullbackSection j (pullbackSection p s)) =
      pullbackSection (j ≫ p) s := pullbackSection_comp_hom j p U s
  have hE : E.hom.app K t = (1 : Γ(W.toScheme, K)) := calc
    _ = e.hom.app K (B'.hom.app K (A.hom.app K t)) := rfl
    _ = e.hom.app K (B'.hom.app K (pullbackSection j (pullbackSection p s))) :=
      congrArg (fun q : Γ((Scheme.Modules.pullback j).obj P, K) =>
        e.hom.app K (B'.hom.app K q)) ha
    _ = e.hom.app K (pullbackSection (j ≫ p) s) := congrArg (e.hom.app K) hb'
    _ = _ := he
  have hb : Function.Bijective (fun r : Γ(Y, j ''ᵁ K) =>
      r • restrictModule (M := P) (j.image_preimage_le (p ⁻¹ᵁ U)) (pullbackSection p s)) := by
    let i := P.restrictAppIso j K
    have ht : Function.Bijective (fun r : Γ(W.toScheme, K) => r • t) := by
      apply ((ConcreteCategory.bijective_of_isIso (E.hom.app K)).of_comp_iff' _).mp
      have eq (r : Γ(W.toScheme, K)) : E.hom.app K (r • t) = r := by
        rw [E.hom.app_smul, hE]
        exact mul_one r
      change Function.Bijective (fun r : Γ(W.toScheme, K) => E.hom.app K (r • t))
      rw [show (fun r : Γ(W.toScheme, K) => E.hom.app K (r • t)) = id from funext eq]
      exact Function.bijective_id
    have eq (r : Γ(Y, j ''ᵁ K)) :
        i.hom ((j.appIso K).hom r • t) =
          r • restrictModule (M := P) (j.image_preimage_le (p ⁻¹ᵁ U)) (pullbackSection p s) := by
      rw [Scheme.Modules.smul_restrictAppIso_hom_apply, CommRingCat.inv_hom_apply]
      rfl
    have h₀ := (ConcreteCategory.bijective_of_isIso i.hom).comp
      (ht.comp (ConcreteCategory.bijective_of_isIso (j.appIso K).hom))
    rw [← show (fun r : Γ(Y, j ''ᵁ K) => i.hom ((j.appIso K).hom r • t)) =
      _ from funext eq]
    exact h₀
  have hW : j ''ᵁ K = W := by
    change j ''ᵁ j ⁻¹ᵁ (p ⁻¹ᵁ U) = W
    rw [j.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_left.mpr h]
  have transport {V V' : Y.Opens} (e : V = V') (k : V ≤ p ⁻¹ᵁ U) (k' : V' ≤ p ⁻¹ᵁ U) :
      Function.Bijective (fun r : Γ(Y, V) => r • restrictModule k (pullbackSection p s)) →
        Function.Bijective (fun r : Γ(Y, V') => r • restrictModule k' (pullbackSection p s)) := by
    subst V'
    exact id
  exact transport hW (j.image_preimage_le _) h hb

end FramePullback

section ChangeOfBase

open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {S T : Scheme.{u}} {f : T ⟶ S} {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
  (a : SectionMap f B C) (G : Gluing B (relativeProj S B))
  (H : Gluing C (relativeProj T C)) {p : X C ⟶ X B}

private def onPairDegreeOne {U : S.affineOpens} {V : T.affineOpens}
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (s : LocalDegreeOne B U) : LocalDegreeOne C V :=
  ⟨a.onPair h s, (a.onPair h).map_mem s.property⟩

private theorem standardOpen_baseChange (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p)
    (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : LocalDegreeOne B U) :
    standardOpen H V (onPairDegreeOne a h s) =
      pullbackOpen C V ⊓ p ⁻¹ᵁ standardOpen G U s := by
  obtain ⟨k, hk⟩ := comparison U V h
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨standardOpen_le H V _ ⟨y, hy, rfl⟩, ⟨Proj.map (a.onPair h) k y, hy, ?_⟩⟩
    exact (congrArg (fun j : C.chart V ⟶ X B => j y) hk).symm
  · rintro ⟨hx, ⟨y, hy, ey⟩⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (H.isPullback V) ⟨_, hx⟩ x rfl
    refine ⟨z, ?_, hz⟩
    have e := congrArg (fun j : C.chart V ⟶ X B => j z) hk
    have ez : Proj.map (a.onPair h) k z = y :=
      (Scheme.Hom.injective (G.ι.app U)) (e.symm.trans ((congrArg p hz).trans ey.symm))
    change Proj.map (a.onPair h) k z ∈ Proj.basicOpen (B.grading U.1) (s : B.ring U.1)
    exact ez.symm ▸ hy

private theorem chartRatio_baseChange (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p)
    (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (s t : LocalDegreeOne B U)
    (e : standardOpen H V (onPairDegreeOne a h s) ≤ p ⁻¹ᵁ standardOpen G U s) :
    p.appLE (standardOpen G U s) (standardOpen H V (onPairDegreeOne a h s)) e
        (chartRatio G U s t) =
      chartRatio H V (onPairDegreeOne a h s) (onPairDegreeOne a h t) := by
  obtain ⟨k, hk⟩ := comparison U V h
  let m := Proj.map (a.onPair h) k
  let F := Proj.basicOpen (B.grading U.1) (s : B.ring U.1)
  let F' := Proj.basicOpen (C.grading V.1) (onPairDegreeOne a h s : C.ring V.1)
  let j : B.chart U ⟶ X B := G.ι.app U
  let j' : C.chart V ⟶ X C := H.ι.app V
  let hj : IsOpenImmersion j := chartOpenImmersion G U
  let hj' : IsOpenImmersion j' := chartOpenImmersion H V
  have hm : F' ≤ m ⁻¹ᵁ F := (Proj.map_preimage_basicOpen (a.onPair h) k _).ge
  have eq : (j.appIso F).hom ≫ m.appLE F F' hm =
      p.appLE (j ''ᵁ F) (j' ''ᵁ F') e ≫ (j'.appIso F').hom := by
    erw [j.appIso_hom', j'.appIso_hom', Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_same hk.symm _ _ _ _
  apply (ConcreteCategory.bijective_of_isIso (j'.appIso F').hom).1
  have e' := congrArg (fun l : Γ(X B, standardOpen G U s) ⟶ Γ(C.chart V, F') =>
    l (chartRatio G U s t)) eq
  change m.appLE F F' hm ((j.appIso F).hom (chartRatio G U s t)) =
    (j'.appIso F').hom (p.appLE (standardOpen G U s)
      (standardOpen H V (onPairDegreeOne a h s)) e (chartRatio G U s t)) at e'
  rw [← e']
  have h₁ : (j.appIso F).hom (chartRatio G U s t) =
      Proj.awayToSection (B.grading U.1) (s : B.ring U.1)
        (ratio (B.grading U.1) s.property t.property) :=
    CommRingCat.hom_inv_apply (j.appIso F) _
  have h₂ : (j'.appIso F').hom (chartRatio H V (onPairDegreeOne a h s) (onPairDegreeOne a h t)) =
      Proj.awayToSection (C.grading V.1) (onPairDegreeOne a h s : C.ring V.1)
        (ratio (C.grading V.1) (onPairDegreeOne a h s).property (onPairDegreeOne a h t).property) :=
    CommRingCat.hom_inv_apply (j'.appIso F') _
  rw [h₁, h₂]
  exact appLE_ratio (a.onPair h) k s.property t.property

private theorem imageDegreeOneCover (hB : GeneratedInDegreeOne B)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p) :
    (⨆ (U : S.affineOpens) (V : T.affineOpens)
      (h : V.1 ≤ f ⁻¹ᵁ U.1) (s : LocalDegreeOne B U),
      standardOpen H V (onPairDegreeOne a h s)) = ⊤ := by
  apply top_unique
  intro x _
  have hx : p x ∈ ⨆ (U : S.affineOpens) (s : LocalDegreeOne B U), standardOpen G U s :=
    (standardCover S B hB G).symm ▸ (show p x ∈ (⊤ : (X B).Opens) from trivial)
  obtain ⟨U, hx⟩ := Opens.mem_iSup.mp hx
  obtain ⟨s, hs⟩ := Opens.mem_iSup.mp hx
  have e := congrArg (fun j : X C ⟶ S => j x) hp
  have hxU : (relativeProj S B).hom (p x) ∈ U.1 := standardOpen_le G U s hs
  change (relativeProj S B).hom (p x) = f ((relativeProj T C).hom x) at e
  have hx' : (relativeProj T C).hom x ∈ f ⁻¹ᵁ U.1 := by
    change f ((relativeProj T C).hom x) ∈ U.1
    exact e ▸ hxU
  obtain ⟨O, hO, hxO, h⟩ := exists_isAffineOpen_mem_and_subset hx'
  let V : T.affineOpens := ⟨O, hO⟩
  have hxV : x ∈ standardOpen H V (onPairDegreeOne a h s) := by
    rw [standardOpen_baseChange a G H comparison]
    exact ⟨hxO, hs⟩
  exact Opens.mem_iSup.mpr ⟨U, Opens.mem_iSup.mpr ⟨V, Opens.mem_iSup.mpr
    ⟨h, Opens.mem_iSup.mpr ⟨s, hxV⟩⟩⟩⟩

private theorem onPairDegreeOne_restrict {U : S.affineOpens} {V W : T.affineOpens}
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (k : W ≤ V) (s : LocalDegreeOne B U) :
    resDegreeOne C k (onPairDegreeOne a h s) = onPairDegreeOne a ((show W.1 ≤ V.1 from k).trans h) s := by
  apply Subtype.ext
  change C.sections.map (homOfLE (show W.1 ≤ V.1 from k)).op
    (C.sections.map (homOfLE h).op (a.app U.1 s)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem onPairDegreeOne_restrict_base {U U' : S.affineOpens} {V : T.affineOpens}
    (h : V.1 ≤ f ⁻¹ᵁ U'.1) (k : U' ≤ U) (s : LocalDegreeOne B U) :
    onPairDegreeOne a (h.trans (f.preimage_mono k)) s =
      onPairDegreeOne a h (resDegreeOne B k s) := by
  apply Subtype.ext
  have e := congrArg (fun m : B.grading U.1 →+*ᵍ C.grading (f ⁻¹ᵁ U'.1) => m s)
    (a.naturality k)
  change (C.res (f.preimage_mono k)) (a.app U.1 s) = a.app U'.1 (B.res k s) at e
  have eq' := congrArg (C.res h) e
  change C.sections.map (homOfLE h).op
    (C.sections.map (homOfLE (f.preimage_mono k)).op (a.app U.1 s)) = _ at eq'
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at eq'
  exact eq'

private abbrev pullbackDegreeOpen (U : S.affineOpens) : (X C).Opens :=
  (relativeProj T C).hom ⁻¹ᵁ(f ⁻¹ᵁ U.1)

private theorem targetSection_gluing {N : (X C).Modules} (d : TwistingData H N)
    (U : S.affineOpens) (s : LocalDegreeOne B U) :
    ∃! t : Γ(N, pullbackDegreeOpen (C := C) (f := f) U),
      ∀ V : AffineRefinement (f ⁻¹ᵁ U.1),
        restrictModule ((relativeProj T C).hom.preimage_mono V.2) t =
          d.sections V.1 (onPairDegreeOne a V.2 s) := by
  let F : TopCat.Sheaf Ab (X C : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  let O (V : AffineRefinement (f ⁻¹ᵁ U.1)) := pullbackOpen C V.1
  have hcover : pullbackDegreeOpen (C := C) (f := f) U ≤ ⨆ V, O V := by
    intro x hx
    have hx' : (relativeProj T C).hom x ∈ f ⁻¹ᵁ U.1 := hx
    obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_mem_and_subset hx'
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, h⟩, hxV⟩
  refine F.existsUnique_gluing' O _ (fun i => homOfLE ((relativeProj T C).hom.preimage_mono i.2))
    hcover (fun i => d.sections i.1 (onPairDegreeOne a i.2 s)) ?_
  intro V W
  let A := O V ⊓ O W
  have hA : A ≤ (relativeProj T C).hom ⁻¹ᵁ (V.1.1 ⊓ W.1.1) :=
    fun _ x => ⟨x.1, x.2⟩
  let P (K : AffineRefinement (V.1.1 ⊓ W.1.1)) := pullbackOpen C K.1
  have hcover' : A ≤ ⨆ K, P K := (affine_refinement_cover hA).trans
    (iSup_mono fun _ => inf_le_right)
  have hincl (K : AffineRefinement (V.1.1 ⊓ W.1.1)) : P K ≤ A :=
    le_inf ((relativeProj T C).hom.preimage_mono (K.2.trans inf_le_left))
      ((relativeProj T C).hom.preimage_mono (K.2.trans inf_le_right))
  apply F.eq_of_locally_eq' P A (fun i => homOfLE (hincl i)) hcover'
  intro K
  change restrictModule (hincl K) (restrictModule inf_le_left
      (d.sections V.1 (onPairDegreeOne a V.2 s))) =
    restrictModule (hincl K) (restrictModule inf_le_right
      (d.sections W.1 (onPairDegreeOne a W.2 s)))
  rw [restrictModule_comp, restrictModule_comp]
  have eV := d.restrict_sections (K.2.trans inf_le_left) (onPairDegreeOne a V.2 s)
  have eW := d.restrict_sections (K.2.trans inf_le_right) (onPairDegreeOne a W.2 s)
  rw [onPairDegreeOne_restrict] at eV eW
  exact eV.trans eW.symm

/-- The section induced by a source degree-one element on the inverse image of its
base affine open. Its local values are the graded scalar-extension images. -/
private def targetSection {N : (X C).Modules} (d : TwistingData H N)
    (U : S.affineOpens) (s : LocalDegreeOne B U) : Γ(N, pullbackDegreeOpen (C := C) (f := f) U) :=
  Classical.choose (targetSection_gluing a H d U s).exists

private theorem targetSection_onPair {N : (X C).Modules} (d : TwistingData H N)
    (U : S.affineOpens) (s : LocalDegreeOne B U) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    restrictModule ((relativeProj T C).hom.preimage_mono h) (targetSection a H d U s) =
      d.sections V (onPairDegreeOne a h s) :=
  Classical.choose_spec (targetSection_gluing a H d U s).exists ⟨V, h⟩

private theorem preimage_pullbackOpen
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f) (U : S.affineOpens) :
    p ⁻¹ᵁ pullbackOpen B U = pullbackDegreeOpen (C := C) (f := f) U := by
  have e := congrArg (fun q : X C ⟶ S => q ⁻¹ᵁ U.1) hp
  simpa only [Scheme.Hom.comp_preimage] using e

private theorem restrict_appLE {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    {U : Z.Opens} {V W : Y.Opens} (e : V ≤ p ⁻¹ᵁ U) (h : W ≤ V) (r : Γ(Z, U)) :
    restrictRing h (p.appLE U V e r) = p.appLE U W (h.trans e) r :=
  congrArg (fun m : Γ(Z, U) ⟶ Γ(Y, W) => m r) (p.appLE_map e (homOfLE h).op)

private theorem appLE_restrict {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    {U V : Z.Opens} {W : Y.Opens} (e : V ≤ U) (h : W ≤ p ⁻¹ᵁ V) (r : Γ(Z, U)) :
    p.appLE V W h (restrictRing e r) = p.appLE U W (h.trans (p.preimage_mono e)) r :=
  congrArg (fun m : Γ(Z, U) ⟶ Γ(Y, W) => m r) (p.map_appLE h (homOfLE e).op)

private abbrev ComparisonRefinement (U V : S.affineOpens) :=
  Σ K : RatioRefinement U V, AffineRefinement (f ⁻¹ᵁ K.1.1)

private theorem comparison_refinement_cover {U V : S.affineOpens} {W : (X C).Opens}
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (hU : W ≤ p ⁻¹ᵁ pullbackOpen B U) (hV : W ≤ p ⁻¹ᵁ pullbackOpen B V) :
    W ≤ ⨆ i : ComparisonRefinement (f := f) U V, W ⊓ pullbackOpen C i.2.1 := by
  intro x hx
  have hxUV : (relativeProj S B).hom (p x) ∈ U.1 ⊓ V.1 := ⟨hU hx, hV hx⟩
  obtain ⟨O, hO, hxO, hO'⟩ := exists_isAffineOpen_mem_and_subset hxUV
  let K : RatioRefinement U V := ⟨⟨O, hO⟩, hO'⟩
  have hxK : (relativeProj T C).hom x ∈ f ⁻¹ᵁ K.1.1 := by
    change x ∈ pullbackDegreeOpen (C := C) (f := f) K.1
    rw [← preimage_pullbackOpen hp K.1]
    exact hxO
  obtain ⟨L, hL, hxL, hL'⟩ := exists_isAffineOpen_mem_and_subset hxK
  exact Opens.mem_iSup.mpr ⟨⟨K, ⟨⟨L, hL⟩, hL'⟩⟩, hx, hxL⟩

private theorem targetSection_ratio {N : (X C).Modules} (d : TwistingData H N)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p)
    {U V : S.affineOpens} (s : LocalDegreeOne B U) (t : LocalDegreeOne B V)
    {W : (X C).Opens} (hs : W ≤ p ⁻¹ᵁ standardOpen G U s)
    (ht : W ≤ p ⁻¹ᵁ pullbackOpen B V)
    (hs' : W ≤ pullbackDegreeOpen (C := C) (f := f) U)
    (ht' : W ≤ pullbackDegreeOpen (C := C) (f := f) V)
    (e : W ≤ p ⁻¹ᵁ RatioDomain G U V s) :
    restrictModule ht' (targetSection a H d V t) =
      p.appLE (RatioDomain G U V s) W e (relativeRatio G s t) •
        restrictModule hs' (targetSection a H d U s) := by
  let F : TopCat.Sheaf Ab (X C : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  refine F.eq_of_locally_eq'
    (fun i : ComparisonRefinement (f := f) U V => W ⊓ pullbackOpen C i.2.1)
    W (fun _ => homOfLE inf_le_left)
    (comparison_refinement_cover hp (hs.trans (p.preimage_mono (standardOpen_le G U s))) ht) _ _ ?_
  intro i
  let K := i.1.1
  let L := i.2.1
  let hK : L.1 ≤ f ⁻¹ᵁ K.1 := i.2.2
  let hKU : K ≤ U := ratioRefinement_le_left i.1
  let hKV : K ≤ V := ratioRefinement_le_right i.1
  let sK := resDegreeOne B hKU s
  let tK := resDegreeOne B hKV t
  let sL := onPairDegreeOne a hK sK
  let tL := onPairDegreeOne a hK tK
  let P := W ⊓ pullbackOpen C L
  let Z := RatioDomain G U V s ⊓ pullbackOpen B K
  have hZU : Z ≤ RatioDomain G U V s := inf_le_left
  have hZF : Z ≤ standardOpen G K sK :=
    le_restricted_chart G hKU s (inf_le_left.trans inf_le_left) inf_le_right
  have hPK : P ≤ p ⁻¹ᵁ pullbackOpen B K := by
    rw [preimage_pullbackOpen hp K]
    exact inf_le_right.trans ((relativeProj T C).hom.preimage_mono hK)
  have hPZ : P ≤ p ⁻¹ᵁ Z := fun _ hx => ⟨e hx.1, hPK hx⟩
  have hPF : P ≤ p ⁻¹ᵁ standardOpen G K sK := hPZ.trans (p.preimage_mono hZF)
  have hPL : P ≤ standardOpen H L sL := by
    rw [standardOpen_baseChange a G H comparison]
    exact fun _ hx => ⟨hx.2, hPF hx⟩
  have hLs : standardOpen H L sL ≤ p ⁻¹ᵁ standardOpen G K sK := by
    rw [standardOpen_baseChange a G H comparison]
    exact inf_le_right
  have hRatio :
      p.appLE (RatioDomain G U V s) P (inf_le_left.trans e) (relativeRatio G s t) =
        restrictRing hPL (chartRatio H L sL tL) := calc
    _ = p.appLE Z P hPZ (restrictRing hZU (relativeRatio G s t)) :=
      (appLE_restrict p hZU hPZ _).symm
    _ = p.appLE Z P hPZ (restrictRing hZF (chartRatio G K sK tK)) :=
      congrArg (p.appLE Z P hPZ) (relativeRatio_restrict G s t i.1 hZU inf_le_right)
    _ = p.appLE (standardOpen G K sK) P hPF (chartRatio G K sK tK) :=
      appLE_restrict p hZF hPZ _
    _ = restrictRing hPL (p.appLE (standardOpen G K sK) (standardOpen H L sL)
        hLs (chartRatio G K sK tK)) :=
      (restrict_appLE p hLs hPL _).symm
    _ = restrictRing hPL (chartRatio H L sL tL) :=
      congrArg (restrictRing hPL) (chartRatio_baseChange a G H comparison K L hK sK tK hLs)
  have hsL : restrictModule (inf_le_left.trans hs') (targetSection a H d U s) =
      restrictModule (V := P) inf_le_right (d.sections L sL) := by
    have eq := targetSection_onPair a H d U s L (hK.trans (f.preimage_mono hKU))
    rw [onPairDegreeOne_restrict_base a hK hKU s] at eq
    exact (restrictModule_comp inf_le_right _ _).symm.trans (congrArg (restrictModule inf_le_right) eq)
  have htL : restrictModule (inf_le_left.trans ht') (targetSection a H d V t) =
      restrictModule (V := P) inf_le_right (d.sections L tL) := by
    have eq := targetSection_onPair a H d V t L (hK.trans (f.preimage_mono hKV))
    rw [onPairDegreeOne_restrict_base a hK hKV t] at eq
    exact (restrictModule_comp inf_le_right _ _).symm.trans (congrArg (restrictModule inf_le_right) eq)
  change restrictModule inf_le_left (restrictModule ht' (targetSection a H d V t)) =
    restrictModule inf_le_left (_ • _)
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp, restrict_appLE, hsL, htL, hRatio]
  have eq := congrArg (restrictModule hPL) (d.value L sL tL)
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at eq
  exact eq

private def baseChangeImages {N : (X C).Modules} (d : TwistingData H N)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p) :
    FrameImages G ((Scheme.Modules.pushforward p).obj N) where
  image U s := show Γ(N, p ⁻¹ᵁ pullbackOpen B U) from
    restrictModule (preimage_pullbackOpen hp U).le (targetSection a H d U s)
  value {U V} s t {W} hs ht := by
    change restrictModule (p.preimage_mono ht) (restrictModule _ (targetSection a H d V t)) =
      p.app W (restrictRing (le_inf hs ht) (relativeRatio G s t)) •
        restrictModule (p.preimage_mono (hs.trans (standardOpen_le G U s)))
          (restrictModule _ (targetSection a H d U s))
    rw [restrictModule_comp, restrictModule_comp, ← Scheme.Hom.appLE_eq_app,
      appLE_restrict p (le_inf hs ht) le_rfl]
    exact targetSection_ratio a G H d hp comparison s t (p.preimage_mono hs)
      (p.preimage_mono ht) _ _ (p.preimage_mono (le_inf hs ht))

private theorem baseChangeImages_onPair {N : (X C).Modules} (d : TwistingData H N)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p)
    (U : S.affineOpens) (s : LocalDegreeOne B U) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (k : pullbackOpen C V ≤ p ⁻¹ᵁ pullbackOpen B U) :
    restrictModule k ((baseChangeImages a G H d hp comparison).image U s) =
      d.sections V (onPairDegreeOne a h s) := by
  change restrictModule k (restrictModule (preimage_pullbackOpen hp U).le (targetSection a H d U s)) = _
  rw [restrictModule_comp]
  exact targetSection_onPair a H d U s V h

private theorem homEquiv_app {Y Z : Scheme.{u}} (p : Y ⟶ Z) {M : Z.Modules} {N : Y.Modules}
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N) (U : Z.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ φ).app U s =
      φ.app (p ⁻¹ᵁ U) (LineBundles.pullbackSection p s) := by
  rw [Adjunction.homEquiv_unit]
  rfl

private theorem pullbackSection_restrict {Y Z : Scheme.{u}} (p : Y ⟶ Z) {M : Z.Modules}
    {U V : Z.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    LineBundles.pullbackSection p (restrictModule h s) =
      restrictModule (p.preimage_mono h) (LineBundles.pullbackSection p s) := by
  exact (moduleHom_naturality ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) h s).symm

private theorem baseChange_hom_isIso (hB : GeneratedInDegreeOne B)
    {M : (X B).Modules} {N : (X C).Modules} (d : TwistingData G M) (e : TwistingData H N)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p)
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N)
    (hφ : RespectsBaseChangeSections a d e hp φ) : IsIso φ := by
  apply isIso_of_locally_app
  intro x
  have hx := (imageDegreeOneCover a G H hB hp comparison).symm ▸
    (show x ∈ (⊤ : (X C).Opens) from trivial)
  obtain ⟨U, hx⟩ := Opens.mem_iSup.mp hx
  obtain ⟨V, hx⟩ := Opens.mem_iSup.mp hx
  obtain ⟨h, hx⟩ := Opens.mem_iSup.mp hx
  obtain ⟨s, hx⟩ := Opens.mem_iSup.mp hx
  let t := onPairDegreeOne a h s
  refine ⟨standardOpen H V t, hx, fun W hW => ?_⟩
  let h₀ := standardOpen_le G U s
  let h₁ := standardOpen_le H V t
  have h₂ : W ≤ p ⁻¹ᵁ standardOpen G U s := by
    rw [standardOpen_baseChange a G H comparison] at hW
    exact hW.trans inf_le_right
  let u := restrictModule h₂ (LineBundles.pullbackSection p (restrictModule h₀ (d.sections U s)))
  let v := restrictModule (hW.trans h₁) (e.sections V t)
  have hu : Function.Bijective (fun r : Γ(X C, W) => r • u) :=
    pullback_frame_bijective p (restrictModule h₀ (d.sections U s)) (d.isFrame U s) h₂
  have hv : Function.Bijective (fun r : Γ(X C, W) => r • v) := by
    have e' := (isIso_sectionMap_iff (restrictModule h₁ (e.sections V t))).mp (e.isFrame V t) W hW
    change Function.Bijective (fun r : Γ(X C, W) => r •
      restrictModule hW (restrictModule h₁ (e.sections V t))) at e'
    simpa only [restrictModule_comp] using e'
  have huv : φ.app W u = v := by
    have q := hφ U V h s
    rw [homEquiv_app] at q
    have q' := congrArg (restrictModule (hW.trans h₁)) q
    rw [restrictModule_comp, moduleHom_naturality] at q'
    unfold u
    rw [pullbackSection_restrict, restrictModule_comp]
    exact q'
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (hu.of_comp_iff _).mp
  have eq (r : Γ(X C, W)) : φ.app W (r • u) = r • v := by
    rw [φ.app_smul, huv]
  change Function.Bijective (fun r : Γ(X C, W) => φ.app W (r • u))
  rw [show (fun r : Γ(X C, W) => φ.app W (r • u)) = (fun r => r • v) from funext eq]
  exact hv

open private pullbackOpen_le from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine

set_option maxHeartbeats 650000 in
private theorem baseChange_hom_existsUnique (hB : GeneratedInDegreeOne B)
    {M : (X B).Modules} {N : (X C).Modules} (d : TwistingData G M) (e : TwistingData H N)
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (comparison : Specs.SchemeFoundations.RelativeProj.IsComparison a G H p) :
    ∃! φ : (Scheme.Modules.pullback p).obj M ≅ N,
      RespectsBaseChangeSections a d e hp φ.hom := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction p
  let I := baseChangeImages a G H e hp comparison
  let k : M ⟶ (Scheme.Modules.pushforward p).obj N := homOfFrameImages G hB I d
  let φ : (Scheme.Modules.pullback p).obj M ⟶ N := (A.homEquiv M N).symm k
  have eφ : (A.homEquiv M N) φ = k := (A.homEquiv M N).apply_symm_apply k
  have hφ : RespectsBaseChangeSections a d e hp φ := by
    intro U V h s
    have eq : ((A.homEquiv M N) φ).app (pullbackOpen B U) (d.sections U s) = I.image U s := by
      rw [eφ]
      exact homOfFrameImages_section G hB I d U s
    have eq' := congrArg (restrictModule (M := N) (pullbackOpen_le (p := p) hp h)) eq
    exact eq'.trans (baseChangeImages_onPair a G H e hp comparison U s V h _)
  let hIso := baseChange_hom_isIso a G H hB d e hp comparison φ hφ
  refine ⟨asIso φ, hφ, fun ψ hψ => Iso.ext ?_⟩
  apply (A.homEquiv M N).injective
  change (A.homEquiv M N) ψ.hom = (A.homEquiv M N) φ
  rw [eφ]
  apply hom_ext_on_frames G d hB
  intro U s
  have eq := homOfFrameImages_section G hB I d U s
  change ((A.homEquiv M N) ψ.hom).app (pullbackOpen B U) (d.sections U s) =
    k.app (pullbackOpen B U) (d.sections U s)
  rw [eq]
  let F : TopCat.Sheaf Ab (X C : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  have hcov : p ⁻¹ᵁ pullbackOpen B U ≤ ⨆ V : AffineRefinement (f ⁻¹ᵁ U.1), pullbackOpen C V.1 := by
    intro x hx
    have hx' : (relativeProj T C).hom x ∈ f ⁻¹ᵁ U.1 := by
      change x ∈ pullbackDegreeOpen (C := C) (f := f) U
      rwa [← preimage_pullbackOpen hp U]
    obtain ⟨O, hO, hxO, h⟩ := exists_isAffineOpen_mem_and_subset hx'
    exact Opens.mem_iSup.mpr ⟨⟨⟨O, hO⟩, h⟩, hxO⟩
  have hincl (V : AffineRefinement (f ⁻¹ᵁ U.1)) :
      pullbackOpen C V.1 ≤ p ⁻¹ᵁ pullbackOpen B U := by
    rw [preimage_pullbackOpen hp U]
    exact (relativeProj T C).hom.preimage_mono V.2
  apply F.eq_of_locally_eq' (fun V : AffineRefinement (f ⁻¹ᵁ U.1) => pullbackOpen C V.1)
    (p ⁻¹ᵁ pullbackOpen B U) (fun V => homOfLE (hincl V)) hcov
  intro V
  exact (hψ U V.1 V.2 s).trans (baseChangeImages_onPair a G H e hp comparison U s V.1 V.2 _).symm

theorem baseChange :
    Specs.SchemeFoundations.ProjTwistingLine.BaseChangeStatement.{u} := by
  intro S T f B C a _ hA hB
  refine ⟨generatedInDegreeOne_baseChange a hA hB, ?_⟩
  obtain ⟨G, hG'⟩ := exists_gluingModel (B := B)
  obtain ⟨H, hH⟩ := exists_gluingModel (B := C)
  obtain ⟨p, ⟨hC, hp⟩, -⟩ := RelativeProj.baseChange f B C a hA G H
  exact ⟨G, H, hG', hH, p, hp, hC,
    fun d e => baseChange_hom_existsUnique a G H hB d e hp.w hC⟩

end ChangeOfBase

end

end SchemeFoundations.ProjTwistingLine
