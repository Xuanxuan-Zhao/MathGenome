import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesImageIdealTwisting
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import Batteries.Tactic.OpenPrivate

/-! The degree-one twist realized by the image ideal on the Rees Proj. -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing relativeProj)
open Specs.SchemeFoundations.ProjAffineBaseChange (chartAlgebra scalarToZero)
open Specs.SchemeFoundations.ProjTwistingLine
  (LocalDegreeOne standardOpen standardOpen_le chartRatio ratio pullbackOpen
    TwistingData GeneratedInDegreeOne twisting resDegreeOne restrictModule)
open Specs.SchemeFoundations.BlowupOfIdeal
  (ReesModel imageIdeal ChartRingEquiv ChartFractionFormula powerSections_affine)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (idealModule idealSection affineIdealEquation)
open Specs.SchemeFoundations.ReesImageIdealTwisting
  (StandardOpenAffineStatement StandardOpenRingIsoRatioStatement StandardOpenRingIsoScalarStatement
    ImageIdealTwistingStatement CompareTwistingStatement imageIdealEquation)

namespace SchemeFoundations.ReesImageIdealTwisting

universe u

/-- The ring of sections of a degree-one standard open is the degree-zero localization. -/
def standardOpenRingIso :=
  @Specs.SchemeFoundations.ReesImageIdealTwisting.standardOpenRingIso.{u}

section StandardOpen

variable {X : Scheme.{u}} {A : QCGradedAlgebra X}
  (G : Gluing A (relativeProj X A)) (U : X.affineOpens) (g : LocalDegreeOne A U)

private abbrev F := Proj.basicOpen (A.grading U.1) (g : A.ring U.1)
private abbrev C := CommRingCat.of (Away (A.grading U.1) (g : A.ring U.1))
private abbrev ι : A.chart U ⟶ (relativeProj X A).left := G.ι.app U
private abbrev k : Spec (C U g) ⟶ A.chart U :=
  Proj.awayι (A.grading U.1) (g : A.ring U.1) g.property Nat.zero_lt_one

set_option backward.isDefEq.respectTransparency false in
theorem standardOpenAffine : StandardOpenAffineStatement.{u} := by
  intro X A G U g
  let j : A.chart U ⟶ (relativeProj X A).left := G.ι.app U
  let : IsOpenImmersion j := Specs.SchemeFoundations.ProjTwistingLine.chartOpenImmersion G U
  exact IsAffineOpen.image_of_isOpenImmersion
    (Proj.isAffineOpen_basicOpen (A.grading U.1) _ g.property Nat.zero_lt_one) j

set_option backward.isDefEq.respectTransparency false in
theorem standardOpenRingIso_ratio : StandardOpenRingIsoRatioStatement.{u} := by
  intro X A G U g q
  let W := standardOpen G U g
  let a : Γ((relativeProj X A).left, W) ≅ Γ(A.chart U, F U g) :=
    (G.ι.app U).appIso (F U g)
  let b : C U g ≅ Γ(A.chart U, F U g) :=
    Proj.basicOpenIsoAway (A.grading U.1) (g : A.ring U.1) g.property Nat.zero_lt_one
  let t : C U g := ratio (A.grading U.1) g.property q.property
  change b.inv (a.hom (a.inv (b.hom t))) = t
  have ha : a.hom (a.inv (b.hom t)) = b.hom t :=
    congrArg (fun (f : Γ(A.chart U, F U g) ⟶ Γ(A.chart U, F U g)) => f (b.hom t)) a.inv_hom_id
  rw [ha]
  exact congrArg (fun (f : C U g ⟶ C U g) => f t) b.hom_inv_id

private theorem chart_to_base :
    k U g ≫ ι G U ≫ (relativeProj X A).hom =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (C U g))) ≫
        U.2.isoSpec.inv ≫ U.1.ι := by
  have h : ι G U ≫ (relativeProj X A).hom = A.chartBase U ≫ U.1.ι :=
    (G.isPullback U).w.symm
  rw [h]
  change k U g ≫
    (Proj.toSpecZero (A.grading U.1) ≫ Spec.map
      (CommRingCat.ofHom (scalarToZero (A.grading U.1))) ≫ U.2.isoSpec.inv) ≫ U.1.ι = _
  simp only [Category.assoc, k, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp_assoc]
  rfl

private theorem top_le_chart_preimage :
    ⊤ ≤ (k U g) ⁻¹ᵁ F U g := by
  have h : (k U g).opensRange = F U g :=
    Proj.opensRange_awayι (A.grading U.1) _ g.property Nat.zero_lt_one
  rw [← h, (k U g).preimage_opensRange]

end StandardOpen

section SectionMaps

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) {U : Y.Opens} {V : X.Opens}
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem open_ι_appLE_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
  simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem appLE_of_specMap {X : Scheme.{u}} (U : X.affineOpens) {R : CommRingCat.{u}}
    (m : Γ(X, U.1) ⟶ R) (q : Spec R ⟶ X)
    (hq : q = Spec.map m ≫ U.2.isoSpec.inv ≫ U.1.ι)
    (hle : ⊤ ≤ q ⁻¹ᵁ U.1) :
    q.appLE U.1 ⊤ hle = m ≫ (Scheme.ΓSpecIso R).inv := by
  apply (appLE_eq_of_hom_eq hq hle _).trans
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map m) (U.2.isoSpec.inv ≫ U.1.ι)
    U.1 ⊤ ⊤ (by rw [Scheme.Hom.comp_preimage, U.1.ι_preimage_self]; simp) (by simp)]
  rw [← Scheme.Hom.appLE_comp_appLE U.2.isoSpec.inv U.1.ι
    U.1 ⊤ ⊤ U.1.ι_preimage_self.ge (by simp),
    open_ι_appLE_top]
  have h₁ : U.2.isoSpec.inv.appLE ⊤ ⊤ (by simp) = U.2.isoSpec.inv.appTop :=
    (U.2.isoSpec.inv.app_eq_appLE (U := ⊤)).symm
  have h₂ : (Spec.map m).appLE ⊤ ⊤ (by simp) = (Spec.map m).appTop :=
    ((Spec.map m).app_eq_appLE (U := ⊤)).symm
  rw [h₁, h₂]
  change (U.1.topIso.inv ≫ U.2.isoSpec.inv.appTop) ≫ (Spec.map m).appTop = _
  rw [IsAffineOpen.isoSpec_inv_appTop, Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_inv_naturality]

private theorem awayι_appLE_normalized {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (G : ℕ → Submodule R C) [GradedAlgebra G] {f : C} (hf : f ∈ G 1) :
    Proj.awayToSection G f ≫ (Proj.awayι G f hf Nat.zero_lt_one).appLE
      (Proj.basicOpen G f) ⊤ (by
        intro x _
        exact ((Proj.opensRange_awayι G f hf Nat.zero_lt_one) ▸
          (show Proj.awayι G f hf Nat.zero_lt_one x ∈
            (Proj.awayι G f hf Nat.zero_lt_one).opensRange from ⟨x, rfl⟩))) =
      (Scheme.ΓSpecIso (CommRingCat.of (Away G f))).inv := by
  let F := Proj.basicOpen G f
  let b := Proj.basicOpenIsoSpec G f hf Nat.zero_lt_one
  change Proj.awayToSection G f ≫ (b.inv ≫ F.ι).appLE F ⊤ _ = _
  have hι : F.ι.appLE F ⊤ F.ι_preimage_self.ge = F.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hw : (b.inv).appLE ⊤ ⊤ (by simp) = b.inv.appTop := by
    exact (b.inv.app_eq_appLE (U := ⊤)).symm
  rw [← Scheme.Hom.appLE_comp_appLE b.inv F.ι F ⊤ ⊤ F.ι_preimage_self.ge (by simp), hι, hw]
  have hcancel : b.inv.appTop ≫ b.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, b.hom_inv_id]
    exact Scheme.Hom.id_app _
  have : IsIso (b.hom.appTop) := inferInstanceAs (IsIso (b.hom.app ⊤))
  apply (cancel_mono b.hom.appTop).mp
  rw [Category.assoc, Category.assoc, hcancel, Category.comp_id]
  have hb := Proj.basicOpenToSpec_app_top G f
  change b.hom.appTop = _ at hb
  rw [hb]
  simp

end SectionMaps

set_option backward.isDefEq.respectTransparency false in
theorem standardOpenRingIso_scalar : StandardOpenRingIsoScalarStatement.{u} := by
  intro X A G U g r
  let W := standardOpen G U g
  let p := (relativeProj X A).hom
  let a := (ι G U).appIso (F U g)
  let b := Proj.basicOpenIsoAway (A.grading U.1) (g : A.ring U.1) g.property Nat.zero_lt_one
  let m : Γ(X, U.1) ⟶ C U g := CommRingCat.ofHom (algebraMap Γ(X, U.1) (C U g))
  let h₁ : W ≤ p ⁻¹ᵁ U.1 := standardOpen_le G U g
  let h₂ : F U g ≤ (ι G U) ⁻¹ᵁ W := ((ι G U).preimage_image_eq (F U g)).ge
  let h₃ : ⊤ ≤ (k U g) ⁻¹ᵁ F U g := top_le_chart_preimage U g
  let h₄ : ⊤ ≤ (k U g ≫ ι G U ≫ p) ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
    exact h₃.trans ((k U g).preimage_mono (h₂.trans ((ι G U).preimage_mono h₁)))
  have ha : a.hom = (ι G U).appLE W (F U g) h₂ := (ι G U).appIso_hom' _
  have hb : (k U g).appLE (F U g) ⊤ h₃ = b.inv ≫ (Scheme.ΓSpecIso (C U g)).inv := by
    apply (cancel_epi b.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact awayι_appLE_normalized (A.grading U.1) g.property
  have hc : p.appLE U.1 W h₁ ≫ a.hom ≫ (k U g).appLE (F U g) ⊤ h₃ =
      m ≫ (Scheme.ΓSpecIso (C U g)).inv := by
    rw [ha, ← Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_of_specMap U m _ (chart_to_base G U g) h₄
  have hd : p.appLE U.1 W h₁ ≫ a.hom ≫ b.inv = m := by
    apply (cancel_mono (Scheme.ΓSpecIso (C U g)).inv).mp
    simpa only [Category.assoc, ← hb] using hc
  change (p.appLE U.1 W h₁ ≫ a.hom ≫ b.inv) r = m r
  rw [hd]

section ReesChartRatio

open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra ChartRingEquiv ChartFractionFormula)

variable {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)
  (U : X.affineOpens) (r s : I.ideal U) (e : ChartRingEquiv M U r)

/-- On a standard Rees chart, the pulled-back equation s is the original
ratio s/r times the chart generator r. -/
private theorem equation_mul_reesRatio (he : ChartFractionFormula M U r e) :
    algebraMap Γ(X, U.1) (chartAlgebra (I.ideal U) r.val) s.val =
      e (ratio (M.algebra.grading U.1) (M.generator U r).property (M.generator U s).property) *
        algebraMap Γ(X, U.1) (chartAlgebra (I.ideal U) r.val) r.val := by
  let L := Localization.Away r.val
  let G := M.algebra.grading U.1
  have h : (e (ratio G (M.generator U r).property (M.generator U s).property) : L) =
      IsLocalization.mk' L s.val ⟨r.val, Submonoid.mem_powers r.val⟩ := by
    let s' : (I.ideal U ^ 1 : Ideal Γ(X, U.1)) := ⟨s.val, by simpa only [pow_one] using s.property⟩
    have eq : Submonoid.pow r.val 1 = (⟨r.val, Submonoid.mem_powers r.val⟩ :
        Submonoid.powers r.val) := Subtype.ext (pow_one r.val)
    have h' := he 1 s'
    rw [eq] at h'
    exact h'
  apply Subtype.ext
  change algebraMap Γ(X, U.1) L s.val =
    (e (ratio G (M.generator U r).property (M.generator U s).property) : L) *
      algebraMap Γ(X, U.1) L r.val
  rw [h]
  exact (IsLocalization.mk'_spec L s.val ⟨r.val, Submonoid.mem_powers r.val⟩).symm

end ReesChartRatio

section IdealValues

open private kernelSheaf idealModuleIsoKernelSheaf idealModuleIsoKernelSheaf_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts

variable {Y : Scheme.{u}} (J : Y.IdealSheafData)

/-- The ambient ring section of an element of the ideal module. -/
private def idealValue (V : Y.Opens) (s : Γ(idealModule J, V)) : Γ(Y, V) :=
  ((idealModuleIsoKernelSheaf J).hom.app V s).val

private theorem idealValue_injective (V : Y.Opens) : Function.Injective (idealValue J V) := by
  intro a b h
  exact (ConcreteCategory.bijective_of_isIso ((idealModuleIsoKernelSheaf J).hom.app V)).injective
    (Subtype.ext h)

private theorem idealValue_section (V : Y.Opens) (r : RingHom.ker (J.subschemeι.app V).hom) :
    idealValue J V (idealSection J V r) = r.val := by
  unfold idealValue
  rw [idealModuleIsoKernelSheaf_section]

private theorem idealValue_restrict {V W : Y.Opens} (h : V ≤ W) (s : Γ(idealModule J, W)) :
    idealValue J V (restrictModule h s) = Y.presheaf.map (homOfLE h).op (idealValue J W s) := by
  unfold idealValue
  let e := (idealModuleIsoKernelSheaf J).hom
  have he := congrArg (fun t => t s) (e.val.naturality (homOfLE h).op)
  change e.app V (restrictModule h s) = (kernelSheaf J).presheaf.map (homOfLE h).op
      (e.app W s) at he
  rw [he]
  rfl

private theorem idealValue_smul (V : Y.Opens) (a : Γ(Y, V)) (s : Γ(idealModule J, V)) :
    idealValue J V (a • s) = a * idealValue J V s := by
  unfold idealValue
  rw [Scheme.Modules.Hom.app_smul]
  rfl

end IdealValues

section ReesSections

variable {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)

private abbrev Y := (relativeProj X M.algebra).left
private abbrev π : Y M ⟶ X := (relativeProj X M.algebra).hom
private abbrev J := imageIdeal I (π M)

private def generatorEquiv (U : X.affineOpens) :
    I.ideal U ≃ₗ[Γ(X, U.1)] LocalDegreeOne M.algebra U :=
  (LinearEquiv.ofEq _ _ (by rw [powerSections_affine, pow_one])).trans (M.term U.1 1)

private theorem generatorEquiv_apply (U : X.affineOpens) (r : I.ideal U) :
    generatorEquiv M U r = M.generator U r := by
  change M.term U.1 1 _ = M.term U.1 1 _
  exact congrArg (M.term U.1 1) (Subtype.ext rfl)

private theorem generator_surjective (U : X.affineOpens) :
    Function.Surjective (M.generator U) := by
  intro g
  obtain ⟨r, hr⟩ := (generatorEquiv M U).surjective g
  exact ⟨r, (generatorEquiv_apply M U r).symm.trans hr⟩

private theorem polynomial_generator (U : X.affineOpens) (r : I.ideal U) :
    M.polynomial U.1 (M.generator U r) = Polynomial.monomial 1 r.val :=
  M.polynomial_term U.1 1 _

private theorem generator_res_val {U V : X.affineOpens} (h : V ≤ U)
    (r : I.ideal U) (s : I.ideal V)
    (hs : resDegreeOne M.algebra h (M.generator U r) = M.generator V s) :
    X.presheaf.map (homOfLE h).op r.val = s.val := by
  have hn := M.naturality h (M.generator U r)
  change M.polynomial V.1 (resDegreeOne M.algebra h (M.generator U r) : M.algebra.ring V.1) =
      (M.polynomial U.1 (M.generator U r)).map (X.presheaf.map (homOfLE h).op).hom at hn
  rw [hs, polynomial_generator, polynomial_generator, Polynomial.map_monomial] at hn
  exact (Polynomial.monomial_injective 1 hn).symm

private def reesSection (U : X.affineOpens) (r : I.ideal U) :
    Γ(idealModule (J M), pullbackOpen M.algebra U) :=
  idealSection (J M) _ (imageIdealEquation I (π M) U.1 (affineIdealEquation I U r))

private theorem reesSection_restrict_val (U : X.affineOpens) (r : I.ideal U)
    {W : (Y M).Opens} (h : W ≤ pullbackOpen M.algebra U) :
    idealValue (J M) W (restrictModule h (reesSection M U r)) = (π M).appLE U.1 W h r.val := by
  rw [idealValue_restrict, reesSection, idealValue_section]
  rfl

private theorem reesSection_restrict {U V : X.affineOpens} (h : V ≤ U)
    (r : I.ideal U) (s : I.ideal V)
    (hs : resDegreeOne M.algebra h (M.generator U r) = M.generator V s) :
    restrictModule ((π M).preimage_mono h) (reesSection M U r) = reesSection M V s := by
  apply idealValue_injective (J M) (pullbackOpen M.algebra V)
  rw [reesSection_restrict_val, reesSection, idealValue_section]
  have hn := congrArg (fun (k : Γ(X, U.1) ⟶ Γ(Y M, pullbackOpen M.algebra V)) => k r.val)
    ((π M).naturality (homOfLE h).op).symm
  change (π M).appLE U.1 (pullbackOpen M.algebra V) ((π M).preimage_mono h) r.val =
    (π M).app V.1 (X.presheaf.map (homOfLE h).op r.val) at hn
  rw [hn, generator_res_val M h r s hs]
  rfl

variable (G : Gluing M.algebra (relativeProj X M.algebra))
open SchemeFoundations.LineBundleSpecs (sectionMap)

private theorem reesSection_isFrame (U : X.affineOpens) (r : I.ideal U) :
    IsIso (sectionMap (restrictModule (standardOpen_le G U (M.generator U r))
      (reesSection M U r))) := by
  let W : (Y M).affineOpens :=
    ⟨standardOpen G U (M.generator U r), standardOpenAffine G U _⟩
  let h : W.1 ≤ (π M) ⁻¹ᵁ U.1 := standardOpen_le G U (M.generator U r)
  let q := (π M).appLE U.1 W.1 h
  obtain ⟨e, _⟩ := BlowupOfIdeal.chartRing M U r
  let E := (standardOpenRingIso G U (M.generator U r)).trans e.toRingEquiv
  have hq (s : Γ(X, U.1)) : E (q s) =
      algebraMap Γ(X, U.1) (Specs.SchemeFoundations.BlowupOfIdeal.chartAlgebra (I.ideal U) r.val) s :=
    (congrArg e (standardOpenRingIso_scalar G U (M.generator U r) s)).trans (e.commutes s)
  obtain ⟨hspan, hreg⟩ := BlowupOfIdeal.chart_imageIdeal (I.ideal U) r
  have hmap : E.toRingHom.comp q.hom =
      algebraMap Γ(X, U.1) (Specs.SchemeFoundations.BlowupOfIdeal.chartAlgebra (I.ideal U) r.val) :=
    RingHom.ext hq
  have hs : (J M).ideal W = Ideal.span {q r.val} := by
    have hh : ((J M).ideal W).map E.toRingHom = (Ideal.span {q r.val}).map E.toRingHom := by
      rw [BlowupOfIdeal.imageIdealSections I (π M) U W h, Ideal.map_map, hmap,
        Ideal.map_span, Set.image_singleton]
      exact hspan.trans (congrArg (fun z => Ideal.span {z}) (hq r.val)).symm
    exact E.idealComapOrderIso.symm.injective hh
  have hr : q r.val ∈ nonZeroDivisors Γ(Y M, W.1) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro a ha
    apply E.injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff_left.mp hreg) (E a)
    have hEa : E (q r.val) * E a = 0 := by
      simpa only [map_mul, map_zero] using congrArg E ha
    exact (congrArg (· * E a) (hq r.val)).symm.trans hEa
  let t : (J M).ideal W := ⟨q r.val, hs.symm ▸ Ideal.mem_span_singleton_self _⟩
  have ht : restrictModule h (reesSection M U r) =
      idealSection (J M) W.1 (affineIdealEquation (J M) W t) := by
    apply idealValue_injective (J M) W.1
    rw [reesSection_restrict_val, idealValue_section]
    rfl
  change IsIso (sectionMap (restrictModule h (reesSection M U r)))
  rw [ht]
  exact SmoothCenterBlowupCharts.idealModuleFrame (J M) W (q r.val) hr hs

private theorem reesSection_value (U : X.affineOpens) (r s : I.ideal U) :
    restrictModule (standardOpen_le G U (M.generator U r)) (reesSection M U s) =
      chartRatio G U (M.generator U r) (M.generator U s) •
        restrictModule (standardOpen_le G U (M.generator U r)) (reesSection M U r) := by
  let W := standardOpen G U (M.generator U r)
  let h : W ≤ pullbackOpen M.algebra U := standardOpen_le G U (M.generator U r)
  let q := (π M).appLE U.1 W h
  apply idealValue_injective (J M) W
  rw [idealValue_smul, reesSection_restrict_val, reesSection_restrict_val]
  obtain ⟨e, he⟩ := BlowupOfIdeal.chartRing M U r
  let E := (standardOpenRingIso G U (M.generator U r)).trans e.toRingEquiv
  have hq (x : Γ(X, U.1)) : E (q x) =
      algebraMap Γ(X, U.1) (Specs.SchemeFoundations.BlowupOfIdeal.chartAlgebra (I.ideal U) r.val) x :=
    (congrArg e (standardOpenRingIso_scalar G U (M.generator U r) x)).trans (e.commutes x)
  have hratio : E (chartRatio G U (M.generator U r) (M.generator U s)) =
      e (ratio (M.algebra.grading U.1) (M.generator U r).property (M.generator U s).property) :=
    congrArg e (standardOpenRingIso_ratio G U (M.generator U r) (M.generator U s))
  apply E.injective
  change E (q s.val) = E (_ * q r.val)
  rw [map_mul, hq, hq, hratio]
  exact equation_mul_reesRatio M U r s e he

private def twistingData : TwistingData G (idealModule (J M)) where
  sections U g := reesSection M U ((generatorEquiv M U).symm g)
  restrict_sections h g := by
    apply reesSection_restrict
    rw [← generatorEquiv_apply, ← generatorEquiv_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  isFrame U g := by
    obtain ⟨r, rfl⟩ := generator_surjective M U g
    simp only [← generatorEquiv_apply, LinearEquiv.symm_apply_apply]
    simpa only [generatorEquiv_apply] using reesSection_isFrame M G U r
  value U g q := by
    obtain ⟨r, rfl⟩ := generator_surjective M U g
    obtain ⟨s, rfl⟩ := generator_surjective M U q
    simp only [← generatorEquiv_apply, LinearEquiv.symm_apply_apply]
    simpa only [generatorEquiv_apply] using reesSection_value M G U r s

/-- The original Rees generators give twisting data for the actual image ideal. -/
theorem imageIdealTwisting : ImageIdealTwistingStatement.{u} := by
  intro X I M G
  refine ⟨twistingData M G, fun U r => ?_⟩
  change reesSection M U ((generatorEquiv M U).symm (M.generator U r)) = _
  rw [← generatorEquiv_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The canonical twist with its framed sections identifies with the Rees image ideal. -/
theorem compareTwisting : CompareTwistingStatement.{u} := by
  intro X I M G hgen T
  obtain ⟨d, hd⟩ := imageIdealTwisting M G
  obtain ⟨e, he, hu⟩ := ProjTwistingLine.uniqueTwisting X M.algebra hgen G _ _ T d
  refine ⟨e, fun U r => (he U (M.generator U r)).trans (hd U r), ?_⟩
  intro j hj
  apply hu
  intro U g
  obtain ⟨r, rfl⟩ := generator_surjective M U g
  exact (hj U r).trans (hd U r).symm

end ReesSections

end SchemeFoundations.ReesImageIdealTwisting
