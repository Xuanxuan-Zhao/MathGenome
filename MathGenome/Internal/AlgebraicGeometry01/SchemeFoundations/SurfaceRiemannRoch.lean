import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import Mathlib.CategoryTheory.Adjunction.Additive
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry BigOperators nonZeroDivisors

universe u

namespace SchemeFoundations.SurfaceRiemannRoch

open _root_.Specs.SchemeFoundations.SurfaceRiemannRoch
open _root_.Specs.SchemeFoundations.SurfaceDivisorIntersection
open _root_.Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf)
open _root_.Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)
open _root_.Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open _root_.Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
open _root_.Specs.SchemeFoundations.ChowFirstChernAction (IsDivisorCycle)
open _root_.Specs.SchemeFoundations.CurveRiemannRoch (cartierDegree genus)
open _root_.Specs.SchemeFoundations.TraceDualityForLineBundles (IsProjectiveOver)
open _root_.Specs.SchemeFoundations.CoherentModules (IsCoherent IsAnnihilated)
open _root_.SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open _root_.SchemeFoundations.DivisorSpecs _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.ChowCycleSpecs (cutCycle pointDim HasDimension)
open Scheme.Modules (pushforward pullbackPushforwardAdjunction)

open private closedCohomologyIso baseCohomologyIsCohomological
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
open private coherent_of_locally_coherent coherent_of_iso coherent_isQuasicoherent
  closed_unit_isIso closed_pushforward_annihilated epi_locallySurjective underlying
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private degree_cut_eq_finsum pointDim_eq_zero_of_coheight_one
  coheight_eq_one_of_ne_generic order_generic_eq_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private fiberOrder_equation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private associatedModule_sectionDivisor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
open private sectionDivisor_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private mem_idealSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
open private fractional_stalk_of_representative fieldValue_res from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private fractionalModel fractionalModelIso fractionalFrame_bijective fractionalValue_res
  fractionalValue_smul bijective_congr principal_normal from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private lemma euler_congr (p : X ⟶ Spec (.of k))
    {L M : X.Modules} (e : L ≅ M) : eulerCharacteristic p L = eulerCharacteristic p M :=
  finsum_congr fun q ↦ congrArg (fun n : ℕ ↦ (-1 : ℤ) ^ q * (n : ℤ))
    (((_root_.Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ q).mapIso
      e).toLinearEquiv.finrank_eq)

private theorem euler_pushforward (i : Y ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (.of k)) (M : Y.Modules) (hM : IsCoherent M) :
    eulerCharacteristic p ((pushforward i).obj M) = eulerCharacteristic (i ≫ p) M :=
  finsum_congr fun q ↦ congrArg (fun n : ℕ ↦ (-1 : ℤ) ^ q * (n : ℤ))
    ((closedCohomologyIso i p M hM q).some.toLinearEquiv.finrank_eq)

private theorem line_coherent [IsLocallyNoetherian X] {M : X.Modules}
    (h : IsLineBundle M) : IsCoherent M := by
  apply coherent_of_locally_coherent
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  exact ⟨U, hx, coherent_of_iso e.symm (CoherentModules.coherent_structure_sheaf _)⟩

private theorem curve_normal (q : Y ⟶ Spec (.of k)) [Smooth q]
    (hd : topologicalKrullDim Y = 1) :
    _root_.Specs.SchemeFoundations.NormalSchemes.isNormal Y := by
  intro x
  letI := ProperIntersectionTorCycle.smoothStalks q x
  have h : topologicalKrullDim Y ≤ 2 := by rw [hd]; norm_num
  letI : PartialOrder Y := specializationOrder Y
  have hdim : ringKrullDim (Y.presheaf.stalk x) ≤ topologicalKrullDim Y := by
    rw [ringKrullDim_stalk_eq_coheight]
    have hle := Order.coheight_le_krullDim x
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] at hle
    exact hle
  obtain ⟨hdom, hfac⟩ := regularLocal_factorial_of_dim_le_two
    (Y.presheaf.stalk x) (hdim.trans h)
  letI := hdom
  letI := hfac
  exact ⟨hdom, inferInstance⟩

private lemma curve_degree_divisor [IsIntegral Y] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) (hd : topologicalKrullDim Y = 1)
    {D : CartierDiv Y} {W : WeilDiv Y} (hW : IsDivisorCycle D W) :
    ChowCycleSpecs.degree q (cutCycle 0 W.val) = cartierDegree q D := by
  classical
  letI : PartialOrder Y := specializationOrder Y
  have hcoeff (x : Y) : W.val x =
      Scheme.ord (D.toMul.val ⟨x, trivial⟩).out.val x := by
    obtain ⟨U, hx, f, hf⟩ := CartierAndWeilDivisors.exists_equation D x
    have hg : equationClass x (D.toMul.val ⟨x, trivial⟩).out =
        D.toMul.val ⟨x, trivial⟩ := Quotient.out_eq _
    have hlocal : D.toMul.val ⟨x, trivial⟩ = equationClass x f := hf ⟨x, hx⟩
    have he := hlocal.symm.trans hg.symm
    rw [hW x U hx f hf, ← fiberOrder_equation x f, he, fiberOrder_equation]
  rw [degree_cut_eq_finsum q W.val]
  · exact finsum_congr fun x ↦ by rw [hcoeff, nsmul_eq_mul]
  · intro x hx
    have hn : x ≠ genericPoint Y := by
      intro h
      subst x
      exact hx ((hcoeff _).trans (order_generic_eq_zero _))
    exact ⟨le_rfl, pointDim_eq_zero_of_coheight_one hd (coheight_eq_one_of_ne_generic hd hn)⟩

private theorem degree_of_cartier_iso [IsIntegral Y] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) (hd : topologicalKrullDim Y = 1)
    {M : Y.Modules} {n : ℤ} (h : IsCurveDegree q M n) {D : CartierDiv Y}
    (e : associatedModule D ≅ M) : n = cartierDegree q D := by
  obtain ⟨s, hs⟩ := associatedModule_sectionDivisor D
  obtain ⟨t, ht⟩ := sectionDivisor_iso e hs
  obtain ⟨W, hW, -⟩ := ChowFirstChernAction.divisorCycleExists D
  exact (h.2.2 t D W ht hW).trans (curve_degree_divisor q hd hW)

private theorem degree_eq_euler [IsIntegral Y] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) [Smooth q] [IsProper q]
    (hd : topologicalKrullDim Y = 1) {M : Y.Modules} {n : ℤ}
    (h : IsCurveDegree q M n) :
    n = eulerCharacteristic q M - eulerCharacteristic q (unit Y) := by
  let C : NormalProperCurve k := ⟨Y, q, ⟨inferInstance, inferInstance, inferInstance, hd⟩,
    curve_normal q hd⟩
  obtain ⟨hM, -, hdeg⟩ := h
  obtain ⟨E, ⟨e⟩⟩ := CartierPicard.representsLineBundles Y ⟨M, hM⟩
  have he : associatedModule E ≅ M := e
  obtain ⟨t, ht⟩ := associatedModule_sectionDivisor E
  obtain ⟨t', ht'⟩ := sectionDivisor_iso he ht
  obtain ⟨V, hV, -⟩ := ChowFirstChernAction.divisorCycleExists E
  have hv : _root_.Specs.SchemeFoundations.CurveDivisorDegree.IsWeilImage C E V :=
    fun U f hf x ↦ hV x.val U x.prop f hf
  rw [hdeg t' E V ht' hV, degree_cut_eq_finsum q V.val]
  · rw [← euler_congr q he]
    have heuler := (CurveDivisorDegree.eulerFormula C).2 E V hv
    change (∑ᶠ x : Y, q.residueDegree x • V.val x) =
      eulerCharacteristic q (associatedModule E) - eulerCharacteristic q (unit Y) at heuler
    rw [← heuler]
    exact finsum_congr fun x ↦ by rw [nsmul_eq_mul]
  · letI : PartialOrder Y := specializationOrder Y
    intro x hx
    have hne : x ≠ genericPoint Y := by
      intro h
      subst x
      obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation E (genericPoint Y)
      exact hx ((hV _ U hxU f hf).trans (order_generic_eq_zero _))
    exact ⟨le_rfl, pointDim_eq_zero_of_coheight_one hd (coheight_eq_one_of_ne_generic hd hne)⟩


section CartierRestriction

variable [IsIntegral X] {I : X.IdealSheafData} {C : CartierDiv X}

/-- Local affine equations for the divisor of a closed subscheme. -/
private def HasCartierCharts (I : X.IdealSheafData) (C : CartierDiv X) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)),
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    I.ideal U = Ideal.span {a} ∧
      ∃ ha : X.germToFunctionField U.1 a ≠ 0,
        HasEquation C U.1 (Units.mk0 (X.germToFunctionField U.1 a) ha)

private lemma divisor_eq_of_charts {E : CartierDiv X} (hC : HasCartierCharts I C)
    {hI : IsEffectiveCartier I} (hE : RepresentsEffective ⟨I, hI⟩ E) : E = C := by
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, a, hspan, ha, h⟩ := hC x.val
  letI : Nonempty U.1 := ⟨⟨x.val, hx⟩⟩
  have ha' : a ∈ nonZeroDivisors Γ(X, U.1) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr fun e ↦ ha (by simp [e])
  exact (hE U a ha' hspan ⟨x.val, hx⟩).trans (h ⟨x.val, hx⟩).symm

private lemma hasEquation_add {D E : CartierDiv X} {U : X.Opens} {a b : X.functionFieldˣ}
    (hD : HasEquation D U a) (hE : HasEquation E U b) :
    HasEquation (D + E) U (a * b) := by
  intro x
  change D.toMul.val ⟨x.val, trivial⟩ * E.toMul.val ⟨x.val, trivial⟩ = _
  rw [hD x, hE x, map_mul]

private lemma fraction_mem_add (hC : HasCartierCharts I C) (D : CartierDiv X)
    (x : X) (v : X.functionField) (hv : InFractionalStalk D x v) :
    InFractionalStalk (D + C) x v := by
  obtain ⟨U, hx, a, _, ha, he⟩ := hC x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let g := Units.mk0 (X.germToFunctionField U.1 a) ha
  let f := (D.toMul.val ⟨x, trivial⟩).out
  have hf : equationClass x f = D.toMul.val ⟨x, trivial⟩ := Quotient.out_eq _
  obtain ⟨r, hr⟩ := hv f hf
  have hfg : equationClass x (f * g) = (D + C).toMul.val ⟨x, trivial⟩ := by
    change _ = D.toMul.val ⟨x, trivial⟩ * C.toMul.val ⟨x, trivial⟩
    rw [map_mul, hf, he ⟨x, hx⟩]
  have hg : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx a) =
      (g : X.functionField) := X.algebraMap_germ_eq_germToFunctionField hx a
  rw [hr, show (↑f⁻¹ : X.functionField) * algebraMap _ _ r =
      (↑(f * g)⁻¹ : X.functionField) *
        algebraMap _ _ (X.presheaf.germ U.1 x hx a * r) by
    rw [map_mul, hg, mul_inv_rev, Units.val_mul, mul_mul_mul_comm, Units.inv_mul, one_mul]]
  exact fractional_stalk_of_representative (D + C) x _ hfg _

private def fractionalInclusion (hC : HasCartierCharts I C) (D : CartierDiv X) :
    fractionalModel D ⟶ fractionalModel (D + C) :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom {
       toFun := fun s ↦ ⟨s.val, fun x ↦ fraction_mem_add hC D x.val _ (s.prop x)⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl }
     naturality := by intro _ _ _; ext s; rfl }⟩

private lemma fractionalInclusion_value (hC : HasCartierCharts I C) (D : CartierDiv X)
    (V : X.Opens) (s : FractionalSection D V) (x : V) :
    fractionalValue ((fractionalInclusion hC D).app V s) x = fractionalValue s x := rfl

private instance fractionalInclusion_mono (hC : HasCartierCharts I C) (D : CartierDiv X) :
    Mono (fractionalInclusion hC D) := by
  constructor
  intro Z f g h
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  have e := congrArg (fun j : Z ⟶ fractionalModel (D + C) ↦ j.app V s) h
  change (fractionalInclusion hC D).app V (f.app V s) =
    (fractionalInclusion hC D).app V (g.app V s) at e
  apply Subtype.ext
  exact congrArg (fun v : FractionalSection (D + C) V ↦ v.val) e

private theorem fractionalInclusion_local (hC : HasCartierCharts I C) (D : CartierDiv X)
    {V : X.Opens} (a : Γ(X, V)) (g : X.functionFieldˣ)
    (ha : ∀ x : V, sectionInField x a = (g : X.functionField))
    (h : HasEquation C V g) (f : X.functionFieldˣ) (hf : HasEquation D V f) :
    Set.range ((fractionalInclusion hC D).app V) =
      Set.range (fun s : FractionalSection (D + C) V ↦ a • s) := by
  obtain ⟨r, hr, hr'⟩ := CartierAndWeilDivisors.fractionalFrame X D V f hf
  obtain ⟨s, hs, hs'⟩ := CartierAndWeilDivisors.fractionalFrame X (D + C) V (f * g)
    (hasEquation_add hf h)
  have hframe : (fractionalInclusion hC D).app V r = a • s := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change fractionalValue ((fractionalInclusion hC D).app V r) x = fractionalValue (a • s) x
    rw [fractionalInclusion_value, fractionalValue_smul, hr, hs, ha, mul_inv_rev,
      Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have h₁ : Function.Surjective (fun b : Γ(X, V) ↦ b • r) := by
    exact (bijective_congr (fractionalFrame_bijective (𝟙 V) r hr') (fun _ ↦ rfl)).surjective
  have h₂ : Function.Surjective (fun b : Γ(X, V) ↦ b • s) := by
    exact (bijective_congr (fractionalFrame_bijective (𝟙 V) s hs') (fun _ ↦ rfl)).surjective
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨b, rfl⟩ := h₁ z
    exact ⟨b • s, by rw [Scheme.Modules.Hom.app_smul, hframe, smul_comm]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨b, rfl⟩ := h₂ z
    exact ⟨b • r, by rw [Scheme.Modules.Hom.app_smul, hframe, smul_comm]⟩

private lemma chart_subopen_image (hC : HasCartierCharts I C) (D : CartierDiv X)
    {U V : X.affineOpens} (hVU : V ≤ U) (a : Γ(X, U.1)) [Nonempty U.1]
    (ha : X.germToFunctionField U.1 a ≠ 0)
    (hspan : I.ideal U = Ideal.span {a})
    (hCeq : HasEquation C U.1 (Units.mk0 (X.germToFunctionField U.1 a) ha))
    {W : X.Opens} (hVW : V.1 ≤ W) (f : X.functionFieldˣ) (hf : HasEquation D W f) :
    let b := X.presheaf.map (homOfLE hVU).op a
    I.ideal V = Ideal.span {b} ∧
      Set.range ((fractionalInclusion hC D).app V.1) =
        Set.range (fun s : FractionalSection (D + C) V.1 ↦ b • s) := by
  dsimp only
  constructor
  · rw [← I.map_ideal hVU, hspan, Ideal.map_span, Set.image_singleton]
  · refine fractionalInclusion_local hC D _ (Units.mk0 _ ha) ?_
      (fun x ↦ hCeq ⟨x, hVU x.prop⟩) f (fun x ↦ hf ⟨x, hVW x.prop⟩)
    intro x
    exact (fieldValue_res (homOfLE (show V.1 ≤ U.1 from hVU)) x a).trans
      (X.algebraMap_germ_eq_germToFunctionField (hVU x.prop) a)

private theorem fractionalInclusion_chart (hC : HasCartierCharts I C) (D : CartierDiv X)
    {U : X.Opens} (x : U) :
    ∃ (V : X.affineOpens), x.val ∈ V.1 ∧ V.1 ≤ U ∧
      ∃ b : Γ(X, V.1), I.ideal V = Ideal.span {b} ∧
        Set.range ((fractionalInclusion hC D).app V.1) =
          Set.range (fun s : FractionalSection (D + C) V.1 ↦ b • s) := by
  obtain ⟨T, hxT, a, hspan, ha, hCeq⟩ := hC x.val
  letI : Nonempty T.1 := ⟨⟨x.val, hxT⟩⟩
  obtain ⟨W, hxW, f, hf⟩ := CartierAndWeilDivisors.exists_equation D x.val
  obtain ⟨V, hV, hxV, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x.val ∈ (U ⊓ T.1) ⊓ W from ⟨⟨x.prop, hxT⟩, hxW⟩)
  let V' : X.affineOpens := ⟨V, hV⟩
  let hVT : V' ≤ T := (hle.trans inf_le_left).trans inf_le_right
  refine ⟨V', hxV, (hle.trans inf_le_left).trans inf_le_left,
    X.presheaf.map (homOfLE hVT).op a, ?_⟩
  exact chart_subopen_image hC D hVT a ha hspan hCeq (hle.trans inf_le_right) f hf

omit [IsIntegral X] in
private lemma eq_zero_of_locally_zero {M : X.Modules} {U : X.Opens} (s : Γ(M, U))
    (h : ∀ x : U, ∃ (V : X.Opens) (_ : x.val ∈ V) (e : V ≤ U),
      M.val.map (homOfLE e).op s = 0) : s = 0 := by
  choose V hx hle hz using h
  apply ((underlying X).obj M).eq_of_locally_eq' V U (fun x ↦ homOfLE (hle x))
  · intro x hU
    exact Opens.mem_iSup.mpr ⟨⟨x, hU⟩, hx ⟨x, hU⟩⟩
  · intro x
    exact (hz x).trans (map_zero (M.val.map (homOfLE (hle x)).op).hom).symm

set_option maxHeartbeats 800000 in
private theorem cokernel_annihilated (hC : HasCartierCharts I C) (D : CartierDiv X) :
    IsAnnihilated I (cokernel (fractionalInclusion hC D)) := by
  let f := fractionalInclusion hC D
  let Q := cokernel f
  let p := cokernel.π f
  intro U a ha s
  apply eq_zero_of_locally_zero
  intro x
  obtain ⟨W, hWU, ⟨t, ht⟩, hxW⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp (epi_locallySurjective p) U s x.val x.prop
  change p.app W t = Q.val.map (homOfLE hWU).op s at ht
  obtain ⟨V, hxV, hVW, b, hb, hrange⟩ := fractionalInclusion_chart hC D ⟨x.val, hxW⟩
  let hVU := hVW.trans hWU
  let av := X.presheaf.map (homOfLE hVU).op a
  have hav : av ∈ I.ideal V :=
    (mem_idealSections I a).mp ha V hVU
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hb ▸ hav)
  let tv : FractionalSection (D + C) V.1 :=
    (fractionalModel (D + C)).val.map (homOfLE hVW).op t
  have hpv : p.app V.1 tv = Q.val.map (homOfLE hVU).op s := by
    calc
      p.app V.1 tv = Q.val.map (homOfLE hVW).op (p.app W t) :=
        PresheafOfModules.naturality_apply p.val _ t
      _ = Q.val.map (homOfLE hVU).op s := by
        rw [ht]
        exact (PresheafOfModules.map_comp_apply Q.val (homOfLE hWU).op (homOfLE hVW).op s).symm
  obtain ⟨r, hr⟩ : av • tv ∈ Set.range (f.app V.1) := by
    rw [hrange]
    refine ⟨c • tv, ?_⟩
    change b • (c • tv) = av • tv
    rw [← mul_smul, mul_comm, hc]
  refine ⟨V.1, hxV, hVU, ?_⟩
  rw [Q.val.map_smul, ← hpv, ← p.app_smul]
  change p.app V.1 (av • tv) = 0
  rw [← hr]
  have hw := congrArg (fun j : fractionalModel D ⟶ Q ↦ j.app V.1 r) (cokernel.condition f)
  exact hw

private theorem fractionalInclusion_comp_unit (i : Y ⟶ X) [IsClosedImmersion i]
    (hC : HasCartierCharts i.ker C) (D : CartierDiv X) :
    fractionalInclusion hC D ≫
      (pullbackPushforwardAdjunction i).unit.app (fractionalModel (D + C)) = 0 := by
  let f := fractionalInclusion hC D
  let η := (pullbackPushforwardAdjunction i).unit.app (fractionalModel (D + C))
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext s
  change η.app U.unop (f.app U.unop s) = 0
  apply eq_zero_of_locally_zero
  intro x
  obtain ⟨V, hx, hle, b, hb, hrange⟩ := fractionalInclusion_chart hC D x
  let sv := (fractionalModel D).val.map (homOfLE hle).op s
  obtain ⟨t, ht⟩ : f.app V.1 sv ∈ Set.range
      (fun t : FractionalSection (D + C) V.1 ↦ b • t) := by
    rw [← hrange]
    exact ⟨sv, rfl⟩
  have hb' : b ∈ _root_.Specs.SchemeFoundations.ClosedSubschemes.idealSections i.ker V.1 := by
    rw [ClosedSubschemes.ideal_sections_on_affine i.ker V, hb]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨V.1, hx, hle, ?_⟩
  have hη := (PresheafOfModules.naturality_apply η.val
    (homOfLE hle).op (f.app U.unop s)).symm
  have hf := (PresheafOfModules.naturality_apply f.val (homOfLE hle).op s).symm
  refine hη.trans ?_
  change η.app V.1 ((fractionalModel (D + C)).val.map (homOfLE hle).op (f.app U.unop s)) = 0
  have hf' : (fractionalModel (D + C)).val.map (homOfLE hle).op (f.app U.unop s) =
      f.app V.1 sv := hf
  rw [hf', ← ht, η.app_smul]
  exact closed_pushforward_annihilated i _ _ b hb' _

private theorem fractionalCokernel_iso (i : Y ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] (hC : HasCartierCharts i.ker C) (D : CartierDiv X)
    (hQ : IsCoherent (cokernel (fractionalInclusion hC D))) :
    Nonempty (cokernel (fractionalInclusion hC D) ≅
      (pushforward i).obj ((Scheme.Modules.pullback i).obj (fractionalModel (D + C)))) := by
  let f := fractionalInclusion hC D
  let L := Scheme.Modules.pullback i
  let R := pushforward i
  let adj := pullbackPushforwardAdjunction i
  have hLf : L.map f = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homAddEquiv_zero, Adjunction.homEquiv_unit, adj.unit_naturality]
    exact fractionalInclusion_comp_unit i hC D
  have hπ : IsIso (L.map (cokernel.π f)) := by
    let e := PreservesCokernel.iso L f ≪≫ cokernelIsoOfEq hLf
    have h : L.map (cokernel.π f) ≫ e.hom = cokernel.π (0 : L.obj _ ⟶ L.obj _) := by
      simp [e]
    exact IsIso.of_isIso_fac_right h
  letI := coherent_isQuasicoherent hQ
  letI := closed_unit_isIso i (cokernel f) (cokernel_annihilated hC D)
  exact ⟨asIso (adj.unit.app (cokernel f)) ≪≫ (R.mapIso (asIso (L.map (cokernel.π f)))).symm⟩

end CartierRestriction

open _root_.Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (IsCohomological)
open private rankExact rankMono finrankZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private theorem cohomology_bounded (p : X ⟶ Spec (.of k)) [IsProper p] :
    ∃ n : ℕ, ∀ (M : X.Modules), M.IsQuasicoherent → ∀ q ≥ n, IsZero (HSheaf p M q) := by
  classical
  letI := QuasiCompact.compactSpace_of_compactSpace p
  let cover := X.affineCover.finiteSubcover
  letI : LinearOrder cover.I₀ := LinearOrder.lift' (Fintype.equivFin cover.I₀) (Fintype.equivFin cover.I₀).injective
  let U (i : cover.I₀) : X.Opens := (cover.f i).opensRange
  obtain ⟨cmp, -, -⟩ := AffineCoverCohomology.separatedCoverComparison p U
    cover.iSup_opensRange (fun i ↦ isAffineOpen_opensRange (cover.f i))
  refine ⟨Fintype.card cover.I₀, fun M hM q hq ↦ ?_⟩
  let C := (_root_.Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue p U).obj M
  have hz : IsZero (C.X q) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk p) U M q hq
  exact ((C.sc q).isZero_homology_of_isZero_X₂ hz).of_iso (cmp M hM q)

private lemma euler_truncation (p : X ⟶ Spec (.of k)) (M : X.Modules) (n : ℕ)
    (h : ∀ q ≥ n, IsZero (HSheaf p M q)) :
    eulerCharacteristic p M =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank k (HSheaf p M q) : ℤ) := by
  apply finsum_eq_finsetSum_of_support_subset
  intro q hq
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hn
  exact hq (by simp [finrankZero (h q hn)])

private theorem euler_shortExact (p : X ⟶ Spec (.of k)) [IsProper p]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : IsCoherent S.X₁) (h₂ : IsCoherent S.X₂) (h₃ : IsCoherent S.X₃) :
    eulerCharacteristic p S.X₂ =
      eulerCharacteristic p S.X₁ + eulerCharacteristic p S.X₃ := by
  let T := DerivedSchemeSections.baseCohomologySystem p ⊤
  have hT : IsCohomological T := baseCohomologyIsCohomological p
  let a q := (T.value q).map S.f
  let b q := (T.value q).map S.g
  let r {A B : ModuleCat.{u} k} (f : A ⟶ B) : ℤ := Module.finrank k (LinearMap.range f.hom)
  let d : ℕ → ℤ := fun q ↦ r (T.δ hS q)
  let rank (M : X.Modules) (q : ℕ) : ℤ := Module.finrank k (HSheaf p M q)
  have e₁ (q : ℕ) : rank S.X₁ q = r (a q) + if q = 0 then 0 else d (q - 1) := by
    cases q with
    | zero =>
      letI := hT.mono_zero hS
      simp only [r, a, rankMono]
      rfl
    | succ q =>
      letI : Module.Finite k ((T.value (q + 1)).obj S.X₁) :=
        (ProperCohomologyFiniteness.affineFiniteness p _ h₁ (q + 1)).1
      change (Module.finrank k ((T.value (q + 1)).obj S.X₁) : ℤ) =
        r (a (q + 1)) + if q + 1 = 0 then 0 else d (q + 1 - 1)
      simpa [d, a, r, add_comm] using rankExact (hT.exact₁ hS q)
  have e₂ (q : ℕ) : rank S.X₂ q = r (a q) + r (b q) := by
    letI : Module.Finite k ((T.value q).obj S.X₂) :=
      (ProperCohomologyFiniteness.affineFiniteness p _ h₂ q).1
    change (Module.finrank k ((T.value q).obj S.X₂) : ℤ) = _
    exact rankExact (hT.exact₂ hS q)
  have e₃ (q : ℕ) : rank S.X₃ q = r (b q) + d q := by
    letI : Module.Finite k ((T.value q).obj S.X₃) :=
      (ProperCohomologyFiniteness.affineFiniteness p _ h₃ q).1
    change (Module.finrank k ((T.value q).obj S.X₃) : ℤ) = _
    exact rankExact (hT.exact₃ hS q)
  have pairs (m : ℕ) :
      (∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q * rank S.X₂ q) +
        (-1 : ℤ) ^ m * d m =
      (∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q * rank S.X₁ q) +
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q * rank S.X₃ q) := by
    induction m with
    | zero => simp [e₁, e₂, e₃]; ring
    | succ m ih =>
      simp only [Finset.sum_range_succ (n := m + 1), e₁ (m + 1), e₂ (m + 1),
        e₃ (m + 1), Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ] 
      linear_combination ih
  obtain ⟨n, hn⟩ := cohomology_bounded p
  have hn₁ := hn _ (coherent_isQuasicoherent h₁)
  have hn₂ := hn _ (coherent_isQuasicoherent h₂)
  have hn₃ := hn _ (coherent_isQuasicoherent h₃)
  have hd : d n = 0 := by
    letI : Subsingleton ((T.value (n + 1)).obj S.X₁) :=
      ModuleCat.isZero_iff_subsingleton.mp (hn₁ _ (Nat.le_succ n))
    simpa only [d, r, Int.natCast_eq_zero] using
      Module.finrank_eq_zero_of_subsingleton k (LinearMap.range (T.δ hS n).hom)
  rw [euler_truncation p _ _ (fun q hq ↦ hn₂ q (Nat.le_of_succ_le hq)),
    euler_truncation p _ _ (fun q hq ↦ hn₁ q (Nat.le_of_succ_le hq)),
    euler_truncation p _ _ (fun q hq ↦ hn₃ q (Nat.le_of_succ_le hq))]
  simpa only [hd, mul_zero, add_zero] using pairs n

private theorem euler_add_curve [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : Y ⟶ X) [IsClosedImmersion i] {C : CartierDiv X}
    (hC : HasCartierCharts i.ker C) (D : CartierDiv X) :
    eulerCharacteristic p (associatedModule (D + C)) =
      eulerCharacteristic p (associatedModule D) +
        eulerCharacteristic (i ≫ p) ((Scheme.Modules.pullback i).obj (associatedModule (D + C))) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  let f := fractionalInclusion hC D
  have hD := CartierAndWeilDivisors.associatedLine X D
  have hDC := CartierAndWeilDivisors.associatedLine X (D + C)
  let eD := fractionalModelIso D
  let eDC := fractionalModelIso (D + C)
  have hA := coherent_of_iso eD.symm (line_coherent hD)
  have hB := coherent_of_iso eDC.symm (line_coherent hDC)
  have hQ : IsCoherent (cokernel f) :=
    (CoherentModules.coherent_kernel_cokernel f hA hB).2
  let eQ := (fractionalCokernel_iso i hC D hQ).some ≪≫
    (pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso eDC)
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := ⟨ShortComplex.exact_cokernel f⟩
  have he := euler_shortExact p S hS hA hB hQ
  change eulerCharacteristic p (fractionalModel (D + C)) =
    eulerCharacteristic p (fractionalModel D) + eulerCharacteristic p (cokernel f) at he
  rw [euler_congr p eD, euler_congr p eDC, euler_congr p eQ,
    euler_pushforward i p _ (line_coherent (LineBundles.pullbackIsLineBundle i _ hDC))] at he
  exact he

private theorem euler_unit_curve [IsAlgClosed k] [IsIntegral Y]
    (rr : _root_.Specs.SchemeFoundations.CurveRiemannRoch.RiemannRochStatement.{u})
    (q : Y ⟶ Spec (.of k)) [Smooth q] (hp : IsProjectiveOver q)
    (hd : topologicalKrullDim Y = 1) :
    eulerCharacteristic q (unit Y) = 1 - (genus q : ℤ) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨⟨e, -⟩, hVan, -⟩ := rr k Y q hp hd
  have h₀ : Module.finrank k (HSheaf q (unit Y) 0) = 1 :=
    e.finrank_eq.symm.trans (Module.finrank_self k)
  have hU : IsCoherent (unit Y) := CoherentModules.coherent_structure_sheaf Y
  rw [euler_truncation q (unit Y) 2 (hVan _ (coherent_isQuasicoherent hU))]
  simp [Finset.sum_range_succ, h₀, genus, sub_eq_add_neg]

private def cartierClassHom (X : Scheme.{u}) [IsIntegral X] :
    CartierDiv X →+ CartierPicardSpecs.CartierClassGroup X := by
  letI : (principalCartierHom X).range.Normal := principal_normal X
  exact QuotientAddGroup.mk' _

private lemma class_principal [IsIntegral X] (g : X.functionFieldˣ) :
    cartierClassHom X (principalCartierHom X (Additive.ofMul g)) = 0 := by
  letI : (principalCartierHom X).range.Normal := principal_normal X
  exact (QuotientAddGroup.eq_zero_iff (N := (principalCartierHom X).range) _).mpr
    (AddMonoidHom.mem_range.mpr ⟨Additive.ofMul g, rfl⟩)

private theorem euler_add_smooth_curve [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (rr : _root_.Specs.SchemeFoundations.CurveRiemannRoch.RiemannRochStatement.{u})
    (adj : _root_.Specs.SchemeFoundations.SurfaceAdjunction.AdjunctionStatement.{u})
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd)
    {K : CartierDiv X} (hK : associatedModule K ≅ relativeDifferentialForms p 2)
    {I : X.IdealSheafData} {C : CartierDiv X}
    (hC : IsSmoothIntegralCartierCurve p I C) (D : CartierDiv X) :
    2 * (eulerCharacteristic p (associatedModule (D + C)) -
          eulerCharacteristic p (associatedModule D)) =
      2 * intersectionPairingValue A (divisorClass (D + C)) (divisorClass C) -
        intersectionPairingValue A (divisorClass (K + C)) (divisorClass C) := by
  rcases hC with ⟨hI, hY, hsm, hdim, hcharts⟩
  letI := hY
  let i := I.subschemeι
  let q := i ≫ p
  letI : Smooth q := hsm
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ p))
  have hq : IsProjectiveOver q := by
    obtain ⟨n, j, hj, hw⟩ := hp
    letI := hj
    exact ⟨n, i ≫ j, inferInstance, by rw [Category.assoc, hw]⟩
  have hker : i.ker = I := I.ker_subschemeι
  have hcharts' : HasCartierCharts i.ker C := hker.symm ▸ hcharts
  obtain ⟨hE, E, hErep, -, -, hN, _, _, hdegree⟩ :=
    SurfaceDivisorIntersection.curveRestriction p hp A i hdim
  letI : IsNoetherian I.subscheme := hN
  have hEC : E = C := divisor_eq_of_charts hcharts' hErep
  subst E
  obtain ⟨F, hFrep, ⟨eF⟩⟩ := adj k p hp hd i hdim (hker.symm ▸ hI)
  have hFC : F = C := divisor_eq_of_charts hcharts' hFrep
  subst F
  obtain ⟨e, -⟩ := CartierAndWeilDivisors.associatedTensor X K C
  let eω : (Scheme.Modules.pullback i).obj (associatedModule (K + C)) ≅ relativeDifferentialForms q 1 :=
    (Scheme.Modules.pullback i).mapIso (e.symm ≪≫ LineBundles.tensorIso hK (Iso.refl _)) ≪≫ eF.symm
  obtain ⟨J, ⟨eJ⟩⟩ := CartierPicard.representsLineBundles I.subscheme
    ⟨(Scheme.Modules.pullback i).obj (associatedModule (K + C)),
      LineBundles.pullbackIsLineBundle i _
        (CartierAndWeilDivisors.associatedLine X (K + C))⟩
  have hgenus := ((rr k I.subscheme q hq hdim).2.2 J ⟨eJ ≪≫ eω⟩).1
  have hcan := degree_of_cartier_iso q hdim (hdegree (K + C)).1 eJ
  have hdeg := degree_eq_euler q hdim (hdegree (D + C)).1
  have he := euler_add_curve p i hcharts' D
  have hχ := euler_unit_curve rr q hq hdim
  change eulerCharacteristic p (associatedModule (D + C)) =
    eulerCharacteristic p (associatedModule D) +
      eulerCharacteristic q ((Scheme.Modules.pullback i).obj (associatedModule (D + C))) at he
  omega

/-- Conditional derivation of SUR03 from the frozen curve and adjunction interfaces. -/
theorem riemannRoch_conditional
    (rr : _root_.Specs.SchemeFoundations.CurveRiemannRoch.RiemannRochStatement.{u})
    (diff : SurfaceDivisorsAsDifferences.{u})
    (adj : _root_.Specs.SchemeFoundations.SurfaceAdjunction.AdjunctionStatement.{u}) :
    RiemannRochStatement.{u} := by
  intro k _ _ X _ p _ hp hd
  obtain ⟨hX, hA⟩ := SurfaceDivisorIntersection.surfaceChowExists p hp hd
  letI := hX
  refine ⟨hX, hA, ?_⟩
  intro A D K ⟨hK⟩
  obtain ⟨hsym, b, hb⟩ := SurfaceDivisorIntersection.symmetricBilinear A
  let cl := cartierClassHom X
  have sym (J L : CartierPicardSpecs.CartierClassGroup X) : b J L = b L J :=
    (hb J L).trans ((hsym J L).trans (hb L J).symm)
  let error (J : CartierDiv X) : ℤ :=
    2 * (eulerCharacteristic p (associatedModule J) - eulerCharacteristic p (unit X)) -
      b (cl J) (cl (J - K))
  have step (I : X.IdealSheafData) (C : CartierDiv X)
      (hC : IsSmoothIntegralCartierCurve p I C) (J : CartierDiv X) :
      error (J + C) = error J := by
    have h := euler_add_smooth_curve rr adj p hp A hK hC J
    change 2 * (eulerCharacteristic p (associatedModule (J + C)) -
        eulerCharacteristic p (associatedModule J)) =
      2 * intersectionPairingValue A (cl (J + C)) (cl C) -
        intersectionPairingValue A (cl (K + C)) (cl C) at h
    simp only [← hb, map_add, AddMonoidHom.add_apply] at h
    simp only [error, map_add, map_sub, AddMonoidHom.add_apply, map_sub]
    have hJC := sym (cl C) (cl J)
    have hKC := sym (cl C) (cl K)
    omega
  obtain ⟨I₁, I₂, C₁, C₂, h₁, h₂, g, hg⟩ := diff k X p hp hd D
  let N := C₁ - C₂
  let P := principalCartierHom X (Additive.ofMul g)
  have hDP : N + P = D := by dsimp [N, P]; rw [hg]; abel
  have he : Nonempty (associatedModule D ≅ associatedModule N) := by
    obtain ⟨e, -⟩ := CartierAndWeilDivisors.associatedTensor X N P
    obtain ⟨eP⟩ := CartierPicard.principalIso g
    exact ⟨(hDP ▸ e.symm) ≪≫ LineBundles.tensorIso (Iso.refl _) eP.symm ≪≫
      LineBundles.tensorUnitRight _⟩
  have hcl : cl D = cl N := by
    rw [← hDP, map_add, class_principal g, add_zero]
  have errorDN : error D = error N := by
    simp only [error, euler_congr p he.some, map_sub, hcl]
  have hN : N + C₂ = C₁ := sub_add_cancel _ _
  have hNC := step I₂ C₂ h₂ N
  rw [hN] at hNC
  have hC₁ := step I₁ C₁ h₁ 0
  rw [zero_add] at hC₁
  obtain ⟨e0⟩ := CartierPicard.principalIso (X := X) 1
  have e0' : unit X ≅ associatedModule (0 : CartierDiv X) := by
    simpa using e0
  have error0 : error 0 = 0 := by
    dsimp only [error]
    simp only [← euler_congr p e0', sub_self, map_zero, AddMonoidHom.zero_apply, mul_zero]
  have hz : error D = 0 := errorDN.trans (hNC.symm.trans (hC₁.trans error0))
  change 2 * (eulerCharacteristic p (associatedModule D) - eulerCharacteristic p (unit X)) -
    b (cl D) (cl (D - K)) = 0 at hz
  exact (sub_eq_zero.mp hz).trans (hb _ _)

end
end SchemeFoundations.SurfaceRiemannRoch

universe v8_closure_f52beee1890b63ec_u0
theorem _root_.«SchemeFoundations».«SurfaceRiemannRoch».«riemannRoch» : _root_.«Specs».«SchemeFoundations».«SurfaceRiemannRoch».«RiemannRochStatement».{v8_closure_f52beee1890b63ec_u0} :=
  @_root_.«SchemeFoundations».«SurfaceRiemannRoch».«riemannRoch_conditional».{v8_closure_f52beee1890b63ec_u0} (@_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch».{v8_closure_f52beee1890b63ec_u0}) (@_root_.«SchemeFoundations».«SurfaceDivisorsAsDifferencesOfCurves».«surfaceDivisorsAsDifferences».{v8_closure_f52beee1890b63ec_u0}) (@_root_.«SchemeFoundations».«SurfaceAdjunction».«adjunction».{v8_closure_f52beee1890b63ec_u0})
