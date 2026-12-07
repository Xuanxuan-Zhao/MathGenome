import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupIntersectionFormulas
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupProjectiveLineDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffinePointBlowupExceptionalLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupStrictTransformIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Products

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupProjectiveLineDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.PointBlowupIntersectionFormulas
open Specs.SchemeFoundations.SmoothSurfaceComponents
open Specs.SchemeFoundations.SurfaceDivisorIntersection (RepresentsEffective)
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (homRestrictIso internalHomIso)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open SchemeFoundations.CartierAndWeilDivisors (exists_equation pullbackCartier
  pullbackCartier_equation)
open scoped AlgebraicGeometry

universe u

set_option maxHeartbeats 1300000
set_option linter.style.haveILetI false

namespace SchemeFoundations.PointBlowupIntersectionFormulas

noncomputable section

variable {X Y : Scheme.{u}}

abbrev componentCartier_conditional : componentCartierType.{u} :=
  componentCartierValue

private lemma divisors_eq_of_local_equations [IsIntegral X] {D E : CartierDiv X}
    (h : ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (a : X.functionFieldˣ),
      HasEquation D V a ∧ HasEquation E V a) : D = E := by
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨V, hx, a, hD, hE⟩ := h x.1
  exact (hD ⟨x.1, hx⟩).trans (hE ⟨x.1, hx⟩).symm

private lemma eq_pullbackCartier [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    {D : CartierDiv X} {E : CartierDiv Y} (h : IsPulledBack f D E) :
    E = pullbackCartier f D := by
  apply divisors_eq_of_local_equations
  intro y
  obtain ⟨V, hy, a, ha⟩ := exists_equation D (f y)
  exact ⟨f ⁻¹ᵁ V, hy, _, h V a ha, pullbackCartier_equation f D V a ha⟩

theorem pointPullback_conditional : pointPullbackType.{u} := by
  intro ι X U hU p hp C
  let P (j : ι) : @CartierDiv (U j).toScheme (hU.integral j) →+
      @CartierDiv (blowupOpens U p j).toScheme (C.partition.integral j) :=
    letI := hU.integral j
    letI := C.partition.integral j
    letI := C.dominant j
    pullbackCartier (projection p ∣_ U j)
  refine ⟨AddMonoidHom.pi (fun j ↦ (P j).comp (Pi.evalAddMonoidHom _ j)), ?_, ?_⟩
  · intro D j
    letI := hU.integral j
    letI := C.partition.integral j
    letI := C.dominant j
    exact pullbackCartier_equation (projection p ∣_ U j) (D j)
  · intro D D' h
    funext j
    letI := hU.integral j
    letI := C.partition.integral j
    letI := C.dominant j
    exact (eq_pullbackCartier (projection p ∣_ U j) (h j)).symm

private lemma pullback_lineBundle_of_equations [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] {D : CartierDiv X} {E : CartierDiv Y}
    (h : IsPulledBack f D E) :
    Nonempty ((Scheme.Modules.pullback f).obj (associatedModule D) ≅ associatedModule E) := by
  obtain ⟨P, hP, hL⟩ := SchemeFoundations.CartierAndWeilDivisors.cartierPullback f
  have hPD : P D = pullbackCartier f D := eq_pullbackCartier f (hP D)
  rw [eq_pullbackCartier f h, ← hPD]
  exact hL D

open private effectiveCartier_comap_flat from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly

private lemma uniquely_represents_effective [IsIntegral X] (I : EffectiveCartier X) :
    ∃! D : CartierDiv X, RepresentsEffective I D := by
  obtain ⟨F, hF⟩ := SchemeFoundations.CartierAndWeilDivisors.effectiveToCartier X
  refine ⟨F I, hF I, fun D hD ↦ ?_⟩
  apply divisors_eq_of_local_equations
  intro x
  obtain ⟨U, hx, a, ha, heq⟩ := I.property x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  exact ⟨U.1, hx, _, hD U a ha heq, hF I U a ha heq⟩

theorem effectiveRepresentation_conditional : effectiveRepresentationType.{u} := by
  classical
  intro ι X U hU I
  have hc (j : ι) : IsEffectiveCartier (I.val.comap (U j).ι) :=
    effectiveCartier_comap_flat (U j).ι I.val I.property
  have hr (j : ι) : letI := hU.integral j
      ∃! D : CartierDiv (U j).toScheme, RepresentsEffective ⟨I.val.comap (U j).ι, hc j⟩ D :=
    letI := hU.integral j
    uniquely_represents_effective _
  let D : ComponentCartier hU := fun j ↦ (hr j).exists.choose
  refine ⟨D, fun j ↦ ⟨hc j, (hr j).exists.choose_spec⟩, fun E hE ↦ ?_⟩
  funext j
  exact (hr j).unique (hE j).choose_spec (hr j).exists.choose_spec

open SchemeFoundations.LineBundles (pullbackIsLineBundle pullbackUnitIso)

theorem exceptionalRestrictionTrivial_conditional : exceptionalRestrictionTrivialType.{u} := by
  intro k _ _ X s _ p hp L
  let j := X.fromSpecResidueField p
  let I := pointIdeal p
  let e := exceptionalInclusion p
  let π := projection p
  letI : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp hp
  let a : exceptionalScheme p ⟶ I.subscheme :=
    Specs.SchemeFoundations.SmoothCenterBlowupCharts.p I
  let r : I.subscheme ⟶ Spec (X.residueField p) := inv j.toImage
  have ha : a ≫ I.subschemeι = e ≫ π :=
    (exceptional p).subschemeMap_subschemeι I π (I.le_map_comap π)
  have hj : r ≫ j = I.subschemeι := by
    change inv j.toImage ≫ j = j.imageι
    calc
      _ = inv j.toImage ≫ (j.toImage ≫ j.imageι) :=
        congrArg (fun f ↦ inv j.toImage ≫ f) j.toImage_imageι.symm
      _ = _ := IsIso.inv_hom_id_assoc _ _
  have hfac : (a ≫ r) ≫ j = e ≫ π := by
    rw [Category.assoc, hj, ha]
  have hLine := pullbackIsLineBundle j L.val L.property
  obtain ⟨V, hx, ⟨τ⟩⟩ := hLine (IsLocalRing.closedPoint (X.residueField p))
  have hV : V = ⊤ := by
    apply top_unique
    intro y _
    exact Subsingleton.elim y (IsLocalRing.closedPoint (X.residueField p)) ▸ hx
  subst V
  let f := a ≫ r
  let g := (Spec (X.residueField p)).topIso.inv
  have hgi : g ≫ (⊤ : (Spec (X.residueField p)).Opens).ι = 𝟙 _ := Scheme.toIso_inv_ι _
  let B := (Scheme.Modules.pullback j).obj L.val
  let eB : B ≅ unit (Spec (X.residueField p)) :=
    ((Scheme.Modules.pullbackId _).app B).symm ≪≫
      (Scheme.Modules.pullbackCongr hgi.symm).app B ≪≫
      (Scheme.Modules.pullbackComp g _).symm.app B ≪≫
      (Scheme.Modules.pullback g).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback _).app B).symm ≪≫ τ) ≪≫
      pullbackUnitIso g
  exact ⟨(Scheme.Modules.pullbackCongr hfac.symm).app L.val ≪≫
    (Scheme.Modules.pullbackComp f j).symm.app L.val ≪≫
    (Scheme.Modules.pullback f).mapIso eB ≪≫ pullbackUnitIso f⟩

section DisjointGluing

variable {ι : Type u} {U : ι → X.Opens} (hU : IntegralPartition U)

private def gluedModule (F : ∀ j, (U j).toScheme.Modules) : X.Modules :=
  ∏ᶜ fun j ↦ (Scheme.Modules.pushforward (U j).ι).obj (F j)

private def restrictionComparison (F : ∀ j, (U j).toScheme.Modules) (j : ι) :
    (gluedModule F).restrict (U j).ι ⟶ F j :=
  (Scheme.Modules.restrictFunctor (U j).ι).map (Pi.π _ j) ≫
    (Scheme.Modules.restrictAdjunction (U j).ι).counit.app (F j)

include hU in
private lemma preimage_other_component {j l : ι} (h : j ≠ l)
    (W : X.Opens) (hW : W ≤ U j) : (U l).ι ⁻¹ᵁ W = ⊥ := by
  apply bot_unique
  intro x hx
  have hh : x.1 ∈ U j ⊓ U l := ⟨hW hx, x.2⟩
  rw [disjoint_iff.mp (hU.disjoint h)] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
include hU in
private lemma projection_bijective (F : ∀ j, (U j).toScheme.Modules)
    (j : ι) (W : X.Opens) (hW : W ≤ U j) :
    Function.Bijective ((Pi.π (fun l ↦ (Scheme.Modules.pushforward (U l).ι).obj (F l)) j).app W) := by
  classical
  let Z (l : ι) := (Scheme.Modules.pushforward (U l).ι).obj (F l)
  let G := SheafOfModules.evaluation X.ringCatSheaf (op W)
  let e := PreservesProduct.iso G Z ≪≫ ModuleCat.piIsoPi (fun l ↦ G.obj (Z l))
  have he (a : Γ(gluedModule F, W)) :
      (Pi.π Z j).app W a = e.hom a j := by
    have he' := congrArg (fun g : G.obj (∏ᶜ Z) ⟶ G.obj (Z j) ↦ g a)
      (piComparison_comp_π G Z j)
    change (piComparison G Z ≫ Pi.π _ j) a = _ at he'
    change _ = (piComparison G Z ≫ (ModuleCat.piIsoPi (fun l ↦ G.obj (Z l))).hom ≫
      ModuleCat.ofHom (LinearMap.proj j)) a
    rw [ModuleCat.piIsoPi_hom_ker_subtype, he']
    rfl
  have hsub (l : ι) (hjl : j ≠ l) : Subsingleton (G.obj (Z l)) := by
    change Subsingleton Γ(F l, (U l).ι ⁻¹ᵁ W)
    rw [preimage_other_component hU hjl W hW]
    exact Module.subsingleton Γ((U l).toScheme, ⊥) Γ(F l, ⊥)
  constructor
  · intro a b hab
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    funext l
    by_cases hjl : j = l
    · subst l
      rw [← he, ← he]
      exact hab
    · exact (hsub l hjl).elim _ _
  · intro b
    let v (l : ι) : G.obj (Z l) := if h : j = l then h ▸ b else 0
    refine ⟨e.inv v, ?_⟩
    rw [he]
    have hv : e.hom (e.inv v) = v := by
      change (e.inv ≫ e.hom) v = v
      simp
    rw [hv]
    simp [v]

set_option backward.isDefEq.respectTransparency false in
include hU in
private lemma restrictionComparison_isIso (F : ∀ j, (U j).toScheme.Modules) (j : ι) :
    IsIso (restrictionComparison F j) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  let i := (U j).ι
  let Z (l : ι) := (Scheme.Modules.pushforward (U l).ι).obj (F l)
  have h := projection_bijective hU F j (i ''ᵁ W) ((U j).ι_image_le W)
  have h' : Function.Bijective (((Scheme.Modules.restrictFunctor i).map (Pi.π Z j)).app W) := h
  haveI : IsIso ((Scheme.Modules.restrictAdjunction i).counit.app (F j)) := inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictAdjunction i).counit.app (F j)).app W)).comp h'

open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

include hU in
private lemma isIso_of_component_restrictions {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ j, IsIso ((Scheme.Modules.restrictFunctor (U j).ι).map f)) : IsIso f := by
  apply isIso_of_locally_app
  intro x
  have hx : x ∈ ⨆ j, U j := hU.cover ▸ Opens.mem_top x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  refine ⟨U j, hj, fun W hW ↦ ?_⟩
  let i := (U j).ι
  have eq : i ''ᵁ (i ⁻¹ᵁ W) = W := by
    rw [i.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hW]
  rw [← eq]
  haveI := hf j
  exact inferInstanceAs (IsIso (((Scheme.Modules.restrictFunctor i).map f).app (i ⁻¹ᵁ W)))

private def toGlued {M : X.Modules} {F : ∀ j, (U j).toScheme.Modules}
    (e : ∀ j, M.restrict (U j).ι ≅ F j) : M ⟶ gluedModule F :=
  Pi.lift fun j ↦ ((Scheme.Modules.restrictAdjunction (U j).ι).homEquiv M (F j)) (e j).hom

set_option backward.isDefEq.respectTransparency false in
include hU in
private lemma toGlued_isIso {M : X.Modules} {F : ∀ j, (U j).toScheme.Modules}
    (e : ∀ j, M.restrict (U j).ι ≅ F j) : IsIso (toGlued e) := by
  apply isIso_of_component_restrictions hU
  intro j
  let i := (U j).ι
  let adj := Scheme.Modules.restrictAdjunction i
  have hc : (Scheme.Modules.restrictFunctor i).map (toGlued e) ≫ restrictionComparison F j =
      (e j).hom := by
    dsimp only [restrictionComparison]
    rw [← Functor.map_comp_assoc]
    simp only [toGlued, limit.lift_π, Fan.mk_π_app]
    rw [← adj.homEquiv_counit]
    exact Equiv.symm_apply_apply _ _
  haveI := restrictionComparison_isIso hU F j
  haveI : IsIso ((Scheme.Modules.restrictFunctor i).map (toGlued e) ≫
      restrictionComparison F j) := hc.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (restrictionComparison F j)

set_option backward.isDefEq.respectTransparency false in
include hU in
private lemma isLineBundle_from_components (M : X.Modules)
    (hM : ∀ j, IsLineBundle (M.restrict (U j).ι)) : IsLineBundle M := by
  intro x
  have hx : x ∈ ⨆ j, U j := hU.cover ▸ Opens.mem_top x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  let i := (U j).ι
  obtain ⟨W, hW, ⟨e⟩⟩ := hM j ⟨x, hj⟩
  let V := i ''ᵁ W
  let a := i.isoImage W
  have hw : x ∈ V := ⟨⟨x, hj⟩, hW, rfl⟩
  let g := a.inv ≫ W.ι
  letI : IsOpenImmersion g := IsOpenImmersion.comp _ _
  have hg : g ≫ i = V.ι := i.isoImage_inv_ι W
  refine ⟨V, hw, ⟨?_⟩⟩
  exact ((Scheme.Modules.restrictFunctorCongr hg).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp g i).app M ≪≫
    (Scheme.Modules.restrictFunctorComp a.inv W.ι).app (M.restrict i) ≪≫
    (Scheme.Modules.restrictFunctor a.inv).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso a.inv

private lemma lineBundle_of_iso {M N : X.Modules} (e : M ≅ N)
    (h : IsLineBundle N) : IsLineBundle M := by
  intro x
  obtain ⟨U, hx, ⟨τ⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ τ⟩⟩

private lemma gluedDivisors_iso {D : ComponentCartier hU} {M N : X.Modules}
    (hM : GluesDivisor D M) (hN : GluesDivisor D N) : Nonempty (M ≅ N) := by
  let F (j : ι) : (U j).toScheme.Modules :=
    letI := hU.integral j
    associatedModule (D j)
  let rM (j : ι) : M.restrict (U j).ι ≅ F j :=
    (Scheme.Modules.restrictFunctorIsoPullback (U j).ι).app M ≪≫ (hM.2 j).some
  let rN (j : ι) : N.restrict (U j).ι ≅ F j :=
    (Scheme.Modules.restrictFunctorIsoPullback (U j).ι).app N ≪≫ (hN.2 j).some
  haveI := toGlued_isIso hU rM
  haveI := toGlued_isIso hU rN
  exact ⟨asIso (toGlued rM) ≪≫ (asIso (toGlued rN)).symm⟩

theorem componentLineBundles_conditional : componentLineBundlesType.{u} := by
  intro ι X U hU D
  let F (j : ι) : (U j).toScheme.Modules :=
    letI := hU.integral j
    associatedModule (D j)
  let M := gluedModule F
  let e (j : ι) : M.restrict (U j).ι ≅ F j :=
    @asIso _ _ _ _ (restrictionComparison F j) (restrictionComparison_isIso hU F j)
  have hM : GluesDivisor D M := by
    refine ⟨isLineBundle_from_components hU M (fun j ↦ ?_), fun j ↦ ?_⟩
    · letI := hU.integral j
      exact lineBundle_of_iso (e j) (SchemeFoundations.CartierAndWeilDivisors.associatedLine _ (D j))
    · exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U j).ι).app M).symm ≪≫ e j⟩
  exact ⟨M, hM, fun _ hN ↦ gluedDivisors_iso hU hM hN⟩

end DisjointGluing

theorem pointPullbackLineBundle_conditional : pointPullbackLineBundleType.{u} := by
  intro ι X U hU p hp C D D' hD M N hM hN
  let V := blowupOpens U p
  let π := projection p
  have h : GluesDivisor D' ((Scheme.Modules.pullback π).obj M) := by
    refine ⟨pullbackIsLineBundle π M hM.1, fun j ↦ ?_⟩
    letI := hU.integral j
    letI := C.partition.integral j
    letI := C.dominant j
    let g := π ∣_ U j
    obtain ⟨e⟩ := hM.2 j
    obtain ⟨d⟩ := pullback_lineBundle_of_equations g (hD j)
    refine ⟨(Scheme.Modules.pullbackComp (V j).ι π).app M ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι π (U j)).symm).app M ≪≫
      (Scheme.Modules.pullbackComp g (U j).ι).symm.app M ≪≫
      (Scheme.Modules.pullback g).mapIso e ≪≫ d⟩
  exact gluedDivisors_iso C.partition h hN

open private functionFieldPullback_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

private lemma functionFieldPullback_comp {Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] :
    functionFieldPullback (g ≫ f) = (functionFieldPullback g).comp (functionFieldPullback f) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk (f (g z)))
  intro a
  change _ = functionFieldPullback g (functionFieldPullback f (algebraMap _ _ a))
  calc
    _ = algebraMap (Z.presheaf.stalk z) Z.functionField ((g ≫ f).stalkMap z a) :=
      functionFieldPullback_stalk (g ≫ f) z a
    _ = algebraMap (Z.presheaf.stalk z) Z.functionField
        (g.stalkMap z (f.stalkMap (g z) a)) := by
      exact congrArg (fun h : X.presheaf.stalk (f (g z)) ⟶ Z.presheaf.stalk z ↦
        algebraMap (Z.presheaf.stalk z) Z.functionField (h a)) (Scheme.Hom.stalkMap_comp g f z)
    _ = _ := by
      rw [functionFieldPullback_stalk f (g z), functionFieldPullback_stalk g z]

private lemma functionFieldPullback_id [IsIntegral X] :
    functionFieldPullback (𝟙 X) = RingHom.id X.functionField := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk x)
  intro a
  calc
    _ = algebraMap (X.presheaf.stalk x) X.functionField ((𝟙 X : X ⟶ X).stalkMap x a) :=
      functionFieldPullback_stalk (𝟙 X) x a
    _ = _ := by
      simp
      rfl

private lemma pullbackCartier_comp {Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] (D : CartierDiv X) :
    pullbackCartier g (pullbackCartier f D) = pullbackCartier (g ≫ f) D := by
  apply eq_pullbackCartier
  intro V a ha
  have h := pullbackCartier_equation g (pullbackCartier f D) (f ⁻¹ᵁ V) _
    (pullbackCartier_equation f D V a ha)
  rw [← Scheme.Hom.comp_preimage] at h
  rw [functionFieldPullback_comp]
  exact h

private lemma pullbackCartier_id [IsIntegral X] (D : CartierDiv X) :
    pullbackCartier (𝟙 X) D = D := by
  symm
  apply eq_pullbackCartier
  intro V a ha
  simpa [functionFieldPullback_id] using ha

private lemma pullbackCartier_congr [IsIntegral X] [IsIntegral Y] {f g : Y ⟶ X}
    [IsDominant f] [IsDominant g] (h : f = g) (D : CartierDiv X) :
    pullbackCartier f D = pullbackCartier g D := by
  subst g
  rfl

private def pullbackCartierIso [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsIso f] :
    CartierDiv X ≃+ CartierDiv Y :=
  AddEquiv.ofBijective (pullbackCartier f)
    (Function.bijective_iff_has_inverse.mpr ⟨pullbackCartier (inv f),
      fun D ↦ by rw [pullbackCartier_comp, pullbackCartier_congr (IsIso.inv_hom_id f), pullbackCartier_id],
      fun D ↦ by rw [pullbackCartier_comp, pullbackCartier_congr (IsIso.hom_inv_id f), pullbackCartier_id]⟩)

theorem integralComparison_conditional : integralComparisonType.{u} := by
  classical
  intro ι X _ U hU
  have hu (j : ι) : U j = ⊤ := by
    haveI := hU.integral j
    have hne : (U j : Set X).Nonempty := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (U j).toScheme)
      exact ⟨x.1, x.2⟩
    have ht := (isClopen_iff.mp ⟨hU.closed j, (U j).isOpen⟩).resolve_left hne.ne_empty
    exact SetLike.coe_injective ht
  let x := genericPoint X
  obtain ⟨j₀, hj₀⟩ := Opens.mem_iSup.mp (hU.cover ▸ Opens.mem_top x)
  have hj (j : ι) : j = j₀ := by
    by_contra hn
    have h : Disjoint (U j) (U j₀) := hU.disjoint hn
    have hx : x ∈ U j := hu j ▸ Opens.mem_top x
    have h' : x ∈ U j ⊓ U j₀ := ⟨hx, hj₀⟩
    rw [disjoint_iff.mp h] at h'
    exact h'
  have hIso (j : ι) : IsIso (U j).ι := by
    rw [hu j]
    exact inferInstanceAs (IsIso X.topIso.hom)
  let e (j : ι) : CartierDiv X ≃+ @CartierDiv (U j).toScheme (hU.integral j) :=
    letI := hU.integral j
    letI := hIso j
    pullbackCartierIso (U j).ι
  let r : CartierDiv X ≃+ ComponentCartier hU := {
    toFun := fun D j ↦ e j D
    invFun := fun D ↦ (e j₀).symm (D j₀)
    left_inv := fun D ↦ (e j₀).symm_apply_apply D
    right_inv := fun D ↦ funext fun j ↦ by
      have h := hj j
      subst j
      exact (e j₀).apply_symm_apply (D j₀)
    map_add' := fun D E ↦ funext fun j ↦ (e j).map_add D E }
  have hR (j : ι) (D : CartierDiv X) :
      letI := hU.integral j
      letI := hIso j
      IsPulledBack (U j).ι D (r D j) := by
    letI := hU.integral j
    letI := hIso j
    exact pullbackCartier_equation (U j).ι D
  refine ⟨r, fun j D ↦ ⟨by letI := hIso j; infer_instance, hR j D⟩, fun D M ↦ ?_⟩
  have hL : GluesDivisor (r D) (associatedModule D) := by
    refine ⟨SchemeFoundations.CartierAndWeilDivisors.associatedLine X D, fun j ↦ ?_⟩
    letI := hU.integral j
    letI := hIso j
    exact pullback_lineBundle_of_equations (U j).ι (hR j D)
  constructor
  · intro h
    exact gluedDivisors_iso hU h hL
  · rintro ⟨b⟩
    refine ⟨lineBundle_of_iso b hL.1, fun j ↦ ?_⟩
    exact ⟨(Scheme.Modules.pullback (U j).ι).mapIso b ≪≫ (hL.2 j).some⟩

open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)

private lemma equation_map_app [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    {U : X.Opens} {V : Y.Opens} (hle : V ≤ f ⁻¹ᵁ U) {y : Y} (hy : y ∈ V)
    (a : Γ(X, U)) :
    letI : Nonempty U := ⟨⟨f y, hle hy⟩⟩
    letI : Nonempty V := ⟨⟨y, hy⟩⟩
    functionFieldPullback f (X.germToFunctionField U a) =
      Y.germToFunctionField V (f.appLE U V hle a) := by
  letI : Nonempty U := ⟨⟨f y, hle hy⟩⟩
  letI : Nonempty V := ⟨⟨y, hy⟩⟩
  dsimp only
  rw [← X.algebraMap_germ_eq_germToFunctionField (hle hy),
    ← Y.algebraMap_germ_eq_germToFunctionField hy, functionFieldPullback_stalk]
  congr 1
  have h₁ := f.germ_stalkMap_apply U y (show f y ∈ U from hle hy) a
  have h₂ := Y.presheaf.germ_res_apply (homOfLE hle) y hy (f.app U a)
  exact h₁.trans h₂.symm

private lemma pullback_effective_on_integral [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (I : EffectiveCartier X)
    {D : CartierDiv X} (hD : RepresentsEffective I D) :
    ∃ h : IsEffectiveCartier (imageIdeal I.val f),
      RepresentsEffective ⟨imageIdeal I.val f, h⟩ (pullbackCartier f D) := by
  have local_gen (y : Y) :
      ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (a : Γ(Y, U.1)),
        ∃ ha : a ∈ nonZeroDivisors Γ(Y, U.1),
          (imageIdeal I.val f).ideal U = Ideal.span {a} ∧
          letI : Nonempty U.1 := ⟨⟨y, hy⟩⟩
          HasEquation (pullbackCartier f D) U.1
            (Units.mk0 (Y.germToFunctionField U.1 a) (fun h ↦
              (mem_nonZeroDivisors_iff_ne_zero.mp ha)
                (Y.germToFunctionField_injective U.1 (h.trans (map_zero _).symm)))) := by
    obtain ⟨A, hx, a, ha, hI⟩ := I.property (f y)
    obtain ⟨V, hV, hy, hVA⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ f ⁻¹ᵁ A.1 from hx)
    let B : Y.affineOpens := ⟨V, hV⟩
    letI : Nonempty A.1 := ⟨⟨f y, hx⟩⟩
    letI : Nonempty V := ⟨⟨y, hy⟩⟩
    let b := f.appLE A.1 V hVA a
    have hfield := equation_map_app f hVA hy a
    have haK : X.germToFunctionField A.1 a ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
        (X.germToFunctionField_injective A.1 (h.trans (map_zero _).symm))
    have hb : b ∈ nonZeroDivisors Γ(Y, V) := by
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro hz
      apply haK
      apply (functionFieldPullback f).injective
      calc
        _ = Y.germToFunctionField V b := hfield
        _ = 0 := by rw [hz, map_zero]
        _ = _ := (map_zero _).symm
    refine ⟨B, hy, b, hb, ?_, ?_⟩
    · rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections I.val f A B hVA, hI,
        Ideal.map_span, Set.image_singleton]
    · have he := pullbackCartier_equation f D A.1 _ (hD A a ha hI)
      have heq : Units.map (functionFieldPullback f).toMonoidHom
          (Units.mk0 (X.germToFunctionField A.1 a) haK) =
          Units.mk0 (Y.germToFunctionField V b) (fun h ↦
            (mem_nonZeroDivisors_iff_ne_zero.mp hb)
              (Y.germToFunctionField_injective V (h.trans (map_zero _).symm))) :=
        Units.ext hfield
      intro t
      simpa only [heq] using he ⟨t.1, hVA t.2⟩
  have hc : IsEffectiveCartier (imageIdeal I.val f) := fun y ↦ by
    obtain ⟨U, hy, a, ha, h, _⟩ := local_gen y
    exact ⟨U, hy, a, ha, h⟩
  obtain ⟨E, hE, _⟩ := uniquely_represents_effective ⟨imageIdeal I.val f, hc⟩
  have hEq : pullbackCartier f D = E := by
    apply divisors_eq_of_local_equations
    intro y
    obtain ⟨U, hy, a, ha, h, he⟩ := local_gen y
    letI : Nonempty U.1 := ⟨⟨y, hy⟩⟩
    exact ⟨U.1, hy, _, he, hE U a ha h⟩
  exact ⟨hc, hEq ▸ hE⟩

private lemma effective_of_component_restrictions {ι : Type u} {U : ι → X.Opens}
    (hU : IntegralPartition U) {I : X.IdealSheafData}
    (h : ∀ j, IsEffectiveCartier (I.comap (U j).ι)) : IsEffectiveCartier I := by
  intro x
  have hx : x ∈ ⨆ j, U j := hU.cover ▸ Opens.mem_top x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  let i := (U j).ι
  obtain ⟨V, hxV, b, hb, he⟩ := h j ⟨x, hj⟩
  let W : X.affineOpens := ⟨i ''ᵁ V.1, V.2.image_of_isOpenImmersion i⟩
  let e := i.appIso V.1
  let a := e.inv b
  refine ⟨W, ⟨⟨x, hj⟩, hxV, rfl⟩, a, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_left] at hb ⊢
    intro r hr
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    rw [map_zero]
    apply hb
    have hh := congrArg (fun t ↦ e.hom.hom t) hr
    change e.hom.hom (a * r) = e.hom.hom 0 at hh
    rw [map_mul, map_zero] at hh
    have he : e.hom.hom a = b := by
      change (e.inv ≫ e.hom) b = b
      simp
    rw [he] at hh
    exact hh
  · rw [I.ideal_comap_of_isOpenImmersion i V] at he
    have hmap := congrArg (Ideal.map e.inv.hom) he
    rw [Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).surjective,
      Ideal.map_span, Set.image_singleton] at hmap
    exact hmap

theorem effectivePullback_conditional : effectivePullbackType.{u} := by
  intro ι X U hU p hp C I D D' hD hP
  let π := projection p
  let V := blowupOpens U p
  have hRep : RepresentsOnComponents (imageIdeal I.val π) D' := by
    intro j
    letI := hU.integral j
    letI := C.partition.integral j
    letI := C.dominant j
    obtain ⟨hI, hR⟩ := hD j
    let f := π ∣_ U j
    obtain ⟨hP', hr⟩ := pullback_effective_on_integral f
      ⟨I.val.comap (U j).ι, hI⟩ hR
    have heq : (imageIdeal I.val π).comap (V j).ι =
        imageIdeal (I.val.comap (U j).ι) f := by
      change (I.val.comap π).comap (V j).ι = (I.val.comap (U j).ι).comap f
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        morphismRestrict_ι]
    rw [heq, eq_pullbackCartier f (hP j)]
    exact ⟨hP', hr⟩
  exact ⟨effective_of_component_restrictions C.partition (fun j ↦ (hRep j).choose), hRep⟩


open Specs.SchemeFoundations.SurfaceDivisorIntersection
  (curveRestrictionType IsCurveDegree SurfaceChow divisorClass intersectionPairingValue)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)

private lemma curveDegree_unique {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian C] {q : C ⟶ Spec (.of k)} {M : C.Modules} {m n : ℤ}
    (hm : IsCurveDegree q M m) (hn : IsCurveDegree q M n) : m = n := by
  obtain ⟨_, ⟨s, D, W, hD, hW⟩, hm⟩ := hm
  obtain ⟨_, _, hn⟩ := hn
  exact (hm s D W hD hW).trans (hn s D W hD hW).symm

private theorem pairing_eq_of_curveDegree (hR : curveRestrictionType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X C : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] [IsIntegral C] [IsNoetherian C]
    (t : X ⟶ Spec (.of k)) [Smooth t] (ht : ClassicallyProjective t)
    {hX : topologicalKrullDim X = 2} (A : SurfaceChow t hX)
    (i : C ⟶ X) [IsClosedImmersion i] (hC : topologicalKrullDim C = 1)
    (H : EffectiveCartier X) (hH : H.val = i.ker)
    (E D : CartierDiv X) (hE : RepresentsEffective H E) (n : ℤ)
    (hn : IsCurveDegree (i ≫ t) ((Scheme.Modules.pullback i).obj (associatedModule D)) n) :
    intersectionPairingValue A (divisorClass D) (divisorClass E) = n := by
  obtain ⟨hI, E', hE', _, _, _, _, _, hdeg⟩ := hR t ht A i hC
  obtain ⟨E₀, _, hu⟩ := uniquely_represents_effective ⟨i.ker, hI⟩
  have hH' : H = (⟨i.ker, hI⟩ : EffectiveCartier X) := Subtype.ext hH
  have eq : E = E' := (hu E (hH' ▸ hE)).trans (hu E' hE').symm
  subst E'
  exact curveDegree_unique (hdeg D).1 hn

open private pointIdeal_restrict pointIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents

/-- The affine base change contains all of the exceptional scheme. -/
private theorem exceptional_affine_scheme (p : X) (hp : IsClosed ({p} : Set X)) :
    ∃ (U : X.affineOpens) (hpU : p ∈ U.1),
      let q : U.1.toScheme := ⟨p, hpU⟩
      ∃ (b : blowupScheme q ⟶ blowupScheme p) (e : exceptionalScheme q ≅ exceptionalScheme p),
        IsOpenImmersion b ∧ IsPullback b (projection q) (projection p) U.1.ι ∧
        (exceptional p).comap b = exceptional q ∧
        e.hom ≫ exceptionalInclusion p = exceptionalInclusion q ≫ b := by
  obtain ⟨W, hW, hpW, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top p)
  let U : X.affineOpens := ⟨W, hW⟩
  let q : U.1.toScheme := ⟨p, hpW⟩
  have hj : imageIdeal (pointIdeal p) U.1.ι = pointIdeal q := pointIdeal_restrict U.1 q hp
  have hbase := SchemeFoundations.BlowupUniversalProperty.flatBaseChange (pointIdeal p) U.1.ι
  rw [hj] at hbase
  obtain ⟨M, N, a, G, H, _, _, b, ⟨_, hb⟩, _⟩ := hbase
  haveI : IsOpenImmersion b := MorphismProperty.of_isPullback hb.flip inferInstance
  have hc : (exceptional p).comap b = exceptional q := by
    change ((pointIdeal p).comap (projection p)).comap b =
      (pointIdeal q).comap (projection q)
    rw [← Scheme.IdealSheafData.comap_comp, hb.w, Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun J : U.1.toScheme.IdealSheafData ↦ J.comap (projection q)) hj
  let I := exceptional p
  let f := pullback.snd b I.subschemeι
  have hbaseRange : b.opensRange = projection p ⁻¹ᵁ U.1 := by
    apply SetLike.coe_injective
    change Set.range b = _
    let a := hb.isoPullback.hom
    let g := pullback.fst (projection p) U.1.ι
    have e : b = a ≫ g := hb.isoPullback_hom_fst.symm
    rw [e]
    change Set.range (g ∘ a) = _
    have ha : Set.range a = Set.univ := by
      apply Set.range_eq_univ.mpr
      exact hb.isoPullback.schemeIsoToHomeo.surjective
    rw [Set.range_comp, ha, Set.image_univ]
    simpa only [Scheme.Opens.opensRange_ι] using
      (IsOpenImmersion.range_pullbackFst U.1.ι (projection p))
  have hf : f.opensRange = ⊤ := by
    rw [Scheme.Hom.opensRange_pullbackSnd, hbaseRange]
    apply top_unique
    intro x _
    have hx : exceptionalInclusion p x ∈ (I.support : Set (blowupScheme p)) := by
      rw [← I.range_subschemeι]
      exact ⟨x, rfl⟩
    have hx' : projection p (exceptionalInclusion p x) = p := by
      change exceptionalInclusion p x ∈ (((pointIdeal p).comap (projection p)).support :
        Set (blowupScheme p)) at hx
      rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, pointIdeal_support p hp] at hx
      exact Set.mem_singleton_iff.mp hx
    change projection p (exceptionalInclusion p x) ∈ W
    rw [hx']
    exact hpW
  haveI : IsIso f := isIso_of_isOpenImmersion_of_opensRange_eq_top f hf
  have hc' : (exceptional q).subscheme = (I.comap b).subscheme :=
    congrArg Scheme.IdealSheafData.subscheme hc.symm
  let a := eqToIso hc'
  let e := a ≪≫ I.comapIso b ≪≫ asIso f
  refine ⟨U, hpW, b, e, inferInstance, hb, hc, ?_⟩
  have eqToIso_subschemeι {S : Scheme.{u}} (J K : S.IdealSheafData) (h : J = K) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ K.subschemeι =
        J.subschemeι := by
    subst K
    simp
  have hcomm : a.hom ≫ (I.comap b).subschemeι = exceptionalInclusion q :=
    eqToIso_subschemeι _ _ hc.symm
  simp only [e, Iso.trans_hom, asIso_hom, Category.assoc, f]
  rw [← pullback.condition]
  simp only [Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ b) hcomm

open private kernelSheaf idealModuleIsoKernelSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts

variable {Y : Scheme.{u}}

private lemma kernel_mem_restrict (b : X ⟶ Y) [IsOpenImmersion b]
    (I : Y.IdealSheafData) (V : X.Opens) (a : Γ(Y, b ''ᵁ V)) :
    (b.appIso V).hom a ∈ RingHom.ker ((I.comap b).subschemeι.app V).hom ↔
      a ∈ RingHom.ker (I.subschemeι.app (b ''ᵁ V)).hom := by
  let J := I.comap b
  let i := I.subschemeι
  let j := J.subschemeι
  let c := J.subschemeMap I b (I.le_map_comap b)
  have h := J.subschemeMap_subschemeι I b (I.le_map_comap b)
  have hp : IsPullback j c b i :=
    isPullback_of_isClosedImmersion j i c b h.symm (by simp [J, i, j])
  letI : IsOpenImmersion c := MorphismProperty.of_isPullback hp inferInstance
  have H : c ''ᵁ (j ⁻¹ᵁ V) = i ⁻¹ᵁ b ''ᵁ V :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hp V
  let e : Γ(I.subscheme, i ⁻¹ᵁ b ''ᵁ V) ≅ Γ(J.subscheme, j ⁻¹ᵁ V) :=
    I.subscheme.presheaf.mapIso (eqToIso H).op ≪≫ c.appIso _
  have hh : (b.appIso V).inv ≫ i.app _ = j.app V ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [Scheme.Hom.app_eq_appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      eqToHom_op, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, e,
      Scheme.Hom.appLE_comp_appLE, hp.w]
  have hh' : i.app (b ''ᵁ V) ≫ e.hom = (b.appIso V).hom ≫ j.app V := by
    calc
      _ = (b.appIso V).hom ≫ ((b.appIso V).inv ≫ i.app (b ''ᵁ V)) ≫ e.hom := by simp
      _ = _ := by rw [hh]; simp
  change j.app V ((b.appIso V).hom a) = 0 ↔ i.app (b ''ᵁ V) a = 0
  have hval : e.hom (i.app (b ''ᵁ V) a) = j.app V ((b.appIso V).hom a) :=
    congrArg (fun m ↦ m a) hh'
  rw [← hval]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.hom).injective

set_option backward.isDefEq.respectTransparency false in
private def restrictIdealModuleIso (b : X ⟶ Y) [IsOpenImmersion b] (I : Y.IdealSheafData) :
    (idealModule I).restrict b ≅ idealModule (I.comap b) := by
  let M := kernelSheaf I
  let N := kernelSheaf (I.comap b)
  let f (V : X.Opensᵒᵖ) : (M.restrict b).val.obj V ⟶ N.val.obj V := ModuleCat.ofHom
    (X := (M.restrict b).val.obj V) (Y := N.val.obj V)
    { toFun := fun r ↦ ⟨(b.appIso V.unop).hom r.1, by
        have h := r.2
        change r.1 ∈ RingHom.ker (I.subschemeι.app (b ''ᵁ V.unop)).hom ^ 1 at h
        change (b.appIso V.unop).hom r.1 ∈ RingHom.ker ((I.comap b).subschemeι.app V.unop).hom ^ 1
        rw [pow_one] at h ⊢
        exact (kernel_mem_restrict b I V.unop r.1).mpr h⟩
      map_add' := fun r s ↦ Subtype.ext (map_add (b.appIso V.unop).hom.hom r.1 s.1)
      map_smul' := fun r a ↦ Subtype.ext (by
        let r' : Γ(X, V.unop) := r
        let a' : Γ(Y, b ''ᵁ V.unop) := a.1
        change (b.appIso V.unop).hom.hom ((b.appIso V.unop).inv r' * a') =
          r' * (b.appIso V.unop).hom.hom a'
        rw [map_mul]
        have h : (b.appIso V.unop).hom ((b.appIso V.unop).inv r') = r' := by
          change ((b.appIso V.unop).inv ≫ (b.appIso V.unop).hom) r' = r' 
          simp
        rw [h]) }
  haveI hf (V : X.Opensᵒᵖ) : IsIso (f V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a z h
      apply Subtype.ext
      apply (ConcreteCategory.bijective_of_isIso (b.appIso V.unop).hom).injective
      have he := congrArg Subtype.val h
      exact he
    · intro a
      obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (b.appIso V.unop).hom).surjective a.1
      have h : v ∈ RingHom.ker (I.subschemeι.app (b ''ᵁ V.unop)).hom := by
        apply (kernel_mem_restrict b I V.unop v).mp
        rw [hv]
        have ha := a.2
        change a.1 ∈ RingHom.ker ((I.comap b).subschemeι.app V.unop).hom ^ 1 at ha
        simpa only [pow_one] using ha
      have hv' : v ∈ RingHom.ker (I.subschemeι.app (b ''ᵁ V.unop)).hom ^ 1 := by
        rwa [pow_one]
      let r : (M.restrict b).val.obj V := ⟨v, hv'⟩
      exact ⟨r, Subtype.ext (show (b.appIso V.unop).hom v = a.1 from hv)⟩
  have hMN : M.restrict b ≅ N := by
    refine (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun V ↦ asIso (f V)) (fun V W g ↦ ?_))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change (b.appIso W.unop).hom (Y.presheaf.map (b.opensFunctor.map g.unop).op a.1) =
      X.presheaf.map g ((b.appIso V.unop).hom a.1)
    exact congrArg (fun m ↦ m a.1) (b.appIso_hom_naturality g)
  exact (Scheme.Modules.restrictFunctor b).mapIso (idealModuleIsoKernelSheaf I) ≪≫ hMN ≪≫
    (idealModuleIsoKernelSheaf (I.comap b)).symm

private lemma pullbackDualIdealIso (b : X ⟶ Y) [IsOpenImmersion b] (I : Y.IdealSheafData) :
    Nonempty ((Scheme.Modules.pullback b).obj (dual (idealModule I)) ≅ dual (idealModule (I.comap b))) :=
  ⟨((Scheme.Modules.restrictFunctorIsoPullback b).app _).symm ≪≫
    homRestrictIso b _ _ ≪≫
    internalHomIso (restrictIdealModuleIso b I) (Scheme.Modules.restrictUnitIso b)⟩

theorem exceptionalAffine_conditional : exceptionalAffineType.{u} := by
  intro X p hp
  obtain ⟨U, hpU, b, e, hb, hs, hI, he⟩ := exceptional_affine_scheme p hp
  letI := hb
  refine ⟨U, hpU, b, e, hs, hI, he, ?_⟩
  obtain ⟨d⟩ := pullbackDualIdealIso b (exceptional p)
  let q : U.1.toScheme := ⟨p, hpU⟩
  let j := exceptionalInclusion q
  have h : e.inv ≫ j ≫ b = exceptionalInclusion p := by
    change e.inv ≫ exceptionalInclusion q ≫ b = _
    rw [← he, Iso.inv_hom_id_assoc]
  exact ⟨(Scheme.Modules.pullbackCongr h.symm).app _ ≪≫
    (Scheme.Modules.pullbackComp e.inv _).symm.app _ ≪≫
    (Scheme.Modules.pullback e.inv).mapIso
      ((Scheme.Modules.pullbackComp j b).symm.app _ ≪≫
        (Scheme.Modules.pullback j).mapIso
          (d ≪≫ eqToIso (congrArg (fun I ↦ dual (idealModule I)) hI)))⟩
open private equationOfSection fractional_stalk_of_representative fieldValue_res
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private idealModuleIsoKernelSheaf_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealSection affineIdealEquation)

private lemma neg_hasEquation [IsIntegral X] {D : CartierDiv X} {U : X.Opens}
    {a : X.functionFieldˣ} (h : HasEquation D U a) :
    HasEquation (-D) U a⁻¹ := fun x ↦ by
  change (D.toMul.val ⟨x.1, trivial⟩)⁻¹ = equationClass x.1 a⁻¹
  rw [h x, map_inv]

private lemma effective_fractional_membership [IsIntegral X] (I : EffectiveCartier X)
    {D : CartierDiv X} (hD : RepresentsEffective I D) {U : X.Opens}
    (r : RingHom.ker (I.val.subschemeι.app U).hom) (x : U) :
    InFractionalStalk (-D) x.1 (sectionInField x r.1) := by
  obtain ⟨A, hx, a, ha, hA⟩ := I.property x.1
  letI : Nonempty A.1 := ⟨⟨x.1, hx⟩⟩
  let u := equationOfSection A.1 a (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hu : HasEquation (-D) A.1 u⁻¹ := neg_hasEquation (hD A a ha hA)
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x.1 ∈ (U ⊓ A.1 : X.Opens) from ⟨x.2, hx⟩)
  let B : X.affineOpens := ⟨W, hW⟩
  let i : W ⟶ U := homOfLE (hle.trans inf_le_left)
  let j : W ⟶ A.1 := homOfLE (hle.trans inf_le_right)
  have hker : X.presheaf.map i.op r.1 ∈ I.val.ideal B := by
    have hIeq : I.val.ideal B = RingHom.ker (I.val.subschemeι.app B.1).hom :=
      (congrArg (fun J : X.IdealSheafData ↦ J.ideal B) I.val.ker_subschemeι.symm).trans
        (Scheme.Hom.ker_apply _ _)
    rw [hIeq, RingHom.mem_ker]
    have hh := congrArg (fun f ↦ f r.1) (I.val.subschemeι.c.naturality i.op)
    change I.val.subschemeι.app W (X.presheaf.map i.op r.1) =
      I.val.subscheme.presheaf.map ((Opens.map I.val.subschemeι.base).map i).op
        (I.val.subschemeι.app U r.1) at hh
    rw [hh, show I.val.subschemeι.app U r.1 = 0 from r.2, map_zero]
  have hgen : I.val.ideal B = Ideal.span {X.presheaf.map j.op a} := by
    rw [← I.val.map_ideal (U := B) (V := A) (show B ≤ A from j.le), hA, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hgen] at hker
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hker
  let t := X.presheaf.germ W x.1 hxW c
  have hcl := (hu ⟨x.1, hx⟩).symm
  have hRep := fractional_stalk_of_representative (-D) x.1 u⁻¹ hcl t
  have hEq : sectionInField x r.1 =
      (↑(u⁻¹)⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x.1) X.functionField t := by
    change algebraMap (X.presheaf.stalk x.1) X.functionField (X.presheaf.germ U x.1 x.2 r.1) = _
    rw [← X.presheaf.germ_res_apply i x.1 hxW, hc, map_mul, map_mul,
      X.presheaf.germ_res_apply j x.1 hxW, X.algebraMap_germ_eq_germToFunctionField, inv_inv]
    rfl
  rwa [← hEq] at hRep

set_option backward.isDefEq.respectTransparency false in
private def idealToFractional [IsIntegral X] (I : EffectiveCartier X)
    {D : CartierDiv X} (hD : RepresentsEffective I D) :
    (kernelSheaf I.val).val ⟶ fractionalPresheaf (-D) where
  app V := ModuleCat.ofHom
    (X := (kernelSheaf I.val).val.obj V) (Y := (fractionalPresheaf (-D)).obj V)
    { toFun := fun r ↦
        ⟨⟨fun x ↦ sectionInField x r.1, IsLocallyConstant.of_constant _ fun x y ↦
          sectionInField_eq x y r.1⟩, fun x ↦
            effective_fractional_membership I hD
              ⟨r.1, by
                have hr := r.2
                change r.1 ∈ RingHom.ker (I.val.subschemeι.app V.unop).hom ^ 1 at hr
                simpa only [pow_one] using hr⟩ x⟩
      map_add' := fun r s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ map_add (sectionInField x) r.1 s.1))
      map_smul' := fun r s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ map_mul (sectionInField x) r s.1)) }
  naturality := fun {U V} i ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦
    Subtype.ext (Subtype.ext (funext fun x ↦ fieldValue_res i.unop x r.1)))

set_option backward.isDefEq.respectTransparency false in
private lemma effective_negative_module [IsIntegral X] (I : EffectiveCartier X)
    {D : CartierDiv X} (hD : RepresentsEffective I D) :
    Nonempty (idealModule I.val ≅ associatedModule (-D)) := by
  let h : idealModule I.val ⟶ associatedModule (-D) :=
    (idealModuleIsoKernelSheaf I.val).hom ≫
      (SheafOfModules.fullyFaithfulForget _).preimage
        (idealToFractional I hD ≫ toAssociatedModule (-D))
  have hIso : IsIso h := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U, hx, a, ha, he⟩ := I.property x
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    let f := equationOfSection U.1 a (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    let r := affineIdealEquation I.val U ⟨a, he.symm ▸ Ideal.mem_span_singleton_self a⟩
    let t := idealSection I.val U.1 r
    have ht : IsIso (sectionMap t) := SchemeFoundations.SmoothCenterBlowupCharts.idealModuleFrame
      I.val U a ha he
    obtain ⟨s, hs, hfs⟩ := SchemeFoundations.CartierAndWeilDivisors.fractionalFrame
      X (-D) U.1 f⁻¹ (neg_hasEquation (hD U a ha he))
    have hm : h.app U.1 t = (toAssociatedModule (-D)).app (op U.1) s := by
      change (toAssociatedModule (-D)).app (op U.1)
        ((idealToFractional I hD).app (op U.1) ((idealModuleIsoKernelSheaf I.val).hom.app U.1 t)) = _
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      funext y
      rw [show s.val.val y = (↑(f⁻¹)⁻¹ : X.functionField) from hs y]
      change sectionInField y ((idealModuleIsoKernelSheaf I.val).hom.app U.1 t).1 = _
      rw [show t = idealSection I.val U.1 r from rfl, idealModuleIsoKernelSheaf_section]
      change sectionInField y a = _
      rw [inv_inv]
      exact X.algebraMap_germ_eq_germToFunctionField y.2 a
    refine ⟨U.1, hx, fun V hv ↦ ?_⟩
    let i : V ⟶ U.1 := homOfLE hv
    have h₁ := (isIso_sectionMap_iff t).mp ht V hv
    have h₂ := (isIso_sectionMap_iff _).mp hfs V hv
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    apply (h₁.of_comp_iff _).mp
    have hval (r : Γ(X, V)) :
        h.app V (r • restrictSection i t) = r • restrictSection (M := associatedModule (-D)) i
          ((toAssociatedModule (-D)).app (op U.1) s) := by
      rw [h.app_smul]
      have hn := PresheafOfModules.naturality_apply h.val i.op t
      change h.app V (restrictSection i t) = restrictSection i (h.app U.1 t) at hn
      rw [hn, hm]
    exact (congrArg Function.Bijective (funext hval)).mpr h₂
  exact ⟨@asIso _ _ _ _ h hIso⟩

open SchemeFoundations.LineBundles (pullbackUnitIso tensorIso tensorUnitLeft tensorUnitRight
  tensorAssociator tensorSymmetry dualEvaluation)

private def unitIso_of_top_restriction {M : X.Modules}
    (t : M.restrict (⊤ : X.Opens).ι ≅ unit (⊤ : X.Opens).toScheme) : M ≅ unit X := by
  let g := X.topIso.inv
  let j := (⊤ : X.Opens).ι
  have hj : g ≫ j = 𝟙 _ := Scheme.toIso_inv_ι _
  exact ((Scheme.Modules.pullbackId X).app M).symm ≪≫
    (Scheme.Modules.pullbackCongr hj.symm).app M ≪≫
    (Scheme.Modules.pullbackComp g j).symm.app M ≪≫
    (Scheme.Modules.pullback g).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm ≪≫ t) ≪≫
    pullbackUnitIso g

private lemma associatedZeroIso [IsIntegral X] :
    Nonempty (associatedModule (0 : CartierDiv X) ≅ unit X) := by
  have he : HasEquation (0 : CartierDiv X) ⊤ 1 := by
    intro x
    exact (map_one (equationClass x.1)).symm
  obtain ⟨s, _, h⟩ := SchemeFoundations.CartierAndWeilDivisors.fractionalFrame X 0 ⊤ 1 he
  exact ⟨unitIso_of_top_restriction
    (@asIso _ _ _ _ (sectionMap (M := associatedModule (0 : CartierDiv X)) (U := ⊤)
      ((toAssociatedModule (0 : CartierDiv X)).app (op ⊤) s)) h).symm⟩

private lemma effective_module_iso [IsIntegral X] (I : EffectiveCartier X)
    {D : CartierDiv X} (hD : RepresentsEffective I D) :
    Nonempty (associatedModule D ≅ dual (idealModule I.val)) := by
  let M := associatedModule D
  let N := idealModule I.val
  obtain ⟨b⟩ := effective_negative_module I hD
  obtain ⟨a, _⟩ := SchemeFoundations.CartierAndWeilDivisors.associatedTensor X D (-D)
  obtain ⟨z⟩ := associatedZeroIso (X := X)
  let c : tensor M N ≅ unit X := tensorIso (Iso.refl M) b ≪≫ a ≪≫
    eqToIso (congrArg associatedModule (add_neg_cancel D)) ≪≫ z
  have hN : IsLineBundle N :=
    SchemeFoundations.SmoothCenterBlowupCharts.idealModuleLineBundle I.val I.property
  obtain ⟨v, _, hv⟩ := dualEvaluation X N hN
  let w := @asIso _ _ _ _ v hv
  exact ⟨(tensorUnitLeft M).symm ≪≫
    tensorIso w.symm (Iso.refl M) ≪≫ tensorAssociator _ _ _ ≪≫
    tensorIso (Iso.refl (dual N)) (tensorSymmetry N M ≪≫ c) ≪≫ tensorUnitRight _⟩

theorem effectiveLineBundle_conditional : effectiveLineBundleType.{u} := by
  intro ι X U hU I D M hD hM
  let N := dual (idealModule I.val)
  have hN : GluesDivisor D N := by
    refine ⟨SchemeFoundations.LineBundles.dualIsLineBundle X _
      (SchemeFoundations.SmoothCenterBlowupCharts.idealModuleLineBundle I.val I.property), ?_⟩
    intro j
    letI := hU.integral j
    obtain ⟨hJ, hE⟩ := hD j
    obtain ⟨a⟩ := pullbackDualIdealIso (U j).ι I.val
    obtain ⟨b⟩ := effective_module_iso ⟨I.val.comap (U j).ι, hJ⟩ hE
    exact ⟨a ≪≫ b.symm⟩
  exact gluedDivisors_iso hU hM hN

/-- Compare the full exceptional scheme and its line with those on an affine
neighbourhood, then identify the latter over the ground field. -/
theorem exceptionalProjectiveLine_conditional : exceptionalProjectiveLineType.{u} := by
  intro k _ _ X s _ hX p hp
  obtain ⟨U, hpU, b, e, hb, _, he, ⟨α⟩⟩ := exceptionalAffine_conditional p hp
  let q : U.1.toScheme := ⟨p, hpU⟩
  letI : IsAffine U.1.toScheme := U.2
  haveI : Smooth (U.1.ι ≫ s) := inferInstance
  obtain ⟨hq, hcodim⟩ :=
    AffinePointBlowupExceptionalLine.affineNeighbourhoodCoheight p U hpU hp
  have hq₂ : @Order.coheight U.1.toScheme (specializationOrder U.1.toScheme).toPreorder q = 2 :=
    hcodim.trans (AffinePointBlowupExceptionalLine.closedPointCoheight s hX p hp)
  obtain ⟨A, hA, F, hF, ⟨β⟩⟩ :=
    AffinePointBlowupExceptionalLine.exceptionalLine (U.1.ι ≫ s) q hq hq₂
  refine ⟨A, hA, e.symm ≪≫ F, ?_, ?_⟩
  · calc
      _ = e.inv ≫ exceptionalInclusion q ≫ (projection q ≫ U.1.ι) ≫ s := by
        change (e.inv ≫ F.hom) ≫ _ = _
        simp only [Category.assoc, hF]
      _ = e.inv ≫ (exceptionalInclusion q ≫ b) ≫ projection p ≫ s := by
        rw [← hb.w]
        simp only [Category.assoc]
      _ = _ := by rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
  · exact ⟨α ≪≫ (Scheme.Modules.pullback e.inv).mapIso β ≪≫
      (Scheme.Modules.pullbackComp e.inv F.hom).app _⟩

open Specs.SchemeFoundations.PointBlowupProjectiveLineDegree
  (projectiveLineGeometryType projectiveLineDegreesType curveDegreeTransportType)
open Specs.SchemeFoundations.RelativeProj (relativeProj)

private theorem curveDegree_of_moduleIso
    (hTransport : curveDegreeTransportType.{u}) {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C] {q : C ⟶ Spec (.of k)}
    {M N : C.Modules} {n : ℤ} (i : M ≅ N) (hd : IsCurveDegree q M n) :
    IsCurveDegree q N n :=
  hTransport q q (Iso.refl C) (Category.id_comp q) M N
    ⟨i.symm ≪≫ ((Scheme.Modules.pullbackId C).app M).symm⟩ n hd

theorem exceptionalDegrees_conditional
    (hDegrees : projectiveLineDegreesType.{u}) (hTransport : curveDegreeTransportType.{u}) :
    exceptionalDegreesType.{u} := by
  intro k _ _ X s _ hX p hp
  obtain ⟨A, hA, F, hF, ⟨i⟩⟩ := exceptionalProjectiveLine_conditional s hX p hp
  let P := relativeProj (Spec (.of k)) A.algebra
  obtain ⟨hI, hN, hDual, hUnit⟩ := hDegrees A hA
  letI : IsIntegral P.left := hI
  letI : IsNoetherian P.left := hN
  letI : IsIntegral (exceptionalScheme p) := IsIntegral.of_isIso F.inv
  letI : IsNoetherian (exceptionalScheme p) :=
    { toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion F.hom
      toCompactSpace := F.hom.homeomorph.symm.compactSpace }
  refine ⟨inferInstance, inferInstance, hTransport _ P.hom F hF _ _ ⟨i⟩ (-1) hDual, ?_⟩
  intro L
  obtain ⟨j⟩ := exceptionalRestrictionTrivial_conditional s p hp L
  exact hTransport _ P.hom F hF _ _
    ⟨j ≪≫ (SchemeFoundations.LineBundles.pullbackUnitIso F.hom).symm⟩ 0 hUnit

theorem projectiveIntersections_conditional
    (hGeometry : projectiveLineGeometryType.{u}) (hDegrees : projectiveLineDegreesType.{u})
    (hTransport : curveDegreeTransportType.{u}) :
    projectiveIntersectionsType.{u} := by
  intro k _ _ X s _ hX p hp
  dsimp only
  intro _ _ _ _ _ hProjective hB A H hH E D D₀ hE hD
  let C := exceptionalScheme p
  let e := exceptionalInclusion p
  let π := projection p
  let t := π ≫ s
  let q := e ≫ t
  obtain ⟨P, hP, F, _, _⟩ := exceptionalProjectiveLine_conditional s hX p hp
  have hPDim : topologicalKrullDim (relativeProj (Spec (.of k)) P.algebra).left = 1 := by
    rw [← hP]
    exact (hGeometry k).2.2
  have hDim : topologicalKrullDim C = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq F.hom F.hom.homeomorph.isHomeomorph).trans hPDim
  obtain ⟨hInt, hNoeth, hNegative, hZero⟩ :=
    exceptionalDegrees_conditional hDegrees hTransport s hX p hp
  letI : IsIntegral C := hInt
  letI : IsNoetherian C := hNoeth
  letI : IsClosedImmersion e :=
    inferInstanceAs (IsClosedImmersion (exceptional p).subschemeι)
  have hKer : H.val = e.ker := hH.trans (exceptional p).ker_subschemeι.symm
  have hPair := pairing_eq_of_curveDegree
    SchemeFoundations.SurfaceDivisorIntersection.curveRestriction t hProjective A e hDim H hKer E
  obtain ⟨i⟩ := effective_module_iso H hE
  let j : associatedModule E ≅ dual (idealModule (exceptional p)) :=
    i ≪≫ eqToIso (congrArg (fun J ↦ dual (idealModule J)) hH)
  have hNeg : IsCurveDegree q ((Scheme.Modules.pullback e).obj (associatedModule E)) (-1) :=
    curveDegree_of_moduleIso hTransport ((Scheme.Modules.pullback e).mapIso j.symm) (by
      simpa only [q, t, Category.assoc] using hNegative)
  let L : LineBundle X := ⟨associatedModule D₀,
    SchemeFoundations.CartierAndWeilDivisors.associatedLine X D₀⟩
  obtain ⟨jD⟩ := pullback_lineBundle_of_equations π hD
  have hZero' : IsCurveDegree q ((Scheme.Modules.pullback (e ≫ π)).obj L.val) 0 := by
    simpa only [q, t, Category.assoc] using hZero L
  have hPull : IsCurveDegree q ((Scheme.Modules.pullback e).obj (associatedModule D)) 0 :=
    curveDegree_of_moduleIso hTransport
      ((Scheme.Modules.pullbackComp e π).symm.app L.val ≪≫ (Scheme.Modules.pullback e).mapIso jD)
      hZero'
  exact ⟨hPair E hE (-1) hNeg, hPair D hE 0 hPull⟩

/-- A generator remains regular after restricting to a nonempty affine open
of an integral scheme. -/
private lemma restrict_cartier_generator [IsIntegral X] (J : X.IdealSheafData)
    {U V : X.affineOpens} (hVU : V ≤ U) {x : X} (hx : x ∈ V.1)
    {a : Γ(X, U.1)} (ha : a ∈ nonZeroDivisors Γ(X, U.1))
    (hJa : J.ideal U = Ideal.span {a}) :
    let b := X.presheaf.map (homOfLE (show V.1 ≤ U.1 from hVU)).op a
    b ∈ nonZeroDivisors Γ(X, V.1) ∧ J.ideal V = Ideal.span {b} := by
  letI : Nonempty V.1 := ⟨⟨x, hx⟩⟩
  letI : Nonempty U.1 := ⟨⟨x, hVU hx⟩⟩
  let b := X.presheaf.map (homOfLE (show V.1 ≤ U.1 from hVU)).op a
  change b ∈ nonZeroDivisors Γ(X, V.1) ∧ J.ideal V = Ideal.span {b}
  constructor
  · rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
    intro hb
    apply ha
    apply X.germToFunctionField_injective U.1
    have he : X.germToFunctionField V.1 b = X.germToFunctionField U.1 a := by
      rw [← X.algebraMap_germ_eq_germToFunctionField hx,
        ← X.algebraMap_germ_eq_germToFunctionField (hVU hx)]
      exact congrArg _ (X.presheaf.germ_res_apply (homOfLE (show V.1 ≤ U.1 from hVU)) x hx a)
    simpa only [hb, map_zero] using he.symm
  · rw [← J.map_ideal hVU, hJa, Ideal.map_span, Set.image_singleton]
    rfl

/-- Multiplication by a power of an effective ideal corresponds to addition
of the same multiple of its signed Cartier divisor. -/
private lemma cartier_eq_of_effective_mul_pow [IsIntegral X] (J K H : EffectiveCartier X)
    (T D E : CartierDiv X) (hT : RepresentsEffective J T)
    (hD : RepresentsEffective K D) (hE : RepresentsEffective H E) (m : ℕ)
    (h : ∀ V : X.affineOpens, J.val.ideal V = K.val.ideal V * H.val.ideal V ^ m) :
    T = D + m • E := by
  apply divisors_eq_of_local_equations
  intro x
  obtain ⟨A, hxA, a, ha, hA⟩ := K.property x
  obtain ⟨B, hxB, b, hb, hB⟩ := H.property x
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ A.1 ⊓ B.1 from ⟨hxA, hxB⟩)
  let V : X.affineOpens := ⟨W, hW⟩
  let vA : V ≤ A := hle.trans inf_le_left
  let vB : V ≤ B := hle.trans inf_le_right
  let a' := X.presheaf.map (homOfLE (show V.1 ≤ A.1 from vA)).op a
  let b' := X.presheaf.map (homOfLE (show V.1 ≤ B.1 from vB)).op b
  obtain ⟨ha', hKa'⟩ := restrict_cartier_generator K.val vA hxW ha hA
  obtain ⟨hb', hHb'⟩ := restrict_cartier_generator H.val vB hxW hb hB
  letI : Nonempty V.1 := ⟨⟨x, hxW⟩⟩
  have hab : a' * b' ^ m ∈ nonZeroDivisors Γ(X, V.1) :=
    mul_mem ha' (pow_mem hb' m)
  have hJab : J.val.ideal V = Ideal.span {a' * b' ^ m} := by
    rw [h V, hKa', hHb', Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  let α := equationOfSection V.1 a' (mem_nonZeroDivisors_iff_ne_zero.mp ha')
  let β := equationOfSection V.1 b' (mem_nonZeroDivisors_iff_ne_zero.mp hb')
  let γ := equationOfSection V.1 (a' * b' ^ m) (mem_nonZeroDivisors_iff_ne_zero.mp hab)
  have he : γ = α * β ^ m := by
    apply Units.ext
    change X.germToFunctionField V.1 (a' * b' ^ m) =
      X.germToFunctionField V.1 a' * X.germToFunctionField V.1 b' ^ m
    rw [map_mul, map_pow]
  have hTD : HasEquation T V.1 γ := hT V (a' * b' ^ m) hab hJab
  have hDD : HasEquation D V.1 α := hD V a' ha' hKa'
  have hED : HasEquation E V.1 β := hE V b' hb' hHb'
  refine ⟨V.1, hxW, α * β ^ m, he ▸ hTD, ?_⟩
  intro y
  change D.toMul.val ⟨y.1, trivial⟩ * E.toMul.val ⟨y.1, trivial⟩ ^ m =
    equationClass y.1 (α * β ^ m)
  rw [hDD y, hED y, map_mul, map_pow]

theorem totalTransform_conditional : totalTransformType.{u} := by
  intro k _ _ X s _ hX U hU _ p hp C I D T E hD hT hE
  obtain ⟨m, hm, hK, hIdeal⟩ :=
    SchemeFoundations.PointBlowupStrictTransformIdeal.totalTransform s hX p hp I
  let J := I.val.comap (projection p)
  let K := strictTransformIdeal p I.val
  let H := exceptional p
  let V := blowupOpens U p
  have hK' : IsEffectiveCartier K := hK
  obtain ⟨D', hD', _⟩ :=
    effectiveRepresentation_conditional V C.partition ⟨K, hK'⟩
  have hRepT : RepresentsOnComponents J T :=
    (effectivePullback_conditional U hU p hp C I D T hD hT).2
  have hProd (j : irreducibleComponents X) (W : (V j).toScheme.affineOpens) :
      (J.comap (V j).ι).ideal W =
        (K.comap (V j).ι).ideal W * (H.comap (V j).ι).ideal W ^ m := by
    let f := (V j).ι
    let A : (blowupScheme p).affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
    have hWA : W.1 ≤ f ⁻¹ᵁ A.1 := (f.preimage_image_eq W.1).ge
    change (imageIdeal J f).ideal W =
      (imageIdeal K f).ideal W * (imageIdeal H f).ideal W ^ m
    rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections J f A W hWA,
      SchemeFoundations.BlowupOfIdeal.imageIdealSections K f A W hWA,
      SchemeFoundations.BlowupOfIdeal.imageIdealSections H f A W hWA,
      hIdeal A, Ideal.map_mul, Ideal.map_pow]
    rfl
  refine ⟨m, D', hm, hK', hD', ?_, ?_⟩
  · funext j
    letI := C.partition.integral j
    obtain ⟨hJj, hTj⟩ := hRepT j
    obtain ⟨hKj, hDj⟩ := hD' j
    obtain ⟨hHj, hEj⟩ := hE j
    change T j = D' j + m • E j
    exact cartier_eq_of_effective_mul_pow ⟨_, hJj⟩ ⟨_, hKj⟩ ⟨_, hHj⟩
      (T j) (D' j) (E j) hTj hDj hEj m (hProd j)
  · intro j hj
    letI := C.partition.integral j
    obtain ⟨hJj, hTj⟩ := hRepT j
    obtain ⟨hKj, hDj⟩ := hD' j
    have hEq : J.comap (V j).ι = K.comap (V j).ι := by
      apply Scheme.IdealSheafData.ext
      funext W
      rw [hProd j W, (C.unaffected j hj).2.2]
      change _ * (⊤ : Ideal Γ((V j).toScheme, W.1)) ^ m = _
      rw [← Ideal.one_eq_top, one_pow, mul_one]
    have hEffEq : (⟨_, hJj⟩ : EffectiveCartier (V j).toScheme) = ⟨_, hKj⟩ :=
      Subtype.ext hEq
    have hTj' : RepresentsEffective ⟨_, hKj⟩ (T j) := hEffEq ▸ hTj
    exact (uniquely_represents_effective ⟨_, hKj⟩).unique hDj hTj'

end

end SchemeFoundations.PointBlowupIntersectionFormulas

universe v8_closure_11a6e429944dafcf_u0
abbrev _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentCartier» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentCartierType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentCartier_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentLineBundles» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentLineBundlesType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«componentLineBundles_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveLineBundle» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveLineBundleType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveLineBundle_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectivePullback» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectivePullbackType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectivePullback_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveRepresentation» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveRepresentationType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«effectiveRepresentation_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalAffine» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalAffineType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalAffine_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalDegrees» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalDegreesType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalDegrees_conditional».{v8_closure_11a6e429944dafcf_u0} (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineDegrees».{v8_closure_11a6e429944dafcf_u0}) (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«curveDegreeTransport».{v8_closure_11a6e429944dafcf_u0})
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalProjectiveLine» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalProjectiveLineType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalProjectiveLine_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalRestrictionTrivial» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalRestrictionTrivialType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«exceptionalRestrictionTrivial_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«integralComparison» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«integralComparisonType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«integralComparison_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullback» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullbackType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullback_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullbackLineBundle» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullbackLineBundleType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«pointPullbackLineBundle_conditional».{v8_closure_11a6e429944dafcf_u0}
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«projectiveIntersections» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«projectiveIntersectionsType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«projectiveIntersections_conditional».{v8_closure_11a6e429944dafcf_u0} (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineGeometry».{v8_closure_11a6e429944dafcf_u0}) (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineDegrees».{v8_closure_11a6e429944dafcf_u0}) (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«curveDegreeTransport».{v8_closure_11a6e429944dafcf_u0})
theorem _root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«totalTransform» : _root_.«Specs».«SchemeFoundations».«PointBlowupIntersectionFormulas».«totalTransformType».{v8_closure_11a6e429944dafcf_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupIntersectionFormulas».«totalTransform_conditional».{v8_closure_11a6e429944dafcf_u0}
