import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAmbientCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import Mathlib.CategoryTheory.Adjunction.Mates

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.ConormalAmbientCharts
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalAffineSections
open scoped AlgebraicGeometry

namespace SchemeFoundations.ConormalAffineSections

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 1024

variable {X Y T X' Y' Z P S : Scheme.{u}}

private abbrev pull (f : X ⟶ Y) := Scheme.Modules.pullback f

private def transportSection {M : X.Modules} {U V : X.Opens} (h : U = V) :
    Γ(M, U) → Γ(M, V) :=
  M.presheaf.map (eqToHom h.symm).op

@[simp] private lemma transportSection_rfl {M : X.Modules} {U : X.Opens}
    (m : Γ(M, U)) : transportSection rfl m = m := by
  simp [transportSection]

private lemma transportSection_comp {M : X.Modules} {U V W : X.Opens}
    (h : U = V) (k : V = W) (m : Γ(M, U)) :
    transportSection k (transportSection h m) = transportSection (h.trans k) m := by
  subst V W
  simp

@[simp] private lemma app_transportSection {M N : X.Modules} (a : M ⟶ N)
    {U V : X.Opens} (h : U = V) (m : Γ(M, U)) :
    a.app V (transportSection h m) = transportSection h (a.app U m) := by
  subst V
  simp

private def pullSectionTo (f : X ⟶ Y) (M : Y.Modules) {U : Y.Opens} {V : X.Opens}
    (h : f ⁻¹ᵁ U = V) (m : Γ(M, U)) : Γ((pull f).obj M, V) :=
  transportSection h (pullSection f M U m)

@[simp] private lemma pullSectionTo_rfl (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (m : Γ(M, U)) : pullSectionTo f M rfl m = pullSection f M U m := by
  simp [pullSectionTo]

@[simp] private lemma app_inv_hom {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (m : Γ(M, U)) : e.inv.app U (e.hom.app U m) = m :=
  congrArg (fun a : M ⟶ M => a.app U m) e.hom_inv_id

@[simp] private lemma app_hom_inv {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (n : Γ(N, U)) : e.hom.app U (e.inv.app U n) = n :=
  congrArg (fun a : N ⟶ N => a.app U n) e.inv_hom_id

private def restrictSectionTo (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (h : j ⁻¹ᵁ U = V) (m : Γ(M, U)) :
    Γ(M.restrict j, V) :=
  transportSection h (((Scheme.Modules.restrictAdjunction j).unit.app M).app U m)

private lemma restrict_map_sectionTo (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (a : M ⟶ N)
    {U : Y.Opens} {V : X.Opens} (h : j ⁻¹ᵁ U = V) (m : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctor j).map a).app V (restrictSectionTo j M h m) =
      restrictSectionTo j N h (a.app U m) := by
  simp only [restrictSectionTo, app_transportSection]
  congr 1
  exact (congrArg (fun b : M ⟶ _ => b.app U m)
    ((Scheme.Modules.restrictAdjunction j).unit.naturality a)).symm

private lemma pull_map_sectionTo (f : X ⟶ Y) {M N : Y.Modules} (a : M ⟶ N)
    {U : Y.Opens} {V : X.Opens} (h : f ⁻¹ᵁ U = V) (m : Γ(M, U)) :
    ((pull f).map a).app V (pullSectionTo f M h m) =
      pullSectionTo f N h (a.app U m) := by
  simp only [pullSectionTo, app_transportSection]
  congr 1
  exact (congrArg (fun b : M ⟶ _ => b.app U m)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)).symm

private lemma pull_comp_section (f : X ⟶ Y) (g : Y ⟶ T) (M : T.Modules)
    (U : T.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app (f ⁻¹ᵁ g ⁻¹ᵁ U)
      (pullSection (f ≫ g) M U m) =
      pullSection f ((pull g).obj M) (g ⁻¹ᵁ U) (pullSection g M U m) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  rw [Adjunction.comp_unit_app] at h
  have he := congrArg (fun a : M ⟶ _ => a.app U m) h
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforward_map_app] at he
  exact he.symm

private lemma pull_comp_sectionTo (f : X ⟶ Y) (g : Y ⟶ T) (M : T.Modules)
    {U : T.Opens} {V : Y.Opens} {W : X.Opens} (h : g ⁻¹ᵁ U = V) (k : f ⁻¹ᵁ V = W)
    (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app W
      (pullSectionTo (f ≫ g) M ((congrArg (fun V => f ⁻¹ᵁ V) h).trans k) m) =
      pullSectionTo f ((pull g).obj M) k (pullSectionTo g M h m) := by
  subst V W
  simp only [pullSectionTo, transportSection_rfl]
  exact pull_comp_section f g M U m

private lemma pull_congr_sectionTo {f g : X ⟶ Y} (h : f = g) (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (hf : f ⁻¹ᵁ U = V) (hg : g ⁻¹ᵁ U = V)
    (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackCongr h).app M).hom.app V (pullSectionTo f M hf m) =
      pullSectionTo g M hg m := by
  subst g
  simp [Scheme.Modules.pullbackCongr]

private lemma restrict_to_pull_sectionTo (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (h : j ⁻¹ᵁ U = V) (m : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom.app V
      (restrictSectionTo j M h m) = pullSectionTo j M h m := by
  subst V
  simp only [restrictSectionTo, pullSectionTo, transportSection_rfl]
  exact congrArg (fun a : M ⟶ _ => a.app U m)
    (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j) M)

private def restrictPullbackSquare (f : X ⟶ Y) (g : X' ⟶ Y') (j : X' ⟶ X)
    (k : Y' ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k] (h : j ≫ f = g ≫ k)
    (M : Y.Modules) : ((pull f).obj M).restrict j ≅ (pull g).obj (M.restrict k) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫
    (Scheme.Modules.pullbackComp j f).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp g k).symm.app M ≪≫
    (pull g).mapIso ((Scheme.Modules.restrictFunctorIsoPullback k).symm.app M)

set_option maxHeartbeats 500000 in
private lemma restrictPullbackSquare_section (f : X ⟶ Y) (g : X' ⟶ Y')
    (j : X' ⟶ X) (k : Y' ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (h : j ≫ f = g ≫ k) (M : Y.Modules) {U : Y.Opens} {V : Y'.Opens} {W : X'.Opens}
    (hj : j ⁻¹ᵁ f ⁻¹ᵁ U = W) (hk : k ⁻¹ᵁ U = V) (hg : g ⁻¹ᵁ V = W)
    (m : Γ(M, U)) :
    (restrictPullbackSquare f g j k h M).hom.app W
      (restrictSectionTo j ((pull f).obj M) hj (pullSection f M U m)) =
      pullSectionTo g (M.restrict k) hg (restrictSectionTo k M hk m) := by
  let M' := (pull f).obj M
  let e₁ := (Scheme.Modules.restrictFunctorIsoPullback j).app M'
  let e₂ := (Scheme.Modules.pullbackComp j f).app M
  let e₃ := (Scheme.Modules.pullbackCongr h).app M
  let e₄ := (Scheme.Modules.pullbackComp g k).app M
  let ek := (Scheme.Modules.restrictFunctorIsoPullback k).app M
  let e₅ := (pull g).map ek.inv
  let sf := pullSection f M U m
  let sk := restrictSectionTo k M hk m
  let hl : (j ≫ f) ⁻¹ᵁ U = W := hj
  let hr : (g ≫ k) ⁻¹ᵁ U = W :=
    (congrArg (fun V => g ⁻¹ᵁ V) hk).trans hg
  have h₁ : e₁.hom.app W (restrictSectionTo j M' hj sf) = pullSectionTo j M' hj sf :=
    restrict_to_pull_sectionTo j M' hj sf
  have h₂ : e₂.hom.app W (pullSectionTo j M' hj sf) = pullSectionTo (j ≫ f) M hl m := by
    have he := pull_comp_sectionTo j f M rfl hj m
    rw [pullSectionTo_rfl] at he
    exact (congrArg (e₂.hom.app W) he.symm).trans (app_hom_inv e₂ W _)
  have h₃ : e₃.hom.app W (pullSectionTo (j ≫ f) M hl m) =
      pullSectionTo (g ≫ k) M hr m :=
    pull_congr_sectionTo h M hl hr m
  have h₄ : e₄.inv.app W (pullSectionTo (g ≫ k) M hr m) =
      pullSectionTo g ((pull k).obj M) hg (pullSectionTo k M hk m) :=
    pull_comp_sectionTo g k M hk hg m
  have h₅ : e₅.app W (pullSectionTo g ((pull k).obj M) hg (pullSectionTo k M hk m)) =
      pullSectionTo g (M.restrict k) hg sk := calc
    _ = e₅.app W (pullSectionTo g ((pull k).obj M) hg (ek.hom.app V sk)) :=
      congrArg (fun x => e₅.app W (pullSectionTo g ((pull k).obj M) hg x))
        (restrict_to_pull_sectionTo k M hk m).symm
    _ = pullSectionTo g (M.restrict k) hg (ek.inv.app V (ek.hom.app V sk)) :=
      pull_map_sectionTo g ek.inv hg _
    _ = _ := congrArg (pullSectionTo g (M.restrict k) hg) (app_inv_hom ek V sk)
  change e₅.app W (e₄.inv.app W (e₃.hom.app W (e₂.hom.app W
    (e₁.hom.app W (restrictSectionTo j M' hj sf))))) = _
  rw [h₁, h₂, h₃, h₄, h₅]

private lemma restrictSectionTo_eq (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    {U : Y.Opens} {W : X.Opens} (h : j ⁻¹ᵁ U = W) (e : j ''ᵁ W = U) (m : Γ(M, U)) :
    restrictSectionTo j M h m = (M.restrictAppIso j W).inv (transportSection e.symm m) := by
  subst W
  simp only [restrictSectionTo, transportSection_rfl, Scheme.Modules.restrictAdjunction_unit_app_app]
  rfl

private lemma restrictSectionTo_comp (j : X ⟶ Y) (k : Y ⟶ T)
    [IsOpenImmersion j] [IsOpenImmersion k] (M : T.Modules)
    {U : T.Opens} {V : Y.Opens} {W : X.Opens}
    (hj : j ⁻¹ᵁ V = W) (hk : k ⁻¹ᵁ U = V) (ej : j ''ᵁ W = V) (ek : k ''ᵁ V = U)
    (m : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorComp j k).hom.app M).app W
      (restrictSectionTo (j ≫ k) M ((congrArg (fun V => j ⁻¹ᵁ V) hk).trans hj) m) =
    restrictSectionTo j (M.restrict k) hj (restrictSectionTo k M hk m) := by
  have e : (j ≫ k) ''ᵁ W = U := by simp [ej, ek]
  rw [restrictSectionTo_eq _ _ _ e, restrictSectionTo_eq _ _ _ ej,
    restrictSectionTo_eq _ _ _ ek]
  simp only [Scheme.Modules.restrictFunctorComp_hom_app_app]
  change transportSection (Scheme.Hom.comp_image j k W) (transportSection e.symm m) =
    transportSection (congrArg (fun V => k ''ᵁ V) ej.symm)
      (transportSection ek.symm m)
  rw [transportSection_comp, transportSection_comp]

private lemma chartSections_inv_apply {X : Scheme.{u}} (U : X.affineOpens)
    (M : X.Modules) (m : Γ(M, U.1)) :
    (chartSections U M).inv m =
      restrictSectionTo U.2.fromSpec M U.2.fromSpec_preimage_self m := by
  rw [restrictSectionTo_eq _ _ _ (chartImageTop U)]
  rfl

private lemma preimage_top (f : X ⟶ Y) : f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ := by simp

variable {Z P : Scheme.{u}}

private abbrev affineSpecMap (f : Z ⟶ P) (U : P.Opens) :=
  Spec.map (f.app U)

private lemma affineRestrictSquare (f : Z ⟶ P) [IsClosedImmersion f] (U : P.affineOpens) :
    (closedChart f U).2.isoSpec.inv ≫ (f ∣_ U.1) =
      affineSpecMap f U.1 ≫ U.2.isoSpec.inv := by
  apply (cancel_mono U.1.ι).mp
  rw [Category.assoc, morphismRestrict_ι, IsAffineOpen.isoSpec_inv_ι_assoc,
    Category.assoc, IsAffineOpen.isoSpec_inv_ι]
  have ha := (U.2.SpecMap_appLE_fromSpec f (closedChart f U).2 le_rfl).symm
  erw [← Scheme.Hom.app_eq_appLE] at ha
  exact ha

private def affineRestrictPullbackIso (f : Z ⟶ P) [IsClosedImmersion f] (U : P.affineOpens)
    (M : P.Modules) :
    ((pull f).obj M).restrict (closedChart f U).2.fromSpec ≅
      (pull (affineSpecMap f U.1)).obj (M.restrict U.2.fromSpec) :=
  let W := closedChart f U
  (Scheme.Modules.restrictFunctorComp W.2.isoSpec.inv W.1.ι).app _ ≪≫
    (Scheme.Modules.restrictFunctor W.2.isoSpec.inv).mapIso
      (SchemeFoundations.LineBundles.restrictPullbackIso f U.1 M) ≪≫
    restrictPullbackSquare (f ∣_ U.1) (affineSpecMap f U.1)
      W.2.isoSpec.inv U.2.isoSpec.inv (affineRestrictSquare f U) (M.restrict U.1.ι) ≪≫
    (pull (affineSpecMap f U.1)).mapIso
      ((Scheme.Modules.restrictFunctorComp U.2.isoSpec.inv U.1.ι).symm.app M)

set_option maxHeartbeats 650000 in
private lemma affineRestrictPullbackIso_section (f : Z ⟶ P) [IsClosedImmersion f]
    (U : P.affineOpens) (M : P.Modules) (m : Γ(M, U.1)) :
    (affineRestrictPullbackIso f U M).hom.app ⊤
      ((chartSections (closedChart f U) ((pull f).obj M)).inv
        (pullSection f M U.1 m)) =
    pullSectionTo (affineSpecMap f U.1) (M.restrict U.2.fromSpec)
      (preimage_top _) ((chartSections U M).inv m) := by
  let W := closedChart f U
  let j := W.2.isoSpec.inv
  let k := U.2.isoSpec.inv
  let g := f ∣_ U.1
  let φ := affineSpecMap f U.1
  let M' := (pull f).obj M
  let N := M.restrict U.1.ι
  let e₁ := (Scheme.Modules.restrictFunctorComp j W.1.ι).app M'
  let e := SchemeFoundations.LineBundles.restrictPullbackIso f U.1 M
  let e₂ := (Scheme.Modules.restrictFunctor j).map e.hom
  let e₃ := restrictPullbackSquare g φ j k (affineRestrictSquare f U) N
  let ek := (Scheme.Modules.restrictFunctorComp k U.1.ι).app M
  let e₄ := (pull φ).map ek.inv
  let hU : U.1.ι ⁻¹ᵁ U.1 = ⊤ := by simp
  let hW : W.1.ι ⁻¹ᵁ W.1 = ⊤ := by simp
  let eU : U.1.ι ''ᵁ (⊤ : U.1.toScheme.Opens) = U.1 := by simp
  let eW : W.1.ι ''ᵁ (⊤ : W.1.toScheme.Opens) = W.1 := by simp
  let hJ : j ''ᵁ ⊤ = ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange j).trans (Scheme.Hom.opensRange_of_isIso j)
  let hK : k ''ᵁ ⊤ = ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange k).trans (Scheme.Hom.opensRange_of_isIso k)
  let mU := restrictSectionTo U.1.ι M hU m
  let mW := restrictSectionTo W.1.ι M' hW (pullSection f M U.1 m)
  let mP := (chartSections U M).inv m
  have h₁ : e₁.hom.app ⊤ ((chartSections W M').inv (pullSection f M U.1 m)) =
      restrictSectionTo j (M'.restrict W.1.ι) (preimage_top j) mW :=
    (congrArg (e₁.hom.app ⊤) (chartSections_inv_apply W M' _)).trans
      (restrictSectionTo_comp j W.1.ι M' (preimage_top j) hW hJ eW _)
  have he : e.hom.app ⊤ mW = pullSection g N ⊤ mU :=
    (restrictPullbackSquare_section f g W.1.ι U.1.ι
      (morphismRestrict_ι f U.1).symm M hW hU (preimage_top g) m).trans
        (pullSectionTo_rfl g N ⊤ mU)
  have h₂ : e₂.app ⊤ (restrictSectionTo j (M'.restrict W.1.ι) (preimage_top j) mW) =
      restrictSectionTo j ((pull g).obj N) (preimage_top j) (pullSection g N ⊤ mU) :=
    (restrict_map_sectionTo j e.hom (preimage_top j) mW).trans
      (congrArg (restrictSectionTo j ((pull g).obj N) (preimage_top j)) he)
  have h₃ : e₃.hom.app ⊤
      (restrictSectionTo j ((pull g).obj N) (preimage_top j) (pullSection g N ⊤ mU)) =
      pullSectionTo φ (N.restrict k) (preimage_top φ) (restrictSectionTo k N (preimage_top k) mU) :=
    restrictPullbackSquare_section g φ j k (affineRestrictSquare f U) N
      ((congrArg (fun V => j ⁻¹ᵁ V) (preimage_top g)).trans (preimage_top j))
      (preimage_top k) (preimage_top φ) mU
  have hk : ek.hom.app ⊤ mP = restrictSectionTo k N (preimage_top k) mU :=
    (congrArg (ek.hom.app ⊤) (chartSections_inv_apply U M m)).trans
      (restrictSectionTo_comp k U.1.ι M (preimage_top k) hU hK eU m)
  have h₄ : e₄.app ⊤ (pullSectionTo φ (N.restrict k) (preimage_top φ)
      (restrictSectionTo k N (preimage_top k) mU)) =
      pullSectionTo φ (M.restrict U.2.fromSpec) (preimage_top φ) mP := calc
    _ = e₄.app ⊤ (pullSectionTo φ (N.restrict k) (preimage_top φ) (ek.hom.app ⊤ mP)) :=
      congrArg (fun s => e₄.app ⊤ (pullSectionTo φ (N.restrict k) (preimage_top φ) s)) hk.symm
    _ = pullSectionTo φ (M.restrict U.2.fromSpec) (preimage_top φ)
        (ek.inv.app ⊤ (ek.hom.app ⊤ mP)) := pull_map_sectionTo φ ek.inv (preimage_top φ) _
    _ = _ := congrArg (pullSectionTo φ (M.restrict U.2.fromSpec) (preimage_top φ))
      (app_inv_hom ek ⊤ mP)
  change e₄.app ⊤ (e₃.hom.app ⊤ (e₂.app ⊤
    (e₁.hom.app ⊤ ((chartSections W M').inv (pullSection f M U.1 m))))) = _
  rw [h₁, h₂, h₃, h₄]

open private chartRes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials

/-- The linear comparison between sections of a sheaf on an affine open and
global sections after restricting to its spectrum chart. -/
def affineChartSectionsIso {X : Scheme.{u}} (U : X.affineOpens) (M : X.Modules) :
    (moduleSpecΓFunctor (R := Γ(X, U.1))).obj (M.restrict U.2.fromSpec) ≅
      sectionModule M U.1 := by
  have h : IsIso (chartRes M U.2 ⊤) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (chartSections U M).symm.addCommGroupIsoToAddEquiv.bijective
  exact (asIso (chartRes M U.2 ⊤)).symm

open private modulePushforwardΓ from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves

private lemma modulePullbackComparison_section
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (N : ModuleCat A) (n : N) :
    ((SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison A B φ).hom.app N).app ⊤
      (pullSectionTo (Spec.map φ) (tilde N) (preimage_top _) (tilde.toOpen N ⊤ n)) =
    tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj N) ⊤
      (ModuleCat.ExtendRestrictScalarsAdj.Unit.map φ.hom (X := N) n) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let b := ModuleCat.extendRestrictScalarsAdj φ.hom
  let c := tilde.adjunction (R := A)
  let d := tilde.adjunction (R := B)
  have h := unit_conjugateEquiv_symm (b.comp d) (c.comp a) (modulePushforwardΓ φ).inv N
  have hm := congrArg (fun α : N ⟶ _ => α n) h
  have hn : (a.homEquiv _ _
      ((SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison A B φ).hom.app N)).app ⊤
        (tilde.toOpen N ⊤ n) = tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj N) ⊤
          (ModuleCat.ExtendRestrictScalarsAdj.Unit.map φ.hom (X := N) n) := hm.symm
  rw [a.homEquiv_unit] at hn
  rw [pullSectionTo_rfl]
  exact hn

/-- Pullback of a sheaf presented as an associated module on an affine chart. -/
def affinePullbackOfTildeIso (f : Z ⟶ P) [IsClosedImmersion f] (U : P.affineOpens)
    {M : P.Modules} {N : ModuleCat Γ(P, U.1)} (e : tilde N ≅ M.restrict U.2.fromSpec) :
    ((pull f).obj M).restrict (closedChart f U).2.fromSpec ≅
      tilde (chartTensor f U.1 N) :=
  affineRestrictPullbackIso f U M ≪≫
    (pull (affineSpecMap f U.1)).mapIso e.symm ≪≫
    (SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison _ _ (f.app U.1)).app N

/-- The chart pullback sends a section represented by a numerator to its
tensor with one. -/
theorem affinePullbackOfTildeIso_section (f : Z ⟶ P) [IsClosedImmersion f] (U : P.affineOpens)
    {M : P.Modules} {N : ModuleCat Γ(P, U.1)} (e : tilde N ≅ M.restrict U.2.fromSpec) (n : N) :
    (affinePullbackOfTildeIso f U e).hom.app ⊤
      ((chartSections (closedChart f U) ((pull f).obj M)).inv
        (pullSection f M U.1 ((chartSections U M).hom (e.hom.app ⊤ (tilde.toOpen N ⊤ n))))) =
    tilde.toOpen (chartTensor f U.1 N) ⊤
      (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (f.app U.1).hom (X := N) n) := by
  let φ := affineSpecMap f U.1
  let e₁ := affineRestrictPullbackIso f U M
  let e₂ := (pull φ).map e.inv
  let e₃ := (SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison _ _ (f.app U.1)).app N
  let s : Γ(tilde N, ⊤) := tilde.toOpen N ⊤ n
  let m := (chartSections U M).hom (e.hom.app ⊤ s)
  have h₁ : e₁.hom.app ⊤ ((chartSections (closedChart f U) ((pull f).obj M)).inv
      (pullSection f M U.1 m)) = pullSectionTo φ (M.restrict U.2.fromSpec) (preimage_top φ)
      ((chartSections U M).inv m) := affineRestrictPullbackIso_section f U M m
  have h₂ : e₂.app ⊤ (pullSectionTo φ (M.restrict U.2.fromSpec) (preimage_top φ)
      ((chartSections U M).inv m)) = pullSectionTo φ (tilde N) (preimage_top φ) s := calc
    _ = pullSectionTo φ (tilde N) (preimage_top φ)
        (e.inv.app ⊤ ((chartSections U M).inv m)) := pull_map_sectionTo φ e.inv (preimage_top φ) _
    _ = _ := congrArg (pullSectionTo φ (tilde N) (preimage_top φ)) <|
      (congrArg (e.inv.app ⊤) ((chartSections U M).hom_inv_id_apply (e.hom.app ⊤ s))).trans
        (app_inv_hom e ⊤ s)
  change e₃.hom.app ⊤ (e₂.app ⊤ (e₁.hom.app ⊤
    ((chartSections (closedChart f U) ((pull f).obj M)).inv (pullSection f M U.1 m)))) = _
  rw [h₁, h₂]
  exact modulePullbackComparison_section (f.app U.1) N n

/-- Read a chart comparison as a linear equivalence on sections of the open. -/
def sectionsOfTildeIso {X : Scheme.{u}} (U : X.affineOpens)
    {M : X.Modules} {N : ModuleCat Γ(X, U.1)} (e : M.restrict U.2.fromSpec ≅ tilde N) :
    sectionModule M U.1 ≅ N :=
  (affineChartSectionsIso U M).symm ≪≫ moduleSpecΓFunctor.mapIso e ≪≫ (tilde.isoTop N).symm

private lemma sectionsOfTildeIso_section {X : Scheme.{u}} (U : X.affineOpens)
    {M : X.Modules} {N : ModuleCat Γ(X, U.1)} (e : M.restrict U.2.fromSpec ≅ tilde N)
    (m : Γ(M, U.1)) (n : N)
    (h : e.hom.app ⊤ ((chartSections U M).inv m) = tilde.toOpen N ⊤ n) :
    (sectionsOfTildeIso U e).hom m = n := by
  change (tilde.isoTop N).inv (e.hom.app ⊤ ((chartSections U M).inv m)) = n
  rw [h]
  exact (tilde.isoTop N).hom_inv_id_apply n

theorem conormal_scalar_compatibility :
    Specs.SchemeFoundations.ConormalAffineSections.conormal_scalar_compatibility.{u} := by
  intro Z P i _ U a m
  change ((quotientRingIso i U).symm (i.app U.1 a)) • m = a • m
  rw [quotientRingIso, RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

open scoped ChangeOfRings TensorProduct

private lemma tensorUnit_surjective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) (N : ModuleCat.{u} A) :
    Function.Surjective (ModuleCat.ExtendRestrictScalarsAdj.Unit.map φ (X := N)) := by
  let : Module A B := Module.compHom B φ
  intro x
  change ∃ n : N, ModuleCat.ExtendRestrictScalarsAdj.Unit.map φ n = x
  induction x using TensorProduct.inductionOn with
  | tmul b n =>
    obtain ⟨a, ha⟩ := hφ (b : B)
    refine ⟨a • n, ?_⟩
    change (1 : B) ⊗ₜ[A] (a • n) = b ⊗ₜ[A] n
    rw [← TensorProduct.smul_tmul]
    congr 1
    change φ a * 1 = (b : B)
    simpa using ha
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)⟩

private def cotangentRestrictionIso (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) :
    cotangentModule i U.1 ≅ (ModuleCat.restrictScalars (i.app U.1).hom).obj (conormalModule i U) :=
  ModuleCat.isoMk (Iso.refl _) (fun a => by
    ext m
    exact conormal_scalar_compatibility i U a m)

private def cotangentTensorHom (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) :
    chartTensor i U.1 (cotangentModule i U.1) ⟶ conormalModule i U :=
  ((ModuleCat.extendRestrictScalarsAdj (i.app U.1).hom).homEquiv _ _).symm
    (cotangentRestrictionIso i U).hom

private lemma cotangentTensorHom_unit (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
    (m : cotangentModule i U.1) :
    cotangentTensorHom i U (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom m) = m := by
  let a := ModuleCat.extendRestrictScalarsAdj (i.app U.1).hom
  have h := (a.homEquiv _ _).apply_symm_apply (cotangentRestrictionIso i U).hom
  rw [a.homEquiv_unit] at h
  have hm := congrArg (fun g : cotangentModule i U.1 ⟶ _ => g m) h
  exact hm

private def cotangentTensorIso (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens) :
    chartTensor i U.1 (cotangentModule i U.1) ≅ conormalModule i U := by
  have hunit := tensorUnit_surjective (i.app U.1).hom (i.app_surjective U.1 U.2)
    (cotangentModule i U.1)
  have hbij : Function.Bijective (cotangentTensorHom i U) := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hunit x
      obtain ⟨b, rfl⟩ := hunit y
      rw [cotangentTensorHom_unit, cotangentTensorHom_unit] at hxy
      exact congrArg (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom) hxy
    · intro m
      exact ⟨_, cotangentTensorHom_unit i U m⟩
  haveI : IsIso (cotangentTensorHom i U) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact asIso (cotangentTensorHom i U)

/-- The canonical conormal sheaf restricted to a closed affine chart is
associated to the cotangent module of the kernel. -/
def conormalAffineChartIso : ConormalAffineChartIsoType.{u} := by
  intro Z P i _ U
  exact (affinePullbackOfTildeIso i U
    (SchemeFoundations.ConormalAmbientCharts.cotangentChartIso i U) ≪≫
    (tilde.functor _).mapIso (cotangentTensorIso i U)).symm

theorem conormalAffineChartIso_quotient : ConormalAffineChartFormula conormalAffineChartIso.{u} := by
  intro Z P i _ U r
  let N := cotangentModule i U.1
  let n : N := (RingHom.ker (i.app U.1).hom).toCotangent r
  let e := SchemeFoundations.ConormalAmbientCharts.cotangentChartIso i U
  let C := chartSections (closedChart i U) (conormal i)
  have h := affinePullbackOfTildeIso_section i U e n
  have hq : (chartSections U (ambientCotangent i)).hom
      (e.hom.app ⊤ (tilde.toOpen N ⊤ n)) =
      (cotangentUnit i).app (op U.1) (quotientSection i U.1 r) :=
    SchemeFoundations.ConormalAmbientCharts.cotangentChartIso_quotient i U r
  rw [hq] at h
  apply (C.symm.addCommGroupIsoToAddEquiv.injective)
  change C.inv (C.hom ((conormalAffineChartIso i U).hom.app ⊤
    (tilde.toOpen (conormalModule i U) ⊤ n))) = C.inv (conormalSection i U.1 r)
  rw [Iso.hom_inv_id_apply]
  have h' : (conormalAffineChartIso i U).inv.app ⊤ (C.inv (conormalSection i U.1 r)) =
      tilde.toOpen (conormalModule i U) ⊤ n := by
    change ((tilde.functor _).map (cotangentTensorIso i U).hom).app ⊤
      ((affinePullbackOfTildeIso i U e).hom.app ⊤ (C.inv (conormalSection i U.1 r))) = _
    rw [show (affinePullbackOfTildeIso i U e).hom.app ⊤ (C.inv (conormalSection i U.1 r)) =
        tilde.toOpen (chartTensor i U.1 N) ⊤
          (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom (X := N) n) from h]
    have ht := tilde.toOpen_map_app (cotangentTensorIso i U).hom ⊤
    have he := congrArg (fun a : chartTensor i U.1 N ⟶ _ =>
      a (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom (X := N) n)) ht
    exact he.trans (congrArg (tilde.toOpen (conormalModule i U) ⊤)
      (cotangentTensorHom_unit i U n))
  rw [← h', app_hom_inv]

/-- Computing the sections of the canonical conormal module on an inverse
image of an affine open. -/
def conormalAffineSections : ConormalAffineSectionsType.{u} := by
  intro Z P i _ U
  exact sectionsOfTildeIso (closedChart i U) (conormalAffineChartIso i U).symm

theorem conormalAffineSections_quotient : ConormalAffineSectionsFormula conormalAffineSections.{u} := by
  intro Z P i _ U r
  apply sectionsOfTildeIso_section
  have h := congrArg (chartSections (closedChart i U) (conormal i)).inv
    (conormalAffineChartIso_quotient i U r)
  rw [Iso.hom_inv_id_apply] at h
  exact (congrArg ((conormalAffineChartIso i U).inv.app ⊤) h.symm).trans
    (app_inv_hom (conormalAffineChartIso i U) ⊤ _)

theorem conormal_affine_chart :
    Specs.SchemeFoundations.ConormalAffineSections.conormal_affine_chart.{u} :=
  ⟨conormalAffineChartIso, conormalAffineChartIso_quotient⟩

theorem conormal_affine_sections :
    Specs.SchemeFoundations.ConormalAffineSections.conormal_affine_sections.{u} :=
  ⟨conormalAffineSections, conormalAffineSections_quotient⟩

private def differentialChartIso (p : P ⟶ S) (U : P.affineOpens) (V : S.affineOpens)
    (h : U.1 ≤ p ⁻¹ᵁ V.1) :
    tilde (differentialModule p U.1 V.1 h) ≅ (relativeDifferentials p).restrict U.2.fromSpec :=
  (SchemeFoundations.QuasiCoherentDifferentials.affine_restriction
    p U.1 V.1 U.2 V.2 h).choose

private lemma differentialChartIso_d (p : P ⟶ S) (U : P.affineOpens) (V : S.affineOpens)
    (h : U.1 ≤ p ⁻¹ᵁ V.1) (b : Γ(P, U.1)) :
    (chartSections U (relativeDifferentials p)).hom
      ((differentialChartIso p U V h).hom.app ⊤ (tilde.toOpen (differentialModule p U.1 V.1 h) ⊤
        (CommRingCat.KaehlerDifferential.d b))) = (relativeDifferential p).d b := by
  have he := (SchemeFoundations.QuasiCoherentDifferentials.affine_restriction
    p U.1 V.1 U.2 V.2 h).choose_spec ⊤ b
  let M := relativeDifferentials p
  let j := (eqToHom (chartImageTop U).symm).op
  change M.presheaf.map j
    ((M.restrictAppIso U.2.fromSpec ⊤).hom
      ((differentialChartIso p U V h).hom.app ⊤ (tilde.toOpen _ ⊤
        (CommRingCat.KaehlerDifferential.d b)))) = _
  erw [he]
  let k : op U.1 ⟶ op (U.2.fromSpec ''ᵁ (⊤ : (Spec Γ(P, U.1)).Opens)) :=
    (homOfLE (U.2.fromSpec.image_le_opensRange ⊤ |>.trans U.2.opensRange_fromSpec.le)).op
  change M.presheaf.map j ((relativeDifferential p).d (P.presheaf.map k b)) = _
  refine ((relativeDifferential p).d_map j (P.presheaf.map k b)).symm.trans ?_
  change (relativeDifferential p).d (P.presheaf.map j (P.presheaf.map k b)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  have : k ≫ j = 𝟙 _ := Subsingleton.elim _ _
  simp [this]

/-- The pulled-back differentials on the closed affine chart have sections
given by extension of scalars of the ambient Kähler differentials. -/
def pullbackDifferentialsAffineSections : PullbackDifferentialsAffineSectionsType.{u} := by
  intro Z P S i _ p U V h
  exact sectionsOfTildeIso (closedChart i U)
    (affinePullbackOfTildeIso i U (differentialChartIso p U V h))

theorem pullbackDifferentialsAffineSections_d :
    PullbackDifferentialsAffineSectionsFormula pullbackDifferentialsAffineSections.{u} := by
  intro Z P S i _ p U V h b
  apply sectionsOfTildeIso_section
  have he := affinePullbackOfTildeIso_section i U (differentialChartIso p U V h)
    (CommRingCat.KaehlerDifferential.d b)
  exact (congrArg (fun m => (affinePullbackOfTildeIso i U (differentialChartIso p U V h)).hom.app ⊤
      ((chartSections (closedChart i U) ((pull i).obj (relativeDifferentials p))).inv
        (pullSection i (relativeDifferentials p) U.1 m)))
    (differentialChartIso_d p U V h b)).symm.trans he

theorem pullback_differentials_affine_sections :
    Specs.SchemeFoundations.ConormalAffineSections.pullback_differentials_affine_sections.{u} :=
  ⟨pullbackDifferentialsAffineSections, pullbackDifferentialsAffineSections_d⟩

end

end SchemeFoundations.ConormalAffineSections
