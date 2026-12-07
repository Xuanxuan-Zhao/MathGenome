import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveCanonicalForms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.ProjectiveTopForms
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AmbientProjectiveCanonicalForms

open Specs.SchemeFoundations.AmbientProjectiveCanonicalForms
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ProjTwistingLine (restrictRing restrictModule chartRatio)

set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {n : ℕ}

private abbrev structuralMap (M : ProjectiveComparison A n) := (Model M.p).hom
private abbrev TopForms (M : ProjectiveComparison A n) :=
  relativeDifferentialForms (structuralMap M) n
private abbrev CanonicalTwist (M : ProjectiveComparison A n) := modelTwist M.p (traceDegree n)

private def coordinateRatio (M : ProjectiveComparison A n) (i j : Fin (n + 1)) :
    Γ(P M.p, chart M.G {i}) :=
  restrictRing (singleton_chart M.G i).le
    (chartRatio M.G (topAffine A) (coord M.p i) (coord M.p j))

private def orderedWedge (M : ProjectiveComparison A n) (i : Fin (n + 1)) :
    Γ(TopForms M, chart M.G {i}) :=
  (-1 : Γ(P M.p, chart M.G {i})) ^ i.val •
    exteriorProduct (relativeDifferentials (structuralMap M)) n (chart M.G {i})
      (fun j => (relativeDifferential (structuralMap M)).d (coordinateRatio M i (i.succAbove j)))

private def canonicalFrame (M : ProjectiveComparison A n) (i : Fin (n + 1)) :
    Γ(CanonicalTwist M, chart M.G {i}) :=
  signedFrame (frameOne M.D i)
    ((SchemeFoundations.LineBundleSpecs.homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i))
    (traceDegree n)

section StandardCharts

open DerivedFormalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev pinnedSpace (k : Type u) [Field k] (n : ℕ) := ProjectiveTwists.projectiveSpace k n

/-- The pinned polynomial Proj and the projective cohomology model have the
same structure map under the comparison of underlying schemes. -/
private theorem pinnedComparison_over (k : Type u) [Field k] (M : ProjectiveComparison (CommRingCat.of k) n) :
    (M.C.compare.hom : pinnedSpace k n ⟶ P M.p) ≫ structuralMap M =
      ProjectiveTwists.Expected.structureMapValue k n := by
  rw [M.C.over_base]
  rfl

private theorem pinnedComparison_chart (k : Type u) [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Fin (n + 1)) :
    (M.C.compare.hom : pinnedSpace k n ⟶ P M.p) ⁻¹ᵁ chart M.G {i} =
      ProjectiveTwists.chart k n i := by
  rw [M.C.preimage]
  change Proj.basicOpen _ (LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.chartProduct k {i}) =
    ProjectiveTwists.chart k n i
  simp [LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.chartProduct,
    ProjectiveTwists.chart, ProjectiveTwists.variablePolynomial]

/-- Nonempty intersections of the standard charts are affine. -/
private theorem standardIntersection_affine (M : ProjectiveComparison A n)
    {s : Finset (Fin (n + 1))} (hs : s.Nonempty) :
    IsAffineOpen (chart M.G s) := by
  have h := LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.standardOpen_isAffine
    A n hs
  have h' := h.image_of_isOpenImmersion M.C.compare.hom
  rwa [← M.C.preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.opensRange_of_isIso, top_inf_eq] at h'

/-- The normalized comparison of the shared differential sheaf with the
Kähler module on a principal subopen of a standard chart intersection. -/
private theorem differentialComparison_onPrincipal (M : ProjectiveComparison A n)
    {s : Finset (Fin (n + 1))} (hs : s.Nonempty) (r : Γ(P M.p, chart M.G s)) :
    let V := (P M.p).basicOpen r
    ∃ e, Specs.SchemeFoundations.QuasiCoherentDifferentials.AffineSectionsComparison
      (structuralMap M) V ⊤ le_top e := by
  exact QuasiCoherentDifferentials.affine_sections (structuralMap M) ((P M.p).basicOpen r) ⊤
    ((standardIntersection_affine M hs).basicOpen r) (isAffineOpen_top _) le_top

end StandardCharts

section DimensionZero

open Specs.SchemeFoundations.RelativeDifferentialSheaf
open SchemeFoundations.LineBundleSpecs (unit sectionMap globalSectionFamily restrictSection)

open private exteriorPowerPresheafZeroIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf

private theorem exteriorPowerZeroIso_product {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)
    (v : Fin 0 → F.val.obj (op U)) :
    (_root_.SchemeFoundations.exteriorPowerZeroIso F).hom.app U (exteriorProduct F 0 U v) =
      (1 : Γ(X, U)) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let R := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let f := (exteriorPowerPresheafZeroIso F.val).hom
  let P := exteriorPowerPresheaf (R := X.presheaf) F.val 0
  let W := unit X
  have h :
      adj.homEquiv P W (_root_.SchemeFoundations.exteriorPowerZeroIso F).hom = f := by
    change adj.homEquiv P W (L.map f ≫ adj.counit.app W) = f
    rw [adj.homEquiv_naturality_left]
    have ht : adj.homEquiv W.val W (adj.counit.app W) = 𝟙 _ := by
      apply (adj.homEquiv W.val W).symm.injective
      rw [Equiv.symm_apply_apply, adj.homEquiv_counit]
      change adj.counit.app W = L.map (𝟙 W.val) ≫ adj.counit.app W
      rw [L.map_id]
      exact (Category.id_comp _).symm
    change f ≫ adj.homEquiv W.val W (adj.counit.app W) = f
    rw [ht]
    exact Category.comp_id _
  let a := adj.homEquiv P (exteriorPower F 0) (𝟙 _)
  have hc : a ≫ (_root_.SchemeFoundations.exteriorPowerZeroIso F).hom.val = f := by
    change a ≫ R.map (_root_.SchemeFoundations.exteriorPowerZeroIso F).hom = f
    rw [← adj.homEquiv_naturality_right, Category.id_comp]
    exact h
  have hU := congrArg (fun g : P ⟶ W.val => g.app (op U)
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) v)) hc
  exact hU.trans (ModuleCat.exteriorPower.iso₀_hom_apply (R := Γ(X, U))
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) v)

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- A frame on the terminal open is the image of one under a global trivialization. -/
private theorem trivialize_globalFrame {X : Scheme.{u}} {F : X.Modules} {U : X.Opens}
    (hU : U = ⊤) (s : Γ(F, U)) (hs : IsIso (sectionMap s)) :
    ∃ e : unit X ≅ F, e.hom.app U (1 : Γ(X, U)) = s := by
  subst U
  let f : unit X ⟶ F := F.unitHomEquiv.symm (globalSectionFamily F s)
  have hf (V : X.Opens) (r : Γ(X, V)) :
      f.app V r = r • restrictSection (homOfLE (show V ≤ ⊤ from le_top)) s := rfl
  have : IsIso f := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have h := (isIso_sectionMap_iff s).mp hs V le_top
    exact (funext (hf V)).symm ▸ h
  refine ⟨asIso f, ?_⟩
  change f.app ⊤ (1 : Γ(X, (⊤ : X.Opens))) = s
  rw [hf, one_smul]
  change F.presheaf.map (𝟙 (op (⊤ : X.Opens))) s = s
  rw [F.presheaf.map_id]
  rfl

/-- In dimension zero the empty wedge is the unit and the only twist frame
in the comparison is the frame X₀⁻¹. -/
private theorem canonicalFormsZero (M : ProjectiveComparison A 0) :
    ∃ e : TopForms M ≅ CanonicalTwist M,
      ∀ i, e.hom.app (chart M.G {i}) (orderedWedge M i) = canonicalFrame M i := by
  let U := chart M.G {0}
  have hU : U = ⊤ := by
    apply le_antisymm le_top
    rw [← M.C.cover]
    apply iSup_le
    intro i
    rw [show i = (0 : Fin (0 + 1)) by omega]
  obtain ⟨f, hf⟩ := trivialize_globalFrame hU (canonicalFrame M 0)
    (M.T.isFrame 0 (traceDegree 0))
  let e₀ : TopForms M ≅ unit (P M.p) :=
    _root_.SchemeFoundations.exteriorPowerZeroIso (relativeDifferentials (structuralMap M))
  refine ⟨e₀ ≪≫ f, ?_⟩
  intro i
  rw [show i = (0 : Fin (0 + 1)) by omega]
  have h : e₀.hom.app U (orderedWedge M 0) = (1 : Γ(P M.p, U)) := by
    unfold orderedWedge
    change e₀.hom.app U ((-1 : Γ(P M.p, U)) ^ (0 : ℕ) • _) = _
    rw [pow_zero, one_smul]
    exact exteriorPowerZeroIso_product _ _ _
  change f.hom.app U (e₀.hom.app U (orderedWedge M 0)) = canonicalFrame M 0
  rw [h, hf]

end DimensionZero


section Frames

open private restrictModule_comp restrictModule_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {X : Scheme.{u}} {F : X.Modules} {U V W : X.Opens}

private def sectionCombination (s : Fin n → Γ(F, U)) (h : V ≤ U) :
    (Fin n → Γ(X, V)) →ₗ[Γ(X, V)] Γ(F, V) :=
  ∑ j, (LinearMap.proj j).smulRight (restrictModule h (s j))

private theorem sectionCombination_apply (s : Fin n → Γ(F, U)) (h : V ≤ U)
    (r : Fin n → Γ(X, V)) :
    sectionCombination s h r = ∑ j, r j • restrictModule h (s j) := by
  simp [sectionCombination]

private theorem restrict_combination (s : Fin n → Γ(F, U)) (h : W ≤ U)
    (k : V ≤ W) (r : Fin n → Γ(X, W)) :
    restrictModule k (sectionCombination s h r) =
      sectionCombination s (k.trans h) (fun j => restrictRing k (r j)) := by
  rw [sectionCombination_apply, sectionCombination_apply]
  change (F.presheaf.map (homOfLE k).op) (∑ j, _) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (restrictModule_smul k (r j) _).trans
    (congrArg (restrictRing k (r j) • ·) (restrictModule_comp k h _))

private theorem combination_bijective (hU : IsAffineOpen U) (s : Fin n → Γ(F, U))
    (hs : ∀ r : Γ(X, U), Function.Bijective (sectionCombination s (X.basicOpen_le r)))
    (hV : V ≤ U) : Function.Bijective (sectionCombination s hV) := by
  let I := {r : Γ(X, U) // X.basicOpen r ≤ V}
  let B (i : I) := X.basicOpen i.val
  let k (i : I) : B i ≤ V := i.prop
  have hc : V ≤ ⨆ i : I, B i := by
    intro x hx
    obtain ⟨r, hrV, hxr⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
    exact Opens.mem_iSup.mpr ⟨⟨r, hrV⟩, hxr⟩
  let R : TopCat.Sheaf CommRingCat.{u} (X : TopCat.{u}) := X.sheaf
  let N : TopCat.Sheaf Ab.{u} (X : TopCat.{u}) := ⟨F.presheaf, F.isSheaf⟩
  constructor
  · intro r t e
    funext j
    refine R.eq_of_locally_eq' B V (fun i => homOfLE (k i)) hc _ _ (fun i => ?_)
    have e' := congrArg (restrictModule (k i)) e
    rw [restrict_combination, restrict_combination] at e'
    exact congrFun ((hs i.val).1 e') j
  · intro x
    let c (i : I) : Fin n → Γ(X, B i) :=
      Classical.choose ((hs i.val).2 (restrictModule (k i) x))
    have he (i : I) : sectionCombination s (X.basicOpen_le i.val) (c i) =
        restrictModule (k i) x :=
      Classical.choose_spec ((hs i.val).2 (restrictModule (k i) x))
    have hc' (i l : I) :
        (fun j => restrictRing (V := B i ⊓ B l) inf_le_left (c i j)) =
          (fun j => restrictRing inf_le_right (c l j)) := by
      have hEq : B i ⊓ B l = X.basicOpen (i.val * l.val) := (X.basicOpen_mul _ _).symm
      have hInj (T : X.Opens) (h : T ≤ U) (hT : T = X.basicOpen (i.val * l.val)) :
          Function.Injective (sectionCombination s h) := by
        subst T
        exact (hs _).1
      apply hInj _ (inf_le_left.trans (X.basicOpen_le i.val)) hEq
      rw [← restrict_combination s (X.basicOpen_le i.val),
        ← restrict_combination s (X.basicOpen_le l.val), he, he,
        restrictModule_comp, restrictModule_comp]
    have hGlue (j : Fin n) := (R.existsUnique_gluing' B V (fun i => homOfLE (k i)) hc
      (fun i => c i j) (fun i l => congrFun (hc' i l) j)).exists
    let q (j : Fin n) := Classical.choose (hGlue j)
    refine ⟨q, N.eq_of_locally_eq' B V (fun i => homOfLE (k i)) hc _ _ (fun i => ?_)⟩
    change restrictModule (k i) (sectionCombination s hV q) = restrictModule (k i) x
    rw [restrict_combination, ← he]
    congr 1
    funext j
    exact Classical.choose_spec (hGlue j) i

private theorem frame_of_principal_bases (hU : IsAffineOpen U) (s : Fin n → Γ(F, U))
    (hs : ∀ r : Γ(X, U), Function.Bijective (sectionCombination s (X.basicOpen_le r))) :
    ∃ b : LocalFrame F U n, ∀ (V : Over U) j,
      b.basis V j = restrictModule V.hom.le (s j) := by
  classical
  let e (V : Over U) := LinearEquiv.ofBijective (sectionCombination s V.hom.le)
    (combination_bijective hU s hs V.hom.le)
  let b (V : Over U) := Module.Basis.ofEquivFun (e V).symm
  have hb (V : Over U) (j : Fin n) : b V j = restrictModule V.hom.le (s j) := by
    change Module.Basis.ofEquivFun (e V).symm j = _
    rw [Module.Basis.coe_ofEquivFun]
    change sectionCombination s V.hom.le (Pi.single j 1) = _
    rw [sectionCombination_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  refine ⟨⟨b, ?_⟩, hb⟩
  intro V W i j
  change restrictModule i.left.le (b W j) = b V j
  rw [hb, hb, restrictModule_comp]

end Frames

section DifferentialRingEquiv

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private def differentialRingEquiv {A B A' B' : CommRingCat.{u}}
    {f : A ⟶ B} {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B')
    (h : a.hom ≫ f' = f ≫ b.hom) :
    CommRingCat.KaehlerDifferential f ≃ₛₗ[RingHomClass.toRingHom b.commRingCatIsoToRingEquiv] CommRingCat.KaehlerDifferential f' := by
  let e := b.commRingCatIsoToRingEquiv
  have hi : a.inv ≫ f = f' ≫ b.inv := by
    calc
      a.inv ≫ f = a.inv ≫ f ≫ b.hom ≫ b.inv := by simp
      _ = a.inv ≫ (a.hom ≫ f') ≫ b.inv := by
        rw [← Category.assoc f, ← h]
      _ = _ := by simp
  let l : CommRingCat.KaehlerDifferential f →ₛₗ[RingHomClass.toRingHom e] CommRingCat.KaehlerDifferential f' :=
    { toFun := CommRingCat.KaehlerDifferential.map h
      map_add' := (CommRingCat.KaehlerDifferential.map h).hom.map_add
      map_smul' := (CommRingCat.KaehlerDifferential.map h).hom.map_smul }
  let r : CommRingCat.KaehlerDifferential f' →ₛₗ[RingHomClass.toRingHom e.symm] CommRingCat.KaehlerDifferential f :=
    { toFun := CommRingCat.KaehlerDifferential.map hi
      map_add' := (CommRingCat.KaehlerDifferential.map hi).hom.map_add
      map_smul' := (CommRingCat.KaehlerDifferential.map hi).hom.map_smul }
  have hl : ModuleCat.ofHom (r.comp l : CommRingCat.KaehlerDifferential f →ₗ[B] CommRingCat.KaehlerDifferential f) = 𝟙 (CommRingCat.KaehlerDifferential f) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change CommRingCat.KaehlerDifferential.map hi (CommRingCat.KaehlerDifferential.map h (CommRingCat.KaehlerDifferential.d x)) = CommRingCat.KaehlerDifferential.d x
    rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d, Iso.hom_inv_id_apply]
  have hr : ModuleCat.ofHom (l.comp r : CommRingCat.KaehlerDifferential f' →ₗ[B'] CommRingCat.KaehlerDifferential f') = 𝟙 (CommRingCat.KaehlerDifferential f') := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change CommRingCat.KaehlerDifferential.map h (CommRingCat.KaehlerDifferential.map hi (CommRingCat.KaehlerDifferential.d x)) = CommRingCat.KaehlerDifferential.d x
    rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d, Iso.inv_hom_id_apply]
  exact { __ := l, invFun := r
          left_inv := fun x => congrArg (fun g : CommRingCat.KaehlerDifferential f ⟶ CommRingCat.KaehlerDifferential f => g x) hl
          right_inv := fun x => congrArg (fun g : CommRingCat.KaehlerDifferential f' ⟶ CommRingCat.KaehlerDifferential f' => g x) hr }

private theorem differentialRingEquiv_d {A B A' B' : CommRingCat.{u}}
    {f : A ⟶ B} {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B')
    (h : a.hom ≫ f' = f ≫ b.hom) (x : B) :
    differentialRingEquiv a b h (CommRingCat.KaehlerDifferential.d (f := f) x) = CommRingCat.KaehlerDifferential.d (f := f') (b.hom x) :=
  CommRingCat.KaehlerDifferential.map_d h x

end DifferentialRingEquiv

section AffineDifferentialTransport

open DerivedFormalization
open private pullRing_iso absoluteRingEquiv_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {k : Type u} [Field k] (M : ProjectiveComparison (CommRingCat.of k) n)

private abbrev pinnedMap : pinnedSpace k n ⟶ P M.p := M.C.compare.hom

private def pullRingIso {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W) : Γ(P M.p, V) ≅ Γ(pinnedSpace k n, W) :=
  letI := pullRing_iso (pinnedMap M) V W h
  asIso ((pinnedMap M).appLE V W h.ge)

private abbrev pullRingEquiv {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W) : Γ(P M.p, V) ≃+* Γ(pinnedSpace k n, W) :=
  (pullRingIso M h).commRingCatIsoToRingEquiv

private theorem pullRingEquiv_restrict {V V' : (P M.p).Opens} {W W' : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W) (h' : pinnedMap M ⁻¹ᵁ V' = W')
    (i : V' ≤ V) (i' : W' ≤ W) (r : Γ(P M.p, V)) :
    pullRingEquiv M h' (restrictRing i r) = restrictRing i' (pullRingEquiv M h r) := by
  change (((P M.p).presheaf.map (homOfLE i).op ≫ (pinnedMap M).appLE V' W' h'.ge) r) =
    (((pinnedMap M).appLE V W h.ge ≫ (pinnedSpace k n).presheaf.map (homOfLE i').op) r)
  rw [Scheme.Hom.appLE_map]
  exact congrArg (fun f : Γ(P M.p, V) ⟶ Γ(pinnedSpace k n, W') => f r)
    ((pinnedMap M).map_appLE h'.ge (homOfLE i).op)

private theorem pullRingEquiv_basicOpen {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W) (r : Γ(P M.p, V)) :
    pinnedMap M ⁻¹ᵁ (P M.p).basicOpen r =
      (pinnedSpace k n).basicOpen (pullRingEquiv M h r) := by
  subst W
  rw [Scheme.preimage_basicOpen]
  congr 1

private abbrev baseMap (V : (P M.p).Opens) :=
  (structuralMap M).appLE ⊤ V (by rw [Scheme.Hom.preimage_top]; exact le_top)

private abbrev pinnedBaseMap (W : (pinnedSpace k n).Opens) :=
  CommRingCat.ofHom (ProjectiveTopForms.sectionConstants k n W)

private theorem baseRingSquare {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W) :
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ pinnedBaseMap W =
      baseMap M V ≫ (pullRingIso M h).hom := by
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (ProjectiveTwists.Expected.structureMapValue k n).appLE ⊤ W _ = _
  rw [Iso.hom_inv_id_assoc, ← pinnedComparison_over k M]
  exact (Scheme.Hom.appLE_comp_appLE (pinnedMap M) (structuralMap M)
    ⊤ V W _ _).symm

private def differentialComparison {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W)
    (e : CommRingCat.KaehlerDifferential (baseMap M V) ≅
      PresheafOfModulesOfCommRing.obj (R := (P M.p).presheaf)
        (relativeDifferentials (structuralMap M)).val (op V)) :
    Γ(relativeDifferentials (structuralMap M), V) ≃ₛₗ[RingHomClass.toRingHom (pullRingEquiv M h)]
      CommRingCat.KaehlerDifferential (pinnedBaseMap W) :=
  e.toLinearEquiv.symm.trans
    (differentialRingEquiv (Scheme.ΓSpecIso (CommRingCat.of k)) (pullRingIso M h)
      (baseRingSquare M h))

private theorem differentialComparison_d {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W)
    (e : CommRingCat.KaehlerDifferential (baseMap M V) ≅
      PresheafOfModulesOfCommRing.obj (R := (P M.p).presheaf)
        (relativeDifferentials (structuralMap M)).val (op V))
    (he : Specs.SchemeFoundations.QuasiCoherentDifferentials.AffineSectionsComparison
      (structuralMap M) V ⊤ le_top e) (r : Γ(P M.p, V)) :
    differentialComparison M h e ((relativeDifferential (structuralMap M)).d r) =
      CommRingCat.KaehlerDifferential.d (f := pinnedBaseMap W) (pullRingEquiv M h r) := by
  refine (congrArg (differentialComparison M h e) (he r).symm).trans ?_
  change differentialRingEquiv _ _ (baseRingSquare M h)
    (e.toLinearEquiv.symm (e.toLinearEquiv (CommRingCat.KaehlerDifferential.d r))) = _
  rw [LinearEquiv.symm_apply_apply, differentialRingEquiv_d]
  rfl

end AffineDifferentialTransport

section Ratios

open DerivedFormalization
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
  (standardOpen chartProduct mem_standardOpen projectiveChartRingEquiv projectiveChartScalar
    basicOpen_projectiveChartRatio)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] (M : ProjectiveComparison (CommRingCat.of k) n)

private theorem arithmetic_singleton (i : Fin (n + 1)) :
    standardOpen (CommRingCat.of k) n {i} = ProjectiveTwists.chart k n i := by
  simp [standardOpen, chartProduct, ProjectiveTwists.chart, ProjectiveTwists.variablePolynomial]

private theorem arithmetic_pair (i j : Fin (n + 1)) :
    standardOpen (CommRingCat.of k) n {i, j} =
      ProjectiveTwists.chart k n i ⊓ ProjectiveTwists.chart k n j := by
  apply Opens.ext
  apply Set.ext
  intro x
  change (x ∈ standardOpen (CommRingCat.of k) n {i, j}) ↔
    (_ ∈ ProjectiveTwists.chart k n i ∧ _ ∈ ProjectiveTwists.chart k n j)
  refine (mem_standardOpen (CommRingCat.of k) n {i, j} x).trans ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rfl

open private absoluteRingEquiv_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves

private theorem pinnedRatio_image (i j : Fin (n + 1)) :
    projectiveChartRingEquiv (CommRingCat.of k) n (Finset.singleton_nonempty i)
      (restrictRing (arithmetic_singleton (k := k) i).le
        (ProjectiveTopForms.chartCoordinate k n i j)) =
      LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.coordinateRatio j i
        (Finset.mem_singleton_self i) := by
  exact absoluteRingEquiv_ratio (A := CommRingCat.of k) (n := n) i j

private theorem pullRingEquiv_ratio (i j : Fin (n + 1)) :
    pullRingEquiv M (pinnedComparison_chart k M i) (coordinateRatio M i j) =
      ProjectiveTopForms.chartCoordinate k n i j := by
  let I := ProjectiveTwists.chart k n i
  let J := standardOpen (CommRingCat.of k) n {i}
  let a : J ⟶ I := eqToHom (arithmetic_singleton i)
  let R := (pinnedSpace k n).presheaf
  apply (ConcreteCategory.bijective_of_isIso (R.map a.op)).injective
  apply (projectiveChartRingEquiv (CommRingCat.of k) n (Finset.singleton_nonempty i)).injective
  change projectiveChartRingEquiv (CommRingCat.of k) n (Finset.singleton_nonempty i)
    ((((pinnedMap M).appLE _ _ (pinnedComparison_chart k M i).ge) ≫ R.map a.op) (coordinateRatio M i j)) = _
  rw [Scheme.Hom.appLE_map]
  exact ((M.C.ringEquiv_apply (Finset.singleton_nonempty i) (coordinateRatio M i j)).symm.trans
    (M.C.ratio i j)).trans (pinnedRatio_image i j).symm

private theorem pinnedOverlap_basicOpen (i j : Fin (n + 1)) :
    (pinnedSpace k n).basicOpen (ProjectiveTopForms.chartCoordinate k n i j) =
      ProjectiveTwists.chart k n i ⊓ ProjectiveTwists.chart k n j := by
  let hs := Finset.singleton_nonempty i
  let E := projectiveChartRingEquiv (CommRingCat.of k) n hs
  have h := congrArg E.symm (pinnedRatio_image (k := k) i j)
  rw [E.symm_apply_apply] at h
  change restrictRing (arithmetic_singleton (k := k) i).le
    (ProjectiveTopForms.chartCoordinate k n i j) = projectiveChartScalar (CommRingCat.of k) n {i}
      (LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.coordinateRatio j i
        (Finset.mem_singleton_self i)) at h
  rw [← Scheme.basicOpen_res_eq (pinnedSpace k n) (ProjectiveTopForms.chartCoordinate k n i j)
    (eqToHom (arithmetic_singleton i)).op]
  change (pinnedSpace k n).basicOpen (restrictRing (arithmetic_singleton (k := k) i).le
    (ProjectiveTopForms.chartCoordinate k n i j)) = _
  rw [h]
  exact (basicOpen_projectiveChartRatio (CommRingCat.of k) n j i
    (Finset.mem_singleton_self i)).trans ((arithmetic_pair j i).trans (inf_comm _ _))

end Ratios

section ChartBases

open DerivedFormalization
open private localizedChartBasis localizedChartBasis_apply
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.ProjectiveTopForms

attribute [local instance] MvPolynomial.gradedAlgebra

variable (M : ProjectiveComparison A n)

private abbrev Ω₁ := relativeDifferentials (structuralMap M)

private def chartDifferential (i : Fin (n + 1)) (j : Fin n) : Γ(Ω₁ M, chart M.G {i}) :=
  (relativeDifferential (structuralMap M)).d (coordinateRatio M i (i.succAbove j))

private theorem restrict_differential {X S : Scheme.{u}} (f : X ⟶ S) {U V : X.Opens}
    (h : V ≤ U) (r : Γ(X, U)) :
    restrictModule (M := relativeDifferentials f) h ((relativeDifferential f).d r) =
      (relativeDifferential f).d (restrictRing h r) :=
  ((relativeDifferential f).d_map (homOfLE h).op r).symm

private theorem principalChartBasis {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Fin (n + 1)) (r : Γ(P M.p, chart M.G {i})) :
    Function.Bijective (sectionCombination (chartDifferential M i) ((P M.p).basicOpen_le r)) := by
  let U := chart M.G {i}
  let V := (P M.p).basicOpen r
  let hU := pinnedComparison_chart k M i
  let r' := pullRingEquiv M hU r
  let W := (pinnedSpace k n).basicOpen r'
  let hV : pinnedMap M ⁻¹ᵁ V = W := pullRingEquiv_basicOpen M hU r
  let vi : V ≤ U := (P M.p).basicOpen_le r
  let wi : W ≤ ProjectiveTwists.chart k n i := (pinnedSpace k n).basicOpen_le r'
  obtain ⟨e, he⟩ := differentialComparison_onPrincipal M (Finset.singleton_nonempty i) r
  let e' := differentialComparison M hV e
  let b : Module.Basis (Fin n) Γ(pinnedSpace k n, W)
      (CommRingCat.KaehlerDifferential (pinnedBaseMap W)) :=
    localizedChartBasis k n i r'
  have hb (j : Fin n) : e' (restrictModule vi (chartDifferential M i j)) = b j := by
    unfold chartDifferential
    rw [restrict_differential]
    refine (differentialComparison_d M hV e he _).trans ?_
    change CommRingCat.KaehlerDifferential.d (f := pinnedBaseMap W)
      (pullRingEquiv M hV (restrictRing vi (coordinateRatio M i (i.succAbove j)))) =
        b j
    have hr := (pullRingEquiv_restrict M hU hV vi wi (coordinateRatio M i (i.succAbove j))).trans
      (congrArg (restrictRing wi) (pullRingEquiv_ratio M i (i.succAbove j)))
    refine (congrArg (CommRingCat.KaehlerDifferential.d (f := pinnedBaseMap W)) hr).trans ?_
    exact (localizedChartBasis_apply k n i r' j).symm
  let c : (Fin n → Γ(P M.p, V)) ≃ (Fin n → Γ(pinnedSpace k n, W)) :=
    Equiv.piCongrRight (fun _ => (pullRingEquiv M hV).toEquiv)
  have hc :
      (fun t => e' (sectionCombination (chartDifferential M i) vi t)) =
        b.equivFun.symm ∘ c := by
    funext t
    rw [sectionCombination_apply, map_sum]
    change _ = b.equivFun.symm (c t)
    rw [Module.Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (e'.map_smulₛₗ (t j) _).trans (congrArg (c t j • ·) (hb j))
  apply (e'.bijective.of_comp_iff' _).mp
  change Function.Bijective (fun t => e' (sectionCombination (chartDifferential M i) vi t))
  rw [hc]
  exact b.equivFun.symm.bijective.comp c.bijective

end ChartBases

section ExteriorFrames

open SchemeFoundations.LineBundleSpecs (sectionMap)
open private exteriorPowerPresheaf_map_mk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

private theorem restrict_exteriorProduct {X : Scheme.{u}} (F : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (v : Fin n → Γ(F, U)) :
    restrictModule (M := exteriorPower F n) h (exteriorProduct F n U v) =
      exteriorProduct F n V (fun j => restrictModule h (v j)) := by
  let E := exteriorPowerPresheaf (R := X.presheaf) F.val n
  let t : E ⟶ (exteriorPower F n).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)
  let w := ModuleCat.exteriorPower.mk
     (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) v
  refine (PresheafOfModules.naturality_apply t (homOfLE h).op w).symm.trans ?_
  exact congrArg (t.app (op V)) (exteriorPowerPresheaf_map_mk F.val n (homOfLE h).op v)

private theorem restrict_orderedWedge (M : ProjectiveComparison A n) (i : Fin (n + 1))
    {W : (P M.p).Opens} (h : W ≤ chart M.G {i}) :
    restrictModule h (orderedWedge M i) = (-1 : Γ(P M.p, W)) ^ i.val •
      (show Γ(TopForms M, W) from
        exteriorProduct (Ω₁ M) n W (fun a => restrictModule h (chartDifferential M i a))) := by
  unfold orderedWedge
  rw [restrictModule_smul, restrict_exteriorProduct]
  change (P M.p).presheaf.map (homOfLE h).op
      ((-1 : Γ(P M.p, chart M.G {i})) ^ i.val) • _ = _
  rw [map_pow, map_neg, map_one]
  rfl

private theorem orderedWedge_isFrame {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Fin (n + 1)) :
    IsIso (sectionMap (orderedWedge M i)) := by
  let U := chart M.G {i}
  obtain ⟨b, hb⟩ := frame_of_principal_bases (standardIntersection_affine M
    (Finset.singleton_nonempty i)) (chartDifferential M i) (principalChartBasis M i)
  obtain ⟨c, hc⟩ := _root_.SchemeFoundations.exteriorPower_hasDeterminantFrame (Ω₁ M) U n b
  apply (isIso_sectionMap_iff _).2
  intro W h
  let T : Over U := Over.mk (homOfLE h)
  let d := c.basis T
  have hd : d 0 = exteriorProduct (Ω₁ M) n W
      (fun a => restrictModule h (chartDifferential M i a)) := by
    refine (hc T).trans ?_
    congr 1
    exact funext (hb T)
  change Function.Bijective (fun r : Γ(P M.p, W) => r • restrictModule h (orderedWedge M i))
  simp only [restrict_orderedWedge, ← hd, smul_smul]
  let sign : Γ(P M.p, W) := (-1 : Γ(P M.p, W)) ^ i.val
  have hs : IsUnit sign := (isUnit_one.neg : IsUnit (-1 : Γ(P M.p, W))).pow _
  let e := (Equiv.funUnique (Fin 1) Γ(P M.p, W)).symm.trans d.equivFun.symm.toEquiv
  have he (r : Γ(P M.p, W)) : e r = r • d 0 := by
    change d.equivFun.symm (fun _ => r) = _
    rw [Module.Basis.equivFun_symm_apply, Finset.univ_unique, Finset.sum_singleton]
    rfl
  exact (funext (fun r => he (r * sign))) ▸
    e.bijective.comp (IsUnit.isUnit_iff_mulRight_bijective.mp hs)

end ExteriorFrames

section PinnedTransition

open DerivedFormalization
open ProjectiveTopForms
open ProjectiveTwists (chart structureSections OpensOfProj)

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {k : Type u} [Field k]

private theorem restrict_chartForm (i : Fin (n + 1)) {W : OpensOfProj k n}
    (h : W ≤ chart k n i) :
    restrictForms k n n (homOfLE h).op (chartForm k n i) =
      (-1 : structureSections k n W) ^ i.val •
        exteriorPower.ιMulti _ _ (fun a =>
          KaehlerDifferential.D k _
            (restrictFunctions k n (homOfLE h).op (chartCoordinate k n i (i.succAbove a)))) := by
  unfold chartForm
  rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one]
  congr 1
  unfold restrictForms
  rw [exteriorMap_ιMulti]
  congr 1
  funext a
  exact differentialMap_D _ _

private theorem pinnedRawTransition (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    let W := chart k n i ⊓ chart k n j
    let hi : W ≤ chart k n i := inf_le_left
    let hj : W ≤ chart k n j := inf_le_right
    ∃ v : (structureSections k n W)ˣ,
      (v : structureSections k n W) =
        restrictFunctions k n (homOfLE hi).op (chartCoordinate k n i j) ∧
      restrictForms k n n (homOfLE hj).op (chartForm k n j) =
        (↑(v ^ canonicalDegree n) : structureSections k n W) •
          restrictForms k n n (homOfLE hi).op (chartForm k n i) := by
  let W := chart k n i ⊓ chart k n j
  let hi : op (chart k n i) ⟶ op W := (homOfLE inf_le_left).op
  let hj : op (chart k n j) ⟶ op W := (homOfLE inf_le_right).op
  obtain ⟨v, hv, ht⟩ := topFormsTransition k n hn i j
  refine ⟨v, hv, ?_⟩
  have hb (T : OpensOfProj k n)
      (h : (pinnedSpace k n).basicOpen (chartCoordinate k n i j) = T) :
      Function.Injective (fun ω : Forms k n n T => (toFormsSheaf k n n).app (op T) ω) := by
    subst T
    exact (topFormsOnPrincipalOpen k n hn i (chartCoordinate k n i j)).1
  apply hb W (pinnedOverlap_basicOpen (k := k) i j)
  let e := toFormsSheaf k n n
  have hi' := PresheafOfModules.naturality_apply e hi (chartForm k n i)
  have hj' := PresheafOfModules.naturality_apply e hj (chartForm k n j)
  change e.app (op W) (restrictForms k n n hj (chartForm k n j)) =
    e.app (op W) ((↑(v ^ canonicalDegree n) : structureSections k n W) •
      restrictForms k n n hi (chartForm k n i))
  rw [(e.app (op W)).hom.map_smul]
  exact hj'.trans (ht.trans (congrArg (fun x => (↑(v ^ canonicalDegree n) :
    structureSections k n W) • x) hi'.symm))

end PinnedTransition

section Overlap

open DerivedFormalization
open private restrictRing_comp restrictModule_comp restrictModule_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private transitionUnit transitionUnit_spec from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {k : Type u} [Field k] (M : ProjectiveComparison (CommRingCat.of k) n)

private theorem traceDegree_eq : traceDegree n = ProjectiveTopForms.canonicalDegree n := by
  simp [traceDegree, ProjectiveTopForms.canonicalDegree]
  omega

private def toSharedForms {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W)
    (e : CommRingCat.KaehlerDifferential (baseMap M V) ≅
      PresheafOfModulesOfCommRing.obj (R := (P M.p).presheaf) (Ω₁ M).val (op V)) :
    ProjectiveTopForms.Forms k n n W →ₛₗ[RingHomClass.toRingHom (pullRingEquiv M h).symm]
      Γ(TopForms M, V) := by
  let E := exteriorPowerPresheaf (R := (P M.p).presheaf) (Ω₁ M).val n
  let u : E ⟶ (TopForms M).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 (P M.p).ringCatSheaf.obj) (𝟙 _)
  exact (u.app (op V)).hom.comp (ProjectiveTopForms.exteriorMap _
    (differentialComparison M h e).symm.toLinearMap n)

private theorem toSharedForms_wedge {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W)
    (e : CommRingCat.KaehlerDifferential (baseMap M V) ≅
      PresheafOfModulesOfCommRing.obj (R := (P M.p).presheaf) (Ω₁ M).val (op V))
    (v : Fin n → ProjectiveTopForms.Differentials k n W) :
    toSharedForms M h e (exteriorPower.ιMulti _ _ v) =
      exteriorProduct (Ω₁ M) n V (fun a => (differentialComparison M h e).symm (v a)) := by
  let E := exteriorPowerPresheaf (R := (P M.p).presheaf) (Ω₁ M).val n
  let t : E ⟶ (TopForms M).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 (P M.p).ringCatSheaf.obj) (𝟙 _)
  let g := (differentialComparison M h e).symm.toLinearMap
  change t.app (op V) (ProjectiveTopForms.exteriorMap _ g n (exteriorPower.ιMulti _ _ v)) =
    t.app (op V) (exteriorPower.ιMulti _ _ (g ∘ v))
  exact congrArg (t.app (op V)) (ProjectiveTopForms.exteriorMap_ιMulti _ g n v)

private theorem toSharedForms_chartForm {V : (P M.p).Opens} {W : (pinnedSpace k n).Opens}
    (h : pinnedMap M ⁻¹ᵁ V = W)
    (e : CommRingCat.KaehlerDifferential (baseMap M V) ≅
      PresheafOfModulesOfCommRing.obj (R := (P M.p).presheaf) (Ω₁ M).val (op V))
    (he : Specs.SchemeFoundations.QuasiCoherentDifferentials.AffineSectionsComparison
      (structuralMap M) V ⊤ le_top e)
    (i : Fin (n + 1)) (hi : V ≤ chart M.G {i}) (hi' : W ≤ ProjectiveTwists.chart k n i) :
    toSharedForms M h e
      (ProjectiveTopForms.restrictForms k n n (homOfLE hi').op
        (ProjectiveTopForms.chartForm k n i)) =
      restrictModule hi (orderedWedge M i) := by
  rw [restrict_chartForm, LinearMap.map_smulₛₗ, map_pow, map_neg, map_one,
    restrict_orderedWedge, toSharedForms_wedge]
  congr 2
  funext a
  apply (differentialComparison M h e).injective
  rw [LinearEquiv.apply_symm_apply]
  have hr := (pullRingEquiv_restrict M (pinnedComparison_chart k M i) h hi hi'
    (coordinateRatio M i (i.succAbove a))).trans
    (congrArg (restrictRing hi') (pullRingEquiv_ratio M i (i.succAbove a)))
  change _ = differentialComparison M h e (restrictModule hi (chartDifferential M i a))
  unfold chartDifferential
  rw [restrict_differential]
  exact (congrArg (CommRingCat.KaehlerDifferential.d (f := pinnedBaseMap W)) hr.symm).trans
    (differentialComparison_d M h e he _).symm

private theorem orderedWedge_overlap (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    let V := chart M.G {i} ⊓ chart M.G {j}
    let hi : V ≤ chart M.G {i} := inf_le_left
    let hj : V ≤ chart M.G {j} := inf_le_right
    restrictModule hj (orderedWedge M j) =
      (↑(transitionUnit i j hi hj ^ traceDegree n) : Γ(P M.p, V)) •
        restrictModule hi (orderedWedge M i) := by
  let V := chart M.G {i} ⊓ chart M.G {j}
  let W := ProjectiveTwists.chart k n i ⊓ ProjectiveTwists.chart k n j
  let hi : V ≤ chart M.G {i} := inf_le_left
  let hj : V ≤ chart M.G {j} := inf_le_right
  let hi' : W ≤ ProjectiveTwists.chart k n i := inf_le_left
  let hj' : W ≤ ProjectiveTwists.chart k n j := inf_le_right
  have h : pinnedMap M ⁻¹ᵁ V = W := by
    change pinnedMap M ⁻¹ᵁ (chart M.G {i} ⊓ chart M.G {j}) = W
    rw [Scheme.Hom.preimage_inf, pinnedComparison_chart k M i, pinnedComparison_chart k M j]
  have hW : IsAffineOpen (X := pinnedSpace k n) W := by
    change IsAffineOpen (X := pinnedSpace k n)
      (ProjectiveTwists.chart k n i ⊓ ProjectiveTwists.chart k n j)
    rw [← pinnedOverlap_basicOpen (k := k) i j]
    exact (ProjectiveTopForms.chart_isAffine k n i).basicOpen
      (ProjectiveTopForms.chartCoordinate k n i j)
  have hV : IsAffineOpen V := by
    have h' := hW.image_of_isOpenImmersion (pinnedMap M)
    rwa [← h, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.opensRange_of_isIso, top_inf_eq] at h'
  obtain ⟨e, he⟩ := QuasiCoherentDifferentials.affine_sections (structuralMap M) V ⊤ hV
    (isAffineOpen_top _) le_top
  obtain ⟨v, hv, hω⟩ := pinnedRawTransition (k := k) hn i j
  have h' := congrArg (toSharedForms M h e) hω
  rw [LinearMap.map_smulₛₗ, toSharedForms_chartForm M h e he j hj hj',
    toSharedForms_chartForm M h e he i hi hi'] at h'
  let r := transitionUnit i j hi hj
  let R := pullRingEquiv M h
  have hR : Units.map R.toRingHom.toMonoidHom r = v := by
    apply Units.ext
    change R (r : Γ(P M.p, V)) = v.val
    have hr : (r : Γ(P M.p, V)) = restrictRing hi (coordinateRatio M i j) := by
      rw [transitionUnit_spec, coordinateRatio, restrictRing_comp]
    rw [hr]
    exact (pullRingEquiv_restrict M (pinnedComparison_chart k M i) h hi hi'
      (coordinateRatio M i j)).trans ((congrArg (restrictRing hi')
        (pullRingEquiv_ratio M i j)).trans hv.symm)
  have hz :
      R.symm ((v ^ ProjectiveTopForms.canonicalDegree n).val) =
        (↑(r ^ traceDegree n) : Γ(P M.p, V)) := by
    apply R.injective
    rw [RingEquiv.apply_symm_apply, ← traceDegree_eq, ← hR]
    exact congrArg Units.val (map_zpow (Units.map R.toRingHom.toMonoidHom) r (traceDegree n)).symm
  change restrictModule hj (orderedWedge M j) =
    (↑(r ^ traceDegree n) : Γ(P M.p, V)) • restrictModule hi (orderedWedge M i)
  rw [← hz]
  exact h'

end Overlap

section Gluing

open private Frame Frame.mk Frame.sec FrameTransition transferIso transfer_local localTransfer Frame.linear
  Frame.linear_apply initialFrame twistFrame twistFrame_change transitionUnit
  homOn_determined Frame.dualMap Frame.dual_value Frame.power_sec Frame.dualSection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private restrictModule_comp restrictModule_smul restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

private theorem twistFrame_sec (M : ProjectiveComparison A n) (i : Fin (n + 1)) :
    Frame.sec (twistFrame M.D (traceDegree n) i) = canonicalFrame M i := by
  let a := initialFrame M.D i
  have h : Frame.dualMap a = M.T.dualMap i :=
    homOn_determined a _ _ ((Frame.dual_value a).trans (M.T.dualMap_value i).symm)
  change Frame.sec (twistFrame M.D (traceDegree n) i) = _
  refine (Frame.power_sec a _).trans ?_
  unfold Frame.dualSection canonicalFrame
  rw [h]
  rfl

private theorem canonicalFormsPositive {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) (hn : 1 ≤ n) :
    ∃ e : TopForms M ≅ CanonicalTwist M,
      ∀ i, e.hom.app (chart M.G {i}) (orderedWedge M i) = canonicalFrame M i := by
  let a (i : Fin (n + 1)) : Frame (TopForms M) (chart M.G {i}) :=
    Frame.mk (orderedWedge M i) (orderedWedge_isFrame M i)
  let b (i : Fin (n + 1)) : Frame (CanonicalTwist M) (chart M.G {i}) :=
    twistFrame M.D (traceDegree n) i
  have h : FrameTransition a b := by
    intro i j W hi hj
    let V := chart M.G {i} ⊓ chart M.G {j}
    let k : W ≤ V := le_inf hi hj
    let r : Γ(P M.p, V) := ↑(transitionUnit (G := M.G) i j (W := V) inf_le_left inf_le_right ^ traceDegree n)
    have h₁ := congrArg (restrictModule k) (orderedWedge_overlap M hn i j)
    have h₂ := congrArg (restrictModule k)
      (twistFrame_change M.D (traceDegree n) i j (W := V) inf_le_left inf_le_right)
    rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at h₁ h₂
    exact ⟨restrictRing k r, h₁, h₂⟩
  refine ⟨transferIso a b M.C.cover h, fun i => ?_⟩
  have ha : Frame.linear (a i) le_rfl (1 : Γ(P M.p, chart M.G {i})) = orderedWedge M i := by
    rw [Frame.linear_apply, one_smul, restrictModule_refl]
  have hb : Frame.linear (b i) le_rfl (1 : Γ(P M.p, chart M.G {i})) = canonicalFrame M i := by
    rw [Frame.linear_apply, one_smul, restrictModule_refl]
    exact twistFrame_sec M i
  change (transferIso a b M.C.cover h).hom.app (chart M.G {i}) _ = _
  rw [← ha, ← hb]
  refine (transfer_local a b M.C.cover h i le_rfl _).trans ?_
  change Frame.linear (b i) le_rfl ((Frame.linear (a i) le_rfl).symm
    (Frame.linear (a i) le_rfl (1 : Γ(P M.p, chart M.G {i})))) = _
  rw [LinearEquiv.symm_apply_apply]

end Gluing

/-- The signed, increasingly ordered chart differentials identify the top exterior
power of the relative differential sheaf with the displayed signed twist. -/
theorem canonicalForms : CanonicalFormsStatement.{u} := by
  intro k _ n M
  cases n with
  | zero => exact canonicalFormsZero M
  | succ n => exact canonicalFormsPositive M (Nat.succ_le_succ (Nat.zero_le n))

end SchemeFoundations.AmbientProjectiveCanonicalForms
