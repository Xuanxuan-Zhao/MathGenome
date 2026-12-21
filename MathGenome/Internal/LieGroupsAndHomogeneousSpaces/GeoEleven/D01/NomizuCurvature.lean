import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuConstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerCartan

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuBijection
open Function Set
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.NomizuCurvature

open Specs.GeoEleven
open Specs.GeoEleven.NomizuCurvature Specs.GeoEleven.NomizuBijection
open Specs.GeoEleven.NomizuConstruction Specs.GeoEleven.ReductiveDefs Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.ExteriorCalculus (invariantEvaluation bracketTerms)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option maxHeartbeats 600000

section Calculus

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, V)
local notation "𝒳" => ((g : G) → TangentSpace I g)

private def along (U : 𝒳) (f : G → V) (g : G) : V :=
  mvfderiv I f g (U g)

private theorem exterior_one
    (η : Specs.GeoEleven.Forms.FormValue (M := G) I 1 V)
    (hη : Specs.GeoEleven.Forms.IsSmoothValue I η)
    (U W : 𝒳) (hU : Fields.SmoothFieldValue I U) (hW : Fields.SmoothFieldValue I W) (g : G) :
    Specs.GeoEleven.Forms.exteriorDerivativeValue I η g ![U g, W g] =
      along U (fun k => η k (fun _ => W k)) g -
      along W (fun k => η k (fun _ => U k)) g -
      η g (fun _ => Fields.fieldBracketValue I U W g) := by
  let X : Fin 2 → 𝒳 := ![U, W]
  have hX (i : Fin 2) : Fields.SmoothFieldOnValue I (X i) univ := by
    fin_cases i
    · exact hU.contMDiffOn
    · exact hW.contMDiffOn
  have hv : (fun i => X i g) = ![U g, W g] := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, Forms.exteriorDerivative_apply_fields isOpen_univ hη hX g (mem_univ g)]
  have hr (i : Fin 2) (k : G) :
      i.removeNth (fun j => X j k) = fun _ => X (i.succAbove 0) k := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  unfold invariantEvaluation
  simp only [hr]
  simp [bracketTerms, X, Fields.fieldBracketWithinValue, Fields.fieldBracketValue, along,
    sub_eq_add_neg]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The derivative commutator on vector-valued functions follows from d² = 0. -/
private theorem along_commutator (U W : 𝒳)
    (hU : Fields.SmoothFieldValue I U) (hW : Fields.SmoothFieldValue I W)
    (f : G → V) (hf : ContMDiff I J ∞ f) (g : G) :
    along U (along W f) g - along W (along U f) g -
      along (Fields.fieldBracketValue I U W) f g = 0 := by
  let η := Specs.GeoEleven.Forms.ofFunctionValue I f
  have hη : Specs.GeoEleven.Forms.IsSmoothValue I η :=
    (Forms.isSmooth_ofFunction_iff_contMDiff I f).mpr hf
  have he := exterior_one _ (Forms.isSmooth_exteriorDerivative hη) U W hU hW g
  have hd : Specs.GeoEleven.Forms.exteriorDerivativeValue I
      (Specs.GeoEleven.Forms.exteriorDerivativeValue I η) = fun _ => 0 :=
    Forms.exteriorDerivative_exteriorDerivative hη
  change Specs.GeoEleven.Forms.exteriorDerivativeValue I
      (Specs.GeoEleven.Forms.exteriorDerivativeValue I η) g ![U g, W g] = _ at he
  rw [hd] at he
  have eval (U : 𝒳) (k : G) :
      Specs.GeoEleven.Forms.exteriorDerivativeValue I η k (fun _ => U k) = along U f k :=
    Forms.exteriorDerivative_ofFunction I (hf.mdifferentiableAt (by simp)) _
  have hW' : (fun k => Specs.GeoEleven.Forms.exteriorDerivativeValue I η k (fun _ => W k)) =
      along W f := funext (eval W)
  have hU' : (fun k => Specs.GeoEleven.Forms.exteriorDerivativeValue I η k (fun _ => U k)) =
      along U f := funext (eval U)
  change (0 : V) = along U (fun k => Specs.GeoEleven.Forms.exteriorDerivativeValue I η k (fun _ => W k)) g -
    along W (fun k => Specs.GeoEleven.Forms.exteriorDerivativeValue I η k (fun _ => U k)) g -
    Specs.GeoEleven.Forms.exteriorDerivativeValue I η g
      (fun _ => Fields.fieldBracketValue I U W g) at he
  rw [hW', hU', eval] at he
  exact he.symm

private theorem along_add (U : 𝒳) (f h : G → V) (g : G)
    (hf : MDifferentiableAt I J f g) (hh : MDifferentiableAt I J h g) :
    along U (fun k => f k + h k) g = along U f g + along U h g := by
  simp only [along, mvfderiv_fun_add hf hh, add_apply]

private theorem along_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : 𝒳) (L : G → F →L[ℝ] V) (f : G → F) (g : G)
    (hL : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] V) L g)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f g) :
    along U (fun k => L k (f k)) g = along U L g (f g) + L g (along U f g) := by
  have hA := (hasFDerivAt_fst (𝕜 := ℝ) (p := (L g, f g))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (L g, f g)))
  have hp : HasMFDerivAt I 𝓘(ℝ, (F →L[ℝ] V) × F) (fun k => (L k, f k)) g
      ((mfderiv I 𝓘(ℝ, F →L[ℝ] V) L g).prod (mfderiv I 𝓘(ℝ, F) f g)) :=
    ⟨hL.continuousAt.prodMk hf.continuousAt, hL.hasMFDerivAt.2.prodMk hf.hasMFDerivAt.2⟩
  have hc := hA.hasMFDerivAt.comp g hp
  have eq := congrArg (fun T : TangentSpace I g →L[ℝ] V => T (U g)) hc.mfderiv
  exact eq.trans (add_comm _ _)

private theorem along_bilinear {F D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (U : 𝒳) (b : D →L[ℝ] F →L[ℝ] V) (a : G → D) (f : G → F) (g : G)
    (ha : MDifferentiableAt I 𝓘(ℝ, D) a g)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f g) :
    along U (fun k => b (a k) (f k)) g =
      b (along U a g) (f g) + b (a g) (along U f g) := by
  change along U (fun k => (b ∘ a) k (f k)) g = _
  have hB : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, F →L[ℝ] V) b (a g) :=
    b.differentiableAt.mdifferentiableAt
  rw [along_clm_apply U (b ∘ a) f g (hB.comp g ha) hf]
  have hh : along U (b ∘ a) g = b (along U a g) := by
    rw [along, mvfderiv_comp_apply g hB ha]
    simp [mvfderiv, mfderiv_eq_fderiv, along]
  rw [hh]
  rfl

private theorem smooth_along (U : 𝒳) (f : G → V)
    (hU : Fields.SmoothFieldValue I U) (hf : ContMDiff I J ∞ f) :
    ContMDiff I J ∞ (along U f) :=
  (contMDiff_snd_tangentBundle_modelSpace V J).comp
    ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hU)

end Calculus

section Lift

open private connectionForm smooth_coordinates fieldCoordinates horizontalLift
  horizontalLift_projects horizontalLift_smooth frame_origin from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuConstruction

variable {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] {H : Subgroup G}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [ChartedSpace B (G ⧸ H)]
  [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)] [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, B)
local notation "𝔤" => GroupLieAlgebra I G
local notation "π" => (QuotientGroup.mk : G → G ⧸ H)
local notation "𝒳" => ((g : G) → TangentSpace I g)
local notation "Field" => SmoothVectorFieldValue (M := G ⧸ H) J
local notation "𝓕" => frameValue (E := E) (B := B) (H := H)
local notation "θ" => Specs.GeoEleven.MaurerForm.maurerFormValue (E := E) (G := G)

variable (P : ReductivePresentationValue (E := E) H)
variable (hb : ∀ g : G, Bijective (fun x : P.m =>
    frameValue (E := E) (H := H) (B := B) g x))

private def component (X : Field) (g : G) : E :=
  (fieldCoordinates P hb X g).val

private theorem component_sub (X Y : Field) (g : G) :
    component P hb (X - Y) g = component P hb X g - component P hb Y g :=
  ((P.m.subtype).comp (LinearEquiv.ofBijective ((𝓕 g).toLinearMap.comp P.m.subtype) (hb g)).symm.toLinearMap).map_sub
    (X (π g)) (Y (π g))

variable (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E)
  (G := G) (M := G ⧸ H) 𝓘(ℝ, B))
variable (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (QuotientGroup.mk : G → G ⧸ H))

include hs hπ in
private theorem component_smooth (X : Field) :
    ContMDiff I I ∞ (component P hb X) :=
  smooth_coordinates P hb hπ hs X

/-- The lifted connection coefficients, extended in the second input by projection. -/
private def connectionCoefficients (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) :
    E →L[ℝ] E →L[ℝ] E :=
  ((connectionForm P α).compl₂ (projMValue P)).toContinuousBilinearMap

private theorem connectionCoefficients_apply (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (a : 𝔤) (z : P.m) :
    connectionCoefficients P α a z.val =
      InfinitesimalAdjoint.adValue (E := E) (G := G) (projHValue P a) z +
        (α (projMValue P a) z : 𝔤) := by
  have hz : projMValue P z.val = z := Submodule.projectionOnto_apply_left _ _
  change connectionForm P α a (projMValue P z.val) = _
  rw [hz]
  rfl

private theorem connectionCoefficients_horizontal (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (x z : P.m) : connectionCoefficients P α x.val z.val = (α x z).val := by
  rw [connectionCoefficients_apply, show projMValue P x.val = x from
    Submodule.projectionOnto_apply_left _ _, show projHValue P x.val = 0 from
    Submodule.projectionOnto_apply_right _ _, Submodule.coe_zero, map_zero,
    LinearMap.zero_apply, zero_add]

include hs hπ in
private theorem along_component_mem (U : 𝒳) (Y : Field) (g : G) :
    (along (V := E) U (component P hb Y) g : E) ∈ P.m := by
  let p : E →L[ℝ] E := (P.m.subtype.comp (projMValue P)).toContinuousLinearMap
  have hh : p ∘ component P hb Y = component P hb Y := by
    funext k
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left _
      (fieldCoordinates P hb Y k))
  have hp : MDifferentiableAt I I p (component P hb Y g) :=
    p.differentiableAt.mdifferentiableAt
  have hd := mvfderiv_comp_apply g hp
    ((component_smooth P hb hs hπ Y).mdifferentiableAt (by simp)) (U g)
  rw [hh] at hd
  change along U (component P hb Y) g = _ at hd
  have hd' : along U (component P hb Y) g = p (along U (component P hb Y) g) := by
    rw [mvfderiv, mfderiv_eq_fderiv, p.fderiv] at hd
    exact hd
  rw [hd']
  exact (projMValue P (along (V := E) U (component P hb Y) g)).property

include hπ in
private theorem component_cov
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (A : AffineConnectionValue (M := G ⧸ H) J)
    (hA : RealizesValue P α hs hb A) (X Y : Field) (U : 𝒳)
    (hU : Fields.FieldsRelatedValue I J π U X) (g : G) :
    component P hb (A.cov X Y) g =
      along U (component P hb Y) g +
      connectionCoefficients P α (θ g (fun _ => U g)) (component P hb Y g) := by
  let w := fieldCoordinates P hb Y g
  let d : E := along U (component P hb Y) g
  let r : E := correctionValue P α g (U g) w
  have hm : d + r ∈ P.m :=
    P.m.add_mem (along_component_mem P hb hs hπ U Y g)
      (GeoEleven.NomizuConstruction.correction_mem P α g (U g) w)
  have he : A.cov X Y (π g) = 𝓕 g (d + r) := hA.2.1 g (U g) X Y (hU g)
  have hi := (LinearEquiv.ofBijective ((𝓕 g).toLinearMap.comp P.m.subtype) (hb g)).symm_apply_apply
    (⟨d + r, hm⟩ : P.m)
  change coordinatesValue P g (hb g) (𝓕 g (d + r)) = ⟨d + r, hm⟩ at hi
  change (coordinatesValue P g (hb g) (A.cov X Y (π g))).val = _
  rw [he, hi]
  change d + r = d + connectionCoefficients P α (θ g (fun _ => U g)) w.val
  rw [connectionCoefficients_apply P α _ w]
  rfl

private theorem theta_lift (X : Field) (g : G) :
    θ g (fun _ => horizontalLift P hb X g) = component P hb X g :=
  (maurerForm_leftFrame (E := E) g).1 _

private def groupBracket (x y : E) : E :=
  (show 𝔤 from ⁅(show 𝔤 from x), (show 𝔤 from y)⁆)

private theorem theta_bracket (U W : 𝒳)
    (hU : Fields.SmoothFieldValue I U) (hW : Fields.SmoothFieldValue I W) (g : G) :
    θ g (fun _ => Fields.fieldBracketValue I U W g) =
      along U (fun k => θ k (fun _ => W k)) g -
      along W (fun k => θ k (fun _ => U k)) g +
      groupBracket (E := E) (G := G) (θ g (fun _ => U g)) (θ g (fun _ => W g)) := by
  have h := maurerCartan (E := E) g ![U g, W g]
  change Specs.GeoEleven.Forms.exteriorDerivativeValue I θ g ![U g, W g] +
    (1 / 2 : ℝ) • ((2 : ℝ) •
      groupBracket (E := E) (G := G) (θ g (fun _ => U g)) (θ g (fun _ => W g))) = 0 at h
  rw [exterior_one _ maurerForm_smooth U W hU hW g, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  have h' : along U (fun k => θ k (fun _ => W k)) g -
      along W (fun k => θ k (fun _ => U k)) g +
      groupBracket (E := E) (G := G) (θ g (fun _ => U g)) (θ g (fun _ => W g)) =
      θ g (fun _ => Fields.fieldBracketValue I U W g) := by
    apply sub_eq_zero.mp
    convert h using 1
    abel
  exact h'.symm

open private directions_le_cosetDifferential_ker from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy

include hπ in
private theorem frame_origin_project (a : 𝔤) :
    𝓕 1 a = 𝓕 1 (projMValue P a) := by
  have hker := directions_le_cosetDifferential_ker (E := E) (F := B) H P.isClosed hπ _
    (GeoEleven.subgroupLieSubmodule_eq_directions (E := E) H P.isClosed)
  have hh : mfderiv I J π (1 : G) (projHValue P a) = 0 :=
    hker (projHValue P a).property
  rw [frame_origin]
  calc
    mfderiv I J π (1 : G) a = mfderiv I J π (1 : G)
        ((projHValue P a : 𝔤) + (projMValue P a : 𝔤)) :=
      congrArg _ (Submodule.projection_add_projection_eq_self P.isCompl a).symm
    _ = _ := by rw [map_add, hh, zero_add]

private theorem component_at_origin
    (e : P.m ≃ₗ[ℝ] TangentSpace J (π 1))
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (X : Field) : fieldCoordinates P hb X 1 = e.symm (X (π 1)) := by
  apply e.injective
  rw [he, e.apply_symm_apply, ← frame_origin]
  exact horizontalLift_projects P hb X 1

include hs hπ in
private theorem bracket_related (X Y : Field) :
    Fields.FieldsRelatedValue I J π
      (Fields.fieldBracketValue I (horizontalLift P hb X) (horizontalLift P hb Y))
      (smoothFieldBracketValue X Y) :=
  GeoEleven.fieldsRelated_bracket hπ
    (horizontalLift_smooth P hb hπ hs X) (horizontalLift_smooth P hb hπ hs Y)
    X.contMDiff Y.contMDiff (horizontalLift_projects P hb X) (horizontalLift_projects P hb Y)

include hπ in
private theorem torsion_components (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (A : AffineConnectionValue (M := G ⧸ H) J) (hA : RealizesValue P α hs hb A)
    (X Y : Field) :
    let x : P.m := fieldCoordinates P hb X 1
    let y : P.m := fieldCoordinates P hb Y 1
    component P hb (affineTorsionValue A X Y) 1 =
      (α x y - α y x - bracketMValue P x y : P.m).val := by
  let U := horizontalLift P hb X
  let W := horizontalLift P hb Y
  let x : P.m := fieldCoordinates P hb X 1
  let y : P.m := fieldCoordinates P hb Y 1
  let d : E := along (V := E) U (component P hb Y) 1 - along (V := E) W (component P hb X) 1
  let q : E := θ 1 (fun _ => Fields.fieldBracketValue I U W 1)
  have hq : q = d + groupBracket (E := E) (G := G) x.val y.val := by
    have h := theta_bracket U W
      (horizontalLift_smooth P hb hπ hs X) (horizontalLift_smooth P hb hπ hs Y) 1
    simp only [U, W, theta_lift] at h
    exact h
  have hf : 𝓕 1 q = smoothFieldBracketValue X Y (π 1) := by
    change mfderiv I J π (1 : G)
      (mfderiv I I (Specs.GeoEleven.LieGroups.leftTranslationValue (1 : G)) (1 : G) q) = _
    rw [(maurerForm_leftFrame (E := E) (1 : G)).2]
    exact bracket_related P hb hs hπ X Y 1
  have hc : fieldCoordinates P hb (smoothFieldBracketValue X Y) 1 = projMValue P q := by
    apply (hb 1).1
    change 𝓕 1 (fieldCoordinates P hb (smoothFieldBracketValue X Y) 1) =
      𝓕 1 (projMValue P q)
    exact (horizontalLift_projects P hb (smoothFieldBracketValue X Y) 1).trans
      (hf.symm.trans (frame_origin_project P hπ q))
  have hm : d ∈ P.m := P.m.sub_mem
    (along_component_mem P hb hs hπ U Y 1) (along_component_mem P hb hs hπ W X 1)
  have hp : component P hb (smoothFieldBracketValue X Y) 1 =
      d + (show E from (bracketMValue P x y).val) := by
    change (fieldCoordinates P hb (smoothFieldBracketValue X Y) 1).val = _
    rw [hc, hq, map_add, Submodule.coe_add, show projMValue P d = ⟨d, hm⟩ from
      Submodule.projectionOnto_apply_left _ (⟨d, hm⟩ : P.m)]
    rfl
  unfold affineTorsionValue
  rw [component_sub, component_sub, hp,
    component_cov P hb hs hπ α A hA X Y U (horizontalLift_projects P hb X),
    component_cov P hb hs hπ α A hA Y X W (horizontalLift_projects P hb Y)]
  have hU : θ 1 (fun _ => U 1) = x.val := theta_lift P hb X 1
  have hW : θ 1 (fun _ => W 1) = y.val := theta_lift P hb Y 1
  rw [hU, hW]
  change (_ + connectionCoefficients P α x.val y.val) -
    (_ + connectionCoefficients P α y.val x.val) - _ = _
  rw [connectionCoefficients_horizontal, connectionCoefficients_horizontal]
  simp only [Submodule.coe_sub]
  dsimp [d]
  abel

include hπ in
private theorem curvature_components (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (A : AffineConnectionValue (M := G ⧸ H) J) (hA : RealizesValue P α hs hb A)
    (X Y Z : Field) :
    let x : P.m := fieldCoordinates P hb X 1
    let y : P.m := fieldCoordinates P hb Y 1
    let z : P.m := fieldCoordinates P hb Z 1
    component P hb (affineCurvatureValue A X Y Z) 1 =
      (α x (α y z)).val - (α y (α x z)).val - (α (bracketMValue P x y) z).val -
        InfinitesimalAdjoint.adValue (E := E) (G := G) (bracketHValue P x y) z := by
  let U := horizontalLift P hb X
  let W := horizontalLift P hb Y
  let S := Fields.fieldBracketValue I U W
  let a := component P hb X
  let c := component P hb Y
  let f := component P hb Z
  let b := connectionCoefficients P α
  have sa := component_smooth P hb hs hπ X
  have sc := component_smooth P hb hs hπ Y
  have sf := component_smooth P hb hs hπ Z
  have sU := horizontalLift_smooth P hb hπ hs X
  have sW := horizontalLift_smooth P hb hπ hs Y
  have dU := smooth_along U f sU sf
  have dW := smooth_along W f sW sf
  have sb (k : G → E) (hk : ContMDiff I I ∞ k) :
      ContMDiff I I ∞ (fun g => b (k g) (f g)) :=
    (b.contDiff.contMDiff.comp hk).clm_apply sf
  have hXZ : component P hb (A.cov X Z) = fun g => along U f g + b (a g) (f g) := by
    funext g
    simpa only [U, W, theta_lift] using component_cov P hb hs hπ α A hA X Z U
      (horizontalLift_projects P hb X) g
  have hYZ : component P hb (A.cov Y Z) = fun g => along W f g + b (c g) (f g) := by
    funext g
    simpa only [U, W, theta_lift] using component_cov P hb hs hπ α A hA Y Z W
      (horizontalLift_projects P hb Y) g
  have hθ : θ 1 (fun _ => S 1) =
      along U c 1 - along W a 1 + groupBracket (E := E) (G := G) (a 1) (c 1) := by
    simpa only [U, W, S, theta_lift] using theta_bracket U W sU sW 1
  -- Expand the three pulled-back covariant derivatives before cancelling second derivatives.
  have hcomm := along_commutator U W sU sW f sf 1
  change along U (along W f) 1 - along W (along U f) 1 - along S f 1 = 0 at hcomm
  unfold affineCurvatureValue
  rw [component_sub, component_sub,
    component_cov P hb hs hπ α A hA X (A.cov Y Z) U (horizontalLift_projects P hb X),
    component_cov P hb hs hπ α A hA Y (A.cov X Z) W (horizontalLift_projects P hb Y),
    component_cov P hb hs hπ α A hA (smoothFieldBracketValue X Y) Z S
      (bracket_related P hb hs hπ X Y),
    hXZ, hYZ]
  have htU : θ 1 (fun _ => U 1) = a 1 := theta_lift P hb X 1
  have htW : θ 1 (fun _ => W 1) = c 1 := theta_lift P hb Y 1
  rw [htU, htW, hθ]
  change (along U (fun g => along W f g + b (c g) (f g)) 1 +
      b (a 1) (along W f 1 + b (c 1) (f 1))) -
    (along W (fun g => along U f g + b (a g) (f g)) 1 +
      b (c 1) (along U f 1 + b (a 1) (f 1))) -
    (along S f 1 + b (along U c 1 - along W a 1 + groupBracket (E := E) (G := G) (a 1) (c 1)) (f 1)) = _
  rw [along_add U _ _ _ (dW.mdifferentiableAt (by simp)) ((sb c sc).mdifferentiableAt (by simp)),
    along_add W _ _ _ (dU.mdifferentiableAt (by simp)) ((sb a sa).mdifferentiableAt (by simp)),
    along_bilinear U b c f 1 (sc.mdifferentiableAt (by simp)) (sf.mdifferentiableAt (by simp)),
    along_bilinear W b a f 1 (sa.mdifferentiableAt (by simp)) (sf.mdifferentiableAt (by simp))]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [← sub_eq_zero.mp hcomm]
  let x : P.m := fieldCoordinates P hb X 1
  let y : P.m := fieldCoordinates P hb Y 1
  let z : P.m := fieldCoordinates P hb Z 1
  calc
    _ = b x.val (b y.val z.val) - b y.val (b x.val z.val) -
          b (groupBracket (E := E) (G := G) x.val y.val) z.val := by abel
    _ = _ := by
      dsimp only [b]
      rw [connectionCoefficients_horizontal P α y z, connectionCoefficients_horizontal P α x z,
        connectionCoefficients_horizontal P α x (α y z),
        connectionCoefficients_horizontal P α y (α x z), connectionCoefficients_apply P α _ z]
      change (show E from (α x (α y z)).val) - (show E from (α y (α x z)).val) -
          ((show E from InfinitesimalAdjoint.adValue (E := E) (G := G) (bracketHValue P x y) z) +
            (show E from (α (bracketMValue P x y) z).val)) =
        (show E from (α x (α y z)).val) - (show E from (α y (α x z)).val) -
          (show E from (α (bracketMValue P x y) z).val) -
          (show E from InfinitesimalAdjoint.adValue (E := E) (G := G) (bracketHValue P x y) z)
      abel

end Lift

/-- Conditional on the Nomizu bijection, the same parameterization has the stated
torsion and curvature for every invariant affine connection. -/
theorem nomizuCurvature_conditional.{u,v}
    (bij : nomizuBijectionType.{u,v}) : nomizuCurvatureType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  obtain ⟨hT2, hSC, B, c, m, hπ, hs, hb, e, he, corr, realizes, identifies⟩ := bij H P
  let := hT2
  let := hSC
  let := c
  let := m
  refine ⟨hT2, hSC, B, c, m, hπ, hs, hb, e, he, corr, realizes, identifies, ?_⟩
  intro α
  constructor
  · intro x y X Y hx hy
    have hcx := (component_at_origin P hb e he X).trans (by rw [hx, e.symm_apply_apply])
    have hcy := (component_at_origin P hb e he Y).trans (by rw [hy, e.symm_apply_apply])
    have ht := torsion_components P hb hs hπ.1 α.val (corr α).val (realizes α) X Y
    dsimp only at ht
    rw [hcx, hcy] at ht
    have h := (component_at_origin P hb e he (affineTorsionValue (corr α).val X Y))
    apply e.symm.injective
    rw [e.symm_apply_apply, ← h]
    exact Subtype.ext ht
  · intro x y z X Y Z hx hy hz
    have hcx := (component_at_origin P hb e he X).trans (by rw [hx, e.symm_apply_apply])
    have hcy := (component_at_origin P hb e he Y).trans (by rw [hy, e.symm_apply_apply])
    have hcz := (component_at_origin P hb e he Z).trans (by rw [hz, e.symm_apply_apply])
    have hr := curvature_components P hb hs hπ.1 α.val (corr α).val (realizes α) X Y Z
    dsimp only at hr
    rw [hcx, hcy, hcz] at hr
    rw [← component_at_origin P hb e he]
    exact hr

end GeoEleven.NomizuCurvature

universe v8_closure_696d055d738557f2_u0 v8_closure_696d055d738557f2_u1
theorem _root_.«GeoEleven».«NomizuCurvature».«nomizuCurvature» : _root_.«Specs».«GeoEleven».«NomizuCurvature».«nomizuCurvatureType».{v8_closure_696d055d738557f2_u0, v8_closure_696d055d738557f2_u1} :=
  @_root_.«GeoEleven».«NomizuCurvature».«nomizuCurvature_conditional».{v8_closure_696d055d738557f2_u0, v8_closure_696d055d738557f2_u1} (@_root_.«GeoEleven».«NomizuBijection».«nomizuBijection».{v8_closure_696d055d738557f2_u0, v8_closure_696d055d738557f2_u1})
