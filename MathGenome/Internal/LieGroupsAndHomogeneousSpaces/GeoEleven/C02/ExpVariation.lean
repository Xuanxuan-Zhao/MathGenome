import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpVariation

open Set
set_option linter.overlappingInstances false
open scoped ContDiff Manifold

namespace GeoEleven.ExpVariation

open _root_.Specs.GeoEleven.ExpVariation
open _root_.Specs.GeoEleven.ExteriorCalculus (invariantEvaluation bracketTerms)

noncomputable abbrev surface {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (X Y : E) (p : ℝ × ℝ) : G :=
  surfaceValue (G := G) X Y p
noncomputable abbrev timeCoefficient {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (X Y : E) (p : ℝ × ℝ) : E :=
  timeCoefficientValue (G := G) X Y p
noncomputable abbrev variationCoefficient {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (X Y : E) (p : ℝ × ℝ) : E :=
  variationCoefficientValue (G := G) X Y p

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "GI" => 𝓘(ℝ, E)
local notation "PlaneI" => 𝓘(ℝ, ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra GI G
local notation "lie" => (@Bracket.bracket 𝔤 𝔤 inferInstance)
private noncomputable abbrev leftForm : Forms.Form (M := G) GI 1 E :=
  maurerForm (E := E) (G := G)

local notation "θ" => leftForm (E := E) (G := G)

private theorem surface_smooth (X Y : E) :
    ContMDiff PlaneI GI ∞ (surface (G := G) X Y) := by
  exact (Exponential.contMDiff_exp (G := G)).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 • (X + p.1 • Y)) by fun_prop).contMDiff

private theorem time_slice (X Y : E) (s t : ℝ) :
    mfderiv IR GI (fun r => surface (G := G) X Y (s, r)) t (1 : ℝ) =
      mfderiv PlaneI GI (surface (G := G) X Y) (s, t) timeDirection := by
  have h := (hasFDerivAt_prodMk_right (𝕜 := ℝ) s t).hasMFDerivAt
  have hcomp := mfderiv_comp_apply t
    ((surface_smooth (G := G) X Y).mdifferentiableAt (by simp)) h.mdifferentiableAt
    (show TangentSpace IR t from (1 : ℝ))
  rw [h.mfderiv] at hcomp
  exact hcomp

private theorem variation_slice (X Y : E) (s t : ℝ) :
    mfderiv IR GI (fun r => surface (G := G) X Y (r, t)) s (1 : ℝ) =
      mfderiv PlaneI GI (surface (G := G) X Y) (s, t) variationDirection := by
  have h := (hasFDerivAt_prodMk_left (𝕜 := ℝ) s t).hasMFDerivAt
  have hcomp := mfderiv_comp_apply s
    ((surface_smooth (G := G) X Y).mdifferentiableAt (by simp)) h.mdifferentiableAt
    (show TangentSpace IR s from (1 : ℝ))
  rw [h.mfderiv] at hcomp
  exact hcomp

theorem timeCoefficient_eq (X Y : E) (p : ℝ × ℝ) :
    timeCoefficient (G := G) X Y p = X + p.1 • Y := by
  obtain ⟨s, t⟩ := p
  let Z : E := X + s • Y
  have hγ := Exponential.gamma_hasInitialVelocity (G := G) Z
  have hvel := (OneParameter.homomorphism_integralCurve _ _ hγ t).mfderiv
  have hcurve : (fun r => surface (G := G) X Y (s, r)) = Exponential.gamma Z :=
    funext fun r => (Exponential.gamma_eq_exp_smul Z r).symm
  have hp : surface (G := G) X Y (s, t) = Exponential.gamma Z t := congrFun hcurve t
  change θ (surface (G := G) X Y (s, t))
    (fun _ => mfderiv PlaneI GI (surface (G := G) X Y) (s, t) timeDirection) = Z
  rw [← time_slice, hcurve, hvel, hp]
  let g := Exponential.gamma (G := G) Z t
  let v : E := mfderiv GI GI (Specs.GeoEleven.LieGroups.leftTranslationValue g) (1 : G) Z
  change θ g (fun _ => (1 : ℝ) • v) = Z
  rw [one_smul]
  exact (@maurerForm_leftFrame E G _ _ _ _ _ _ _ _ _ _ g).1 Z

private noncomputable abbrev pulledForm (X Y : E) :=
  Forms.pullback PlaneI GI (surface (G := G) X Y) θ

private theorem pulledForm_smooth (X Y : E) :
    Forms.IsSmooth PlaneI (pulledForm (G := G) X Y) :=
  Forms.isSmooth_pullback_boundaryless maurerForm_smooth (surface_smooth X Y)

set_option backward.isDefEq.respectTransparency false in
private theorem constantField_smooth (w : ℝ × ℝ) :
    Specs.GeoEleven.Fields.SmoothFieldOnValue (M := ℝ × ℝ) PlaneI (fun _ => w) univ := by
  exact ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := PlaneI) (n := ∞)).comp
    (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn

private theorem variationCoefficient_smooth (X Y : E) :
    ContDiff ℝ ∞ (variationCoefficient (G := G) X Y) := by
  have h := Forms.smooth_evaluate_fields (I := PlaneI) (s := univ)
    (X := fun _ _ => variationDirection) isOpen_univ (pulledForm_smooth (G := G) X Y)
    (fun _ => constantField_smooth variationDirection)
  exact (contMDiffOn_univ.mp h).contDiff

theorem structureEquation (X Y : E) (p : ℝ × ℝ) :
    let a := timeCoefficient (G := G) X Y
    let b := variationCoefficient (G := G) X Y
    let ea : 𝔤 := a p
    let eb : 𝔤 := b p
    fderiv ℝ b p timeDirection - fderiv ℝ a p variationDirection +
      (show E from (⁅ea, eb⁆ : 𝔤)) = 0 := by
  intro a b ea eb
  let f := surface (G := G) X Y
  let β := pulledForm (G := G) X Y
  let directions : Fin 2 → ℝ × ℝ := ![timeDirection, variationDirection]
  let W (i : Fin 2) (y : ℝ × ℝ) : TangentSpace PlaneI y := directions i
  have hMC := maurerCartan (f p) (fun i => mfderiv PlaneI GI f p (directions i))
  change Forms.pullback PlaneI GI f (Forms.exteriorDerivative GI θ) p directions +
    (1 / 2 : ℝ) • ((2 : ℝ) • (show E from lie ea eb)) = 0 at hMC
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hMC
  have hPull : Forms.exteriorDerivative PlaneI β =
      Forms.pullback PlaneI GI f (Forms.exteriorDerivative GI θ) :=
    Forms.exteriorDerivative_pullback (surface_smooth X Y) maurerForm_smooth
  rw [← hPull] at hMC
  have heval := Forms.exteriorDerivative_apply_fields
    (I := PlaneI) (q := 1) (s := univ) (η := β) (X := W) isOpen_univ
    (pulledForm_smooth X Y) (fun i => constantField_smooth (directions i)) p (mem_univ p)
  change Forms.exteriorDerivative PlaneI β p (fun i => W i p) + _ = 0 at hMC
  rw [heval] at hMC
  have h0 : (fun y => β y ((0 : Fin 2).removeNth (fun j => W j y))) = b := by
    funext y
    congr 1
  have h1 : (fun y => β y ((1 : Fin 2).removeNth (fun j => W j y))) = a := by
    funext y
    congr 1
  have hbr (i j : Fin 2) :
      Specs.GeoEleven.Fields.fieldBracketWithinValue PlaneI (W i) (W j) univ p = 0 := by
    change VectorField.mlieBracketWithin PlaneI (W i) (W j) univ p = 0
    erw [VectorField.mlieBracketWithin_eq_lieBracketWithin (V := W i) (W := W j)]
    simp [W, VectorField.lieBracketWithin]
    rfl
  have hzero : bracketTerms univ 1 β W p = 0 := by
    have hslot (u : Fin 0 → TangentSpace PlaneI p) :
        β p (Matrix.vecCons 0 u) = 0 :=
      ContinuousAlternatingMap.map_coord_zero (β p) 0 rfl
    unfold bracketTerms
    simp only [hbr, hslot, smul_zero, Finset.sum_const_zero, neg_zero]
  unfold invariantEvaluation at hMC
  rw [Fin.sum_univ_two, hzero, add_zero] at hMC
  erw [h0, h1, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv] at hMC
  have hd (F : ℝ × ℝ → E) (v : TangentSpace PlaneI p) :
      (fderiv ℝ F p ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) p : _ →L[ℝ] _)) v =
        fderiv ℝ F p (show ℝ × ℝ from v) := rfl
  rw [hd, hd] at hMC
  simpa [W, directions, sub_eq_add_neg] using hMC

private theorem variation_initial (X Y : E) :
    variationCoefficient (G := G) X Y (0, 0) = 0 := by
  have hc : (fun r : ℝ => surface (G := G) X Y (r, 0)) = fun _ => (1 : G) := by
    funext r
    exact (congrArg (fun Z : E => Exponential.exp (G := G) Z) (zero_smul ℝ (X + r • Y))).trans
      Exponential.exp_zero
  change θ (surface (G := G) X Y (0, 0))
    (fun _ => mfderiv PlaneI GI (surface (G := G) X Y) (0, 0) variationDirection) = 0
  rw [← variation_slice, hc, mfderiv_const]
  exact ContinuousLinearMap.map_zero _

theorem variationODE (X Y : E) :
    let b : ℝ → E := fun t => variationCoefficient (G := G) X Y (0, t)
    b 0 = 0 ∧ ∀ t : ℝ, HasDerivAt b (Y - (show E from lie X (b t))) t := by
  intro b
  refine ⟨variation_initial X Y, fun t => ?_⟩
  let B := variationCoefficient (G := G) X Y
  have hB : DifferentiableAt ℝ B (0, t) :=
    (variationCoefficient_smooth X Y).differentiable (by simp) _
  have h := (hB.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) t)).hasDerivAt
  change HasDerivAt b (fderiv ℝ B (0, t) timeDirection) t at h
  have ha : timeCoefficient (G := G) X Y = fun p => X + p.1 • Y :=
    funext (timeCoefficient_eq X Y)
  have hA :
      fderiv ℝ (timeCoefficient (G := G) X Y) (0, t) variationDirection = Y := by
    rw [ha]
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t))).smul_const Y
    have he := hd.const_add X
    rw [he.fderiv]
    simp [variationDirection]
  have hm := structureEquation (G := G) X Y (0, t)
  dsimp only at hm
  rw [hA] at hm
  have ht : timeCoefficient (G := G) X Y (0, t) = X := by
    rw [ha]
    simp
  rw [ht] at hm
  let k : E := lie X (B (0, t))
  have hd : fderiv ℝ B (0, t) timeDirection = Y - k := by
    change fderiv ℝ B (0, t) timeDirection - Y + k = 0 at hm
    calc
      _ = (fderiv ℝ B (0, t) timeDirection - Y + k) + (Y - k) := by abel
      _ = _ := by rw [hm, zero_add]
  exact hd ▸ h

theorem endpoint (X Y : E) :
    variationCoefficient (G := G) X Y (0, 1) =
      mfderiv GI GI (Specs.GeoEleven.LieGroups.leftTranslationValue (Exponential.exp (G := G) (-X)))
        (Exponential.exp (G := G) X)
        (mfderiv GI GI (fun Z : E => Exponential.exp (G := G) Z) X Y) := by
  let g : E → G := fun Z => Exponential.exp (G := G) Z
  let c : ℝ → E := fun r => X + r • Y
  have hc : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight Y) 0 := by
    exact ((hasFDerivAt_id (0 : ℝ)).smul_const Y).const_add X
  have hcurve : (fun r => surface (G := G) X Y (r, 1)) = g ∘ c := by
    funext r
    change Exponential.exp (G := G) ((1 : ℝ) • (X + r • Y)) = g (c r)
    simp [g, c]
  have hc0 : c 0 = X := by simp [c]
  have hp : surface (G := G) X Y (0, 1) = g X := (congrFun hcurve 0).trans (congrArg g hc0)
  have hg : MDifferentiableAt GI GI g X :=
    (Exponential.contMDiff_exp (G := G)).mdifferentiableAt (by simp)
  have hChain : mfderiv IR GI (g ∘ c) 0 (1 : ℝ) = mfderiv GI GI g X Y := by
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hg hc.hasMFDerivAt.mdifferentiableAt hc0
      (show TangentSpace IR (0 : ℝ) from (1 : ℝ))
    rw [hc.hasMFDerivAt.mfderiv] at h
    change mfderiv IR GI (g ∘ c) 0 (1 : ℝ) = mfderiv GI GI g X ((1 : ℝ) • Y) at h
    rwa [one_smul] at h
  change θ (surface (G := G) X Y (0, 1))
    (fun _ => mfderiv PlaneI GI (surface (G := G) X Y) (0, 1) variationDirection) = _
  have hv : (mfderiv PlaneI GI (surface (G := G) X Y) (0, 1) variationDirection : E) =
      mfderiv GI GI g X Y := by
    rw [← variation_slice, hcurve]
    exact hChain
  change mfderiv GI GI ((surface (G := G) X Y (0, 1))⁻¹ * ·)
    (surface (G := G) X Y (0, 1)) (mfderiv PlaneI GI (surface (G := G) X Y) (0, 1) variationDirection) = _
  erw [hv, hp]
  have hn := Exponential.exp_neg (G := G) X
  erw [hn]
  rfl

end

end GeoEleven.ExpVariation
