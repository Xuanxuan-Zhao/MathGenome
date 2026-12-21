import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveLeviCivita
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuBijection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveInfinitesimal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineDefs
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuCurvature
open Function
open scoped ContDiff Manifold
open Specs.GeoEleven.ReductiveDefs Specs.GeoEleven.ReductiveTensors
  Specs.GeoEleven.NomizuConstruction Specs.GeoEleven.NomizuCurvature
  Specs.GeoEleven.AffineDefs Specs.GeoEleven.LeviCivitaBasic
  Specs.GeoEleven.InvariantTensors Specs.GeoEleven.TensorFields
  Specs.GeoEleven.ReductiveLeviCivita

noncomputable section

namespace GeoEleven.ReductiveLeviCivita

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private transportCorrespondence metricCorrespondence from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveTensors
open private frame_origin frame_action frame_coordinates smooth_coordinates
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuConstruction
open private baseFrame_isotropy from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuBijection
open private complementAction_one complementAction_mul from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveInfinitesimal
open private extendField extendField_apply from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ConnectionDifference

section Isometry

variable {B Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace B Q] [IsManifold 𝓘(ℝ, B) ∞ Q]

local notation "J" => 𝓘(ℝ, B)
local notation "V" => SmoothVectorFieldValue (M := Q) J

private theorem preservesLeviCivita (g : RiemannianMetricData (M := Q) J)
    (C : AffineConnectionValue (M := Q) J) (hC : IsLeviCivitaValue g C)
    (φ : Q ≃ₘ^∞⟮J, J⟯ Q)
    (hφ : ∀ p v w, g.inner (φ p) (mfderiv J J φ p v) (mfderiv J J φ p w) = g.inner p v w)
    (hsm : ∀ Y Z : V, ContMDiff J 𝓘(ℝ) ∞ (fun q => g.inner q (Y q) (Z q))) :
    PreservesAffineConnectionValue φ C C := by
  let push := pushforwardFieldValue φ
  have hp (X : V) (p : Q) : push X (φ p) = mfderiv J J φ p (X p) :=
    (pushforwardField_related φ X p).symm
  have hd (X Y Z : V) (p : Q) :
      mfderiv J 𝓘(ℝ) (fun q => g.inner q (push Y q) (push Z q)) (φ p) (push X (φ p)) =
        mfderiv J 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p) := by
    let f := fun q => g.inner q (push Y q) (push Z q)
    have hf : f ∘ φ = fun q => g.inner q (Y q) (Z q) := by
      funext q
      change g.inner (φ q) (push Y (φ q)) (push Z (φ q)) = _
      rw [hp, hp, hφ]
    change (show ℝ from mfderiv J 𝓘(ℝ) f (φ p) (push X (φ p))) = _
    exact (congrArg (fun v : TangentSpace J (φ p) => (show ℝ from mfderiv J 𝓘(ℝ)
      f (φ p) v)) (hp X p)).trans
      ((mfderiv_comp_apply p ((hsm (push Y) (push Z)).mdifferentiableAt (by simp))
        (φ.contMDiff.mdifferentiableAt (by simp)) (X p)).symm.trans
        (congrArg (fun ff : Q → ℝ => (show ℝ from mfderiv J 𝓘(ℝ) ff p (X p))) hf))
  have hbr (X Y : V) (p : Q) :
      smoothFieldBracketValue (push X) (push Y) (φ p) =
        mfderiv J J φ p (smoothFieldBracketValue X Y p) :=
    (fieldsRelated_bracket φ.contMDiff X.contMDiff Y.contMDiff
      (push X).contMDiff (push Y).contMDiff (pushforwardField_related φ X)
      (pushforwardField_related φ Y) p).symm
  intro X Y
  ext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  let d := φ.mfderivToContinuousLinearEquiv (by simp) p
  let Δ := push (C.cov X Y) (φ p) - C.cov (push X) (push Y) (φ p)
  let Z : V := extendField p (d.symm Δ)
  have hz : push Z (φ p) = Δ := by
    rw [hp]
    change d (Z p) = Δ
    rw [show Z p = d.symm Δ from extendField_apply p _, d.apply_symm_apply]
  have h₁ := GeoEleven.LeviCivitaBasic.koszulFormula g C hC X Y Z p
  have h₂ := GeoEleven.LeviCivitaBasic.koszulFormula g C hC (push X) (push Y) (push Z) (φ p)
  rw [hd, hd, hd, hbr, hbr, hbr, hp X, hp Y, hp Z, hφ, hφ, hφ] at h₂
  have he : g.inner (φ p) (push (C.cov X Y) (φ p)) (push Z (φ p)) =
      g.inner (φ p) (C.cov (push X) (push Y) (φ p)) (push Z (φ p)) := by
    rw [hp Z]
    linarith only [h₁, h₂, show
      g.inner (φ p) (push (C.cov X Y) (φ p)) (mfderiv J J φ p (Z p)) =
      g.inner p (C.cov X Y p) (Z p) by rw [hp, hφ]]
  change push (C.cov X Y) (φ p) = C.cov (push X) (push Y) (φ p)
  apply sub_eq_zero.mp
  by_contra hn
  have hpos := g.pos (φ p) Δ hn
  have hzero : g.inner (φ p) Δ Δ = 0 := by
    have hh := congrArg (g.inner (φ p) Δ) hz.symm
    rw [hh]
    change g.inner (φ p) (push (C.cov X Y) (φ p) - C.cov (push X) (push Y) (φ p))
      (push Z (φ p)) = 0
    rw [map_sub, sub_apply, he, sub_self]
  exact (ne_of_gt hpos) hzero

end Isometry

section Quotient

variable {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] {H : Subgroup G}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace B (G ⧸ H)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)]
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, B)
local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)
local notation "𝓕" => (frameValue (E := E) (H := H) (B := B))

variable (P : ReductivePresentationValue (E := E) H)
variable (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ G (G ⧸ H))
variable (hb : ∀ g : G, Bijective (fun v : P.m =>
  frameValue (E := E) (H := H) (B := B) g v.val))
variable (e : P.m ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) (QuotientGroup.mk (1 : G) : G ⧸ H))

private theorem frame_at_origin
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val) (x : P.m) :
    e x = 𝓕 (1 : G) x := by
  rw [he, frame_origin]

include hb in
private theorem invariantMetricExtension (hp : SmoothSubmersion I J π)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val) :
    ComplementMetricCorrespondence (F := B) P hs e := by
  let A := subgroupLieSubmoduleValue (E := E) H
  let c : P.m ≃ₗ[ℝ] E ⧸ A := (A.quotientEquivOfIsCompl P.m P.isCompl).symm
  let eq : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o := c.symm.trans e
  let σ : H →* (P.m ≃ₗ[ℝ] P.m) :=
    { toFun := fun h =>
        { toFun := adjointOnComplementValue P h
          invFun := adjointOnComplementValue P h⁻¹
          left_inv := fun x => by
            rw [← complementAction_mul, inv_mul_cancel, complementAction_one]
          right_inv := fun x => by
            rw [← complementAction_mul, mul_inv_cancel, complementAction_one]
          map_add' := (adjointOnComplementValue P h).map_add
          map_smul' := (adjointOnComplementValue P h).map_smul }
      map_one' := LinearEquiv.ext (complementAction_one P)
      map_mul' := fun h k => LinearEquiv.ext (complementAction_mul P h k) }
  let ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)) :=
    { toFun := fun h => (c.symm.trans (σ h)).trans c
      map_one' := by ext x; simp
      map_mul' := fun h k => by ext x; simp }
  have hi (h : H) (v : P.m) :
      e (σ h v) = mfderiv J J (fun x : Q => (h : G) • x) o (e v) := by
    change e (adjointOnComplementValue P h v) = _
    rw [frame_at_origin P e he, frame_at_origin P e he]
    exact baseFrame_isotropy P hs hb hp.1 h v
  have hρ (h : H) (w : E ⧸ A) :
      eq (ρ h w) = mfderiv J J (fun x : Q => (h : G) • x) o (eq w) := by
    simpa [eq, ρ] using hi h (c.symm w)
  have hc (h : H) : (σ h).trans c = c.trans (ρ h) := by
    ext x
    simp [ρ]
  have hh := transportCorrespondence P hs A eq c ρ σ hc
    (invariantTensorCorrespondence hs A eq ρ hp hρ 0 2)
  have hce : c.trans eq = e := LinearEquiv.ext fun x => congrArg e (c.symm_apply_apply x)
  rw [hce] at hh
  exact metricCorrespondence P hs e σ (fun _ => rfl) hi hh

local notation "V" => SmoothVectorFieldValue (M := Q) J

-- Use the norm of the ambient model on the reductive complement.
private abbrev complementModel : Submodule ℝ E := P.m
local notation "S" => (complementModel P)

private abbrev coords (Y : V) (a : G) : S :=
  coordinatesValue (B := B) P a (hb a) (Y (π a))

include hs in
private theorem coordsSmooth (hp : ContMDiff I J ∞ π) (Y : V) :
    ContMDiff I 𝓘(ℝ, S) ∞ (coords P hb Y) := by
  let pr : E →L[ℝ] S := (projMValue P).toContinuousLinearMap
  apply (pr.contDiff.contMDiff.comp (smooth_coordinates P hb hp hs Y)).congr
  intro a
  exact (Submodule.projectionOnto_apply_left P.isCompl.symm _).symm

private def continuousForm (b : LinearMap.BilinForm ℝ P.m) :
    S →L[ℝ] S →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := S) (F' := ℝ)).toLinearMap.comp b)

private theorem frameMetric (hp : ContMDiff I J ∞ π)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (b : LinearMap.BilinForm ℝ P.m) (g : InvariantMetric (E := E) (F := B) hs)
    (hg : ∀ x y, g.val.inner o (e x) (e y) = b x y)
    (a : G) (x y : P.m) :
    g.val.inner (π a) (𝓕 a x) (𝓕 a y) = b x y := by
  have ha (v : P.m) : 𝓕 a v = cosetLeftDerivativeValue (E := E) (F := B) H hs a o (e v) := by
    have h := frame_action (B := B) hp hs a 1 v.val
    have hm := congrArg (fun k : G => (show B from 𝓕 k v)) (mul_one a)
    have hw : 𝓕 (1 : G) v = e v := (frame_at_origin P e he v).symm
    exact hm.symm.trans (h.trans (congrArg
      (mfderiv J J (fun q : Q => a • q) o) hw))
  rw [ha x, ha y]
  have ha0 : cosetLeftValue H hs a o = π a := by
    change π (a * 1) = π a
    rw [mul_one]
  exact (congrArg (fun p : Q => g.val.inner p
    (cosetLeftDerivativeValue H hs a o (e x))
    (cosetLeftDerivativeValue H hs a o (e y))) ha0.symm).trans
      ((g.property a o (e x) (e y)).trans (hg x y))

private theorem pairingInFrame (hp : ContMDiff I J ∞ π)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (b : LinearMap.BilinForm ℝ P.m) (g : InvariantMetric (E := E) (F := B) hs)
    (hg : ∀ x y, g.val.inner o (e x) (e y) = b x y)
    (Y Z : V) :
    (fun q => g.val.inner q (Y q) (Z q)) ∘ π =
      fun a => b (coords P hb Y a) (coords P hb Z a) := by
  funext a
  change g.val.inner (π a) (Y (π a)) (Z (π a)) = _
  exact (congrArg₂ (fun u v : TangentSpace J (π a) => g.val.inner (π a) u v) (frame_coordinates P hb a (Y (π a))).symm
    (frame_coordinates P hb a (Z (π a))).symm).trans
    (frameMetric P hs e hp he b g hg a _ _)

include hb in
private theorem pairingSmooth (hp : SmoothSubmersion I J π)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (b : LinearMap.BilinForm ℝ P.m) (g : InvariantMetric (E := E) (F := B) hs)
    (hg : ∀ x y, g.val.inner o (e x) (e y) = b x y)
    (Y Z : V) :
    ContMDiff J 𝓘(ℝ) ∞ (fun q => g.val.inner q (Y q) (Z q)) := by
  apply (surjectiveSubmersion_contMDiff_iff hp QuotientGroup.mk_surjective _).2
  rw [pairingInFrame P hs hb e hp.1 he b g hg Y Z]
  exact ((continuousForm P b).contDiff.contMDiff.comp (coordsSmooth P hs hb hp.1 Y)).clm_apply
    (coordsSmooth P hs hb hp.1 Z)

private theorem pairingDerivative (b : LinearMap.BilinForm ℝ P.m)
    {f k : G → S} {a : G} (hf : MDifferentiableAt I 𝓘(ℝ, S) f a)
    (hk : MDifferentiableAt I 𝓘(ℝ, S) k a) (u : TangentSpace I a) :
    mfderiv I 𝓘(ℝ) (fun t => b (f t) (k t)) a u =
      b (mfderiv I 𝓘(ℝ, S) f a u) (k a) + b (f a) (mfderiv I 𝓘(ℝ, S) k a u) := by
  let bc := continuousForm P b
  let p : G → S × S := fun t => (f t, k t)
  let q : S × S → ℝ := fun z => bc z.1 z.2
  have hq := bc.isBoundedBilinearMap
  change mfderiv I 𝓘(ℝ) (q ∘ p) a u = _
  have hp := hf.prodMk hk
  have hd := mfderiv_prodMk hf hk
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp hd
  have hq' : MDifferentiableAt 𝓘(ℝ, S × S) 𝓘(ℝ) q (p a) :=
    (hq.differentiableAt (p a)).mdifferentiableAt
  rw [mfderiv_comp_apply (I' := 𝓘(ℝ, S × S)) a hq' hp,
    mfderiv_eq_fderiv, hq.fderiv, hd]
  exact add_comm _ _

private theorem skewOfCompatibility (hp : SmoothSubmersion I J π)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (b : LinearMap.BilinForm ℝ P.m) (g : InvariantMetric (E := E) (F := B) hs)
    (hg : ∀ x y, g.val.inner o (e x) (e y) = b x y)
    (C : AffineConnectionValue (M := Q) J) (hC : IsLeviCivitaValue g.val C)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (hreal : RealizesValue P α hs hb C)
    (x y z : P.m) :
    b (α x y) z + b y (α x z) = 0 := by
  let X : V := extendField o (e x)
  let Y : V := extendField o (e y)
  let Z : V := extendField o (e z)
  have hX : X o = e x := extendField_apply o _
  have hY : Y o = e y := extendField_apply o _
  have hZ : Z o = e z := extendField_apply o _
  have hcoord (W : V) (w : P.m) (hw : W o = e w) : coords P hb W 1 = w := by
    apply (hb 1).1
    exact (frame_coordinates P hb 1 (W o)).trans (hw.trans (frame_at_origin P e he w))
  let dd (W : V) : P.m := mfderiv I 𝓘(ℝ, S) (coords P hb W) 1 x.val
  have hdiff (W : V) := (coordsSmooth P hs hb hp.1 W).mdifferentiableAt
    (x := (1 : G)) (by simp)
  have hLift : mfderiv I J π (1 : G) x.val = X o := (he x).symm.trans hX.symm
  have hcov (W : V) (w : P.m) (hw : W o = e w) :
      C.cov X W o = e (dd W + α x w) := by
    have h := hreal.2.1 1 x.val X W hLift
    change C.cov X W o = 𝓕 1
      ((show E from mfderiv I I (fun a => (coords P hb W a).val) 1 x.val) +
        (show E from correctionValue P α 1 x.val (coords P hb W 1))) at h
    let i : S →L[ℝ] E := (S : Submodule ℝ E).subtypeL
    have hi : mfderiv I I (fun a => (coords P hb W a).val) 1 x.val = (dd W).val := by
      change mfderiv I I (i ∘ coords P hb W) 1 x.val = _
      rw [mfderiv_comp_apply 1 (i.differentiableAt.mdifferentiableAt) (hdiff W),
        mfderiv_eq_fderiv, i.fderiv]
      rfl
    have hm : Specs.GeoEleven.MaurerForm.maurerFormValue (E := E) (1 : G)
        (fun _ => x.val) = x.val := by
      have ht : Specs.GeoEleven.LieGroups.leftTranslationValue (1 : G) = id :=
        funext one_mul
      change mfderiv I I (Specs.GeoEleven.LieGroups.leftTranslationValue ((1 : G)⁻¹))
        (1 : G) x.val = x.val
      rw [inv_one, ht, mfderiv_id]
      rfl
    have hh : projHValue P x.val = 0 := Submodule.projectionOnto_apply_right P.isCompl x
    have hm' : projMValue P x.val = x := Submodule.projectionOnto_apply_left P.isCompl.symm x
    have hcor : correctionValue P α (1 : G) x.val w = (α x w).val := by
      simp [correctionValue, hm, hh, hm']
    rw [h, hi, hcoord W w hw, hcor, frame_at_origin P e he]
    rfl
  have h := hC.2 X Y Z o
  rw [← hLift, ← mfderiv_comp_apply 1
    ((pairingSmooth P hs hb e hp he b g hg Y Z).mdifferentiableAt (by simp))
    (hp.1.mdifferentiableAt (by simp))] at h
  rw [pairingInFrame P hs hb e hp.1 he b g hg Y Z,
    pairingDerivative P b (hdiff Y) (hdiff Z), hcoord Y y hY, hcoord Z z hZ] at h
  rw [hcov Y y hY, hcov Z z hZ] at h
  -- Rewrite the undifferentiated field values only on the metric side.
  have hR : g.val.inner o (e (dd Y + α x y)) (Z o) +
      g.val.inner o (Y o) (e (dd Z + α x z)) =
      b (dd Y + α x y) z + b y (dd Z + α x z) := by rw [hZ, hY, hg, hg]
  rw [hR, map_add, LinearMap.add_apply, map_add] at h
  change b (dd Y) z + b y (dd Z) =
    b (dd Y) z + b (α x y) z + (b y (dd Z) + b y (α x z)) at h
  linarith only [h]

end Quotient

/-- Conditional on the Nomizu correspondence with its torsion formula. -/
theorem reductiveLeviCivita_conditional.{u,v}
    (nomizu : nomizuCurvatureType.{u,v}) : reductiveLeviCivitaType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  rcases nomizu H P with ⟨t, s, B, c, m, hp, hs, hb, e, he, correspondence, hr, _, htor⟩
  letI := t
  letI := s
  letI := c
  letI := m
  let J := 𝓘(ℝ, B)
  let o : G ⧸ H := QuotientGroup.mk (1 : G)
  refine ⟨t, s, B, c, m, hp, hs, hb, e, he, ?_⟩
  intro b hbform
  obtain ⟨metricEquiv, hmetric⟩ := invariantMetricExtension P hs hb e hp he
  let g := metricEquiv.symm ⟨b, hbform⟩
  have hg (x y : P.m) : g.val.inner o (e x) (e y) = b x y := by
    rw [← hmetric g x y, metricEquiv.apply_symm_apply]
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g.val
  have hinv : InvariantAffineConnectionValue (leftActionValue hs) C := by
    intro a
    exact preservesLeviCivita g.val C hC (leftActionValue hs a) (g.property a)
      (pairingSmooth P hs hb e hp he b g hg)
  let α := correspondence.symm ⟨C, hinv⟩
  have hc : (correspondence α).val = C :=
    congrArg Subtype.val (correspondence.apply_symm_apply ⟨C, hinv⟩)
  have hreal : RealizesValue P α.val hs hb C := hc ▸ hr α
  refine ⟨g, C, α.val, hg, hC, α.property, hreal, ?_⟩
  have ht (x y : P.m) : α.val x y - α.val y x = bracketMValue P x y := by
    let X : SmoothVectorFieldValue (M := G ⧸ H) J := extendField o (e x)
    let Y : SmoothVectorFieldValue (M := G ⧸ H) J := extendField o (e y)
    have hx : X o = e x := extendField_apply o _
    have hy : Y o = e y := extendField_apply o _
    have h := (htor α).1 x y X Y hx hy
    rw [hc, hC.1 X Y] at h
    exact sub_eq_zero.mp (e.injective ((e.map_zero).trans h)).symm
  have hskew := skewOfCompatibility P hs hb e hp he b g hg C hC α.val hreal
  intro x y z
  have tors (a d f : P.m) :
      b (bracketMValue P a d) f = b (α.val a d) f - b (α.val d a) f := by
    rw [← ht, map_sub, LinearMap.sub_apply]
  rw [tors, tors, tors]
  have hx := hskew x y z
  have hy := hskew y z x
  have hz := hskew z x y
  rw [hbform.1.eq y (α.val x z)] at hx
  rw [hbform.1.eq z (α.val y x)] at hy
  rw [hbform.1.eq x (α.val z y)] at hz
  linarith only [hx, hy, hz]

end GeoEleven.ReductiveLeviCivita

universe v8_closure_57434ad4cb66b2cc_u0 v8_closure_57434ad4cb66b2cc_u1
theorem _root_.«GeoEleven».«ReductiveLeviCivita».«reductiveLeviCivita» : _root_.«Specs».«GeoEleven».«ReductiveLeviCivita».«reductiveLeviCivitaType».{v8_closure_57434ad4cb66b2cc_u0, v8_closure_57434ad4cb66b2cc_u1} :=
  @_root_.«GeoEleven».«ReductiveLeviCivita».«reductiveLeviCivita_conditional».{v8_closure_57434ad4cb66b2cc_u0, v8_closure_57434ad4cb66b2cc_u1} (@_root_.«GeoEleven».«NomizuCurvature».«nomizuCurvature».{v8_closure_57434ad4cb66b2cc_u0, v8_closure_57434ad4cb66b2cc_u1})
