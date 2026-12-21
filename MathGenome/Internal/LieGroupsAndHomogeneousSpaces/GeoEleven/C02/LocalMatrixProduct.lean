import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalMatrixProduct
import Batteries.Tactic.OpenPrivate

open Function Set Filter
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

noncomputable section

namespace GeoEleven.LocalMatrixProduct

open Specs.GeoEleven.ExpDerivative (ad leftTrivializedDifferential)
open Specs.GeoEleven.LocalMatrixProduct
open private unitsDerivative invariantBracketInAlgebra
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

attribute [local instance] LieRing.ofAssociativeRing

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

local notation "Iℝ" => 𝓘(ℝ, ℝ)

section Source

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IE" => 𝓘(ℝ, E)
local notation "expG" => (fun X : E => Exponential.exp (G := G) X)

private theorem leftVelocity (X Y : E) (t : ℝ) :
    let p : ℝ → G := fun s => expG X * expG (s • Y)
    (mfderiv IE IE ((p t)⁻¹ * ·) (p t)
      (mfderiv Iℝ IE p t (1 : ℝ)) : E) = Y := by
  intro p
  let γ : ℝ → G := Exponential.gamma (G := G) Y
  obtain ⟨hγ, _, hadd, hvel⟩ := Exponential.gamma_hasInitialVelocity (G := G) Y
  have hp (s : ℝ) : p s = expG X * γ s := by
    exact congrArg (expG X * ·) (Exponential.gamma_eq_exp_smul Y s).symm
  have hpSmooth : ContMDiff Iℝ IE ∞ p := by
    have he : p = (fun g : G => expG X * g) ∘ γ := funext hp
    rw [he]
    exact contMDiff_mul_left.comp hγ
  let shift : ℝ → ℝ := fun s => s - t
  have hcurve : ((p t)⁻¹ * ·) ∘ p = γ ∘ shift := by
    funext s
    change (p t)⁻¹ * p s = γ (s - t)
    rw [hp, hp, ← show γ t * γ (s - t) = γ s by rw [← hadd]; congr 1; ring]
    group
  have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).sub_const t
  have hd₁ := mfderiv_comp_apply (I := Iℝ) (I' := IE) (I'' := IE) t
    ((contMDiff_mul_left (I := IE) (n := ∞) (a := (p t)⁻¹)).mdifferentiableAt (by simp))
    (hpSmooth.mdifferentiableAt (by simp)) (1 : ℝ)
  have hd₂ := mfderiv_comp_apply_of_eq (I := Iℝ) (I' := Iℝ) (I'' := IE) t
    (hγ.mdifferentiableAt (x := (0 : ℝ)) (by simp))
    hshift.hasMFDerivAt.mdifferentiableAt (sub_self t) (1 : ℝ)
  rw [hshift.hasMFDerivAt.mfderiv] at hd₂
  have hv : (mfderiv Iℝ IE (γ ∘ shift) t (1 : ℝ) : E) = Y := hd₂.trans hvel
  exact hd₁.symm.trans ((congrArg (fun f : ℝ → G => (mfderiv Iℝ IE f t (1 : ℝ) : E))
    hcurve).trans hv)

private theorem logarithmVelocity (d : PartialDiffeomorph IE IE E G ∞)
    (hd : EqOn expG d d.source) (X Y : E) (t : ℝ)
    (ht : expG X * expG (t • Y) ∈ d.target) :
    let p : ℝ → G := fun s => expG X * expG (s • Y)
    let z : ℝ → E := d.symm ∘ p
    DifferentiableAt ℝ z t ∧
      Specs.GeoEleven.C02.OperatorD.value (ad (G := G) (z t)) (deriv z t) = Y := by
  intro p z
  have hp : ContMDiff Iℝ IE ∞ p :=
    contMDiff_const.mul ((Exponential.contMDiff_exp (G := G)).comp
      ((contDiff_id.smul contDiff_const).contMDiff))
  have hz := (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds ht)).comp t hp.contMDiffAt
  have hz' : DifferentiableAt ℝ z t :=
    (hz.mdifferentiableAt (by simp)).differentiableAt
  refine ⟨hz', ?_⟩
  have he : expG ∘ z =ᶠ[𝓝 t] p := by
    filter_upwards [hp.continuous.continuousAt (d.open_target.mem_nhds ht)] with s hs
    exact (hd (d.symm.map_source hs)).trans (d.right_inv hs)
  have hcomp := mfderiv_comp_apply (I := Iℝ) (I' := IE) (I'' := IE) t
    ((Exponential.contMDiff_exp (G := G)).mdifferentiableAt (by simp))
    (hz.mdifferentiableAt (by simp)) (1 : ℝ)
  have hpoint : expG (z t) = p t := he.self_of_nhds
  have hcurveDeriv : (mfderiv Iℝ IE (expG ∘ z) t : ℝ →L[ℝ] E) = mfderiv Iℝ IE p t := by
    rw [he.mfderiv_eq]
    rfl
  have hzDeriv : (mfderiv Iℝ IE z t (1 : ℝ) : E) = deriv z t := by
    rw [mfderiv_eq_fderiv]
    rfl
  change (mfderiv Iℝ IE (expG ∘ z) t (1 : ℝ) : E) =
    mfderiv IE IE expG (z t) (mfderiv Iℝ IE z t (1 : ℝ)) at hcomp
  rw [hcurveDeriv, hzDeriv] at hcomp
  rw [← leftTrivializedExpDerivative_eq_operatorD]
  unfold leftTrivializedDifferential
  change (mfderiv IE IE (expG (-(z t)) * ·) (expG (z t))
    (mfderiv IE IE expG (z t) (deriv z t)) : E) = Y
  have hneg : expG (-(z t)) = (expG (z t))⁻¹ := Exponential.exp_neg (z t)
  rw [hneg, hpoint]
  let L : E →L[ℝ] E := mfderiv IE IE ((p t)⁻¹ * ·) (p t)
  exact (congrArg L hcomp.symm).trans (leftVelocity X Y t)

end Source

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]

local notation "IA" => 𝓘(ℝ, A)
local notation "expU" => (fun a : A => Exponential.exp (G := Aˣ) a)

private theorem exp_hasDerivAt_of_operatorD {w : ℝ → A} {t : ℝ} {V B : A}
    (hw : HasDerivAt w V t)
    (hD : Specs.GeoEleven.C02.OperatorD.value (ad (G := Aˣ) (w t)) V = B) :
    HasDerivAt (fun s => NormedSpace.exp (w s)) (NormedSpace.exp (w t) * B) t := by
  let : T2Space Aˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have he (a : A) : (expU a : A) = NormedSpace.exp a := by
    have h := LinearExp.unitsExp (R := A) a
    rwa [unitsDerivative] at h
  have hD' := (leftTrivializedExpDerivative_eq_operatorD (G := Aˣ) (w t) V).trans hD
  change (mfderiv IA IA (expU (-(w t)) * ·) (expU (w t))
    (mfderiv IA IA expU (w t) V) : A) = B at hD'
  have hneg : expU (-(w t)) = (expU (w t))⁻¹ := Exponential.exp_neg (w t)
  rw [hneg] at hD'
  let g := expU (w t)
  let v : A := mfderiv IA IA expU (w t) V
  let M : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A (g⁻¹ : Aˣ).val
  have hleft : (mfderiv IA IA (g⁻¹ * ·) g v : A) = (g⁻¹ : Aˣ).val * v := by
    have h₁ := mfderiv_comp_apply (I := IA) (I' := IA) (I'' := IA) g
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := IA) (n := ∞) (a := g⁻¹)).mdifferentiableAt (by simp)) v
    have h₂ := mfderiv_comp_apply (I := IA) (I' := IA) (I'' := IA) g
      ((M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)) v
    rw [unitsDerivative] at h₁
    rw [unitsDerivative, mfderiv_eq_fderiv, M.fderiv] at h₂
    exact h₁.symm.trans h₂
  change (mfderiv IA IA (g⁻¹ * ·) g v : A) = B at hD'
  rw [hleft] at hD'
  have hv : v = (g : A) * B := by
    rw [← hD', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let f : ℝ → A := Units.val ∘ expU ∘ w
  have hU : MDifferentiableAt Iℝ IA (expU ∘ w) t :=
    ((Exponential.contMDiff_exp (G := Aˣ)).mdifferentiableAt (by simp)).comp t
      hw.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hf : DifferentiableAt ℝ f t :=
    (((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)).comp t hU).differentiableAt
  have hchain := mfderiv_comp_apply (I := Iℝ) (I' := IA) (I'' := IA) t
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)) hU (1 : ℝ)
  have hinner := mfderiv_comp_apply (I := Iℝ) (I' := IA) (I'' := IA) t
    ((Exponential.contMDiff_exp (G := Aˣ)).mdifferentiableAt (by simp))
    hw.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  have hwVelocity : (mfderiv Iℝ IA w t (1 : ℝ) : A) = V := by
    rw [hw.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ V
  change (mfderiv Iℝ IA (expU ∘ w) t (1 : ℝ) : A) =
    mfderiv IA IA expU (w t) (mfderiv Iℝ IA w t (1 : ℝ)) at hinner
  rw [hwVelocity] at hinner
  rw [unitsDerivative] at hchain
  have hfVelocity : (mfderiv Iℝ IA f t (1 : ℝ) : A) = deriv f t := by
    rw [mfderiv_eq_fderiv]
    rfl
  have hv' : deriv f t = v := hfVelocity.symm.trans (hchain.trans hinner)
  have hfun : f = fun s => NormedSpace.exp (w s) := funext fun s => he (w s)
  have hderiv : deriv f t = NormedSpace.exp (w t) * B :=
    hv'.trans (hv.trans (congrArg (· * B) (he (w t))))
  rw [← hfun, ← hderiv]
  exact hf.hasDerivAt

omit [FiniteDimensional ℝ A] in
private theorem endpoint_of_mul_ode (f : ℝ → A) (B : A)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f t * B) t) :
    f 1 = f 0 * NormedSpace.exp B := by
  let g : ℝ → A := fun t => f t * NormedSpace.exp (t • (-B))
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g 0 t := by
    have h := (hf t ht).mul (hasDerivAt_exp_smul_const (-B) t)
    have hcomm := (((Commute.refl B).neg_right).smul_right t).exp_right
    convert h using 1
    rw [mul_neg, mul_neg, mul_assoc, hcomm.eq, add_neg_cancel]
  have h := constant_of_has_deriv_right_zero
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    1 (show (1 : ℝ) ∈ Icc 0 1 by simp)
  change f 1 * NormedSpace.exp ((1 : ℝ) • (-B)) =
    f 0 * NormedSpace.exp ((0 : ℝ) • (-B)) at h
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, mul_one] at h
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hcancel : NormedSpace.exp (-B) * NormedSpace.exp B = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl B).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  rw [← h, mul_assoc, hcancel, mul_one]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IE" => 𝓘(ℝ, E)

private theorem exp_log_mul_algebra (L : E →ₗ[ℝ] A)
    (hLie : ∀ X V : E, L (ad (G := G) X V) = L X * L V - L V * L X)
    (d : PartialDiffeomorph IE IE E G ∞)
    (h0 : 0 ∈ d.source) (hd : EqOn (Specs.GeoEleven.Exponential.expValue (G := G)) d d.source) :
    let expG : E → G := Specs.GeoEleven.Exponential.expValue (G := G)
    ∀ᶠ q : E × E in 𝓝 (0, 0),
      expG q.1 * expG q.2 ∈ d.target ∧
      NormedSpace.exp (L (d.symm (expG q.1 * expG q.2))) =
        NormedSpace.exp (L q.1) * NormedSpace.exp (L q.2) := by
  dsimp only
  letI : ContinuousMul G := continuousMul_of_contMDiffMul 𝓘(ℝ, E) ∞
  let expG : E → G := Specs.GeoEleven.Exponential.expValue (G := G)
  change EqOn expG d d.source at hd
  let p : (E × E) × ℝ → G := fun q => expG q.1.1 * expG (q.2 • q.1.2)
  have he : Continuous expG := (Exponential.contMDiff_exp (G := G)).continuous
  have hp : Continuous p :=
    (he.comp continuous_fst.fst).mul (he.comp (continuous_snd.smul continuous_fst.snd))
  have hzero : expG 0 = 1 := Exponential.exp_zero
  have hone : (1 : G) ∈ d.target := by
    rw [← hzero, hd h0]
    exact d.map_source h0
  have hpath : ∀ᶠ q : E × E in 𝓝 (0, 0), ∀ t ∈ Icc (0 : ℝ) 1, p (q, t) ∈ d.target := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht : p ((0, 0), t) = 1 := by simp [p, hzero]
    exact hp.continuousAt (d.open_target.mem_nhds (ht.symm ▸ hone))
  have hstart : ∀ᶠ q : E × E in 𝓝 (0, 0), q.1 ∈ d.source :=
    continuous_fst.continuousAt (d.open_source.mem_nhds h0)
  filter_upwards [hpath, hstart] with q hq hq₀
  have hend : p (q, 1) ∈ d.target := hq 1 (by simp)
  refine ⟨by simpa only [p, one_smul] using hend, ?_⟩
  let z : ℝ → E := fun t => d.symm (p (q, t))
  let w : ℝ → A := L ∘ z
  have hinter (X V : E) :
      L (ad (G := G) X V) = ad (G := Aˣ) (L X) (L V) := by
    exact (hLie X V).trans (invariantBracketInAlgebra (R := A) (L X) (L V)).symm
  have hODE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => NormedSpace.exp (w s))
        (NormedSpace.exp (w t) * L q.2) t := by
    obtain ⟨hz, hD⟩ := logarithmVelocity d hd q.1 q.2 t (hq t ht)
    change DifferentiableAt ℝ z t at hz
    change Specs.GeoEleven.C02.OperatorD.value (ad (G := G) (z t)) (deriv z t) = q.2 at hD
    have hw : HasDerivAt w (L (deriv z t)) t := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt
    apply exp_hasDerivAt_of_operatorD hw
    change C02.operatorD (ad (G := Aˣ) (L (z t))) (L (deriv z t)) = L q.2
    rw [← C02.operatorD_intertwines _ _ L (hinter (z t))]
    exact congrArg L hD
  have hinit : z 0 = q.1 := by
    have hz0 : p (q, 0) = expG q.1 := by simp [p, hzero]
    change d.symm (p (q, 0)) = q.1
    rw [hz0, hd hq₀]
    exact d.left_inv hq₀
  have h := endpoint_of_mul_ode (fun s => NormedSpace.exp (w s)) (L q.2) hODE
  change NormedSpace.exp (L (d.symm (expG q.1 * expG q.2))) =
    NormedSpace.exp (L q.1) * NormedSpace.exp (L q.2)
  change NormedSpace.exp (L (z 1)) = NormedSpace.exp (L (z 0)) * NormedSpace.exp (L q.2) at h
  rw [hinit] at h
  simpa only [z, p, one_smul] using h

end Algebra

theorem exp_log_mul : exp_log_mulType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  dsimp only
  intro n ρ d h0 hd
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  exact exp_log_mul_algebra (E := E) (G := G) ρ.toLinearMap (fun X V => ρ.map_lie X V) d h0 hd

end GeoEleven.LocalMatrixProduct
