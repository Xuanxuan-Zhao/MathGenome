import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.CompactInner
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Batteries.Tactic.OpenPrivate

open Bundle ContinuousLinearMap Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven.C06.BiInvariantMetric

open Specs.GeoEleven.C06.BiInvariantMetric
open Specs.GeoEleven.RiemannianDefs (pullbackTangentFormValue)

open private contMDiffAt_pullbackBilinear from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "GI" => 𝓘(ℝ, E)

private def leftDeriv (a x : G) : E →L[ℝ] E :=
  mfderiv GI GI (a * ·) x

private def rightDeriv (a x : G) : E →L[ℝ] E :=
  mfderiv GI GI (· * a) x

private def leftCoordinates (x : G) : E →L[ℝ] E := leftDeriv x⁻¹ x

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem leftDeriv_one (x : G) : leftDeriv (E := E) 1 x = .id ℝ E := by
  unfold leftDeriv
  rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
  rfl

private theorem leftDeriv_mul (a b x : G) (u : E) :
    leftDeriv (a * b) x u = leftDeriv (E := E) a (b * x) (leftDeriv b x u) := by
  have heq : (a * ·) ∘ (b * ·) = ((a * b) * ·) := funext (fun _ => (mul_assoc _ _ _).symm)
  have h := mfderiv_comp_apply (I := GI) (I' := GI) (I'' := GI) x
    ((contMDiff_mul_left (I := GI) (n := ∞) (a := a)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := GI) (n := ∞) (a := b)).mdifferentiableAt (by simp)) u
  rw [heq] at h
  exact h

private theorem leftCoordinates_left (a x : G) (u : E) :
    leftCoordinates (a * x) (leftDeriv (E := E) a x u) = leftCoordinates (E := E) x u := by
  have h := (leftDeriv_mul ((a * x)⁻¹) a x u).symm
  rw [mul_inv_rev, inv_mul_cancel_right] at h
  simpa only [leftCoordinates, mul_inv_rev] using h

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem leftCoordinates_one : leftCoordinates (E := E) (1 : G) = .id ℝ E := by
  simpa only [leftCoordinates, inv_one] using leftDeriv_one (E := E) (1 : G)

private theorem leftCoordinates_injective (x : G) : Function.Injective (leftCoordinates (E := E) x) := by
  have h (u : E) : leftDeriv x (1 : G) (leftCoordinates (E := E) x u) = u := by
    have h := (leftDeriv_mul x x⁻¹ x u).symm
    rwa [inv_mul_cancel, mul_inv_cancel, leftDeriv_one, id_apply] at h
  exact (show Function.LeftInverse (leftDeriv x (1 : G)) (leftCoordinates x) from h).injective

set_option backward.isDefEq.respectTransparency false in
private theorem leftCoordinates_right (a x : G) (u : E) :
    leftCoordinates (x * a) (rightDeriv (E := E) a x u) =
      adjointLinear (E := E) a⁻¹ (leftCoordinates (E := E) x u) := by
  let c : G → G := MulAut.conj a⁻¹
  have h₁ := mfderiv_comp_apply (I := GI) (I' := GI) (I'' := GI) x
    ((contMDiff_mul_left (I := GI) (n := ∞) (a := (x * a)⁻¹)).mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := GI) (n := ∞) (a := a)).mdifferentiableAt (by simp)) u
  have hc : ContMDiff GI GI ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h₂ := mfderiv_comp_apply_of_eq (I := GI) (I' := GI) (I'' := GI) x
    (hc.mdifferentiableAt (by simp) (x := (1 : G)))
    ((contMDiff_mul_left (I := GI) (n := ∞) (a := x⁻¹)).mdifferentiableAt (by simp))
    (inv_mul_cancel x) u
  have heq : ((x * a)⁻¹ * ·) ∘ (· * a) = c ∘ (x⁻¹ * ·) := by
    funext y
    simp [c, mul_inv_rev, mul_assoc]
  rw [heq] at h₁
  exact h₁.symm.trans h₂

private def leftForm (b : E →L[ℝ] E →L[ℝ] ℝ) : TangentBilinearForm (M := G) GI := by
  intro x
  let : IsNormableSpace ℝ (TangentSpace GI x) := inferInstanceAs (IsNormableSpace ℝ E)
  exact pullbackBilinear (V := TangentSpace GI x) (W := E) (leftCoordinates (E := E) x) b

set_option backward.isDefEq.respectTransparency false in
private theorem leftForm_smooth (b : E →L[ℝ] E →L[ℝ] ℝ) :
    (leftForm (G := G) b).Smooth := by
  intro p
  let f : G → G → G := fun x y => x⁻¹ * y
  have hf : ContMDiff (ModelWithCorners.prod GI GI) GI ∞ (Function.uncurry f) :=
    contMDiff_fst.inv.mul contMDiff_snd
  let A := inTangentCoordinates GI GI id (fun x => f x x)
    (fun x => mfderiv GI GI (f x) x) p
  have hA : ContMDiffAt GI 𝓘(ℝ, E →L[ℝ] E) ∞ A p :=
    (hf (p, p)).mfderiv f id contMDiffAt_id (by simp)
  have hB : ContMDiffAt GI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun _ : G => b) p :=
    contMDiffAt_const
  refine (contMDiffAt_pullbackBilinear hA hB).congr_of_eventuallyEq ?_
  have hframe :
      (trivializationAt E (TangentSpace GI) (1 : G)).continuousLinearMapAt ℝ 1 =
        (show TangentSpace GI (1 : G) →L[ℝ] E from .id ℝ E) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source E (1 : G))]
    exact ContinuousLinearMap.ext
      ((tangentBundleCore GI G).coordChange_self (achart E (1 : G)) 1 (mem_chart_source E 1))
  have hconst (x : G) : f x x = 1 := inv_mul_cancel x
  have hA' (x : G) :
      A x = (leftCoordinates (E := E) x).comp
        ((trivializationAt E (TangentSpace GI) p).symmL ℝ x) := by
    let T (y z : G) : E →L[ℝ] E :=
      (trivializationAt E (TangentSpace GI) y).continuousLinearMapAt ℝ z
    let S : E →L[ℝ] E := (trivializationAt E (TangentSpace GI) p).symmL ℝ x
    change (T (f p p) (f x x)).comp ((leftCoordinates (E := E) x).comp S) =
      (leftCoordinates (E := E) x).comp S
    rw [hconst, hconst, show T 1 1 = ContinuousLinearMap.id ℝ E from hframe, id_comp]
  filter_upwards [] with x
  rw [hA']
  ext u v
  rfl

private theorem pullback_eq_iff (m : RiemannianMetricData (M := G) GI) (f : G → G) :
    pullbackTangentFormValue (I := GI) (J := GI) f m.inner = m.inner ↔
      ∀ (x : G) (u v : E),
        m.inner (f x) (mfderiv GI GI f x u) (mfderiv GI GI f x v) = m.inner x u v := by
  constructor
  · intro h x u v
    exact congrArg (fun B : TangentBilinearForm (M := G) GI => B x u v) h
  · intro h
    funext x
    exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => h x u v

private theorem metric_in_leftCoordinates (m : RiemannianMetricData (M := G) GI)
    (hm : LeftInvariant m) (x : G) (u v : E) :
    m.inner x u v = m.inner (1 : G) (leftCoordinates (E := E) x u) (leftCoordinates (E := E) x v) := by
  have h := (pullback_eq_iff m (x⁻¹ * ·)).mp (hm x⁻¹) x u v
  change m.inner (x⁻¹ * x) (leftCoordinates (E := E) x u) (leftCoordinates (E := E) x v) = _ at h
  rw [inv_mul_cancel] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_leftInvariantMetric_aux : existsUnique_leftInvariantMetricStatement (E := E) (G := G) := by
  intro b hb hp
  let m : RiemannianMetricData (M := G) GI :=
    { inner := leftForm b
      symm := fun x u v => hb (leftCoordinates (E := E) x u) (leftCoordinates (E := E) x v)
      pos := by
        intro x u hu
        let D := leftCoordinates (E := E) x
        exact hp (D u) (fun hz => hu (leftCoordinates_injective (E := E) x
          (hz.trans (map_zero D).symm)))
      smooth := leftForm_smooth b }
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · intro a
    apply (pullback_eq_iff m (a * ·)).mpr
    intro x u v
    change b (leftCoordinates (a * x) (leftDeriv a x u))
      (leftCoordinates (a * x) (leftDeriv a x v)) = b (leftCoordinates (E := E) x u) (leftCoordinates (E := E) x v)
    rw [leftCoordinates_left, leftCoordinates_left]
  · intro u v
    change b (leftCoordinates (1 : G) u) (leftCoordinates (1 : G) v) = b u v
    rw [leftCoordinates_one, id_apply, id_apply]
  · intro n hn
    have h : n.inner = m.inner := by
      funext x
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      exact (metric_in_leftCoordinates n hn.1 x u v).trans (hn.2 _ _)
    have hInjective : Function.Injective (RiemannianMetricData.inner (M := G) (I := GI)) := by
      rintro ⟨B, _, _, _⟩ ⟨C, _, _, _⟩ hBC
      change B = C at hBC
      cases hBC
      rfl
    exact hInjective h

set_option backward.isDefEq.respectTransparency false in
private theorem rightInvariant_iff_adInvariant_aux : rightInvariant_iff_adInvariantStatement (E := E) (G := G) := by
  intro m hm
  constructor
  · intro hr a u v
    have h := (pullback_eq_iff m (· * a⁻¹)).mp (hr a⁻¹) 1 u v
    change m.inner (1 * a⁻¹) (rightDeriv (E := E) a⁻¹ 1 u) (rightDeriv (E := E) a⁻¹ 1 v) = _ at h
    rw [metric_in_leftCoordinates m hm (1 * a⁻¹), leftCoordinates_right,
      leftCoordinates_right, inv_inv, leftCoordinates_one, id_apply, id_apply] at h
    exact h
  · intro hb a
    apply (pullback_eq_iff m (· * a)).mpr
    intro x u v
    change m.inner (x * a) (rightDeriv (E := E) a x u) (rightDeriv (E := E) a x v) = m.inner x u v
    rw [metric_in_leftCoordinates m hm (x * a), leftCoordinates_right,
      leftCoordinates_right, metric_in_leftCoordinates m hm x]
    exact hb a⁻¹ _ _

section FiniteDimensional

variable [FiniteDimensional ℝ E] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
private theorem ad_skew_aux [SecondCountableTopology G] : ad_skewStatement (E := E) (G := G) := by
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro b hb X Y Z
  let R := E →L[ℝ] E
  let A : G → R := adjointLinear (E := E)
  let J := 𝓘(ℝ, R)
  have hA : MDifferentiableAt GI J A (1 : G) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  have hOne : A 1 = ContinuousLinearMap.id ℝ E :=
    congrArg Units.val ((adjoint (E := E) (G := G)).map_one)
  let P : R → ℝ := fun T => b (T Y) (T Z)
  have hP := (hasFDerivAt_const b (A 1)).clm_apply
    ((hasFDerivAt_id (A 1)).clm_apply (hasFDerivAt_const (show E from Y) (A 1)))
  have hP' := hP.clm_apply
    ((hasFDerivAt_id (A 1)).clm_apply (hasFDerivAt_const (show E from Z) (A 1)))
  have hChain := hP'.hasMFDerivAt.comp (1 : G) hA.hasMFDerivAt
  have hConst : P ∘ A = fun _ => b Y Z := funext fun a => hb a Y Z
  have hD := hChain.mfderiv
  change mfderiv GI 𝓘(ℝ) (P ∘ A) (1 : G) = _ at hD
  rw [hConst, mfderiv_const] at hD
  have hZero := DFunLike.congr_fun hD X
  let T : R := mfderiv GI J A (1 : G) X
  have hEval : 0 = b (A 1 Y) (T Z) + b (T Y) (A 1 Z) := by
    change (0 : ℝ) =
      ((b (A 1 Y)).comp ((A 1).comp (0 : R →L[ℝ] E) + (ContinuousLinearMap.id ℝ R).flip Z) +
        (b.comp ((A 1).comp (0 : R →L[ℝ] E) + (ContinuousLinearMap.id ℝ R).flip Y) +
          (0 : R →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)).flip (A 1 Y)).flip (A 1 Z)) T at hZero
    simp only [comp_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, flip_apply] at hZero
    exact hZero
  rw [hOne, id_apply, id_apply] at hEval
  have hY : T Y = (show E from (⁅X, Y⁆ : GroupLieAlgebra GI G)) := adjointLinear_differential X Y
  have hZ : T Z = (show E from (⁅X, Z⁆ : GroupLieAlgebra GI G)) := adjointLinear_differential X Z
  rw [hY, hZ, add_comm] at hEval
  exact hEval.symm

set_option backward.isDefEq.respectTransparency false in
private theorem exists_biInvariantMetric_aux [CompactSpace G] :
    exists_biInvariantMetricStatement (E := E) (G := G) := by
  let : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul GI ∞).continuous
      continuous_inv := (contMDiff_inv GI ∞).continuous }
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  let ρ : G →* (E ≃ₗ[ℝ] E) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).toMonoidHom.comp
      ((Units.map (ContinuousLinearMap.toLinearMapRingHom : (E →L[ℝ] E) →+* E →ₗ[ℝ] E)).comp
        (adjoint (E := E)))
  have hρ : Continuous (fun p : G × E => ρ p.1 p.2) :=
    (contMDiff_adjointLinear (E := E) (G := G)).continuous.comp continuous_fst
      |>.clm_apply continuous_snd
  let e := toEuclidean (E := E)
  let b : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ
    (fun x y => inner ℝ (e x) (e y))
    (fun x y z => by rw [map_add, inner_add_left])
    (fun r x y => by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun x y z => by rw [map_add, inner_add_right])
    (fun r x y => by rw [map_smul, real_inner_smul_right, smul_eq_mul])
  have hb : b.IsSymm := by
    constructor
    intro x y
    change inner ℝ (e x) (e y) = inner ℝ (e y) (e x)
    exact real_inner_comm _ _
  have hbpos (x : E) (hx : x ≠ 0) : 0 < b x x :=
    real_inner_self_pos.mpr (fun h => hx (e.injective (h.trans (map_zero e).symm)))
  obtain ⟨B, _, hB, hBpos, hBinv⟩ :=
    CompactInner.exists_invariant_inner_product ρ hρ b hb hbpos
  let B' : E →L[ℝ] E →L[ℝ] ℝ := B.toContinuousBilinearMap
  obtain ⟨m, ⟨hm, hm₁⟩, _⟩ :=
    existsUnique_leftInvariantMetric_aux (E := E) (G := G) B' (fun u v => hB.eq u v) hBpos
  refine ⟨m, hm, (rightInvariant_iff_adInvariant_aux (E := E) (G := G) m hm).mpr ?_⟩
  intro a u v
  change m.inner 1 (ρ a u) (ρ a v) = m.inner 1 u v
  rw [hm₁, hm₁]
  exact hBinv a u v

end FiniteDimensional

end

theorem existsUnique_leftInvariantMetric : existsUnique_leftInvariantMetricType :=
  @existsUnique_leftInvariantMetric_aux

theorem rightInvariant_iff_adInvariant : rightInvariant_iff_adInvariantType :=
  @rightInvariant_iff_adInvariant_aux

theorem ad_skew : ad_skewType :=
  @ad_skew_aux

theorem exists_biInvariantMetric : exists_biInvariantMetricType :=
  @exists_biInvariantMetric_aux

end GeoEleven.C06.BiInvariantMetric
