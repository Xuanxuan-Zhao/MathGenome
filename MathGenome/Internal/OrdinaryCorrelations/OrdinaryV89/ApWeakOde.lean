import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApWeakOde
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApWeakDerivative
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.OpenPos

namespace OrdinaryV89.ApWeakOde

open Set MeasureTheory ApWeakDerivative
open scoped ContDiff Interval Topology

open private exp_smooth from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApWeakDerivative

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def scalarExp (c : 𝕜) (x : ℝ) : 𝕜 := NormedSpace.exp (x • c)

private theorem hasDerivAt_scalarExp (c : 𝕜) (x : ℝ) : HasDerivAt (scalarExp c) (scalarExp c x * c) x := by
  change HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • c)) _ x
  simpa [scalarExp, Algebra.smul_def] using
    (hasFDerivAt_exp_smul_const (𝕂 := ℝ) c x).hasDerivAt

private theorem scalarExp_mul (c d : 𝕜) (x : ℝ) : scalarExp c x * scalarExp d x = scalarExp (c + d) x := by
  rw [scalarExp, scalarExp, ← NormedSpace.exp_add, ← smul_add]
  rfl

private theorem scalarExp_ne_zero (c : 𝕜) (x : ℝ) : scalarExp c x ≠ 0 := by
  intro hzero
  have h := scalarExp_mul c (-c) x
  rw [hzero, zero_mul, add_neg_cancel] at h
  simp [scalarExp] at h

/-- The primitive of the exponential with value zero at the base point. -/
private noncomputable def primitive (d : 𝕜) (a x : ℝ) : 𝕜 :=
  if d = 0 then (x - a) • (1 : 𝕜) else (scalarExp d x - scalarExp d a) / d

private theorem primitive_base (d : 𝕜) (a : ℝ) : primitive d a a = 0 := by
  simp [primitive]

private theorem primitive_smooth (d : 𝕜) (a : ℝ) : ContDiff ℝ ∞ (primitive d a) := by
  by_cases hd : d = 0
  · have heq : primitive d a = fun x ↦ (x - a) • (1 : 𝕜) := by
      funext x
      simp [primitive, hd]
    rw [heq]
    exact (contDiff_id.sub contDiff_const).smul contDiff_const
  · have heq : primitive d a = fun x ↦ (scalarExp d x - scalarExp d a) * d⁻¹ := by
      funext x
      simp [primitive, hd, div_eq_mul_inv]
    rw [heq]
    exact
      ((exp_smooth d).sub (contDiff_const (c := scalarExp d a))).mul (contDiff_const (c := d⁻¹))

private theorem hasDerivAt_primitive (d : 𝕜) (a x : ℝ) :
    HasDerivAt (primitive d a) (scalarExp d x) x := by
  by_cases hd : d = 0
  · have heq : primitive d a = fun x ↦ (x - a) • (1 : 𝕜) := by
      funext x
      simp [primitive, hd]
    rw [heq]
    simpa [scalarExp, hd] using ((hasDerivAt_id x).sub_const a).smul_const (1 : 𝕜)
  · have heq : primitive d a = fun x ↦ (scalarExp d x - scalarExp d a) / d := by
      funext x
      simp [primitive, hd]
    rw [heq]
    simpa only [mul_div_cancel_right₀ _ hd] using
      ((hasDerivAt_scalarExp d x).sub_const (scalarExp d a)).div_const d

private theorem locallyIntegrableOn_of_localSquare {v : ℝ → 𝕜} {I : Set ℝ}
    (hI : IsOpen I)
    (hv : ∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp v 2 (volume.restrict K)) :
    LocallyIntegrableOn v I := by
  apply (locallyIntegrableOn_iff hI.isLocallyClosed).mpr
  intro K hKI hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact (hv K hKI hK).integrable (by norm_num)

/-- Apply the first-order theorem successively to the second factor and to the original
function. The same constants then give a classical system on the whole real line. -/
private theorem basedSolution {I : Set ℝ} {v g : ℝ → 𝕜} {a : ℝ} (c₁ c₂ : 𝕜)
    (hI : IsOpen I) (hord : OrdConnected I) (ha : a ∈ I)
    (hv : LocallyIntegrableOn v I) (hg : LocallyIntegrableOn g I)
    (hvg : HasWeakDerivative I v g)
    (hw : HasWeakDerivative I (fun x ↦ g x - c₂ * v x)
      (fun x ↦ c₁ * (g x - c₂ * v x))) :
    ∃ A B : 𝕜,
      let u : ℝ → 𝕜 := fun x ↦ scalarExp c₂ x * (B + A * primitive (c₁ - c₂) a x)
      v =ᵐ[volume.restrict I] u ∧
        (∀ x : ℝ, HasDerivAt u (c₂ * u x + scalarExp c₁ x * A) x) ∧
        g =ᵐ[volume.restrict I] deriv u := by
  let w : ℝ → 𝕜 := fun x ↦ g x - c₂ * v x
  have hwInt : LocallyIntegrableOn w I :=
    hg.sub (hv.continuousOn_mul (g := fun _ ↦ c₂) continuousOn_const hI.isLocallyClosed)
  have hFirst : HasWeakDerivative I w (fun x ↦ c₁ * w x + (0 : ℝ → 𝕜) x) := by
    simpa [w] using hw
  obtain ⟨A, hA⟩ :=
    (firstOrderSolutions (f := 0) c₁ hI hord ha hwInt (locallyIntegrableOn_const 0)).mp hFirst
  have hA' : w =ᵐ[volume.restrict I] fun x ↦ scalarExp c₁ x * A := by
    simpa [scalarExp] using hA
  have hSecond : HasWeakDerivative I v (fun x ↦ c₂ * v x + scalarExp c₁ x * A) :=
    hvg.congr hI.measurableSet Filter.EventuallyEq.rfl (hA'.mono fun x hx ↦ by
      change w x = scalarExp c₁ x * A at hx
      change g x = c₂ * v x + scalarExp c₁ x * A
      rw [← hx]
      dsimp [w]
      ring)
  have hforcing : LocallyIntegrableOn (fun x ↦ scalarExp c₁ x * A) I :=
    ((exp_smooth c₁).continuous.mul continuous_const).continuousOn.locallyIntegrableOn
      hI.measurableSet
  obtain ⟨B, hB⟩ := (firstOrderSolutions c₂ hI hord ha hv hforcing).mp hSecond
  have hint (x : ℝ) :
      (∫ t in a..x, scalarExp (-c₂) t * (scalarExp c₁ t * A)) = A * primitive (c₁ - c₂) a x := by
    have hprod (t : ℝ) : scalarExp (-c₂) t * (scalarExp c₁ t * A) = A * scalarExp (c₁ - c₂) t := by
      rw [← mul_assoc, mul_comm (scalarExp (-c₂) t), scalarExp_mul, sub_eq_add_neg, mul_comm]
    simp_rw [hprod]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_primitive (c₁ - c₂) a t)
      ((exp_smooth (c₁ - c₂)).continuous.intervalIntegrable a x),
      primitive_base, sub_zero]
  let u : ℝ → 𝕜 := fun x ↦ scalarExp c₂ x * (B + A * primitive (c₁ - c₂) a x)
  have huv : v =ᵐ[volume.restrict I] u := by
    change v =ᵐ[volume.restrict I] (fun x ↦ scalarExp c₂ x *
      (B + ∫ t in a..x, scalarExp (-c₂) t * (scalarExp c₁ t * A))) at hB
    simpa only [u, hint] using hB
  have hu (x : ℝ) : HasDerivAt u (c₂ * u x + scalarExp c₁ x * A) x := by
    dsimp [u]
    convert (hasDerivAt_scalarExp c₂ x).mul
      (((hasDerivAt_primitive (c₁ - c₂) a x).const_mul A).const_add B) using 1
    have hexp : scalarExp c₂ x * scalarExp (c₁ - c₂) x = scalarExp c₁ x := by
      rw [scalarExp_mul, add_sub_cancel]
    rw [← hexp]
    ring
  refine ⟨A, B, huv, hu, ?_⟩
  filter_upwards [huv, hA'] with x hxv hxw
  change v x = u x at hxv
  change g x - c₂ * v x = scalarExp c₁ x * A at hxw
  rw [(hu x).deriv, ← hxv, ← hxw]
  ring

theorem classicalRepresentative : Spec.classicalRepresentative := by
  intro 𝕜 _ I v g c₁ c₂ hI hord hv hg hvg hw
  obtain hEmpty | ⟨a, ha⟩ := I.eq_empty_or_nonempty
  · subst I
    refine ⟨fun _ ↦ 0, ?_, ?_, contDiff_const, by simp, 0, 0, ?_⟩
    · rw [Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    · rw [Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    · intro x
      split <;> simp
  obtain ⟨A, B, huv, hu, hgu⟩ := basedSolution c₁ c₂ hI hord ha
    (locallyIntegrableOn_of_localSquare hI hv) (locallyIntegrableOn_of_localSquare hI hg) hvg hw
  let u : ℝ → 𝕜 := fun x ↦ scalarExp c₂ x * (B + A * primitive (c₁ - c₂) a x)
  refine ⟨u, huv, hgu, (exp_smooth c₂).mul
    (contDiff_const.add (contDiff_const.mul (primitive_smooth _ _))), ?_, ?_⟩
  · intro x _
    have hfactor : (fun t ↦ deriv u t - c₂ * u t) = fun t ↦ scalarExp c₁ t * A := by
      funext t
      rw [(hu t).deriv, add_sub_cancel_left]
    have hx := congrFun hfactor x
    rw [hfactor, hx]
    convert (hasDerivAt_scalarExp c₁ x).mul_const A using 1
    ring
  · by_cases hc : c₁ = c₂
    · subst c₁
      refine ⟨B - a • A, A, fun x ↦ ?_⟩
      simp [u, primitive, scalarExp, Algebra.smul_def, map_sub]
      left
      ring
    · let d := c₁ - c₂
      have hd : d ≠ 0 := sub_ne_zero.mpr hc
      refine ⟨A / d, B - A / d * scalarExp d a, fun x ↦ ?_⟩
      simp only [ite_eq_right hc]
      change scalarExp c₂ x * (B + A * primitive d a x) =
        A / d * scalarExp c₁ x + (B - A / d * scalarExp d a) * scalarExp c₂ x
      have hexp : scalarExp c₂ x * scalarExp d x = scalarExp c₁ x := by
        rw [scalarExp_mul, show c₂ + d = c₁ by dsimp [d]; ring]
      rw [← hexp]
      simp only [primitive, ite_eq_right hd, div_eq_mul_inv]
      ring

theorem uniqueContinuation : Spec.uniqueContinuation := by
  intro 𝕜 _ I J v g c₁ c₂ hI hord hv hg hvg hw hJ _ ⟨a, haJ⟩ hJI hzero
  obtain ⟨A, B, huv, hu, _⟩ := basedSolution c₁ c₂ hI hord (hJI haJ)
    (locallyIntegrableOn_of_localSquare hI hv) (locallyIntegrableOn_of_localSquare hI hg) hvg hw
  let u : ℝ → 𝕜 := fun x ↦ scalarExp c₂ x * (B + A * primitive (c₁ - c₂) a x)
  have huvJ : v =ᵐ[volume.restrict J] u := ae_restrict_of_ae_restrict_of_subset hJI huv
  have huJ : EqOn u 0 J :=
    Measure.eqOn_open_of_ae_eq (huvJ.symm.trans hzero)
      hJ (fun x _ ↦ (hu x).continuousAt.continuousWithinAt) continuousOn_const
  have hval : u a = 0 := huJ haJ
  have hderiv : deriv u a = 0 := by
    have hEq : u =ᶠ[𝓝 a] (0 : ℝ → 𝕜) :=
      Filter.eventually_of_mem (hJ.mem_nhds haJ) fun _ hx ↦ huJ hx
    exact hEq.deriv_eq.trans (by simp)
  have hA : A = 0 := by
    have hd : deriv u a = c₂ * u a + scalarExp c₁ a * A := (hu a).deriv
    rw [hval, hderiv, mul_zero, zero_add] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (scalarExp_ne_zero c₁ a)
  have hB : B = 0 := by
    have : scalarExp c₂ a * B = 0 := by simpa [u, hA] using hval
    exact (mul_eq_zero.mp this).resolve_left (scalarExp_ne_zero c₂ a)
  refine huv.trans (Filter.EventuallyEq.of_eq ?_)
  funext x
  simp [hA, hB]

end OrdinaryV89.ApWeakOde
