import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.ODEData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LinearIVP
import MathGenome.Internal.ODEDynamics.D13Unified.Ch07.VariationConstants

namespace JointExpansions.AN15
open Set D13Unified D13Unified.Ch07.VariationConstants
open scoped Matrix

/- Use real coordinates also for complex spaces, since time is real. -/
set_option maxHeartbeats 800000 in
theorem linearIVP : ODE.LinearIVP := by
  intro 𝕂 _ E _ _ _ _ _ l r s _ hs A b x₀ hA hb
  let I : TimeInterval := ⟨Icc l r, ⟨s, hs⟩, ordConnected_Icc⟩
  let n := Module.finrank ℝ E
  let B := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := B.equivFun.toContinuousLinearEquiv
  let M := fun t => LinearMap.toMatrix B B ((A t).restrictScalars ℝ).toLinearMap
  have hM : ContinuousOn M I.carrier := by
    change ContinuousOn (fun t (i j : Fin n) => M t i j) (Icc l r)
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    simp only [M, LinearMap.toMatrix_apply]
    exact continuousOn_pi.mp (e.continuous.comp_continuousOn
      (hA.clm_apply (continuousOn_const (c := B j)))) i
  have he (t : ℝ) (z : E) : e (A t z + b t) = M t *ᵥ e z + e (b t) := by
    rw [map_add]
    exact congrArg (· + e (b t))
      (LinearMap.toMatrix_mulVec_repr B B ((A t).restrictScalars ℝ).toLinearMap z).symm
  have h := variation_of_constants ℝ n I M (fun t => e (b t)) s (e x₀) hs hM
    (e.continuous.comp_continuousOn hb)
  extract_lets w at h
  obtain ⟨hw, hw₀, hd, _, hu, _⟩ := h
  let x := fun t => e.symm (w t)
  have hx : ContinuousOn x I.carrier := e.symm.continuous.comp_continuousOn hw
  refine ⟨x, ⟨hs, ?_, (hA.clm_apply hx).add hb, ?_⟩, ?_⟩
  · exact (congrArg e.symm hw₀).trans (e.symm_apply_apply _)
  · intro t ht
    have hd' := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    have eq : e.symm (M t *ᵥ w t + e (b t)) = A t (x t) + b t := by
      apply e.injective
      rw [e.apply_symm_apply, he, show e (x t) = w t from e.apply_symm_apply _]
    change HasDerivWithinAt x (A t (x t) + b t) I.carrier t
    rw [← eq]
    exact hd'
  · intro y hy t ht
    have cy := e.continuous.comp_continuousOn (C1OnInterval.continuousOn hy.2.2)
    have dy : ∀ u ∈ I.carrier, HasDerivWithinAt (fun v => e (y v))
        (M u *ᵥ e (y u) + e (b u)) I.carrier u := by
      intro u h_u
      rw [← he]
      exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u (hy.2.2.2 u h_u)
    exact e.eq_symm_apply.mpr (hu _ cy (congrArg e hy.2.1) dy ht)

set_option maxHeartbeats 800000 in
theorem secondOrderIVP : ODE.SecondOrderIVP := by
  intro 𝕂 _ _ l r s hl hs p q f u₀ v₀ hp hq hf
  let P := ContinuousLinearMap.fst 𝕂 𝕂 𝕂
  let Q := ContinuousLinearMap.snd 𝕂 𝕂 𝕂
  let U := Q.prod (0 : 𝕂 × 𝕂 →L[𝕂] 𝕂)
  let V := (0 : 𝕂 × 𝕂 →L[𝕂] 𝕂).prod P
  let W := (0 : 𝕂 × 𝕂 →L[𝕂] 𝕂).prod Q
  let A := fun t => U + p t • V + q t • W
  have hA : ContinuousOn A (Icc l r) :=
    (continuousOn_const.add (hp.smul continuousOn_const)).add (hq.smul continuousOn_const)
  have h := linearIVP hl hs A (fun t => (0, f t)) (u₀, v₀) hA
    (continuousOn_const.prodMk hf)
  have eq : (fun t z => A t z + (0, f t)) =
      fun t (z : 𝕂 × 𝕂) => (z.2, p t * z.1 + q t * z.2 + f t) := by
    funext t z
    apply Prod.ext <;> simp [A, U, V, W, P, Q]
  rw [eq] at h
  exact h

end JointExpansions.AN15
