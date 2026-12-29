import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ExteriorData

noncomputable section
namespace A056

-- Expose the same canonical objects used in downstream specifications.
namespace ExteriorData
abbrev exteriorArity := @A056.exteriorArity
abbrev Covector := @A056.Covector
abbrev ExteriorVector := @A056.ExteriorVector
abbrev scalarCovector := @A056.scalarCovector
abbrev scalarVector := @A056.scalarVector
abbrev frameVector := @A056.frameVector
abbrev frameLength := @A056.frameLength
abbrev asExteriorPower := @A056.asExteriorPower
abbrev exteriorLength := @A056.exteriorLength
abbrev IsSimpleVector := @A056.IsSimpleVector
abbrev IsUnitSimple := @A056.IsUnitSimple
abbrev comass := @A056.comass
abbrev massNorm := @A056.massNorm
abbrev standardOrientation := @A056.standardOrientation
abbrev wedgeNat := @A056.wedgeNat
abbrev wedge := @A056.wedge
abbrev oneCovector := @A056.oneCovector
abbrev wedgeOne := @A056.wedgeOne
abbrev contract := @A056.contract
abbrev exteriorPullback := @A056.exteriorPullback
abbrev exteriorAction := @A056.exteriorAction
end ExteriorData

variable {N k : ℕ} {m : ℤ}

theorem covector_outside (h : m < 0 ∨ (N : ℤ) < m) : Subsingleton (Covector N m) := by
  have hn : N < exteriorArity N m := by
    cases m with
    | ofNat n =>
      change (n : ℤ) < 0 ∨ (N : ℤ) < (n : ℤ) at h
      change N < n
      omega
    | negSucc n => exact Nat.lt_succ_self _
  apply (Module.finrank_zero_iff (R := ℝ)).mp
  rw [(exteriorDualEquiv N (exteriorArity N m)).finrank_eq, Module.finrank_linearMap,
    exteriorPower.finrank_eq]
  simp [E, Nat.choose_eq_zero_of_lt hn]

theorem exteriorVector_outside (h : m < 0 ∨ (N : ℤ) < m) :
    Subsingleton (ExteriorVector N m) := by
  let _ := covector_outside h
  exact ⟨fun a b => ContinuousLinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

theorem scalar_pairing (N : ℕ) (x y : ℝ) :
    scalarVector N x (scalarCovector N y) = y * x := by
  change ((scalarCovector N).symm (scalarCovector N y)) • x = _
  rw [ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]

theorem asExteriorPower_frame (v : Fin k → E N) :
    asExteriorPower (m := k) (frameVector v) = exteriorPower.ιMulti ℝ k v := by
  unfold asExteriorPower
  apply (Module.evalEquiv ℝ (⋀[ℝ]^(exteriorArity N k) (E N))).injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro f
  obtain ⟨a, rfl⟩ := (exteriorDualEquiv N k).surjective f
  change frameVector v ((exteriorDualEquiv N k).symm (exteriorDualEquiv N k a)) =
    exteriorPower.alternatingMapLinearEquiv (forgetContinuityEquiv N k a)
      (exteriorPower.ιMulti ℝ k v)
  rw [LinearEquiv.symm_apply_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem exteriorLength_frame (v : Fin k → E N) :
    exteriorLength (m := k) (frameVector v) = frameLength v := by
  rw [exteriorLength, asExteriorPower_frame, frameLength, ← exteriorPower.inner_ιMulti_self,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem contract_apply (l : E N →L[ℝ] ℝ) (ξ : ExteriorVector N m) (b : Covector N (m-1)) :
    contract (m := m) l ξ b = ξ (wedgeOne m l b) := rfl

end A056
