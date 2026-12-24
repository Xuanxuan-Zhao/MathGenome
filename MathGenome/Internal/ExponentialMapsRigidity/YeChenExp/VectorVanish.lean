import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VectorVanish
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorInvariance
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DenseOrbit

noncomputable section

open Function Set

namespace YeChenExp

theorem vector_vanish_backward_orbit :
    Specs.YeChenExp.VectorVanish.vector_vanish_backward_orbit_type := by
  intro param V p hrep hequiv
  have hp : f (param : ℂ) p = p := by
    have h := hrep.1.2
    change (f (param : ℂ))^[1] p = p at h
    simpa only [iterate_one] using h
  have hpderiv : deriv (f (param : ℂ)) p = p := (hasDerivAt_f _ _).deriv.trans hp
  have hnorm : 1 < ‖p‖ := by
    have h := hrep.2
    change 1 < ‖deriv ((f (param : ℂ))^[1]) p‖ at h
    simpa only [iterate_one, hpderiv] using h
  have hpne : p ≠ 1 := by
    intro h
    simp [h] at hnorm
  have hpzero : V p = 0 := by
    have h := hequiv p
    change V (f (param : ℂ) p) = deriv (f (param : ℂ)) p * V p at h
    rw [hp, hpderiv] at h
    by_contra hne
    exact hpne (mul_right_cancel₀ hne (h.symm.trans (one_mul (V p)).symm))
  have hpre (z : ℂ) (hz : V (f (param : ℂ) z) = 0) : V z = 0 := by
    have h := hequiv z
    change V (f (param : ℂ) z) = deriv (f (param : ℂ)) z * V z at h
    rw [hz, (hasDerivAt_f _ _).deriv] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (f_ne_zero param.property z)
  refine ⟨hpzero, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_backwardOrbit.mp hx
  have hiter (m : ℕ) : V ((f (param : ℂ))^[m] x) = 0 → V x = 0 := by
    induction m with
    | zero => exact id
    | succ m ih =>
      rw [iterate_succ_apply']
      exact fun hm => ih (hpre _ hm)
  exact hiter n (hn.symm ▸ hpzero)

theorem normalized_vector_vanish :
    Specs.YeChenExp.VectorVanish.normalized_vector_vanish_type := by
  intro param R hR hnorm
  obtain ⟨C, hC, hinvariance⟩ := normalized_vector_invariance param R hR hnorm
  obtain ⟨_, _, _, _, _, _, hband⟩ :=
    two_bands (c := (param : ℂ)) param.property ∅ isCompact_empty
  obtain ⟨_, _, _, _, p, _, _, _, hrep, hp⟩ := hband
  have hclosure := (backward_orbit_properties param.property hrep hp).2.2.2
  refine ⟨C, hC, ?_⟩
  intro ν hν
  obtain ⟨hper, hequiv⟩ := hinvariance ν hν
  refine ⟨hper, hequiv, ?_⟩
  intro hzero
  have hback := (vector_vanish_backward_orbit param (R ν).1 p hrep
    (fun z => by simpa only [hzero, zero_mul, add_zero] using hequiv z)).2
  have hcont : Continuous (R ν).1 := (hR.1 ν).1 .finite
  rw [← hclosure]
  exact closure_minimal hback (isClosed_eq hcont continuous_const)

end YeChenExp
