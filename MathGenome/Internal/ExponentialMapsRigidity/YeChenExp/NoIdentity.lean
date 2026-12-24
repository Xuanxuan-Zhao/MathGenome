import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HighFixed
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoIdentity

open Filter Function Set

namespace YeChenExp

theorem preperiodic_point_in_disk :
    Specs.YeChenExp.NoIdentity.preperiodic_point_in_disk_type := by
  intro c hc p _ hp w r hmeet
  change f c p = p at hp
  let period : ℂ := 2 * Real.pi * Complex.I
  have hperiod : period ≠ 0 := by
    have hreal : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact mul_ne_zero hreal Complex.I_ne_zero
  have hshift (z : ℂ) : f c (z + period) = f c z :=
    (f_eq_iff hc _ _).mpr ⟨1, by simp [period]⟩
  have hne (z : ℂ) : z + period ≠ z := by
    intro heq
    exact hperiod (add_left_cancel (heq.trans (add_zero z).symm))
  obtain ⟨q, hq0, hqp, hq⟩ : ∃ q : ℂ, q ≠ 0 ∧ q ≠ p ∧ f c q = p := by
    by_cases hz : p + period = 0
    · refine ⟨(p + period) + period, by simpa [hz] using hperiod, ?_, ?_⟩
      · intro heq
        rw [add_assoc] at heq
        have hdouble : period + period = 0 := add_left_cancel (heq.trans (add_zero p).symm)
        exact hperiod (by linear_combination hdouble / 2)
      · rw [hshift, hshift, hp]
    · exact ⟨p + period, hz, hne p, (hshift p).trans hp⟩
  have hqunion : q ∈ ⋃ j : ℕ, (f c)^[j + 1] '' disk w r := by
    have himages : (⋃ j : ℕ, (f c)^[j + 1] '' disk w r) = ({0} : Set ℂ)ᶜ :=
      forward_images_disk_eq_punctured c hc w r hmeet
    rw [himages]
    exact hq0
  obtain ⟨j, x, hx, hxq⟩ := mem_iUnion.mp hqunion
  let n := j + 1
  have hn : 0 < n := Nat.succ_pos j
  have hxq' : (f c)^[n] x = q := hxq
  have hxp : x ≠ p := by
    rintro rfl
    exact hqp (hxq'.symm.trans (iterate_fixed hp n))
  have hlanding : (f c)^[n + 1] x = p := by
    rw [iterate_succ_apply', hxq', hq]
  have htail (k : ℕ) (hk : n + 1 ≤ k) : (f c)^[k] x = p := by
    rw [← Nat.sub_add_cancel hk, iterate_add_apply, hlanding]
    exact iterate_fixed hp _
  have hfinite : ((fun j : ℕ => (f c)^[j] x) '' Ioi 0).Finite := by
    refine (((finite_Icc 1 n).image (fun j : ℕ => (f c)^[j] x)).union
      (finite_singleton p)).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    by_cases hkn : k ≤ n
    · exact Or.inl ⟨k, ⟨Nat.succ_le_of_lt hk, hkn⟩, rfl⟩
    · exact Or.inr (htail k (by omega))
  have hmiss : x ∉ (fun j : ℕ => (f c)^[j] x) '' Ioi 0 := by
    rintro ⟨k, hk, hreturn⟩
    have hkpos : 0 < k := hk
    have hlarge : n + 1 ≤ k * (n + 1) := by
      simpa using Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hkpos)
    have hperiodic : (f c)^[k * (n + 1)] x = x := by
      rw [iterate_mul]
      exact iterate_fixed hreturn _
    exact hxp (hperiodic.symm.trans (htail _ hlarge))
  exact ⟨x, q, n, hx, hxp, hq0, hqp, hq, hn, hxq', hlanding, hfinite, hmiss⟩

theorem no_identity_limit_on_disk :
    Specs.YeChenExp.NoIdentity.no_identity_limit_on_disk_type := by
  intro c hc w r hmeet n hn hlim
  obtain ⟨K, _, hK⟩ := high_fixed_points hc
  obtain ⟨p, _, _, hp, _, _, _⟩ := (hK K le_rfl).2.2.2.2
  have hp0 : p ≠ 0 := by
    rw [← hp]
    exact f_ne_zero hc p
  obtain ⟨x, _, _, hx, _, _, _, _, _, _, _, hfinite, hmiss⟩ :=
    preperiodic_point_in_disk c hc p hp0 hp w r hmeet
  apply hmiss
  exact hfinite.isClosed.mem_of_tendsto (hlim.tendsto_at hx)
    (Eventually.of_forall fun j => ⟨n j, hn j, rfl⟩)

theorem no_identity_limit_of_julia_eq_univ :
    Specs.YeChenExp.NoIdentity.no_identity_limit_of_julia_eq_univ_type := by
  intro c hc hJ w r hr
  apply no_identity_limit_on_disk c hc w r
  exact ⟨w, Metric.mem_ball_self hr, by rw [hJ]; exact mem_univ w⟩

end YeChenExp
