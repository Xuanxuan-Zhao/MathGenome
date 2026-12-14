import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0511
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BishopGromov
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperbolicHalfSpace

set_option autoImplicit false

open scoped ENNReal

namespace Geo0701.C0511

open P202.BishopGromovData P202.SpaceFormData P202.ModelPolarData
  P202.HyperboloidData P202.PolarIntegrationData
open P202.Geometry

universe u

private lemma radius_pos {k : ℝ} (hk : k ≠ 0) : 0 < 1 / Real.sqrt |k| :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hk))

private lemma inverse_radius_sq {k : ℝ} :
    (((1 / Real.sqrt |k|) ^ 2)⁻¹ : ℝ) = |k| := by
  rw [one_div, inv_pow, inv_inv, Real.sq_sqrt (abs_nonneg k)]

theorem model_profiles : Geo0701Specs.C0511.model_profilesType := by
  intro n hn k
  obtain hk | rfl | hk := lt_trichotomy k 0
  · let a := 1 / Real.sqrt |k|
    have ha : 0 < a := radius_pos hk.ne
    have hcurv : k = -(a ^ 2)⁻¹ := by
      dsimp [a]
      rw [inverse_radius_sq, abs_of_neg hk, neg_neg]
    obtain ⟨S, ⟨c, hc, hs, ht, hp, _⟩, g, hg, _, C, hC, _, _, _, _, hcomplete⟩ :=
      HyperbolicHalfSpace.models.2.1 n hn a ha
    have hchart : HasProjectionChart S := ⟨c, hc, hs, ht, hp⟩
    obtain ⟨hconnected, hsimply⟩ := HyperbolicHalfSpace.models.2.2.1 n a ha
    obtain ⟨q⟩ := hconnected.toNonempty
    exact ⟨modelVolume g q,
      Or.inr (Or.inr ⟨a, ha, hcurv, S, g, C, hchart, hg, hC, hcomplete, q, rfl⟩),
      fun h => (hk.ne h).elim,
      fun h => (lt_asymm hk h).elim,
      fun _ => ⟨S, g, C, q, hchart, hg, hC, hcomplete, hsimply, rfl⟩⟩
  · obtain ⟨G, _, _, hG, _, _⟩ := HyperbolicHalfSpace.models.1 n hn 1 one_pos
    refine ⟨modelVolume G.metric 0, Or.inl ⟨rfl, G, hG, 0, rfl⟩, ?_, ?_, ?_⟩
    · exact fun _ => ⟨G, 0, hG, rfl⟩
    · exact fun h => (lt_irrefl 0 h).elim
    · exact fun h => (lt_irrefl 0 h).elim
  · let a := 1 / Real.sqrt |k|
    have ha : 0 < a := radius_pos hk.ne'
    have hcurv : k = (a ^ 2)⁻¹ := by
      dsimp [a]
      rw [inverse_radius_sq, abs_of_pos hk]
    obtain ⟨_, A, B, _, _, hB⟩ := HyperbolicHalfSpace.models.1 n hn a ha
    obtain ⟨q⟩ := hB.1.toNonempty
    exact ⟨modelVolume B.metric q, Or.inr (Or.inl ⟨a, ha, hcurv, A, B, hB, q, rfl⟩),
      fun h => (hk.ne' h).elim,
      fun _ => ⟨A, B, q, hB, rfl⟩,
      fun h => (lt_asymm hk h).elim⟩

theorem model_volume_formula : Geo0701Specs.C0511.model_volume_formulaType := by
  intro n hn k V hV r hr hrk
  have hvolume :=
    BishopGromov.model_ball_toReal PolarVolumeIntegration.model_volume hn hV r hr hrk
  obtain ⟨G, _, _, _, _, _⟩ := HyperbolicHalfSpace.models.1 n hn 1 one_pos
  have hpos : 0 < (V r).toReal := by
    rw [hvolume]
    exact mul_pos (BishopGromov.omega_pos G.metric hn 0)
      (BishopGromov.weight_integral_pos n k r hr hrk)
  exact ⟨hvolume, hpos, (ENNReal.toReal_pos_iff.mp hpos).2⟩

theorem bishop_gromov : Geo0701Specs.C0511.bishop_gromovType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk V hV p
  exact ⟨PolarVolumeIntegration.ball_volume_finite S g hc p,
    BishopGromov.bishop_gromov S g hn hc C hC R hR k hk V hV p⟩

end Geo0701.C0511
