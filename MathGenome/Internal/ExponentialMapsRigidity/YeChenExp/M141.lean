import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MUni

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare
open Function Set
open scoped ENNReal

namespace YeChenExp

theorem singular_orbit_scale_conditional
    (doubling : Specs.YeChenExp.MDoubling.closest_return_doubling_type)
    (radiusComparison : Specs.YeChenExp.MRadiusCompare.radius_compare_type) :
    Specs.YeChenExp.M141.singular_orbit_scale_type := by
  intro c μ Γ hreg hΓ
  obtain ⟨a₀, ha₀, havoid⟩ := disk_avoidance c μ hreg
  obtain ⟨B, p, β, _, hp, hβ, hdouble⟩ := doubling c μ hreg
  obtain ⟨L, R, hL, hR, hradius⟩ := radiusComparison c μ Γ hreg hΓ
  obtain ⟨r, D₀, hr, hD₀, huni⟩ := return_univalence c μ hreg
  let δ := min a₀ (min r (min p L))
  let C := max D₀ (max R B)
  have hδ : 0 < δ := lt_min ha₀ (lt_min hr (lt_min hp hL))
  have hδa : δ ≤ a₀ := min_le_left _ _
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδp : δ ≤ p := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδL : δ ≤ L := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hD₀C : D₀ ≤ C := le_max_left _ _
  have hRC : R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ, C, β, hδ, hD₀.trans_le hD₀C, hβ, ?_, ?_⟩
  · intro N hN
    obtain ⟨hdmono, hdcompare, hpower⟩ := hdouble N hN
    obtain ⟨hrlo, hrhi⟩ := hradius N hN
    obtain ⟨hdisp, _, hunilo, hunihi, hderiv⟩ := huni N hN
    have hs : 0 ≤ (b c N).toReal := ENNReal.toReal_nonneg
    have hsub : Specs.YeChenExp.Base.disk 0 (δ * (b c N).toReal) ⊆
        Specs.YeChenExp.Base.disk 0 (r * (b c N).toReal) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hδr hs)
    refine ⟨?_, (fun j hj z hz => hdisp j hj z (hsub hz)), ?_, ?_,
      (fun j hj => (hderiv j hj).trans hD₀C), ?_, ?_, hdmono, ?_, ?_⟩
    · intro j hj hjN
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨z, hz, rfl⟩ hw
      have hz' : ‖z‖ < δ * (Specs.YeChenExp.Exp.b c N).toReal := by
        simpa [Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_zero_right] using hz
      have hw' : ‖(Specs.YeChenExp.Exp.f c)^[j] z‖ <
          δ * (Specs.YeChenExp.Exp.b c N).toReal := by
        simpa [Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_zero_right] using hw
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hδa hs).trans
        (havoid N j hj hjN z))) (max_lt hz' hw')
    · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδr hs)).trans hunilo
    · exact hunihi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD₀C hs))
    · exact (mul_le_mul_of_nonneg_right hδL hs).trans hrlo
    · exact hrhi.trans (mul_le_mul_of_nonneg_right hRC hs)
    · exact hdcompare.trans (mul_le_mul_of_nonneg_right hBC ENNReal.toReal_nonneg)
    · exact (mul_le_mul_of_nonneg_right hδp (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hpower
  · have hcentral := centralOrbitAvoids_of_recurs c Γ hΓ hreg.2
    have hJulia : (0 : ℂ) ∈ J c := by
      change (0 : ℂ) ∈ Specs.YeChenExp.Julia.J c
      rw [hreg.1.2.1]
      exact Set.mem_univ _
    have hanti := (centralRadius_tendsto_zero hΓ hJulia hcentral).1
    intro K hK
    have hKpos : 0 < K := zero_lt_one.trans_le hK
    refine ⟨Real.sqrt (R / (δ / K)) + 1, by linarith [Real.sqrt_nonneg (R / (δ / K))], ?_⟩
    intro x q m i hadm hi hiq _ hnorm
    have hiter : (f c)^[i] (lagPoint c x q i) = lagPoint c x q 0 := by
      change (f c)^[i] ((f c)^[q - i] x) = (f c)^[q - 0] x
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hiq, Nat.sub_zero]
    have hspos : 0 < (b c i).toReal :=
      (mul_pos hp (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _)).trans_le
        (hdouble i hi).2.2
    have hlower : (δ / K) * (b c i).toReal ≤ ‖lagPoint c x q i‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos, mul_comm _ K]
      apply (mul_le_mul_of_nonneg_right hδa hspos.le).trans
      have hav : a₀ * (b c i).toReal ≤ max ‖lagPoint c x q i‖
          ‖(f c)^[i] (lagPoint c x q i)‖ := havoid i i hi le_rfl (lagPoint c x q i)
      rw [hiter] at hav
      exact hav.trans (max_le (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hK (norm_nonneg (lagPoint c x q i))) hnorm)
    have hnormpos := (mul_pos (div_pos hδ hKpos) hspos).trans_le hlower
    have hyne := norm_pos_iff.mp hnormpos
    have htop : lagHeight c Γ x q m i ≠ ⊤ :=
      fun h => hyne ((lagHeight_eq_top_iff c Γ x q m i hadm hiq).mp h)
    have hheight :=
      lagHeight_le_sqrt hΓ hadm hiq hyne (hcentral (m + i))
    have hratio : centralRadius c Γ (m + i) / ‖lagPoint c x q i‖ ≤ R / (δ / K) := by
      apply (div_le_iff₀ hnormpos).mpr
      calc
        centralRadius c Γ (m + i) ≤ centralRadius c Γ i := hanti (Nat.le_add_left i m)
        _ ≤ R * (b c i).toReal := (hradius i hi).2
        _ = (R / (δ / K)) * ((δ / K) * (b c i).toReal) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (div_pos hδ hKpos).ne']
        _ ≤ (R / (δ / K)) * ‖lagPoint c x q i‖ :=
          mul_le_mul_of_nonneg_left hlower (div_nonneg hR.le (div_pos hδ hKpos).le)
    refine ⟨hlower, ?_⟩
    change lagHeight c Γ x q m i ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (hheight.trans ((Real.sqrt_le_sqrt hratio).trans (by linarith)))

end YeChenExp

theorem _root_.«YeChenExp».«singular_orbit_scale» : _root_.«Specs».«YeChenExp».«M141».«singular_orbit_scale_type» :=
  @_root_.«YeChenExp».«singular_orbit_scale_conditional» (@_root_.«YeChenExp».«closest_return_doubling») (@_root_.«YeChenExp».«radius_compare»)
