import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StrictOrder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.StrictOrder

theorem rightStart : StrictOrderTypes.rightStart := by
  intro U f I J u v s _ hu hv hs he hr
  unfold barrierResidual at hr
  rw [he, sub_lt_sub_iff_right] at hr
  have hd := ((hv.2.2 s hs.2).hasDerivWithinAt.mono
    (inter_subset_right (s := I) (t := J))).sub
    ((hu.2.2 s hs.1).hasDerivWithinAt.mono inter_subset_left)
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually
    (lt_mem_nhds (sub_pos.mpr hr))
  have hsub : (I ∩ J) ∩ Ioi s ⊆ (I ∩ J) \ {s} :=
    fun _ h => ⟨h.1, ne_of_gt h.2⟩
  filter_upwards [ht.filter_mono (nhdsWithin_mono s hsub), self_mem_nhdsWithin] with t ht h
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, he, sub_self, sub_zero] at ht
  exact sub_pos.mp ((div_pos_iff.mp ht).resolve_right
    (fun hn => (sub_pos.mpr (show s < t from h.2)).not_gt hn.2)).1

theorem leftStart : StrictOrderTypes.leftStart := by
  intro U f I J u v s _ hu hv hs he hr
  unfold barrierResidual at hr
  change derivWithin v J s - f s (v s) < derivWithin u I s - f s (u s) at hr
  rw [he, sub_lt_sub_iff_right] at hr
  have hd := ((hu.2.2 s hs.1).hasDerivWithinAt.mono
    (inter_subset_left (s := I) (t := J))).sub
    ((hv.2.2 s hs.2).hasDerivWithinAt.mono inter_subset_right)
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually
    (lt_mem_nhds (sub_pos.mpr hr))
  have hsub : (I ∩ J) ∩ Iio s ⊆ (I ∩ J) \ {s} :=
    fun _ h => ⟨h.1, ne_of_lt h.2⟩
  filter_upwards [ht.filter_mono (nhdsWithin_mono s hsub), self_mem_nhdsWithin] with t ht h
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, he, sub_self, sub_zero] at ht
  exact sub_neg.mp ((div_pos_iff.mp ht).resolve_left
    (fun hn => (sub_neg.mpr (show t < s from h.2)).not_gt hn.2)).1

private theorem badNearby {U : Set (ℝ × ℝ)} {I J S : Set ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu : BarrierCurve U I u) (hv : BarrierCurve U J v) (hx : x ∈ I ∩ J)
    (hle : v x ≤ u x)
    (he : v x = u x → ∀ᶠ y in 𝓝[(J ∩ I) ∩ S] x, v y < u y) :
    ∀ᶠ y in 𝓝[(J ∩ I) ∩ S] x, v y < u y := by
  rcases hle.eq_or_lt with h | h
  · exact he h
  exact ((hv.2.2.continuousOn x hx.2).mono (inter_subset_left.trans inter_subset_left)).tendsto.eventually_lt
    ((hu.2.2.continuousOn x hx.1).mono (inter_subset_left.trans inter_subset_right)).tendsto h

theorem right : StrictOrderTypes.right := by
  intro U f I J u v s hf hu hv hstart hr t ht hst
  by_contra! hbad
  obtain ⟨a, ⟨ha, hag⟩, has, hat⟩ :=
    (hstart.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hst))).exists
  have hi := hu.1.1.out ha.1 ht.1
  have hj := hv.1.1.out ha.2 ht.2
  have hc : IsCompact {x ∈ Icc a t | v x ≤ u x} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (hv.2.2.continuousOn.mono hj)
        (hu.2.2.continuousOn.mono hi)) (fun _ h => h.1)
  obtain ⟨x, ⟨hx, hle⟩, hmin⟩ := hc.exists_isLeast ⟨t, ⟨hat, le_rfl⟩, hbad⟩
  have hax : a < x := hx.1.lt_of_ne (by rintro rfl; exact hag.not_ge hle)
  have hx' : x ∈ I ∩ J := ⟨hi hx, hj hx⟩
  have hn := badNearby (S := Iio x) hu hv hx' hle fun he =>
    leftStart hf hv hu ⟨hx'.2, hx'.1⟩ he (hr x hx' (has.trans hax))
  have hm : (J ∩ I) ∩ Iio x ∈ 𝓝[<] x := by
    filter_upwards [Ico_mem_nhdsLT hax] with y hy
    have hy' : y ∈ Icc a t := ⟨hy.1, hy.2.le.trans hx.2⟩
    exact ⟨⟨hj hy', hi hy'⟩, hy.2⟩
  obtain ⟨y, hy, hay, hyx⟩ := ((hn.filter_mono (nhdsWithin_le_of_mem hm)).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT hax))).exists
  exact hyx.not_ge (hmin (show y ∈ {z ∈ Icc a t | v z ≤ u z} from
    ⟨⟨hay, hyx.le.trans hx.2⟩, hy.le⟩))

theorem left : StrictOrderTypes.left := by
  intro U f I J u v s hf hu hv hstart hr t ht hts
  by_contra! hbad
  obtain ⟨a, ⟨ha, hag⟩, hta, has⟩ :=
    (hstart.and (eventually_mem_set.mpr (Ico_mem_nhdsLT hts))).exists
  have hi := hu.1.1.out ht.1 ha.1
  have hj := hv.1.1.out ht.2 ha.2
  have hc : IsCompact {x ∈ Icc t a | v x ≤ u x} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (hv.2.2.continuousOn.mono hj)
        (hu.2.2.continuousOn.mono hi)) (fun _ h => h.1)
  obtain ⟨x, ⟨hx, hle⟩, hmax⟩ := hc.exists_isGreatest ⟨t, ⟨le_rfl, hta⟩, hbad⟩
  have hxa : x < a := hx.2.lt_of_ne (by rintro rfl; exact hag.not_ge hle)
  have hx' : x ∈ I ∩ J := ⟨hi hx, hj hx⟩
  have hn := badNearby (S := Ioi x) hu hv hx' hle fun he =>
    rightStart hf hv hu ⟨hx'.2, hx'.1⟩ he (hr x hx' (hxa.trans has))
  have hm : (J ∩ I) ∩ Ioi x ∈ 𝓝[>] x := by
    filter_upwards [Ioc_mem_nhdsGT hxa] with y hy
    have hy' : y ∈ Icc t a := ⟨hx.1.trans hy.1.le, hy.2⟩
    exact ⟨⟨hj hy', hi hy'⟩, hy.1⟩
  obtain ⟨y, hy, hxy, hya⟩ := ((hn.filter_mono (nhdsWithin_le_of_mem hm)).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hxa))).exists
  exact hxy.not_ge (hmax (show y ∈ {z ∈ Icc t a | v z ≤ u z} from
    ⟨⟨hx.1.trans hxy.le, hya⟩, hy.le⟩))

variable {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} {s : ℝ}

theorem rightOfEq (hf : ContinuousOn (Function.uncurry f) U)
    (hu : BarrierCurve U I u) (hv : BarrierCurve U J v)
    (hs : s ∈ I ∩ J) (he : u s = v s)
    (hr : ∀ t ∈ I ∩ J, s ≤ t → barrierResidual f I u t < barrierResidual f J v t) :
    ∀ t ∈ I ∩ J, s < t → u t < v t := by
  intro t ht hst
  have hm : (I ∩ J) ∩ Ioi s ∈ 𝓝[>] s := by
    filter_upwards [Ioc_mem_nhdsGT hst] with y hy
    have h : y ∈ Icc s t := ⟨hy.1.le, hy.2⟩
    exact ⟨⟨hu.1.1.out hs.1 ht.1 h, hv.1.1.out hs.2 ht.2 h⟩, hy.1⟩
  have hn := rightStart hf hu hv hs he (hr s hs le_rfl)
  refine right (s := s) hf hu hv ?_ (fun x hx h => hr x hx h.le) t ht hst
  filter_upwards [hm, hn.filter_mono (nhdsWithin_le_of_mem hm)] with y hy h
  exact ⟨hy.1, h⟩

theorem leftOfEq (hf : ContinuousOn (Function.uncurry f) U)
    (hu : BarrierCurve U I u) (hv : BarrierCurve U J v)
    (hs : s ∈ I ∩ J) (he : u s = v s)
    (hr : ∀ t ∈ I ∩ J, t ≤ s → barrierResidual f I u t > barrierResidual f J v t) :
    ∀ t ∈ I ∩ J, t < s → u t < v t := by
  intro t ht hts
  have hm : (I ∩ J) ∩ Iio s ∈ 𝓝[<] s := by
    filter_upwards [Ico_mem_nhdsLT hts] with y hy
    have h : y ∈ Icc t s := ⟨hy.1, hy.2.le⟩
    exact ⟨⟨hu.1.1.out ht.1 hs.1 h, hv.1.1.out ht.2 hs.2 h⟩, hy.2⟩
  have hn := leftStart hf hu hv hs he (hr s hs le_rfl)
  refine left (s := s) hf hu hv ?_ (fun x hx h => hr x hx h.le) t ht hts
  filter_upwards [hm, hn.filter_mono (nhdsWithin_le_of_mem hm)] with y hy h
  exact ⟨hy.1, h⟩

end FourVolumes.EQ02.StrictOrder
