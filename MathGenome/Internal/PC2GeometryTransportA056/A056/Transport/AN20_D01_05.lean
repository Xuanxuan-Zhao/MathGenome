import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalMap
import Mathlib.Analysis.Calculus.Deriv.Inverse

open MeasureTheory Set Filter
open scoped NNReal Topology
namespace A056.OT.IntervalMap
variable {μ ν : ProbabilityMeasure ℝ} {f g T : ℝ → ℝ} {a b c d m M n N : ℝ}

private lemma fullBounds (h : Density μ f a b m M) (hf : ContinuousOn f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : m ≤ f x ∧ f x ≤ M := by
  have hc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo h.1.ne]
  have he : (fun y => max m (f y)) =ᵐ[volume.restrict (Icc a b)] f :=
    h.2.2.2.1.mono fun _ hy => max_eq_right hy.1
  have he' : (fun y => min M (f y)) =ᵐ[volume.restrict (Icc a b)] f :=
    h.2.2.2.1.mono fun _ hy => min_eq_right hy.2
  exact ⟨max_eq_right_iff.mp (Measure.eqOn_of_ae_eq he (continuousOn_const.sup hf) hf hc hx),
    min_eq_right_iff.mp (Measure.eqOn_of_ae_eq he' (continuousOn_const.inf hf) hf hc hx)⟩

private lemma cdfDeriv (h : Density μ f a b m M) (hf : ContinuousOn f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (cumulative μ) (f x) (Icc a b) x := by
  have he : EqOn (cumulative μ) (fun y => ∫ z in a..y, f z) (Icc a b) := by
    intro y hy
    change cumulative μ y = ∫ z in a..y, f z
    rw [← sub_zero (cumulative μ y), ← h.ends.1, diffCDF μ hy.1,
      h.2.2.2.2 _ measurableSet_Ioc, inter_eq_self_of_subset_left
        (show Ioc a y ⊆ Icc a b from fun _ hz => ⟨hz.1.le, hz.2.trans hy.2⟩),
      intervalIntegral.integral_of_le hy.1]
  have hi : IntervalIntegrable f volume a x :=
    (hf.mono (show Icc a x ⊆ Icc a b from Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  let _ : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) hi
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)).congr he (he hx)

private lemma ratioDeriv (h : Density μ f a b m M) (k : Density ν g c d n N)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d))
    (ht : Continuous T) (hm : MapsTo T (Icc a b) (Icc c d))
    (he : ∀ x, cumulative ν (T x) = cumulative μ x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt T (f x / g (T x)) (Icc a b) x := by
  have hn := (k.2.1.trans_le (fullBounds k hg (hm hx)).1).ne'
  have ht' : Tendsto T (𝓝[Icc a b] x) (𝓝[Icc c d] (T x)) :=
    (ht.continuousWithinAt).tendsto_nhdsWithin hm
  convert (cdfDeriv k hg (hm hx)).hasFDerivWithinAt.of_comp_of_leftInverse ht'
    (cdfDeriv h hf hx).hasFDerivWithinAt (Eventually.of_forall he)
    (f'symm := .toSpanSingleton ℝ (g (T x))⁻¹) (fun _ => by simp [hn]) hx
    |>.hasDerivWithinAt using 1
  simp [div_eq_mul_inv]

private lemma quotientBound {p q r s U V : ℝ}
    (hq : 0 ≤ q) (hqM : q ≤ M) (hn : 0 < n) (hr : n ≤ r) (hs : n ≤ s)
    (hsN : s ≤ N) (hpq : |p - q| ≤ U) (hrs : |r - s| ≤ V) :
    |p / r - q / s| ≤ (U * N + M * V) / (n * n) := by
  have hr' := hn.trans_le hr
  have hs' := hn.trans_le hs
  rw [div_sub_div _ _ hr'.ne' hs'.ne', abs_div, abs_of_pos (mul_pos hr' hs')]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hn hn)
    (mul_le_mul hr hs hn.le hr'.le)).trans (div_le_div_of_nonneg_right ?_ (mul_pos hn hn).le)
  rw [show p * s - r * q = (p - q) * s - q * (r - s) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hs', abs_of_nonneg hq]
  exact add_le_add (mul_le_mul hpq hsN hs'.le ((abs_nonneg _).trans hpq))
    (mul_le_mul hqM hrs (abs_nonneg _) (hq.trans hqM))

theorem intervalRegularity : Spec.intervalRegularity := by
  intro μ ν f g a b c d m M n N h k
  obtain ⟨_, _, T, u, he, hb, hm, hl, hr, hLip, ht, _, hu, hd, ho⟩ := transport h k
  have he' := fun x => (he x).2
  refine ⟨T, u, he', hb, hm, hl, hr, hLip, hu, hd, ho, ?_⟩
  intro β A B hβ _ hf hg
  have cf := hf.continuousOn hβ
  have cg := hg.continuousOn hβ
  have hD := fun x (hx : x ∈ Icc a b) => ratioDeriv h k cf cg ht hb.mapsTo he' hx
  refine ⟨hD, fun x hx => (hD x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2), ?_⟩
  have hn := k.2.1
  have hM := h.upperPos
  have hN := k.upperPos
  refine ⟨(A * N + M * (B * (M / n) ^ (β : ℝ))) / (n * n), by positivity, ?_⟩
  intro x hx y hy
  have hfy := fullBounds h cf hy
  have hgx := fullBounds k cg (hb.mapsTo hx)
  have hgy := fullBounds k cg (hb.mapsTo hy)
  have hfxy := hf.dist_le hx hy
  have hgxy := hg.dist_le_of_le (hb.mapsTo hx) (hb.mapsTo hy)
    (show dist (T x) (T y) ≤ M / n * |x - y| by rw [Real.dist_eq]; exact (hLip y hy x hx).2)
  rw [Real.dist_eq, Real.dist_eq] at hfxy
  rw [Real.dist_eq, Real.mul_rpow (div_pos hM hn).le (abs_nonneg _)] at hgxy
  refine (quotientBound (h.2.1.le.trans hfy.1) hfy.2 hn hgx.1 hgy.1 hgy.2 hfxy hgxy).trans_eq ?_
  ring

end A056.OT.IntervalMap
