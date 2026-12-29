import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCurveCompactness
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open Filter Set Topology
namespace A056.Transport

/-- Extract a locally uniform limit without imposing continuity on the approximants. -/
theorem curveCompactness.{u} :
  ∀ {Z : Type u} [MetricSpace Z] (τ : ℕ → ℝ) (f : ℕ → ℝ → Z),
    (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) →
    (∀ T : ℝ, 0 < T → ∃ K : Set Z, IsCompact K ∧
      ∀ j, ∀ t ∈ Icc 0 T, f j t ∈ K) →
    (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      dist (f j t) (f j s) ≤ C * Real.sqrt (|t - s| + 2 * τ j)) →
    ∃ (φ : ℕ → ℕ) (g : ℝ → Z), StrictMono φ ∧ ContinuousOn g (Ici 0) ∧
      ∀ T : ℝ, TendstoUniformlyOn (f ∘ φ) g atTop (Icc 0 T) := by
  intro Z _ τ f _ hτ hK hmod
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L : Filter ℕ := U
  have hL : L ≤ atTop := Ultrafilter.of_le _
  have : L.NeBot := U.neBot
  have ht := hτ.mono_left hL
  have hp : ∀ x : ℝ, ∃ z : Z, 0 ≤ x → Tendsto (fun j => f j x) L (𝓝 z) := by
    intro x
    by_cases hx : 0 ≤ x
    · obtain ⟨K, hk, hf⟩ := hK (x+1) (by positivity)
      obtain ⟨z, _, hz⟩ := hk.ultrafilter_le_nhds' (U.map fun j => f j x)
        (Ultrafilter.mem_map.mpr (show ∀ᶠ j in L, f j x ∈ K from
          Eventually.of_forall fun j => hf j x ⟨hx, le_add_of_nonneg_right zero_le_one⟩))
      exact ⟨z, fun _ => hz⟩
    exact ⟨f 0 x, fun h => (hx h).elim⟩
  choose g hg using hp
  have hc : ContinuousOn g (Ici 0) := by
    intro x hx
    change 0 ≤ x at hx
    obtain ⟨C, hC⟩ := hmod (x+1) (by positivity)
    have hle : ∀ᶠ y in 𝓝[Ici 0] x, dist (g y) (g x) ≤ C * Real.sqrt |y-x| := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (lt_add_one x))] with y hy hy'
      have hb := ((tendsto_const_nhds (x := |y-x|)).add (ht.const_mul 2)).sqrt.const_mul C
      simp only [mul_zero, add_zero] at hb
      exact le_of_tendsto_of_tendsto ((hg y hy).dist (hg x hx)) hb
        (Eventually.of_forall fun j => hC j y ⟨hy, le_of_lt hy'⟩ x ⟨hx, (lt_add_one x).le⟩)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hle ?_
    have hi : Tendsto (fun y : ℝ => y) (𝓝[Ici 0] x) (𝓝 x) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hi.sub_const x).abs.sqrt.const_mul C)
  -- Joint convergence as the index tends along L and the time tends to x.
  have hu : ∀ T : ℝ, 0 < T → TendstoUniformlyOn f g L (Icc 0 T) := by
    intro T hT
    obtain ⟨C, hC⟩ := hmod T hT
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    let p := L ×ˢ 𝓝[Icc 0 T] x
    have hs : Tendsto Prod.snd p (𝓝[Icc 0 T] x) := tendsto_snd
    have hy := hs.mono_right nhdsWithin_le_nhds
    have hgc : Tendsto (fun a : ℕ × ℝ => g a.2) p (𝓝 (g x)) :=
      ((hc.mono (Icc_subset_Ici_self)) x hx).tendsto.comp hs
    refine Tendsto.mono_right (hgc.prodMk_nhds ?_) (nhds_le_uniformity _)
    have hfst : Tendsto Prod.fst p L := tendsto_fst
    apply ((hg x hx.1).comp hfst).congr_dist
    have hb := (((tendsto_const_nhds (x := x)).sub hy).abs.add
      ((ht.comp hfst).const_mul 2)).sqrt.const_mul C
    simp only [sub_self, abs_zero, mul_zero, add_zero, Real.sqrt_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [hs.eventually self_mem_nhdsWithin] with a ha
    exact hC a.1 x hx a.2 ha
  -- Diagonal choice with growing time windows and vanishing tolerances.
  obtain ⟨ε, _, hpos, hzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hfreq : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ x ∈ Icc (0 : ℝ) (n+1),
      dist (g x) (f j x) < ε n := fun n =>
    (Metric.tendstoUniformlyOn_iff.mp (hu (n+1) (by positivity)) _ (hpos n)).frequently.filter_mono hL
  obtain ⟨φ, hφ, hclose⟩ := extraction_forall_of_frequently hfreq
  refine ⟨φ, g, hφ, hc, fun T => Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt T
  filter_upwards [hzero.eventually (gt_mem_nhds hδ),
    eventually_ge_atTop N] with n hn hnN
  have hT : T ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hnN)
  intro x hx
  exact (hclose n x ⟨hx.1, hx.2.trans (hT.trans (lt_add_one _).le)⟩).trans hn

end A056.Transport
