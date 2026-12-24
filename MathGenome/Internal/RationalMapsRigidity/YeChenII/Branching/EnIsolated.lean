import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.EnIsolated
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Isolate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedShrink
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedMin
import Batteries.Tactic.OpenPrivate

open Filter Set Metric Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open IsolationSpec LimitSpec
open private diameter_bound isolated_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedShrink

private theorem uniform_spherical_continuity {g : S → S} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ ⦃x y : S⦄, sphericalDist x y < r →
      sphericalDist (g x) (g y) < ε := by
  obtain ⟨m, hm, hd, hc⟩ := sphericalMetric
  have hg' : @Continuous S S m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace g := by
    rw [hm]
    exact hg
  have huc := @CompactSpace.uniformContinuous_of_continuous S S
    m.toUniformSpace m.toUniformSpace hc g hg'
  obtain ⟨r, hr, hu⟩ := (@Metric.uniformContinuous_iff S S
    m.toPseudoMetricSpace m.toPseudoMetricSpace g).mp huc ε hε
  refine ⟨r, hr, fun x y hxy => ?_⟩
  change DiskSpec.sphericalDist x y < r at hxy
  change DiskSpec.sphericalDist (g x) (g y) < ε
  rw [← hd] at hxy ⊢
  exact hu hxy

/-- Bounded return times give uniform shrinkage of the strict prefixes by
uniform continuity of the finitely many fixed sphere iterates. -/
private theorem bounded_prefixes_shrink {d : ℕ} (f : Rat d) (h : ℕ → ℕ)
    {c : ℕ → SphereCoordinate} {u : ℕ → UnitPhase} {y : ℕ → S} {s : ℕ → ℝ}
    {b : ℝ} (hb : 0 < b) (hs : Tendsto s ordinaryFilter (𝓝 0))
    (hcharts : ∀ᶠ n in ordinaryFilter, y n ∈ (sphereCoordinate (c n)).source ∧ 0 < s n)
    {k : ℕ} (hk : ∀ n, h n < k) :
    PrefixDiametersShrink ordinaryFilter (fun _ => f.val) h
      (fun n => A (c n) (u n) (y n) (s n)) (disk 0 b) := by
  intro ε hε
  let t := ε / 3
  have ht : 0 < t := by dsimp [t]; positivity
  let P := fun n => A (c n) (u n) (y n) (s n)
  have hi (i : ℕ) : ∀ᶠ n in ordinaryFilter,
      sphericalDiam (physicalPrefix f.val (P n) i '' disk 0 b) < ε := by
    have hc : Continuous (f.val^[i]) := (continuousOn_univ.mp
      (D12Complex.sphereHolomorphicOn_continuousOn univ _ (rat_holomorphic f))).iterate i
    obtain ⟨r, hr, huc⟩ := uniform_spherical_continuity hc ht
    filter_upwards [hcharts, hs.eventually_lt_const (div_pos hr hb)] with n hn hl
    have hm : physicalPrefix f.val (P n) i '' disk 0 b ⊆
        sphericalDisk (f.val^[i] (y n)) t := by
      rintro _ ⟨z, hz, rfl⟩
      change sphericalDist (f.val^[i] (y n)) (f.val^[i] (P n z)) < t
      apply huc
      change DiskSpec.sphericalDist (y n) (DiskSpec.A (c n) (u n) (y n) (s n) z) < r
      rw [physicalChart_dist (c n) (u n) (y n) hn.1 (s n) hn.2 z]
      apply (Real.arctan_le_self (mul_nonneg hn.2.le (norm_nonneg z))).trans_lt
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hn.2).trans
        ((lt_div_iff₀ hb).mp hl)
    exact (diameter_bound ht.le hm).trans_lt (by dsimp [t]; linarith)
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun i _ => hi i)] with n hn i hi'
  exact hn i (Finset.mem_range.mpr (hi'.trans (hk n)))

private theorem locallyUniform_pullback {j : ℕ → ℕ}
    (hj : Tendsto j ordinaryFilter ordinaryFilter) {D : ℕ → Set ℂ}
    {M : ℕ → ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn ordinaryFilter dist D M U id) :
    TendstoLocallyUniformlyOn ordinaryFilter dist (fun n => D (j n)) (fun n => M (j n)) U id :=
  ⟨fun K hK hKU => hj.eventually (h.1 K hK hKU),
    fun K hK hKU ε hε => hj.eventually (h.2 K hK hKU ε hε)⟩

private theorem eventually_of_return_times (h : ℕ → ℕ) {p : ℕ → Prop}
    (hsub : ∀ j : ℕ → ℕ, StrictMono j →
      ((∃ k, ∀ n, (h ∘ j) n < k) ∨ Tendsto (h ∘ j) atTop atTop) →
      ∀ᶠ n in atTop, p (j n)) :
    ∀ᶠ n in atTop, p n := by
  by_contra hnot
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop (show ∃ᶠ n in atTop, ¬p n from
    by simpa only [Filter.Frequently, not_not] using hnot)
  by_cases ht : Tendsto (h ∘ j) atTop atTop
  · obtain ⟨n, hn⟩ := (hsub j hj (Or.inr ht)).exists
    exact hbad n hn
  · simp only [Filter.tendsto_atTop, not_forall] at ht
    obtain ⟨k, hk⟩ := ht
    obtain ⟨i, hi, hsmall⟩ := extraction_of_frequently_atTop
      (show ∃ᶠ n in atTop, (h ∘ j) n < k from by
        simpa only [Filter.Frequently, not_lt] using hk)
    obtain ⟨n, hn⟩ := (hsub (j ∘ i) (hj.comp hi) (Or.inl ⟨k, hsmall⟩)).exists
    exact hbad (i n) hn

private theorem normalize_fixed_return {d : ℕ} (f : Rat d) (h : ℕ → ℕ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ)
    (R δ : ℝ) (H : FixedIsolatedReturn f h c u y s R δ)
    (ht : (∃ k, ∀ n, h n < k) ∨ Tendsto h ordinaryFilter atTop) :
    ∃ b, FixedNormalizedReturn f h c u y s R b := by
  rcases ht with ⟨k, hk⟩ | ht
  · obtain ⟨hd, hR, hδ, hs, hdata, hlim⟩ := H
    let b := min R δ / 2
    have hb : 0 < b := half_pos (lt_min hR hδ)
    have hbR : b < R := by dsimp [b]; linarith [min_le_left R δ]
    have hbδ : b ≤ δ := by dsimp [b]; linarith [min_le_right R δ]
    refine ⟨b, hd, hs, ⟨hb, hbR, ?_, hlim⟩, bounded_prefixes_shrink f h hb hs ?_ hk⟩
    · filter_upwards [hdata] with n ⟨hy, hp, hret, hiso⟩
      exact ⟨hy, hp, hret, isolated_mono hiso (image_mono (ball_subset_ball hbδ))⟩
    · exact hdata.mono fun _ hn => ⟨hn.1, hn.2.1⟩
  · obtain ⟨b, _, hb⟩ := IsolatedShrink.fixedShrink f h c u y s R δ H ht
    exact ⟨b, hb⟩

theorem enIsolated : EnIsolatedSpec.enIsolated_type := by
  intro d f h c u y s R δ H
  let P := fun n => A (c n) (u n) (y n) (s n)
  have hsub (j : ℕ → ℕ) (hj : StrictMono j)
      (ht : (∃ k, ∀ n, (h ∘ j) n < k) ∨ Tendsto (h ∘ j) atTop atTop) :
      ChartIdentityLimit ordinaryFilter (fun _ => f.val) (h ∘ j) (P ∘ j)
        (fun _ => univ) univ := by
    obtain ⟨hd, hR, hδ, hs, hdata, hlim⟩ := H
    have hj' : Tendsto j ordinaryFilter ordinaryFilter := hj.tendsto_atTop
    have Hj : FixedIsolatedReturn f (h ∘ j) (c ∘ j) (u ∘ j) (y ∘ j) (s ∘ j) R δ :=
      ⟨hd, hR, hδ, hs.comp hj', hj'.eventually hdata, locallyUniform_pullback hj' hlim⟩
    obtain ⟨b, hb⟩ := normalize_fixed_return f (h ∘ j) (c ∘ j) (u ∘ j)
      (y ∘ j) (s ∘ j) R δ Hj ht
    obtain ⟨t, c', u', y', s', R', δ', _, hmin, _, htransfer⟩ :=
      isolatedMinFixed f (h ∘ j) (c ∘ j) (u ∘ j) (y ∘ j) (s ∘ j) R b hb
    exact htransfer (isolateFixed f (h ∘ j) c' u' y' s' R' δ' hmin)
  refine ⟨fun K hK hKU => ?_, fun K hK hKU ε hε => ?_⟩
  · exact eventually_of_return_times h (fun j hj ht => (hsub j hj ht).1 K hK hKU)
  · exact eventually_of_return_times h (fun j hj ht => (hsub j hj ht).2 K hK hKU ε hε)

end YeChenII
