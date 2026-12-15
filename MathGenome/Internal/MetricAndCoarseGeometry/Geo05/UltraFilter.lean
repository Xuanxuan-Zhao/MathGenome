import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter

open Filter Set
open scoped Topology BigOperators

namespace Geo05

namespace UltraFilter

abbrev FreeUltrafilter := Geo05.FreeUltrafilter

abbrev BoundedRealSequence := Geo05.BoundedRealSequence

noncomputable abbrev realUltraLimit := Geo05.realUltraLimit

end UltraFilter

variable {X : Type*} {ι : Type*}

theorem freeUltrafilterIffNoFiniteMem (ω : Ultrafilter ℕ) :
    FreeUltrafilter ω ↔ ∀ s : Set ℕ, s.Finite → s ∉ ω := by
  constructor
  · intro hω s hs hmem
    exact (Ultrafilter.compl_mem_iff_notMem.1 (hω hs.compl_mem_cofinite)) hmem
  · intro h s hs
    have hfinite : sᶜ.Finite := hs
    simpa only [compl_compl, Ultrafilter.mem_coe] using
      (Ultrafilter.compl_mem_iff_notMem.2 (h sᶜ hfinite) : sᶜᶜ ∈ ω)

theorem existsFreeUltrafilter : ∃ ω : Ultrafilter ℕ, FreeUltrafilter ω :=
  ⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩

theorem existsUniqueUltraLimitOfIsCompact [TopologicalSpace X] [T2Space X]
    (ω : Ultrafilter ℕ) (u : ℕ → X) {K : Set X} (hK : IsCompact K)
    (hu : ∀ᶠ n in ω.toFilter, u n ∈ K) :
    ∃! x, x ∈ K ∧ Tendsto u ω.toFilter (𝓝 x) := by
  have hmem : K ∈ ω.map u := Ultrafilter.mem_map.2 hu
  obtain ⟨x, hx, hlim⟩ := (isCompact_iff_ultrafilter_le_nhds'.1 hK) (ω.map u) hmem
  have hxlim : Tendsto u ω.toFilter (𝓝 x) := hlim
  exact ⟨x, ⟨hx, hxlim⟩, fun _ hy => tendsto_nhds_unique hy.2 hxlim⟩

theorem existsUniqueUltraLimitOfBounded [MetricSpace X] [ProperSpace X]
    (ω : Ultrafilter ℕ) (u : ℕ → X) (o : X) (R : ℝ)
    (hu : ∀ n, dist (u n) o ≤ R) :
    ∃! x, x ∈ Metric.closedBall o R ∧ Tendsto u ω.toFilter (𝓝 x) :=
  existsUniqueUltraLimitOfIsCompact ω u (isCompact_closedBall o R)
    (Eventually.of_forall hu)

theorem tendstoRealUltraLimit (ω : Ultrafilter ℕ) {u : ℕ → ℝ}
    (hu : BoundedRealSequence u) : Tendsto u ω.toFilter (𝓝 (realUltraLimit ω u)) := by
  obtain ⟨B, hB⟩ := hu
  have hmem : ∀ᶠ n in ω.toFilter, u n ∈ Icc (-B) B :=
    Eventually.of_forall fun n => abs_le.mp (hB n)
  obtain ⟨x, hx, _⟩ := existsUniqueUltraLimitOfIsCompact ω u isCompact_Icc hmem
  exact tendsto_nhds_limUnder ⟨x, hx.2⟩

theorem realUltraLimitEqOfTendsto (ω : Ultrafilter ℕ) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u ω.toFilter (𝓝 a)) : realUltraLimit ω u = a :=
  hu.limUnder_eq

theorem realUltraLimitLe (ω : Ultrafilter ℕ) {u v : ℕ → ℝ}
    (hu : BoundedRealSequence u) (hv : BoundedRealSequence v)
    (hle : ∀ᶠ n in ω.toFilter, u n ≤ v n) : realUltraLimit ω u ≤ realUltraLimit ω v :=
  le_of_tendsto_of_tendsto (tendstoRealUltraLimit ω hu) (tendstoRealUltraLimit ω hv) hle

theorem realUltraLimitEqOfTendstoAtTop {ω : Ultrafilter ℕ} (hω : FreeUltrafilter ω)
    {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) : realUltraLimit ω u = a :=
  realUltraLimitEqOfTendsto ω (hu.mono_left (hω.trans_eq Nat.cofinite_eq_atTop))

theorem tendstoContinuousAtRealUltraLimits {Y : Type*} [TopologicalSpace Y]
    (ω : Ultrafilter ℕ) (u : ι → ℕ → ℝ) (g : (ι → ℝ) → Y)
    (hu : ∀ j, BoundedRealSequence (u j))
    (hg : ContinuousAt g (fun j => realUltraLimit ω (u j))) :
    Tendsto (fun n => g (fun j => u j n)) ω.toFilter
      (𝓝 (g (fun j => realUltraLimit ω (u j)))) :=
  hg.tendsto.comp (tendsto_pi_nhds.2 fun j => tendstoRealUltraLimit ω (hu j))

theorem realUltraLimitContinuousAt (ω : Ultrafilter ℕ) (u : ι → ℕ → ℝ)
    (g : (ι → ℝ) → ℝ) (hu : ∀ j, BoundedRealSequence (u j))
    (hg : ContinuousAt g (fun j => realUltraLimit ω (u j))) :
    realUltraLimit ω (fun n => g (fun j => u j n)) =
      g (fun j => realUltraLimit ω (u j)) :=
  realUltraLimitEqOfTendsto ω (tendstoContinuousAtRealUltraLimits ω u g hu hg)

theorem realUltraLimitSum (ω : Ultrafilter ℕ) (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ j ∈ s, BoundedRealSequence (u j)) :
    realUltraLimit ω (fun n => ∑ j ∈ s, u j n) = ∑ j ∈ s, realUltraLimit ω (u j) :=
  realUltraLimitEqOfTendsto ω (tendsto_finsetSum s fun j hj => tendstoRealUltraLimit ω (hu j hj))

theorem realUltraLimitMax (ω : Ultrafilter ℕ) {u v : ℕ → ℝ}
    (hu : BoundedRealSequence u) (hv : BoundedRealSequence v) :
    realUltraLimit ω (fun n => max (u n) (v n)) = max (realUltraLimit ω u) (realUltraLimit ω v) :=
  realUltraLimitEqOfTendsto ω ((tendstoRealUltraLimit ω hu).max (tendstoRealUltraLimit ω hv))

theorem realUltraLimitSqrt (ω : Ultrafilter ℕ) {u : ℕ → ℝ}
    (hu : BoundedRealSequence u) :
    realUltraLimit ω (fun n => Real.sqrt (u n)) = Real.sqrt (realUltraLimit ω u) :=
  realUltraLimitEqOfTendsto ω (Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendstoRealUltraLimit ω hu))

end Geo05
