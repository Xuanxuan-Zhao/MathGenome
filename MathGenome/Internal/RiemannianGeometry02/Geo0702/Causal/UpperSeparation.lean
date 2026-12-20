import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.UpperSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.MovingEndpoints
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.UpperLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Attainment
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open Specs.Geo0702.Causal.UpperSeparation
open P202.CompleteExponentialData (lengthDistance)
open Filter Set
open scoped Topology

open private lengthDistance_metric from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength

local notation "lorentzianLength" => Specs.Geo0702.Causal.Conventions.lorentzianLength
local notation "timeSeparation" => Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation

universe u

theorem timeSeparation_limsup_le : TimeSeparationLimsupLe.{u} := by
  classical
  intro n M _ S X hX p q pSeq qSeq hp hq
  let : ConnectedSpace M := X.connected
  let τ (i : ℕ) := timeSeparation X (pSeq i) (qSeq i)
  change limsup τ atTop ≤ timeSeparation X p q
  by_contra! hgt
  -- A finite threshold below the extended limsup survives both extractions.
  obtain ⟨r, hpr, hr⟩ := exists_between hgt
  have hr_top : r ≠ ⊤ := (hr.trans_le le_top).ne
  have hfreq : ∃ᶠ i in atTop, r < τ i := by
    by_contra h
    have hle : ∀ᶠ i in atTop, τ i ≤ r := by
      simpa only [Filter.Frequently, not_not, not_lt] using h
    exact hr.not_ge (limsup_le_of_le (by isBoundedDefault) hle)
  obtain ⟨ψ, hψ, hlarge⟩ := exists_seq_forall_of_frequently hfreq
  have hrelated (i : ℕ) : CausalReachable X (pSeq (ψ i)) (qSeq (ψ i)) := by
    by_contra hunrelated
    have hzero : τ (ψ i) = 0 :=
      timeSeparation_eq_zero_of_not_causalReachable X _ _ hunrelated
    exact (not_lt_of_ge zero_le) ((hzero ▸ hlarge i) : r < 0)
  let L (c : ℝ → M) := lorentzianLength X.metric.toPseudoMetric c 0 1
  choose cSeq hcSeq hpSeq hqSeq hlength using
    fun i => timeSeparation_attained X hX _ _ (hrelated i)
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  obtain ⟨_, _, N, dSeq, φ, d, _, _, _, hnormalized,
      ⟨_, hd, _, hlip, huniform⟩, hd₀, hd₁⟩ :=
    MovingEndpoints.compactnessWithMovingEndpoints X hX h p q (pSeq ∘ ψ) (qSeq ∘ ψ)
      (hp.comp hψ) (hq.comp hψ) (fun _ => 0) (fun _ => 1) cSeq
      (fun i => ⟨hcSeq i, hpSeq i, hqSeq i⟩)
  have huniform' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (dSeq (φ j) t) (d t) < ε := by
    obtain ⟨metric, _, hdist⟩ := lengthDistance_metric h
    intro ε hε
    filter_upwards [huniform ε hε] with j hj t ht
    rw [← hdist, @dist_comm _ metric.toPseudoMetricSpace, hdist]
    exact hj t ht
  have hupper := UpperLength.upper_semicontinuity X h (fun j => dSeq (φ j)) d
    (fun j => (hnormalized (φ j)).1.1) hd huniform' hlip
  have hr_length (j : ℕ) : r.toReal ≤ L (dSeq (φ j)) := by
    have hj : r < ENNReal.ofReal (L (dSeq (φ j))) := by
      change r < ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric (dSeq (φ j)) 0 1)
      rw [(hnormalized (φ j)).2.2.2.1, hlength (N + φ j)]
      exact hlarge (N + φ j)
    rw [← ENNReal.ofReal_toReal hr_top] at hj
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hj).1.le
  have hr_limit : (r.toReal : EReal) ≤ (L d : EReal) :=
    (le_limsup_of_frequently_le <| Frequently.of_forall fun j =>
      EReal.coe_le_coe_iff.mpr (hr_length j)).trans hupper
  have hd_le : ENNReal.ofReal (L d) ≤ timeSeparation X p q := by
    apply le_sSup
    exact ⟨0, 1, d, hd, hd₀, hd₁, rfl⟩
  have hr_le := ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hr_limit)
  rw [ENNReal.ofReal_toReal hr_top] at hr_le
  exact hpr.not_ge (hr_le.trans hd_le)

theorem timeSeparation_upperSemicontinuous : TimeSeparationUpperSemicontinuous.{u} := by
  intro n M _ S X hX
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  intro pq a ha
  by_contra h
  have hfreq : ∃ᶠ z : M × M in 𝓝 pq, a ≤ (timeSeparation X z.1 z.2).toReal := by
    simpa only [Filter.Frequently, not_le] using h
  obtain ⟨z, hz, hzlarge⟩ := exists_seq_forall_of_frequently hfreq
  have hlim := timeSeparation_limsup_le X hX pq.1 pq.2
    (fun i => (z i).1) (fun i => (z i).2)
    (continuous_fst.continuousAt.tendsto.comp hz)
    (continuous_snd.continuousAt.tendsto.comp hz)
  have hfinite (s t : M) : timeSeparation X s t ≠ ⊤ :=
    (timeSeparation_lt_top X hX s t).ne
  have hale : ENNReal.ofReal a ≤ timeSeparation X pq.1 pq.2 := by
    refine (le_limsup_of_frequently_le (Frequently.of_forall fun i => ?_)).trans hlim
    simpa only [ENNReal.ofReal_toReal (hfinite (z i).1 (z i).2)] using
      ENNReal.ofReal_le_ofReal (hzlarge i)
  exact ((ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt ENNReal.toReal_nonneg ha)).mpr ha).not_ge
      (by simpa only [ENNReal.ofReal_toReal (hfinite pq.1 pq.2)] using hale)

end Geo0702.Causal
