import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Attainment
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.FiniteSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CompactCurves
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.UpperLength
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IsLUB

set_option autoImplicit false

namespace Geo0702.Causal

open P202.CompleteExponentialData (lengthDistance)
open Specs.Geo0702.Causal.Conventions (IsFutureCausalOn)
open Specs.Geo0702.Causal.Attainment Specs.Geo0702.Causal.FiniteSeparation
open Specs.Geo0702.Causal.CompactCurves Specs.Geo0702.Causal.ArcLength
open Set Filter
open scoped Topology

open private connector_mapsTo_diamond from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.FiniteSeparation
open private lengthDistance_metric from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength

universe u

theorem timeSeparation_attained : TimeSeparationAttained.{u} := by
  classical
  intro n M _ S X hX p q hpq
  let : ConnectedSpace M := X.connected
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  let K := causalDiamond X p q
  let L (c : ℝ → M) (a b : ℝ) :=
    Specs.Geo0702.Causal.Conventions.lorentzianLength X.metric.toPseudoMetric c a b
  have hnonempty : (realCausalLengths X p q).Nonempty := by
    obtain ⟨a, b, c, hc, hp, hq⟩ := hpq
    exact ⟨L c a b, a, b, c, hc, hp, hq, rfl⟩
  obtain ⟨hbounded, hsup, _⟩ := timeSeparation_eq_realSup X hX p q
  obtain ⟨lengths, _, hlim, hmem⟩ := exists_seq_tendsto_sSup hnonempty hbounded
  have hnormalized (j : ℕ) : ∃ c : ℝ → M,
      IsNormalizedCausalArc X h K c ∧ c 0 = p ∧ c 1 = q ∧ L c 0 1 = lengths j := by
    obtain ⟨a, b, c, hc, hp, hq, hlength⟩ := hmem j
    obtain ⟨d, hd, hd₀, hd₁, _, hdlength, hdspeed, _⟩ :=
      ArcLength.constant_speed_reparametrization X h c a b hc
    have hd₀' := hd₀.trans hp
    have hd₁' := hd₁.trans hq
    exact ⟨d, ⟨hd, connector_mapsTo_diamond X hd hd₀' hd₁',
      accumulatedLength h c a b, hdspeed⟩, hd₀', hd₁', hdlength.trans hlength.symm⟩
  choose curves hcurves hp₀ hq₁ hlengths using hnormalized
  obtain ⟨subseq, c, ⟨hsubseq, hc, _, hlip, huniform⟩, hp, hq⟩ :=
    CompactCurves.compactCausalArcsWithFixedEndpoints X hX.1 h K (hX.2 p q)
      curves hcurves p q hp₀ hq₁
  have huniform' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (curves (subseq j) t) (c t) < ε := by
    obtain ⟨d, _, hdist⟩ := lengthDistance_metric h
    intro ε hε
    filter_upwards [huniform ε hε] with j hj t ht
    rw [← hdist, @dist_comm _ d.toPseudoMetricSpace, hdist]
    exact hj t ht
  have hupper := UpperLength.upper_semicontinuity X h (fun j => curves (subseq j)) c
    (fun j => (hcurves (subseq j)).1) hc huniform' hlip
  have hlim' : Tendsto (fun j => (L (curves (subseq j)) 0 1 : EReal)) atTop
      (𝓝 (↑(sSup (realCausalLengths X p q)) : EReal)) := by
    simpa only [hlengths, Function.comp_def] using
      (continuous_coe_real_ereal.tendsto _).comp (hlim.comp hsubseq.tendsto_atTop)
  rw [hlim'.limsup_eq] at hupper
  have hle : sSup (realCausalLengths X p q) ≤ L c 0 1 := EReal.coe_le_coe_iff.mp hupper
  have hge : L c 0 1 ≤ sSup (realCausalLengths X p q) :=
    le_csSup hbounded ⟨0, 1, c, hc, hp, hq, rfl⟩
  exact ⟨c, hc, hp, hq, (congrArg ENNReal.ofReal (le_antisymm hge hle)).trans hsup.symm⟩

end Geo0702.Causal
