import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.MovingEndpoints
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CompactCurves
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.MovingEndpoints

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open P202.CurveData (speed)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.CompactCurves
open Specs.Geo0702.Causal.ArcLength (accumulatedLength)
open Specs.Geo0702.Causal.MovingEndpoints
open Set Filter MeasureTheory
open scoped Topology

local notation "lorentzianLength" => Specs.Geo0702.Causal.Conventions.lorentzianLength

open private clock_image from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
open private affine_qmp speed_reparam from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u

theorem eventuallyContainedInCompactDiamond : EventuallyContainedInCompactDiamond.{u} := by
  intro n M _ S X hX p q pSeq qSeq hp hq
  obtain ⟨a, _, ha, _⟩ :=
    mem_closure_iff.mp (Chronology.nearby_timelike X p).1 univ isOpen_univ (mem_univ p)
  obtain ⟨b, _, hb, _⟩ :=
    mem_closure_iff.mp (Chronology.nearby_timelike X q).2 univ isOpen_univ (mem_univ q)
  have hOpen := Chronology.chronological_open X
  have hPast : Tendsto (fun i => (a, pSeq i)) atTop (𝓝 (a, p)) :=
    tendsto_const_nhds.prodMk_nhds hp
  have hFuture : Tendsto (fun i => (qSeq i, b)) atTop (𝓝 (q, b)) :=
    hq.prodMk_nhds tendsto_const_nhds
  refine ⟨a, b, ha, hb, hX.2 a b, ?_⟩
  filter_upwards [hPast (hOpen.mem_nhds ha), hFuture (hOpen.mem_nhds hb)] with i hai hib
  intro l r c hc hcl hcr t ht
  have hleft : CausalReachable X (pSeq i) (c t) :=
    ⟨l, t, c, Geo0702.Causal.causal_restrict hc le_rfl ht.1 ht.2, hcl, rfl⟩
  have hright : CausalReachable X (c t) (qSeq i) :=
    ⟨t, r, c, Geo0702.Causal.causal_restrict hc ht.1 ht.2 le_rfl, rfl, hcr⟩
  exact ⟨Chronology.causal_transitive X (Chronology.chronological_causal X hai) hleft,
    Chronology.causal_transitive X hright (Chronology.chronological_causal X hib)⟩

private theorem normalizeConnector
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) {K : Set M}
    {c : ℝ → M} {l r : ℝ}
    (hc : IsFutureCausalOn X.timeOrientation c l r) (hK : MapsTo c (Icc l r) K) :
    ∃ d : ℝ → M, IsNormalizedCausalArc X h K d ∧ d 0 = c l ∧ d 1 = c r ∧
      lorentzianLength X.metric.toPseudoMetric d 0 1 =
        lorentzianLength X.metric.toPseudoMetric c l r ∧
      accumulatedLength h d 0 1 = accumulatedLength h c l r ∧
      ((∃ s : ℝ → ℝ, ContinuousOn s (Icc l r) ∧ MonotoneOn s (Icc l r) ∧
        s '' Icc l r = Icc 0 1 ∧ EqOn c (d ∘ s) (Icc l r)) ∨
        (EqOn c (fun _ => c l) (Icc l r) ∧ EqOn d (fun _ => c l) (Icc 0 1))) := by
  classical
  let s := accumulatedLength h c l
  let L := s r
  obtain ⟨e, ⟨hL, hs, hmono, hfactor, _, _⟩, he, hlengths, hpos, hspeed⟩ :=
    ArcLength.arc_length_reparametrization X h c l r hc
  change 0 ≤ L at hL
  have hl := left_mem_Icc.mpr hc.1
  have hr := right_mem_Icc.mpr hc.1
  have hs0 : accumulatedLength h c l l = 0 := intervalIntegral.integral_same
  rcases hL.eq_or_lt with hzero | hpositive
  · have hc0 : EqOn c (fun _ => c l) (Icc l r) := by
      by_contra hne
      exact (hpos hne).ne' hzero.symm
    obtain ⟨d, hd, hd0, hd1, himage, hlor, hae, _⟩ :=
      ArcLength.constant_speed_reparametrization X h c l r hc
    have hdK : MapsTo d (Icc 0 1) K := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := himage ▸ mem_image_of_mem d ht
      exact hut ▸ hK hu
    have hdconst : EqOn d (fun _ => c l) (Icc 0 1) := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := himage ▸ mem_image_of_mem d ht
      exact hut ▸ hc0 hu
    have heq : (∫ t in (0 : ℝ)..1, speed h d t) = ∫ _ in (0 : ℝ)..1, L := by
      apply intervalIntegral.integral_congr_ae_restrict
      rwa [uIoc_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    refine ⟨d, ⟨hd, hdK, L, hae⟩, hd0, hd1, hlor, ?_, Or.inr ⟨hc0, hdconst⟩⟩
    change (∫ t in (0 : ℝ)..1, speed h d t) = L
    rw [heq]
    simp
  · let σ (t : ℝ) := s t / L
    let scale (t : ℝ) := L * t + 0
    let d := e ∘ scale
    have hσl : σ l = 0 := by simp [σ, s, hs0]
    have hσr : σ r = 1 := div_self hpositive.ne'
    have hσcont : ContinuousOn σ (Icc l r) := hs.div_const L
    have hσmono : MonotoneOn σ (Icc l r) :=
      fun _ hu _ hv huv => div_le_div_of_nonneg_right (hmono hu hv huv) hpositive.le
    have hσimage : σ '' Icc l r = Icc 0 1 := by
      rw [clock_image hσcont hσmono le_rfl le_rfl hc.1, hσl, hσr]
    have hσfactor : EqOn c (d ∘ σ) (Icc l r) := by
      intro t ht
      have hscale : scale (σ t) = s t := by simp [scale, σ, mul_div_cancel₀, hpositive.ne']
      exact (hfactor ht).trans (congrArg e hscale.symm)
    have hdK : MapsTo d (Icc 0 1) K := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := hσimage.symm ▸ ht
      rw [← show c u = d (σ u) from hσfactor hu]
      exact hK hu
    have he' : IsFutureCausalOn X.timeOrientation e (L * 0 + 0) (L * 1 + 0) := by
      simpa using he
    obtain ⟨hd, hlor, haux⟩ := Geo0702.Causal.causal_affine zero_le_one hpositive he'
    have hmaps : MapsTo scale (Ioo 0 1) (Ioo 0 L) := by
      intro t ht
      exact ⟨by simpa [scale] using mul_pos hpositive ht.1,
        by simpa [scale] using mul_lt_mul_of_pos_left ht.2 hpositive⟩
    have hae := ((affine_qmp hpositive.ne' 0).restrict hmaps).ae (he.2.2.and (hspeed hpositive))
    have hdSpeed : ∀ᵐ t ∂volume.restrict (Ioo 0 1), speed h d t = L := by
      filter_upwards [hae] with t ht
      have hder : HasDerivAt scale L t := by
        simpa [scale] using ((hasDerivAt_id t).const_mul L).add_const 0
      rw [show d = e ∘ scale from rfl, speed_reparam (φ := scale) (t := t) h ht.1.1 hder,
        abs_of_pos hpositive, ht.2, mul_one]
    obtain ⟨hg, hh⟩ := hlengths l hl r hr hc.1
    refine ⟨d, ⟨hd, hdK, L, hdSpeed⟩, ?_, ?_, ?_, ?_,
      Or.inl ⟨σ, hσcont, hσmono, hσimage, hσfactor⟩⟩
    · simpa only [Function.comp_apply, hσl] using (hσfactor hl).symm
    · simpa only [Function.comp_apply, hσr] using (hσfactor hr).symm
    · exact (by simpa [d, scale, Function.comp_def] using hlor :
        lorentzianLength X.metric.toPseudoMetric d 0 1 =
          lorentzianLength X.metric.toPseudoMetric e 0 L).trans (by simpa only [hs0] using hg)
    · exact (by simpa [accumulatedLength, d, scale, Function.comp_def] using haux h :
        accumulatedLength h d 0 1 = ∫ t in (0 : ℝ)..L, speed h e t).trans
          (by
            change (∫ t in (accumulatedLength h c l l)..L, speed h e t) =
              accumulatedLength h c l r at hh
            rwa [hs0] at hh)

theorem compactnessWithMovingEndpoints : CompactnessWithMovingEndpoints.{u} := by
  intro n M _ S X hX h p q pSeq qSeq hp hq l r cSeq hc
  obtain ⟨a, b, hap, hqb, hK, hevent⟩ :=
    eventuallyContainedInCompactDiamond X hX p q pSeq qSeq hp hq
  obtain ⟨N, htail⟩ := eventually_atTop.mp hevent
  have hnorm (j : ℕ) :=
    normalizeConnector X h (hc (N + j)).1
      (htail (N + j) (Nat.le_add_right N j) _ _ _ (hc (N + j)).1
        (hc (N + j)).2.1 (hc (N + j)).2.2)
  choose dSeq hd using hnorm
  have hshift : Tendsto (fun j => N + j) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  have hdp (j : ℕ) : dSeq j 0 = pSeq (N + j) := (hd j).2.1.trans (hc (N + j)).2.1
  have hdq (j : ℕ) : dSeq j 1 = qSeq (N + j) := (hd j).2.2.1.trans (hc (N + j)).2.2
  have hp' : Tendsto (fun j => dSeq j 0) atTop (𝓝 p) := by
    rw [show (fun j => dSeq j 0) = pSeq ∘ (fun j => N + j) from funext hdp]
    exact hp.comp hshift
  have hq' : Tendsto (fun j => dSeq j 1) atTop (𝓝 q) := by
    rw [show (fun j => dSeq j 1) = qSeq ∘ (fun j => N + j) from funext hdq]
    exact hq.comp hshift
  obtain ⟨φ, d, hlimit, h0, h1⟩ :=
    Geo0702.Causal.CompactCurves.compactCausalArcsWithConvergingEndpoints
      X hX.1 h (causalDiamond X a b) hK dSeq (fun j => (hd j).1) p q hp' hq'
  refine ⟨a, b, N, dSeq, φ, d, hap, hqb, hK, ?_, hlimit, h0, h1⟩
  intro j
  refine ⟨(hd j).1, hdp j, hdq j, ?_⟩
  simpa only [(hc (N + j)).2.1] using (hd j).2.2.2

end Geo0702.Causal.MovingEndpoints
