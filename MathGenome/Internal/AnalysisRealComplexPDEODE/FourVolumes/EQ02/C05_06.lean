import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Stability
import MathGenome.Internal.ODEDynamics.D13Unified.Ch12.LinearizedInstability
import MathGenome.Internal.ODEDynamics.D13Unified.Ch12.ZeroExample
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flow

open Set Filter D13Unified D13Unified.Ch06.StateDerivative
open Specs.D13Unified.Ch12.LinearizedInstability Specs.D13Unified.Ch12.ZeroExample
open Specs.D13Unified.Ch12.StabilityDefinitions D13Unified.Ch12.ZeroExample
open scoped Topology
namespace FourVolumes.EQ02.C05_06
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : AutonomousODE E) (hF : ContDiffOn ℝ 1 F.eval F.domain)
include hF

private theorem through (s : ℝ) {x : E} (hx : x ∈ F.domain) :
    ∃ I z, MaximalClassicalSolution F.toODE.domain F.toODE.eval I z ∧ BasedAt I z s x := by
  obtain ⟨h, hs, he, hm, _⟩ := ODE.canonical_solution F.toODE
    (F.locallyLipschitzInState_of_contDiffOn hF) s x hx
  exact ⟨_, _, (Canonical.maximal_iff F.toODE ⟨_, _, h⟩).mpr hm, hs, he⟩

private theorem compareFlow {I : Set ℝ} {z : ℝ → E}
    (hm : MaximalClassicalSolution F.toODE.domain F.toODE.eval I z)
    {s : ℝ} (hs : s ∈ I) {x : E} (he : z s = x) {t : ℝ}
    (ht : t ∈ (flowInterval F x).carrier) :
    s+t ∈ I ∧ z (s+t) = flow F t x := by
  have hx : x ∈ F.domain := he ▸ (show z s ∈ F.domain from hm.1.2.1 s hs)
  let J : OpenTimeInterval := ⟨⟨I, ⟨s, hs⟩, hm.1.1.1⟩,
    hm.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval⟩
  let w : Solution F.toODE := ⟨J, z, (Canonical.open_solution_iff _ J _).mp hm.1⟩
  obtain ⟨_, _, _, _, _, cover, uniq⟩ := ODE.canonical_solution F.toODE
    (F.locallyLipschitzInState_of_contDiffOn hF) s x hx
  have eq := uniq w hs he ((Canonical.maximal_iff _ w).mp hm)
  have hi := flow_ivp F hF hx
  have c := cover _ _ ⟨Ch11.Flow.shift_solution F _ _ hi.1 (-s),
    by simpa [OpenTimeInterval.elapsed, TimeInterval.elapsed] using hi.2.1,
    by simpa using hi.2.2⟩
  have ht' : s+t ∈ ((flowInterval F x).elapsed (-s)).carrier := by
    simpa [OpenTimeInterval.elapsed, TimeInterval.elapsed] using ht
  have mem : s+t ∈ w.interval.carrier := eq.1.symm ▸ c.1 ht'
  refine ⟨mem, (eq.2 mem).trans ?_⟩
  simpa using c.2 ht'

private theorem unstable {s : ℝ} (esc : EscapeWitness F) :
    ¬ StableAt F.toODE.domain F.toODE.eval s := by
  intro h
  obtain ⟨ε, hε, hesc⟩ := esc
  obtain ⟨δ, hδ, bound⟩ := h.2 ε hε
  obtain ⟨x, hx, hδx, t, ht, hi, hn⟩ := hesc δ hδ
  obtain ⟨I,z,hm,hs,he⟩ := through F hF s hx
  have b := (bound I z hm hs (he.symm ▸ hδx : ‖z s‖ < δ)).2 (s+t)
    (le_add_of_nonneg_right ht)
  rw [(compareFlow F hF hm hs he hi).2] at b
  exact hn.not_gt b

private theorem future {I : Set ℝ} {z : ℝ → E}
    (hm : MaximalClassicalSolution F.toODE.domain F.toODE.eval I z)
    {s : ℝ} (hs : s ∈ I) (hc : forwardCompleteValue F hF (z s)) :
    Ici s ⊆ I ∧ ∀ t ≥ s, z t = flow F (t-s) (z s) := by
  have aux (t : ℝ) (ht : s ≤ t) : t ∈ I ∧ z t = flow F (t-s) (z s) := by
    simpa only [add_sub_cancel] using
      compareFlow F hF hm hs rfl (hc (t-s) (sub_nonneg.mpr ht)).2
  exact ⟨fun t ht => (aux t ht).1, fun t ht => (aux t ht).2⟩

private theorem stable {h0 : (0 : E) ∈ F.domain} {he : F.eval 0 = 0}
    (h : lyapunovStableValue F hF h0 he) {s : ℝ} (hs : 0 ≤ s) :
    StableAt F.toODE.domain F.toODE.eval s := by
  refine ⟨hs, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,b⟩ := h ε hε
  refine ⟨δ,hδ,fun I z hm hi hz => ?_⟩
  obtain ⟨hc,hb⟩ := b (z s) (hm.1.2.1 s hi) hz
  obtain ⟨sub,eq⟩ := future F hF hm hi hc
  refine ⟨sub, fun t ht => ?_⟩
  rw [eq t ht]
  exact hb _ (sub_nonneg.mpr ht)

omit hF
theorem expanding : C05_06Types.expanding.{u,v} := by
  intro E _ _ _ n _ _ b F hF h0 he hpos
  have esc := (Ch12.LinearizedInstability.linearized_instability b F hF h0 he hpos).1
  exact ⟨esc, fun _ _ => unstable F hF esc⟩

private theorem escape (x : ℝ) (hx : x ≠ 0) (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ∈ (flowInterval (cubicODE 1) x).carrier ∧
      M < ‖flow (cubicODE 1) t x‖ := by
  let R := |M| + |x| + 1
  have hR : 0 < R := by unfold R; positivity
  have hlt : |x| < R := by unfold R; linarith [abs_nonneg M]
  let q := |x| / R
  have hq : 0 < q := div_pos (abs_pos.mpr hx) hR
  have hq1 : q < 1 := (div_lt_one hR).mpr hlt
  let t := (1-q^2)/(2*x^2)
  have ht : 0 ≤ t := div_nonneg (by nlinarith) (by positivity)
  have eq : 1 - 2 * 1 * t * x^2 = q^2 := by unfold t; field_simp; ring
  have hr : t ∈ (radicandInterval 1 x).carrier := by
    change 0 < 1 - 2 * 1 * t * x^2
    rw [eq]
    positivity
  refine ⟨t, ht, (cubic_canonical_cover 1 x).1 hr, ?_⟩
  rw [show flow (cubicODE 1) t x = cubicCurve 1 x t from
    (cubic_canonical_cover 1 x).2 hr, cubicCurve, eq, Real.sqrt_sq hq.le,
    Real.norm_eq_abs, abs_div, abs_of_pos hq, lt_div_iff₀ hq]
  have hm : M < R := by unfold R; linarith [le_abs_self M, abs_nonneg x]
  calc
    M * q < R * q := mul_lt_mul_of_pos_right hm hq
    _ = |x| := by unfold q; field_simp

private theorem slow (x C a : ℝ) (hx : 0 < x) (hC : 0 < C) (ha : 0 < a) :
    ∃ t : ℝ, 0 ≤ t ∧ C * Real.exp (-a*t) * ‖x‖ < ‖flow (cubicODE (-1)) t x‖ := by
  obtain ⟨t, ht⟩ := exists_gt (max 1 (C^2*(1+2*x^2)/a^2))
  obtain ⟨ht1, ht2⟩ := max_lt_iff.mp ht
  have ht0 : 0 < t := by linarith
  have ht3 := (div_lt_iff₀ (by positivity : 0 < a^2)).mp ht2
  let d := Real.sqrt (1+2*t*x^2)
  have hd : 0 < d := by unfold d; positivity
  have hs : (C*d)^2 < (a*t)^2 := by
    rw [mul_pow, show d^2 = 1+2*t*x^2 from Real.sq_sqrt (by positivity)]
    calc
      _ ≤ C^2 * ((1+2*x^2)*t) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = C^2*(1+2*x^2)*t := by ring
      _ < t*a^2*t := mul_lt_mul_of_pos_right ht3 ht0
      _ = _ := by ring
  have h : C*d < Real.exp (a*t) := by
    have hlt : C*d < a*t := lt_of_pow_lt_pow_left₀ 2 (by positivity) hs
    linarith [Real.add_one_le_exp (a*t)]
  refine ⟨t, ht0.le, ?_⟩
  rw [(negative_formula x t ht0.le).2, norm_div, Real.norm_eq_abs x, abs_of_pos hx,
    Real.norm_eq_abs, abs_of_pos hd, neg_mul, Real.exp_neg]
  change C * (Real.exp (a*t))⁻¹ * x < x / d
  field_simp
  all_goals nlinarith

private theorem noExp (s : ℝ) :
    ¬ LocallyExponentiallyStableAt (cubicODE (-1)).toODE.domain
      (cubicODE (-1)).toODE.eval s := by
  rintro ⟨_, r, C, a, hr, hC, ha, est⟩
  obtain ⟨t, ht, bad⟩ := slow (r/2) C a (by positivity) hC ha
  obtain ⟨I,z,hm,hi,he⟩ := through (cubicODE (-1)) (cubic_smooth _) s
    (show r/2 ∈ (cubicODE (-1)).domain from mem_univ _)
  have hz : ‖z s‖ < r := by rw [he, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have b := (est I z hm hi hz).2 (s+t) (le_add_of_nonneg_right ht)
  rw [(compareFlow _ (cubic_smooth (-1)) hm hi he (negative_formula _ _ ht).1.2).2,
    he, add_sub_cancel_left] at b
  exact bad.not_ge b

theorem borderline : C05_06Types.borderline := by
  refine ⟨field_properties, negative_formula, zero_formula, escape, fun s hs => ?_⟩
  have hn := negative_stability (cubic_smooth (-1))
  have hz := zero_stability (cubic_smooth 0)
  refine ⟨⟨⟨stable _ (cubic_smooth (-1)) hn.1 hs, ?_⟩, noExp s⟩,
    ⟨stable _ (cubic_smooth 0) hz.1 hs, ?_⟩, unstable _ (cubic_smooth 1) ?_⟩
  · obtain ⟨r,hr,attr⟩ := hn.2
    refine ⟨hs,r,hr,fun I z hm hi hb => ?_⟩
    obtain ⟨hc,lim⟩ := attr (z s) (mem_univ _) hb
    obtain ⟨sub,eq⟩ := future _ (cubic_smooth (-1)) hm hi hc
    refine ⟨sub, (lim.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop s] with t ht
    simpa [sub_eq_add_neg] using (eq t ht).symm
  · rintro ⟨_,r,hr,attr⟩
    apply hz.2
    refine ⟨r,hr,fun x hx => ?_⟩
    obtain ⟨I,z,hm,hi,he⟩ := through (cubicODE 0) (cubic_smooth 0) s
      (show x ∈ (cubicODE 0).domain from mem_univ _)
    have lim := (attr I z hm hi (by rwa [he])).2
    apply (lim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).congr'
    exact Eventually.of_forall fun t => (compareFlow _ (cubic_smooth 0) hm hi he
      (zero_formula x t).1.2).2
  · refine ⟨1,zero_lt_one,fun δ hδ => ?_⟩
    obtain ⟨t, ht, hi, hb⟩ := escape (δ/2) (by positivity) 1
    refine ⟨δ/2,mem_univ _,?_,t,ht,hi,hb.le⟩
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith

end FourVolumes.EQ02.C05_06
