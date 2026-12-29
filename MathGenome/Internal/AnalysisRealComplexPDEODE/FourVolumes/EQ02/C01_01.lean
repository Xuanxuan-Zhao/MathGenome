import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E}

theorem ClassicalSolution.rebase (h : ClassicalSolution U f I x) (hs : s ∈ I) :
    IntegralSolutionAt U f I x s := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨hi, hg, hc, hf, hd⟩ := h
  have hint : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable (fun r => f r (x r)) volume a b :=
    fun _ ha _ hb => (hf.mono (hi.1.uIcc_subset ha hb)).intervalIntegrable
  refine ⟨hi, hs, hg, hc, hint, fun t ht => ?_⟩
  have sub := hi.1.uIcc_subset hs ht
  have eq := integral_eq_sub_of_hasDeriv_right (hc.mono sub) (fun r hr =>
    ((hd r (sub (Ioo_subset_Icc_self hr))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)).hasDerivWithinAt) (hint s hs t ht)
  rw [eq, add_sub_cancel]

theorem ivp_iff_integral_along (hi : SolutionInterval I) (hs : s ∈ I) (hg : GraphIn U I x)
    (hc : ContinuousOn x I) (hf : ContinuousOn (fun t => f t (x t)) I) :
    ClassicalIVP U f I x s ξ ↔ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r) := by
  constructor
  · rintro ⟨h, _, rfl⟩
    exact (h.rebase hs).2.2.2.2.2
  intro eq
  refine ⟨⟨hi, hg, hc, hf, fun t ht => ?_⟩, hs, by simpa using eq s hs⟩
  let := FiniteDimensional.complete ℝ E
  have : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_principal.mpr fun _ ha _ hb => Ioc_subset_Icc_self.trans (hi.1.out ha hb)
  have : IsMeasurablyGenerated (𝓟 I) :=
    principal_isMeasurablyGenerated_iff.mpr hi.1.measurableSet
  have : IsMeasurablyGenerated (𝓝[I] t) := by unfold nhdsWithin; infer_instance
  have : FTCFilter t (𝓝[I] t) (𝓝[I] t) := {
    pure_le := pure_le_nhdsWithin ht
    le_nhds := inf_le_left }
  have hd := integral_hasDerivWithinAt_right (s := I) (t := I)
    (hf.mono (hi.1.uIcc_subset hs ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin hi.1.measurableSet t) (hf t ht)
  exact (hd.const_add ξ).congr eq (eq t ht)

theorem ivp_iff_integral (hi : SolutionInterval I) (hs : s ∈ I) (hg : GraphIn U I x)
    (hc : ContinuousOn x I) (hf : ContinuousOn (Function.uncurry f) U) :
    ClassicalIVP U f I x s ξ ↔ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r) :=
  ivp_iff_integral_along hi hs hg hc (hf.comp (continuousOn_id.prodMk hc) hg)

theorem classicalIVP_iff_integralIVP (hf : ContinuousOn (fun t => f t (x t)) I) :
    ClassicalIVP U f I x s ξ ↔ IntegralIVP U f I x s ξ := by
  constructor
  · exact fun h => ⟨h.1.rebase h.2.1, h.2.2⟩
  rintro ⟨⟨hi, hs, hg, hc, _, eq⟩, rfl⟩
  exact (ivp_iff_integral_along hi hs hg hc hf).mpr eq

theorem ClassicalSolution.contDiffOn (h : ClassicalSolution U f I x) : ContDiffOn ℝ 1 x I := by
  have cv : Convex ℝ I := h.1.1.convex
  have hu := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp h.1.2)
  obtain ⟨_, _, _, hf, hd⟩ := h
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht => (hd t ht).differentiableWithinAt,
     hf.congr fun t ht => (hd t ht).derivWithin (hu t ht)⟩

variable {J : Set ℝ} {y : ℝ → E}

theorem ClassicalSolution.restrict (h : ClassicalSolution U f I x) (hj : SolutionInterval J)
    (sub : J ⊆ I) : ClassicalSolution U f J x := by
  obtain ⟨_, hg, hc, hf, hd⟩ := h
  exact ⟨hj, fun t ht => hg t (sub ht), hc.mono sub, hf.mono sub,
    fun t ht => (hd t (sub ht)).mono sub⟩

private theorem local_side (hi : OrdConnected I) (hj : OrdConnected J)
    {p t : ℝ} (hp : p ∈ I) (hq : p ∈ J) (ht : t ∈ I) (hn : t ∉ J) :
    I ∈ 𝓝[I ∪ J] t := by
  rcases lt_or_gt_of_ne (show t ≠ p from fun e => hn (e.symm ▸ hq)) with h | h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h), self_mem_nhdsWithin]
      with r hr hr'
    rcases hr' with ha | hb
    · exact ha
    · exact hi.out ht hp ⟨le_of_not_ge fun he => hn (hj.out hb hq ⟨he, h.le⟩), le_of_lt hr⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h), self_mem_nhdsWithin]
      with r hr hr'
    rcases hr' with ha | hb
    · exact ha
    · exact hi.out hp ht ⟨le_of_lt hr, le_of_not_ge fun he => hn (hj.out hq hb ⟨h.le, he⟩)⟩

private theorem transfer_solution {z : ℝ → E} (h : ClassicalSolution U f I x)
    (e : EqOn z x I) : ClassicalSolution U f I z := by
  obtain ⟨hi, hg, hc, hf, hd⟩ := h
  refine ⟨hi, fun t ht => by rw [e ht]; exact hg t ht,
    hc.congr e, hf.congr (fun t ht => by rw [e ht]), fun t ht => ?_⟩
  rw [e ht]
  exact (hd t ht).congr (fun _ hr => e hr) (e ht)

theorem ClassicalSolution.glue (h : ClassicalSolution U f I x) (k : ClassicalSolution U f J y)
    (meet : (I ∩ J).Nonempty) (eq : EqOn x y (I ∩ J)) :
    ∃ z, ClassicalSolution U f (I ∪ J) z ∧ EqOn z x I ∧ EqOn z y J := by
  classical
  let z := I.piecewise x y
  have ex : EqOn z x I := fun _ ht => piecewise_eq_of_mem _ _ _ ht
  have ey : EqOn z y J := by
    intro t ht
    by_cases ht' : t ∈ I
    · exact (ex ht').trans (eq ⟨ht', ht⟩)
    · simp [z, ht']
  refine ⟨z, ?_, ex, ey⟩
  obtain ⟨hi, gi, _, ci, di⟩ := transfer_solution h ex
  obtain ⟨hj, gj, _, cj, dj⟩ := transfer_solution k ey
  have conn := (IsPreconnected.union' meet hi.1.isPreconnected hj.1.isPreconnected).ordConnected
  obtain ⟨p, hp, hq⟩ := meet
  have both : ∀ t ∈ I ∪ J, ContinuousWithinAt (fun r => f r (z r)) (I ∪ J) t ∧
      HasDerivWithinAt z (f t (z t)) (I ∪ J) t := by
    intro t ht
    by_cases a : t ∈ I
    · by_cases b : t ∈ J
      · exact ⟨(ci t a).union (cj t b), (di t a).union (dj t b)⟩
      have m := local_side hi.1 hj.1 hp hq a b
      exact ⟨(ci t a).mono_of_mem_nhdsWithin m, (di t a).mono_of_mem_nhdsWithin m⟩
    · have b := ht.resolve_left a
      rw [union_comm]
      have m := local_side hj.1 hi.1 hq hp b a
      exact ⟨(cj t b).mono_of_mem_nhdsWithin m, (dj t b).mono_of_mem_nhdsWithin m⟩
  exact ⟨⟨conn, hi.2.mono subset_union_left⟩, fun t ht => ht.elim (gi t) (gj t),
    fun t ht => (both t ht).2.continuousWithinAt, fun t ht => (both t ht).1,
    fun t ht => (both t ht).2⟩

end FourVolumes.EQ02
