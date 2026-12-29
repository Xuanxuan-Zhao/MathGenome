import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.IntermediateValue

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace FourVolumes.EQ02.ACPrimitive
open ACVector
open private compact_segment from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Set ℝ} {x v : ℝ → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_of_local_ac (hI : OrdConnected I) (h : LocallyACOn I x) :
    ContinuousOn x I := by
  intro t ht
  obtain ⟨a, b, ht', sub, hn⟩ := compact_segment hI ht
  exact ((h a b sub).continuousOn t ht').mono_of_mem_nhdsWithin hn

theorem primitive_of_local_ac (hI : OrdConnected I) (h : LocallyACOn I x)
    (hd : ∀ᵐ t ∂volume.restrict I, HasDerivAt x (v t) t) : PrimitiveOn I x v := by
  intro a ha b hb
  have sub := hI.uIcc_subset ha hb
  obtain ⟨w, hw, hp⟩ := ac_recovery (h a b sub)
  have eq : w =ᵐ[volume.restrict (uIcc a b)] v := by
    filter_upwards [hw, ae_restrict_of_ae_restrict_of_subset sub hd] with r hr hr'
    exact hr.unique hr'
  exact primitive_change_velocity ordConnected_uIcc hp eq a left_mem_uIcc b right_mem_uIcc

theorem ae_deriv_of_primitive (hI : OrdConnected I) (p : PrimitiveOn I x v) :
    ∀ᵐ t ∂volume.restrict I, HasDerivAt x (v t) t := by
  choose! a b data using fun t (ht : t ∈ I) => compact_segment hI ht
  obtain ⟨S, hS, hc, cover⟩ := countable_cover_nhdsWithin
    (f := fun t => uIcc (a t) (b t)) (fun t ht => (data t ht).2.2)
  apply ae_restrict_of_ae_restrict_of_subset cover
  refine (ae_restrict_biUnion_iff _ hc _).2 ?_
  intro t ht
  have sub := (data t (hS ht)).2.1
  exact (ac_of_primitive (x := x) (p _ (sub left_mem_uIcc) _ (sub right_mem_uIcc)).1
    (fun r hr => (p _ (sub left_mem_uIcc) r (sub hr)).2)).2

theorem iff_integral :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    LocalCaratheodory U f → OrdConnected I → GraphIn U I x → s ∈ I →
    ((LocallyACOn I x ∧ (∀ᵐ t ∂volume.restrict I, HasDerivAt x (f t (x t)) t) ∧ x s = ξ) ↔
      ContinuousOn x I ∧ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r)) := by
  intro E _ _ _ U f I x s ξ hf hI hg hs
  constructor
  · rintro ⟨hac, hd, rfl⟩
    exact ⟨continuous_of_local_ac hI hac,
      fun t ht => (primitive_of_local_ac hI hac hd s hs t ht).2⟩
  · rintro ⟨hc, he⟩
    have init : x s = ξ := by simpa using he s hs
    have p : PrimitiveOn I x (fun t => f t (x t)) := by
      apply primitive_rebase hs
      intro t ht
      have sub := hI.uIcc_subset hs ht
      have hi := (D02_02.compactGraph (J := uIcc s t) isCompact_uIcc (subset_univ _)
        hf.2 x (hc.mono sub) (fun r hr => hg r (sub hr))).1
      exact ⟨intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc), init.symm ▸ he t ht⟩
    exact ⟨(primitive_local p Subset.rfl).2, ae_deriv_of_primitive hI p, init⟩

theorem rebase :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    ACSolution U f I x → ∀ s ∈ I, IntegralSolutionAt U f I x s := by
  rintro E _ _ _ U f I x ⟨hI, hg, hac, hd⟩ s hs
  have p := primitive_of_local_ac hI.1 hac hd
  exact ⟨hI, hs, hg, continuous_of_local_ac hI.1 hac,
    fun a ha b hb => (p a ha b hb).1, fun t ht => (p s hs t ht).2⟩

theorem join :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    ACSolution U f I x → ACSolution U f J y → I ∩ J = {s} → x s = y s →
    ∃ z : ℝ → E, EqOn z x I ∧ EqOn z y J ∧ ACSolution U f (I ∪ J) z ∧
      PrimitiveOn (I ∪ J) z (fun t => f t (z t)) := by
  rintro E _ _ _ U f I J x y s ⟨hI, gx, ax, dx⟩ ⟨hJ, gy, ay, dy⟩ meet same
  have hs : s ∈ I ∩ J := by rw [meet]; exact mem_singleton s
  have hu : OrdConnected (I ∪ J) :=
    isPreconnected_iff_ordConnected.mp (IsPreconnected.union s hs.1 hs.2
      (isPreconnected_iff_ordConnected.mpr hI.1) (isPreconnected_iff_ordConnected.mpr hJ.1))
  obtain ⟨z, w, ex, ey, wx, wy, p, ac⟩ := primitive_concat hI.1 hJ.1 meet
    (primitive_of_local_ac hI.1 ax dx) (primitive_of_local_ac hJ.1 ay dy) same
  have eq : w =ᵐ[volume.restrict (I ∪ J)] fun t => f t (z t) := by
    apply (ae_restrict_union_iff I J _).2
    constructor
    · filter_upwards [wx, ae_restrict_mem hI.1.measurableSet] with t ht hi
      rw [ex hi]
      exact ht
    · filter_upwards [wy, ae_restrict_mem hJ.1.measurableSet] with t ht hj
      rw [ey hj]
      exact ht
  have q := primitive_change_velocity hu p eq
  refine ⟨z, ex, ey, ⟨⟨hu, hI.2.mono subset_union_left⟩, ?_, ac,
    ae_deriv_of_primitive hu q⟩, q⟩
  rintro t (ht | ht)
  · rw [ex ht]
    exact gx t ht
  · rw [ey ht]
    exact gy t ht

end FourVolumes.EQ02.ACPrimitive
