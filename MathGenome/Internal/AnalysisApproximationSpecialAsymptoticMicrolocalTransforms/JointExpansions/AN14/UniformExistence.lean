import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.UniformExistence
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.HolomorphicDependence

open Metric Set D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits

namespace JointExpansions.AN14

variable {n m : ℕ} {U V : Set (FieldPoint n m)} {f : FieldPoint n m → State n}

lemma SolvesOnDisk.shrink {q : ℂ × State n × State m} {r s : ℝ}
    (h : SolvesOnDisk U V f q r) (hs : s ≤ r) : SolvesOnDisk U V f q s := by
  obtain ⟨u, hu, hd, hg⟩ := h
  exact ⟨u, hu, fun z hz => hd z (ball_subset_ball hs hz), hg⟩

private lemma localFamily (hU : IsOpen U) (hf : CoordinateHolomorphicOn U f)
    (hV : IsOpen V) (q : ℂ × State n × State m)
    (hq : fieldPoint q.1 q.2.1 q.2.2 ∈ U ∩ V) :
    ∃ N : Set (ℂ × State n × State m), IsOpen N ∧ q ∈ N ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ N, SolvesOnDisk U V f y r := by
  obtain ⟨t, x, p⟩ := q
  have ho := hU.inter hV
  obtain ⟨a, e, b, c, ha, he, _, hb, hc, W, _, hW⟩ :=
    (holomorphic_dependence n m (U ∩ V) f t x p ho hq
      (coordinateHolomorphicOn_mono hf ho inter_subset_left)).2
  have hr := half_pos ha
  refine ⟨ball t (min e (a / 2)) ×ˢ (ball x b ×ˢ ball p c),
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball),
    ⟨mem_ball_self (lt_min he hr), mem_ball_self hb, mem_ball_self hc⟩,
    a / 2, hr, ?_⟩
  rintro ⟨η, ξ, param⟩ ⟨hη, hξ, hparam⟩
  obtain ⟨het, hat⟩ := lt_min_iff.mp (mem_ball.mp hη)
  obtain ⟨hi, hd, _⟩ := hW η (mem_ball.mpr het) ξ hξ param hparam
  have hsol : ∀ z ∈ ball η (a / 2), fieldPoint z (W z η ξ param) param ∈ U ∩ V ∧
      HasDerivAt (fun w => W w η ξ param) (f (fieldPoint z (W z η ξ param) param)) z := by
    intro z hz
    apply hd
    apply mem_ball.mpr
    exact (dist_triangle z η t).trans_lt ((add_lt_add (mem_ball.mp hz) hat).trans_eq
      (add_halves a))
  refine ⟨fun z => W z η ξ param, hi, hsol, ?_⟩
  intro D v hD hηD hv hdv
  exact solution_germ_unique hU hf hD isOpen_ball hηD (mem_ball_self hr) hdv
    (fun z hz => ⟨(hsol z hz).1.1, (hsol z hz).2⟩) (hv.trans hi.symm)

theorem uniformExistence : Specs.JointExpansions.AN14.uniformExistenceType := by
  intro n m U f hU hf K hK hKU V hV hKV
  apply hK.induction_on (p := fun S =>
    ∃ r : ℝ, 0 < r ∧ ∃ N : Set (ℂ × State n × State m),
      IsOpen N ∧ S ⊆ N ∧ ∀ q ∈ N, SolvesOnDisk U V f q r)
  · exact ⟨1, one_pos, ∅, isOpen_empty, subset_rfl, fun _ h => h.elim⟩
  · rintro S T hST ⟨r, hr, N, hN, hTN, h⟩
    exact ⟨r, hr, N, hN, hST.trans hTN, h⟩
  · rintro S T ⟨r, hr, N, hN, hSN, h⟩ ⟨s, hs, M, hM, hTM, g⟩
    refine ⟨min r s, lt_min hr hs, N ∪ M, hN.union hM, union_subset_union hSN hTM, ?_⟩
    rintro q (hq | hq)
    · exact (h q hq).shrink (min_le_left _ _)
    · exact (g q hq).shrink (min_le_right _ _)
  · intro q hq
    obtain ⟨N, hN, hqN, r, hr, h⟩ :=
      localFamily hU hf hV q ⟨hKU q hq, hKV q hq⟩
    exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hqN), r, hr, N, hN, subset_rfl, h⟩

theorem localExistence : Specs.JointExpansions.AN14.localExistenceType := by
  intro n m U f hU hf η ξ p hq
  obtain ⟨N, _, hN, r, hr, h⟩ := localFamily hU hf hU (η, ξ, p) ⟨hq, hq⟩
  exact ⟨r, hr, h _ hN⟩

end JointExpansions.AN14
