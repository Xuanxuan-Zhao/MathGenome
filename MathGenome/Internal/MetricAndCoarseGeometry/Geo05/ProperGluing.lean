import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProperGluing
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Amalgamation
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic.Linarith

universe u

namespace Geo05

open Filter Metric Set
open scoped Topology

private theorem totallyBounded_union_closedBall
    {X : Type u} [MetricSpace X] [ProperSpace X]
    {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] [∀ n, ProperSpace (Y n)]
    {W : Type u} [MetricSpace W]
    (o : X) (p : ∀ n, Y n) (i : X → W) (j : ∀ n, Y n → W)
    (hi : Isometry i) (hj : ∀ n, Isometry (j n))
    (hbase : ∀ᶠ n in atTop, dist (j n (p n)) (i o) < 1)
    (hnear : ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (p n) R, ∃ x : X, dist (j n y) (i x) < ε)
    (R : ℝ) :
    TotallyBounded ((range i ∪ ⋃ n, range (j n)) ∩ closedBall (i o) R) := by
  by_cases hR : 0 ≤ R
  · refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    let δ : ℝ := min 1 (ε / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hbase.and (hnear (R + 1) (by linarith) δ hδ))
    let K : Set W := i '' closedBall o (R + 1) ∪
      ⋃ n : Fin N, j n '' closedBall (p n) (R + dist (j n (p n)) (i o))
    have hK : IsCompact K :=
      ((isCompact_closedBall o _).image hi.continuous).union
        (isCompact_iUnion fun n : Fin N =>
          (isCompact_closedBall (p n) _).image (hj n).continuous)
    obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
      (ε / 2) (half_pos hε)
    refine ⟨s, hs, ?_⟩
    intro w hw
    have hwR : dist w (i o) ≤ R := hw.2
    have hwK : ∃ v ∈ K, dist w v < ε / 2 := by
      rcases hw.1 with hwX | hwY
      · obtain ⟨x, rfl⟩ := hwX
        refine ⟨i x, Or.inl ⟨x, ?_, rfl⟩, by simpa using half_pos hε⟩
        rw [mem_closedBall, ← hi.dist_eq]
        linarith
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hwY
        obtain ⟨y, rfl⟩ := hn
        have hy : dist y (p n) ≤ R + dist (j n (p n)) (i o) := by
          rw [← (hj n).dist_eq]
          calc
            dist (j n y) (j n (p n)) ≤ dist (j n y) (i o) + dist (i o) (j n (p n)) :=
              dist_triangle _ _ _
            _ ≤ _ := by rw [dist_comm (i o)]; exact add_le_add_left hwR _
        by_cases hnN : n < N
        · exact ⟨j n y, Or.inr (mem_iUnion.mpr ⟨⟨n, hnN⟩, y, hy, rfl⟩),
            by simpa using half_pos hε⟩
        · obtain ⟨hpn, happrox⟩ := hN n (le_of_not_gt hnN)
          obtain ⟨x, hx⟩ := happrox y (mem_closedBall.mpr (by linarith))
          have hxR : x ∈ closedBall o (R + 1) := by
            rw [mem_closedBall, ← hi.dist_eq]
            have htri := dist_triangle (i x) (j n y) (i o)
            rw [dist_comm (i x) (j n y)] at htri
            linarith
          exact ⟨i x, Or.inl ⟨x, hxR, rfl⟩, hx.trans_le hδε⟩
    obtain ⟨v, hv, hwv⟩ := hwK
    obtain ⟨a, ha, hva⟩ := mem_iUnion₂.mp (hcover hv)
    exact mem_iUnion₂.mpr ⟨a, ha, mem_ball.mpr
      (lt_of_le_of_lt (dist_triangle w v a)
        (by linarith [mem_ball.mp hva]))⟩
  · rw [closedBall_eq_empty.mpr (not_le.mp hR), inter_empty]
    exact totallyBounded_empty

open UniformSpace in
private theorem properSpace_completion_of_totallyBounded_closedBall
    {S : Type u} [MetricSpace S] (c : S)
    (h : ∀ r, TotallyBounded (closedBall c r)) : ProperSpace (Completion S) := by
  constructor
  intro z r
  let R := r + dist z (c : Completion S) + 1
  have hsubset : closedBall z r ⊆ closure (((↑) : S → Completion S) '' closedBall c R) := by
    intro w hw
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe w (min ε 1)
      (lt_min hε zero_lt_one)
    refine ⟨(y : Completion S), ⟨y, ?_, rfl⟩, hy.trans_le (min_le_left _ _)⟩
    rw [mem_closedBall, ← Completion.dist_eq]
    have h1 := dist_triangle (y : Completion S) w (c : Completion S)
    rw [dist_comm (y : Completion S) w] at h1
    have h2 := dist_triangle w z (c : Completion S)
    have hwR : dist w z ≤ r := hw
    have hy1 := hy.trans_le (min_le_right ε 1)
    dsimp [R]
    linarith
  exact (((h R).image Completion.coe_isometry.uniformContinuous).closure.subset
    hsubset).isCompact_of_isClosed isClosed_closedBall

/-- Amalgamate the pairwise realizations over the limit, then complete the
union of the embedded spaces to obtain a proper ambient metric space. -/
theorem properGluing : Specs.Geo05.ProperGluing := by
  intro X mX properX Y mY properY Z mZ o p e f he hf hbase hnear
  let : Nonempty X := ⟨o⟩
  obtain ⟨W, mW, i, k, hi, hk, hagree⟩ := amalgamate e he
  let := mW
  let j (n : ℕ) : Y n → W := k n ∘ f n
  have hj (n : ℕ) : Isometry (j n) := (hk n).comp (hf n)
  have hdist (n : ℕ) (y : Y n) (x : X) :
      dist (j n y) (i x) = dist (f n y) (e n x) := by
    change dist (k n (f n y)) (i x) = _
    rw [← congrFun (hagree n) x]
    exact (hk n).dist_eq _ _
  have hbase' : ∀ᶠ n in atTop, dist (j n (p n)) (i o) < 1 := by
    simpa only [hdist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      Metric.tendsto_nhds.mp hbase 1 zero_lt_one
  have hnear' (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ y ∈ closedBall (p n) R, ∃ x : X, dist (j n y) (i x) < ε := by
    simpa only [hdist] using (hnear R hR ε hε).mono fun _ hn => hn.1
  let S : Set W := range i ∪ ⋃ n, range (j n)
  let iS (x : X) : S := ⟨i x, Or.inl (mem_range_self x)⟩
  let jS (n : ℕ) (y : Y n) : S := ⟨j n y, Or.inr (mem_iUnion.mpr ⟨n, mem_range_self y⟩)⟩
  have hiS : Isometry iS := isometry_iff_dist_eq.mpr hi.dist_eq
  have hjS (n : ℕ) : Isometry (jS n) := isometry_iff_dist_eq.mpr (hj n).dist_eq
  have hS (r : ℝ) : TotallyBounded (closedBall (iS o) r) := by
    have h := totallyBounded_union_closedBall o p i j hi hj hbase' hnear' r
    have hpre := totallyBounded_preimage (f := (Subtype.val : S → W))
      isometry_subtype_coe.isUniformInducing h
    apply hpre.subset
    intro w hw
    change (w : W) ∈ S ∧ (w : W) ∈ closedBall (i o) r
    exact ⟨w.property, hw⟩
  let C := UniformSpace.Completion S
  let : ProperSpace C := properSpace_completion_of_totallyBounded_closedBall (iS o) hS
  let coeS : S → C := (↑)
  have hcoe : Isometry coeS := UniformSpace.Completion.coe_isometry
  refine ⟨C, inferInstance, inferInstance, coeS ∘ iS, fun n => coeS ∘ jS n,
    hcoe.comp hiS, fun n => hcoe.comp (hjS n), ?_⟩
  intro n y x
  exact (hcoe.dist_eq (jS n y) (iS x)).trans (hdist n y x)

end Geo05
