import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Amalgamation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.CompactGluing
import Mathlib.Topology.MetricSpace.Completion

universe u

namespace Geo05

open Set Filter Metric UniformSpace
open scoped Topology

private theorem totallyBounded_union_of_tail {W : Type u} [MetricSpace W]
    {A : Set W} {B : ℕ → Set W} (hA : IsCompact A) (hB : ∀ n, IsCompact (B n))
    (hTail : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B n, ∃ a ∈ A, dist b a < ε) :
    TotallyBounded (A ∪ ⋃ n, B n) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := hTail (ε / 2) (half_pos hε)
  let K := A ∪ ⋃ n : Fin N, B n
  have hK : IsCompact K := hA.union (isCompact_iUnion fun n : Fin N => hB n)
  obtain ⟨t, ht, hCover⟩ :=
    Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, fun b hb => ?_⟩
  have hNear : ∃ a ∈ K, dist b a < ε / 2 := by
    rcases hb with hb | hb
    · exact ⟨b, Or.inl hb, by simpa only [dist_self] using half_pos hε⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hb
      by_cases hEarly : n < N
      · exact ⟨b, Or.inr (mem_iUnion.2 ⟨⟨n, hEarly⟩, hn⟩),
          by simpa only [dist_self] using half_pos hε⟩
      · obtain ⟨a, ha, hd⟩ := hN n (Nat.le_of_not_gt hEarly) b hn
        exact ⟨a, Or.inl ha, hd⟩
  obtain ⟨a, ha, hba⟩ := hNear
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hCover ha)
  obtain ⟨hct, hac⟩ := mem_iUnion.1 hc
  refine mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨hct, mem_ball.2 ?_⟩⟩
  calc
    dist b c ≤ dist b a + dist a c := dist_triangle b a c
    _ < ε / 2 + ε / 2 := add_lt_add hba (mem_ball.1 hac)
    _ = ε := add_halves ε

private theorem hausdorffDist_ranges_eq_of_cross_dist
    {X Y W Z : Type u} [MetricSpace W] [MetricSpace Z]
    {F : Y → W} {E : X → W} {f : Y → Z} {e : X → Z}
    (h : ∀ y x, dist (F y) (E x) = dist (f y) (e x)) :
    hausdorffDist (range F) (range E) = hausdorffDist (range f) (range e) := by
  have hed : ∀ y x, edist (F y) (E x) = edist (f y) (e x) := by
    intro y x
    simp only [edist_dist, h]
  have hed' : ∀ x y, edist (E x) (F y) = edist (e x) (f y) := by
    intro x y
    rw [edist_comm (E x), edist_comm (e x), hed]
  simp_rw [hausdorffDist, hausdorffEDist_def, infEDist, iSup_range, iInf_range, hed, hed']

/-- Realize prescribed pairwise isometries in one compact space while preserving
the distances between each term and the common limit space. -/
theorem compactGluing : Specs.Geo05.CompactGluing.{u} := by
  intro X _ _ _ Y _ _ _ Z _ f e hf he hLim
  obtain ⟨V, mV, i, j, hi, hj, hAgree⟩ := amalgamate e he
  let _ := mV
  let g (n : ℕ) : Y n → V := j n ∘ f n
  have hg (n : ℕ) : Isometry (g n) := (hj n).comp (hf n)
  have hCross (n : ℕ) (y : Y n) (x : X) :
      dist (g n y) (i x) = dist (f n y) (e n x) := by
    have hx : j n (e n x) = i x := congrFun (hAgree n) x
    rw [← hx]
    exact (hj n).dist_eq _ _
  let A := range i
  let B (n : ℕ) := range (g n)
  let S := A ∪ ⋃ n, B n
  have hA : IsCompact A := isCompact_range hi.continuous
  have hB (n : ℕ) : IsCompact (B n) := isCompact_range (hg n).continuous
  have hS : TotallyBounded S := by
    apply totallyBounded_union_of_tail hA hB
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hLim ε hε
    refine ⟨N, ?_⟩
    rintro n hn b ⟨y, rfl⟩
    have hFinite : hausdorffEDist (range (f n)) (range (e n)) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
        (isCompact_range (hf n).continuous).isBounded (isCompact_range (he n).continuous).isBounded
    have hSmall : hausdorffDist (range (f n)) (range (e n)) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] using hN n hn
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
      exists_dist_lt_of_hausdorffDist_lt (mem_range_self y) hSmall hFinite
    exact ⟨i x, mem_range_self x, by rwa [hCross]⟩
  have hSub : TotallyBounded (univ : Set S) := by
    have hPre : (Subtype.val : S → V) ⁻¹' S = univ := by
      ext x
      simp
    rw [← hPre]
    exact totallyBounded_preimage isometry_subtype_coe.isUniformInducing hS
  let W := Completion S
  let k : S → W := fun s => (s : Completion S)
  have hk : Isometry k := Completion.coe_isometry
  have hW : CompactSpace W := by
    have hRange : TotallyBounded (range k) := by
      rw [← image_univ]
      exact hSub.image hk.uniformContinuous
    have hDense : DenseRange k := Completion.denseRange_coe
    have hUniv : TotallyBounded (univ : Set W) := by
      rw [← hDense.closure_range]
      exact hRange.closure
    exact ⟨hUniv.isCompact_of_isComplete isComplete_univ⟩
  let gS (n : ℕ) (y : Y n) : S :=
    ⟨g n y, Or.inr (mem_iUnion.2 ⟨n, mem_range_self y⟩)⟩
  let iS (x : X) : S := ⟨i x, Or.inl (mem_range_self x)⟩
  let F (n : ℕ) : Y n → W := k ∘ gS n
  let E : X → W := k ∘ iS
  have hF (n : ℕ) : Isometry (F n) :=
    hk.comp (Isometry.of_dist_eq (hg n).dist_eq)
  have hE : Isometry E := hk.comp (Isometry.of_dist_eq hi.dist_eq)
  have hCross' (n : ℕ) (y : Y n) (x : X) :
      dist (F n y) (E x) = dist (f n y) (e n x) :=
    (hk.dist_eq (gS n y) (iS x)).trans (hCross n y x)
  refine ⟨W, inferInstance, hW, F, E, hF, hE, hCross', ?_⟩
  simpa only [hausdorffDist_ranges_eq_of_cross_dist (hCross' _)] using hLim

end Geo05
