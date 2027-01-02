import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.SeparateDense
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Sep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_8
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_8
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_9

namespace PC2D1.TOP01
universe u
open Finset

private theorem sparse_relation {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (s : Finset ι) (ha : AffineIndepOn ℝ v s)
    (a : ι → ℝ) (hs : ∀ i, i ∉ s → a i = 0)
    (h : ∑ i, a i = 0) (hv : ∑ i, a i • v i = 0) (i : ι) : a i = 0 := by
  classical
  by_cases hi : i ∈ s
  · have h₁ : ∑ j ∈ s.attach, a j.val = 0 :=
      (sum_attach s a).trans ((sum_subset (subset_univ s) (fun j _ => hs j)).trans h)
    have h₂ : ∑ j ∈ s.attach, a j.val • v j.val = 0 :=
      (sum_attach s (fun j => a j • v j)).trans
        ((sum_subset (subset_univ s) (fun j _ hj => by rw [hs j hj, zero_smul])).trans hv)
    change AffineIndependent ℝ (fun j : ↥s => v j.val) at ha
    apply ha s.attach (fun j => a j.val) h₁ _ ⟨i, hi⟩ (mem_attach _ _)
    rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h₁ (0 : E),
      weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub, sub_zero] using h₂
  · exact hs i hi

private theorem weighted_error {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (a : ι → ℝ) (p : E) (r : ℝ)
    (hn : ∀ i, 0 ≤ a i) (h : ∑ i, a i = 1)
    (hb : ∀ i, 0 < a i → dist p (v i) ≤ r) :
    dist p (∑ i, a i • v i) ≤ r := by
  rw [dist_eq_norm]
  have hp : ∑ i, a i • p = p := by rw [← sum_smul, h, one_smul]
  calc
    _ = ‖∑ i, a i • (p - v i)‖ := by simp only [smul_sub, sum_sub_distrib, hp]
    _ ≤ ∑ i, ‖a i • (p - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, a i * r := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hn i), ← dist_eq_norm]
      rcases (hn i).eq_or_lt with hi | hi
      · simp [← hi]
      · exact mul_le_mul_of_nonneg_left (hb i hi) (hn i)
    _ = r := by rw [← sum_mul, h, one_mul]

theorem separateDense (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (hd : DimValue.DimLE X n) (e : ℝ) (he : 0 < e)
    (f : C(X, EuclideanSpace ℝ (Fin (2 * n + 1)))) (η : ℝ) (hη : 0 < η) :
    ∃ g ∈ Sep X n e he, dist f g ≤ 2 * η / 3 := by
  classical
  have hr : 0 < η / 3 := by linarith
  obtain ⟨δ, hδ, hu⟩ := compactUniformContinuity f f.continuous _ hr
  obtain ⟨m, V, hV, ho, hm⟩ :=
    (dimLE_iff_small_open_covers X n).mp hd _ (lt_min he hδ)
  let I := {i : Fin m // (V i).Nonempty}
  let b : I ↪ Fin m := Function.Embedding.subtype _
  let U := V ∘ b
  have hc : Covers.OpenCover U := by
    refine ⟨fun x => ?_, fun i => hV.2 (b i)⟩
    obtain ⟨i, hi⟩ := hV.1 x
    exact ⟨⟨i, x, hi⟩, hi⟩
  have small (i : I) {x y : X} (hx : x ∈ U i) (hy : y ∈ U i) :
      dist x y < min e δ :=
    (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx hy).trans_lt (hm (b i))
  let p (i : I) := i.property.choose
  let L := (EuclideanSpace.equiv (Fin (2 * n + 1)) ℝ).symm
  let O (i : I) := L ⁻¹' Metric.ball (f (p i)) (η / 3)
  obtain ⟨z, hz, _, ha⟩ := generalPosition (by omega : 1 ≤ 2 * n + 1) O
    (fun _ => Metric.isOpen_ball.preimage L.continuous)
    (fun i => ⟨L.symm (f (p i)), by simp [O, hr]⟩)
  let v (i : I) := L (z i)
  obtain ⟨w, hw, hn, hs, hp⟩ := G2_8.subordinate_weights U hc
  let g : C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) :=
    ⟨fun x => ∑ i, w i x • v i,
      continuous_finsetSum _ fun i _ => (hw i).smul continuous_const⟩
  refine ⟨g, ?_, ContinuousMap.dist_le_iff_of_nonempty.mpr ?_⟩
  · intro x y hxy hEq
    change ∑ i, w i x • v i = ∑ i, w i y • v i at hEq
    let t (q : X) := univ.filter fun i => q ∈ U i
    have ht (q : X) : (t q).card ≤ n + 1 :=
      ho.comp_embedding b q _ fun _ hi => (mem_filter.mp hi).2
    let s := t x ∪ t y
    have hcard : s.card ≤ 2 * n + 1 + 1 := by
      have h := (card_union_le (t x) (t y)).trans (Nat.add_le_add (ht x) (ht y))
      unfold s
      omega
    have hav : AffineIndepOn ℝ v s :=
      (ha s hcard).map' L.toLinearEquiv.toLinearMap.toAffineMap L.injective
    have hz' (q : X) (i : I) (hi : i ∉ t q) : w i q = 0 := by
      exact le_antisymm (le_of_not_gt fun h =>
        hi (mem_filter.mpr ⟨mem_univ _, (hp i q).mp h⟩)) (hn i q).1
    obtain ⟨i, hi⟩ := hc.1 x
    have hwxy : w i x - w i y = 0 := by
      apply sparse_relation v s hav (fun j => w j x - w j y) _ _ _ i
      · intro j hj
        rw [hz' x j (fun h => hj (mem_union_left _ h)),
          hz' y j (fun h => hj (mem_union_right _ h)), sub_zero]
      · rw [sum_sub_distrib, hs, hs, sub_self]
      · simp only [sub_smul, sum_sub_distrib, hEq, sub_self]
    have hy := (hp i y).mp ((sub_eq_zero.mp hwxy) ▸ (hp i x).mpr hi)
    exact (not_lt.mpr hxy) (lt_min_iff.mp (small i hi hy)).1
  · intro x
    apply weighted_error v (fun i => w i x) (f x) _ (fun i => (hn i x).1) (hs x)
    intro i hi
    have hx := hu x (p i) (lt_min_iff.mp
      (small i ((hp i x).mp hi) i.property.choose_spec)).2
    have hv : dist (v i) (f (p i)) < η / 3 := hz i
    exact (dist_triangle (f x) (f (p i)) (v i)).trans (by rw [dist_comm (f (p i))]; linarith)

end PC2D1.TOP01
