import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTreeSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HFatTriangleCone

open Filter Set unitInterval
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem sideLength_le_perimeter (T : GeodesicTriangle X) (i : Fin 3) :
    dist (T.v i) (T.v (i + 1)) ≤ T.perimeter :=
  Finset.single_le_sum (fun j _ => dist_nonneg (x := T.v j) (y := T.v (j + 1)))
    (Finset.mem_univ i)

private theorem vertexDistance_le_perimeter (T : GeodesicTriangle X) (i : Fin 3) :
    dist (T.v i) (T.v 0) ≤ T.perimeter := by
  fin_cases i
  · exact (dist_self _).le.trans (dist_nonneg.trans (sideLength_le_perimeter T 0))
  · exact (dist_comm _ _).le.trans (sideLength_le_perimeter T 0)
  · exact sideLength_le_perimeter T 2

/-- A sequence of triangles with thickness proportional to its scale gives a
triangle of positive thickness in every corresponding asymptotic cone. -/
theorem exists_fat_triangle_in_cone (_ : Geodesic X)
    (T : ℕ → GeodesicTriangle X) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hrInf : Tendsto r atTop atTop)
    (c : ℝ) (hc : 0 < c) (hper : ∀ n, (T n).perimeter ≤ r n)
    (p : ℕ → X) (hp : ∀ n, p n ∈ triangleSide (T n) 0)
    (hfat : ∀ n, ∀ q ∈ otherTriangleSides (T n) 0, c * r n ≤ dist (p n) q)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) :
    let C := Cone ω X (fun n => (T n).v 0) r hω hr hrInf
    (∃ U : GeodesicTriangle C, ∃ z ∈ triangleSide U 0,
      ∀ q ∈ otherTriangleSides U 0, c ≤ dist z q) ∧ ¬ IsRealTree C := by
  let o := fun n => (T n).v 0
  let C := Cone ω X o r hω hr hrInf
  let mk : ConeSequence X o r → C := coneMk ω hω hr hrInf
  have sideBound (i : Fin 3) (n : ℕ) :
      dist ((T n).v i) ((T n).v (i + 1)) ≤ r n :=
    (sideLength_le_perimeter (T n) i).trans (hper n)
  have vertexBound (i : Fin 3) (n : ℕ) : dist ((T n).v i) (o n) ≤ r n :=
    (vertexDistance_le_perimeter (T n) i).trans (hper n)
  let vertex (i : Fin 3) : ConeSequence X o r :=
    ⟨fun n => (T n).v i, 1, fun n => (div_le_one (hr n)).mpr (vertexBound i n)⟩
  let point (i : Fin 3) (a : ℕ → I) : ConeSequence X o r :=
    ⟨fun n => ((T n).side i).val (a n), 2, fun n => by
      have hdist : dist (((T n).side i).val (a n)) ((T n).v i) ≤ r n := by
        rw [dist_comm, SegmentLaws.dist_source]
        exact (mul_le_of_le_one_left dist_nonneg (a n).property.2).trans (sideBound i n)
      apply (div_le_iff₀ (hr n)).mpr
      calc
        _ ≤ dist (((T n).side i).val (a n)) ((T n).v i) + dist ((T n).v i) (o n) :=
          dist_triangle _ _ _
        _ ≤ r n + r n := add_le_add hdist (vertexBound i n)
        _ = 2 * r n := (two_mul _).symm⟩
  have point_zero (i : Fin 3) : point i (fun _ => 0) = vertex i :=
    Subtype.ext (funext fun n => ((T n).side i).val.source)
  have point_one (i : Fin 3) : point i (fun _ => 1) = vertex (i + 1) :=
    Subtype.ext (funext fun n => ((T n).side i).val.target)
  have point_dist (i : Fin 3) (a b : ℕ → I) (n : ℕ) :
      dist ((point i a).val n) ((point i b).val n) / r n =
        dist (a n) (b n) * (dist ((vertex i).val n) ((vertex (i + 1)).val n) / r n) := by
    change dist (((T n).side i).val (a n)) (((T n).side i).val (b n)) / r n = _
    rw [((T n).side i).property, mul_div_assoc]
  have point_dist_le (i : Fin 3) (a b : ℕ → I) (n : ℕ) :
      dist ((point i a).val n) ((point i b).val n) / r n ≤ dist (a n) (b n) := by
    rw [point_dist]
    exact mul_le_of_le_one_right dist_nonneg ((div_le_one (hr n)).mpr (sideBound i n))
  let γ (i : Fin 3) (s : I) : C := mk (point i (fun _ => s))
  have γdist (i : Fin 3) (s t : I) :
      dist (γ i s) (γ i t) = dist s t * dist (mk (vertex i)) (mk (vertex (i + 1))) := by
    have h := tendstoConeDist ω hω hr hrInf (vertex i) (vertex (i + 1))
    have hmul := h.const_mul (dist s t)
    have heq := tendstoConeDist ω hω hr hrInf (point i (fun _ => s)) (point i (fun _ => t))
    simp only [point_dist] at heq
    exact tendsto_nhds_unique heq hmul
  have γlip (i : Fin 3) : LipschitzWith 1 (γ i) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [NNReal.coe_one, one_mul]
    exact le_of_tendsto' (tendstoConeDist ω hω hr hrInf
      (point i (fun _ => s)) (point i (fun _ => t))) (point_dist_le i _ _)
  let U : GeodesicTriangle C :=
    ⟨fun i => mk (vertex i), fun i =>
      ⟨{ toFun := γ i
         continuous_toFun := (γlip i).continuous
         source' := congrArg mk (point_zero i)
         target' := congrArg mk (point_one i) },
       γdist i⟩⟩
  choose a ha using hp
  obtain ⟨s, ⟨_, hs⟩, _⟩ := existsUniqueUltraLimitOfIsCompact ω a
    (isCompact_univ : IsCompact (univ : Set I)) (Eventually.of_forall fun _ => mem_univ _)
  have hpoint : mk (point 0 a) = γ 0 s := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hparam : Tendsto (fun n => dist (a n) s) ω.toFilter (𝓝 0) := by
      simpa only [dist_self] using hs.dist (tendsto_const_nhds (x := s))
    exact le_of_tendsto_of_tendsto'
      (tendstoConeDist ω hω hr hrInf (point 0 a) (point 0 (fun _ => s)))
      hparam (point_dist_le 0 _ _)
  have lower : ∀ q ∈ otherTriangleSides U 0, c ≤ dist (γ 0 s) q := by
    intro q hq
    obtain ⟨⟨j, hj⟩, t, rfl⟩ := mem_iUnion.mp hq
    change c ≤ dist (γ 0 s) (γ j t)
    rw [← hpoint]
    apply ge_of_tendsto' (tendstoConeDist ω hω hr hrInf (point 0 a) (point j (fun _ => t)))
    intro n
    apply (le_div_iff₀ (hr n)).mpr
    change c * r n ≤ dist (((T n).side 0).val (a n)) (((T n).side j).val t)
    have hEval : ((T n).side 0).val (a n) = p n := ha n
    rw [hEval]
    exact hfat n _ (mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨t, rfl⟩⟩)
  have hmem : γ 0 s ∈ triangleSide U 0 := ⟨s, rfl⟩
  refine ⟨⟨U, γ 0 s, hmem, lower⟩, ?_⟩
  intro htree
  obtain ⟨q, hq, hdist⟩ := (uniformlySlim_zero_of_isRealTree htree).2 U |>.2 0 _ hmem
  exact (not_le_of_gt hc) ((lower q hq).trans hdist)

end Geo05
