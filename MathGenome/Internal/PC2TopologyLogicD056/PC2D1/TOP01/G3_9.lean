import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_9
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_7

namespace PC2D1.TOP01.G3_9
universe u
open scoped BoundedContinuousFunction
open SampleAverage

theorem simultaneousScalarExtension :
  ∀ {X : Type u} [MetricSpace X] (A : Set X), A.Nonempty → IsClosed A →
    ∃ E : C(↥A, ℝ) →ₗ[ℝ] C(X, ℝ),
      (∀ (f : C(↥A, ℝ)) (a : A), E f a.val = f a) ∧
      (∀ f : C(↥A, ℝ), (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ E f x) ∧
      (∀ c : ℝ, E (ContinuousMap.const ↥A c) = ContinuousMap.const X c) ∧
      ∃ B : (↥A →ᵇ ℝ) →ₗ[ℝ] (X →ᵇ ℝ),
        ∀ f, (B f).toContinuousMap = E f.toContinuousMap ∧ ‖B f‖ = ‖f‖
    := by
  intro X _ A hA hc
  obtain ⟨φ, sample, _, h⟩ := G3_7.dugundjiExtension.{u, 0} A hA hc
  let E : C(↥A, ℝ) →ₗ[ℝ] C(X, ℝ) := {
    toFun := fun f => ⟨average φ sample f, (h f).1⟩
    map_add' := by
      intro f g
      apply ContinuousMap.ext
      intro x
      change average φ sample (f + g) x = average φ sample f x + average φ sample g x
      simp only [average]
      split
      · rfl
      · simp only [ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      apply ContinuousMap.ext
      intro x
      change average φ sample (c • f) x = c • average φ sample f x
      simp only [average]
      split
      · rfl
      · simp only [ContinuousMap.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  }
  have inConvex (f : C(↥A, ℝ)) {S : Set ℝ} (hs : Convex ℝ S)
      (hf : ∀ a, f a ∈ S) (x : X) : E f x ∈ S := by
    have hr : Set.range f ⊆ S := Set.range_subset_iff.mpr hf
    exact convexHull_min hr hs ((h f).2.2 (Set.mem_range_self x))
  refine ⟨E, fun f => (h f).2.1, ?_, ?_, ?_⟩
  · intro f hf x
    exact inConvex f (convex_Ici (0 : ℝ)) hf x
  · intro c
    apply ContinuousMap.ext
    intro x
    exact inConvex (ContinuousMap.const ↥A c) (convex_singleton c) (fun _ => rfl) x
  have bound (f : ↥A →ᵇ ℝ) (x : X) : ‖E f.toContinuousMap x‖ ≤ ‖f‖ := by
    apply abs_le.mpr
    exact inConvex f.toContinuousMap (convex_Icc (-‖f‖) ‖f‖)
      (fun a => abs_le.mp (f.norm_coe_le_norm a)) x
  let B : (↥A →ᵇ ℝ) →ₗ[ℝ] (X →ᵇ ℝ) := {
    toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
      (E f.toContinuousMap) (E f.toContinuousMap).continuous ‖f‖ (bound f)
    map_add' := by
      intro f g
      apply BoundedContinuousFunction.ext
      intro x
      exact DFunLike.congr_fun (E.map_add f.toContinuousMap g.toContinuousMap) x
    map_smul' := by
      intro c f
      apply BoundedContinuousFunction.ext
      intro x
      exact DFunLike.congr_fun (E.map_smul c f.toContinuousMap) x
  }
  refine ⟨B, fun f => ⟨rfl, le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (bound f)) ?_⟩⟩
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (B f))).mpr
  intro a
  have ha : B f a.val = f a := (h f.toContinuousMap).2.1 a
  rw [← ha]
  exact (B f).norm_coe_le_norm _

end PC2D1.TOP01.G3_9
