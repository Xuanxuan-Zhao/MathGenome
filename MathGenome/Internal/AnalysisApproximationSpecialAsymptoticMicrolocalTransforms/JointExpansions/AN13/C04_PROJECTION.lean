import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FiniteProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open scoped InnerProductSpace Topology
open Filter

namespace JointExpansions.AN13
universe u v

/-- Chapter 4 uses first-slot linearity, so its coefficient is ⟪e j, f⟫ in Lean. -/
theorem orthonormalProjection :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : ℕ → H), Orthonormal 𝕜 e →
    let V := (Submodule.span 𝕜 (Set.range e)).topologicalClosure
    let S := fun (f : H) (n : ℕ) => ∑ j ∈ Finset.range (n + 1), ⟪e j, f⟫_𝕜 • e j
    (∀ (f : H) (n : ℕ),
      let W := Submodule.span 𝕜 (e '' (Finset.range (n + 1) : Set ℕ))
      IsBest f (W : Set H) (S f n) ∧ (∀ q, IsBest f (W : Set H) q → q = S f n) ∧
        ‖f - S f n‖ ^ 2 = ‖f‖ ^ 2 - ∑ j ∈ Finset.range (n + 1), ‖⟪e j, f⟫_𝕜‖ ^ 2) ∧
    (∀ f : H, Tendsto (S f) atTop (𝓝 (V.starProjection f))) ∧
    (V = ⊤ ↔ ∀ f : H, V.starProjection f = f) ∧
    (V = ⊤ ↔ ∀ f : H, HasSum (fun j => ‖⟪e j, f⟫_𝕜‖ ^ 2) (‖f‖ ^ 2)) := by

  intro 𝕜 H _ _ _ _ e he V S
  let W := fun n : ℕ => Submodule.span 𝕜 (e '' (Finset.range (n + 1) : Set ℕ))
  have fin := fun (f : H) (n : ℕ) => finiteProjection 𝕜 H e he (Finset.range (n + 1)) f
  refine ⟨fin, ?_⟩
  have conv (f : H) : Tendsto (S f) atTop (𝓝 (V.starProjection f)) := by
    have hfd (n : ℕ) : FiniteDimensional 𝕜 (W n) :=
      Module.Finite.span_of_finite 𝕜 ((Finset.range (n + 1)).finite_toSet.image e)
    have mono : Monotone W := by
      intro m n h
      exact Submodule.span_mono (Set.image_mono (Finset.range_mono (Nat.succ_le_succ h)))
    have hsup : (⨆ n, W n) = Submodule.span 𝕜 (Set.range e) := by
      refine le_antisymm (iSup_le fun n => Submodule.span_mono (Set.image_subset_range _ _))
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact (le_iSup W j : W j ≤ _) (Submodule.subset_span
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩)
    have hp : (fun n => (W n).starProjection f) = S f := by
      funext n
      obtain ⟨hm, ho⟩ := ((hilbertSubspaceProjection 𝕜 H (W n)
        (W n).closed_of_finiteDimensional f).2 (S f n)).1.mp (fin f n).1
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm ho
    have ht := Submodule.starProjection_tendsto_closure_iSup W mono f
    rw [hp, hsup] at ht
    exact ht
  have fixed : V = ⊤ ↔ ∀ f : H, V.starProjection f = f := by
    simp only [Submodule.starProjection_eq_self_iff]
    exact ⟨fun h f => h.symm ▸ (Submodule.mem_top : f ∈ (⊤ : Submodule 𝕜 H)),
      fun h => top_unique fun f _ => h f⟩
  refine ⟨conv, fixed, ?_⟩
  have limit (f : H) : ‖f - V.starProjection f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑' j, ‖⟪e j, f⟫_𝕜‖ ^ 2 := by
    have ht := (he.inner_products_summable f).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (((tendsto_const_nhds (x := f)).sub (conv f)).norm.pow 2)
      (((tendsto_const_nhds (x := ‖f‖ ^ 2)).sub ht).congr' (Eventually.of_forall fun n => (fin f n).2.2.symm))
  rw [fixed]
  constructor
  · intro h f
    have hl := limit f
    rw [h f, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hl
    exact (sub_eq_zero.mp hl.symm).symm ▸ (he.inner_products_summable f).hasSum
  · intro h f
    have hl := limit f
    rw [(h f).tsum_eq, sub_self] at hl
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hl))).symm

end JointExpansions.AN13
