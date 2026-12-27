import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestCompactness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

open TopologicalSpace P102.U4 ExpandedFA.P1 Set
open scoped ContDiff BoundedContinuousFunction NNReal
noncomputable section
namespace JointAnalysis.AN07.TestCompactness

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {K : Compacts (Space d)}

private theorem derivBound {A : Set (FixedSupport d 𝕜 K)} (hA : Bounded A) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ f ∈ A, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨r, hr⟩ := (C02_03.bounded_iff_seminorm_bddAbove 𝕜 _ A
    (ContDiffMapSupportedIn.withSeminorms 𝕜 (Space d) 𝕜 ⊤ K)).mp hA k
  refine ⟨Real.toNNReal r, fun f hf x => ?_⟩
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜).trans
    ((hr (mem_image_of_mem _ hf)).trans (Real.le_coe_toNNReal _))

private theorem diffJet (f : FixedSupport d 𝕜 K) (k : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ k f) :=
  f.contDiff.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast ENat.natCast_lt_top k)

private def jet {k : ℕ} (a : Fin k → Fin d) (f : FixedSupport d 𝕜 K) : K →ᵇ 𝕜 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => iteratedFDeriv ℝ k f x.val (fun j => coordinateVector d (a j)),
      (coordinateEvaluation 𝕜 a).continuous.comp ((diffJet f k).continuous.comp continuous_subtype_val)⟩

private theorem compactJet {A : Set (FixedSupport d 𝕜 K)} (hA : Bounded A)
    {k : ℕ} (a : Fin k → Fin d) : IsCompact (closure (jet a '' A)) := by
  obtain ⟨R, hR⟩ := derivBound hA k
  obtain ⟨L, hL⟩ := derivBound hA (k + 1)
  refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : 𝕜) R) _ ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (coordinateEvaluationBound d k 𝕜 (iteratedFDeriv ℝ k f x.val) a).trans
      (hR f hf x.val)
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    rintro ⟨_, f, hf, rfl⟩
    have hl : LipschitzWith L (iteratedFDeriv ℝ k f) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (diffJet f k)
      intro x
      rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
      exact hL f hf x
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine le_trans ?_ (hl.dist_le_mul x.val y.val)
    rw [dist_eq_norm, dist_eq_norm]
    exact coordinateEvaluationBound d k 𝕜
      (iteratedFDeriv ℝ k f x.val - iteratedFDeriv ℝ k f y.val) a

private abbrev Words (d m : ℕ) := Σ i : Fin (m + 1), Fin i.val → Fin d

private def jets (m : ℕ) (f : FixedSupport d 𝕜 K) (w : Words d m) : K →ᵇ 𝕜 :=
  jet w.2 f

private theorem compactJets {A : Set (FixedSupport d 𝕜 K)} (hA : Bounded A) (m : ℕ) :
    IsCompact (closure (jets m '' A)) := by
  have hc := isCompact_univ_pi (fun w : Words d m => compactJet hA w.2)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨f, hf, rfl⟩ w _
  exact subset_closure (mem_image_of_mem _ hf)

private theorem seminorm_le_dist (m : ℕ) (f g : FixedSupport d 𝕜 K) :
    coordinateSupSeminorm 𝕜 K m (f - g) ≤ dist (jets m f) (jets m g) := by
  apply (coordinateSeminormFormula d 𝕜 K m (f - g) _ dist_nonneg).mpr
  intro k hk a x hx
  let w : Words d m := ⟨⟨k, Nat.lt_succ_of_le hk⟩, a⟩
  have h := (BoundedContinuousFunction.dist_coe_le_dist
    (f := jets m f w) (g := jets m g w) ⟨x, hx⟩).trans (dist_le_pi_dist _ _ w)
  have hle : (k : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) := by
    exact_mod_cast (ENat.natCast_lt_top k).le
  rw [FunLike.coe_sub, iteratedFDeriv_sub (f.contDiff.of_le hle)
    (g.contDiff.of_le hle)]
  rw [dist_eq_norm] at h
  exact h

theorem finiteNet : TestCompactnessSpec.finiteNet := by
  intro d 𝕜 _ K A hA m ε hε
  obtain ⟨s, hs, hfin, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure (compactJets hA m) hε
  obtain ⟨T, hT, hTf, rfl⟩ := hfin.exists_subset_finite_image_eq hs
  refine ⟨T, hTf, hT, fun f hf => ?_⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hdist⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem _ hf))
  exact ⟨g, hg, (seminorm_le_dist m f g).trans_lt (Metric.mem_ball.mp hdist)⟩

end JointAnalysis.AN07.TestCompactness
