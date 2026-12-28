import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.DerivativeTails
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace FourVolumeAnalysis.AN02
open Filter Topology Metric Set
open scoped ContDiff

theorem improperDifferentiation :
    Specs.FourVolumeAnalysis.AN02.improperDifferentiationType := by
  intro n Ω K P V _ _ _ _ _ ι _ b p₀ r f Φ B D hΩ hK hr hC hInt
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  constructor
  · rintro L ⟨a, ha⟩ hL
    have hd (j : ℕ) (x : P) (hx : x ∈ B) : HasFDerivAt (Φ j) (D j x) x := by
      obtain ⟨U, ho, hs, hc⟩ := hC j
      exact ((hc.differentiableOn one_ne_zero).differentiableAt
        (ho.mem_nhds (hs hx))).hasFDerivAt
    have hcont : ContinuousOn L B := by
      apply hL.continuousOn
      apply Eventually.frequently
      apply Eventually.of_forall
      intro j
      obtain ⟨U, ho, hs, hc⟩ := hC j
      exact (hc.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs
    have hc : UniformCauchySeqOn Φ atTop B := by
      apply Metric.uniformCauchySeqOn_iff.mpr
      intro ε hε
      have he := half_pos hε
      let δ := (ε / 2) / r
      have hδ : 0 < δ := div_pos he hr
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq _ he
      obtain ⟨M, hM⟩ := Metric.uniformCauchySeqOn_iff.mp hL.uniformCauchySeqOn δ hδ
      refine ⟨max N M, fun j hj k hk p hp => ?_⟩
      have hbase := hN j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)
      have hb (x : P) (hx : x ∈ B) : ‖D j x - D k x‖ ≤ δ := by
        rw [← dist_eq_norm]
        exact (hM j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk) x hx).le
      have hseg := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x hx => ((hd j x hx).sub (hd k x hx)).hasFDerivWithinAt) hb
        (convex_closedBall p₀ r) (mem_closedBall_self hr.le) hp
      have hrad : ‖p - p₀‖ ≤ r := by rw [← dist_eq_norm]; exact hp
      rw [dist_eq_norm] at hbase ⊢
      calc
        _ ≤ ‖Φ j p₀ - Φ k p₀‖ + ‖(Φ j p - Φ k p) - (Φ j p₀ - Φ k p₀)‖ :=
          norm_le_insert' _ _
        _ < ε / 2 + δ * r := add_lt_add_of_lt_of_le hbase
          (hseg.trans (mul_le_mul_of_nonneg_left hrad hδ.le))
        _ = ε := by rw [show δ * r = ε / 2 from div_mul_cancel₀ _ hr.ne', add_halves]
    let F := fun x => limUnder atTop (fun j => Φ j x)
    have hF : TendstoUniformlyOn Φ F atTop B :=
      hc.tendstoUniformlyOn_of_tendsto (fun x hx => (hc.cauchySeq hx).tendsto_limUnder)
    have hder (p : P) (hp : p ∈ interior B) : HasFDerivAt F (L p) p :=
      hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (hL.mono interior_subset)
        (fun j x hx => hd j x (interior_subset hx))
        (fun x hx => hF.tendsto_at (interior_subset hx)) hp
    refine ⟨F, hF, hcont, ?_, hder⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr ((hcont.mono interior_subset).congr
      (fun x hx => (hder x hx).fderiv))
  · intro M hM hpos hdom
    exact (DerivativeTails.derivativeTails b B (fun x => fderiv ℝ (f x)) D M hΩ hK
      (fun j p hp => (hInt j p hp).2.2) hM hpos hdom).2.2

end FourVolumeAnalysis.AN02
