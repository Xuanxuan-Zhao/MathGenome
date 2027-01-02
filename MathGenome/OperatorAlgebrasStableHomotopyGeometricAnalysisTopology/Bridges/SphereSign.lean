import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HuiskenFirstVariation

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.HuiskenVariation

namespace IndexGeometry.GEO12.D04_05

/-- The outward unit normal fixes the sign of the trace of the second
fundamental form. The dimension-zero case is included. -/
def sphereSignStatement : Prop :=
  ∀ {M : Manifold} {m : ℕ} (f : M → Ambient m) (c : Ambient m) (r : ℝ),
    hypersurface f → 0 < r →
    (∀ x, unitNormal f x (r⁻¹ • (f x - c))) →
    ∀ x, let H := scalarMean f x (r⁻¹ • (f x - c))
         H = -(m : ℝ) / r ∧ (1 ≤ m → H < 0) ∧ (m = 0 → H = 0)

theorem sphereSign : sphereSignStatement := by
  intro M m f c r hf hr hn x
  let p : Ambient m → Ambient m := fun y => r⁻¹ • (y - c)
  let n : M → Ambient m := p ∘ f
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub contDiff_const).const_smul _
  have hs : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ n :=
    (contMDiff_iff_contDiff.mpr hp).comp hf.2.2.1
  have hd (v : Tangent M x) : differential n x v = r⁻¹ • differential f x v := by
    have h := mfderiv_comp_apply x
      ((hp.differentiable (by simp) (f x)).mdifferentiableAt)
      (hf.2.2.1.mdifferentiable (by simp) x) v
    rw [mfderiv_eq_fderiv] at h
    change differential n x v = fderiv ℝ p (f x) (differential f x v) at h
    have dp : HasFDerivAt p (r⁻¹ • ContinuousLinearMap.id ℝ (Ambient m)) (f x) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (f x)).sub_const c).const_smul (r⁻¹)
    rw [h, dp.fderiv]
    rfl
  have hII (v w : Tangent M x) :
      flowSecondForm f x (n x) v w =
        -(r⁻¹ * ⟪differential f x v, differential f x w⟫_ℝ) := by
    have h := normal_rate hf n hs (fun y => (hn y).2) x v w
    rw [hd, real_inner_smul_left] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hH : scalarMean f x (n x) = -(m : ℝ) / r := by
    calc
      scalarMean f x (n x) = -r⁻¹ * (∑ i, ∑ j,
          (inducedGram f x (basis x))⁻¹ i j *
            ⟪differential f x (basis x i), differential f x (basis x j)⟫_ℝ) := by
        unfold scalarMean
        dsimp only
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hII]
        ring
      _ = -(m : ℝ) / r := by rw [trace_gram hf x (basis x), div_eq_mul_inv]; ring
  change scalarMean f x (r⁻¹ • (f x - c)) = -(m : ℝ) / r at hH
  refine ⟨hH, ?_, ?_⟩
  · intro hm
    rw [hH]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (show 0 < m from hm))) hr
  · intro hm
    rw [hH, hm]
    simp

end IndexGeometry.GEO12.D04_05
