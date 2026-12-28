import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C02_05
import Mathlib.Tactic.Linarith

open Filter Topology

theorem FourVolumeAnalysis.AN17.stationarityConvex :
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {J : E → ℝ} {u : E} {ℓ : E →ₗ[ℝ] ℝ},
    ConvexOn ℝ C J → u ∈ C →
    (∀ v ∈ C, Tendsto (fun t : ℝ => (J (u + t • (v - u)) - J u) / t)
      (𝓝[>] 0) (𝓝 (ℓ (v - u)))) →
    ((∀ v ∈ C, J u ≤ J v) ↔ ∀ v ∈ C, 0 ≤ ℓ (v - u)) ∧
    (∀ A : AffineSubspace ℝ E, C = (A : Set E) →
      ((∀ v ∈ C, 0 ≤ ℓ (v - u)) ↔ ∀ w ∈ A.direction, ℓ w = 0)) := by
  intro E _ _ C J u ℓ hJ hu hd
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one))
  have segment (v : E) (t : ℝ) :
      u + t • (v - u) = (1 - t) • u + t • v := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  constructor
  · constructor
    · intro hmin v hv
      apply ge_of_tendsto (hd v hv)
      filter_upwards [near] with t ht
      apply div_nonneg (sub_nonneg.mpr (hmin _ ?_)) ht.1.le
      rw [segment]
      exact hJ.1 hu hv (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
    · intro hsign v hv
      apply sub_nonneg.mp
      refine (hsign v hv).trans (le_of_tendsto (hd v hv) ?_)
      filter_upwards [near] with t ht
      rw [div_le_iff₀ ht.1, segment]
      have h := hJ.2 hu hv (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
      simp only [smul_eq_mul] at h
      linarith
  · intro A hA
    subst C
    change u ∈ A at hu
    constructor
    · intro hsign
      have pos (w : E) (hw : w ∈ A.direction) : 0 ≤ ℓ w := by
        have hm : w + u ∈ A := AffineSubspace.vadd_mem_of_mem_direction hw hu
        simpa using hsign (w + u) hm
      intro w hw
      exact le_antisymm (by simpa using pos (-w) (A.direction.neg_mem hw)) (pos w hw)
    · intro hzero v hv
      exact (hzero (v - u) (AffineSubspace.vsub_mem_direction hv hu)).ge
