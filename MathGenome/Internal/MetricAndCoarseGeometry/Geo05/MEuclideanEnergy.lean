import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusFormula
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEuclideanEnergy

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Geo05

private theorem euclidean_inner_eq_pairing (a v : E) :
    ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 v⟫_ℝ =
      ∑ i, a i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The dual norm induced by the Euclidean norm on the coordinate plane. -/
theorem dualNorm_euclidean (a : E) :
    dualNorm euclideanNorm a = euclideanNorm.1 a := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 a
  have hn : euclideanNorm.1 a = ‖A‖ := rfl
  obtain ⟨v, hv, hpair⟩ := dualNorm_attains euclideanNorm a
  have hv' : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ = 1 := hv
  have hupper : dualNorm euclideanNorm a ≤ ‖A‖ := by
    rw [← hpair, ← euclidean_inner_eq_pairing]
    simpa only [hv', mul_one] using
      abs_real_inner_le_norm A (WithLp.toLp 2 v)
  have hself : ‖A‖ ^ 2 ≤ dualNorm euclideanNorm a * ‖A‖ := by
    have h := dualNorm_pairing_le euclideanNorm a a
    rw [← euclidean_inner_eq_pairing, real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _), hn] at h
    exact h
  rw [hn]
  refine hupper.antisymm ?_
  rcases eq_or_lt_of_le (norm_nonneg A) with hzero | hpos
  · rw [← hzero, ← hpair]
    exact abs_nonneg _
  · apply le_of_mul_le_mul_right _ hpos
    simpa only [pow_two] using hself

private theorem euclidean_fieldEnergy (G : TorusVectorL2) :
    fieldEnergy euclideanNorm G = (1 / 2 : ℝ) * ‖G‖ ^ 2 := by
  change (1 / 2 : ℝ) * (∫ x, (dualNorm euclideanNorm (WithLp.ofLp (G x))) ^ 2 ∂haar) = _
  simp only [dualNorm_euclidean]
  congr 1
  change (∫ x, ‖G x‖ ^ 2 ∂haar) = ‖G‖ ^ 2
  rw [← real_inner_self_eq_norm_sq G, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrable_mul_continuous {f ψ : T → ℝ} (hf : Integrable f haar)
    (hψ : Continuous ψ) : Integrable (fun x => f x * ψ x) haar := by
  obtain ⟨C, hC⟩ := (isCompact_range hψ.norm).bddAbove
  exact hf.mul_bdd hψ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC (Set.mem_range_self x))

private theorem distributionalGradient_add_sub
    {f g : TorusL2} {G H : TorusVectorL2}
    (hf : HasDistributionalGradient f G) (hg : HasDistributionalGradient g H) :
    HasDistributionalGradient (f + g) (G + H) ∧
      HasDistributionalGradient (f - g) (G - H) := by
  have hterms (φ : T → ℝ) (hφ : IsSmoothPeriodic φ) (i : Fin 2) (u : TorusL2)
      (V : TorusVectorL2) :
      Integrable (fun x => WithLp.ofLp (V x) i * φ x) haar ∧
      Integrable (fun x => u x * periodicPartial φ i x) haar := by
    have hc : Continuous φ :=
      proj_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr hφ.continuous
    refine ⟨integrable_mul_continuous ?_ hc,
      integrable_mul_continuous ((Lp.memLp u).integrable (by norm_num))
        (continuous_periodicPartial φ hφ i)⟩
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).comp_memLp V).integrable (by norm_num)
  constructor
  · intro φ hφ i
    obtain ⟨hG, hf'⟩ := hterms φ hφ i f G
    obtain ⟨hH, hg'⟩ := hterms φ hφ i g H
    have hleft := integral_congr_ae (f := fun x => WithLp.ofLp ((G + H) x) i * φ x)
      (g := fun x => WithLp.ofLp (G x) i * φ x + WithLp.ofLp (H x) i * φ x) (by
        filter_upwards [Lp.coeFn_add G H] with x hx
        change (G + H) x = G x + H x at hx
        rw [hx, WithLp.ofLp_add, Pi.add_apply, add_mul])
    have hright := integral_congr_ae (f := fun x => (f + g) x * periodicPartial φ i x)
      (g := fun x => f x * periodicPartial φ i x + g x * periodicPartial φ i x) (by
        filter_upwards [Lp.coeFn_add f g] with x hx
        change (f + g) x = f x + g x at hx
        rw [hx, add_mul])
    rw [hleft, hright, integral_add hG hH, integral_add hf' hg', hf φ hφ i, hg φ hφ i,
      neg_add]
  · intro φ hφ i
    obtain ⟨hG, hf'⟩ := hterms φ hφ i f G
    obtain ⟨hH, hg'⟩ := hterms φ hφ i g H
    have hleft := integral_congr_ae (f := fun x => WithLp.ofLp ((G - H) x) i * φ x)
      (g := fun x => WithLp.ofLp (G x) i * φ x - WithLp.ofLp (H x) i * φ x) (by
        filter_upwards [Lp.coeFn_sub G H] with x hx
        change (G - H) x = G x - H x at hx
        rw [hx, WithLp.ofLp_sub, Pi.sub_apply, sub_mul])
    have hright := integral_congr_ae (f := fun x => (f - g) x * periodicPartial φ i x)
      (g := fun x => f x * periodicPartial φ i x - g x * periodicPartial φ i x) (by
        filter_upwards [Lp.coeFn_sub f g] with x hx
        change (f - g) x = f x - g x at hx
        rw [hx, sub_mul])
    rw [hleft, hright, integral_sub hG hH, integral_sub hf' hg', hf φ hφ i, hg φ hφ i,
      neg_sub]
    abel

/-- The parallelogram identity on the full finite-energy domain of the
Euclidean flat torus with Haar probability. -/
theorem cheegerQuadratic_euclidean
    [m : MetricSpace (Flat euclideanNorm)] [CompactSpace (Flat euclideanNorm)]
    [BorelSpace (Flat euclideanNorm)] [IsProbabilityMeasure (flatMeasure euclideanNorm)]
    (hm : m.toDist.dist = flatDist euclideanNorm) :
    CheegerQuadratic (flatMeasure euclideanNorm) := by
  intro f g hf hg
  obtain ⟨G, hG⟩ := (cheegerEnergy_lt_top_iff_periodicSobolev euclideanNorm hm f).mp hf
  obtain ⟨H, hH⟩ := (cheegerEnergy_lt_top_iff_periodicSobolev euclideanNorm hm g).mp hg
  obtain ⟨hadd, hsub⟩ := distributionalGradient_add_sub hG hH
  rw [← map_add] at hadd
  rw [← map_sub] at hsub
  rw [cheegerEnergy_eq_fieldEnergy euclideanNorm hm _ _ hadd,
    cheegerEnergy_eq_fieldEnergy euclideanNorm hm _ _ hsub,
    cheegerEnergy_eq_fieldEnergy euclideanNorm hm _ _ hG,
    cheegerEnergy_eq_fieldEnergy euclideanNorm hm _ _ hH]
  have hnonneg (V : TorusVectorL2) : 0 ≤ fieldEnergy euclideanNorm V := by
    rw [euclidean_fieldEnergy]
    positivity
  have htwo (V : TorusVectorL2) :
      2 * ENNReal.ofReal (fieldEnergy euclideanNorm V) =
        ENNReal.ofReal (2 * fieldEnergy euclideanNorm V) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [htwo, htwo, ← ENNReal.ofReal_add (hnonneg _) (hnonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hnonneg _))
      (mul_nonneg (by norm_num) (hnonneg _))]
  congr 1
  simp only [euclidean_fieldEnergy]
  nlinarith only [parallelogram_law_with_norm ℝ G H]

/-- Quadraticity for the canonical quotient metric and Haar probability. -/
theorem flatEuclidean_cheegerQuadratic :
    CheegerQuadratic (flatMeasure euclideanNorm) :=
  cheegerQuadratic_euclidean rfl

end Geo05
