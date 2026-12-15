import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MMeasuredGH
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDContinuous
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MApproxDensities
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDClosure

open MeasureTheory
open Filter
open scoped ENNReal Topology

namespace Geo05

universe u

/-- The compact limit of finite-dimensional CD spaces satisfies the same CD bound,
with a common strict diameter cutoff in positive curvature. -/
theorem cd_stable {Xj : ℕ → Type u} {X : Type u}
    [∀ j, MetricSpace (Xj j)] [∀ j, CompactSpace (Xj j)]
    [∀ j, MeasurableSpace (Xj j)] [∀ j, BorelSpace (Xj j)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (mj : ∀ j, ProbabilityMeasure (Xj j)) (m : ProbabilityMeasure X) (K N : ℝ)
    (hgeo : Geodesic X) (hsupp : HasFullSupport m) (hN : 1 < N)
    (hconv : HasCommonMeasuredRealization mj m ∨ HasMeasuredApproximationMaps mj m)
    (hCD : ∀ j, CD K N (mj j))
    (hbound : 0 < K → ∃ L : ℝ, ENNReal.ofReal L < MDistortion.D K N ∧
      ∀ j, Metric.diam (Set.univ : Set (Xj j)) ≤ L) :
    CD K N m := by
  classical
  have hreal : HasCommonMeasuredRealization mj m :=
    hconv.elim id (measuredGH_iff mj m).mpr
  obtain ⟨Z, _, _, _, _, ij, i, hj, hi, hHaus, hm⟩ := hreal
  let : Nonempty X := m.nonempty
  let : ∀ j, Nonempty (Xj j) := fun j => (mj j).nonempty
  have hcut (hK : 0 < K) :
      ENNReal.ofReal (Metric.diam (Set.univ : Set X)) < MDistortion.D K N := by
    obtain ⟨L, hL, hLj⟩ := hbound hK
    exact (ENNReal.ofReal_le_ofReal
      (MCDContinuous.diameter_le_of_hausdorff hj hi hHaus L hLj)).trans_lt hL
  refine ⟨inferInstance, hgeo, hsupp, hN, ?_⟩
  intro μ₀ μ₁ hμ₀ hμ₁
  let μ : Fin 2 → ProbabilityMeasure X := ![μ₀, μ₁]
  have hac : ∀ a : Fin 2, (μ a).toMeasure ≪ m.toMeasure :=
    Fin.forall_fin_two.mpr ⟨hμ₀, hμ₁⟩
  choose f ν hpos hmass hν hL _ using fun a : Fin 2 =>
    exists_positive_continuous_density_approximation i hi
      (μ a).toMeasure m.toMeasure (hac a)
  let fk (a : Fin 2) (k : ℕ) : C(X, ℝ) :=
    ⟨f a k ∘ i, (f a k).continuous.comp hi.continuous⟩
  let ρ (a : Fin 2) := entropyDensity (μ a).toMeasure m.toMeasure
  have hnorm (a : Fin 2) (k : ℕ) :
      Specs.Geo05.MContinuousWeights.normalizedLaw m (fk a k)
        (fun x => hpos a k (i x)) = ν a k := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hν a k]
    change m.toMeasure.withDensity (fun x =>
      ENNReal.ofReal (f a k (i x) / (∫ y, f a k (i y) ∂m.toMeasure))) = _
    rw [hmass a k]
    simp
  have hplans (k : ℕ) : ∃ plan, IsCDPlan K N m (ν 0 k) (ν 1 k) plan := by
    obtain ⟨plan, hplan⟩ := MCDContinuous.exists_plan hj hi mj m K N hHaus hm
      hgeo hsupp hN hCD hbound (f 0 k) (f 1 k) (hpos 0 k) (hpos 1 k)
    change IsCDPlan K N m
      (Specs.Geo05.MContinuousWeights.normalizedLaw m (fk 0 k) (fun x => hpos 0 k (i x)))
      (Specs.Geo05.MContinuousWeights.normalizedLaw m (fk 1 k) (fun x => hpos 1 k (i x)))
      plan at hplan
    rw [hnorm, hnorm] at hplan
    exact ⟨plan, hplan⟩
  exact exists_isCDPlan_of_tendsto_densities m K N inferInstance hgeo hsupp hN hcut
    ν μ fk ρ (fun a k x => hpos a k (i x))
    (fun a => entropyDensity_measurable _ _) (fun a => entropyDensity_nonneg _ _)
    hν (fun a => (withDensity_entropyDensity_eq _ _ (hac a)).symm)
    (fun a => by
      change Tendsto (fun k => ∫ x, |f a k (i x) - ρ a x| ∂m.toMeasure) atTop (𝓝 0)
      simpa only [ρ, Real.norm_eq_abs] using hL a)
    hplans

end Geo05
