import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.DerivativeTails
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.FiniteIntegral
import MathGenome.Internal.MultivariableAnalysis.D04.C06.AbsoluteConvergence

noncomputable section
namespace FourVolumeAnalysis.AN02.DerivativeTails
open D04 JordanRegions ImproperExhaustions AbsoluteConvergence FiniteIntegral Filter Set

theorem derivativeTails :
  ∀ {n : ℕ} {Ω : Set (E n)} {K : ℕ → Set (E n)}
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V)
    (B : Set P) (A : E n → P → P →L[ℝ] V) (D : ℕ → P → P →L[ℝ] V) (M : E n → ℝ),
  IsOpen Ω → RegularExhaustion Ω K →
  (∀ j p, p ∈ B → ∀ v, CoordIntegrable b (fun x : K j => A x p v) ∧
    D j p v = coordIntegral b (fun x : K j => A x p v)) →
  AbsolutelyConvergent Ω M → (∀ x ∈ Ω, 0 ≤ M x) →
  (∀ x ∈ Ω, ∀ p ∈ B, ‖A x p‖ ≤ M x) →
  (∀ j k : ℕ, j ≤ k → ∀ p ∈ B, ‖D k p - D j p‖ ≤
    regionIntegral (fun x : (K k \ K j : Set (E n)) => M x)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ j,
    regionIntegral (fun x : (K k \ K j : Set (E n)) => M x) < ε) ∧
  UniformCauchySeqOn D atTop B ∧ ∃ L, TendstoUniformlyOn D L atTop B := by
  intro n Ω K P V _ _ _ _ _ ι _ b B A D M hΩ hK hD hM hpos hdom
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hi (k : ℕ) : RegionIntegrable (fun x : K k => M x) :=
    locally_integrable_on_compact_jordan hΩ hM.1 (hK.1 k)
  have bound (j k : ℕ) (hjk : j ≤ k) (p : P) (hp : p ∈ B) :
      ‖D k p - D j p‖ ≤ regionIntegral (fun x : (K k \ K j : Set (E n)) => M x) := by
    have hJ := jordan_diff (hK.1 k).2.1 (hK.1 j).2.1
    have hiM := region_restrict (f := M) (hi k) hJ sdiff_subset
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (region_nonneg hiM (fun x => hpos x ((hK.1 k).2.2 x.property.1)))
    intro v hv
    let g := fun x => A x p v
    have hg : CoordIntegrable b (fun x : (K k \ K j : Set (E n)) => g x) :=
      fun i => region_restrict (f := fun x => b.repr (g x) i)
        ((hD k p hp v).1 i) hJ sdiff_subset
    have he : (D k p - D j p) v =
        coordIntegral b (fun x : (K k \ K j : Set (E n)) => g x) := by
      change D k p v - D j p v = _
      rw [(hD k p hp v).2, (hD j p hp v).2]
      unfold coordIntegral Specs.FourVolumeAnalysis.AN02.FiniteIntegral.coordIntegralValue
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← sub_smul]
      exact congrArg (fun t : ℝ => t • b i)
        (region_diff (f := fun x => b.repr (g x) i) (hK.1 k).2.1 (hK.1 j).2.1
          (regular_exhaustion_mono hK hjk) ((hD k p hp v).1 i)).symm
    rw [he]
    obtain ⟨hn, hb⟩ := normBound b _ hJ hg
    refine hb.trans (region_mono hn hiM ?_)
    intro x
    exact ((A x p).le_opNorm v).trans (by
      rw [hv, mul_one]
      exact hdom x ((hK.1 k).2.2 x.property.1) p hp)
  have small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ j,
      regionIntegral (fun x : (K k \ K j : Set (E n)) => M x) < ε := by
    have hl : Tendsto (fun j => regionIntegral (fun x : K j => M x)) atTop
        (nhds (improperIntegral Ω M)) := (absolute_exhaustion hΩ hM).1 K hK
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [region_diff (f := M) (hK.1 k).2.1 (hK.1 j).2.1 (regular_exhaustion_mono hK hk) (hi k)]
    have h := hN k (hj.trans hk) j hj
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  have hc : UniformCauchySeqOn D atTop B := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := small ε hε
    refine ⟨N, fun j hj k hk p hp => ?_⟩
    rcases le_total j k with hjk | hkj
    · rw [dist_comm, dist_eq_norm]
      exact (bound j k hjk p hp).trans_lt (hN j hj k hjk)
    · rw [dist_eq_norm]
      exact (bound k j hkj p hp).trans_lt (hN k hk j hkj)
  exact ⟨bound, small, hc, fun p => limUnder atTop (fun j => D j p),
    hc.tendstoUniformlyOn_of_tendsto (fun p hp => (hc.cauchySeq hp).tendsto_limUnder)⟩

end FourVolumeAnalysis.AN02.DerivativeTails
