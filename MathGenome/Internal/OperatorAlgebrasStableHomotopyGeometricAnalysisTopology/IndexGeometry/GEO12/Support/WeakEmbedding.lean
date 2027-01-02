import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BundleOverlapTransport
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.RellichEmbeddings
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Distribution.Distribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.FourierSobolev.P102.Sobolev.MeanZeroPoincare
import MathGenome.Internal.FourierSobolev.P102.U4.SlabPoincare
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevCompleteness
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14WeakSubsequence

noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace IndexGeometry.GEO12.WeakEmbedding
open P102.U4 P102.Sobolev
open ExpandedFA.P1

theorem euclidean : Specs.IndexGeometry.GEO12.WeakEmbedding.euclidean :=
  ⟨subcritical_zero, subcritical_lipschitz, IntegerEmbeddings.critical,
    IntegerEmbeddings.dimensionOne, IntegerEmbeddings.finite, IntegerEmbeddings.infinity,
    Rellich.lebesgue, Extension.lipschitz_extension, Extension.lipschitz_ambient_density,
    slab_poincare, MeanZeroPoincare.inequality⟩

theorem uniformSubcritical : Specs.IndexGeometry.GEO12.WeakEmbedding.uniformSubcritical := by
  intro m hm e Ω hΩ p hp hpm B
  obtain ⟨A, hA⟩ := subcritical_lipschitz m hm e Ω hΩ p hp hpm
  refine ⟨B * (A * B), ?_⟩
  intro K _ _ r u input output hi ho
  refine ho.trans ?_
  simp only [ENNReal.coe_mul, mul_assoc]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hi _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ((hA K).1 (u i)).2

theorem weakExtraction : Specs.IndexGeometry.GEO12.WeakEmbedding.weakExtraction := by
  intro d k Ω K _ p _ hp ht u hu
  have hLp : Function.Surjective (NormedSpace.inclusionInDoubleDual K (DomainLp K Ω p)) := by
    suffices ∀ q : ℝ, 1 < q → ∀ a : ℝ≥0∞, ENNReal.ofReal q = a → ∀ [Fact (1 ≤ a)],
        Function.Surjective (NormedSpace.inclusionInDoubleDual K (DomainLp K Ω a)) by
      apply this p.toReal _ p (ENNReal.ofReal_toReal ht.ne)
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hp
    intro q hq a ha _
    subst a
    exact C14ReflexiveExamples.measure_lp_reflexive K (Space d)
      (volume.restrict (Ω : Set (Space d))) q hq
  have hT : Function.Surjective (NormedSpace.inclusionInDoubleDual K (SobolevTuple K Ω k p)) :=
    ExpandedFA.Sobolev.reflexive_of_equiv (PiLp.continuousLinearEquiv 1 K _)
      (ExpandedFA.Sobolev.finitePi_reflexive fun _ => hLp)
  have hS := ((C14Stability.reflexivity_stability K (SobolevTuple K Ω k p)
    (sobolevSubmodule K Ω k p) (sobolevSubmodule_isClosed Ω k p)).1 hT).1
  obtain ⟨σ, hσ, v, hv⟩ := C14WeakSubsequence.reflexive_weak_subsequence K
    (Sobolev K Ω k p) hS u hu
  refine ⟨σ, hσ, v, ?_⟩
  rw [dualPairTopology_evaluation K _, nhds_iInf] at hv
  simp only [tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def] at hv
  exact hv

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open IndexGeometry.GEO12.Sobolev
open scoped ContDiff
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {U : Set M} {p : ℝ≥0∞}

theorem domain_open (hU : IsOpen U) (a : M) :
    IsOpen (domain E a (U ∩ M.model.interior M)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have ht : chart a x ∈ interior (chart a).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ a) (by rw [← extChartAt_source M.model]; exact hx.1.1)).mp hx.2.2
  apply extChartAt_image_nhds_mem_nhds_of_mem_interior_range hx.1.1
    (interior_mono (extChartAt_target_subset_range a) ht)
  exact (((isOpen_extChartAt_source a).inter (E.opened a)).inter
    (hU.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp)))).mem_nhds hx

theorem unique_on_chart {D : Set (X M)} (hD : IsOpen D) (hp : 1 ≤ p)
    {g h : X M → K} (hg : MemLp g p (volume.restrict D))
    (hh : MemLp h p (volume.restrict D))
    (he : ∀ φ : X M → K, TestOn D φ → (∫ y in D, g y * φ y) = ∫ y in D, h y * φ y) :
    g =ᵐ[volume.restrict D] h := by
  let Ω : Opens (X M) := ⟨D, hD⟩
  have lg := (hg.locallyIntegrable hp).locallyIntegrableOn D
  have lh := (hh.locallyIntegrable hp).locallyIntegrableOn D
  suffices H : _root_.Distribution.ofFun Ω g (volume.restrict D) ⊤ =
      _root_.Distribution.ofFun Ω h (volume.restrict D) ⊤ by
    simpa [Ω, Measure.restrict_restrict hD.measurableSet] using
      (_root_.Distribution.ofFun_injective (Ω := Ω) lg lh H)
  ext φ
  rw [_root_.Distribution.ofFun_apply lg, _root_.Distribution.ofFun_apply lh]
  have hφ : TestOn D (fun x => φ x • (1 : K)) :=
    ⟨φ.contDiff.smul contDiff_const, φ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩
  simpa only [mul_smul_comm, mul_one] using he _ hφ

theorem chart_derivative {P : Partition E U} {k : ℕ} {u : Sobolev.Distribution E d U}
    (hu : u ∈ W P k p) (j : Fin P.count) (i : Fin E.rank)
    {n : ℕ} (hn : n ≤ k) (w : Word M n) :
    let D := domain E (P.center j) (U ∩ M.model.interior M)
    ∃ g : X M → K, MemLp g p (volume.restrict D) ∧
      (∀ φ : X M → K, TestOn D φ → (∫ y in D, g y * φ y) =
        (-1 : K)^n * u.act (liftTest E d (P.center j) i (P.cut j) (partialD w φ))) ∧
      eLpNorm g p (volume.restrict D) = weakCost d P p u.act j i w := by
  have hc := hu.2.2
  simp only [wNorm, ENNReal.sum_lt_top] at hc
  have hw := hc j (Finset.mem_univ _) i (Finset.mem_univ _) n
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) w (Finset.mem_univ _)
  unfold weakCost at hw
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hw
  obtain ⟨hg, _⟩ := iInf_lt_iff.mp hg
  refine ⟨g, hg.1, hg.2, le_antisymm ?_ ?_⟩
  · apply le_iInf
    intro h
    apply le_iInf
    intro hh
    exact (eLpNorm_congr_ae (unique_on_chart (domain_open hu.1 _) hu.2.1 hg.1 hh.1
      (fun φ hφ => (hg.2 φ hφ).trans (hh.2 φ hφ).symm))).le
  · exact iInf_le_of_le g (iInf_le _ hg)

/-- The scalar weak gradient of a localized component, in the original
sup-norm chart coordinates. Its entries realize the costs in wNorm. -/
theorem chart_gradient {P : Partition E U} {u : Sobolev.Distribution E d U}
    (hu : u ∈ W P 1 p) (j : Fin P.count) (i : Fin E.rank) :
    let D := domain E (P.center j) (U ∩ M.model.interior M)
    ∃ (f : X M → K) (g : Fin M.dim → X M → K),
      MemLp f p (volume.restrict D) ∧
      eLpNorm f p (volume.restrict D) = weakCost d P p u.act j i (n := 0) Fin.elim0 ∧
      (∀ φ : X M → K, TestOn D φ → (∫ y in D, f y * φ y) =
        u.act (liftTest E d (P.center j) i (P.cut j) φ)) ∧
      ∀ l, MemLp (g l) p (volume.restrict D) ∧
        eLpNorm (g l) p (volume.restrict D) =
          weakCost d P p u.act j i (n := 1) (fun _ => l) ∧
        ∀ φ : X M → K, TestOn D φ → (∫ y in D, g l y * φ y) =
          -(∫ y in D, f y * fderiv ℝ φ y (Pi.single l 1)) := by
  obtain ⟨f, hf, hfe, hfn⟩ := chart_derivative hu j i (n := 0) (by decide) Fin.elim0
  have h0 (φ : X M → K) : partialD (M := M) (n := 0) Fin.elim0 φ = φ := by
    funext y
    simp only [partialD, iteratedFDeriv_zero_apply]
  simp only [h0, pow_zero, one_mul] at hfe
  choose g hg hge hgn using fun l : Fin M.dim =>
    chart_derivative hu j i (n := 1) le_rfl (fun _ => l)
  refine ⟨f, g, hf, hfn, hfe, fun l => ⟨hg l, hgn l, ?_⟩⟩
  intro φ hφ
  have hd : TestOn (domain E (P.center j) (U ∩ M.model.interior M))
      (fun y => fderiv ℝ φ y (Pi.single l 1)) :=
    ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
      hφ.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩
  rw [hge l φ hφ, hfe _ hd]
  have h1 : partialD (M := M) (n := 1) (fun _ => l) φ =
      (fun y => fderiv ℝ φ y (Pi.single l 1)) := by
    funext y
    simp only [partialD, iteratedFDeriv_one_apply]
  simp only [h1, pow_one, neg_one_mul]

/-- Combining the local estimates keeps the same constant for the sum norm. -/
theorem combine_charts {P : Partition E U} {u : Sobolev.Distribution E d U}
    (hu : u ∈ W P 1 p) {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0}
    (h : ∀ j i, weakCost d P q u.act j i (n := 0) Fin.elim0 ≤
      C * ∑ n ∈ Finset.range 2, ∑ w : Word M n, weakCost d P p u.act j i w) :
    u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤ C * wNorm d P 1 p u.act := by
  suffices H : wNorm d P 0 q u.act ≤ C * wNorm d P 1 p u.act from
    ⟨⟨hu.1, hq, H.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2.2)⟩, H⟩
  unfold wNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_range_one, Fintype.sum_unique]
  convert h j i using 2

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open P102.U4 P102.Sobolev

/-- In scaled coordinates a common two-sided comparison of the volume
measures suffices. Coordinate derivatives are measured in the varying
volume, with no derivatives of the volume density in the constant. -/
theorem subcritical_comparable_volume (m : ℕ) (hm : 2 ≤ m + 1)
    (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m+1)) (Ω : Opens (Space (m+1)))
    (hΩ : Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)))
    (p : ℝ≥0) (hp : 1 ≤ p) (hpm : p < ((m+1 : ℕ) : ℝ≥0)) (B : ℝ≥0) :
    let μ := volume.restrict (Ω : Set (Space (m+1)))
    let q : ℝ≥0∞ := criticalExponent (m+1) p
    ∃ C : ℝ≥0, ∀ (ν : Measure (Space (m+1))), ν ≤ (B : ℝ≥0∞) • μ →
      μ ≤ (B : ℝ≥0∞) • ν → ∀ (K : Type) [RCLike K] [Fact (1 ≤ (p : ℝ≥0∞))]
      (u : Sobolev K Ω 1 p), eLpNorm (sobolevUnderlying u) q ν ≤
        C * ∑ α : SobolevIndex (m+1) 1, eLpNorm (sobolevDerivative u α) p ν := by
  intro μ q
  obtain ⟨A, hA⟩ := subcritical_lipschitz m hm e Ω hΩ p hp hpm
  refine ⟨B ^ (1 / q).toReal * (A * B ^ (1 / (p : ℝ≥0∞)).toReal), ?_⟩
  intro ν hν hμ K _ _ u
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, mul_assoc]
  refine (eLpNorm_mono_measure _ hν).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  apply mul_le_mul_right
  refine ((hA K).1 u).2.trans ?_
  apply mul_le_mul_right
  rw [sobolev_norm, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  exact (eLpNorm_mono_measure _ hμ).trans (eLpNorm_smul_measure_le _ _ _ _)

open Specs.IndexGeometry.GEO12.WeakEmbedding (ContinuousLength)

theorem boundedPoincare : Specs.IndexGeometry.GEO12.WeakEmbedding.boundedPoincare := by
  intro d hd Ω hΩ
  let e : Space d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Space d)).mp hΩ
  let b := max 1 R
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hs : SlabPoincareData.InSlab Ω e (-b) b := by
    intro x hx
    apply abs_lt.mp
    refine (abs_real_inner_le_norm x e).trans_lt ?_
    rw [he, mul_one]
    exact lt_of_lt_of_le (by simpa [Metric.mem_ball] using hR hx : ‖x‖ < R) (le_max_right _ _)
  refine ⟨⟨b - -b, by linarith⟩, ?_⟩
  intro K _ p _ hp u
  obtain ⟨h₁,h₂⟩ := slab_poincare hd Ω p hp e (-b) b he (by linarith) hs u
  exact h₁.trans h₂

private theorem positive_bounds {B : Type} [TopologicalSpace B] {S : Set B} (hc : IsCompact S)
    {f : B → ℝ} (hf : ContinuousOn f S) (hp : ∀ b ∈ S, 0 < f b) :
    ∃ C : ℝ≥0, ∀ b ∈ S, f b ≤ C ∧ 1 ≤ (C : ℝ) * f b := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hf.inv₀ (fun b hb => (hp b hb).ne'))
  refine ⟨(max A B).toNNReal, fun b hb => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hA b hb).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)))
  · apply (inv_le_iff_one_le_mul₀ (hp b hb)).mp
    exact (le_abs_self _).trans ((hB b hb).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _)))

/-- The comparison constants are obtained on a compact unit sphere bundle. -/
theorem length_bounds {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace F] {S : Set B} (hc : IsCompact S)
    {N : B → F → ℝ} (hN : ContinuousLength S N) :
    ∃ C : ℝ≥0, ∀ b ∈ S, ∀ v, ‖N b v‖ ≤ (C : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (C : ℝ) * ‖N b v‖ := by
  have hp (z : B × F) (hz : z ∈ S ×ˢ Metric.sphere (0 : F) 1) : 0 < N z.1 z.2 :=
    hN.2.1 z.1 hz.1 z.2 (by
      have h : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
      exact norm_ne_zero_iff.mp (h ▸ one_ne_zero))
  obtain ⟨C,hC⟩ := positive_bounds (hc.prod (isCompact_sphere (0 : F) 1))
    (hN.1.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)) hp
  refine ⟨C, ?_⟩
  intro b hb v
  by_cases hv : v = 0
  · have hz : N b 0 = 0 := by simpa using hN.2.2 b hb 0 le_rfl (0 : F)
    simp [hv,hz]
  let w := ‖v‖⁻¹ • v
  have hw : (b,w) ∈ S ×ˢ Metric.sphere (0 : F) 1 := by
    refine ⟨hb, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right, w]
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨h₁,h₂⟩ := hC (b,w) hw
  have hsm : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have h : ‖N b v‖ = ‖v‖ * N b w := by
    have h' := hN.2.2 b hb ‖v‖ (norm_nonneg _) w
    rw [hsm] at h'
    rw [h', Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hp (b,w) hw).le)]
  rw [h]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) h₂

private theorem density_comparison {X : Type} [MeasurableSpace X] (μ : Measure X)
    {ρ : X → ℝ} {C : ℝ≥0} (h : ∀ᵐ x ∂μ, ρ x ≤ C ∧ 1 ≤ (C : ℝ) * ρ x) :
    let ν := μ.withDensity fun x => ENNReal.ofReal (ρ x)
    ν ≤ (C : ℝ≥0∞) • μ ∧ μ ≤ (C : ℝ≥0∞) • ν := by
  intro ν
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (h.mono fun _ hx => ENNReal.ofReal_le_coe.mpr hx.1)
  · unfold ν
    rw [← withDensity_smul' _ _ ENNReal.coe_ne_top]
    refine (withDensity_one (μ := μ)).symm.le.trans (withDensity_mono ?_)
    filter_upwards [h] with x hx
    change (1 : ℝ≥0∞) ≤ C * ENNReal.ofReal (ρ x)
    simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hx.2

private theorem chart_volume_comparison {n : ℕ} (Ω : Opens (Space n))
    {I : Type} {ρ : I × Space n → ℝ} {D : ℝ≥0}
    (hD : ∀ z ∈ univ ×ˢ closure (Ω : Set (Space n)), ρ z ≤ D ∧ 1 ≤ (D : ℝ) * ρ z)
    (t : I) :
    let μ := volume.restrict (Ω : Set (Space n))
    let ν := μ.withDensity fun x => ENNReal.ofReal (ρ (t,x))
    (ν ≤ (D : ℝ≥0∞) • μ ∧ μ ≤ (D : ℝ≥0∞) • ν) ∧ (∀ᵐ x ∂ν, x ∈ Ω) := by
  intro μ ν
  have hd : ∀ᵐ x ∂μ, ρ (t,x) ≤ D ∧ 1 ≤ (D : ℝ) * ρ (t,x) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      hD (t,x) ⟨mem_univ _, subset_closure hx⟩
  have hν : ν ≤ (D : ℝ≥0∞) • μ ∧ μ ≤ (D : ℝ≥0∞) • ν :=
    density_comparison μ (ρ := fun x => ρ (t,x)) hd
  have hs : ∀ᵐ x ∂ν, x ∈ Ω :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_restrict_mem Ω.isOpen.measurableSet)
  exact ⟨hν, hs⟩

private theorem measurable_length {I F : Type} [TopologicalSpace I] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopology F] {n : ℕ} {Ω : Opens (Space n)}
    {N : I × Space n → F → ℝ}
    (hN : ContinuousLength (univ ×ˢ closure (Ω : Set (Space n))) N)
    (t : I) {f : Space n → F} {ν : Measure (Space n)}
    (hs : ∀ᵐ x ∂ν, x ∈ Ω) (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun x => N (t,x) (f x)) ν := by
  classical
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let D := (Ω : Set (Space n)) ×ˢ (univ : Set F)
  have hm : ContinuousOn (fun z : Space n × F => N (t,z.1) z.2) D :=
    hN.1.comp (((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn)
      (fun _ hz => ⟨⟨mem_univ _, subset_closure hz.1⟩, mem_univ _⟩)
  have hmeas := hm.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    (Ω.isOpen.measurableSet.prod MeasurableSet.univ)
  refine (hmeas.comp_aemeasurable
    (aemeasurable_id.prodMk hf.aemeasurable)).aestronglyMeasurable.congr ?_
  filter_upwards [hs] with x hx
  exact piecewise_eq_of_mem _ _ _ (show (x,f x) ∈ D from ⟨hx,mem_univ _⟩)

private theorem pi_eLpNorm_le_sum {X K ι : Type} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup K] [Fintype ι] {f : X → ι → K} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : MemLp f q ν) :
    eLpNorm f q ν ≤ ∑ i, eLpNorm (fun x => f x i) q ν := by
  let g (i : ι) (x : X) := ‖f x i‖
  calc
    _ ≤ eLpNorm (∑ i, g i) q ν := by
      apply eLpNorm_mono_ae_real hf.aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      rw [Finset.sum_apply]
      exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))).mpr
        (fun i => Finset.single_le_sum (f := fun j => g j x)
          (fun j _ => norm_nonneg _) (Finset.mem_univ i))
    _ ≤ ∑ i, eLpNorm (g i) q ν := eLpNorm_sum_le hq
    _ = _ := Finset.sum_congr rfl fun i _ =>
      eLpNorm_norm (fun x => f x i) (hf.eval i).aestronglyMeasurable

private theorem length_comparison {I F : Type} [TopologicalSpace I] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace F] {n : ℕ} {Ω : Opens (Space n)}
    {N : I × Space n → F → ℝ}
    (hc : IsCompact ((univ : Set I) ×ˢ closure (Ω : Set (Space n))))
    (hN : ContinuousLength (univ ×ˢ closure (Ω : Set (Space n))) N) :
    ∃ C : ℝ≥0, ∀ (t : I) {ν : Measure (Space n)}, (∀ᵐ x ∂ν, x ∈ Ω) →
      ∀ {p : ℝ≥0∞} {f : Space n → F}, MemLp f p ν →
        let g := fun x => N (t,x) (f x)
        MemLp g p ν ∧ eLpNorm g p ν ≤ C * eLpNorm f p ν ∧
          eLpNorm f p ν ≤ C * eLpNorm g p ν := by
  obtain ⟨C,hC⟩ := length_bounds hc hN
  refine ⟨C, ?_⟩
  intro t ν hs p f hf g
  have hm : AEStronglyMeasurable g ν := measurable_length hN t hs hf.aestronglyMeasurable
  have h (x : Space n) (hx : x ∈ Ω) := hC (t,x) ⟨mem_univ _, subset_closure hx⟩ (f x)
  have h₁ : ∀ᵐ x ∂ν, ‖g x‖ ≤ (C : ℝ) * ‖f x‖ := hs.mono (fun x hx => (h x hx).1)
  have h₂ : ∀ᵐ x ∂ν, ‖f x‖ ≤ (C : ℝ) * ‖g x‖ := hs.mono (fun x hx => (h x hx).2)
  refine ⟨hf.of_le_mul hm h₁, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_coe_nnreal] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm h₁ p
  · simpa only [ENNReal.ofReal_coe_nnreal] using
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable h₂ p

private theorem sum_eLpNorm_le_pi {X K ι κ : Type} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup K] [Fintype ι] [Fintype κ] {f : X → ι → κ → K} {p : ℝ≥0∞}
    (hf : MemLp f p ν) :
    ∑ i, ∑ k, eLpNorm (fun x => f x i k) p ν ≤
      (Fintype.card ι : ℝ≥0∞) * (Fintype.card κ * eLpNorm f p ν) := by
  have hb (i : ι) (k : κ) : eLpNorm (fun x => f x i k) p ν ≤ eLpNorm f p ν :=
    eLpNorm_mono_ae ((hf.eval i).eval k).aestronglyMeasurable <| Eventually.of_forall fun x =>
      (norm_le_pi_norm (f x i) k).trans (norm_le_pi_norm (f x) i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ => hb i k)

theorem uniformScaled : Specs.IndexGeometry.GEO12.WeakEmbedding.uniformScaled := by
  intro m hm e Ω hΩ p hp hpm K _ _ r I _ _ S ρ A B hρ hpos hA hB
  have hc : IsCompact S := isCompact_univ.prod (Rellich.bounded_domain e Ω hΩ).isCompact_closure
  obtain ⟨D,hD⟩ := positive_bounds hc hρ hpos
  obtain ⟨a,ha⟩ := length_comparison (Ω := Ω) hc hA
  obtain ⟨b,hb⟩ := length_comparison (Ω := Ω) hc hB
  obtain ⟨C,hC⟩ := subcritical_comparable_volume m hm e Ω hΩ p hp hpm D
  obtain ⟨_,hemb⟩ := subcritical_lipschitz m hm e Ω hΩ p hp hpm
  let q : ℝ≥0∞ := criticalExponent (m+1) p
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast one_le_criticalExponent hp hpm
  let k := Fintype.card (SobolevIndex (m+1) 1)
  refine ⟨b * (C * (r * (k * a))), ?_⟩
  intro t u ν input output
  obtain ⟨hν, hs⟩ := chart_volume_comparison Ω (ρ := ρ) hD t
  let F (x : Space (m+1)) (i : Fin r) (α : SobolevIndex (m+1) 1) := sobolevDerivative (u i) α x
  let G (x : Space (m+1)) (i : Fin r) := sobolevUnderlying (u i) x
  have hF : MemLp F p ν := by
    refine MemLp.of_eval fun i => MemLp.of_eval fun α => ?_
    exact ((Lp.memLp (sobolevDerivative (u i) α)).smul_measure ENNReal.coe_ne_top).mono_measure hν.1
  have hG : MemLp G q ν := by
    refine MemLp.of_eval fun i => ?_
    exact ((((hemb K).1 (u i)).1).smul_measure ENNReal.coe_ne_top).mono_measure hν.1
  obtain ⟨hin, -, ha'⟩ := ha t hs hF
  obtain ⟨hout, hb', -⟩ := hb t hs hG
  refine ⟨hin,hout,hb'.trans ?_⟩
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ i, eLpNorm (fun x => G x i) q ν := pi_eLpNorm_le_sum hq hG
    _ ≤ ∑ i, (C : ℝ≥0∞) * ∑ α, eLpNorm (fun x => F x i α) p ν :=
      Finset.sum_le_sum fun i _ => hC ν hν.1 hν.2 K (u i)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_right
      refine (sum_eLpNorm_le_pi hF).trans ?_
      rw [Fintype.card_fin]
      exact mul_le_mul_right (mul_le_mul_right ha' _) _

/-- Centering in Lᵖ costs at most twice the distance to any constant,
by contractivity of conditional expectation onto the trivial σ-algebra. -/
theorem norm_sub_mean_le {X K : Type} [MeasurableSpace X] [RCLike K]
    {ν : Measure X} [IsFiniteMeasure ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → K} (hf : MemLp f p ν) (c : K) :
    eLpNorm (fun x => f x - (ν.real univ)⁻¹ • ∫ y, f y ∂ν) p ν ≤
      2 * eLpNorm (fun x => f x - c) p ν := by
  let g := f - fun _ => c
  have he : (fun x => f x - (ν.real univ)⁻¹ • ∫ y, f y ∂ν) =ᵐ[ν] g - ν[g | ⊥] := by
    have hsub : ν[g | ⊥] =ᵐ[ν] ν[f | ⊥] - (fun _ => c) := by
      simpa only [condExp_const (μ := ν) bot_le] using
        (condExp_sub (hf.integrable hp) (integrable_const c) ⊥)
    filter_upwards [hsub, condExp_bot_ae_eq (μ := ν) f] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, g]
    abel
  rw [eLpNorm_congr_ae he, two_mul]
  exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm g hp))

private theorem comparable_transfer {X K F : Type} [MeasurableSpace X]
    [NormedAddCommGroup K] [NormedAddCommGroup F] {μ ν : Measure X} {D C : ℝ≥0}
    (hν : ν ≤ (D : ℝ≥0∞) • μ ∧ μ ≤ (D : ℝ≥0∞) • ν)
    {f : X → K} {g : X → F} {p : ℝ≥0∞}
    (h : eLpNorm f p μ ≤ C * eLpNorm g p μ) :
    eLpNorm f p ν ≤
      ((D ^ (1 / p).toReal * (C * D ^ (1 / p).toReal) : ℝ≥0) : ℝ≥0∞) * eLpNorm g p ν := by
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, mul_assoc]
  refine (eLpNorm_mono_measure _ hν.1).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  apply mul_le_mul_right
  refine h.trans (mul_le_mul_right ?_ _)
  exact (eLpNorm_mono_measure _ hν.2).trans (eLpNorm_smul_measure_le _ _ _ _)

/-- Simultaneous inequalities in Euclidean measure for the same gradient
representative, ready to be transferred to varying volume measures. -/
theorem poincare_pair {m : ℕ} (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m+1))
    (Ω : Opens (Space (m+1)))
    (hΩ : Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)))
    (hconn : IsPreconnected (Ω : Set (Space (m+1))))
    (K : Type) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let μ := volume.restrict (Ω : Set (Space (m+1)))
    ∃ C : ℝ≥0, ∀ (u : Sobolev K Ω 1 p),
      (u ∈ sobolevZeroSubmodule K Ω 1 p →
        eLpNorm (sobolevUnderlying u) p μ ≤ C * eLpNorm (weakGradientOn u) p μ) ∧
      eLpNorm (fun x => sobolevUnderlying u x - MeanZeroPoincare.average Ω (sobolevUnderlying u))
        p μ ≤ C * eLpNorm (weakGradientOn u) p μ := by
  intro μ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Rellich.bounded_domain e Ω hΩ).measure_lt_top.ne
  obtain ⟨C₀,h₀⟩ := boundedPoincare (m+1) (by omega) Ω (Rellich.bounded_domain e Ω hΩ)
  obtain ⟨C,hC,h⟩ := MeanZeroPoincare.inequality m e Ω hΩ hconn K p hp
  refine ⟨max C₀ ⟨C,hC⟩, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    refine le_trans ?_ (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _)
    have he := ENNReal.ofReal_le_ofReal (h₀ K p hp ⟨u,hu⟩)
    rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm,
      Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae (SlabPoincareProof.sobolevGradient_ae _)] at he
    exact he
  · refine le_trans ?_ (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _)
    have hg : MemLp (weakGradientOn u) p μ :=
      (Lp.memLp _).ae_eq (SlabPoincareProof.sobolevGradient_ae u)
    have hf : MemLp (fun x => sobolevUnderlying u x - MeanZeroPoincare.average Ω
        (sobolevUnderlying u)) p μ := (Lp.memLp (sobolevUnderlying u)).sub (memLp_const
      (μ := μ) (p := p) (MeanZeroPoincare.average Ω (sobolevUnderlying u)))
    have he := ENNReal.ofReal_le_ofReal (h u)
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
      ENNReal.ofReal_toReal hg.eLpNorm_ne_top] at he
    simpa only [ENNReal.ofReal, Real.toNNReal_of_nonneg hC] using! he

theorem uniformPoincare : Specs.IndexGeometry.GEO12.WeakEmbedding.uniformPoincare := by
  intro m e Ω hΩ hconn K _ p _ hp I _ _ S ρ A hρ hpos hA
  have hc : IsCompact S := isCompact_univ.prod (Rellich.bounded_domain e Ω hΩ).isCompact_closure
  obtain ⟨D,hD⟩ := positive_bounds hc hρ hpos
  obtain ⟨a,ha⟩ := length_comparison (Ω := Ω) hc hA
  obtain ⟨C,hC⟩ := poincare_pair e Ω hΩ hconn K p hp
  let μ := volume.restrict (Ω : Set (Space (m+1)))
  let B := D ^ (1 / p).toReal * (C * D ^ (1 / p).toReal)
  refine ⟨2 * (B * a), ?_⟩
  intro t u ν grad avg
  obtain ⟨hν, hs⟩ := chart_volume_comparison Ω (ρ := ρ) hD t
  have hg : MemLp (weakGradientOn u) p μ :=
    (Lp.memLp _).ae_eq (SlabPoincareProof.sobolevGradient_ae u)
  obtain ⟨hgrad, -, ha'⟩ := ha t hs ((hg.smul_measure ENNReal.coe_ne_top).mono_measure hν.1)
  have transfer {f : Space (m+1) → K} (h : eLpNorm f p μ ≤ C * eLpNorm (weakGradientOn u) p μ) :
      eLpNorm f p ν ≤ (B : ℝ≥0∞) * (a * eLpNorm grad p ν) :=
    (comparable_transfer hν h).trans (mul_le_mul_right ha' _)
  refine ⟨hgrad, ?_, ?_⟩
  · intro hu
    simp only [ENNReal.coe_mul, ENNReal.coe_two, mul_assoc]
    exact (transfer ((hC u).1 hu)).trans (le_mul_of_one_le_left bot_le (by norm_num))
  · have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (Rellich.bounded_domain e Ω hΩ).measure_lt_top.ne
    have : IsFiniteMeasure ν := ⟨by
      refine (hν.1 univ).trans_lt ?_
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    have hf : MemLp (sobolevUnderlying u) p ν :=
      ((Lp.memLp _).smul_measure ENNReal.coe_ne_top).mono_measure hν.1
    simp only [ENNReal.coe_mul, ENNReal.coe_two, mul_assoc]
    refine (norm_sub_mean_le Fact.out hf (MeanZeroPoincare.average Ω (sobolevUnderlying u))).trans ?_
    exact mul_le_mul_right (transfer (hC u).2) _

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open IndexGeometry.GEO12.Sobolev
open scoped ContDiff
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {p : ℝ≥0∞}

abbrev modelOpen (M : Manifold) : Opens (X M) :=
  ⟨interior (range M.model), isOpen_interior⟩

variable (P : Partition E univ) (j : Fin P.count)

abbrev localDomain := domain E (P.center j) (univ ∩ M.model.interior M)

def cutImage := chart (P.center j) '' tsupport (P.cut j)

theorem cutImage_compact [CompactSpace M] : IsCompact (cutImage P j) :=
  (isClosed_tsupport (P.cut j)).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono fun _ hx => (P.subordinate j hx).1)

theorem localDomain_open : IsOpen (localDomain P j) := domain_open isOpen_univ _

theorem localDomain_subset : localDomain P j ⊆ modelOpen M := by
  rintro _ ⟨x, hx, rfl⟩
  have ht : chart (P.center j) x ∈ interior (chart (P.center j)).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ (P.center j))
        (by rw [← extChartAt_source M.model]; exact hx.1.1)).mp hx.2.2
  exact interior_mono (extChartAt_target_subset_range _) ht

theorem cutImage_inter_model : cutImage P j ∩ (modelOpen M : Set (X M)) ⊆ localDomain P j := by
  rintro _ ⟨⟨x, hx, rfl⟩, hm⟩
  have h := P.subordinate j hx
  refine ⟨x, ⟨h, mem_univ _, ?_⟩, rfl⟩
  have hs : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) (P.center j)).source := by
    rw [← extChartAt_source M.model]
    exact h.1
  exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
    (by simp) (chart_mem_atlas _ (P.center j)) hs).mpr
      ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) (P.center j)).mem_interior_extend_target
        ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) (P.center j)).map_source hs) hm)

theorem act_zero (u : Sobolev.Distribution E d univ) : u.act 0 = 0 := by
  by_cases ht : Test E univ 0
  · simpa using u.linear 0 0 ht
  exact u.outside _ ht

theorem local_vanish [CompactSpace M] {f : X M → K} (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (localDomain P j)))
    (hz : ∀ φ : X M → K, TestOn (localDomain P j \ cutImage P j) φ →
      (∫ y in localDomain P j, f y * φ y) = 0) :
    ∀ᵐ y ∂volume.restrict (localDomain P j), y ∉ cutImage P j → f y = 0 := by
  have ho := (localDomain_open P j).sdiff (cutImage_compact P j).isClosed
  have he : f =ᵐ[volume.restrict (localDomain P j \ cutImage P j)] 0 := by
    apply unique_on_chart ho hp (hf.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
      (MemLp.zero ..)
    intro φ hφ
    have hzero : ∀ y ∉ localDomain P j \ cutImage P j, f y * φ y = 0 :=
      fun y hy => by rw [image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 y) hy), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := localDomain P j) (fun y hy => hzero y (fun h => hy h.1)), hz φ hφ]
    simp
  rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet] at he
  rw [ae_restrict_iff' (localDomain_open P j).measurableSet]
  exact he.mono fun y hy hd hn => hy ⟨hd, hn⟩

theorem vanish_of_chart_derivative [CompactSpace M] (u : Sobolev.Distribution E d univ)
    (i : Fin E.rank) {n : ℕ} (w : Word M n) {f : X M → K} (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (localDomain P j)))
    (he : ∀ φ : X M → K, TestOn (localDomain P j) φ →
      (∫ y in localDomain P j, f y * φ y) =
        (-1 : K)^n * u.act (liftTest E d (P.center j) i (P.cut j) (partialD w φ))) :
    ∀ᵐ y ∂volume.restrict (localDomain P j), y ∉ cutImage P j → f y = 0 := by
  apply local_vanish P j hp hf
  intro φ hφ
  have h0 : liftTest E d (P.center j) i (P.cut j) (partialD w φ) = 0 := by
    funext x
    by_cases hc : P.cut j x = 0
    · simp [liftTest, hc]
    have hn : chart (P.center j) x ∉ tsupport φ :=
      fun h => (hφ.2.2 h).2 ⟨x, subset_closure hc, rfl⟩
    have hd : iteratedFDeriv ℝ n φ (chart (P.center j) x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_iteratedFDeriv_subset n h)
    simp only [liftTest, partialD, hd]
    simp
  rw [he φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans sdiff_subset⟩, h0, act_zero, mul_zero]

set_option maxHeartbeats 800000 in
/-- Tests supported inside the open model can be cut down to the chart
without altering their germs on the image of the partition support. -/
theorem restrict_model_test [CompactSpace M] (φ : X M → K) (hφ : TestOn (modelOpen M) φ) :
    ∃ ψ : X M → K, TestOn (localDomain P j) ψ ∧
      ∀ y ∈ cutImage P j, ψ =ᶠ[𝓝 y] φ := by
  have hs : cutImage P j ∩ tsupport φ ⊆ localDomain P j :=
    (inter_subset_inter_right _ hφ.2.2).trans (cutImage_inter_model P j)
  obtain ⟨V, ho, hv, hsub⟩ := normal_exists_closure_subset
    ((cutImage_compact P j).isClosed.inter (isClosed_tsupport φ)) (localDomain_open P j) hs
  obtain ⟨W, hw, hW, hcl⟩ := normal_exists_closure_subset isClosed_closure (localDomain_open P j) hsub
  obtain ⟨χ, hχ, -, hsχ, heχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw isClosed_closure hW
  refine ⟨fun x => χ x • φ x, ⟨hχ.smul hφ.1, hφ.2.1.smul_left (f := χ), ?_⟩, ?_⟩
  · apply (tsupport_smul_subset_left χ φ).trans
    rwa [tsupport, hsχ]
  intro y hy
  by_cases h : y ∈ tsupport φ
  · filter_upwards [ho.mem_nhds (hv ⟨hy, h⟩)] with x hx
    rw [(heχ x).mp (subset_closure hx), one_smul]
  · filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (show y ∈ (tsupport φ)ᶜ from h)] with x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from hx), smul_zero]

theorem extend_norm (f : X M → K) :
    eLpNorm ((localDomain P j).indicator f) p (volume.restrict (modelOpen M : Set (X M))) =
      eLpNorm f p (volume.restrict (localDomain P j)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (localDomain_open P j).measurableSet.nullMeasurableSet,
    Measure.restrict_restrict (localDomain_open P j).measurableSet,
    inter_eq_left.mpr (localDomain_subset P j)]

theorem extend_memLp {f : X M → K} (hf : MemLp f p (volume.restrict (localDomain P j))) :
    MemLp ((localDomain P j).indicator f) p (volume.restrict (modelOpen M : Set (X M))) := by
  rw [memLp_indicator_iff_restrict (localDomain_open P j).measurableSet.nullMeasurableSet,
    Measure.restrict_restrict (localDomain_open P j).measurableSet,
    inter_eq_left.mpr (localDomain_subset P j)]
  exact hf

theorem extend_pair {f : X M → K}
    (hz : ∀ᵐ y ∂volume.restrict (localDomain P j), y ∉ cutImage P j → f y = 0)
    {φ ψ : X M → K} (he : EqOn ψ φ (cutImage P j)) :
    (∫ y in (modelOpen M : Set (X M)), (localDomain P j).indicator f y * φ y) =
      ∫ y in localDomain P j, f y * ψ y := by
  have h : (fun y => (localDomain P j).indicator f y * φ y) =
      (localDomain P j).indicator (fun y => f y * φ y) := by
    funext y
    by_cases hy : y ∈ localDomain P j <;> simp [hy]
  rw [h, setIntegral_indicator (localDomain_open P j).measurableSet,
    inter_eq_right.mpr (localDomain_subset P j)]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  by_cases hcy : y ∈ cutImage P j
  · rw [he hcy]
  · rw [hy hcy, zero_mul, zero_mul]

variable {P} [CompactSpace M]

/-- A localized derivative extends to the model interior without any
boundary measure on the artificial chart edges. -/
theorem model_derivative {k : ℕ} {u : Sobolev.Distribution E d univ}
    (hu : u ∈ W P k p) (i : Fin E.rank) {n : ℕ} (hn : n ≤ k) (w : Word M n) :
    ∃ g : X M → K, MemLp g p (volume.restrict (modelOpen M : Set (X M))) ∧
      (∀ φ : X M → K, TestOn (modelOpen M) φ → (∫ y in (modelOpen M : Set (X M)), g y * φ y) =
        (-1 : K)^n * u.act (liftTest E d (P.center j) i (P.cut j) (partialD w φ))) ∧
      eLpNorm g p (volume.restrict (modelOpen M : Set (X M))) = weakCost d P p u.act j i w ∧
      (∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)), y ∉ cutImage P j → g y = 0) := by
  obtain ⟨f, hf, he, hc⟩ := chart_derivative hu j i hn w
  have hz := vanish_of_chart_derivative P j u i w hu.2.1 hf he
  refine ⟨(localDomain P j).indicator f, extend_memLp P j hf, ?_,
    (extend_norm P j f).trans hc, ?_⟩
  · intro φ hφ
    obtain ⟨ψ, hψ, hnear⟩ := restrict_model_test P j φ hφ
    have hact : liftTest E d (P.center j) i (P.cut j) (partialD w ψ) =
        liftTest E d (P.center j) i (P.cut j) (partialD w φ) := by
      funext x
      by_cases hc : P.cut j x = 0
      · simp [liftTest, hc]
      have hder := ((hnear _ ⟨x, subset_closure hc, rfl⟩).iteratedFDeriv ℝ n).eq_of_nhds
      simp only [liftTest, partialD, hder]
    rw [extend_pair P j hz (show EqOn ψ φ (cutImage P j) from
      fun _ hy => (hnear _ hy).eq_of_nhds), he ψ hψ, hact]
  · rw [ae_restrict_iff' (localDomain_open P j).measurableSet] at hz
    filter_upwards [ae_restrict_of_ae (s := (modelOpen M : Set (X M))) hz] with y hy
    intro h
    by_cases hD : y ∈ localDomain P j
    · exact (indicator_of_mem hD f).trans (hy hD h)
    · exact indicator_of_notMem hD f

open ExpandedFA.Sobolev ExpandedFA.Distributions

open HalfSpace
open private firstJetCoordinate firstJetCoordinate_coordinate
  from MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension

variable [Fact (1 ≤ p)]

/- Pairing the canonical Lp class with a test uses the original action. -/
omit [CompactSpace M] in
theorem model_pairing {u : Sobolev.Distribution E d univ}
    (i : Fin E.rank) {n : ℕ} (w : Word M n) {f : X M → K}
    (hf : MemLp f p (volume.restrict (modelOpen M : Set (X M))))
    (he : ∀ φ : X M → K, TestOn (modelOpen M) φ →
       (∫ y in (modelOpen M : Set (X M)), f y * φ y) =
        (-1 : K)^n * u.act (liftTest E d (P.center j) i (P.cut j) (partialD w φ)))
    (φ : Tests K (modelOpen M)) :
    lpDistribution (Ω := modelOpen M) (hf.toLp f) φ =
      (-1 : K)^n * u.act (liftTest E d (P.center j) i (P.cut j) (partialD w φ)) := by
  rw [lpDistribution_apply, ← he φ ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, mul_comm]

/-- Assemble the distributional component and its weak derivatives in
the first-order derivative graph on the model interior. -/
theorem model_graph {u : Sobolev.Distribution E d univ} (hu : u ∈ W P 1 p)
    (i : Fin E.rank) :
    ∃ v : SobolevSpace K M.dim (modelOpen M) 1 p,
      (∀ φ : X M → K, TestOn (modelOpen M) φ →
        (∫ y in (modelOpen M : Set (X M)), v.val (zeroIndex M.dim 1) y * φ y) =
          u.act (liftTest E d (P.center j) i (P.cut j) φ)) ∧
      (∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
        y ∉ cutImage P j → v.val (zeroIndex M.dim 1) y = 0) ∧
      (∀ α, ENNReal.ofReal ‖v.val α‖ ≤
        ∑ n ∈ Finset.range 2, ∑ w : Word M n, weakCost d P p u.act j i w) := by
  classical
  obtain ⟨f, hf, he, hc, hz⟩ := model_derivative j hu i (n := 0) (by decide) Fin.elim0
  choose g hg hge hgc hgz using fun l : Fin M.dim =>
    model_derivative j hu i (n := 1) le_rfl (fun _ => l)
  let v : DerivativeTuple K (modelOpen M) 1 p := WithLp.toLp 1
    (fun α => if h : α = zeroIndex M.dim 1 then hf.toLp f
      else (hg (firstJetCoordinate α h)).toLp (g (firstJetCoordinate α h)))
  have v0 : v (zeroIndex M.dim 1) = hf.toLp f := by simp [v]
  have v1 (l : Fin M.dim) : v (coordinateIndex l) = (hg l).toLp (g l) := by
    simp [v, firstJetCoordinate_coordinate]
  have h0 (φ : X M → K) : partialD (M := M) (n := 0) Fin.elim0 φ = φ := by
    funext y
    simp only [partialD, iteratedFDeriv_zero_apply]
  have hv : v ∈ derivativeGraph K (modelOpen M) 1 p := by
    apply firstJet_mem_of_coordinateWeak
    intro l
    simp only [v0, v1]
    ext φ
    have h1 : partialD (M := M) (n := 1) (fun _ => l) (φ : X M → K) =
        ⇑(testPartialCLM [l] φ) := by
      funext x
      simp only [partialD, iteratedFDeriv_one_apply, testPartial_single_apply, coordinateVector]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      model_pairing j i _ (hg l) (hge l), model_pairing j i _ hf he, h1, h0,
      pow_one, pow_zero, one_mul, neg_one_mul]
  refine ⟨⟨v, hv⟩, ?_, ?_, ?_⟩
  · intro φ hφ
    simp only [v0, ← show (∫ y in (modelOpen M : Set (X M)), f y * φ y) =
        u.act (liftTest E d (P.center j) i (P.cut j) φ) by
          simpa only [h0, pow_zero, one_mul] using he φ hφ]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  · simp only [v0]
    filter_upwards [hz, hf.coeFn_toLp] with x hx heq
    rw [heq]
    exact hx
  · intro α
    have hb {n : ℕ} (hn : n < 2) (w : Word M n) : weakCost d P p u.act j i w ≤
        ∑ k ∈ Finset.range 2, ∑ a : Word M k, weakCost d P p u.act j i a :=
      (Finset.single_le_sum (f := fun a => weakCost d P p u.act j i a)
        (fun _ _ => bot_le) (Finset.mem_univ w)).trans
          (Finset.single_le_sum (f := fun k => ∑ a : Word M k, weakCost d P p u.act j i a)
            (fun _ _ => bot_le) (Finset.mem_range.mpr hn))
    change ENNReal.ofReal ‖v α‖ ≤ _
    simp only [v]
    split
    · rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top, hc]
      exact hb (by decide) _
    · rename_i h
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hg _).eLpNorm_ne_top, hgc]
      exact hb (by decide) _

omit [CompactSpace M] in
theorem model_cases (M : Manifold) :
    modelOpen M = ⊤ ∨ ∃ l : Fin M.dim, modelOpen M = upper l := by
  have hr : range M.model = SmoothManifolds.ModelData.modelSet M.dim M.kind := by
    rw [show (M.model : _ → _) = Subtype.val from funext M.inclusion, Subtype.range_val]
  suffices ∀ (n : ℕ) (k : SmoothManifolds.ModelKind),
      interior (SmoothManifolds.ModelData.modelSet n k) = univ ∨
      ∃ l : Fin n, interior (SmoothManifolds.ModelData.modelSet n k) = ↑(upper l) by
    rcases this M.dim M.kind with h | ⟨l,h⟩
    · exact Or.inl (SetLike.coe_injective ((congrArg interior hr).trans h))
    · exact Or.inr ⟨l, SetLike.coe_injective ((congrArg interior hr).trans h)⟩
  intro n k
  cases k with
  | euclidean => left; simp [SmoothManifolds.ModelData.modelSet]
  | halfSpace =>
    cases n with
    | zero => left; simp [SmoothManifolds.ModelData.modelSet, SmoothManifolds.ModelData.halfSpaceSet]
    | succ n =>
      right
      refine ⟨Fin.last n, ?_⟩
      change interior ((Function.eval (Fin.last n) : (Fin (n+1) → ℝ) → ℝ) ⁻¹' Ici 0) =
        Function.eval (Fin.last n) ⁻¹' Ioi 0
      rw [← (isOpenMap_eval _).preimage_interior_eq_interior_preimage (continuous_apply _), interior_Ici]

omit [CompactSpace M] in
theorem extend_model (v : SobolevSpace K M.dim (modelOpen M) 1 p) :
    ∃ V : SobolevSpace K M.dim ⊤ 1 p,
      V.val (zeroIndex M.dim 1) =ᵐ[volume.restrict (modelOpen M : Set (X M))]
        v.val (zeroIndex M.dim 1) ∧ ‖V‖ ≤ max 1 (reflectionFactor p) * ‖v‖ := by
  revert v
  rcases model_cases M with h | ⟨l, h⟩
  · rw [h]
    intro v
    exact ⟨v, EventuallyEq.rfl, le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)⟩
  · rw [h]
    intro v
    obtain ⟨T, -, he, -, hn, -⟩ := halfSpace_extension K M.dim l p
    exact ⟨T v, he v, (hn v).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

def extensionBound (n : ℕ) (p : ℝ≥0∞) : ℝ≥0 :=
  (max 1 (reflectionFactor p)).toNNReal * Fintype.card (DerivativeIndex n 1)

/-- Whole-space extension of a single partition component. The norm bound
is uniform in the chart and component, including boundary charts. -/
theorem extend_component {u : Sobolev.Distribution E d univ}
    (hu : u ∈ W P 1 p) (i : Fin E.rank) :
    ∃ V : SobolevSpace K M.dim ⊤ 1 p,
      (∀ φ : X M → K, TestOn (localDomain P j) φ →
        (∫ y in localDomain P j, V.val (zeroIndex M.dim 1) y * φ y) =
          u.act (liftTest E d (P.center j) i (P.cut j) φ)) ∧
      (∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
        y ∉ cutImage P j → V.val (zeroIndex M.dim 1) y = 0) ∧
      ENNReal.ofReal ‖V‖ ≤ extensionBound M.dim p *
        ∑ n ∈ Finset.range 2, ∑ w : Word M n, weakCost d P p u.act j i w := by
  obtain ⟨v, he, hz, hcost⟩ := model_graph j hu i
  obtain ⟨V, hv, hnorm⟩ := extend_model v
  refine ⟨V, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [← he φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans (localDomain_subset P j)⟩]
    have hzero : ∀ y ∉ localDomain P j, v.val (zeroIndex M.dim 1) y * φ y = 0 :=
      fun y hy => by rw [image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 y) hy), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (modelOpen M : Set (X M)))
      (fun y hy => hzero y (mt (@localDomain_subset _ _ _ _ P j y) hy)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply integral_congr_ae
    filter_upwards [hv.filter_mono (ae_mono (Measure.restrict_mono
      (localDomain_subset P j) le_rfl))] with y hy
    rw [hy]
  · filter_upwards [hv, hz] with y hy hh
    rw [hy]
    exact hh
  · refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), extensionBound, ENNReal.coe_mul,
      ENNReal.coe_natCast, mul_assoc]
    apply mul_le_mul_right
    change ENNReal.ofReal ‖v.val‖ ≤ _
    rw [PiLp.norm_eq_of_L1, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun α _ => hcost α)

/-- Transfer a whole-space estimate to the global sum of weak costs. -/
theorem transfer_estimate {q : ℝ≥0∞} (hq : 1 ≤ q) (C : ℝ≥0)
    (hC : ∀ V : SobolevSpace K M.dim ⊤ 1 p,
      MemLp (V.val (zeroIndex M.dim 1)) q volume ∧
      eLpNorm (V.val (zeroIndex M.dim 1)) q volume ≤ C * ENNReal.ofReal ‖V‖)
    {u : Sobolev.Distribution E d univ} (hu : u ∈ W P 1 p) :
    u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤
      ((C * extensionBound M.dim p : ℝ≥0) : ℝ≥0∞) * wNorm d P 1 p u.act := by
  apply combine_charts hu hq
  intro a i
  obtain ⟨V, he, -, hn⟩ := extend_component a hu i
  have h0 (φ : X M → K) : partialD (M := M) (n := 0) Fin.elim0 φ = φ := by
    funext y
    simp only [partialD, iteratedFDeriv_zero_apply]
  rw [ENNReal.coe_mul, mul_assoc]
  refine iInf_le_of_le (⇑(V.val (zeroIndex M.dim 1))) ?_
  apply iInf_le_of_le
  · exact (eLpNorm_restrict_le _ _ _ _).trans
      ((hC V).2.trans (mul_le_mul_right hn _))
  · exact ⟨(hC V).1.restrict _, fun φ hφ => by simpa only [h0, pow_zero, one_mul] using he φ hφ⟩

omit [Fact (1 ≤ p)] in
theorem manifold_subcritical (r : ℝ≥0) (hr : 1 ≤ r) (hrn : r < M.dim) :
    ∃ C : ℝ≥0, ∀ u : Sobolev.Distribution E d univ, u ∈ W P 1 r →
      u ∈ W P 0 (Subcritical.criticalExponent M.dim r) ∧
      wNorm d P 0 (Subcritical.criticalExponent M.dim r) u.act ≤ C * wNorm d P 1 r u.act := by
  have : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr⟩
  have hq : 1 ≤ (Subcritical.criticalExponent M.dim r : ℝ≥0∞) := by
    exact_mod_cast P102.Sobolev.one_le_criticalExponent hr hrn
  obtain ⟨A, hA⟩ := Subcritical.whole_space_inequality M.dim r hr hrn
  refine ⟨A * M.dim * extensionBound M.dim r, fun u hu =>
    transfer_estimate hq (A * M.dim) (fun V => ?_) hu⟩
  have hg := Subcritical.weakGradient_eLpNorm_le V
  have hgt : eLpNorm (Subcritical.weakGradient V) r volume ≤ M.dim * ENNReal.ofReal ‖V‖ := by
    convert hg using 2
    exact Measure.restrict_univ.symm
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
  exact ⟨(hA K V).1, (hA K V).2.trans (mul_le_mul_right hgt _)⟩

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open IndexGeometry.GEO12.Sobolev
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {P : Partition E univ}

private theorem lower_on_support {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {μ : Measure (X M)} {S : Set (X M)} (hs : MeasurableSet S) (hμ : μ S < ⊤) :
    ∃ C : ℝ≥0, ∀ f : X M → K, MemLp f p μ → (∀ᵐ x ∂μ, x ∉ S → f x = 0) →
      MemLp f q μ ∧ eLpNorm f q μ ≤ C * eLpNorm f p μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ⟩
  let A := (μ.restrict S) univ ^ (1/q.toReal - 1/p.toReal)
  have ha : A ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_lt_top _ _).ne
    by_cases hp : p = ⊤
    · simp [hp]
    have hq0 := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' (hqp.trans_lt (lt_top_iff_ne_top.mpr hp)).ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hq0 (ENNReal.toReal_mono hp hqp))
  refine ⟨A.toNNReal, ?_⟩
  intro f hf hz
  have he : S.indicator f =ᵐ[μ] f := by
    filter_upwards [hz] with x hx
    by_cases h : x ∈ S
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h f).trans (hx h).symm
  have h := hf.restrict S
  refine ⟨((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
    (h.mono_exponent hqp)).ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ENNReal.coe_toNNReal ha, mul_comm]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp h.aestronglyMeasurable).trans
    (mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _)

variable [CompactSpace M]

/-- Lower the integrability exponent in every derivative simultaneously.
Only the cutoff images need finite volume. -/
theorem manifold_lower (P : Partition E univ) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∃ C : ℝ≥0, ∀ k : ℕ, ∀ u : Sobolev.Distribution E d univ, u ∈ W P k p →
      u ∈ W P k q ∧ wNorm d P k q u.act ≤ C * wNorm d P k p u.act := by
  choose c hc using fun j : Fin P.count =>
    lower_on_support (M := M) (K := K) hq hqp
      (μ := volume.restrict (localDomain P j)) (cutImage_compact P j).measurableSet
      ((Measure.restrict_le_self (s := localDomain P j) (μ := volume) (cutImage P j)).trans_lt
        (cutImage_compact P j).measure_lt_top)
  let C := ∑ j, c j
  refine ⟨C, ?_⟩
  intro k u hu
  suffices H : wNorm d P k q u.act ≤ C * wNorm d P k p u.act from
    ⟨⟨hu.1, hq, H.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2.2)⟩, H⟩
  unfold wNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  obtain ⟨f, hf, he, hcost⟩ := chart_derivative hu j i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) w
  obtain ⟨hfq, hle⟩ := hc j f hf (vanish_of_chart_derivative P j u i w hu.2.1 hf he)
  have hj : c j ≤ C := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)
  rw [← hcost]
  exact iInf_le_of_le f (iInf_le_of_le ⟨hfq, he⟩
    (hle.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hj) _)))

open ExpandedFA.Sobolev

theorem manifold_critical_high (P : Partition E univ) (hd : 2 ≤ M.dim)
    (q : ℝ≥0) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ u : Sobolev.Distribution E d univ, u ∈ W P 1 M.dim →
      u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤ C * wNorm d P 1 M.dim u.act := by
  obtain ⟨r, hr, hrn, hqr⟩ := Subcritical.choose_subcritical_exponent hd q hq
  obtain ⟨A, hA⟩ := manifold_lower (d := d) P (p := M.dim) (q := r)
    (by exact_mod_cast hr) (by exact_mod_cast hrn.le)
  obtain ⟨B, hB⟩ := manifold_subcritical (d := d) (P := P) r hr hrn
  obtain ⟨C, hC⟩ := manifold_lower (d := d) P (p := Subcritical.criticalExponent M.dim r)
    (q := q) (by exact_mod_cast hq) (by exact_mod_cast hqr)
  refine ⟨C * (B * A), ?_⟩
  intro u hu
  obtain ⟨hau, ha⟩ := hA 1 u hu
  obtain ⟨hbu, hb⟩ := hB u hau
  obtain ⟨hcu, hc⟩ := hC 0 u hbu
  simp only [ENNReal.coe_mul, mul_assoc]
  exact ⟨hcu, hc.trans (mul_le_mul_right (hb.trans (mul_le_mul_right ha _)) _)⟩


open ExpandedFA.Distributions ExpandedFA.Sobolev.OneDimensional

private theorem one_bound_interval (v : SobolevSpace K 1 ⊤ 1 1)
    (r : ℝ) (hr : 1 ≤ r) :
    let I : Opens ℝ := ⟨Ioo (-r) r, isOpen_Ioo⟩
    eLpNorm (v.val (zeroIndex 1 1)) ⊤ (volume.restrict (lineDomain I : Set (Domain 1))) ≤
      ENNReal.ofReal (2 * ‖v‖) := by
  intro I
  let w : W1p K I 1 := C1Extension.restrictSobolev le_top v
  obtain ⟨f, hf⟩ := representative_existence K I ordConnected_Ioo 1 w
  have ht := finite_interval_essential_supremum K (-r) r (by linarith) 1 w f hf
  have he : (baseLp w : Domain 1 → K) =ᵐ[volume.restrict (lineDomain I : Set (Domain 1))]
      (v.val (zeroIndex 1 1)) := C1Extension.restrictSobolev_coe le_top v (zeroIndex 1 1)
  rw [← eLpNorm_congr_ae he]
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [reciprocalExponent, ENNReal.toReal_one, div_one,
    Real.rpow_neg_one, sub_self, Real.rpow_zero, one_mul]
  have hw : ‖w‖ ≤ ‖v‖ := C1Extension.restrictSobolev_norm_le le_top v
  have hb : ‖baseLp w‖ ≤ ‖w‖ := PiLp.norm_apply_le w.val _
  have hd : ‖derivativeLp w‖ ≤ ‖w‖ := PiLp.norm_apply_le w.val _
  have hlen : (r - -r)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  rw [two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hlen).trans (hb.trans hw)) (hd.trans hw)

theorem one_bound (v : SobolevSpace K 1 ⊤ 1 1) :
    MemLp (v.val (zeroIndex 1 1)) ⊤ volume ∧
    eLpNorm (v.val (zeroIndex 1 1)) ⊤ volume ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  let f := (v.val (zeroIndex 1 1) : Domain 1 → K)
  have hm := (Lp.memLp (v.val (zeroIndex 1 1))).aestronglyMeasurable
  change AEStronglyMeasurable f (volume.restrict univ) at hm
  rw [Measure.restrict_univ] at hm
  have ha : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ (lineDomain
      (⟨Ioo (-(n+1 : ℝ)) (n+1) , isOpen_Ioo⟩ : Opens ℝ) : Set (Domain 1)) →
      ‖f x‖ₑ ≤ ENNReal.ofReal (2 * ‖v‖) := by
    intro n
    rw [← ae_restrict_iff' (lineDomain _).isOpen.measurableSet]
    have ht := one_bound_interval v (n+1) (by simp)
    dsimp only at ht
    rw [eLpNorm_exponent_top hm.restrict] at ht
    exact (enorm_ae_le_eLpNormEssSup f _).mono fun x hx => hx.trans ht
  have hb : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ENNReal.ofReal (2 * ‖v‖) := by
    filter_upwards [ae_all_iff.mpr ha] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x 0|
    exact hx n (abs_lt.mp (by linarith : |x 0| < n + 1))
  have h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal (2 * ‖v‖) := by
    rw [eLpNorm_exponent_top hm]
    exact essSup_le_of_ae_le _ hb
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top,
    by simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h⟩


theorem manifold_critical_one (P : Partition E univ) (hd : M.dim = 1)
    (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ u : Sobolev.Distribution E d univ, u ∈ W P 1 1 →
      u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤ C * wNorm d P 1 1 u.act := by
  have hC : ∀ V : SobolevSpace K M.dim ⊤ 1 1,
      MemLp (V.val (zeroIndex M.dim 1)) ⊤ volume ∧
      eLpNorm (V.val (zeroIndex M.dim 1)) ⊤ volume ≤
        ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖V‖ := by
    rw [hd, ENNReal.coe_ofNat]
    exact one_bound
  obtain ⟨B, hB⟩ := manifold_lower (d := d) P hq le_top
  refine ⟨B * (2 * extensionBound M.dim 1), ?_⟩
  intro u hu
  obtain ⟨hv, he⟩ := transfer_estimate le_top 2 hC hu
  obtain ⟨hw, hb⟩ := hB 0 u hv
  rw [ENNReal.coe_mul, mul_assoc]
  exact ⟨hw, hb.trans (mul_le_mul_right he _)⟩

/-- The global quantitative W¹ᵖ to W⁰ᑫ embedding, using the derivative
and partition conventions of GEO-12. -/
theorem manifold_estimate (P : Partition E univ) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqt : q < ⊤)
    (hexp : (1 < p ∧ p < M.dim ∧ q = M.dim * p / (M.dim - p)) ∨ p = M.dim) :
    ∃ C : ℝ≥0, ∀ u : Sobolev.Distribution E d univ, u ∈ W P 1 p →
      u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤ C * wNorm d P 1 p u.act := by
  rcases hexp with ⟨-, hpn, rfl⟩ | rfl
  · have hp' : p ≠ ⊤ := (hpn.trans (ENNReal.natCast_lt_top _)).ne
    lift p to ℝ≥0 using hp'
    have h : p < M.dim := by exact_mod_cast hpn
    have he : (Subcritical.criticalExponent M.dim p : ℝ≥0∞) =
        M.dim * (p : ℝ≥0∞) / (M.dim - (p : ℝ≥0∞)) := by
      rw [Subcritical.criticalExponent, ENNReal.coe_div (tsub_pos_of_lt h).ne',
        ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_natCast]
    rw [← he]
    exact manifold_subcritical p (by exact_mod_cast hp) h
  · have hd : 1 ≤ M.dim := by exact_mod_cast hp
    by_cases h : M.dim = 1
    · rw [h, Nat.cast_one]
      exact manifold_critical_one P h q hq
    lift q to ℝ≥0 using hqt.ne
    exact manifold_critical_high P (by omega) q (by exact_mod_cast hq)

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open IndexGeometry.GEO12.Sobolev ExpandedFA.Sobolev ExpandedFA.Distributions
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {P : Partition E univ} {p : ℝ≥0∞} [Fact (1 ≤ p)]


open ExpandedFA.P1

/-- Local Rellich extraction for finitely many whole-space extensions,
retaining weak convergence of the entire first derivative graphs. -/
theorem finite_rellich {n : ℕ} {J : Type} [Fintype J] (hp : p ≠ ⊤)
    (S : J → Set (Domain n)) (hs : ∀ a, IsCompact (S a))
    (V : ℕ → J → SobolevSpace K n ⊤ 1 p) (hb : Bornology.IsBounded (range V)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    (∃ f : ∀ a, Lp K p (volume.restrict (S a)), ∀ a,
      Tendsto (fun m => lpRestrict p volume (S a) (Rellich.wholeUnderlying (V (σ m) a)))
        atTop (𝓝 (f a))) ∧
    (1 < p → ∃ v : J → SobolevSpace K n ⊤ 1 p,
      ∀ L : (J → SobolevSpace K n ⊤ 1 p) →L[K] K,
        Tendsto (fun m => L (V (σ m))) atTop (𝓝 (L v))) := by
  let X := J → SobolevSpace K n ⊤ 1 p
  let A (a : J) := range (fun m => V m a)
  have hA (a : J) : Bornology.IsBounded (A a) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (norm_le_pi_norm (V m) a).trans (hB _ (mem_range_self m))
  have hc := isCompact_pi_infinite (fun a => Rellich.local_lp_compactness K n p hp
    (A a) (hA a) (S a) (hs a).measurableSet (hs a).isBounded)
  let F (m : ℕ) (a : J) := lpRestrict p volume (S a) (Rellich.wholeUnderlying (V m a))
  obtain ⟨f, -, σ, hσ, ht⟩ := hc.tendsto_subseq (x := F)
    (fun m a => subset_closure ⟨V m a, mem_range_self m, rfl⟩)
  by_cases h : 1 < p
  · have hR : Function.Surjective (NormedSpace.inclusionInDoubleDual K X) :=
      finitePi_reflexive fun _ => sobolev_reflexive K n ⊤ 1 p h (lt_top_iff_ne_top.mpr hp)
    have : CompleteSpace (SobolevSpace K n ⊤ 1 p) := sobolev_complete K n ⊤ 1 p
    obtain ⟨τ, hτ, v, hv⟩ := C14WeakSubsequence.reflexive_weak_subsequence K X hR
      (V ∘ σ) (hb.subset (range_comp_subset_range _ _))
    refine ⟨σ ∘ τ, hσ.comp hτ, ⟨f, tendsto_pi_nhds.mp (ht.comp hτ.tendsto_atTop)⟩,
      fun _ => ⟨v, ?_⟩⟩
    rw [dualPairTopology_evaluation K _, nhds_iInf] at hv
    simp only [tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def] at hv
    exact hv
  · exact ⟨σ, hσ, ⟨f, tendsto_pi_nhds.mp ht⟩, fun hp' => (h hp').elim⟩

theorem chart_rellich [CompactSpace M] (hp : p ≠ ⊤)
    (u : ℕ → Sobolev.Distribution E d univ) (hu : ∀ m, u m ∈ W P 1 p)
    (hb : ∃ B : ℝ≥0, ∀ m, wNorm d P 1 p (u m).act ≤ B) :
    let J := Fin P.count × Fin E.rank
    ∃ (V : ℕ → J → SobolevSpace K M.dim ⊤ 1 p) (σ : ℕ → ℕ), StrictMono σ ∧
    (∀ m a, ∀ φ : X M → K, TestOn (localDomain P a.1) φ →
      (∫ y in localDomain P a.1, (V m a).val (zeroIndex M.dim 1) y * φ y) =
        (u m).act (liftTest E d (P.center a.1) a.2 (P.cut a.1) φ)) ∧
    (∀ m a, ∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
      y ∉ cutImage P a.1 → (V m a).val (zeroIndex M.dim 1) y = 0) ∧
    (∃ f : ∀ a : J, Lp K p (volume.restrict (cutImage P a.1)), ∀ a,
      Tendsto (fun m => lpRestrict p volume (cutImage P a.1)
        (Rellich.wholeUnderlying (V (σ m) a))) atTop (𝓝 (f a))) ∧
    (1 < p → ∃ v : J → SobolevSpace K M.dim ⊤ 1 p,
      ∀ L : (J → SobolevSpace K M.dim ⊤ 1 p) →L[K] K,
        Tendsto (fun m => L (V (σ m))) atTop (𝓝 (L v))) := by
  intro J
  choose V he hz hn using fun m (a : J) => extend_component a.1 (hu m) a.2
  obtain ⟨B, hB⟩ := hb
  have hbound : Bornology.IsBounded (range V) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨↑(extensionBound M.dim p * B), ?_⟩
    rintro _ ⟨m, rfl⟩
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    rw [← ENNReal.ofReal_le_coe, ENNReal.coe_mul]
    apply (hn m a).trans
    apply mul_le_mul_right
    apply le_trans _ (hB m)
    unfold wNorm
    exact (Finset.single_le_sum (f := fun i => ∑ n ∈ Finset.range 2, ∑ w : Word M n,
      weakCost d P p (u m).act a.1 i w) (fun _ _ => bot_le) (Finset.mem_univ a.2)).trans
        (Finset.single_le_sum (f := fun j => ∑ i, ∑ n ∈ Finset.range 2, ∑ w : Word M n,
          weakCost d P p (u m).act j i w) (fun _ _ => bot_le) (Finset.mem_univ a.1))
  obtain ⟨σ, hσ, hf, hv⟩ := finite_rellich hp (fun a : J => cutImage P a.1)
    (fun a => cutImage_compact P a.1) V hbound
  exact ⟨V, σ, hσ, he, hz, hf, hv⟩


/-- The homogeneous whole-space Morrey estimate also controls the
supremum via the Lp norm on each translated unit ball. -/
private theorem morrey_sup {n : ℕ} (V : SobolevSpace K n ⊤ 1 p)
    {f : Domain n → K} (hf : Morrey.Represents V f)
    {α H : ℝ} (ha : 0 ≤ α) (hh : 0 ≤ H)
    (h : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ α) (x : Domain n) :
    ‖f x‖ ≤ ‖V‖ / (volume (Metric.ball (0 : Domain n) 1) ^ (1 / p.toReal)).toReal + H := by
  let S := Metric.ball x 1
  let μ := (volume : Measure (Domain n)).restrict S
  have : IsFiniteMeasure μ := ⟨by
    simp [μ, S]⟩
  have hn : μ ≠ 0 := by
    simp [μ, S, Measure.restrict_eq_zero]
  let g := lpRestrict p volume S (Rellich.wholeUnderlying V)
  have hg : ‖g‖ ≤ ‖V‖ := (norm_lpRestrict_le _ _).trans
    ((Rellich.wholeUnderlying_norm V).le.trans (PiLp.norm_apply_le V.val _))
  have hr : Rellich.wholeUnderlying V =ᵐ[volume] f := by
    apply (Rellich.wholeUnderlying_coe V).trans
    simpa [Morrey.Represents] using hf
  have hb : ∀ᵐ y ∂μ, ‖f x‖ ≤ ‖g y‖ + H := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball),
      lpRestrict_representative S (Rellich.wholeUnderlying V), ae_restrict_of_ae hr]
      with y hy he he'
    have hd := Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.mp hy).le ha
    rw [Real.one_rpow] at hd
    have hd' := (h y x).trans (mul_le_of_le_one_right hh hd)
    rw [show g y = f y from he.trans he']
    exact (norm_le_norm_add_norm_sub (f y) (f x)).trans (add_le_add le_rfl hd')
  have ht := Rellich.norm_le_of_ae_bound μ hn g (f x) H hb
  rw [show μ univ = volume (Metric.ball (0 : Domain n) 1) by
    simp [μ, S, Measure.addHaar_ball_center volume x 1]] at ht
  exact ht.trans (add_le_add (div_le_div_of_nonneg_right hg ENNReal.toReal_nonneg) le_rfl)

theorem morrey_full (M : Manifold) (K : Type) [RCLike K] (hp : (M.dim : ℝ≥0∞) < p) :
    ∃ A : ℝ≥0, ∀ V : SobolevSpace K M.dim ⊤ 1 p,
      ∃ f : X M → K, Continuous f ∧ Morrey.Represents V f ∧
        ∀ (D : Set (X M)) (g : X M → K), EqOn g f D →
        holderCost D 0 (Morrey.exponent M.dim p) g ≤ A * ENNReal.ofReal ‖V‖ := by
  obtain ⟨C, hC, h⟩ := Morrey.whole_space K M.dim p hp
  let α := Morrey.exponent M.dim p
  let B := C * Fintype.card (Morrey.GradientIndex M.dim) * (M.dim : ℝ) ^ α
  let b := (volume (Metric.ball (0 : X M) 1) ^ (1 / p.toReal)).toReal
  have ha : 0 ≤ α := (Morrey.exponent_pos hp).le
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨(b⁻¹ + B + B).toNNReal, ?_⟩
  intro V
  obtain ⟨f, hf, hr, hdiff⟩ := h V
  have he (x y : X M) : ‖f x - f y‖ ≤ B * ‖V‖ * dist x y ^ α := by
    refine (hdiff x y).trans ?_
    rw [dist_eq_norm]
    have hc := mul_le_mul_of_nonneg_left (Morrey.gradientNorm_le V) hC
    have ht := Real.rpow_le_rpow (show 0 ≤ Morrey.euclideanNorm (x-y) from norm_nonneg _)
      (Morrey.euclideanNorm_le (x-y)) ha
    refine (mul_le_mul hc ht (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
    unfold B
    exact le_of_eq (by unfold α; ring)
  refine ⟨f, hf, hr, ?_⟩
  intro D g hgf
  have hv := morrey_sup V hr ha (mul_nonneg hB (norm_nonneg _)) he
  have hsum : (↑(b⁻¹ + B + B).toNNReal : ℝ≥0∞) * ENNReal.ofReal ‖V‖ =
      ENNReal.ofReal (‖V‖ / b + B * ‖V‖) + ENNReal.ofReal (B * ‖V‖) := by
    change ENNReal.ofReal (b⁻¹ + B + B) * _ = _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  unfold holderCost
  simp only [Nat.zero_add, Finset.sum_range_one, norm_iteratedFDerivWithin_zero]
  apply add_le_add
  · refine iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal ?_
    rw [hgf hx]
    exact hv x
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y =>
      iSup_le fun hy => iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
    rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero, hgf hx, hgf hy,
      dist_eq_norm (f x) (f y)]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).mpr (he x y)


/-- Simultaneous continuous representatives of the localized components,
including an estimate for any section whose coordinates agree with them. -/
theorem chart_morrey [CompactSpace M] (P : Partition E univ) (hp : (M.dim : ℝ≥0∞) < p) :
    let α := if p = ⊤ then 1 else 1 - M.dim / p.toReal
    ∃ C : ℝ≥0, ∀ u : Sobolev.Distribution E d univ, u ∈ W P 1 p →
      ∃ F : Fin P.count → Fin E.rank → X M → K,
        (∀ j i, Continuous (F j i)) ∧
        (∀ j i, ∀ φ : X M → K, TestOn (localDomain P j) φ →
          (∫ y in localDomain P j, F j i y * φ y) =
            u.act (liftTest E d (P.center j) i (P.cut j) φ)) ∧
        (∀ j i, ∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
          y ∉ cutImage P j → F j i y = 0) ∧
        ∀ v : Field E, (∀ j i, EqOn (component P v j i) (F j i) (domain E (P.center j) univ)) →
          v ∈ Holder P 0 α ∧ holderNorm P 0 α v ≤ C * wNorm d P 1 p u.act := by
  intro α
  have ha : α = Morrey.exponent M.dim p := by
    by_cases ht : p = ⊤ <;> simp [α, ht, Morrey.exponent]
  rw [ha]
  obtain ⟨A, hA⟩ := morrey_full M K hp
  refine ⟨A * extensionBound M.dim p, ?_⟩
  intro u hu
  choose V he hz hn using fun j i => extend_component j hu i
  choose F hF hr hk using fun j i => hA (V j i)
  have hf (j i) : (V j i).val (zeroIndex M.dim 1) =ᵐ[volume] F j i := by
    simpa [Morrey.Represents] using hr j i
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro j i φ hφ
    rw [← he j i φ hφ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := localDomain P j) (hf j i)] with y hy
    rw [hy]
  · intro j i
    filter_upwards [hz j i, ae_restrict_of_ae (s := (modelOpen M : Set (X M))) (hf j i)]
      with y hy heq
    rw [← heq]
    exact hy
  intro v hv
  have hb : holderNorm P 0 (Morrey.exponent M.dim p) v ≤
      ((A * extensionBound M.dim p : ℝ≥0) : ℝ≥0∞) * wNorm d P 1 p u.act := by
    unfold holderNorm wNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hk j i _ _ (hv j i)).trans (mul_le_mul_right (hn j i) _)
  refine ⟨⟨isOpen_univ, Morrey.exponent_pos hp, sub_le_self _ (by positivity),
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2.2), ?_⟩, hb⟩
  intro j i
  exact contDiffOn_zero.mpr ((hF j i).continuousOn.congr (hv j i))

/-- Approximate a localized component, up to the genuine boundary, by
ambient smooth functions. Convergence is in the entire derivative graph. -/
theorem chart_density [CompactSpace M] (hp : p ≠ ⊤)
    {u : Sobolev.Distribution E d univ} (hu : u ∈ W P 1 p) (j : Fin P.count) (i : Fin E.rank) :
    ∃ (V : SobolevSpace K M.dim ⊤ 1 p) (v : ℕ → SobolevSpace K M.dim ⊤ 1 p)
      (f : ℕ → X M → K),
      (∀ φ : X M → K, TestOn (localDomain P j) φ →
        (∫ y in localDomain P j, V.val (zeroIndex M.dim 1) y * φ y) =
          u.act (liftTest E d (P.center j) i (P.cut j) φ)) ∧
      (∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
        y ∉ cutImage P j → V.val (zeroIndex M.dim 1) y = 0) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧
        (v n).val (zeroIndex M.dim 1) =ᵐ[volume] f n) ∧
      Tendsto v atTop (𝓝 V) := by
  obtain ⟨V, he, hz, -⟩ := extend_component j hu i
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (Smoothing.smooth_density K M.dim ⊤ 1 p hp V)
  choose f hf hrep using hv
  refine ⟨V, v, f, he, hz, ?_, ht⟩
  intro n
  exact ⟨by simpa only [Opens.coe_top, contDiffOn_univ] using hf n, by simpa using hrep n⟩


open scoped ContDiff

/-- A second cutoff is one on the support of the first and keeps
approximations away from artificial chart edges. -/
theorem second_cutoff [CompactSpace M] (P : Partition E univ) (j : Fin P.count) :
    ∃ χ : M → ℝ, ScalarOn M univ χ ∧ tsupport χ ⊆ patch E (P.center j) ∧
      ∀ x ∈ tsupport (P.cut j), χ x = 1 := by
  have ho : IsOpen (patch E (P.center j)) :=
    (isOpen_extChartAt_source _).inter (E.opened _)
  obtain ⟨V, hV, hs, hc⟩ := normal_exists_closure_subset
    (isClosed_tsupport (P.cut j)) ho (P.subordinate j)
  obtain ⟨χ, hχ, -, he, h1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := M.model) (n := ⊤) hV (isClosed_tsupport (P.cut j)) hs
  exact ⟨χ, hχ.contMDiffOn, by rwa [tsupport, he], fun x hx => (h1 x).mp hx⟩

def insertComponent (E : SmoothBundle M K) (a : M) (i : Fin E.rank)
    (χ : M → ℝ) (f : X M → K) : Field E :=
  fun x => ((χ x : K) * f (chart a x)) • (E.coord a x).symm (Pi.single i 1)

theorem insertComponent_smooth (a : M) (i : Fin E.rank)
    {χ : M → ℝ} (hχ : ScalarOn M univ χ) (hs : tsupport χ ⊆ patch E a)
    {f : X M → K} (hf : ContDiff ℝ ∞ f) :
    E.SectionOn univ (insertComponent E a i χ f) := by
  intro b l x hx
  by_cases h : x ∈ tsupport χ
  · have hc := hs h
    have hc' := hc.1
    rw [chart, extChartAt_source] at hc'
    have hu := (RCLike.ofRealCLM (K := K)).contDiff.contMDiff.comp
      (contMDiffOn_univ.mp hχ)
    have hv := hf.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hc')
    have ht := (E.transition b a (Pi.single i 1) l).contMDiffAt
      (((E.opened b).inter (E.opened a)).mem_nhds ⟨hx.2, hc.2⟩)
    simp only [insertComponent, map_smul, Pi.smul_apply, smul_eq_mul]
    have hmul : ContDiff ℝ ∞ (fun z : K × K => z.1 * z.2) := contDiff_fst.mul contDiff_snd
    have hprod := hmul.contMDiff.contMDiffAt.comp x ((hu x).prodMk_space hv)
    exact (hmul.contMDiff.contMDiffAt.comp x (hprod.prodMk_space ht)).contMDiffWithinAt
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport χ)ᶜ from h)] with y hy
    simp [insertComponent, image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy)]

def synthesize (P : Partition E univ) (χ : Fin P.count → M → ℝ)
    (f : Fin P.count → Fin E.rank → X M → K) : Field E :=
  fun x => ∑ j, ∑ i, insertComponent E (P.center j) i (χ j) (f j i) x

theorem synthesize_smooth (P : Partition E univ) {χ : Fin P.count → M → ℝ}
    (hχ : ∀ j, ScalarOn M univ (χ j)) (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    {f : Fin P.count → Fin E.rank → X M → K} (hf : ∀ j i, ContDiff ℝ ∞ (f j i)) :
    E.SectionOn univ (synthesize P χ f) := by
  intro a l
  unfold ScalarOn
  simp only [synthesize, map_sum, Finset.sum_apply]
  exact contMDiffOn_finsetSum fun j _ => contMDiffOn_finsetSum fun i _ =>
    insertComponent_smooth _ i (hχ j) (hs j) (hf j i) a l

theorem synthesize_components (P : Partition E univ) {χ : Fin P.count → M → ℝ}
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    (v : Field E) : synthesize P χ (component P v) = v := by
  funext x
  have h (j : Fin P.count) :
      ∑ i, insertComponent E (P.center j) i (χ j) (component P v j i) x =
        (P.cut j x : K) • v x := by
    by_cases hc : x ∈ tsupport (χ j)
    · have hinv := (chart (P.center j)).left_inv (hs j hc).1
      have hmul : (χ j x : K) * (P.cut j x : K) = (P.cut j x : K) := by
        by_cases hcut : x ∈ tsupport (P.cut j)
        · simp [h1 j x hcut]
        · simp [image_eq_zero_of_notMem_tsupport hcut]
      apply (E.coord (P.center j) x).injective
      simp only [insertComponent, component, hinv, map_sum, map_smul,
        LinearEquiv.apply_symm_apply, ← mul_assoc, hmul]
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
      exact Or.inl (congrArg (fun y => E.coord (P.center j) y (v y) l) hinv)
    · have hzero := image_eq_zero_of_notMem_tsupport hc
      have hcut : x ∉ tsupport (P.cut j) := fun hx => zero_ne_one (hzero.symm.trans (h1 j x hx))
      simp [insertComponent, hzero, image_eq_zero_of_notMem_tsupport hcut]
  simp only [synthesize, h, ← Finset.sum_smul, ← RCLike.ofReal_sum, P.unity x (mem_univ _),
    RCLike.ofReal_one, one_smul]


section Measurable

local instance manifoldMeas (N : Manifold) : MeasurableSpace N := borel N
local instance manifoldBorel (N : Manifold) : BorelSpace N := ⟨rfl⟩

/- A total measurable version agrees with the chart throughout its source. -/
open scoped Classical
def totalChart (a : M) : M → X M :=
  (chart a).source.piecewise (chart a) (fun _ => 0)

theorem totalChart_measurable (a : M) : Measurable (totalChart a) :=
  (continuousOn_extChartAt a).measurable_piecewise continuousOn_const
    (isOpen_extChartAt_source a).measurableSet

theorem insertComponent_measurable (ν : DensityMeasure d) (a : M) (i : Fin E.rank)
    {χ : M → ℝ} (hχ : ScalarOn M univ χ) (hs : tsupport χ ⊆ patch E a)
    {f : X M → K} (hf : StronglyMeasurable f) :
    MeasSection ν univ (insertComponent E a i χ f) := by
  classical
  intro b l
  have h := insertComponent_smooth a i hχ hs (contDiff_const (c := (1 : K))) b l
  have ht := h.continuousOn.aestronglyMeasurable (μ := ν.μ)
    (MeasurableSet.inter MeasurableSet.univ (E.opened b).measurableSet)
  apply (((hf.comp_measurable (totalChart_measurable a)).aestronglyMeasurable).mul ht).congr
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport χ
  · have he : totalChart a x = chart a x := piecewise_eq_of_mem _ _ _ (hs hx).1
    simp only [Pi.mul_apply, Function.comp_apply, he, insertComponent, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  · simp [insertComponent, image_eq_zero_of_notMem_tsupport hx]

theorem synthesize_measurable (ν : DensityMeasure d) (P : Partition E univ)
    {χ : Fin P.count → M → ℝ} (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    {f : Fin P.count → Fin E.rank → X M → K} (hf : ∀ j i, StronglyMeasurable (f j i)) :
    MeasSection ν univ (synthesize P χ f) := by
  intro a l
  simp only [synthesize, map_sum, Finset.sum_apply]
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact insertComponent_measurable ν _ i (hχ j) (hs j) (hf j i) a l

end Measurable

end IndexGeometry.GEO12.WeakEmbedding

namespace IndexGeometry.GEO12.WeakEmbedding
open IndexGeometry.GEO12.Sobolev Bundle
open scoped ContDiff
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M}


open scoped Classical in
def coordinateFrame (a x : M) : Frame M x :=
  let e := trivializationAt (X M) (TangentSpace M.model) a
  let b := Pi.basisFun ℝ (Fin M.dim)
  if hx : x ∈ e.baseSet then b.map (e.linearEquivAt (R := ℝ) x hx).symm else b

theorem coordinateFrame_smooth (a : M) : FrameOn M (chart a).source (coordinateFrame a) := by
  intro i
  let e := trivializationAt (X M) (TangentSpace M.model) a
  rw [chart, extChartAt_source]
  apply (e.contMDiffOn_section_baseSet_iff (IB := M.model) (n := ∞)
    (s := fun x => coordinateFrame a x i)).mpr
  apply (contMDiffOn_const (c := Pi.basisFun ℝ (Fin M.dim) i)).congr
  intro x hx
  change e.linearEquivAt (R := ℝ) x hx (coordinateFrame a x i) = _
  unfold coordinateFrame
  dsimp only
  erw [dite_eq_left hx, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

theorem rho_eq_frame (d : PositiveDensity M) (a x : M) (hx : x ∈ (chart a).source) :
    rho d a x = d.value x (coordinateFrame a x) := by
  classical
  let e := trivializationAt (X M) (TangentSpace M.model) a
  have h : x ∈ e.baseSet := by rwa [chart, extChartAt_source] at hx
  let b := Pi.basisFun ℝ (Fin M.dim)
  let L := e.linearEquivAt (R := ℝ) x h
  have hdet : ((coordinateFrame a x).toMatrix b).det =
      (tangentCoordChange M.model x a x).toLinearMap.det := by
    unfold coordinateFrame
    dsimp only
    erw [dite_eq_left h, Module.Basis.toMatrix_map, ← LinearMap.det_toMatrix b]
    apply congrArg Matrix.det
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have hne : ((coordinateFrame a x).toMatrix b).det ≠ 0 := by
    have hL : (tangentCoordChange M.model x a x).toLinearMap = L.toLinearMap := by
      ext y i
      rfl
    erw [hdet, hL, ← LinearMap.det_toMatrix b]
    exact (L.isUnit_det b b).ne_zero
  unfold rho
  rw [← hdet, d.change x (coordinateFrame a x) b]
  exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr hne)

theorem rho_positive (d : PositiveDensity M) (a x : M) (hx : x ∈ (chart a).source) :
    0 < rho d a x := by
  rw [rho_eq_frame d a x hx]
  exact d.positive _ _

theorem rho_smooth (d : PositiveDensity M) (a : M) :
    ScalarOn M (chart a).source (rho d a) :=
  (d.smooth _ (isOpen_extChartAt_source a) _ (coordinateFrame_smooth a)).congr
    (fun x hx => rho_eq_frame d a x hx)


/- Chart expression of a test supported in the patch. -/
open scoped Classical in
def testCoord (E : SmoothBundle M K) (a : M) (b : M → K) : X M → K :=
  (domain E a (univ ∩ M.model.interior M)).indicator (b ∘ (chart a).symm)

theorem testCoord_on_source {a : M} {b : M → K}
    (hb : ∀ x, b x ≠ 0 → x ∈ patch E a ∩ (univ ∩ M.model.interior M))
    (x : M) (hx : x ∈ (chart a).source) :
    testCoord E a b (chart a x) = b x := by
  classical
  by_cases h : chart a x ∈ domain E a (univ ∩ M.model.interior M)
  · rw [testCoord, indicator_of_mem h, Function.comp_apply, (chart a).left_inv hx]
  rw [testCoord, indicator_of_notMem h]
  exact (not_ne_iff.mp (fun hn => h ⟨x, hb x hn, rfl⟩)).symm

theorem testCoord_test {a : M} {b : M → K} {L : Set M} (hc : IsCompact L)
    (hs : L ⊆ patch E a ∩ (univ ∩ M.model.interior M))
    (hb : ∀ x, b x ≠ 0 → x ∈ L) (hd : ScalarOn M (patch E a) b) :
    TestOn (domain E a (univ ∩ M.model.interior M)) (testCoord E a b) := by
  let D := domain E a (univ ∩ M.model.interior M)
  have ho : IsOpen D := domain_open isOpen_univ _
  have hL : IsCompact (chart a '' L) := hc.image_of_continuousOn
    ((continuousOn_extChartAt a).mono fun _ hx => (hs hx).1.1)
  have hsub : tsupport (testCoord E a b) ⊆ chart a '' L := by
    apply closure_minimal _ hL.isClosed
    intro y hy
    have hD : y ∈ D := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    obtain ⟨x, hx, rfl⟩ := hD
    refine ⟨x, hb x ?_, rfl⟩
    exact (testCoord_on_source (fun z hz => hs (hb z hz)) x hx.1.1) ▸
      (show testCoord E a b (chart a x) ≠ 0 from hy)
  have hD : tsupport (testCoord E a b) ⊆ D := hsub.trans (image_mono hs)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hD⟩
  intro y
  by_cases hy : y ∈ D
  · have hm : MapsTo (chart a).symm D (patch E a) := by
      rintro _ ⟨x,hx,rfl⟩
      rw [(chart a).left_inv hx.1.1]; exact hx.1
    have ht : D ⊆ (chart a).target := by
      rintro _ ⟨x,hx,rfl⟩
      exact (chart a).map_source hx.1.1
    have hcomp := hd.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono ht) hm
    apply ((contMDiffOn_iff_contDiffOn.mp hcomp).contDiffAt (ho.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  · apply (contDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
    filter_upwards [
      (isClosed_tsupport (testCoord E a b)).isOpen_compl.mem_nhds
        (show y ∈ (tsupport (testCoord E a b))ᶜ from mt (@hD y) hy)] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

section ChangeOfVariables
attribute [local instance] manifoldMeas manifoldBorel

/-- Pair an Lp component with a scalar test supported in the interior
of the patch, pulling back the prescribed density only once. -/
theorem integrate_component (ν : DensityMeasure d) (a : M)
    {b : M → K} {L : Set M} (hc : IsCompact L)
    (hs : L ⊆ patch E a ∩ (univ ∩ M.model.interior M))
    (hb : ∀ x, b x ≠ 0 → x ∈ L) (hd : ScalarOn M (patch E a) b)
    (hr : ScalarOn M (patch E a) (fun x => rho d a x • b x))
    {g : X M → K} (hg : StronglyMeasurable g) (hgi : LocallyIntegrable g volume) :
    Integrable (fun x => g (chart a x) * b x) ν.μ ∧
    (∫ x, g (chart a x) * b x ∂ν.μ) =
      ∫ y in domain E a (univ ∩ M.model.interior M),
        g y * testCoord E a (fun x => rho d a x • b x) y := by
  let D := domain E a (univ ∩ M.model.interior M)
  let c := chart a
  let r := fun y => ENNReal.ofReal (rho d a (c.symm y))
  let H := fun y => g y * testCoord E a b y
  let G := fun y => g y * testCoord E a (fun x => rho d a x • b x) y
  let F := fun x => g (chart a x) * b x
  have ht : MeasurableSet c.target := by
    unfold c chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hρ : AEMeasurable r (volume.restrict c.target) := by
    apply ContinuousOn.aemeasurable _ ht
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth d a).continuousOn.comp (continuousOn_extChartAt_symm a) c.mapsTo_symm)
  have htb := testCoord_test hc hs hb hd
  have htr := testCoord_test hc hs (fun x h => hb x (fun hx => h (by simp [hx]))) hr
  have hm : StronglyMeasurable H := hg.mul htb.1.continuous.stronglyMeasurable
  have he : (fun y => (r y).toReal • H y) =ᵐ[volume.restrict c.target] G := by
    filter_upwards [ae_restrict_mem ht] with y hy
    dsimp only [r, H, G]
    rw [ENNReal.toReal_ofReal (rho_positive d a _ (c.map_target hy)).le]
    classical
    by_cases h : y ∈ D <;> unfold D at h
    · simp only [c, testCoord, indicator_of_mem h, Function.comp_apply, mul_smul_comm]
    · simp only [testCoord, indicator_of_notMem h, mul_zero, smul_zero]
  have hi : Integrable G volume :=
    hgi.integrable_smul_right_of_hasCompactSupport htr.1.continuous htr.2.1
  have hmap : Integrable H (Measure.map c (ν.μ.restrict c.source)) := by
    rw [ν.formula a]
    exact (integrable_withDensity_iff_integrable_smul₀' hρ
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
        ((hi.mono_measure Measure.restrict_le_self).congr he.symm)
  have hcm : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hcF : H ∘ c =ᵐ[ν.μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source a).measurableSet] with x hx
    dsimp only [Function.comp_apply, F, H, c]
    rw [testCoord_on_source (fun x h => hs (hb x h)) x hx]
  have hF0 : ∀ x ∉ c.source, F x = 0 := by
    intro x hx
    have hz : b x = 0 := not_ne_iff.mp (fun h => hx (hs (hb x h)).1.1)
    simp [F, hz]
  have hG0 : ∀ y ∉ D, G y = 0 := fun y hy => by
    dsimp only [G, testCoord]
    rw [indicator_of_notMem hy, mul_zero]
  refine ⟨?_, ?_⟩
  · have hiF := ((integrable_map_measure hm.aestronglyMeasurable hcm).mp hmap).congr hcF
    have hf := (integrable_indicator_iff (isOpen_extChartAt_source a).measurableSet).mpr hiF
    rwa [indicator_eq_self.mpr (Function.support_subset_iff'.mpr hF0)] at hf
  · change (∫ x, F x ∂ν.μ) = ∫ y in D, G y
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0,
      ← integral_congr_ae hcF]
    refine (integral_map hcm hm.aestronglyMeasurable).symm.trans ?_
    rw [ν.formula a]
    refine (integral_withDensity_eq_integral_toReal_smul₀ hρ
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) H).trans ?_
    rw [integral_congr_ae he,
      setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hG0 y (fun ⟨x,hx,heq⟩ => hy (heq ▸ c.map_source hx.1.1)))

end ChangeOfVariables

private theorem scalar_mul {U : Set M} {f g : M → K}
    (hf : ScalarOn M U f) (hg : ScalarOn M U g) : ScalarOn M U (fun x => f x * g x) := by
  have hm : ContDiff ℝ ∞ (fun z : K × K => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact hm.contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

private theorem scalar_smul {U : Set M} {f : M → ℝ} {g : M → K}
    (hf : ScalarOn M U f) (hg : ScalarOn M U g) : ScalarOn M U (fun x => f x • g x) := by
  have hm : ContDiff ℝ ∞ (fun z : ℝ × K => z.1 • z.2) := contDiff_fst.smul contDiff_snd
  exact hm.contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

def dualPiece (P : Partition E univ) (j : Fin P.count) (i : Fin E.rank)
    (t : DualField E) : DualField E := fun x =>
  let a := P.center j
  ((P.cut j x : K) * t x ((E.coord a x).symm (Pi.single i 1))) •
    ((LinearMap.proj i).comp (E.coord a x).toLinearMap)

theorem dualPiece_test (P : Partition E univ) (j : Fin P.count) (i : Fin E.rank)
    {t : DualField E} (ht : Test E univ t) : Test E univ (dualPiece P j i t) := by
  have hs : supp (dualPiece P j i t) ⊆ supp t := by
    apply closure_mono
    intro x hx
    exact fun he => hx (by simp [dualPiece, he])
  refine ⟨ht.1.of_isClosed_subset isClosed_closure hs, hs.trans ht.2.1, ?_⟩
  intro a v x hx
  by_cases h : x ∈ tsupport (P.cut j)
  · let U := E.patch (P.center j) ∩ E.patch a
    have hu : U ∈ 𝓝 x := ((E.opened _).inter (E.opened _)).mem_nhds
      ⟨(P.subordinate j h).2, hx⟩
    have h1 := (RCLike.ofRealCLM (K := K)).contDiff.contMDiff.comp_contMDiffOn
      ((P.smooth j).mono (subset_univ U))
    have h2 := (ht.2.2 (P.center j) (Pi.single i 1)).mono
      (show U ⊆ E.patch (P.center j) from inter_subset_left)
    exact ((scalar_mul (scalar_mul h1 h2) (E.transition _ a v i)).contMDiffAt hu).contMDiffWithinAt
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (P.cut j)).isOpen_compl.mem_nhds
      (show x ∈ (tsupport (P.cut j))ᶜ from h)] with y hy
    simp [dualPiece, image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (P.cut j) from hy)]

theorem dualPiece_sum (P : Partition E univ) (t : DualField E) :
    ∑ j, ∑ i, dualPiece P j i t = t := by
  funext x
  apply LinearMap.ext
  intro v
  have h (j : Fin P.count) :
      ∑ i, dualPiece P j i t x v = (P.cut j x : K) * t x v := by
    let e := E.coord (P.center j) x
    have hv : ∑ i, e v i • e.symm (Pi.single i 1) = v := by
      apply e.injective
      ext l
      simp [map_sum, Finset.sum_apply, Pi.single_apply]
    simp only [dualPiece, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.proj_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← hv, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [Finset.sum_apply, LinearMap.sum_apply, h, ← Finset.sum_mul, ← RCLike.ofReal_sum,
    P.unity x (mem_univ _), RCLike.ofReal_one, one_mul]


theorem test_sum {ι : Type} (s : Finset ι) (t : ι → DualField E) (ht : ∀ i, Test E univ (t i)) :
    Test E univ (∑ i ∈ s, t i) := by
  have hs : supp (∑ i ∈ s, t i) ⊆ ⋃ i ∈ s, supp (t i) := by
    apply closure_minimal _ (isClosed_biUnion_finset (fun i _ => isClosed_closure))
    intro x hx
    by_contra hn
    apply hx
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    exact not_ne_iff.mp fun h => hn (mem_iUnion₂.mpr ⟨i, hi, subset_closure h⟩)
  refine ⟨(s.isCompact_biUnion (fun i _ => (ht i).1)).of_isClosed_subset isClosed_closure hs,
    hs.trans (iUnion₂_subset fun i _ => (ht i).2.1), ?_⟩
  intro a v
  simp only [Finset.sum_apply, LinearMap.sum_apply]
  exact contMDiffOn_finsetSum fun i _ => (ht i).2.2 a v

theorem act_sum (u : Sobolev.Distribution E d univ) {ι : Type}
    (s : Finset ι) (t : ι → DualField E) (ht : ∀ i, Test E univ (t i)) :
    u.act (∑ i ∈ s, t i) = ∑ i ∈ s, u.act (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, u.add _ _ (ht i) (test_sum s t ht), ih]

attribute [local instance] manifoldMeas manifoldBorel

def pieceTest (P : Partition E univ) (d : PositiveDensity M) (j : Fin P.count)
    (i : Fin E.rank) (χ : M → ℝ) (t : DualField E) :=
  testCoord E (P.center j) (fun x => rho d (P.center j) x •
    (χ x • t x ((E.coord (P.center j) x).symm (Pi.single i 1))))

private theorem piece_support (d : PositiveDensity M) (P : Partition E univ) (j : Fin P.count)
    (i : Fin E.rank) {χ : M → ℝ} (hχ : ScalarOn M univ χ)
    (hs : tsupport χ ⊆ patch E (P.center j)) (t : DualField E) (ht : Test E univ t) :
    let a := P.center j
    let b (x : M) := χ x • t x ((E.coord a x).symm (Pi.single i 1))
    ∃ L : Set M, IsCompact L ∧ L ⊆ patch E a ∩ (univ ∩ M.model.interior M) ∧
      (∀ x, b x ≠ 0 → x ∈ L) ∧ ScalarOn M (patch E a) b ∧
      ScalarOn M (patch E a) (fun x => rho d a x • b x) := by
  intro a b
  let L := supp t ∩ tsupport χ
  have hc : IsCompact L := ht.1.inter_right (isClosed_tsupport _)
  have hL : L ⊆ patch E a ∩ (univ ∩ M.model.interior M) :=
    fun _ hx => ⟨hs hx.2, ht.2.1 hx.1⟩
  have hb (x : M) (h : b x ≠ 0) : x ∈ L := by
    exact ⟨subset_closure (show t x ≠ 0 from fun hz => h (by simp [b, hz])),
      subset_closure (show χ x ≠ 0 from fun hz => h (by simp [b, hz]))⟩
  have hd : ScalarOn M (patch E a) b := scalar_smul (hχ.mono (subset_univ _))
    ((ht.2.2 a _).mono inter_subset_right)
  have hr := scalar_smul ((rho_smooth d a).mono (show patch E a ⊆ _ from inter_subset_left)) hd
  exact ⟨L,hc,hL,hb,hd,hr⟩

theorem pieceTest_spec (d : PositiveDensity M) (P : Partition E univ) (j : Fin P.count)
    (i : Fin E.rank) {χ : M → ℝ} (hχ : ScalarOn M univ χ)
    (hs : tsupport χ ⊆ patch E (P.center j)) (h1 : ∀ x ∈ tsupport (P.cut j), χ x = 1)
    (t : DualField E) (ht : Test E univ t) :
    TestOn (localDomain P j) (pieceTest P d j i χ t) ∧
    liftTest E d (P.center j) i (P.cut j) (pieceTest P d j i χ t) = dualPiece P j i t := by
  let a := P.center j
  let b (x : M) := χ x • t x ((E.coord a x).symm (Pi.single i 1))
  obtain ⟨L,hc,hL,hb,hd,hr⟩ := piece_support d P j i hχ hs t ht
  have hbr (x : M) (h : rho d a x • b x ≠ 0) : x ∈ L :=
    hb x (fun (hz : b x = 0) => h (by rw [hz, smul_zero]))
  let φ := testCoord E a (fun x => rho d a x • b x)
  have hφ : TestOn (localDomain P j) φ := testCoord_test hc hL hbr hr
  have hlift : liftTest E d a i (P.cut j) φ = dualPiece P j i t := by
    funext x
    by_cases hx : x ∈ tsupport (P.cut j)
    · have hax : x ∈ patch E a := P.subordinate j hx
      have hval : φ (chart a x) = rho d a x • b x :=
        testCoord_on_source (fun z h => hL (hbr z h)) x hax.1
      have hne : (rho d a x : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr (rho_positive d a x hax.1).ne'
      simp only [liftTest, ite_eq_left hax, hval, dualPiece, b, h1 x hx, RCLike.ofReal_one, mul_one, RCLike.real_smul_eq_coe_mul,
        RCLike.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hne]
      rfl
    · simp [liftTest, dualPiece, image_eq_zero_of_notMem_tsupport hx]
  exact ⟨hφ, hlift⟩

/-- Pair one inserted coefficient with a global test in the source chart. -/
theorem integrate_insert (ν : DensityMeasure d) (P : Partition E univ) (j : Fin P.count)
    (i : Fin E.rank) {χ : M → ℝ} (hχ : ScalarOn M univ χ)
    (hs : tsupport χ ⊆ patch E (P.center j))
    {g : X M → K} (hg : StronglyMeasurable g) (hgi : LocallyIntegrable g volume)
    (t : DualField E) (ht : Test E univ t) :
    Integrable (fun x => t x (insertComponent E (P.center j) i χ g x)) ν.μ ∧
      (∫ x, t x (insertComponent E (P.center j) i χ g x) ∂ν.μ) =
        ∫ y in localDomain P j, g y * pieceTest P d j i χ t y := by
  let a := P.center j
  let b (x : M) := χ x • t x ((E.coord a x).symm (Pi.single i 1))
  obtain ⟨L,hc,hL,hb,hd,hr⟩ := piece_support d P j i hχ hs t ht
  have hfun : (fun x => t x (insertComponent E (P.center j) i χ g x)) =
      (fun x => g (chart a x) * b x) := by
    funext x
    simp only [insertComponent, b, map_smul, smul_eq_mul, RCLike.real_smul_eq_coe_mul, a]
    ring
  rw [hfun]
  exact integrate_component ν a hc hL hb hd hr hg hgi

theorem represent_piece (ν : DensityMeasure d) (P : Partition E univ) (j : Fin P.count)
    (i : Fin E.rank) {χ : M → ℝ} (hχ : ScalarOn M univ χ)
    (hs : tsupport χ ⊆ patch E (P.center j)) (h1 : ∀ x ∈ tsupport (P.cut j), χ x = 1)
    (u : Sobolev.Distribution E d univ)
    {g : X M → K} (hg : StronglyMeasurable g) (hgi : LocallyIntegrable g volume)
    (he : ∀ φ : X M → K, TestOn (localDomain P j) φ →
      (∫ y in localDomain P j, g y * φ y) =
        u.act (liftTest E d (P.center j) i (P.cut j) φ))
    (t : DualField E) (ht : Test E univ t) :
    Integrable (fun x => t x (insertComponent E (P.center j) i χ g x)) ν.μ ∧
      (∫ x, t x (insertComponent E (P.center j) i χ g x) ∂ν.μ) = u.act (dualPiece P j i t) := by
  obtain ⟨hi, hpair⟩ := integrate_insert ν P j i hχ hs hg hgi t ht
  obtain ⟨hφ, hlift⟩ := pieceTest_spec d P j i hχ hs h1 t ht
  exact ⟨hi, hpair.trans ((he _ hφ).trans (congrArg u.act hlift))⟩

open Specs.IndexGeometry.GEO12.WeakEmbedding (Represents)

theorem represent_synthesis (ν : DensityMeasure d) (P : Partition E univ)
    {χ : Fin P.count → M → ℝ} (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    (u : Sobolev.Distribution E d univ)
    {g : Fin P.count → Fin E.rank → X M → K}
    (hg : ∀ j i, StronglyMeasurable (g j i)) (hgi : ∀ j i, LocallyIntegrable (g j i) volume)
    (he : ∀ j i, ∀ φ : X M → K, TestOn (localDomain P j) φ →
      (∫ y in localDomain P j, g j i y * φ y) =
        u.act (liftTest E d (P.center j) i (P.cut j) φ)) :
    Represents ν u (synthesize P χ g) := by
  refine ⟨synthesize_measurable ν P hχ hs hg, ?_⟩
  intro t ht
  have hi := fun j i => represent_piece ν P j i (hχ j) (hs j) (h1 j) u
    (hg j i) (hgi j i) (he j i) t ht
  have hd (j i) := dualPiece_test P j i ht
  calc
    u.act t = u.act (∑ j, ∑ i, dualPiece P j i t) := congrArg u.act (dualPiece_sum P t).symm
    _ = ∑ j, ∑ i, u.act (dualPiece P j i t) := by
      rw [act_sum u _ _ (fun j => test_sum _ _ (hd j))]
      exact Finset.sum_congr rfl fun j _ => act_sum u _ _ (hd j)
    _ = regularAction ν univ (synthesize P χ g) t := by
      unfold regularAction synthesize
      simp only [Measure.restrict_univ, map_sum]
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => (hi j i).1))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun i _ => (hi j i).1)]
      exact Finset.sum_congr rfl fun i _ => (hi j i).2.symm

theorem section_representative [CompactSpace M] (ν : DensityMeasure d) (P : Partition E univ)
    {p : ℝ≥0∞} (u : Sobolev.Distribution E d univ) (hu : u ∈ W P 1 p) :
    ∃ v, Represents ν u v := by
  have : Fact (1 ≤ p) := ⟨hu.2.1⟩
  choose χ hχ hs h1 using second_cutoff P
  choose V he hz hn using fun j i => extend_component j hu i
  let g (j : Fin P.count) (i : Fin E.rank) : X M → K :=
    (V j i).val (ExpandedFA.Sobolev.zeroIndex M.dim 1)
  have hgi (j i) : LocallyIntegrable (g j i) volume := by
    apply MemLp.locallyIntegrable _ hu.2.1
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp ((V j i).val (ExpandedFA.Sobolev.zeroIndex M.dim 1))
  exact ⟨_, represent_synthesis ν P hχ hs h1 u (g := g)
    (fun j i => Lp.stronglyMeasurable _) hgi he⟩

theorem compactEmbedding : Specs.IndexGeometry.GEO12.WeakEmbedding.compactEmbedding := by
  intro M _ K _ E d ν P p q hp hq hqt hexp
  obtain ⟨C, hC⟩ := manifold_estimate (d := d) P p q hp hq hqt hexp
  exact ⟨C, fun u hu => ⟨(hC u hu).1, (hC u hu).2, section_representative ν P u hu⟩⟩


theorem lift_general (d : PositiveDensity M) (a : M) (i : Fin E.rank)
    {c₀ : M → ℝ} (hc₀ : ScalarOn M univ c₀)
    {φ : X M → K} (hφ : TestOn (domain E a (univ ∩ M.model.interior M)) φ) :
    Test E univ (liftTest E d a i c₀ φ) := by
  let c := chart a
  let t := liftTest E d a i c₀ φ
  have hs : tsupport φ ⊆ c.target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hφ.2.2 hy
    exact c.map_source hx.1.1
  have hc : IsCompact (c.symm '' tsupport φ) :=
    IsCompact.image_of_continuousOn hφ.2.1 ((continuousOn_extChartAt_symm a).mono hs)
  have hsub : supp t ⊆ c.symm '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases h : x ∈ patch E a
    · refine ⟨c x, ?_, c.left_inv h.1⟩
      by_contra hn
      exact hx (by simp only [t, liftTest, ite_eq_left h,
        image_eq_zero_of_notMem_tsupport (show chart a x ∉ tsupport φ from hn), mul_zero, zero_smul])
    exact (hx (by simp only [t, liftTest, ite_eq_right h])).elim
  refine ⟨hc.of_isClosed_subset isClosed_closure hsub, hsub.trans ?_, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hφ.2.2 hy
    rw [c.left_inv hx.1.1]
    exact hx.2
  intro b v x hx
  by_cases h : x ∈ supp t
  · have hax : x ∈ patch E a := by
      obtain ⟨y,hy,rfl⟩ := hsub h
      obtain ⟨z,hz,rfl⟩ := hφ.2.2 hy
      rw [c.left_inv hz.1.1]
      exact hz.1
    have ho : patch E a ∈ 𝓝 x := ((isOpen_extChartAt_source a).inter (E.opened a)).mem_nhds hax
    have hρ := (rho_smooth d a).contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hax.1)
    have hχ := hc₀.contMDiffAt (univ_mem : (univ : Set M) ∈ 𝓝 x)
    have hdiv : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1 / z.2) (c₀ x, rho d a x) :=
      contDiffAt_fst.div contDiffAt_snd (rho_positive d a x hax.1).ne'
    have hq := (RCLike.ofRealCLM (K := K)).contDiff.contMDiff.contMDiffAt.comp x
      (hdiv.contMDiffAt.comp x (hχ.prodMk_space hρ))
    have hchart := hax.1
    rw [chart, extChartAt_source] at hchart
    have hv := hφ.1.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hchart)
    have ht := (E.transition a b v i).contMDiffAt
      (((E.opened a).inter (E.opened b)).mem_nhds ⟨hax.2,hx⟩)
    have hmul : ContDiff ℝ ∞ (fun z : K × K => z.1 * z.2) := contDiff_fst.mul contDiff_snd
    have hprod := hmul.contMDiff.contMDiffAt.comp x (hq.prodMk_space hv)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hmul.contMDiff.contMDiffAt.comp x (hprod.prodMk_space ht)).congr_of_eventuallyEq
    filter_upwards [ho] with y hy
    change y ∈ patch E a at hy
    simp only [liftTest, ite_eq_left hy]
    rfl
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
    filter_upwards [(show IsClosed (supp t) from isClosed_closure).isOpen_compl.mem_nhds
      (show x ∈ (supp t)ᶜ from h)] with y hy
    have hz : t y = 0 := not_ne_iff.mp fun hne => hy (subset_closure hne)
    change t y _ = 0
    rw [hz, LinearMap.zero_apply]

theorem lift_is_test (d : PositiveDensity M) (P : Partition E univ)
    (j : Fin P.count) (i : Fin E.rank) {φ : X M → K} (hφ : TestOn (localDomain P j) φ) :
    Test E univ (liftTest E d (P.center j) i (P.cut j) φ) := by
  exact lift_general d _ i (P.smooth j) hφ

def ContinuousSection (v : Field E) : Prop :=
  ∀ a i, ContinuousOn (fun x => E.coord a x (v x) i) (E.patch a)

theorem synthesize_continuous (P : Partition E univ) {χ : Fin P.count → M → ℝ}
    (hχ : ∀ j, ScalarOn M univ (χ j)) (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    {f : Fin P.count → Fin E.rank → X M → K} (hf : ∀ j i, Continuous (f j i)) :
    ContinuousSection (synthesize P χ f) := by
  intro a l
  simp only [synthesize, map_sum, Finset.sum_apply]
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro i _ x hx
  by_cases h : x ∈ tsupport (χ j)
  · have hc := hs j h
    have hcut := (contMDiffOn_univ.mp (hχ j)).continuous.continuousAt (x := x)
    have ht := (E.transition a (P.center j) (Pi.single i 1) l).continuousOn.continuousAt
      (((E.opened _).inter (E.opened _)).mem_nhds ⟨hx,hc.2⟩)
    have hv := (hf j i).continuousAt.comp (continuousAt_extChartAt' hc.1)
    simp only [insertComponent, map_smul, Pi.smul_apply, smul_eq_mul]
    exact (((RCLike.continuous_ofReal.continuousAt.comp hcut).mul hv).mul ht).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : K))).congr
    filter_upwards [(isClosed_tsupport (χ j)).isOpen_compl.mem_nhds
      (show x ∈ (tsupport (χ j))ᶜ from h)] with y hy
    simp [insertComponent, image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (χ j) from hy)]


theorem continuous_evaluation {v : Field E} (hv : ContinuousSection v)
    {t : DualField E} (ht : Test E univ t) : Continuous (fun x => t x (v x)) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hs := (E.opened a).mem_nhds (E.covers a)
  let f (i : Fin E.rank) (x : M) :=
    E.coord a x (v x) i * t x ((E.coord a x).symm (Pi.single i 1))
  have hc : ContinuousAt (fun x => ∑ i, f i x) a :=
    tendsto_finsetSum _ (fun i _ =>
      ((hv a i).continuousAt hs).mul ((ht.2.2 a _).continuousOn.continuousAt hs))
  apply hc.congr
  apply Eventually.of_forall
  intro x
  let e := E.coord a x
  have he : ∑ i, e (v x) i • e.symm (Pi.single i 1) = v x := by
    apply e.injective
    ext l
    simp [map_sum, Finset.sum_apply, Pi.single_apply]
  have h := congrArg (t x) he
  simpa only [map_sum, map_smul, smul_eq_mul] using h

theorem component_continuous {v : Field E} (hv : ContinuousSection v)
    (P : Partition E univ) (j : Fin P.count) (i : Fin E.rank) :
    ContinuousOn (component P v j i) (domain E (P.center j) univ) := by
  have h := ((RCLike.continuous_ofReal (K := K)).comp
    (contMDiffOn_univ.mp (P.smooth j)).continuous).continuousOn.mul
      (hv (P.center j) i)
  apply h.comp ((continuousOn_extChartAt_symm (P.center j)).mono ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (chart (P.center j)).map_source hx.1.1
  · rintro _ ⟨x,hx,rfl⟩
    rw [(chart (P.center j)).left_inv hx.1.1]
    exact hx.1.2

theorem domain_closure (P : Partition E univ) (j : Fin P.count) :
    domain E (P.center j) univ ⊆ closure (localDomain P j) := by
  let a := P.center j
  let c := chart a
  rintro _ ⟨x,hx,rfl⟩
  have hy : c x ∈ c.target := c.map_source hx.1.1
  have hc : ContinuousAt c.symm (c x) := continuousAt_extChartAt_symm'' hy
  have hU : c.symm ⁻¹' E.patch a ∈ 𝓝 (c x) :=
    hc.preimage_mem_nhds ((E.opened _).mem_nhds (by rw [c.left_inv hx.1.1]; exact hx.1.2))
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨y, ⟨hU', hE⟩, ht⟩ :=
    mem_closure_iff_nhds.mp (extChartAt_target_subset_closure_interior hy) _
      (inter_mem hu hU)
  have hs := c.map_target (interior_subset ht)
  refine ⟨y, hU', c.symm y, ⟨⟨hs, hE⟩, mem_univ _, ?_⟩, c.right_inv (interior_subset ht)⟩
  apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
    (by simp) (chart_mem_atlas _ a) (by rw [← extChartAt_source M.model]; exact hs)).mpr
  change c (c.symm y) ∈ interior c.target
  rwa [c.right_inv (interior_subset ht)]

theorem continuous_unique {D : Set (X M)} (hD : IsOpen D)
    {f g : X M → K} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ φ : X M → K, TestOn D φ → (∫ y in D, f y * φ y) = ∫ y in D, g y * φ y) :
    EqOn f g D := by
  let Ω : Opens (X M) := ⟨D, hD⟩
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hD hf hg
  have lf := hf.locallyIntegrableOn (μ := volume) hD.measurableSet
  have lg := hg.locallyIntegrableOn (μ := volume) hD.measurableSet
  apply _root_.Distribution.ofFun_injective (Ω := Ω) (n := ⊤) lf lg
  ext φ
  rw [_root_.Distribution.ofFun_apply (Ω := Ω) lf, _root_.Distribution.ofFun_apply (Ω := Ω) lg]
  have hφ : TestOn D (fun x => φ x • (1 : K)) :=
    ⟨φ.contDiff.smul contDiff_const, φ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩
  have H := he _ hφ
  simp only [mul_smul_comm, mul_one] at H
  have hz (u : X M → K) : (∫ y in D, φ y • u y) = ∫ y, φ y • u y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from fun h => hy (φ.tsupport_subset h)), zero_smul]
  exact (hz f).symm.trans (H.trans (hz g))

theorem integrate_lift (ν : DensityMeasure d) (P : Partition E univ)
    (j : Fin P.count) (i : Fin E.rank) {v : Field E} (hv : ContinuousSection v)
    {φ : X M → K} (hφ : TestOn (localDomain P j) φ) :
    regularAction ν univ v (liftTest E d (P.center j) i (P.cut j) φ) =
      ∫ y in localDomain P j, component P v j i y * φ y := by
  let a := P.center j
  let c := chart a
  let r := fun y => ENNReal.ofReal (rho d a (c.symm y))
  let t := liftTest E d a i (P.cut j) φ
  let F := fun x => t x (v x)
  let H := F ∘ c.symm
  let G := fun y => component P v j i y * φ y
  have hF : Continuous F := continuous_evaluation hv (lift_is_test d P j i hφ)
  have ht : MeasurableSet c.target := by
    unfold c chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hρ : AEMeasurable r (volume.restrict c.target) := by
    apply ContinuousOn.aemeasurable _ ht
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth d a).continuousOn.comp (continuousOn_extChartAt_symm a) c.mapsTo_symm)
  have hm : AEStronglyMeasurable H (Measure.map c (ν.μ.restrict c.source)) := by
    rw [ν.formula a]
    exact ((hF.comp_continuousOn (continuousOn_extChartAt_symm a)).aestronglyMeasurable
      (μ := volume) ht).mono_ac (withDensity_absolutelyContinuous _ _)
  have hcm : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hcF : H ∘ c =ᵐ[ν.μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source a).measurableSet] with x hx
    change F (c.symm (c x)) = F x
    rw [c.left_inv hx]
  have hF0 : ∀ x ∉ c.source, F x = 0 := by
    intro x hx
    have hh : x ∉ patch E a := fun h => hx h.1
    simp only [F, t, liftTest, ite_eq_right hh, LinearMap.zero_apply]
  have hG0 : ∀ y ∉ localDomain P j, G y = 0 := fun y hy => by
    simp [G, image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 y) hy)]
  have he : (fun y => (r y).toReal • H y) =ᵐ[volume.restrict c.target] G := by
    filter_upwards [ae_restrict_mem ht] with y hy
    have hx := c.map_target hy
    have hpos := rho_positive d a _ hx
    have heq : chart a (c.symm y) = y := c.right_inv hy
    dsimp only [r, H, F, t, Function.comp_apply, liftTest]
    rw [ENNReal.toReal_ofReal hpos.le, heq]
    by_cases h : y ∈ localDomain P j
    · have hh : c.symm y ∈ patch E a := by
        obtain ⟨x,hxx,rfl⟩ := h
        change c.symm (c x) ∈ patch E a
        rw [c.left_inv hxx.1.1]
        exact hxx.1
      rw [ite_eq_left hh]
      have hn : (rho d a (c.symm y) : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
      simp only [G, component, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.proj_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.ofReal_div]
      field_simp
      ring
    · rw [hG0 y h, image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 y) h)]
      simp
  change (∫ x in univ, F x ∂ν.μ) = ∫ y in localDomain P j, G y
  rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hF0,
    ← integral_congr_ae hcF]
  refine (integral_map hcm hm).symm.trans ?_
  rw [ν.formula a]
  refine (integral_withDensity_eq_integral_toReal_smul₀ hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) H).trans ?_
  rw [integral_congr_ae he, setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hG0 y (fun ⟨x,hx,heq⟩ => hy (heq ▸ c.map_source hx.1.1)))

theorem compactMorrey : Specs.IndexGeometry.GEO12.WeakEmbedding.compactMorrey := by
  intro M _ K _ E d ν P p hp hdp
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨C,hC⟩ := chart_morrey (d := d) P hdp
  refine ⟨C, ?_⟩
  intro u hu
  obtain ⟨F,hF,he,-,hb⟩ := hC u hu
  choose χ hχ hs h1 using second_cutoff P
  let v := synthesize P χ F
  have hv : ContinuousSection v := synthesize_continuous P hχ hs hF
  have hr : Represents ν u v := represent_synthesis ν P hχ hs h1 u (g := F)
    (fun j i => (hF j i).stronglyMeasurable) (fun j i => (hF j i).locallyIntegrable) he
  have heq : ∀ j i, EqOn (component P v j i) (F j i) (domain E (P.center j) univ) := by
    intro j i
    have hsub : localDomain P j ⊆ domain E (P.center j) univ :=
      image_mono (inter_subset_inter_right _ inter_subset_left)
    have hc := component_continuous hv P j i
    refine Set.EqOn.of_subset_closure ?_ hc (hF j i).continuousOn hsub (domain_closure P j)
    apply continuous_unique (localDomain_open P j) (hc.mono hsub) (hF j i).continuousOn
    intro φ hφ
    rw [he j i φ hφ, hr.2 _ (lift_is_test d P j i hφ), integrate_lift ν P j i hv hφ]
  exact ⟨v,(hb v heq).1,hr,(hb v heq).2⟩


section StrongLimit
variable {P : Partition E univ} {p : ℝ≥0∞}

def ChartValues (P : Partition E univ) (d : PositiveDensity M) (p : ℝ≥0∞)
    (A : Action E) (f : Fin P.count → Fin E.rank → X M → K) : Prop :=
  ∀ j i, MemLp (f j i) p (volume.restrict (localDomain P j)) ∧
    ∀ φ : X M → K, TestOn (localDomain P j) φ →
      (∫ y in localDomain P j, f j i y * φ y) =
        A (liftTest E d (P.center j) i (P.cut j) φ)

variable {A B : Action E} {f g : Fin P.count → Fin E.rank → X M → K}

theorem ChartValues.sub (hf : ChartValues P d p A f) (hg : ChartValues P d p B g)
    (hp : 1 ≤ p) : ChartValues P d p (A - B) (f - g) := by
  intro j i
  refine ⟨(hf j i).1.sub (hg j i).1, ?_⟩
  intro φ hφ
  have hi {u : X M → K} (hu : MemLp u p (volume.restrict (localDomain P j))) :
      IntegrableOn (fun x => u x * φ x) (localDomain P j) volume :=
    (hu.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hi (hf j i).1) (hi (hg j i).1), (hf j i).2 φ hφ, (hg j i).2 φ hφ]

theorem ChartValues.bound (hf : ChartValues P d p A f) :
    wNorm d P 0 p A ≤ ∑ j, ∑ i, eLpNorm (f j i) p (volume.restrict (localDomain P j)) := by
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_range_one, Fintype.sum_unique]
  unfold weakCost
  refine iInf_le_of_le (f j i) (iInf_le_of_le ⟨(hf j i).1, ?_⟩ le_rfl)
  intro φ hφ
  have h0 (w : Word M 0) : partialD w φ = φ := by
    funext y
    simp only [partialD, iteratedFDeriv_zero_apply]
  rw [h0, pow_zero, one_mul]
  exact (hf j i).2 φ hφ

theorem ChartValues.strong_limit {u : ℕ → Sobolev.Distribution E d univ}
    {v : Sobolev.Distribution E d univ}
    {F : ℕ → Fin P.count → Fin E.rank → X M → K}
    (hf : ChartValues P d p v.act f) (hF : ∀ n, ChartValues P d p (u n).act (F n))
    (hp : 1 ≤ p) (h : ∀ j i, Tendsto (fun n =>
      eLpNorm (F n j i - f j i) p (volume.restrict (localDomain P j))) atTop (𝓝 0)) :
    v ∈ W P 0 p ∧ Tendsto (fun n => wNorm d P 0 p ((u n).act - v.act)) atTop (𝓝 0) := by
  refine ⟨⟨isOpen_univ, hp, hf.bound.trans_lt ?_⟩, ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun i _ => (hf j i).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun n => bot_le) (fun n => ((hF n).sub hf hp).bound)
    simpa only [Finset.sum_const_zero, Pi.sub_apply, bot_eq_zero] using
      (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun i _ => h j i)

open ExpandedFA.Sobolev ExpandedFA.Distributions

theorem chart_limit [CompactSpace M] [Fact (1 ≤ p)] (j : Fin P.count)
    (V : ℕ → SobolevSpace K M.dim ⊤ 1 p)
    (hz : ∀ n, ∀ᵐ y ∂volume.restrict (modelOpen M : Set (X M)),
      y ∉ cutImage P j → (V n).val (zeroIndex M.dim 1) y = 0)
    (v : Lp K p (volume.restrict (cutImage P j)))
    (h : Tendsto (fun n => lpRestrict p volume (cutImage P j)
      (Rellich.wholeUnderlying (V n))) atTop (𝓝 v)) :
    MemLp ((cutImage P j).indicator v) p volume ∧
    Tendsto (fun n => eLpNorm (⇑((V n).val (zeroIndex M.dim 1)) - (cutImage P j).indicator v)
      p (volume.restrict (localDomain P j))) atTop (𝓝 0) := by
  let S := cutImage P j
  have hs := (cutImage_compact P j).measurableSet
  let g := fun n => lpRestrict p volume S (Rellich.wholeUnderlying (V n))
  refine ⟨(memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp v), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' g v).mp h) (fun _ => bot_le) ?_
  intro n
  have he : ⇑((V n).val (zeroIndex M.dim 1)) - S.indicator v
      =ᵐ[volume.restrict (localDomain P j)] S.indicator (⇑(g n) - ⇑v) := by
    have hr : g n =ᵐ[volume.restrict S] (V n).val (zeroIndex M.dim 1) :=
      (lpRestrict_representative S (Rellich.wholeUnderlying (V n))).trans
        (ae_restrict_of_ae (Rellich.wholeUnderlying_coe (V n)))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (localDomain_subset P j) (hz n),
      ae_restrict_of_ae ((ae_restrict_iff' hs).mp hr)] with y hy hy'
    by_cases hyr : y ∈ S
    · simp only [Pi.sub_apply, indicator_of_mem hyr, hy' hyr]
    · simp only [Pi.sub_apply, indicator_of_notMem hyr, hy hyr, sub_zero]
  dsimp only [S] at he ⊢
  rw [eLpNorm_congr_ae he, ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end StrongLimit

section Reconstruction
open ExpandedFA.Sobolev ExpandedFA.FunctionSpaces
variable {P : Partition E univ} {p : ℝ≥0∞}

theorem pairing_limit [Fact (1 ≤ p)] {D : Set (X M)}
    {F : ℕ → X M → K} {f φ : X M → K}
    (hF : ∀ n, MemLp (F n) p (volume.restrict D))
    (hf : MemLp f p (volume.restrict D))
    (h : Tendsto (fun n => eLpNorm (F n - f) p (volume.restrict D)) atTop (𝓝 0))
    (hφ : TestOn D φ) :
    Tendsto (fun n => ∫ y in D, F n y * φ y) atTop (𝓝 (∫ y in D, f y * φ y)) := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hm : MemLp φ q (volume.restrict D) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.2.1).restrict D
  let L := lpIntegralPairing (volume.restrict D) p q (hm.toLp φ)
  have he (v : X M → K) (hv : MemLp v p (volume.restrict D)) :
      L (hv.toLp v) = ∫ y in D, v y * φ y := by
    unfold L
    rw [lpIntegralPairing_apply]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hm.coeFn_toLp] with y h1 h2
    rw [h1, h2]
  have H := L.continuous.continuousAt.tendsto.comp
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mpr h)
  simpa only [Function.comp_def, he] using H

variable {χ : Fin P.count → M → ℝ}
    {f : Fin P.count → Fin E.rank → X M → K}
    {F : ℕ → Fin P.count → Fin E.rank → X M → K}
    {u : ℕ → Sobolev.Distribution E d univ}

open scoped Classical in
def assembledAction (P : Partition E univ) (d : PositiveDensity M)
    (χ : Fin P.count → M → ℝ) (f : Fin P.count → Fin E.rank → X M → K) :
    Action E := fun t => if Test E univ t then
      ∑ j, ∑ i, ∫ y in localDomain P j, f j i y * pieceTest P d j i (χ j) t y
    else 0

theorem action_limit [Fact (1 ≤ p)]
    (hχ : ∀ j, ScalarOn M univ (χ j)) (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    (hF : ∀ n, ChartValues P d p (u n).act (F n))
    (hf : ∀ j i, MemLp (f j i) p (volume.restrict (localDomain P j)))
    (h : ∀ j i, Tendsto (fun n => eLpNorm (F n j i - f j i) p
      (volume.restrict (localDomain P j))) atTop (𝓝 0)) (t : DualField E) :
    Tendsto (fun n => (u n).act t) atTop (𝓝 (assembledAction P d χ f t)) := by
  classical
  unfold assembledAction
  split_ifs with ht
  · have hd (j i) := dualPiece_test P j i ht
    have he (n : ℕ) : (u n).act t = ∑ j, ∑ i, (u n).act (dualPiece P j i t) := by
      refine (congrArg (u n).act (dualPiece_sum P t).symm).trans ?_
      rw [act_sum (u n) _ _ (fun j => test_sum _ _ (hd j))]
      exact Finset.sum_congr rfl fun j _ => act_sum (u n) _ _ (hd j)
    simp only [he]
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
    obtain ⟨ht', he'⟩ := pieceTest_spec d P j i (hχ j) (hs j) (h1 j) t ht
    refine (pairing_limit (fun n => (hF n j i).1) (hf j i) (h j i) ht').congr ?_
    exact fun n => ((hF n j i).2 _ ht').trans (congrArg (u n).act he')
  · exact tendsto_const_nhds.congr (fun n => ((u n).outside t ht).symm)

theorem lift_majorant (d : PositiveDensity M) (a : M) (i : Fin E.rank)
    {L : Set (X M)} (hc : IsCompact L) (hs : L ⊆ domain E a (univ ∩ M.model.interior M)) :
    ∃ t : DualField E, Test E univ t ∧ ∀ φ : X M → K, TestOn L φ →
      liftTest E d a i (fun _ => 1) φ = fun x => φ (chart a x) • t x := by
  obtain ⟨V,ho,hv,hcV⟩ := exists_isOpen_superset_and_isCompact_closure hc
  obtain ⟨W,hw,hW,hcl⟩ := normal_exists_closure_subset hc.isClosed
    ((domain_open isOpen_univ a).inter ho) (subset_inter hs hv)
  obtain ⟨ψ,hψ,-,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw hc.isClosed hW
  let g : X M → K := fun y => ψ y • (1 : K)
  have hsub : tsupport g ⊆ closure W := by
    rw [← he]
    exact tsupport_smul_subset_left ψ (fun _ => (1 : K))
  have hg : TestOn (domain E a (univ ∩ M.model.interior M)) g :=
    ⟨hψ.smul contDiff_const, hcV.of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans (hcl.trans (inter_subset_right.trans subset_closure))),
      hsub.trans (hcl.trans inter_subset_left)⟩
  refine ⟨_, lift_general d a i (c₀ := fun _ => 1) contMDiffOn_const hg, ?_⟩
  intro φ hφ
  funext x
  by_cases hx : chart a x ∈ L
  · simp only [liftTest, g, (h1 _).mp hx, one_smul, one_mul, smul_ite, smul_smul, smul_zero, mul_comm]
  · simp only [liftTest, image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 _) hx), mul_zero, zero_smul, ite_self]

theorem pieceTest_smul (P : Partition E univ) (d : PositiveDensity M)
    (j : Fin P.count) (i : Fin E.rank) (χ : M → ℝ) (t : DualField E) (r : M → K)
    (y : X M) : pieceTest P d j i χ (fun x => r x • t x) y =
      r ((chart (P.center j)).symm y) * pieceTest P d j i χ t y := by
  classical
  unfold pieceTest testCoord
  by_cases h : y ∈ localDomain P j
  · rw [indicator_of_mem h, indicator_of_mem h]
    simp only [Function.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      RCLike.real_smul_eq_coe_mul]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem assembled_bound
    (hχ : ∀ j, ScalarOn M univ (χ j)) (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    (hp : 1 ≤ p) (hf : ∀ j i, MemLp (f j i) p (volume.restrict (localDomain P j)))
    (a : M) (i : Fin E.rank) {L : Set (X M)} (hc : IsCompact L)
    (hL : L ⊆ domain E a (univ ∩ M.model.interior M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : X M → K, TestOn L φ → ∀ B : ℝ, 0 ≤ B →
      (∀ y, ‖φ y‖ ≤ B) →
      ‖assembledAction P d χ f (liftTest E d a i (fun _ => 1) φ)‖ ≤ C * B := by
  classical
  obtain ⟨t,ht,he⟩ := lift_majorant d a i hc hL
  let G := fun j k y => f j k y * pieceTest P d j k (χ j) t y
  let C := fun j k => ∫ y in localDomain P j, ‖G j k y‖
  have hC (j k) : 0 ≤ C j k := integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ j, ∑ k, C j k, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hC j k, ?_⟩
  intro φ hφ B hB hb
  unfold assembledAction
  split_ifs
  · rw [he φ hφ, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have ht' := (pieceTest_spec d P j k (hχ j) (hs j) (h1 j) t ht).1
    have hi : IntegrableOn (G j k) (localDomain P j) volume :=
      ((hf j k).locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
        ht'.1.continuous ht'.2.1
    unfold C
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hi.norm.mul_const B)
    refine Eventually.of_forall fun y => ?_
    rw [pieceTest_smul, mul_left_comm, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC j k) hB

theorem distribution_limit [CompactSpace M] [Fact (1 ≤ p)]
    (hF : ∀ n, ChartValues P d p (u n).act (F n))
    (hf : ∀ j i, MemLp (f j i) p (volume.restrict (localDomain P j)))
    (h : ∀ j i, Tendsto (fun n => eLpNorm (F n j i - f j i) p
      (volume.restrict (localDomain P j))) atTop (𝓝 0)) :
    ∃ v : Sobolev.Distribution E d univ, ChartValues P d p v.act f ∧
      (∀ t, Tendsto (fun n => (u n).act t) atTop (𝓝 (v.act t))) ∧
      v ∈ W P 0 p ∧ Tendsto (fun n => wNorm d P 0 p ((u n).act - v.act)) atTop (𝓝 0) := by
  classical
  choose χ hχ hs h1 using second_cutoff P
  have ht := action_limit hχ hs h1 hF hf h
  have hp : 1 ≤ p := Fact.out
  let v : Sobolev.Distribution E d univ := {
    act := assembledAction P d χ f
    outside := fun t hn => by simp only [assembledAction, ite_eq_right hn]
    add := fun t s h₁ h₂ => tendsto_nhds_unique (ht _) (((ht t).add (ht s)).congr
      fun n => ((u n).add t s h₁ h₂).symm)
    linear := fun c t h₁ => tendsto_nhds_unique (ht _) (((ht t).const_mul c).congr
      fun n => ((u n).linear c t h₁).symm)
    bound := by
      intro a i L hc hL
      obtain ⟨C,hC,hb⟩ := assembled_bound (d := d) hχ hs h1 hp hf a i hc hL
      refine ⟨0, C, hC, fun φ hφ B hB hder => hb φ hφ B hB fun y => ?_⟩
      simpa only [norm_iteratedFDeriv_zero] using hder 0 le_rfl y
  }
  have hv : ChartValues P d p v.act f := by
    intro j i
    refine ⟨hf j i, fun φ hφ => ?_⟩
    exact tendsto_nhds_unique (pairing_limit (fun n => (hF n j i).1) (hf j i) (h j i) hφ)
      ((ht _).congr fun n => ((hF n j i).2 _ hφ).symm)
  exact ⟨v, hv, ht, hv.strong_limit hF hp h⟩

open ExpandedFA.Distributions
theorem strong_rellich [CompactSpace M] [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : ℕ → Sobolev.Distribution E d univ) (hu : ∀ m, u m ∈ W P 1 p)
    (hb : ∃ B : ℝ≥0, ∀ m, wNorm d P 1 p (u m).act ≤ B) :
    let J := Fin P.count × Fin E.rank
    ∃ (σ : ℕ → ℕ) (v : Sobolev.Distribution E d univ), StrictMono σ ∧ v ∈ W P 0 p ∧
      Tendsto (fun n => wNorm d P 0 p ((u (σ n)).act - v.act)) atTop (𝓝 0) ∧
      (∀ t, Tendsto (fun n => (u (σ n)).act t) atTop (𝓝 (v.act t))) ∧
      (1 < p → ∃ (V : ℕ → J → SobolevSpace K M.dim ⊤ 1 p) (w : J → SobolevSpace K M.dim ⊤ 1 p),
        (∀ m a, ∀ φ : X M → K, TestOn (localDomain P a.1) φ →
          (∫ y in localDomain P a.1, (V m a).val (zeroIndex M.dim 1) y * φ y) =
            (u (σ m)).act (liftTest E d (P.center a.1) a.2 (P.cut a.1) φ)) ∧
        ∀ L : (J → SobolevSpace K M.dim ⊤ 1 p) →L[K] K,
          Tendsto (fun m => L (V m)) atTop (𝓝 (L w))) := by
  intro J
  obtain ⟨V,σ,hσ,he,hz,⟨g,hg⟩,hw⟩ := chart_rellich hp u hu hb
  let F := fun n j i => ⇑((V (σ n) (j,i)).val (zeroIndex M.dim 1))
  let f := fun j i => (cutImage P j).indicator (⇑(g (j,i)))
  have hF : ∀ n, ChartValues P d p (u (σ n)).act (F n) := by
    intro n j i
    refine ⟨?_, he (σ n) (j,i)⟩
    have hm := Lp.memLp ((V (σ n) (j,i)).val (zeroIndex M.dim 1))
    change MemLp _ p (volume.restrict (univ : Set (X M))) at hm
    rw [Measure.restrict_univ] at hm
    exact hm.restrict _
  have hlim (j i) := chart_limit (P := P) j (fun n => V (σ n) (j,i))
    (fun n => hz (σ n) (j,i)) (g (j,i)) (hg (j,i))
  obtain ⟨v, -, ht, hv, hnorm⟩ := distribution_limit (f := f) (u := u ∘ σ) hF
    (fun j i => (hlim j i).1.restrict _) (fun j i => (hlim j i).2)
  refine ⟨σ,v,hσ,hv,hnorm,ht,fun hp' => ?_⟩
  obtain ⟨w,hw'⟩ := hw hp'
  exact ⟨V ∘ σ,w,fun n => he (σ n),hw'⟩

open ExpandedFA.Sobolev.HalfSpace

abbrev GraphFamily (P : Partition E univ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Fin P.count × Fin E.rank → SobolevSpace K M.dim ⊤ 1 p

variable [Fact (1 ≤ p)]

def evalGraph (P : Partition E univ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Fin P.count × Fin E.rank) (φ : Tests K (⊤ : Opens (Domain M.dim))) :
    GraphFamily P p →L[K] K :=
  (lpTestEvaluation (p := p) φ).comp
    ((PiLp.proj 1 (fun _ : DerivativeIndex M.dim 1 =>
      DomainLp K (⊤ : Opens (Domain M.dim)) p) (zeroIndex M.dim 1)).comp
      ((derivativeGraph K (⊤ : Opens (Domain M.dim)) 1 p).subtypeL.comp
        (ContinuousLinearMap.proj a)))

def wholeTest {D : Set (X M)} {φ : X M → K} (h : TestOn D φ) :
    Tests K (⊤ : Opens (Domain M.dim)) :=
  ⟨φ,h.1,h.2.1,subset_univ _⟩

def Agrees (P : Partition E univ) (d : PositiveDensity M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (V : GraphFamily P p) (A : Action E) :=
  ∀ a : Fin P.count × Fin E.rank, ∀ φ : X M → K, ∀ h : TestOn (localDomain P a.1) φ,
    evalGraph P p a (wholeTest h) V =
      A (liftTest E d (P.center a.1) a.2 (P.cut a.1) φ)

theorem whole_pair {D : Set (X M)} {φ : X M → K} (h : TestOn D φ)
    (v : DomainLp K (⊤ : Opens (Domain M.dim)) p) :
    lpDistribution v (wholeTest h) = ∫ y in D, v y * φ y := by
  rw [lpDistribution_apply]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (⊤ : Opens (Domain M.dim)).carrier) (f := fun y => (wholeTest h) y * v y) (μ := volume) (fun y hy => (hy (mem_univ _)).elim)).trans ?_
  rw [
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      show v y * φ y = 0 by rw [image_eq_zero_of_notMem_tsupport (mt (@h.2.2 y) hy), mul_zero])]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem evalGraph_eq (V : GraphFamily P p) (a : Fin P.count × Fin E.rank)
    {φ : X M → K} (h : TestOn (localDomain P a.1) φ) :
    evalGraph P p a (wholeTest h) V =
      ∫ y in localDomain P a.1, (V a).val (zeroIndex M.dim 1) y * φ y := by
  change lpTestEvaluation (wholeTest h) ((V a).val (zeroIndex M.dim 1)) = _
  rw [lpTestEvaluation_apply, whole_pair h]

abbrev patchOpens (P : Partition E univ) (j : Fin P.count) : Opens (X M) :=
  ⟨localDomain P j, localDomain_open P j⟩

def chartTest {j : Fin P.count} {φ : X M → K} (h : TestOn (localDomain P j) φ) :
    Tests K (patchOpens P j) :=
  ⟨φ, h.1, h.2.1, h.2.2⟩

/-- The test pairing is continuous on the graph of the interior patch. -/
def chartEval {j : Fin P.count} {φ : X M → K} (h : TestOn (localDomain P j) φ) :
    SobolevSpace K M.dim (patchOpens P j) 1 p →L[K] K :=
  (lpTestEvaluation (p := p) (chartTest h)).comp
    ((PiLp.proj 1 (fun _ : DerivativeIndex M.dim 1 =>
      DomainLp K (patchOpens P j) p) (zeroIndex M.dim 1)).comp
        (derivativeGraph K (patchOpens P j) 1 p).subtypeL)

theorem chart_pair {j : Fin P.count} {φ : X M → K} (h : TestOn (localDomain P j) φ)
    (v : DomainLp K (patchOpens P j) p) :
    lpDistribution v (chartTest h) = ∫ y in localDomain P j, v y * φ y := by
  rw [lpDistribution_apply]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem chartEval_eq {j : Fin P.count} {φ : X M → K} (h : TestOn (localDomain P j) φ)
    (v : SobolevSpace K M.dim (patchOpens P j) 1 p) :
    chartEval h v = lpDistribution (v.val (zeroIndex M.dim 1)) (chartTest h) :=
  lpTestEvaluation_apply _ _

/-- A first-order graph on just the target patch suffices to bound
the costs, even when its higher-order entries arise by transport. -/
theorem chart_graph_cost {A : Action E} (j : Fin P.count) (i : Fin E.rank)
    (v : SobolevSpace K M.dim (patchOpens P j) 1 p)
    (ha : ∀ φ : X M → K, ∀ h : TestOn (localDomain P j) φ,
      chartEval h v = A (liftTest E d (P.center j) i (P.cut j) φ))
    {n : ℕ} (hn : n ≤ 1) (w : Word M n) :
    weakCost d P p A j i w ≤ ENNReal.ofReal ‖v‖ := by
  have aux (α : DerivativeIndex M.dim 1)
      (he : ∀ φ : X M → K, ∀ h : TestOn (localDomain P j) φ,
        lpDistribution (v.val α) (chartTest h) =
          (-1 : K)^n * A (liftTest E d (P.center j) i (P.cut j) (partialD w φ))) :
      weakCost d P p A j i w ≤ ENNReal.ofReal ‖v‖ := by
    unfold weakCost
    refine iInf_le_of_le (⇑(v.val α)) (iInf_le_of_le ⟨Lp.memLp _, ?_⟩ ?_)
    · intro φ h
      exact (chart_pair h (v.val α)).symm.trans (he φ h)
    · refine (Lp.enorm_def (v.val α)).symm.le.trans ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v.val α)
  interval_cases n
  · apply aux (zeroIndex M.dim 1)
    intro φ h
    have he : partialD w φ = φ := by funext y; simp [partialD]
    rw [he, pow_zero, one_mul, ← chartEval_eq]
    exact ha φ h
  · let l := w 0
    apply aux (coordinateIndex l)
    intro φ h
    let ψ := testPartialCLM [l] (chartTest h)
    have e : partialD w φ = ⇑ψ := by
      funext y
      simp only [partialD, iteratedFDeriv_one_apply, ψ, testPartial_single_apply,
        coordinateVector, chartTest, l]
      rfl
    have hψ : TestOn (localDomain P j) (partialD w φ) := by
      rw [e]
      exact ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩
    have he : ψ = chartTest hψ := by
      ext y
      exact (congrFun e y).symm
    have hw := congrArg (fun T => T (chartTest h)) (coordinate_weak_derivatives_on v l)
    change lpDistribution (v.val (coordinateIndex l)) (chartTest h) =
      -(lpDistribution (v.val (zeroIndex M.dim 1)) ψ) at hw
    rw [hw, he, pow_one, neg_one_mul, ← chartEval_eq, ha]

theorem Agrees.cost {V : GraphFamily P p} {A : Action E}
    (ha : Agrees P d p V A) (j : Fin P.count) (i : Fin E.rank)
    {n : ℕ} (hn : n ≤ 1) (w : Word M n) :
    weakCost d P p A j i w ≤ ENNReal.ofReal ‖V‖ := by
  let r : patchOpens P j ≤ ⊤ := le_top
  refine (chart_graph_cost j i (C1Extension.restrictSobolev r (V (j,i))) ?_ hn w).trans
    (ENNReal.ofReal_le_ofReal ((C1Extension.restrictSobolev_norm_le r (V (j,i))).trans
      (norm_le_pi_norm V (j,i))))
  intro φ h
  rw [chartEval_eq]
  refine (C1Extension.lpDistribution_restrict r ((V (j,i)).val (zeroIndex M.dim 1))
    (chartTest h)).trans ?_
  have h' := ha (j,i) φ h
  change lpTestEvaluation (wholeTest h) ((V (j,i)).val (zeroIndex M.dim 1)) = _ at h'
  rw [lpTestEvaluation_apply] at h'
  exact h'

def graphCount (P : Partition E univ) : ℝ≥0 :=
  ∑ _j : Fin P.count, ∑ _i : Fin E.rank, ∑ n ∈ Finset.range 2, ∑ _w : Word M n, (1 : ℝ≥0)

theorem Agrees.estimate {V : GraphFamily P p} {A : Action E}
    (ha : Agrees P d p V A) :
    wNorm d P 1 p A ≤ graphCount P * ENNReal.ofReal ‖V‖ := by
  unfold graphCount wNorm
  simp only [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ENNReal.coe_one, one_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun w _ =>
      ha.cost j i (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) w

def IsAction (d : PositiveDensity M) (A : Action E) :=
  ∃ v : Sobolev.Distribution E d univ, v.act = A

theorem IsAction.add {A B : Action E} (hA : IsAction d A) (hB : IsAction d B) :
    IsAction d (A + B) := by
  obtain ⟨v,rfl⟩ := hA
  obtain ⟨w,rfl⟩ := hB
  refine ⟨⟨v.act + w.act, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro t ht
    rw [Pi.add_apply, v.outside t ht, w.outside t ht, add_zero]
  · intro t s ht hs
    simp only [Pi.add_apply, v.add t s ht hs, w.add t s ht hs]
    abel
  · intro c t ht
    simp only [Pi.add_apply, v.linear c t ht, w.linear c t ht, mul_add]
  · intro a i L hc hs
    obtain ⟨n,C,hC,hv⟩ := v.bound a i L hc hs
    obtain ⟨m,D,hD,hw⟩ := w.bound a i L hc hs
    refine ⟨max n m,C+D,add_nonneg hC hD,fun φ hφ B hB h => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hv φ hφ B hB fun j hj => h j (hj.trans (le_max_left _ _)))
      (hw φ hφ B hB fun j hj => h j (hj.trans (le_max_right _ _))))

theorem IsAction.smul {A : Action E} (hA : IsAction d A) (c : K) : IsAction d (c • A) := by
  obtain ⟨v,rfl⟩ := hA
  refine ⟨⟨c • v.act, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro t ht
    rw [Pi.smul_apply, v.outside t ht, smul_zero]
  · intro t s ht hs
    simp only [Pi.smul_apply, v.add t s ht hs, smul_add]
  · intro b t ht
    simp only [Pi.smul_apply, v.linear b t ht, smul_eq_mul, mul_left_comm]
  · intro a i L hc hs
    obtain ⟨n,C,hC,hv⟩ := v.bound a i L hc hs
    refine ⟨n, ‖c‖ * C, by positivity, fun φ hφ B hB h => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv φ hφ B hB h) (norm_nonneg _)

def compatiblePairs (P : Partition E univ) (d : PositiveDensity M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule K (GraphFamily P p × Action E) where
  carrier := {x | Agrees P d p x.1 x.2 ∧ IsAction d x.2}
  zero_mem' := by
    constructor
    · intro a φ h
      exact map_zero _
    · refine ⟨⟨0,fun _ _ => rfl,?_,?_,?_⟩,rfl⟩
      · simp
      · simp
      · intro a i L hc hs
        exact ⟨0,0,le_rfl,by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun a φ h => ?_, IsAction.add hx.2 hy.2⟩
    rw [Prod.fst_add, map_add, hx.1 a φ h, hy.1 a φ h]
    rfl
  smul_mem' := by
    intro c x hx
    refine ⟨fun a φ h => ?_, IsAction.smul hx.2 c⟩
    rw [Prod.smul_fst, map_smul, hx.1 a φ h]
    rfl

theorem factor_bounded {Y : Type*} {Z : Type*} [AddCommGroup Y] [Module K Y]
    [NormedAddCommGroup Z] [NormedSpace K Z] (T : Y →ₗ[K] Z) (l : Y →ₗ[K] K)
    (C : ℝ) (hb : ∀ y, ‖l y‖ ≤ C * ‖T y‖) :
    ∃ g : Z →L[K] K, ∀ y, g (T y) = l y := by
  have hs : Function.Surjective T.rangeRestrict := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  obtain ⟨s,he⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have ht (x : T.range) : T (s x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun he x)
  let f := (l.comp s).mkContinuous C (fun x => by
    simpa only [LinearMap.comp_apply, ht, Submodule.norm_coe] using hb (s x))
  obtain ⟨g,hg,-⟩ := exists_extension_norm_eq T.range f
  refine ⟨g, fun y => ?_⟩
  refine (hg (T.rangeRestrict y)).trans ?_
  change l (s (T.rangeRestrict y)) = l y
  have h := hb (s (T.rangeRestrict y) - y)
  rw [map_sub, map_sub, ht, show (T.rangeRestrict y).val = T y from rfl, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem factor_pairs {Y : Type*} {Z : Type*} [AddCommGroup Y] [Module K Y]
    [NormedAddCommGroup Z] [NormedSpace K Z] (S : Submodule K (Z × Y))
    (L : Y →ₗ[K] K) (C : ℝ) (h : ∀ z y, (z,y) ∈ S → ‖L y‖ ≤ C * ‖z‖) :
    ∃ g : Z →L[K] K, ∀ z y, (z,y) ∈ S → g z = L y := by
  let T := (LinearMap.fst K Z Y).comp S.subtype
  let l := L.comp ((LinearMap.snd K Z Y).comp S.subtype)
  obtain ⟨g,hg⟩ := factor_bounded T l C (fun y => h _ _ y.property)
  exact ⟨g,fun z y hy => hg ⟨(z,y),hy⟩⟩

theorem factor_action (L : Action E →ₗ[K] K)
    (hb : ∃ C : ℝ≥0, ∀ w : Sobolev.Distribution E d univ, w ∈ W P 1 p →
      ENNReal.ofReal ‖L w.act‖ ≤ C * wNorm d P 1 p w.act) :
    ∃ g : GraphFamily P p →L[K] K, ∀ V (v : Sobolev.Distribution E d univ),
      Agrees P d p V v.act → g V = L v.act := by
  obtain ⟨C,hC⟩ := hb
  let S := compatiblePairs P d p
  have hb' (V : GraphFamily P p) (A : Action E) (h : (V,A) ∈ S) :
      ‖L A‖ ≤ ((C * graphCount P : ℝ≥0) : ℝ) * ‖V‖ := by
    obtain ⟨ha,⟨v,he⟩⟩ := h
    change v.act = A at he
    subst A
    change Agrees P d p V v.act at ha
    have hv : v ∈ W P 1 p := ⟨isOpen_univ,Fact.out,ha.estimate.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
    change ‖L v.act‖ ≤ ((C * graphCount P : ℝ≥0) : ℝ) * ‖V‖
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc]
    exact (hC v hv).trans (mul_le_mul_right ha.estimate _)
  obtain ⟨g,hg⟩ := factor_pairs (K := K) (Z := GraphFamily P p) (Y := Action E) S L ((C * graphCount P : ℝ≥0) : ℝ) hb'
  exact ⟨g,fun V v ha => hg V v.act ⟨ha,v,rfl⟩⟩

theorem compactRellich : Specs.IndexGeometry.GEO12.WeakEmbedding.compactRellich := by
  intro M _ K _ E d P p hp hfin u hu hb
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨σ,v,hσ,hv,hlim,ht,hw⟩ := strong_rellich hfin.ne u hu hb
  refine ⟨σ,hσ,v,hv,hlim,fun h => ?_⟩
  obtain ⟨V,w,he,hweak⟩ := hw h
  have ha (n : ℕ) : Agrees P d p (V n) (u (σ n)).act := by
    intro a φ hφ
    exact (evalGraph_eq (V n) a hφ).trans (he n a φ hφ)
  have hw' : Agrees P d p w v.act := by
    intro a φ hφ
    exact tendsto_nhds_unique ((hweak (evalGraph P p a (wholeTest hφ))).congr
      (fun n => ha n a φ hφ)) (ht _)
  refine ⟨⟨isOpen_univ,hp,hw'.estimate.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩, fun L hL => ?_⟩
  obtain ⟨g,hg⟩ := factor_action L hL
  rw [← hg w v hw']
  exact (hweak g).congr fun n => hg (V n) _ (ha n)

end Reconstruction

section Density
open ExpandedFA.Sobolev ExpandedFA.Distributions
variable {P : Partition E univ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {χ : Fin P.count → M → ℝ}

/-- Smooth representatives of all the whole-space graphs at once. -/
def SmoothFamily (V : GraphFamily P p) (f : Fin P.count → Fin E.rank → X M → K) :=
  ∀ j i, ContDiff ℝ ∞ (f j i) ∧ (V (j,i)).val (zeroIndex M.dim 1) =ᵐ[volume] f j i

theorem synthesis_action (ν : DensityMeasure d) (P : Partition E univ)
    {χ : Fin P.count → M → ℝ} (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    {f : Fin P.count → Fin E.rank → X M → K} (hf : ∀ j i, Continuous (f j i))
    {t : DualField E} (ht : Test E univ t) :
    regularAction ν univ (synthesize P χ f) t =
      ∑ j, ∑ i, regularAction ν univ (insertComponent E (P.center j) i (χ j) (f j i)) t := by
  have hi (j i) := (integrate_insert ν P j i (hχ j) (hs j)
    (hf j i).stronglyMeasurable (hf j i).locallyIntegrable t ht).1
  simp only [regularAction, synthesize, Measure.restrict_univ, map_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi j i))]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hi j i)

/-- Evaluate approximants in their original charts. The second cutoffs
are one on the partition supports, so the limiting dual pieces sum to u. -/
theorem synthesis_limit (ν : DensityMeasure d)
    (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    {u : Sobolev.Distribution E d univ} {V : GraphFamily P p}
    (ha : Agrees P d p V u.act) {v : ℕ → GraphFamily P p}
    {f : ℕ → Fin P.count → Fin E.rank → X M → K}
    (hf : ∀ n, SmoothFamily (v n) (f n)) (hlim : Tendsto v atTop (𝓝 V))
    (t : DualField E) (ht : Test E univ t) :
    Tendsto (fun n => regularAction ν univ (synthesize P χ (f n)) t) atTop (𝓝 (u.act t)) := by
  have hd (j i) := dualPiece_test P j i ht
  have hu : u.act t = ∑ j, ∑ i, u.act (dualPiece P j i t) := by
    refine (congrArg u.act (dualPiece_sum P t).symm).trans ?_
    rw [act_sum u _ _ (fun j => test_sum _ _ (hd j))]
    exact Finset.sum_congr rfl fun j _ => act_sum u _ _ (hd j)
  rw [hu]
  refine Tendsto.congr (fun n => (synthesis_action ν P hχ hs
    (fun j i => (hf n j i).1.continuous) ht).symm) ?_
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨hφ, he⟩ := pieceTest_spec d P j i (hχ j) (hs j) (h1 j) t ht
  have hV := (ha (j,i) _ hφ).trans (congrArg u.act he)
  rw [← hV]
  refine (((evalGraph P p (j,i) (wholeTest hφ)).continuous.tendsto V).comp hlim).congr ?_
  intro n
  have hc := (hf n j i).1.continuous
  rw [Function.comp_apply, evalGraph_eq (v n) (j,i) hφ, regularAction,
    Measure.restrict_univ, (integrate_insert ν P j i (hχ j) (hs j)
      hc.stronglyMeasurable hc.locallyIntegrable t ht).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hf n j i).2] with y hy
  rw [hy]

/-- Relocalizing a smooth synthesis in one destination chart is a bounded
linear operation on the full family of first-order graphs. -/
theorem synthesis_transport [CompactSpace M] (ν : DensityMeasure d) (hp : p ≠ ⊤)
    (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (j : Fin P.count) (i : Fin E.rank) :
    ∃ T : GraphFamily P p →L[K] SobolevSpace K M.dim (patchOpens P j) 1 p,
      ∀ V f, SmoothFamily V f → ∀ φ : X M → K, ∀ h : TestOn (localDomain P j) φ,
        chartEval h (T V) =
          regularAction ν univ (synthesize P χ f) (liftTest E d (P.center j) i (P.cut j) φ) := by
  choose U hU using fun b k =>
    Support.BundleOverlapTransport.bundleOverlapTransport P (P.center b) k (χ b)
      (hχ b) (hs b) j i (patchOpens P j) rfl hp
  let T : GraphFamily P p →L[K] SobolevSpace K M.dim (patchOpens P j) 1 p :=
    ∑ b, ∑ k, (U b k).comp (ContinuousLinearMap.proj (b,k))
  refine ⟨T, ?_⟩
  intro V f hf φ h
  rw [synthesis_action ν P hχ hs (fun b k => (hf b k).1.continuous)
    (lift_is_test d P j i h)]
  simp only [T, sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  have hsec := insertComponent_smooth (E := E) (P.center b) k (hχ b) (hs b) (hf b k).1
  have hc : ContinuousSection (insertComponent E (P.center b) k (χ b) (f b k)) := by
    intro a l
    simpa only [univ_inter] using (hsec a l).continuousOn
  rw [integrate_lift ν P j i hc h, chartEval_eq, chart_pair]
  apply integral_congr_ae
  exact (hU b k (V (b,k)) (f b k) (hf b k).1 (hf b k).2).mono fun y hy =>
    congrArg (· * φ y) hy

/-- The source and destination pairings have the same limit. Subtract
the transported graphs to control each weak derivative of the error. -/
theorem synthesis_convergence [CompactSpace M] (ν : DensityMeasure d) (hp : p ≠ ⊤)
    (hχ : ∀ j, ScalarOn M univ (χ j))
    (hs : ∀ j, tsupport (χ j) ⊆ patch E (P.center j))
    (h1 : ∀ j x, x ∈ tsupport (P.cut j) → χ j x = 1)
    {u : Sobolev.Distribution E d univ} {V : GraphFamily P p}
    (ha : Agrees P d p V u.act) {v : ℕ → GraphFamily P p}
    {f : ℕ → Fin P.count → Fin E.rank → X M → K}
    (hf : ∀ n, SmoothFamily (v n) (f n)) (hlim : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => wNorm d P 1 p (u.act - regularAction ν univ (synthesize P χ (f n))))
      atTop (𝓝 0) := by
  let A (n : ℕ) := u.act - regularAction ν univ (synthesize P χ (f n))
  have ht := synthesis_limit ν hχ hs h1 ha hf hlim
  have cost (j : Fin P.count) (i : Fin E.rank) (k : ℕ) (hk : k ≤ 1) (w : Word M k) :
      Tendsto (fun n => weakCost d P p (A n) j i w) atTop (𝓝 0) := by
    obtain ⟨T,hT⟩ := synthesis_transport ν hp hχ hs j i
    have htv : Tendsto (fun n => T (v n)) atTop (𝓝 (T V)) :=
      (T.continuous.tendsto V).comp hlim
    have he (φ : X M → K) (h : TestOn (localDomain P j) φ) :
        chartEval h (T V) = u.act (liftTest E d (P.center j) i (P.cut j) φ) :=
      tendsto_nhds_unique ((((chartEval h).continuous.tendsto (T V)).comp htv).congr
        (fun n => hT _ _ (hf n) φ h)) (ht _ (lift_is_test d P j i h))
    have hb (n : ℕ) : weakCost d P p (A n) j i w ≤ ENNReal.ofReal ‖T V - T (v n)‖ := by
      refine chart_graph_cost j i (T V - T (v n)) ?_ hk w
      intro φ h
      rw [map_sub, he, hT _ _ (hf n)]
      rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => bot_le) hb
    simpa only [sub_self, norm_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := T V)).sub htv).norm
  simpa only [wNorm, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum (Finset.range (1+1)) fun k hk => tendsto_finsetSum Finset.univ fun w _ =>
        cost j i k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w)

theorem compactDensity : Specs.IndexGeometry.GEO12.WeakEmbedding.compactDensity := by
  intro M _ K _ E d ν P p hp hfin u hu ε hε
  have : Fact (1 ≤ p) := ⟨hp⟩
  choose χ hχ hs h1 using second_cutoff P
  choose G g F he _hz hF hlim using chart_density hfin.ne hu
  let V : GraphFamily P p := fun a => G a.1 a.2
  let v : ℕ → GraphFamily P p := fun n a => g a.1 a.2 n
  let f := fun n j i => F j i n
  have ha : Agrees P d p V u.act := by
    intro a φ h
    exact (evalGraph_eq V a h).trans (he a.1 a.2 φ h)
  have hf (n : ℕ) : SmoothFamily (v n) (f n) := fun j i => hF j i n
  have hv : Tendsto v atTop (𝓝 V) := tendsto_pi_nhds.mpr fun a => hlim a.1 a.2
  have h := synthesis_convergence ν hfin.ne hχ hs h1 ha hf hv
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨synthesize P χ (f n), synthesize_smooth P hχ hs (fun j i => (hf n j i).1), hn⟩

end Density

end IndexGeometry.GEO12.WeakEmbedding
