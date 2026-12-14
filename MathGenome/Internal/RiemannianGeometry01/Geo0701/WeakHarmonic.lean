import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakHarmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SmoothWeakSolution
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter TopologicalSpace Metric
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open P201Specs (Space Domain)
open P201Specs.InteriorH2
open Geo0701.WeakLaplacianSpec
open Specs.Geo0701.LocalScalarCalculus
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace Geo0701.WeakHarmonic

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private def lpCoordinates (n : ℕ) : Euclidean n ≃L[ℝ] Space n :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm

private theorem smoothAt_of_chart (c : TangentIndex S) {p : M} (hp : p ∈ (chart c).source)
    {W : Set (Space n)} (hW : IsOpen W) (hpW : chart c p ∈ W)
    {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    {f : M → ℝ} (he : F ∘ chart c =ᶠ[𝓝 p] f) :
    SmoothAt (S := S) f p := by
  apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1 c.property hp
  let L := lpCoordinates n
  exact ⟨L ⁻¹' W, hW.preimage L.continuous, hpW, F ∘ L,
    hF.comp L.contDiff.contDiffOn (fun _ hy => hy), he⟩

private theorem coordinateDerivative_of_chart (c : TangentIndex S)
    {p : M} (hp : p ∈ (chart c).source) (i : Fin n)
    {W : Set (Space n)} (hW : IsOpen W) (hpW : chart c p ∈ W)
    {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    {f : M → ℝ} (he : F ∘ chart c =ᶠ[𝓝 p] f) :
    coordinateDerivative c i f p = fderiv ℝ F (chart c p) (P201Specs.coordinate n i) := by
  let L := lpCoordinates n
  have hs := smoothAt_of_chart c hp hW hpW hF he
  rw [P202.Geometry.GreenDivergenceCore.coordinateDerivative_ambient c p hp i
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs)
    (F ∘ L) (L ⁻¹' W) (hW.preimage L.continuous) hpW
    (hF.comp L.contDiff.contDiffOn (fun _ hy => hy)) he]
  change fderiv ℝ (F ∘ ⇑L.toContinuousLinearMap) (c.val p).val (Pi.single i 1) = _
  have hd : DifferentiableAt ℝ F (L.toContinuousLinearMap (c.val p).val) :=
    ((hF _ hpW).contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)
  have hchain := fderiv_comp (c.val p).val hd L.toContinuousLinearMap.differentiableAt
  rw [L.toContinuousLinearMap.fderiv] at hchain
  have hcoord : L (Pi.single i 1) = P201Specs.coordinate n i := by
    apply WithLp.ofLp_injective
    ext j
    simp [L, lpCoordinates, P201Specs.coordinate, P102.U4.coordinateVector,
      EuclideanSpace.basisFun_apply]
  calc
    _ = fderiv ℝ F (chart c p) (L (Pi.single i 1)) :=
      congrArg (fun d : Euclidean n →L[ℝ] ℝ => d (Pi.single i 1)) hchain
    _ = _ := congrArg (fderiv ℝ F (chart c p)) hcoord

private theorem laplacian_of_chart (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (c : TangentIndex S) {p : M} (hp : p ∈ (chart c).source)
    (v : SmoothManifolds.TangentData.GlobalSmooth S)
    {W : Set (Space n)} (hW : IsOpen W) (hWt : W ⊆ (chart c).target)
    (hpW : chart c p ∈ W) {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    (he : F ∘ chart c =ᶠ[𝓝 p] v.val) :
    laplacian g C v p = (rho g c p)⁻¹ *
      P201Specs.divergence (fun y => coefficientOperator g c y (P201Specs.gradient F y))
        (chart c p) := by
  let X := P202.ScalarData.gradient g v
  have hbase (q : M) (hq : q ∈ (chart c).source) : q ∈ (tangentBundle S).baseSet c :=
    (tangentRealization S).baseSet c ▸ hq
  have hA := (Geo0701.MetricEllipticity.smooth g c).mono hWt
  let flux := fun y => coefficientOperator g c y (P201Specs.gradient F y)
  have hflux (i : Fin n) : ContDiffOn ℝ ∞ (fun y => flux y i) W := by
    have hpart (j : Fin n) : ContDiffOn ℝ ∞
        (fun y => fderiv ℝ F y (P201Specs.coordinate n j)) W :=
      (hF.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
    change ContDiffOn ℝ ∞
      (fun y => ∑ j : Fin n, coefficientMatrix g c y i j *
        fderiv ℝ F y (P201Specs.coordinate n j)) W
    exact ContDiffOn.sum fun j _ => ((contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j)).mul (hpart j)
  have hc : ContinuousAt (chart c) p :=
    ((chart c).continuousOn p hp).continuousAt ((chart c).open_source.mem_nhds hp)
  have hfluxEq (i : Fin n) :
      (fun y => flux y i) ∘ chart c =ᶠ[𝓝 p] (fun q => rho g c q * component c X i q) := by
    filter_upwards [(chart c).open_source.mem_nhds hp,
      hc.eventually (hW.mem_nhds hpW), he.eventuallyEq_nhds] with q hq hqW hqv
    rw [Geo0701.C0109.scalar_calculus.2.2.2.2.2.1 g v c ⟨q, hbase q hq⟩ i]
    change (∑ j : Fin n, (chartDensity g c (chart c q) *
      (metricMatrix g c ((chart c).symm (chart c q)))⁻¹ i j) *
        fderiv ℝ F (chart c q) (P201Specs.coordinate n j)) =
      rho g c q * ∑ j : Fin n, (metricMatrix g c q)⁻¹ i j * coordinateDerivative c j v.val q
    simp only [chartDensity, (chart c).left_inv hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coordinateDerivative_of_chart c hq j hW hqW hF hqv, mul_assoc]
  change divergence C X p = _
  rw [Geo0701.C0109.scalar_calculus.2.2.2.2.2.2.1 g C hC X c ⟨p, hbase p hp⟩]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact coordinateDerivative_of_chart c hp i hW hpW (hflux i) (hfluxEq i)

open private continuousOn_of_locallyLipschitz from MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartEquation

theorem regularity : WeakHarmonicSpec.regularityType.{u} := by
  intro n M _ _ S hn g C hC U f hf hΔ p hpU
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let c : TangentIndex S := ⟨e, he⟩
  have hp : p ∈ (chart c).source := hpe
  let a := chart c p
  let D := chartDomain c U
  have ha : a ∈ D := by
    refine ⟨(chart c).map_source hp, ?_⟩
    change (chart c).symm (chart c p) ∈ (U : Set M)
    rw [(chart c).left_inv hp]
    exact hpU
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp D.isOpen a ha
  let R := r / 2
  let W : Domain n := ⟨ball a R, isOpen_ball⟩
  have hWD : (W : Set (Space n)) ⊆ D := (ball_subset_ball (half_le_self hr.le)).trans hrD
  have hWt : (W : Set (Space n)) ⊆ (chart c).target := hWD.trans inter_subset_left
  have haW : a ∈ W := mem_ball_self (half_pos hr)
  have hn' : 1 ≤ n := by omega
  have hH : LocallyH W 1 (f ∘ (chart c).symm) := by
    intro V hV
    exact Geo0701.WeakChartEquation.locallyH1 g U f c hn' hf V ⟨hV.1, hV.2.trans hWD⟩
  have hEq : LocalWeakEquation W (coefficientOperator g c) (f ∘ (chart c).symm) 0 := by
    intro V hV
    exact Geo0701.WeakChartEquation.harmonic g U f c hn' hf hΔ V ⟨hV.1, hV.2.trans hWD⟩
  obtain ⟨F, hF, _, hdiv, _, hunique⟩ :=
    Geo0701.SmoothWeakSolution.smoothWeakSolution hn' a R (coefficientMatrix g c)
      (f ∘ (chart c).symm) ((Geo0701.MetricEllipticity.smooth g c).mono hWt)
      ((Geo0701.MetricEllipticity.localBounds g c).2 W hWt) hH hEq
  have hcont : ContinuousOn (f ∘ (chart c).symm) W :=
    (continuousOn_of_locallyLipschitz hf).comp ((chart c).symm.continuousOn.mono hWt)
      (fun _ hx => (hWD hx).2)
  have hpoint := hunique _ hcont EventuallyEq.rfl
  have hc : ContinuousAt (chart c) p :=
    ((chart c).continuousOn p hp).continuousAt ((chart c).open_source.mem_nhds hp)
  have hlocal : F ∘ chart c =ᶠ[𝓝 p] f := by
    filter_upwards [(chart c).open_source.mem_nhds hp, hc.eventually (W.isOpen.mem_nhds haW)]
      with q hq hqW
    simpa only [Function.comp_apply, (chart c).left_inv hq] using (hpoint hqW).symm
  have hs := smoothAt_of_chart c hp W.isOpen haW hF hlocal
  refine ⟨hs, ?_⟩
  obtain ⟨v, hv⟩ := Geo0701.LocalScalarCalculus.exists_representative_at hs
  rw [(Geo0701.LocalScalarCalculus.representative_calculus g C f p v hv).2.2.2.2,
    laplacian_of_chart g C hC c hp v W.isOpen hWt haW hF (hlocal.trans hv.symm)]
  exact mul_eq_zero_of_right _ (hdiv a haW)

end Geo0701.WeakHarmonic
