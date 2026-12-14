import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SmoothWeakSolution
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AllOrdersSmooth
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EllipticBootstrap
import MathGenome.Internal.LinearPDE.P201.Common.InteriorTesting

import MathGenome.Internal.RiemannianGeometry01.Geo0701.AllOrdersSmooth
import MathGenome.Internal.RiemannianGeometry01.Geo0701.EllipticBootstrap
noncomputable section

open Set Metric MeasureTheory P201Specs P201Specs.InteriorH2 P201Specs.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

namespace Geo0701.SmoothWeakSolution

open Spec

private theorem smoothPartial {n : ℕ} {V : Domain n} {h : Space n → ℝ}
    (hh : ContDiffOn ℝ 2 h V) (i : Fin n) :
    ContDiffOn ℝ 1 (coordinatePartial i h) V :=
  (hh.fderiv_of_isOpen V.isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- The Hilbert weak gradient agrees almost everywhere with the classical
gradient of a smooth representative, using only interior regularity. -/
private theorem gradient_ae {n : ℕ} {V : Domain n} {v : H ℝ V 1} {h : Space n → ℝ}
    (hh : ContDiffOn ℝ 2 h V)
    (hv : (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V] h) :
    (hGradient v : Space n → Space n) =ᵐ[domainMeasure V] gradient h := by
  have huv : regularDistribution V (hUnderlying V 1 v) = regularDistribution V h :=
    (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 _)
      (hh.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)).mpr hv
  have hcomp (i : Fin n) :
      (hFirstDerivative v i : Space n → ℝ) =ᵐ[domainMeasure V] coordinatePartial i h := by
    have hc : ContDiffOn ℝ (({i} : MultiIndex n).card : ℕ) h V :=
      hh.of_le (by simp)
    have hclass := P102.U4.derivative_classicalCompatibility n ℝ V {i} h hc
    change distributionDerivative {i} (regularDistribution V h) =
      regularDistribution V (multiPartial h {i}) at hclass
    have hp : multiPartial h {i} = coordinatePartial i h := by
      simp [P201Specs.multiPartial, P102.U4.multiPartial, P102.U4.partialWord]
    rw [hp] at hclass
    have hweak := P201.hilbertDerivativeDistribution V 1 v ⟨{i}, by simp⟩
    change distributionDerivative {i} (regularDistribution V (hUnderlying V 1 v)) =
      regularDistribution V (hFirstDerivative v i) at hweak
    rw [huv] at hweak
    exact (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 _)
      ((smoothPartial hh i).continuousOn.locallyIntegrableOn V.isOpen.measurableSet)).mp
      (hweak.symm.trans hclass)
  have hgrad : (hGradient v : Space n → Space n) =ᵐ[domainMeasure V]
      fun y => WithLp.toLp 2 (fun i => hFirstDerivative v i y) := MemLp.coeFn_toLp _
  filter_upwards [hgrad, ae_all_iff.mpr hcomp] with y hy hparts
  rw [hy]
  exact PiLp.ext fun i => hparts i

private theorem divergence_expansion {n : ℕ} {Ω : Domain n}
    {A : MatrixField n} {h : Space n → ℝ}
    (hA : ContDiffOn ℝ 1 A Ω) (hh : ContDiffOn ℝ 2 h Ω)
    {x : Space n} (hx : x ∈ Ω) :
    divergence (fun y => operator A y (gradient h y)) x =
      (∑ i : Fin n, ∑ j : Fin n, A x i j * coordinatePartial i (coordinatePartial j h) x) +
      (∑ i : Fin n, ∑ j : Fin n,
        coordinatePartial i (fun y => A y i j) x * coordinatePartial j h x) := by
  have hentry (i j : Fin n) : ContDiffOn ℝ 1 (fun y => A y i j) Ω :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  have hflux (i : Fin n) :
      (fun y => operator A y (gradient h y) i) =
        fun y => ∑ j : Fin n, A y i j * coordinatePartial j h y := by
    funext y
    rfl
  have hterm (i j : Fin n) :
      DifferentiableAt ℝ (fun y => A y i j * coordinatePartial j h y) x :=
    ((hentry i j).mul (smoothPartial hh j)).differentiableOn (by simp) x hx
      |>.differentiableAt (Ω.isOpen.mem_nhds hx)
  simp only [P201Specs.divergence, hflux]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (fun j _ => hterm i j)]
  simp only [sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul
    ((hentry i j).differentiableOn (by simp) x hx |>.differentiableAt (Ω.isOpen.mem_nhds hx))
    ((smoothPartial hh j).differentiableOn (by simp) x hx
      |>.differentiableAt (Ω.isOpen.mem_nhds hx))]
  simp [coordinatePartial, mul_comm]

private theorem classicalEquation {n : ℕ} (hn : 1 ≤ n) {Ω : Domain n}
    {A : Space n → Space n →L[ℝ] Space n} {u h : Space n → ℝ}
    (hA : ContDiffOn ℝ 1 A Ω) (hh : ContDiffOn ℝ 2 h Ω)
    (hrep : h =ᵐ[domainMeasure Ω] u) (hu : LocallyH Ω 1 u)
    (heq : LocalWeakEquation Ω A u (fun _ => 0)) :
    ∀ x ∈ Ω, divergence (fun y => A y (gradient h y)) x = 0 := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let V : Domain n := ⟨ball x (r / 2), isOpen_ball⟩
  have hs : closure (V : Set (Space n)) ⊆ closedBall x (r / 2) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hV : RelativelyCompactIn V Ω :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs,
      hs.trans ((closedBall_subset_ball (by linarith)).trans hrΩ)⟩
  have hVΩ : (V : Set (Space n)) ⊆ Ω := subset_closure.trans hV.2
  obtain ⟨v, hv⟩ := hu V hV
  have hrepV : h =ᵐ[domainMeasure V] u := ae_restrict_of_ae_restrict_of_subset hVΩ hrep
  have hg := gradient_ae (hh.mono hVΩ) (hv.trans hrepV.symm)
  have htest : ∀ φ : Test ℝ V,
      weakNegativeDivergence V (fun y => A y (gradient h y)) φ =
        ∫ y in V, (0 : ℝ) * φ y := by
    intro φ
    refine (integral_congr_ae ?_).trans (heq V hV v hv φ)
    filter_upwards [hg] with y hy
    rw [hy]
  have hclass := (P201.InteriorTesting.classicalTesting hn V A h (fun _ => 0)
    (hA.mono hVΩ) (hh.mono hVΩ) continuousOn_const).mpr htest
  exact neg_eq_zero.mp (hclass x (mem_ball_self (by positivity)))

/-- Conditional Euclidean regularity for the local H¹ formulation. -/
theorem smoothWeakSolution_conditional (smooth : Geo0701.Specs.AllOrdersSmooth)
    (bootstrap : Geo0701.EllipticBootstrap.Spec.ellipticBootstrap) :
    Spec.smoothWeakSolution := by
  intro n hn a R A u Ω hA hell hu heq
  have hop : ContDiffOn ℝ ∞ (operator A) Ω :=
    (matrixOperator (n := n)).contDiff.comp_contDiffOn hA
  have hall : Geo0701.Specs.LocallyAllSobolevOrders (ball a R) u := by
    intro b r _ hsub m
    exact bootstrap hn hop hell hu heq m ⟨ball b r, isOpen_ball⟩
      ⟨(isCompact_closedBall b r).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall), hsub⟩
  obtain ⟨h, hh, hrep, _, _⟩ := smooth n hn a R u hall
  have hh₂ : ContDiffOn ℝ 2 h Ω := hh.of_le (by simp)
  have hd := classicalEquation hn (hop.of_le (by simp)) hh₂ hrep hu heq
  refine ⟨h, hh, hrep, hd, ?_, ?_⟩
  · intro x hx
    rw [← divergence_expansion (hA.of_le (by simp)) hh₂ hx]
    exact hd x hx
  · intro w hw hwu
    exact Measure.eqOn_open_of_ae_eq (hwu.trans hrep.symm) Ω.isOpen hw hh.continuousOn

/-- Conditional Euclidean regularity for the global H¹ compact-test formulation. -/
theorem smoothWeakSolutionOfWeakEquation_conditional (smooth : Geo0701.Specs.AllOrdersSmooth)
    (bootstrap : Geo0701.EllipticBootstrap.Spec.ellipticBootstrap)
    (localize : Geo0701.EllipticBootstrap.Spec.localWeakEquationOfWeakEquation) :
    Spec.smoothWeakSolutionOfWeakEquation := by
  intro n hn a R A Ω u hA hell heq
  obtain ⟨hu, hlocal⟩ := localize heq
  exact smoothWeakSolution_conditional smooth bootstrap hn a R A _ hA hell hu hlocal

end Geo0701.SmoothWeakSolution

theorem _root_.«Geo0701».«SmoothWeakSolution».«smoothWeakSolution» : _root_.«Geo0701».«SmoothWeakSolution».«Spec».«smoothWeakSolution» :=
  @_root_.«Geo0701».«SmoothWeakSolution».«smoothWeakSolution_conditional» (@_root_.«Geo0701».«allOrdersSmooth») (@_root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrap»)
theorem _root_.«Geo0701».«SmoothWeakSolution».«smoothWeakSolutionOfWeakEquation» : _root_.«Geo0701».«SmoothWeakSolution».«Spec».«smoothWeakSolutionOfWeakEquation» :=
  @_root_.«Geo0701».«SmoothWeakSolution».«smoothWeakSolutionOfWeakEquation_conditional» (@_root_.«Geo0701».«allOrdersSmooth») (@_root_.«Geo0701».«EllipticBootstrap».«ellipticBootstrap») (@_root_.«Geo0701».«EllipticBootstrap».«localWeakEquationOfWeakEquation»)
