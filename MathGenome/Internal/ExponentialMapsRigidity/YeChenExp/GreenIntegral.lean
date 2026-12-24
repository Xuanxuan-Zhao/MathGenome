import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.GreenIntegral
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ChartRegionStokes
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

/-!
Green identities in the complex plane. The coordinate proof uses the P202 local
graph integrals with C¹ coefficients. The Jordan and circular specializations
identify the induced signs in the standard real-imaginary orientation.
-/

noncomputable section

open Set MeasureTheory Filter Metric Module
open scoped Topology ContDiff Manifold BigOperators

namespace YeChenExp

open Specs.YeChenExp.GreenIntegral
open P202Specs.PlanarRegionTopology P202Specs.ChartRegionStokes
open P202Specs.BoundaryGraphDirections P202Specs.ContinuousGraphFlux
open P202.ChartRegionStokes P202.ContinuousGraphFlux

private theorem curl_continuousOn {U : Set Plane} (hU : IsOpen U)
    {omega : OneForm} (homega : ContDiffOn ℝ 1 omega U) :
    ContinuousOn (exteriorCoefficient omega) U := by
  have hd := homega.continuousOn_fderiv_of_isOpen hU (by simp)
  exact (hd.clm_apply continuousOn_const |>.clm_apply continuousOn_const).sub
    (hd.clm_apply continuousOn_const |>.clm_apply continuousOn_const)

private theorem greenBulk_integrable (R : PlanarRegion) {U : Set Plane} (hU : IsOpen U)
    (hRU : R.carrier ⊆ U) {omega : OneForm} (homega : ContDiffOn ℝ 1 omega U) :
    IntegrableOn (exteriorCoefficient omega) R.carrier :=
  ((curl_continuousOn hU homega).mono hRU).integrableOn_compact
    R.compact_closure

/-- A smooth cutoff gives a global C¹ extension agreeing on a neighborhood of the compact set. -/
private theorem extendNearCompact {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hRU : K ⊆ U) {omega : X → Y}
    (homega : ContDiffOn ℝ 1 omega U) :
    ∃ eta : X → Y, ContDiff ℝ 1 eta ∧ HasCompactSupport eta ∧
      ∀ x ∈ K, eta =ᶠ[𝓝 x] omega := by
  obtain ⟨L, hL, hLclosed, hKL, hLU⟩ :=
    exists_compact_closed_between hK hU hRU
  obtain ⟨f, hf, hfzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, X))
      (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hfL : tsupport (f : X → ℝ) ⊆ L := by
    apply closure_minimal _ hLclosed
    intro x hx
    by_contra hn
    exact hx (hfzero x hn)
  have hfcompact : HasCompactSupport (f : X → ℝ) :=
    hL.of_isClosed_subset isClosed_closure hfL
  have hfU : tsupport (f : X → ℝ) ⊆ U := hfL.trans hLU
  refine ⟨fun x => f x • omega x, ?_, hfcompact.smul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (f : X → ℝ)
    · exact ((contMDiff_iff_contDiff.mp f.contMDiff).of_le (by simp)).contDiffAt.smul
        (homega.contDiffAt (hU.mem_nhds (hfU hx)))
    · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz]
  · intro x hx
    filter_upwards [hf.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

private theorem greenBulk_sum {ι : Type*} (a : Finset ι) (R : PlanarRegion)
    (omega : ι → OneForm) (ho : ∀ i ∈ a, ContDiff ℝ 1 (omega i)) :
    bulkIntegral R (fun y => ∑ i ∈ a, omega i y) = ∑ i ∈ a, bulkIntegral R (omega i) := by
  unfold bulkIntegral
  rw [show (fun x => exteriorCoefficient (fun y => ∑ i ∈ a, omega i y) x) =
      (fun x => ∑ i ∈ a, exteriorCoefficient (omega i) x) by
    funext x
    exact exteriorCoefficient_sum a omega x (fun i hi => (ho i hi).differentiable (by simp) x)]
  rw [integral_finsetSum]
  intro i hi
  exact greenBulk_integrable R isOpen_univ (subset_univ _) (ho i hi).contDiffOn

private theorem decomposeSupportedForm {ι : Type*} (U : ι → Set Plane)
    (hU : ∀ i, IsOpen (U i)) (hcover : (univ : Set Plane) ⊆ ⋃ i, U i)
    {omega : OneForm} (ho : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) :
    ∃ (a : Finset ι) (eta : ι → OneForm),
      (∀ i, ContDiff ℝ 1 (eta i)) ∧ (∀ i, HasCompactSupport (eta i)) ∧
      (∀ i, tsupport (eta i) ⊆ U i) ∧
      omega = fun x => ∑ i ∈ a, eta i x := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Plane)) isClosed_univ U hU hcover
  let a : Finset ι := (ρ.locallyFinite.finite_nonempty_inter_compact hc).toFinset
  let eta : ι → OneForm := fun i x => ρ i x • omega x
  refine ⟨a, eta, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ρ i).contMDiff.contDiff.of_le (by simp) |>.smul ho
  · intro i
    change HasCompactSupport ((fun x => ρ i x) • omega)
    exact hc.smul_left
  · intro i
    change tsupport ((fun x => ρ i x) • omega) ⊆ U i
    exact (tsupport_smul_subset_left (fun x => ρ i x) omega).trans (hρ i)
  · funext x
    by_cases hx : omega x = 0
    · simp [eta, hx]
    · have hsupp : Function.support (fun i => ρ i x) ⊆ a := by
        intro i hi
        change i ∈ (ρ.locallyFinite.finite_nonempty_inter_compact hc).toFinset
        rw [Set.Finite.mem_toFinset]
        exact ⟨x, hi, subset_tsupport _ hx⟩
      calc
        omega x = (∑ᶠ i, ρ i x) • omega x := by rw [ρ.sum_eq_one (mem_univ x), one_smul]
        _ = (∑ i ∈ a, ρ i x) • omega x := by rw [finsum_eq_sum_of_support_subset _ hsupp]
        _ = ∑ i ∈ a, eta i x := by simp only [Finset.sum_smul, eta]

private lemma scalarGreen {R : PlanarRegion}
    {s : Fin R.boundaryCount → ℝ} {i : Fin R.boundaryCount} {t : ℝ} {O : Set Plane}
    (G : LocalDirectedBoundaryGraph R s i t O) (hs : s i = 1 ∨ s i = -1)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hO : tsupport f ⊆ O) :
    bulkIntegral R (scalarOneForm G.arc.axis f) =
      boundaryIntegral R (scalarOneForm G.arc.axis f) s := by
  have htrace := local_graph_boundaryIntegral G hs (f := fun x => -f x)
    hf.continuous.neg (by
      intro x hx
      apply hO
      apply subset_tsupport f
      exact neg_ne_zero.mp hx)
  have htrace' : -(∫ x : ℝ, f (frame 0 G.arc.axis (x,G.height x))) =
      boundaryIntegral R (scalarOneForm G.arc.axis f) s := by
    change -(∫ x : ℝ, f (frame 0 G.arc.axis (x,G.height x))) =
      boundaryIntegral R (fun z => (-f z) • innerSL ℝ G.arc.axis) s
    simpa only [integral_neg] using htrace
  unfold bulkIntegral
  have hcoeff : exteriorCoefficient (scalarOneForm G.arc.axis f) =
      (fun x => fderiv ℝ f x (quarterTurn G.arc.axis)) := by
    funext x
    exact scalarOneForm_exterior G.arc.axis (hf.differentiable (by simp)) x
  rw [hcoeff]
  exact (local_scalar_bulk G hf hc hO).trans htrace'

/-- Two transverse scalar decompositions give the identity for a general form on a boundary patch. -/
private theorem graphGreen {R : PlanarRegion}
    {s : Fin R.boundaryCount → ℝ} {p : Plane} (G : TwoDirectionBoundaryGraphs R s p)
    (hs : IsInducedBoundaryOrientation R s)
    {omega : OneForm} (ho : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hsub : tsupport omega ⊆ G.neighborhood) :
    bulkIntegral R omega = boundaryIntegral R omega s := by
  let f : Fin 2 → Plane → ℝ := fun k x => formCoefficient (directionBasis G) k (omega x)
  let eta : Fin 2 → OneForm := fun k => scalarOneForm (G.graphs k).arc.axis (f k)
  have hf : ∀ k, ContDiff ℝ 1 (f k) := fun k => (formCoefficient (directionBasis G) k).contDiff.comp ho
  have he : ∀ k, ContDiff ℝ 1 (eta k) := fun k => (hf k).neg.smul contDiff_const
  have hcf : ∀ k, HasCompactSupport (f k) := fun k =>
    hc.comp_left (g := formCoefficient (directionBasis G) k) (map_zero _)
  have hsf : ∀ k, tsupport (f k) ⊆ G.neighborhood := fun k =>
    (formCoefficient_tsupport omega k).trans hsub
  have hdecomp : omega = (fun x => ∑ k : Fin 2, eta k x) :=
    two_direction_decomposition G omega
  calc
    bulkIntegral R omega = bulkIntegral R (fun x => ∑ k : Fin 2, eta k x) :=
      congrArg (bulkIntegral R) hdecomp
    _ = ∑ k : Fin 2, bulkIntegral R (eta k) :=
      greenBulk_sum Finset.univ R eta (fun k _ => he k)
    _ = ∑ k : Fin 2, boundaryIntegral R (eta k) s := by
      apply Finset.sum_congr rfl
      intro k _
      exact scalarGreen (G.graphs k) (hs G.component).1 (hf k) (hcf k) (hsf k)
    _ = boundaryIntegral R (fun x => ∑ k : Fin 2, eta k x) s :=
      (boundaryIntegral_sum Finset.univ R eta (fun k _ => (he k).continuous) s).symm
    _ = boundaryIntegral R omega s := congrArg (fun w => boundaryIntegral R w s) hdecomp.symm

private theorem localGreen (R : PlanarRegion)
    (s : Fin R.boundaryCount → ℝ) (hs : IsInducedBoundaryOrientation R s)
    (x : Plane) : ∃ O : Set Plane, IsOpen O ∧ x ∈ O ∧
      ∀ eta : OneForm, ContDiff ℝ 1 eta → HasCompactSupport eta →
        tsupport eta ⊆ O → bulkIntegral R eta = boundaryIntegral R eta s := by
  classical
  by_cases hb : x ∈ R.boundary
  · obtain ⟨G⟩ := P202.BoundaryGraphDirections.boundaryGraphDirections R s hs x hb
    exact ⟨G.neighborhood, G.open_neighborhood, G.mem_neighborhood,
      fun eta he hc hsub => graphGreen G hs he hc hsub⟩
  · by_cases hi : x ∈ R.domain
    · exact ⟨R.domain, R.open_domain, hi, fun eta he hc hsub =>
        interior_supported_stokes R he hc hsub s⟩
    · have hout : x ∈ R.carrierᶜ := by
        change x ∉ closure R.domain
        rw [closure_eq_self_union_frontier]
        exact not_or.mpr ⟨hi, hb⟩
      exact ⟨R.carrierᶜ, isClosed_closure.isOpen_compl, hout,
        fun eta _ _ hsub => exterior_supported_stokes R hsub s⟩


theorem planarGreen : planarGreen_type := by
  intro R U eta hU hRU heta s hs
  refine ⟨greenBulk_integrable R hU hRU heta,
    boundary_integrable R hRU heta.continuousOn, ?_⟩
  obtain ⟨w, hw, hcompact, heq⟩ := extendNearCompact R.compact_closure hU hRU heta
  obtain ⟨hbulk, hboundary⟩ := integrals_eq_of_eventuallyEq R heq s
  choose O hO hxO hlocal using localGreen R s hs
  obtain ⟨a, forms, hforms, hsupp, hsub, hsum⟩ := decomposeSupportedForm O hO
    (fun x _ => mem_iUnion.mpr ⟨x, hxO x⟩) hw hcompact
  calc
    bulkIntegral R eta = bulkIntegral R w := hbulk.symm
    _ = ∑ i ∈ a, bulkIntegral R (forms i) := by
      conv_lhs => rw [hsum]
      exact greenBulk_sum a R forms (fun i _ => hforms i)
    _ = ∑ i ∈ a, boundaryIntegral R (forms i) s :=
      Finset.sum_congr rfl (fun i _ => hlocal i (forms i) (hforms i) (hsupp i) (hsub i))
    _ = boundaryIntegral R w s := by
      conv_rhs => rw [hsum]
      exact (boundaryIntegral_sum a R forms (fun i _ => (hforms i).continuous) s).symm
    _ = boundaryIntegral R eta s := hboundary


private def fluxOperator : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

private theorem fluxForm_eq (V : ℂ → ℂ) : fluxForm V = fluxOperator ∘ V := by
  rfl

private theorem curl_fluxForm {V : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ V z) :
    curl (fluxForm V) z = divergence V z := by
  rw [fluxForm_eq]
  unfold curl divergence
  rw [(fluxOperator.hasFDerivAt.comp z h.hasFDerivAt).fderiv]
  simp [fluxOperator]

private theorem fluxForm_contDiffOn {V : ℂ → ℂ} {U : Set ℂ}
    (h : ContDiffOn ℝ 1 V U) : ContDiffOn ℝ 1 (fluxForm V) U := by
  rw [fluxForm_eq]
  exact fluxOperator.contDiff.comp_contDiffOn h

private theorem radial_flux (u : ℂ → ℝ) (b : ℂ) (r θ : ℝ) :
    fluxForm (gradient u) (circleMap b r θ) (deriv (circleMap b r) θ) =
      fderiv ℝ u (circleMap b r θ) (circleMap 0 r θ) := by
  rw [deriv_circleMap, ← inner_gradient_left (𝕜 := ℝ)]
  simp only [fluxForm, sub_apply, smul_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.inner, Complex.conj_re, Complex.conj_im]
  ring

theorem circularGradientFlux : circularGradientFlux_type := by
  intro u b t U hU hs hu
  let B := 2 * Real.pi
  have hB : 0 < B := Real.two_pi_pos
  let G : ℝ × ℝ → ℂ := fun z => circleMap b (Real.exp z.1) z.2
  let v : ℝ × ℝ → ℂ := fun z => circleMap 0 (Real.exp z.1) z.2
  let H : ℝ × ℝ → ℝ := fun z => fderiv ℝ u (G z) (v z)
  have hG : Continuous G := by unfold G circleMap; fun_prop
  have hv : Continuous v := by unfold v circleMap; fun_prop
  have hH : ContinuousOn H (G ⁻¹' U) :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG.continuousOn
      (mapsTo_preimage _ _)).clm_apply hv.continuousOn
  have htube : ({t} : Set ℝ) ×ˢ Icc 0 B ⊆ G ⁻¹' U := by
    rintro ⟨s, θ⟩ ⟨hst, _⟩
    change s = t at hst
    subst s
    apply hs
    rw [← abs_of_pos (Real.exp_pos t), ← range_circleMap]
    exact mem_range_self θ
  obtain ⟨S, A, hS, _, hts, hIA, hSA⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hG) htube
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds (hts (mem_singleton t)))
  let J := closedBall t (δ / 2)
  have htJ : t ∈ J := mem_closedBall_self (by positivity)
  have hJS : J ⊆ S := (closedBall_subset_ball (by linarith)).trans hδS
  have hJ : J ∈ 𝓝 t := closedBall_mem_nhds _ (by positivity)
  have hrect : J ×ˢ Icc 0 B ⊆ G ⁻¹' U := (prod_mono hJS hIA).trans hSA
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (δ / 2)).prod isCompact_Icc).bddAbove_image
    ((hH.mono hrect).norm)
  let μ := volume.restrict (Ioc (0 : ℝ) B)
  have hθ : ∀ᵐ θ ∂μ, θ ∈ Ioc 0 B := ae_restrict_mem measurableSet_Ioc
  have hcont (s : ℝ) (hs : s ∈ J) : ContinuousOn (fun θ => u (G (s, θ))) (Icc 0 B) :=
    hu.continuousOn.comp (hG.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun θ hθ => hrect ⟨hs, hθ⟩)
  have hcont' : ContinuousOn (fun θ => H (t, θ)) (Icc 0 B) :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => hrect ⟨htJ, hθ⟩)
  have hint (s : ℝ) (hs : s ∈ J) : Integrable (fun θ => u (G (s, θ))) μ :=
    (hcont s hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint' : Integrable (fun θ => H (t, θ)) μ :=
    hcont'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbound : Integrable (fun _ : ℝ => M) μ := integrable_const M
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s θ => u (G (s, θ))) (F' := fun s θ => H (s, θ))
    (bound := fun _ => M) hJ
    (eventually_of_mem hJ fun s hs => (hint s hs).aestronglyMeasurable)
    (hint t htJ) hint'.aestronglyMeasurable
    (hθ.mono fun θ hθ s hs => hM (mem_image_of_mem _ ⟨hs, Ioc_subset_Icc_self hθ⟩)) hbound
    (hθ.mono fun θ hθ s hs => by
      have hg : HasDerivAt (fun x => G (x, θ)) (v (s, θ)) s := by
        simpa [G, v, circleMap] using
          (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_exp s)).mul_const
            (Complex.exp ((θ : ℂ) * Complex.I))).const_add b)
      have hz : G (s, θ) ∈ U := hrect ⟨hs, Ioc_subset_Icc_self hθ⟩
      exact ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s hg)
  have hB' : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hmean : circularMean u b = fun x => (∫ θ, u (G (x, θ)) ∂μ) / B := by
    funext x
    unfold circularMean
    rw [intervalIntegral.integral_of_le hB']
  have hflux : circleFormIntegral (fluxForm (gradient u)) b (Real.exp t) =
      ∫ θ, H (t, θ) ∂μ := by
    unfold circleFormIntegral
    rw [intervalIntegral.integral_of_le hB']
    simp only [radial_flux]
    rfl
  rw [hmean, hflux]
  exact hd.2.div_const B

open private planeCurve from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides

/-- A bicollar and the two common frontiers give connected local sides at each boundary point. -/
private theorem oneSided_of_two_frontiers (c : RegularJordanCurve) {P Q : Set Plane}
    (hP : IsOpen P) (hQ : IsOpen Q) (hfP : frontier P = c.trace)
    (hfQ : frontier Q = c.trace) (hu : P ∪ Q = c.traceᶜ) (hd : Disjoint P Q) :
    LocallyOneSided P := by
  intro p hp O hO hpO
  have hpQ : p ∈ closure Q := frontier_subset_closure (hfQ.symm ▸ (hfP ▸ hp))
  obtain ⟨q, rfl⟩ := (hfP ▸ hp : p ∈ c.trace)
  obtain ⟨W, a, e, ha, hsource, hformula, _⟩ :=
    P202.PlanarRegionTopology.curve_bicollar c
  have hzero (x : ParameterCircle) : e (x, 0) = c.parametrization x := by simp [hformula]
  have hzS (x : ParameterCircle) : (x, (0 : ℝ)) ∈ e.source := by
    rw [hsource]; exact ⟨mem_univ _, neg_lt_zero.mpr ha, ha⟩
  let T := e.source ∩ e ⁻¹' O
  have hT : IsOpen T := e.continuousOn.isOpen_inter_preimage e.open_source hO
  obtain ⟨A, B, hA, hB, hqA, h0B, hAB⟩ :=
    isOpen_prod_iff.mp hT q 0 ⟨hzS q, by simpa [hzero] using hpO⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨δ, hδ, hdA⟩ := Metric.mem_nhds_iff.mp
    ((hA.preimage (AddCircle.continuous_mk' (1 : ℝ))).mem_nhds hqA)
  obtain ⟨ε, hε, heB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds h0B)
  let C := (fun x : ℝ => (x : ParameterCircle)) '' ball s δ
  let L := ball (0 : ℝ) ε
  have hC : IsOpen C := QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  have hcC : IsPreconnected C :=
    (convex_ball s δ).isPreconnected.image _ (AddCircle.continuous_mk' _).continuousOn
  have hCL : C ×ˢ L ⊆ T := (prod_mono (image_subset_iff.mpr hdA) heB).trans hAB
  let N := e '' (C ×ˢ L)
  have hN : IsOpen N := e.isOpen_image_of_subset_source (hC.prod isOpen_ball)
    (hCL.trans inter_subset_left)
  have hpN : c.parametrization (s : ParameterCircle) ∈ N :=
    ⟨((s : ParameterCircle), 0),
      ⟨mem_image_of_mem _ (mem_ball_self hδ), mem_ball_self hε⟩, hzero _⟩
  have hNO : N ⊆ O := by rintro _ ⟨x, hx, rfl⟩; exact (hCL hx).2
  let Left := e '' (C ×ˢ (L ∩ Iio 0))
  let Right := e '' (C ×ˢ (L ∩ Ioi 0))
  have hLC : IsPreconnected Left := (hcC.prod ((convex_ball _ _).inter
    (convex_Iio _)).isPreconnected).image e
      (e.continuousOn.mono ((prod_mono_right inter_subset_left).trans (hCL.trans inter_subset_left)))
  have hRC : IsPreconnected Right := (hcC.prod ((convex_ball _ _).inter
    (convex_Ioi _)).isPreconnected).image e
      (e.continuousOn.mono ((prod_mono_right inter_subset_left).trans (hCL.trans inter_subset_left)))
  have htrace (x : ParameterCircle × ℝ) (hx : x ∈ e.source) :
      e x ∈ c.trace ↔ x.2 = 0 := by
    constructor
    · rintro ⟨y, hy⟩
      exact congrArg Prod.snd (e.injOn hx (hzS y) (hy.symm.trans (hzero y).symm))
    · intro hx0
      exact ⟨x.1, (hzero x.1).symm.trans (congrArg e (Prod.ext rfl hx0.symm))⟩
  have hsplit : N \ c.trace = Left ∪ Right := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hn := fun h => hy ((htrace x (hCL hx).1).2 h)
      rcases lt_or_gt_of_ne hn with hl | hr
      · exact Or.inl ⟨x, ⟨hx.1, hx.2, hl⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx.1, hx.2, hr⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩,
          fun hz => hx.2.2.ne ((htrace x (hCL ⟨hx.1, hx.2.1⟩).1).1 hz)⟩
      · exact ⟨⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩,
          fun hz => hx.2.2.ne' ((htrace x (hCL ⟨hx.1, hx.2.1⟩).1).1 hz)⟩
  have hcases (X : Set Plane) (hc : IsPreconnected X) (hX : X ⊆ Left ∪ Right) :
      X ⊆ P ∨ X ⊆ Q :=
    hc.subset_or_subset hP hQ hd fun x hx => hu.symm ▸ (hsplit.symm ▸ hX hx).2
  have hnP : (N ∩ P).Nonempty := by
    exact mem_closure_iff.mp (frontier_subset_closure hp) N hN hpN
  have hnQ : (N ∩ Q).Nonempty := mem_closure_iff.mp hpQ N hN hpN
  have hQeq : Q = (closure P)ᶜ := by
    rw [closure_eq_self_union_frontier, hfP]
    ext x
    constructor
    · intro hx hx'
      rcases hx' with hp | hc
      · exact disjoint_left.mp hd hp hx
      · exact (hu ▸ (show x ∈ P ∪ Q from Or.inr hx)) hc
    · intro hx
      have h : x ∈ P ∪ Q := hu.symm ▸ fun h => hx (Or.inr h)
      exact h.resolve_left (fun h => hx (Or.inl h))
  have hNP : N ∩ P ⊆ Left ∪ Right := by
    rw [← hsplit]
    exact fun x hx => ⟨hx.1, (show x ∈ c.traceᶜ from hu ▸ Or.inl hx.2)⟩
  have hNQ : N ∩ Q ⊆ Left ∪ Right := by
    rw [← hsplit]
    exact fun x hx => ⟨hx.1, (show x ∈ c.traceᶜ from hu ▸ Or.inr hx.2)⟩
  have hLeft : Left ⊆ N := subset_union_left.trans (hsplit.symm.subset.trans sdiff_subset)
  have hRight : Right ⊆ N := subset_union_right.trans (hsplit.symm.subset.trans sdiff_subset)
  refine ⟨N, hN, hpN, hNO, ?_⟩
  change IsConnected (N ∩ P) ∧ IsConnected (N ∩ (closure P)ᶜ)
  rw [← hQeq]
  rcases hcases Left hLC subset_union_left with hl | hl <;>
    rcases hcases Right hRC subset_union_right with hr | hr
  · obtain ⟨x, hx⟩ := hnQ
    exact (disjoint_left.mp hd ((hNQ hx).elim (hl ·) (hr ·)) hx.2).elim
  · have h1 : N ∩ P = Left := subset_antisymm
      (fun x hx => (hNP hx).resolve_right (fun h => disjoint_left.mp hd hx.2 (hr h)))
      (subset_inter hLeft hl)
    have h2 : N ∩ Q = Right := subset_antisymm
      (fun x hx => (hNQ hx).resolve_left (fun h => disjoint_left.mp hd (hl h) hx.2))
      (subset_inter hRight hr)
    exact ⟨⟨hnP, h1 ▸ hLC⟩, ⟨hnQ, h2 ▸ hRC⟩⟩
  · have h1 : N ∩ P = Right := subset_antisymm
      (fun x hx => (hNP hx).resolve_left (fun h => disjoint_left.mp hd hx.2 (hl h)))
      (subset_inter hRight hr)
    have h2 : N ∩ Q = Left := subset_antisymm
      (fun x hx => (hNQ hx).resolve_right (fun h => disjoint_left.mp hd (hr h) hx.2))
      (subset_inter hLeft hl)
    exact ⟨⟨hnP, h1 ▸ hRC⟩, ⟨hnQ, h2 ▸ hLC⟩⟩
  · obtain ⟨x, hx⟩ := hnP
    exact (disjoint_left.mp hd hx.2 ((hNP hx).elim (hl ·) (hr ·))).elim


private abbrev coordinates := Complex.orthonormalBasisOneI.repr
private abbrev fromPlane := coordinates.symm.toContinuousLinearEquiv
private abbrev fromPlaneHomeo := fromPlane.toHomeomorph

private theorem coordinate_trace (c : Specs.YeChenExp.JordanSides.RegularJordanLoop) :
    (planeCurve c).trace = fromPlaneHomeo ⁻¹' c.trace := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, (coordinates.symm_apply_apply _).symm⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, (congrArg coordinates hq).trans (coordinates.apply_symm_apply _)⟩

private theorem planeTrace_null (c : RegularJordanCurve) : volume c.trace = 0 := by
  let F := realLift c.parametrization
  let good := {t : ℝ | (t : ParameterCircle) ∉ c.joins}
  have hgood : volume (F '' good) = 0 := by
    have hd : DifferentiableOn ℝ F good := fun t ht =>
      ((c.smooth_off_joins t ht).differentiableAt (by simp)).differentiableWithinAt
    have hsource : (Measure.hausdorffMeasure 2 : Measure ℝ) good = 0 := by
      rw [Real.hausdorffMeasure_of_finrank_lt (by norm_num :
        (Module.finrank ℝ ℝ : ℝ) < 2)]
      simp
    have hnull := hd.hausdorffMeasure_image_eq_zero (by norm_num : (0 : ℝ) ≤ 2) hsource
    have hAC : (volume : Measure Plane) ≪ Measure.hausdorffMeasure 2 := by
      simpa [Plane] using Measure.absolutelyContinuous_isAddHaarMeasure
        (volume : Measure Plane)
        (Measure.hausdorffMeasure (Module.finrank ℝ Plane))
    exact hAC hnull
  have hbad : volume (c.parametrization '' (c.joins : Set ParameterCircle)) = 0 :=
    (c.joins.finite_toSet.image _).countable.measure_zero _
  apply measure_mono_null _ (measure_union_null hgood hbad)
  rintro _ ⟨q, rfl⟩
  by_cases hq : q ∈ c.joins
  · exact Or.inr (mem_image_of_mem _ hq)
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact Or.inl (mem_image_of_mem F hq)

private def coordinateCovector : (ℂ →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane ℂ ℝ).flip fromPlane.toContinuousLinearMap

private def coordinateForm (eta : ComplexForm) : OneForm :=
  coordinateCovector ∘ eta ∘ fromPlane

private theorem fromPlane_frame_zero : fromPlane (coordinateFrame 0) = 1 := by
  apply coordinates.injective
  simp [coordinateFrame]

private theorem fromPlane_frame_one : fromPlane (coordinateFrame 1) = Complex.I := by
  apply coordinates.injective
  simp [coordinateFrame]

private theorem coordinateForm_curl {eta : ComplexForm} {x : Plane}
    (he : DifferentiableAt ℝ eta (fromPlane x)) :
    exteriorCoefficient (coordinateForm eta) x = curl eta (fromPlane x) := by
  unfold coordinateForm curl exteriorCoefficient
  rw [(coordinateCovector.hasFDerivAt.comp x
    (he.hasFDerivAt.comp x fromPlane.toContinuousLinearMap.hasFDerivAt)).fderiv]
  simp only [coordinateCovector, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  change (fderiv ℝ eta (fromPlane x) (fromPlane (coordinateFrame 0)))
      (fromPlane (coordinateFrame 1)) -
    (fderiv ℝ eta (fromPlane x) (fromPlane (coordinateFrame 1)))
      (fromPlane (coordinateFrame 0)) = _
  rw [fromPlane_frame_zero, fromPlane_frame_one]

private theorem coordinateLift_deriv (c : Specs.YeChenExp.JordanSides.RegularJordanLoop)
    (t : ℝ) (ht : (t : ParameterCircle) ∉ c.joins) :
    deriv (realLift (planeCurve c).parametrization) t =
      coordinates (deriv (Specs.YeChenExp.JordanSides.lift c.curve) t) :=
  (coordinates.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((c.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt).deriv

private theorem coordinateForm_ae (eta : ComplexForm)
    (c : Specs.YeChenExp.JordanSides.RegularJordanLoop) :
    boundaryIntegrand (coordinateForm eta) (planeCurve c) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t => eta (Specs.YeChenExp.JordanSides.lift c.curve t)
        (deriv (Specs.YeChenExp.JordanSides.lift c.curve) t) := by
  filter_upwards [ae_restrict_of_ae ((joinTimes_finite (planeCurve c)).countable.ae_notMem volume),
    ae_restrict_mem measurableSet_Ioc] with t ht hi
  have hj : (t : ParameterCircle) ∉ c.joins :=
    fun h => ht (mem_joinTimes_of_join (planeCurve c) hi h)
  simp only [boundaryIntegrand, show (planeCurve c).joins = c.joins from rfl, ite_eq_right hj,
    coordinateLift_deriv c t hj, coordinateForm, Function.comp_apply, coordinateCovector,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  change eta (coordinates.symm (coordinates _)) (coordinates.symm (coordinates _)) = _
  rw [coordinates.symm_apply_apply, coordinates.symm_apply_apply]
  rfl

private theorem jordanGreen_integrable
    (c : Specs.YeChenExp.JordanSides.RegularJordanLoop) (D E U : Set ℂ) (eta : ComplexForm)
    (hDE : Specs.YeChenExp.JordanSides.IsJordanSides c D E)
    (hU : IsOpen U) (hDU : closure D ⊆ U) (he : ContDiffOn ℝ 1 eta U) (z : ℂ) (hz : z ∈ D) :
    IntervalIntegrable (fun t => eta (Specs.YeChenExp.JordanSides.lift c.curve t)
        (deriv (Specs.YeChenExp.JordanSides.lift c.curve) t)) volume 0 1 ∧
      (∫ x in D, curl eta x) =
        (Specs.YeChenExp.Winding.winding c.traversal z : ℝ) * loopIntegral eta c := by
  let P := fromPlaneHomeo ⁻¹' D
  let Q := fromPlaneHomeo ⁻¹' E
  have hP : IsOpen P := hDE.open_inside.preimage fromPlaneHomeo.continuous
  have hQ : IsOpen Q := hDE.open_outside.preimage fromPlaneHomeo.continuous
  have hfP : frontier P = (planeCurve c).trace := by
    rw [← fromPlaneHomeo.preimage_frontier, hDE.frontier_inside, coordinate_trace]
  have hfQ : frontier Q = (planeCurve c).trace := by
    rw [← fromPlaneHomeo.preimage_frontier, hDE.frontier_outside, coordinate_trace]
  have hPQ : P ∪ Q = (planeCurve c).traceᶜ := by
    rw [← preimage_union, hDE.union_eq, preimage_compl, coordinate_trace]
  have hcl : closure P = fromPlaneHomeo ⁻¹' closure D :=
    (fromPlaneHomeo.preimage_closure D).symm
  let R : PlanarRegion :=
    { domain := P
      open_domain := hP
      connected_domain := fromPlaneHomeo.isConnected_preimage.mpr hDE.connected_inside
      compact_closure := hcl ▸ fromPlaneHomeo.isCompact_preimage.mpr
        (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hDE.bounded_inside.closure⟩)
      boundaryCount := 1
      boundaryCount_pos := le_rfl
      curve := fun _ => planeCurve c
      disjoint_curves := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      boundary_eq := by rw [hfP, iUnion_const]
      one_sided := oneSided_of_two_frontiers _ hP hQ hfP hfQ hPQ (hDE.disjoint.preimage _) }
  obtain ⟨_, k, hk, hwind, hnormal⟩ := regularJordanWinding c D E hDE
  have hkR : (k : ℝ) = 1 ∨ (k : ℝ) = -1 := by rcases hk with rfl | rfl <;> simp
  let s : Fin R.boundaryCount → ℝ := fun _ => k
  have hs : IsInducedBoundaryOrientation R s := by
    intro i
    refine ⟨hkR, ?_⟩
    intro t ht
    have hrot (v : ℂ) : quarterTurn (coordinates v) = coordinates (Complex.I * v) := by
      ext j
      fin_cases j <;> simp [quarterTurn, Complex.orthonormalBasisOneI_repr_apply,
        Complex.mul_re, Complex.mul_im]
    obtain ⟨ε, hε, hn⟩ := hnormal t ht
    refine ⟨ε, hε, fun r hr hrε => ?_⟩
    have hd := coordinateLift_deriv c t ht
    change realLift (planeCurve c).parametrization t +
      r • ((k : ℝ) • quarterTurn (deriv (realLift (planeCurve c).parametrization) t)) ∈ P
    rw [hd, hrot]
    change coordinates.symm (coordinates (Specs.YeChenExp.JordanSides.lift c.curve t) +
      r • ((k : ℝ) • coordinates _)) ∈ D
    simp only [← map_smul, ← map_add, coordinates.symm_apply_apply]
    rcases hk with hk | hk
    · simpa [hk] using (hn r ⟨hr, hrε⟩).1
    · simpa [hk, sub_eq_add_neg] using (hn r ⟨hr, hrε⟩).2
  have hcU : R.carrier ⊆ fromPlaneHomeo ⁻¹' U := by
    change closure P ⊆ _
    rw [hcl]
    exact preimage_mono hDU
  have hcEta : ContDiffOn ℝ 1 (coordinateForm eta) (fromPlaneHomeo ⁻¹' U) :=
    coordinateCovector.contDiff.comp_contDiffOn
      (he.comp fromPlane.contDiff.contDiffOn (mapsTo_preimage _ _))
  obtain ⟨_, hint, hgreen⟩ :=
    planarGreen R _ _ (hU.preimage fromPlaneHomeo.continuous) hcU hcEta s hs
  have hAE : boundaryIntegrand (coordinateForm eta) (planeCurve c) =ᵐ[
      volume.restrict (uIoc (0 : ℝ) 1)]
      fun t => eta (Specs.YeChenExp.JordanSides.lift c.curve t)
        (deriv (Specs.YeChenExp.JordanSides.lift c.curve) t) := by
    rw [uIoc_of_le zero_le_one]
    exact coordinateForm_ae eta c
  refine ⟨(hint 0).congr_ae hAE, ?_⟩
  have hcomponent : componentIntegral (coordinateForm eta) (planeCurve c) = loopIntegral eta c :=
    intervalIntegral.integral_congr_ae_restrict hAE
  have hbulk : bulkIntegral R (coordinateForm eta) = ∫ x in D, curl eta x := by
    unfold bulkIntegral
    calc
      _ = ∫ x in R.carrier, curl eta (fromPlane x) := by
        apply setIntegral_congr_fun isClosed_closure.measurableSet
        intro x hx
        exact coordinateForm_curl ((he.contDiffAt (hU.mem_nhds (hcU hx))).differentiableAt one_ne_zero)
      _ = ∫ x in P, curl eta (fromPlane x) := by
        apply setIntegral_congr_set
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (planeTrace_null (planeCurve c))] with x hx
        change (x ∈ closure P) = (x ∈ P)
        apply propext
        rw [closure_eq_self_union_frontier, hfP]
        simp [hx]
      _ = _ := Complex.orthonormalBasisOneI.measurePreserving_repr_symm.setIntegral_preimage_emb
        fromPlaneHomeo.toMeasurableEquiv.measurableEmbedding _ _
  rw [hwind z hz, ← hbulk, hgreen]
  change (∑ i : Fin 1, (k : ℝ) * componentIntegral (coordinateForm eta) (planeCurve c)) = _
  simp [hcomponent]

theorem jordanGreen : jordanGreen_type := by
  intro c D E U eta hDE hU hDU he z hz
  exact (jordanGreen_integrable c D E U eta hDE hU hDU he z hz).2

theorem jordanDivergence : jordanDivergence_type := by
  intro c D E U V hDE hU hDU hV z hz
  rw [← jordanGreen c D E U (fluxForm V) hDE hU hDU (fluxForm_contDiffOn hV) z hz]
  apply setIntegral_congr_fun hDE.open_inside.measurableSet
  intro x hx
  exact (curl_fluxForm ((hV.contDiffAt (hU.mem_nhds (hDU (subset_closure hx)))).differentiableAt one_ne_zero)).symm


private def circleCurve (b : ℂ) (r : ℝ) (hr : 0 < r) :
    Specs.YeChenExp.JordanSides.RegularJordanLoop := by
  let f : C(ParameterCircle, ℂ) := ⟨fun q => b + (r : ℂ) * (AddCircle.toCircle q : ℂ), by
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  have hLift (t : ℝ) : Specs.YeChenExp.JordanSides.lift f t =
      circleMap b r (2 * Real.pi * t) := by
    simp [f, Specs.YeChenExp.JordanSides.lift, AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  have hdiff : ContDiff ℝ ∞ (Specs.YeChenExp.JordanSides.lift f) := by
    rw [funext hLift]
    exact (contDiff_circleMap b r).comp (contDiff_const.mul contDiff_id)
  have hd (t : ℝ) : deriv (Specs.YeChenExp.JordanSides.lift f) t ≠ 0 := by
    rw [funext hLift]
    rw [show deriv (fun s => circleMap b r (2 * Real.pi * s)) t =
        (2 * Real.pi) • deriv (circleMap b r) (2 * Real.pi * t) from
      by simpa only [Function.comp_def, id_eq, mul_one, deriv_circleMap] using
        ((hasDerivAt_circleMap b r (2 * Real.pi * t)).scomp t
          ((hasDerivAt_id t).const_mul (2 * Real.pi))).deriv]
    exact smul_ne_zero Real.two_pi_pos.ne' (deriv_circleMap_ne_zero hr.ne')
  refine ⟨f, ?_, ∅, fun t _ => hdiff.contDiffAt, fun t => ?_⟩
  · intro q q' h
    apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
      (add_left_cancel h)
  · refine ⟨1, _, _, one_pos, hdiff.contDiffOn, hdiff.contDiffOn, fun _ _ => rfl,
        fun _ _ => rfl, hd t, hd t, ?_⟩
    intro hn
    have hz : NormedSpace.normalize (deriv (Specs.YeChenExp.JordanSides.lift f) t) = 0 := by
      have hsum := congrArg (fun x => x + NormedSpace.normalize
        (deriv (Specs.YeChenExp.JordanSides.lift f) t)) hn
      rw [neg_add_cancel, ← two_smul ℝ] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    exact hd t ((NormedSpace.normalize_eq_zero_iff _).mp hz)

private theorem circleCurve_lift (b : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Specs.YeChenExp.JordanSides.lift (circleCurve b r hr).curve t =
      circleMap b r (2 * Real.pi * t) := by
  simp [circleCurve, Specs.YeChenExp.JordanSides.lift, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, circleMap]

private theorem circleCurve_trace (b : ℂ) {r : ℝ} (hr : 0 < r) :
    (circleCurve b r hr).trace = sphere b r := by
  have h : range (circleMap b r) = sphere b r := by rw [range_circleMap, abs_of_pos hr]
  rw [← h]
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨_, (circleCurve_lift b hr t).symm⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨((θ / (2 * Real.pi) : ℝ) : ParameterCircle), ?_⟩
    change Specs.YeChenExp.JordanSides.lift (circleCurve b r hr).curve _ = _
    rw [circleCurve_lift, ← mul_div_assoc, mul_comm (2 * Real.pi) θ,
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

private theorem circleCurve_sides (b : ℂ) {r : ℝ} (hr : 0 < r) :
    Specs.YeChenExp.JordanSides.IsJordanSides (circleCurve b r hr) (ball b r) (closedBall b r)ᶜ := by
  constructor
  · exact isOpen_ball
  · exact isClosed_closedBall.isOpen_compl
  · exact (convex_ball b r).isConnected ⟨b, mem_ball_self hr⟩
  · let e : ℂ ≃ₜ Plane := (Homeomorph.subRight b).trans coordinates.toHomeomorph
    have he : e ⁻¹' (closedBall (0 : Plane) r)ᶜ = (closedBall b r)ᶜ := by
      ext z
      change (¬ dist (coordinates (z - b)) 0 ≤ r) ↔ ¬ dist z b ≤ r
      rw [dist_eq_norm, sub_zero, coordinates.norm_map, dist_eq_norm]
    rw [← he]
    exact e.isConnected_preimage.mpr
      (P202.PlanarRegionComponents.connected_compl_closedBall r hr)
  · exact isBounded_ball
  · intro h
    exact NormedSpace.unbounded_univ ℝ ℂ ((isBounded_closedBall (x := b) (r := r)).union h |>.subset
      (by simp))
  · exact disjoint_compl_right.mono_left ball_subset_closedBall
  · rw [circleCurve_trace b hr]
    ext z
    change (dist z b < r ∨ ¬dist z b ≤ r) ↔ dist z b ≠ r
    exact by rcases lt_trichotomy (dist z b) r with h | h | h <;> simp_all [ne_of_lt, ne_of_gt]
  · rw [circleCurve_trace b hr, frontier_ball b hr.ne']
  · rw [circleCurve_trace b hr, frontier_compl, frontier_closedBall b hr.ne']

private theorem circleCurve_deriv (b : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (Specs.YeChenExp.JordanSides.lift (circleCurve b r hr).curve) t =
      (2 * Real.pi) • deriv (circleMap b r) (2 * Real.pi * t) := by
  rw [funext (circleCurve_lift b hr)]
  simpa only [Function.comp_def, id_eq, mul_one, deriv_circleMap] using
    ((hasDerivAt_circleMap b r (2 * Real.pi * t)).scomp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).deriv

private theorem circleCurve_positive (b : ℂ) {r : ℝ} (hr : 0 < r) :
    Specs.YeChenExp.Winding.winding (circleCurve b r hr).traversal b = 1 := by
  let c := circleCurve b r hr
  obtain ⟨_, k, hk, hindex, hn⟩ :=
    regularJordanWinding c _ _ (circleCurve_sides b hr)
  rw [hindex b (mem_ball_self hr)]
  rcases hk with hk | hk
  · exact hk
  · obtain ⟨ε, hε, hne⟩ := hn 0 (by simp [c, circleCurve])
    let s := min (ε / 2) (1 / (2 * Real.pi))
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have hsB : s * (2 * Real.pi) ≤ 1 := (le_div_iff₀ Real.two_pi_pos).mp (min_le_right _ _)
    have hpos := (hne s ⟨hs, hsε⟩).1
    simp only [hk, Int.reduceNeg, Int.reduceEq, ite_false] at hpos
    exfalso
    apply hpos
    change dist _ b ≤ r
    rw [show c = circleCurve b r hr from rfl, circleCurve_lift, circleCurve_deriv]
    simp only [mul_zero, circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      deriv_circleMap, zero_add, Complex.real_smul]
    -- At angle zero the left normal points from the positive real radius toward the center.
    rw [show b + (r : ℂ) + (s : ℂ) *
        (Complex.I * ((2 * Real.pi : ℝ) * ((r : ℂ) * Complex.I))) =
        b + ((r * (1 - s * (2 * Real.pi)) : ℝ) : ℂ) by
      push_cast
      rw [show Complex.I * ((2 * (Real.pi : ℂ)) * ((r : ℂ) * Complex.I)) =
          (2 * (Real.pi : ℂ)) * r * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring]
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hsB))]
    exact mul_le_of_le_one_right hr.le (by nlinarith [mul_pos hs Real.two_pi_pos])

private theorem circleCurve_integral (b : ℂ) {r : ℝ} (hr : 0 < r) (eta : ComplexForm) :
    loopIntegral eta (circleCurve b r hr) = circleFormIntegral eta b r := by
  unfold loopIntegral circleFormIntegral
  simp_rw [circleCurve_lift, circleCurve_deriv, map_smul, smul_eq_mul]
  let f (θ : ℝ) := eta (circleMap b r θ) (deriv (circleMap b r) θ)
  change (∫ t in (0 : ℝ)..1, (2 * Real.pi) * f (2 * Real.pi * t)) = _
  rw [intervalIntegral.integral_const_mul]
  change (2 * Real.pi) • (∫ t in (0 : ℝ)..1, f (2 * Real.pi * t)) = _
  rw [intervalIntegral.smul_integral_comp_mul_left]
  simp [f]

private theorem diskGreen (b : ℂ) {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall b r ⊆ U) (eta : ComplexForm) (h : ContDiffOn ℝ 1 eta U) :
    (∫ z in ball b r, curl eta z) = circleFormIntegral eta b r := by
  have hcl : closure (ball b r) ⊆ U := by rwa [closure_ball b hr.ne']
  simpa [circleCurve_positive b hr, circleCurve_integral b hr] using
    jordanGreen (circleCurve b r hr) _ _ U eta (circleCurve_sides b hr) hU hcl h b (mem_ball_self hr)


private theorem holeBoundaries_subset_closure
    {n : ℕ} {D : Set ℂ} (hD : IsOpen D) {p : Fin n → ℂ} {q : Fin n → ℝ}
    (hh : InteriorCircularHoles D p q) :
    frontier D ⊆ closure (exciseClosedDisks D p q) ∧
      ∀ i, sphere (p i) (q i) ⊆ closure (exciseClosedDisks D p q) := by
  let K (i : Fin n) := closedBall (p i) (q i)
  have hK : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ closure D := frontier_subset_closure hx
    have hxK : x ∈ (⋃ i, K i)ᶜ := by
      rintro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ((hD.frontier_eq ▸ hx).2) ((hh.1 i).2 hi)
    exact hK.isOpen_compl.closure_inter ⟨hx', hxK⟩
  · intro i x hx
    let O := D \ ⋃ j : {j : Fin n // j ≠ i}, K j
    have hO : IsOpen O := hD.sdiff
      (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    have hxi : x ∈ K i := sphere_subset_closedBall hx
    have hxo : x ∈ O := by
      refine ⟨(hh.1 i).2 hxi, ?_⟩
      rintro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hh.2 j.2) hj hxi
    have hxc : x ∈ closure (K i)ᶜ := by
      rw [closure_compl, show interior (K i) = ball (p i) (q i) from
        interior_closedBall _ (hh.1 i).1.ne']
      exact fun h => (mem_ball.mp h).ne (mem_sphere.mp hx)
    apply closure_mono _ (hO.inter_closure ⟨hxo, hxc⟩)
    rintro y ⟨hyO, hyK⟩
    refine ⟨hyO.1, ?_⟩
    rintro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact hyK (hji ▸ hj)
    · exact hyO.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)

private theorem circleFormIntegral_congr {eta w : ComplexForm} {b : ℂ} {r : ℝ}
    (hr : 0 < r) (heq : EqOn eta w (sphere b r)) :
    circleFormIntegral eta b r = circleFormIntegral w b r := by
  unfold circleFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have h : circleMap b r t ∈ sphere b r := by
    have he := range_circleMap b r
    rw [abs_of_pos hr] at he
    exact he ▸ mem_range_self t
  exact congrFun (congrArg DFunLike.coe (heq h)) _

/-- Extend from the retained closed region, then subtract the full-disk identities of the holes. -/
theorem excisedJordanGreen : excisedJordanGreen_type := by
  intro c A E U n p q eta hAE hh hU hKU he z hz
  let D := exciseClosedDisks A p q
  let K (i : Fin n) := closedBall (p i) (q i)
  have hAcomp : IsCompact (closure A) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hAE.bounded_inside.closure⟩
  have hcomp : IsCompact (closure D) :=
    hAcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨w, hw, _, hweq⟩ := extendNearCompact hcomp hU hKU he
  have hweq' : EqOn w eta (closure D) := fun x hx => (hweq x hx).eq_of_nhds
  have hcircs := holeBoundaries_subset_closure hAE.open_inside hh
  have hK : ∀ i, K i ⊆ A := fun i => (hh.1 i).2
  have hex : IntegrableOn (curl w) (closure A) := by
    have hc := hw.continuous_fderiv one_ne_zero
    exact (((hc.clm_apply continuous_const).clm_apply continuous_const).sub
      ((hc.clm_apply continuous_const).clm_apply continuous_const)).continuousOn.integrableOn_compact
      hAcomp
  have hsplit := integral_inter_add_sdiff
    (s := A) (t := ⋃ i, K i) (f := curl w)
    (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
    (hex.mono_set subset_closure)
  rw [inter_eq_right.mpr (iUnion_subset hK)] at hsplit
  rw [integral_iUnion_fintype (fun _ => isClosed_closedBall.measurableSet) hh.2
    (fun i => hex.mono_set ((hK i).trans subset_closure))] at hsplit
  have hk (i : Fin n) : (∫ z in K i, curl w z) = circleFormIntegral w (p i) (q i) := by
    rw [← diskGreen (p i) (hh.1 i).1 isOpen_univ (subset_univ _) w hw.contDiffOn]
    apply setIntegral_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere (volume : Measure ℂ) (p i) (q i))] with z hz
    apply propext
    exact ⟨fun h => lt_of_le_of_ne (mem_closedBall.mp h) hz, fun h => ball_subset_closedBall h⟩
  have hholes : (∑ i, ∫ z in K i, curl w z) =
      ∑ i, circleFormIntegral w (p i) (q i) := Finset.sum_congr rfl fun i _ => hk i
  rw [hholes] at hsplit
  rw [jordanGreen c A E univ w hAE isOpen_univ (subset_univ _) hw.contDiffOn z hz] at hsplit
  have hbulk : (∫ z in D, curl eta z) = ∫ z in D, curl w z := by
    apply setIntegral_congr_fun (hAE.open_inside.sdiff
      (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)).measurableSet
    intro z hz
    unfold curl
    rw [(hweq z (subset_closure hz)).fderiv_eq]
  change (∫ z in D, curl eta z) = _
  rw [hbulk]
  have hloop : loopIntegral eta c = loopIntegral w c := by
    unfold loopIntegral
    apply intervalIntegral.integral_congr
    intro t _
    have ht : Specs.YeChenExp.JordanSides.lift c.curve t ∈ frontier A :=
      hAE.frontier_inside.symm ▸ mem_range_self (t : ParameterCircle)
    exact congrArg (fun a : ℂ →L[ℝ] ℝ => a _) (hweq'.symm (hcircs.1 ht))
  rw [hloop]
  simp_rw [show ∀ i, circleFormIntegral eta (p i) (q i) = circleFormIntegral w (p i) (q i)
    from fun i => circleFormIntegral_congr (hh.1 i).1 (hweq'.symm.mono (hcircs.2 i))]
  exact eq_sub_of_add_eq' hsplit

theorem excisedJordanDivergence : excisedJordanDivergence_type := by
  intro c D E U n p q V hDE hh hU hKU hV z hz
  rw [← excisedJordanGreen c D E U n p q (fluxForm V) hDE hh hU hKU
    (fluxForm_contDiffOn hV) z hz]
  apply setIntegral_congr_fun (hDE.open_inside.sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)).measurableSet
  intro x hx
  exact (curl_fluxForm ((hV.contDiffAt (hU.mem_nhds (hKU (subset_closure hx)))).differentiableAt one_ne_zero)).symm

theorem excisedDiskGreen : excisedDiskGreen_type := by
  intro n b r p q U eta hr hh hU hKU he
  simpa only [excisedDisk, circleCurve_positive b hr, circleCurve_integral b hr, Int.cast_one,
    one_mul] using excisedJordanGreen (circleCurve b r hr) (ball b r) (closedBall b r)ᶜ U
      n p q eta (circleCurve_sides b hr) hh hU hKU he b (mem_ball_self hr)

theorem excisedDiskDivergence : excisedDiskDivergence_type := by
  intro n b r p q U V hr hh hU hKU hV
  rw [← excisedDiskGreen n b r p q U (fluxForm V) hr hh hU hKU (fluxForm_contDiffOn hV)]
  apply setIntegral_congr_fun (isOpen_ball.sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)).measurableSet
  intro z hz
  exact (curl_fluxForm ((hV.contDiffAt (hU.mem_nhds (hKU (subset_closure hz)))).differentiableAt one_ne_zero)).symm


private def areaRealForm : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • fluxOperator

private def areaImagForm : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (-1 / 2 : ℝ) •
    (Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM)

private theorem areaForm_components (x v : ℂ) :
    (star x * v / (2 * Complex.I)).re = areaRealForm x v ∧
    (star x * v / (2 * Complex.I)).im = areaImagForm x v := by
  have he : star x * v / (2 * Complex.I) = -(star x * v * Complex.I) / 2 := by
    rw [mul_comm (2 : ℂ), ← div_div, Complex.div_I]
  rw [he]
  constructor
  · change (-(star x * v * Complex.I) / 2).re =
      (1 / 2 : ℝ) * (x.re * v.im - x.im * v.re)
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · change (-(star x * v * Complex.I) / 2).im =
      (-1 / 2 : ℝ) * (x.re * v.re + x.im * v.im)
    simp [Complex.mul_re, Complex.mul_im]
    ring

private theorem areaForm_curl_real : curl areaRealForm = 1 := by
  funext x
  unfold curl
  rw [areaRealForm.fderiv]
  change (1 / 2 : ℝ) * (1 * 1 - 0 * 0) - (1 / 2 : ℝ) * (0 * 0 - 1 * 1) = 1
  norm_num

private theorem areaForm_curl_imag : curl areaImagForm = 0 := by
  funext x
  unfold curl
  rw [areaImagForm.fderiv]
  change (-1 / 2 : ℝ) * (1 * 0 + 0 * 1) - (-1 / 2 : ℝ) * (0 * 1 + 1 * 0) = 0
  norm_num

theorem signedJordanArea : signedJordanArea_type := by
  intro c D E hDE z hz
  let f (t : ℝ) := star (Specs.YeChenExp.JordanSides.lift c.curve t) *
    deriv (Specs.YeChenExp.JordanSides.lift c.curve) t / (2 * Complex.I)
  have hcomp (t : ℝ) := areaForm_components (Specs.YeChenExp.JordanSides.lift c.curve t)
    (deriv (Specs.YeChenExp.JordanSides.lift c.curve) t)
  obtain ⟨hR, hRI⟩ := jordanGreen_integrable c D E univ areaRealForm hDE isOpen_univ
    (subset_univ _) areaRealForm.contDiff.contDiffOn z hz
  obtain ⟨hI, hII⟩ := jordanGreen_integrable c D E univ areaImagForm hDE isOpen_univ
    (subset_univ _) areaImagForm.contDiff.contDiffOn z hz
  let k := Specs.YeChenExp.Winding.winding c.traversal z
  let A := (Specs.YeChenExp.Base.planeArea D).toReal
  have hk : (k : ℝ) * (k : ℝ) = 1 := by
    obtain ⟨_, j, hj, hidx, _⟩ := regularJordanWinding c D E hDE
    dsimp [k]
    rw [hidx z hz]
    rcases hj with rfl | rfl <;> norm_num
  change (∫ t in (0 : ℝ)..1, f t) = (k : ℂ) * (A : ℂ)
  have hR' : IntervalIntegrable (fun t => (f t).re) volume 0 1 :=
    hR.congr (fun t _ => (hcomp t).1.symm)
  have hI' : IntervalIntegrable (fun t => (f t).im) volume 0 1 :=
    hI.congr (fun t _ => (hcomp t).2.symm)
  have hIR : (∫ t in (0 : ℝ)..1, (f t).re) = loopIntegral areaRealForm c :=
    intervalIntegral.integral_congr fun t _ => (hcomp t).1
  have hII' : (∫ t in (0 : ℝ)..1, (f t).im) = loopIntegral areaImagForm c :=
    intervalIntegral.integral_congr fun t _ => (hcomp t).2
  have hvalR : (∫ t in (0 : ℝ)..1, (f t).re) = (k : ℝ) * A := by
    have h : A = (k : ℝ) * (∫ t in (0 : ℝ)..1, (f t).re) := by
      rw [hIR]
      simpa [k, A, areaForm_curl_real, measureReal_def] using hRI
    rw [h, ← mul_assoc, hk, one_mul]
  have hvalI : (∫ t in (0 : ℝ)..1, (f t).im) = 0 := by
    have h : (k : ℝ) * (∫ t in (0 : ℝ)..1, (f t).im) = 0 := by
      rw [hII']
      simpa [k, areaForm_curl_imag] using hII.symm
    calc
      _ = (k : ℝ) * ((k : ℝ) * ∫ t in (0 : ℝ)..1, (f t).im) := by
        rw [← mul_assoc, hk, one_mul]
      _ = 0 := by rw [h, mul_zero]
  have hl (t : ℝ) : f t = ((f t).re : ℂ) + ((f t).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  rw [show (∫ t in (0 : ℝ)..1, f t) =
      ∫ t in (0 : ℝ)..1, ((f t).re : ℂ) + ((f t).im : ℂ) * Complex.I
    from intervalIntegral.integral_congr (fun t _ => hl t)]
  have hRc : IntervalIntegrable (fun t => ((f t).re : ℂ)) volume 0 1 :=
    intervalIntegrable_iff.mpr hR'.def'.ofReal
  have hIc : IntervalIntegrable (fun t => ((f t).im : ℂ)) volume 0 1 :=
    intervalIntegrable_iff.mpr hI'.def'.ofReal
  rw [intervalIntegral.integral_add hRc (hIc.mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hvalR, hvalI]
  push_cast
  ring

end YeChenExp
