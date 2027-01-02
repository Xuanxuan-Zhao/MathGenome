import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Hypersurfaces

noncomputable section
open scoped Manifold ContDiff CompactlySupported Topology
open Filter Set P202.GreenData P202.ConnectionData
namespace IndexGeometry.GEO12.C0401
open Geometry FirstVariation Transport Atlas
set_option maxHeartbeats 1600000
variable {S N : Manifold} {g : RiemannianMetric N} (A : Hypersurface S N g)
  (P : ChartPartition S)

theorem area_eq [CompactSpace S] : mapArea g P A.F = A.area P := by
  unfold mapArea Integration.chartSum Hypersurface.area Hypersurface.integrate
  simp only [A.pullback, one_mul]

theorem flux_div [CompactSpace S] (X : TangentField S) (hX : VectorFieldOn S univ X) :
    Flux A X (A.integrate P (divergence A.induced X)) := by
  intro G hg b
  obtain ⟨C,hc,_⟩ := Support.Integration.green.1 G
  let Y : Field S.presentation := ⟨field X,
    fun x => (smooth_genome isOpen_univ X).mp hX x (mem_univ x)⟩
  obtain ⟨F,Q,hF,hQ,he⟩ := Support.Integration.green.2.2.2.1 G C hc b Y
  refine ⟨Q, fun p => ?_, ?_⟩
  · rw [hQ, flux, ← hg, LinearEquiv.apply_symm_apply]
    rfl
  · have hd : ∀ x v, pointDerivative C Y.val x (tangentEquiv S x v) =
        tangentEquiv S x (leviCivita A.induced X x v) :=
      fun x => nabla_eq A.induced G C hg hc isOpen_univ hX (mem_univ x)
    rw [Support.Integration.volumeComparison S A.induced G hg P F] at he
    simp_rw [hF, Support.Integration.divergenceComparison S A.induced G hg C Y X hd] at he
    exact he

theorem speed_zero (V : Variation A) (hv : V.Fixed) (x : S) (hx : x ∈ S.model.boundary S) :
    V.speed x = 0 := by
  have he : (fun t => V.map t x) =ᶠ[𝓝 (0 : ℝ)] fun _ => A.F x :=
    hv.mono fun _ h => h x hx
  have hd : mfderiv 𝓘(ℝ, ℝ) N.model (fun t => V.map t x) 0 = 0 := by
    have hc : (fun t => V.map t x) =ᶠ[𝓝 (0 : ℝ)] fun _ => V.map 0 x :=
      he.trans (Eventually.of_forall fun _ => (congrFun V.initial x).symm)
    rw [hc.mfderiv_eq]
    simp
  unfold Variation.speed
  rw [hd]
  exact transport_zero _ _ (congrFun V.initial x)
where
  transport_zero (a b : N) (h : a = b) : h ▸ (0 : Tangent N a) = (0 : Tangent N b) := by
    cases h
    rfl

theorem tangent_zero (x : S) (v : Tangent S x) (c : ℝ)
    (he : mfderiv S.model N.model A.F x v + c • A.nu x = 0) : v = 0 := by
  have hh := congrArg (g.g (A.F x) (A.nu x)) he
  simp only [map_add, map_smul, A.normal, A.unit, smul_eq_mul, mul_one, zero_add, map_zero] at hh
  apply A.immersion.2 x
  simpa [hh] using he

theorem flux_zero {X : TangentField S} {r : ℝ} (hr : Flux A X r)
    (hz : ∀ x ∈ S.model.boundary S, X x = 0) : r = 0 := by
  obtain ⟨b⟩ := Support.Integration.green.2.1 (metric A.induced)
  obtain ⟨Q,hQ,eq⟩ := hr _ (pairing_eq A.induced) b
  have h0 : Q = 0 := by
    ext p
    have hp : p.val ∈ SmoothManifolds.intrinsicBoundary S.presentation := p.property
    rw [Support.Integration.boundary_eq] at hp
    simp [hQ, hz p.val hp]
  have h := P202.Geometry.RiemannianVolume.integral_smul b.metric 0 Q
  rw [eq,h0]
  simpa using h


theorem fixed_reduction [CompactSpace S] (V : Variation A) (hv : V.Fixed)
    (X : TangentField S) (f : S → ℝ)
    (h : ∀ x, V.speed x = mfderiv S.model N.model A.F x (X x) + f x • A.nu x)
    {r : ℝ} (hr : Flux A X r)
    (hd : HasDerivAt (fun t => mapArea g P (V.map t))
      (A.integrate P (fun x => f x * A.meanCurvature x) + r) 0) :
    HasDerivAt (fun t => mapArea g P (V.map t))
      (A.integrate P (fun x => f x * A.meanCurvature x)) 0 := by
  have hz : ∀ x ∈ S.model.boundary S, X x = 0 :=
    fun x hx => tangent_zero A x _ (f x) ((h x).symm.trans (speed_zero A V hv x hx))
  simpa only [flux_zero A hr hz, add_zero] using hd

theorem minimal_integral (ha : A.minimal) (f : S → ℝ) :
    A.integrate P (fun x => f x * A.meanCurvature x) = 0 := by
  simp [Hypersurface.integrate, show ∀ x, A.meanCurvature x = 0 from ha]

open TensorCalculus Transport.Native

theorem normal_components (a : N) {x : S} (hx : x ∈ patch A.F a) :
    ContMDiffAt S.model 𝓘(ℝ, Model N) ∞
      (fun y => components a (A.F y) (A.nu y)) x := by
  let e := trivializationAt (Model N) (Tangent N) a
  let s := fun y => (⟨A.F y, A.nu y⟩ : TangentBundle N.model N)
  have he : s x ∈ e.source := e.mem_source.mpr (show A.F x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source by simpa [patch] using hx)
  have h := ((Bundle.Trivialization.contMDiffAt_iff (f := s) he).mp
    (A.smoothNormal x)).2
  apply h.congr_of_eventuallyEq
  filter_upwards [(patch_open A.immersion.1 a).mem_nhds hx] with y hy
  have hc : A.F y ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source := by simpa [patch] using hy
  have ht : A.F y ∈ e.baseSet := hc
  change _ = (e ⟨A.F y, A.nu y⟩).2
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,
    TangentBundle.continuousLinearMapAt_trivializationAt hc]
  rfl

theorem normal_along : AlongOn A.F univ A.nu := by
  intro a i x hx
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact ((π.contDiff.contMDiff.contMDiffAt).comp x
    (normal_components A a hx.2)).contMDiffWithinAt

theorem normal_eq (X : TangentField S) (x : S) :
    alongD A.F g X A.nu x = A.normalDerivative x (X x) := by
  let p := A.F x
  let Z := extend p (A.nu x)
  let c := fun y => components p (A.F y) (A.nu y)
  have hp := mem_extChartAt_source (I := N.model) p
  have hz := alongD_pull g A.immersion.1 (isOpen_extChartAt_source p) hp
    (extend_smooth p (A.nu x)) X
  apply coframe_ext
  intro i
  have he : coeff A.F (pull A.F Z) p i =ᶠ[𝓝 x] fun _ => c x i := by
    filter_upwards [(patch_open A.immersion.1 p).mem_nhds hp] with y hy
    have ht : components p (A.F y) (Z (A.F y)) = components p p (A.nu x) :=
      ((isInvertible_mfderiv_extChartAt (I := N.model) (x := p) hy).inverse_apply_eq.mp rfl).symm
    exact congrFun ht i
  have hd := d_congr he (X x)
  have hc : d (fun _ : S => c x i) x (X x) = 0 := by simp [d]; rfl
  have hZ := coframe_alongD (f := A.F) g X (pull A.F Z) x i
  rw [show pull A.F Z x = A.nu x from extend_self p _, hd.trans hc, hz] at hZ
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hπ : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (c x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  have hdiff : MDifferentiableAt S.model 𝓘(ℝ, Model N) c x :=
    (normal_components A p hp).mdifferentiableAt (by simp)
  have hcomp : d (coeff A.F A.nu p i) x (X x) =
      mfderiv S.model 𝓘(ℝ, Model N) c x (X x) i := by
    change mfderiv S.model 𝓘(ℝ, ℝ) (π ∘ c) x (X x) = _
    rw [mfderiv_comp_apply x hπ hdiff, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have hinv := (isInvertible_mfderiv_extChartAt hp).inverse_apply_eq.mp
    (rfl : (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) p).inverse
      (mfderiv S.model 𝓘(ℝ, Model N) c x (X x)) = _)
  rw [coframe_alongD, Hypersurface.normalDerivative, map_add, hcomp]
  exact (show _ = _ by
    rw [sub_eq_add_neg]
    exact congrArg₂ (· + ·) (congrFun hinv i) (by rw [zero_sub] at hZ; exact hZ.symm))

theorem variation_pair (X : TangentField S) (f : S → ℝ)
    (hx : VectorFieldOn S univ X) (hf : ScalarOn S univ f)
    (x : S) (u v : Tangent S x) :
    g.g (A.F x) (alongD A.F g (extend x u) (push A.F X + f • A.nu) x)
      (mfderiv S.model N.model A.F x v) =
    A.induced.g x (leviCivita A.induced X x u) v + f x * A.secondFundamental x u v := by
  have hi : Isometric g A.induced A.F := ⟨A.immersion,fun y a b => (A.pullback y a b).symm⟩
  have hn := second_normal g A.induced hi (isOpen_extChartAt_source x)
    (mem_extChartAt_source x) (extend_smooth x u) (hx.mono (subset_univ _)) v
  simp only [secondForm, Pi.sub_apply, map_sub, LinearMap.sub_apply, sub_eq_zero,
    push, pushed, nabla, extend_self] at hn
  rw [alongD_add g A.immersion.1 isOpen_univ (mem_univ x)
    (along_push A.immersion.1 isOpen_univ hx) ((normal_along A).smul hf),
    alongD_smul g A.immersion.1 isOpen_univ (mem_univ x) hf (normal_along A),
    normal_eq, extend_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    A.normal, mul_zero, zero_add, A.pullback, Hypersurface.secondFundamental, hn]

theorem variation_trace (X : TangentField S) (f : S → ℝ)
    (hx : VectorFieldOn S univ X) (hf : ScalarOn S univ f) (x : S) :
    traceMetric A.induced x (fun u v =>
      g.g (A.F x) (alongD A.F g (extend x u) (push A.F X + f • A.nu) x)
        (mfderiv S.model N.model A.F x v)) =
      divergence A.induced X x + f x * A.meanCurvature x := by
  simp only [traceMetric, divergence, Hypersurface.meanCurvature, variation_pair A X f hx hf,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem sqrt_det_derivative {n : Type} [Fintype n] [DecidableEq n]
    (G : ℝ → Matrix n n ℝ) (B : Matrix n n ℝ)
    (h : ∀ i j, HasDerivAt (fun t => G t i j) (B i j) 0)
    (hp : 0 < (G 0).det) :
    HasDerivAt (fun t => Real.sqrt (G t).det)
      ((B * (G 0)⁻¹).trace / 2 * Real.sqrt (G 0).det) 0 := by
  let D : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, by
      change Continuous (fun x : n → n → ℝ => (Matrix.of x).det)
      exact Continuous.matrix_det (continuous_matrix fun i j =>
        (continuous_apply j).comp (continuous_apply i))⟩
  have hd : HasDerivAt (fun t i j => G t i j) (fun i j => B i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have he := (D.hasFDerivAt _).comp_hasDerivAt 0 hd
  rw [ContinuousMultilinearMap.linearDeriv_apply] at he
  change HasDerivAt (fun t => (G t).det)
    (∑ i, ((G 0).updateRow i (B i)).det) 0 at he
  let C := B * (G 0)⁻¹
  have hc : C * G 0 = B := by
    rw [show C = _ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.ne'), Matrix.mul_one]
  have hr (i : n) : B i = ∑ k, C i k • G 0 k := by
    conv_lhs => rw [← hc]
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  simp_rw [hr, Matrix.det_updateRow_sum, smul_eq_mul] at he
  rw [← Finset.sum_mul] at he
  convert he.sqrt hp.ne' using 1
  change C.trace / 2 * _ = C.trace * _ / _
  have hs := Real.sq_sqrt hp.le
  field_simp
  rw [hs]

theorem density_derivative (X : TangentField S) (f : S → ℝ)
    (hx : VectorFieldOn S univ X) (hf : ScalarOn S univ f) (x : S)
    (G : ℝ → Matrix (Fin S.dim) (Fin S.dim) ℝ)
    (h0 : G 0 = gram A.induced x (basis x))
    (hd : ∀ i j, HasDerivAt (fun t => G t i j)
      (g.g (A.F x) (alongD A.F g (coordField x i) (push A.F X + f • A.nu) x)
        (mfderiv S.model N.model A.F x (basis x j)) +
       g.g (A.F x) (alongD A.F g (coordField x j) (push A.F X + f • A.nu) x)
        (mfderiv S.model N.model A.F x (basis x i))) 0) :
    HasDerivAt (fun t => Real.sqrt (G t).det)
      ((divergence A.induced X x + f x * A.meanCurvature x) *
        volumeDensity A.induced x (basis x)) 0 := by
  let B := fun u v => g.g (A.F x) (alongD A.F g (extend x u) (push A.F X + f • A.nu) x)
    (mfderiv S.model N.model A.F x v)
  let D := Matrix.of fun i j => B (basis x i) (basis x j) + B (basis x j) (basis x i)
  have hp : 0 < (G 0).det := h0.symm ▸ (gramPositive A.induced x (basis x)).det_pos
  have htr : (D * (G 0)⁻¹).trace =
      traceMetric A.induced x (fun u v => B v u) + traceMetric A.induced x B := by
    simp only [h0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [D, Matrix.of_apply, traceMetric, mul_add,
      Finset.sum_add_distrib, mul_comm]
  have H := sqrt_det_derivative G D hd hp
  rw [htr, trace_swap, show traceMetric A.induced x B = _ from variation_trace A X f hx hf x,
    h0, add_self_div_two] at H
  exact H

open MeasureTheory

theorem differentiate_integral [CompactSpace S] (J D : ℝ → S → ℝ)
    {K : Set ℝ} (hk : IsCompact K) (h0 : K ∈ 𝓝 (0 : ℝ))
    (hj : ∀ t ∈ K, Continuous (J t))
    (hd : ContinuousOn (Function.uncurry D) (K ×ˢ (univ : Set S)))
    (he : ∀ x t, t ∈ K → HasDerivAt (fun r => J r x) (D t x) t) :
    HasDerivAt (fun t => A.integrate P (J t)) (A.integrate P (D 0)) 0 := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  obtain ⟨μ,⟨_,hfin,hm⟩,_⟩ :=
    P202.Geometry.RiemannianVolume.measure_representation_exists (metric A.induced)
  let : IsFiniteMeasure μ := ⟨hfin univ isCompact_univ⟩
  have hEq (f : S → ℝ) (hf : Continuous f) : (∫ x, f x ∂μ) = A.integrate P f := by
    let F : C_c(S, ℝ) := ⟨⟨f,hf⟩, isClosed_closure.isCompact⟩
    exact (hm F).trans (Support.Integration.volumeComparison S A.induced _
      (pairing_eq A.induced) P F)
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_univ (X := S))).exists_bound_of_continuousOn hd
  have hmem := mem_of_mem_nhds h0
  have hD : Continuous (D 0) := by
    rw [← continuousOn_univ]
    exact hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hmem,hx⟩)
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := J) (F' := D) (bound := fun _ => C) h0
    (Eventually.mono h0 fun t ht => (hj t ht).aestronglyMeasurable)
    ((hj 0 hmem).integrable_of_hasCompactSupport isClosed_closure.isCompact)
    hD.aestronglyMeasurable
    (ae_of_all _ fun x t ht => hC (t,x) ⟨ht,mem_univ x⟩)
    (integrable_const C) (ae_of_all _ he)).2
  rw [hEq _ hD] at hi
  exact hi.congr_of_eventuallyEq (Eventually.mono h0 fun t ht => (hEq _ (hj t ht)).symm)

theorem integrate_add [CompactSpace S] {f k : S → ℝ} (hf : Continuous f) (hk : Continuous k) :
    A.integrate P (f + k) = A.integrate P f + A.integrate P k := by
  let F : C_c(S, ℝ) := ⟨⟨f,hf⟩, isClosed_closure.isCompact⟩
  let L : C_c(S, ℝ) := ⟨⟨k,hk⟩, isClosed_closure.isCompact⟩
  have h := P202.Geometry.RiemannianVolume.integral_add (metric A.induced) F L
  simp_rw [Support.Integration.volumeComparison S A.induced _ (pairing_eq A.induced) P] at h
  exact h

theorem divergence_continuous [CompactSpace S] (X : TangentField S)
    (hX : VectorFieldOn S univ X) : Continuous (divergence A.induced X) := by
  let Y : Field S.presentation := ⟨field X,
    fun x => (smooth_genome isOpen_univ X).mp hX x (mem_univ x)⟩
  obtain ⟨b⟩ := Support.Integration.green.2.1 (metric A.induced)
  obtain ⟨F,_,hF,_⟩ := Support.Integration.green.2.2.2.1 _ _ (isLeviCivita A.induced) b Y
  have he : ⇑F = divergence A.induced X := by
    funext x
    exact (hF x).trans (Support.Integration.divergenceComparison S A.induced _
      (pairing_eq A.induced) _ Y X
      (fun y => pointDerivative_eq A.induced isOpen_univ hX (mem_univ y)) x)
  rw [← he]
  exact F.continuous

theorem formula_of_density [CompactSpace S] (V : Variation A) (X : TangentField S)
    (f : S → ℝ) (hx : VectorFieldOn S univ X)
    (J D : ℝ → S → ℝ) {K : Set ℝ} (hk : IsCompact K) (h0 : K ∈ 𝓝 (0 : ℝ))
    (hj : ∀ t ∈ K, Continuous (J t))
    (hd : ContinuousOn (Function.uncurry D) (K ×ˢ (univ : Set S)))
    (he : ∀ x t, t ∈ K → HasDerivAt (fun r => J r x) (D t x) t)
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), mapArea g P (V.map t) = A.integrate P (J t))
    (hD : ∀ x, D 0 x = divergence A.induced X x + f x * A.meanCurvature x) :
    ∃ r, Flux A X r ∧ HasDerivAt (fun t => mapArea g P (V.map t))
      (A.integrate P (fun x => f x * A.meanCurvature x) + r) 0 := by
  refine ⟨_,flux_div A P X hx,?_⟩
  have hc : Continuous (D 0) := by
    rw [← continuousOn_univ]
    exact hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x h => ⟨mem_of_mem_nhds h0,h⟩)
  have hdiv := divergence_continuous A X hx
  have hm : Continuous (fun x => f x * A.meanCurvature x) := by
    convert hc.sub hdiv using 1
    funext x
    simp [hD]
  have H := differentiate_integral A P J D hk h0 hj hd he
  rw [show D 0 = divergence A.induced X + (fun x => f x * A.meanCurvature x)
    from funext hD, integrate_add A P hdiv hm, add_comm] at H
  exact H.congr_of_eventuallyEq ha


def mapGram (g : RiemannianMetric N) (F : S → N) (x : S)
    (b : Fin S.dim → Tangent S x) : Matrix (Fin S.dim) (Fin S.dim) ℝ :=
  Matrix.of fun i j => g.g (F x) (mfderiv S.model N.model F x (b i))
    (mfderiv S.model N.model F x (b j))

def relativeDensity (F : S → N) (x : S) :=
  Real.sqrt (mapGram g F x (basis x)).det / volumeDensity A.induced x (basis x)

theorem density_frame (F : S → N) (x : S) (b : Fin S.dim → Tangent S x) :
    Real.sqrt (mapGram g F x b).det =
    |((basis x).toMatrix b).det| * Real.sqrt (mapGram g F x (basis x)).det := by
  let T := (basis x).toMatrix b
  have he : mapGram g F x b = T.transpose * mapGram g F x (basis x) * T := by
    ext i j
    let L := mfderiv S.model N.model F x
    change g.g (F x) (L (b i)) (L (b j)) = _
    conv_lhs =>
      rw [← (basis x).sum_repr (b i), ← (basis x).sum_repr (b j)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Module.Basis.toMatrix_apply,
      mapGram, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, L]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show T.det * _ * T.det = T.det ^ 2 * (mapGram g F x (basis x)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem mapGram_initial (x : S) :
    mapGram g A.F x (basis x) = gram A.induced x (basis x) := by
  ext i j
  simp [mapGram, gram, A.pullback]

theorem mapArea_integrate (F : S → N) :
    mapArea g P F = A.integrate P (relativeDensity A F) := by
  unfold mapArea Integration.chartSum Hypersurface.integrate
  congr 1
  funext i
  apply integral_congr_ae
  filter_upwards with z
  let a := P.center i
  let x := (extChartAt S.model a).symm z
  let b := chartFrame a x
  change Real.sqrt (mapGram g F x b).det = relativeDensity A F x *
    Real.sqrt (Matrix.of fun j k => A.induced.g x (b j) (b k)).det
  have he : (Matrix.of fun j k => A.induced.g x (b j) (b k)) = mapGram g A.F x b := by
    ext j k
    exact A.pullback _ _ _
  rw [he, density_frame F x b, density_frame A.F x b, mapGram_initial]
  unfold relativeDensity volumeDensity
  have hp := Real.sqrt_pos.mpr (gramPositive A.induced x (basis x)).det_pos
  field_simp

def densityRate (V : Variation A) (t : ℝ) (x : S) :=
  deriv (fun r => relativeDensity A (V.map r) x) t

def gramRate (X : TangentField S) (f : S → ℝ) (x : S) (i j : Fin S.dim) :=
  g.g (A.F x) (alongD A.F g (coordField x i) (push A.F X + f • A.nu) x)
    (mfderiv S.model N.model A.F x (basis x j))

theorem formula_of_gram [CompactSpace S] (V : Variation A)
    (X : TangentField S) (f : S → ℝ) (hx : VectorFieldOn S univ X) (hf : ScalarOn S univ f)
    {K : Set ℝ} (hk : IsCompact K) (h0 : K ∈ 𝓝 (0 : ℝ))
    (hc : ∀ t ∈ K, Continuous (relativeDensity A (V.map t)))
    (hd : ContinuousOn (Function.uncurry (densityRate A V)) (K ×ˢ (univ : Set S)))
    (he : ∀ x t, t ∈ K → DifferentiableAt ℝ (fun r => relativeDensity A (V.map r) x) t)
    (hG : ∀ x i j, HasDerivAt (fun t => mapGram g (V.map t) x (basis x) i j)
      (gramRate A X f x i j + gramRate A X f x j i) 0) :
    ∃ r, Flux A X r ∧ HasDerivAt (fun t => mapArea g P (V.map t))
      (A.integrate P (fun x => f x * A.meanCurvature x) + r) 0 := by
  refine formula_of_density A P V X f hx _ _ hk h0 hc hd
    (fun x t ht => (he x t ht).hasDerivAt)
    (Eventually.of_forall fun t => mapArea_integrate A P (V.map t)) ?_
  intro x
  have h := density_derivative A X f hx hf x (fun t => mapGram g (V.map t) x (basis x))
    (by rw [V.initial, mapGram_initial]) (hG x)
  have hp : 0 < volumeDensity A.induced x (basis x) :=
    Real.sqrt_pos.mpr (gramPositive A.induced x (basis x)).det_pos
  exact (h.div_const (volumeDensity A.induced x (basis x))).deriv.trans
    (mul_div_cancel_right₀ _ hp.ne')


local notation "R₁" => 𝓘(ℝ, ℝ)

theorem smooth_pair_at {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : M} {F : M → N}
    {U W : ∀ y, Tangent N (F y)}
    (hF : ContMDiffAt I N.model ∞ F p)
    (hU : ContMDiffAt I (N.model.prod 𝓘(ℝ,Model N)) ∞
      (fun y => (⟨F y, U y⟩ : TangentBundle N.model N)) p)
    (hW : ContMDiffAt I (N.model.prod 𝓘(ℝ,Model N)) ∞
      (fun y => (⟨F y, W y⟩ : TangentBundle N.model N)) p) :
    ContMDiffAt I R₁ ∞ (fun y => g.g (F y) (U y) (W y)) p := by
  let a := F p
  have ha := mem_extChartAt_source (I := N.model) a
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hc (Z : ∀ y, Tangent N (F y)) (hz : ContMDiffAt I (N.model.prod 𝓘(ℝ,Model N)) ∞
      (fun y => (⟨F y, Z y⟩ : TangentBundle N.model N)) p) (i : Fin N.dim) :
      ContMDiffAt I R₁ ∞ (fun y => coframe a i (F y) (Z y)) p := by
    let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hd := (Bundle.contMDiffAt_totalSpace.mp hz).2
    apply (π.contDiff.contMDiff.contMDiffAt.comp p hd).congr_of_eventuallyEq
    filter_upwards [hF.continuousAt.preimage_mem_nhds (ho.mem_nhds ha)] with y hy
    have ht : F y ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source := by
      simpa [a] using (show F y ∈ (extChartAt N.model a).source from hy)
    change _ = π ((trivializationAt (Model N) (Tangent N) a) ⟨F y,Z y⟩).2
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,
      TangentBundle.continuousLinearMapAt_trivializationAt ht]
    rfl
  have hg (i j : Fin N.dim) := (g.smooth _ ho _ _
    (extend_smooth a (basis a i)) (extend_smooth a (basis a j))).contMDiffAt (ho.mem_nhds ha)
  have h := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ =>
      (hc W hW j).mul ((hc U hU i).mul ((hg i j).comp p hF))
  apply h.congr_of_eventuallyEq
  filter_upwards [hF.continuousAt.preimage_mem_nhds (ho.mem_nhds ha)] with y hy
  have hy' : F y ∈ (extChartAt N.model a).source := hy
  conv_lhs => rw [← coframe_span hy' (U y), ← coframe_span hy' (W y)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, coordField, Pi.mul_apply, Function.comp_apply]
  rw [Finset.sum_comm]

theorem spatial_smooth (V : ℝ → S → N) (x : S)
    (hV : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) N.model ∞ (Function.uncurry V) (0,x)) (i : Fin S.dim) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) (N.model.prod 𝓘(ℝ, Model N)) ∞ (fun p : ℝ × S =>
      (⟨V p.1 p.2, mfderiv S.model N.model (V p.1) p.2 (coordField x i p.2)⟩ :
        TangentBundle N.model N)) (0,x) := by
  let L := fun p : ℝ × S => (⟨p,(0,coordField x i p.2)⟩ : TangentBundle ((𝓘(ℝ, ℝ)).prod S.model) (ℝ × S))
  have hL : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) (((𝓘(ℝ, ℝ)).prod S.model)).tangent ∞ L (0,x) := by
    have hX := (extend_smooth x (basis x i)).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    have hz := Bundle.contMDiff_zeroSection (n := ∞) (IB := R₁) (F := ℝ) ℝ (TangentSpace R₁ : ℝ → Type)
    exact (contMDiff_equivTangentBundleProd_symm (I := R₁) (I' := S.model)
      (M := ℝ) (M' := S) _).comp (0,x)
        ((hz.contMDiffAt.comp _ contMDiffAt_fst).prodMk (hX.comp _ contMDiffAt_snd))
  have h := (hV.contMDiffAt_tangentMap (X := L (0,x)) (m := ∞)
    (by simp)).comp _ hL
  apply h.congr_of_eventuallyEq
  have he := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hV.of_le (by simp))
  filter_upwards [he] with p hp
  have ht := hp.mdifferentiableAt one_ne_zero
  have e := mfderiv_comp_apply p.2 ht
    (show MDifferentiableAt S.model ((𝓘(ℝ, ℝ)).prod S.model) (fun y => (p.1,y)) p.2 from
      mdifferentiableAt_const.prodMk mdifferentiableAt_id) (coordField x i p.2)
  rw [mfderiv_prod_right] at e
  exact congrArg (fun w => (⟨V p.1 p.2,w⟩ : TangentBundle N.model N)) e

theorem gram_det_smooth (V : ℝ → S → N) (x : S)
    (hV : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) N.model ∞ (Function.uncurry V) (0,x)) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) R₁ ∞ (fun p : ℝ × S =>
      (mapGram g (V p.1) p.2 (chartFrame x p.2)).det) (0,x) := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ =>
    smooth_pair_at (g := g) hV (spatial_smooth V x hV (σ i)) (spatial_smooth V x hV i))

theorem density_smooth (V : Variation A) (x : S) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) R₁ ∞ (fun p : ℝ × S =>
      relativeDensity A (V.map p.1) p.2) (0,x) := by
  let D := fun p : ℝ × S => (mapGram g (V.map p.1) p.2 (chartFrame x p.2)).det
  let z := fun p : ℝ × S => ((0 : ℝ),p.2)
  have hd : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) R₁ ∞ D (0,x) := gram_det_smooth (g := g) V.map x (V.smooth x)
  have hp : 0 < D (0,x) := by
    have hb : chartFrame x x = basis x := funext fun i => extend_self x (basis x i)
    simp only [D, V.initial, hb, mapGram_initial]
    exact (gramPositive A.induced x (basis x)).det_pos
  have hz : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) ((𝓘(ℝ, ℝ)).prod S.model) ∞ z (0,x) :=
    contMDiffAt_const.prodMk contMDiffAt_snd
  have hs : ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) R₁ ∞ (fun p => Real.sqrt (D p)) (0,x) := (Real.contDiffAt_sqrt hp.ne' (n := ∞)).contMDiffAt.comp (0,x) hd
  have hd0 := hd.comp (0,x) hz
  apply (hs.div₀ (ContMDiffAt.comp (0,x) (g := fun p => Real.sqrt (D p)) hs hz) (Real.sqrt_pos.mpr hp).ne').congr_of_eventuallyEq
  filter_upwards [hd0.continuousAt.eventually (Ioi_mem_nhds hp)] with p h
  have hh : 0 < Real.sqrt (D (z p)) := Real.sqrt_pos.mpr h
  simp only [Pi.div_apply,Function.comp_apply,D,z,V.initial,density_frame (g := g) _ p.2 (chartFrame x p.2),mapGram_initial] at hh ⊢
  exact (mul_div_mul_left _ _ (left_ne_zero_of_mul hh.ne')).symm

abbrev productModel (S : Manifold) := (𝓘(ℝ, ℝ)).prod S.model

def timeLift (S : Manifold) (p : ℝ × S) : TangentBundle (productModel S) (ℝ × S) :=
  ⟨p,((1 : ℝ), (0 : Tangent S p.2))⟩

theorem timeLift_smooth (S : Manifold) :
    ContMDiff (productModel S) (productModel S).tangent ∞ (timeLift S) := by
  have hz := Bundle.contMDiff_zeroSection (n := ∞) (IB := S.model) (F := Model S) ℝ
    (TangentSpace S.model : S → Type)
  have ht : ContMDiff R₁ (𝓘(ℝ, ℝ)).tangent ∞
      (fun t : ℝ => (⟨t,(1 : ℝ)⟩ : TangentBundle R₁ ℝ)) := by
    intro t
    apply (Bundle.contMDiffAt_section (E := (TangentSpace R₁ : ℝ → Type)) (F := ℝ) (s := fun _ => (1 : ℝ)) t).mpr
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  exact (contMDiff_equivTangentBundleProd_symm (I := R₁) (I' := S.model)
    (M := ℝ) (M' := S)).comp ((ht.comp contMDiff_fst).prodMk (hz.comp contMDiff_snd))

theorem time_rate {J : ℝ × S → ℝ} {p : ℝ × S} (hj : ContMDiffAt (productModel S) R₁ 1 J p) :
    DifferentiableAt ℝ (fun t => J (t,p.2)) p.1 ∧
    deriv (fun t => J (t,p.2)) p.1 = (tangentMap (productModel S) R₁ J (timeLift S p)).2 := by
  have ht : MDifferentiableAt R₁ (productModel S) (fun t => (t,p.2)) p.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd := hj.mdifferentiableAt one_ne_zero
  refine ⟨(mdifferentiableAt_iff_differentiableAt.mp (hd.comp _ ht)),?_⟩
  have h := mfderiv_comp_apply p.1 hd ht (1 : ℝ)
  rw [mfderiv_prod_left, mfderiv_eq_fderiv] at h
  exact h

theorem density_regular [CompactSpace S] (V : Variation A) :
    ∃ K : Set ℝ, IsCompact K ∧ K ∈ 𝓝 (0 : ℝ) ∧
      (∀ t ∈ K, Continuous (relativeDensity A (V.map t))) ∧
      ContinuousOn (Function.uncurry (densityRate A V)) (K ×ˢ (univ : Set S)) ∧
      ∀ x t, t ∈ K → DifferentiableAt ℝ (fun r => relativeDensity A (V.map r) x) t := by
  let J := fun p : ℝ × S => relativeDensity A (V.map p.1) p.2
  let U := {p : ℝ × S | ContMDiffAt (productModel S) R₁ 1 J p}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hp
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set S) ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact (density_smooth A V x).of_le (by simp)
  obtain ⟨u,v,huo,_,htu,htv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hu hsub
  obtain ⟨K,hkc,hK,hku⟩ := exists_compact_subset huo (htu (mem_singleton _))
  have hk : K ×ˢ (univ : Set S) ⊆ U := (prod_mono hku htv).trans h
  refine ⟨K,hkc,mem_interior_iff_mem_nhds.mp hK,?_,?_,fun x t ht => (time_rate (J := J) (p := (t,x))
    (hk ⟨ht,mem_univ x⟩)).1⟩
  · intro t ht
    exact continuous_iff_continuousAt.mpr fun x =>
      (show ContMDiffAt (productModel S) R₁ 1 J (t,x) from hk ⟨ht,mem_univ x⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
  · intro p hp
    have hj : ContMDiffAt (productModel S) R₁ 1 J p := hk hp
    have ht := (hj.continuousAt_tangentMap (x₀ := timeLift S p) le_rfl).comp
      (timeLift_smooth S).continuous.continuousAt
    have hc := (contMDiff_snd_tangentBundle_modelSpace ℝ R₁ (n := ∞)).continuous.continuousAt.comp ht
    apply ContinuousAt.continuousWithinAt
    apply hc.congr
    filter_upwards [hu.mem_nhds (hk hp)] with q hq
    exact (time_rate (J := J) (p := q) hq).2.symm

/-- Exchange time and spatial differentiation, including at points in the closure of the interior of a model half-space. -/
theorem mixed_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hi : x ∈ closure (interior s)) (F : ℝ × E → ℝ)
    (hf : ContDiffWithinAt ℝ ∞ F (univ ×ˢ s) (0,x)) (v : E) :
    HasDerivAt (fun t => fderivWithin ℝ (fun y => F (t,y)) s x v)
      (fderivWithin ℝ (fun y => deriv (fun t => F (t,y)) 0) s x v) 0 := by
  let U := (univ : Set ℝ) ×ˢ s
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hs
  have hp : ((0 : ℝ), x) ∈ U := ⟨mem_univ _,hx⟩
  have hp' : ((0 : ℝ), x) ∈ closure (interior U) := by
    simpa [U,interior_prod_eq,closure_prod_eq] using hi
  have symm := hf.isSymmSndFDerivWithinAt (by simp) hu hp' hp
  let D := fderivWithin ℝ F U
  have hD : DifferentiableWithinAt ℝ D U (0,x) :=
    (hf.fderivWithin_right (m := 1) hu (by simp) hp).differentiableWithinAt one_ne_zero
  have ht (y : E) : HasDerivAt (fun t : ℝ => (t,y)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hz (t : ℝ) : HasFDerivWithinAt (fun y => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) s x :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
  have he : ∀ᶠ p in 𝓝[U] ((0 : ℝ),x), DifferentiableWithinAt ℝ F U p := by
    have e := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    rw [insert_eq_of_mem hp] at e
    exact e.mono fun _ h => h.differentiableWithinAt one_ne_zero
  have h1 : (fun y => deriv (fun t => F (t,y)) 0) =ᶠ[𝓝[s] x] fun y => D (0,y) (1,0) := by
    have H : Tendsto (fun y => ((0 : ℝ),y)) (𝓝[s] x) (𝓝[U] (0,x)) :=
      (hz 0).continuousWithinAt.tendsto_nhdsWithin (fun _ h => ⟨mem_univ _,h⟩)
    filter_upwards [H.eventually he,self_mem_nhdsWithin] with y hy hys
    exact (hy.hasFDerivWithinAt.comp_hasDerivAt 0 (ht y)
      (Eventually.of_forall fun _ => show (_,y) ∈ U from ⟨mem_univ _,hys⟩)).deriv
  have h2 : (fun t => fderivWithin ℝ (fun y => F (t,y)) s x v) =ᶠ[𝓝 0] fun t => D (t,x) (0,v) := by
    have H : Tendsto (fun t => (t,x)) (𝓝 (0 : ℝ)) (𝓝[U] (0,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(ht x).continuousAt,Eventually.of_forall fun _ => ⟨mem_univ _,hx⟩⟩
    filter_upwards [H.eventually he] with t ht'
    exact DFunLike.congr_fun ((ht'.hasFDerivWithinAt.comp x (hz t)
      (fun _ h => ⟨mem_univ _,h⟩)).fderivWithin (hs x hx)) v
  have h3 (w : ℝ × E) : HasFDerivWithinAt (fun q => D q w)
      ((fderivWithin ℝ D U (0,x)).flip w) U (0,x) := by
    simpa using hD.hasFDerivWithinAt.clm_apply (hasFDerivAt_const w (0,x)).hasFDerivWithinAt
  erw [h1.fderivWithin_eq_of_mem hx, ((h3 (1,0)).comp x (hz 0)
    (fun _ h => ⟨mem_univ _,h⟩)).fderivWithin (hs x hx)]
  apply HasDerivAt.congr_of_eventuallyEq _ h2
  convert (h3 (0,v)).comp_hasDerivAt 0 (ht x)
    (Eventually.of_forall fun t => show (t,x) ∈ U from ⟨mem_univ _,hx⟩) using 1
  · rfl
  exact symm (0,v) (1,0)
theorem spatial_chart {x : S} {f : S → ℝ} (hf : MDifferentiableAt S.model R₁ f x)
    (v : Tangent S x) :
    d f x v = fderivWithin ℝ (fun z => f ((extChartAt S.model x).symm z)) (range S.model)
      (extChartAt S.model x x) (tangentSpaceCastModel S.model x v) := by
  unfold d mfderiv
  rw [ite_eq_left hf]
  rfl

theorem mixed_spatial {x : S} {J : ℝ × S → ℝ}
    (hj : ContMDiffAt (productModel S) R₁ ∞ J (0,x))
    (hd : MDifferentiableAt S.model R₁ (fun y => deriv (fun t => J (t,y)) 0) x)
    (v : Tangent S x) :
    HasDerivAt (fun t => d (fun y => J (t,y)) x v)
      (d (fun y => deriv (fun t => J (t,y)) 0) x v) 0 := by
  let e := extChartAt S.model x
  let F : ℝ × Model S → ℝ := fun p => J (p.1,e.symm p.2)
  have he : e x ∈ range S.model := by
    exact ⟨chartAt (SmoothManifolds.ModelData.ModelSpace S.dim S.kind) x x,rfl⟩
  have h : ContDiffWithinAt ℝ ∞ F (univ ×ˢ range S.model) (0,e x) := by
    have h' := (contMDiffAt_iff.mp hj).2
    unfold productModel at h'
    rw [extChartAt_prod, ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ] at h'
    exact h'
  rw [spatial_chart hd]
  apply (mixed_slice S.model.uniqueDiffOn he (S.model.range_subset_closure_interior he)
    F h (tangentSpaceCastModel S.model x v)).congr_of_eventuallyEq
  have he' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hj.of_le (by simp))
  have ht : ContinuousAt (fun t : ℝ => (t,x)) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually he'] with t h'
  exact spatial_chart ((h'.mdifferentiableAt one_ne_zero).comp x
    (show MDifferentiableAt S.model (productModel S) (fun y => (t,y)) x from
      mdifferentiableAt_const.prodMk mdifferentiableAt_id)) v

theorem smooth_speed (V : Variation A) :
    ContMDiff S.model (N.model.prod 𝓘(ℝ,Model N)) ∞
      (fun x => (⟨A.F x,V.speed x⟩ : TangentBundle N.model N)) := by
  intro x
  have hl := ((timeLift_smooth S).contMDiffAt.comp x
    (show ContMDiffAt S.model (productModel S) ∞ (fun y => ((0 : ℝ),y)) x from
      contMDiffAt_const.prodMk contMDiffAt_id))
  have h := ((V.smooth x).contMDiffAt_tangentMap (X := timeLift S (0,x))
    (m := ∞) (by simp)).comp x hl
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  have ht := (V.smooth y).mdifferentiableAt (by simp)
  have e := mfderiv_comp_apply (0 : ℝ) ht
    (show MDifferentiableAt R₁ (productModel S) (fun t => (t,y)) 0 from
      mdifferentiableAt_id.prodMk mdifferentiableAt_const) (1 : ℝ)
  unfold productModel at e
  rw [mfderiv_prod_left] at e
  exact (transport_mk _ _ (congrFun V.initial y) _).trans
    (congrArg (fun w => (⟨V.map 0 y,w⟩ : TangentBundle N.model N)) e)
where
  transport_mk (a b : N) (h : a = b) (w : Tangent N a) :
      (⟨b,h ▸ w⟩ : TangentBundle N.model N) = ⟨a,w⟩ := by
    cases h
    rfl

theorem velocity_chain (V : Variation A) {x : S} {φ : N → ℝ}
    (hφ : MDifferentiableAt N.model R₁ φ (A.F x)) :
    HasDerivAt (fun t => φ (V.map t x)) (d φ (A.F x) (V.speed x)) 0 := by
  have ht : MDifferentiableAt R₁ N.model (fun t => V.map t x) 0 :=
    ((V.smooth x).mdifferentiableAt (by simp)).comp (0 : ℝ) (show MDifferentiableAt R₁ (productModel S) (fun t => (t,x)) 0 from mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hh : MDifferentiableAt N.model R₁ φ (V.map 0 x) := V.initial.symm ▸ hφ
  have hd : DifferentiableAt ℝ (fun t => φ (V.map t x)) 0 := mdifferentiableAt_iff_differentiableAt.mp (hh.comp 0 ht)
  have he := mfderiv_comp_apply 0 hh ht (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  convert hd.hasDerivAt using 1
  exact ((show deriv (fun t => φ (V.map t x)) 0 = d φ (V.map 0 x) _ from he).trans (transport_d φ _ _ (congrFun V.initial x) _)).symm
where
  transport_d (φ : N → ℝ) (a b : N) (h : a = b) (w : Tangent N a) :
      d φ a w = d φ b (h ▸ w) := by cases h; rfl

theorem pairing_sums {ι W : Type} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e C : ι → W) (B : ℝ → ι → ι → ℝ)
    (u v : ℝ → ι → ℝ) (u' v' : ι → ℝ)
    (h0 : ∀ i j, B 0 i j = b (e i) (e j))
    (h : ∀ i j, HasDerivAt (fun t => B t i j)
      (b (C i) (e j) + b (e i) (C j)) 0)
    (hu : ∀ i, HasDerivAt (fun t => u t i) (u' i) 0)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (v' i) 0) :
    HasDerivAt (fun t => ∑ i, ∑ j, u t i * v t j * B t i j)
      (b (∑ i, (u' i • e i + u 0 i • C i)) (∑ j, v 0 j • e j) +
       b (∑ i, u 0 i • e i) (∑ j, (v' j • e j + v 0 j • C j))) 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hu i).mul (hv j)).mul (h i j)
  convert he using 1
  simp only [h0, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.mul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring


def componentPath (V : Variation A) (x : S) (u : Tangent S x) (t : ℝ) (k : Fin N.dim) :=
  coframe (A.F x) k (V.map t x) (mfderiv S.model N.model (V.map t) x u)

def componentRate (V : Variation A) (x : S) (u : Tangent S x) (k : Fin N.dim) :=
  d (coeff A.F V.speed (A.F x) k) x u

theorem speed_along (V : Variation A) : AlongOn A.F univ V.speed := by
  intro a i y hy
  let e := trivializationAt (Model N) (Tangent N) a
  let s := fun z => (⟨A.F z, V.speed z⟩ : TangentBundle N.model N)
  have he : s y ∈ e.source := e.mem_source.mpr
    (show A.F y ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source
      by simpa [patch] using hy.2)
  have h := ((Bundle.Trivialization.contMDiffAt_iff (f := s) he).mp (smooth_speed A V y)).2
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  apply ContMDiffAt.contMDiffWithinAt
  apply (π.contDiff.contMDiff.contMDiffAt.comp y h).congr_of_eventuallyEq
  filter_upwards [(patch_open A.immersion.1 a).mem_nhds hy.2] with z hz
  have hc : A.F z ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source :=
    by simpa [patch] using hz
  have ht : A.F z ∈ e.baseSet := hc
  change _ = π (e ⟨A.F z,V.speed z⟩).2
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,
    TangentBundle.continuousLinearMapAt_trivializationAt hc]
  rfl

def ambientCoord (a : N) (k : Fin N.dim) (y : N) := extChartAt N.model a y k

theorem coord_d {a y : N} (hy : y ∈ (extChartAt N.model a).source)
    (k : Fin N.dim) (w : Tangent N y) :
    d (ambientCoord a k) y w = coframe a k y w := by
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hπ : MDifferentiableAt 𝓘(ℝ, Model N) R₁ π (extChartAt N.model a y) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  change mfderiv N.model R₁ (π ∘ extChartAt N.model a) y w = _
  rw [mfderiv_comp_apply y hπ (mdifferentiableAt_extChartAt (by simpa using hy)),
    mfderiv_eq_fderiv,π.fderiv]
  rfl

theorem component_derivative (V : Variation A) (x : S) (u : Tangent S x) (k : Fin N.dim) :
    HasDerivAt (fun t => componentPath A V x u t k) (componentRate A V x u k) 0 := by
  let a := A.F x
  let J := fun p : ℝ × S => ambientCoord a k (V.map p.1 p.2)
  have ha := mem_extChartAt_source (I := N.model) a
  have hφ (y : N) (hy : y ∈ (extChartAt N.model a).source) :
      ContMDiffAt N.model R₁ ∞ (ambientCoord a k) y :=
    (ContinuousLinearMap.proj k : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa using hy))
  have hj : ContMDiffAt (productModel S) R₁ ∞ J (0,x) :=
    (hφ _ (by change V.map 0 x ∈ _; rw [V.initial]; exact ha)).comp _ (V.smooth x)
  have he : (fun y => deriv (fun t => J (t,y)) 0) =ᶠ[𝓝 x] coeff A.F V.speed a k := by
    filter_upwards [(patch_open A.immersion.1 a).mem_nhds (patch_self A.F x)] with y hy
    exact (velocity_chain A V ((hφ (A.F y) hy).mdifferentiableAt (by simp))).deriv.trans
      (coord_d (a := a) hy k _)
  have hd := coeff_diff A.immersion.1 isOpen_univ (mem_univ x) (speed_along A V) k
  have h := mixed_spatial hj (hd.congr_of_eventuallyEq he) u
  rw [d_congr he] at h
  apply h.congr_of_eventuallyEq
  have ht := (V.smooth x).continuousAt.comp (x := (0 : ℝ))
    (show ContinuousAt (fun t : ℝ => (t,x)) 0 from continuousAt_id.prodMk continuousAt_const)
  have hm : V.map 0 x ∈ (extChartAt N.model a).source := by rw [V.initial]; exact ha
  filter_upwards [V.immersions,ht.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds hm)]
    with t him htm
  have ht' : V.map t x ∈ (extChartAt N.model a).source := htm
  exact ((mfderiv_comp_apply x ((hφ _ ht').mdifferentiableAt (by simp))
    (him.1.mdifferentiable (by simp) x) u).trans (coord_d ht' k _)).symm

theorem component_initial (V : Variation A) (x : S) (u : Tangent S x) (k : Fin N.dim) :
    componentPath A V x u 0 k = coframe (A.F x) k (A.F x) (mfderiv S.model N.model A.F x u) := by
  unfold componentPath
  rw [V.initial]

theorem component_sum (V : Variation A) (x : S) (u : Tangent S x) :
    ∑ k, componentPath A V x u 0 k • basis (A.F x) k = mfderiv S.model N.model A.F x u := by
  simpa only [component_initial, coordField, extend_self] using
    (coframe_span (mem_extChartAt_source (I := N.model) (A.F x)) (mfderiv S.model N.model A.F x u))

theorem frozen_derivative (a : N) (u v : Tangent N a) :
    (∑ k, coframe a k a v • leviCivita g (coordField a k) a u) =
      leviCivita g (extend a v) a u := by
  let L := leviLinear g (diff_extend u)
  have h := congrArg L (coframe_span (mem_extChartAt_source (I := N.model) a) v)
  rw [map_sum] at h
  simp only [map_smul,coordField,extend_self] at h
  simp only [coordField, coordinate_symmetry g a u]
  exact h

theorem along_sum_rate (V : Variation A) (x : S) (i : Fin S.dim) :
    (∑ k, (componentRate A V x (basis x i) k • basis (A.F x) k +
      componentPath A V x (basis x i) 0 k •
        leviCivita g (coordField (A.F x) k) (A.F x) (V.speed x))) =
      alongD A.F g (coordField x i) V.speed x := by
  rw [alongD_expand g A.immersion.1 isOpen_univ (mem_univ x) (speed_along A V)
    (patch_self A.F x), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · simp only [componentRate,Native.act,coordField,extend_self,pull,pulled]
  · have he (k : Fin N.dim) := alongD_pull g A.immersion.1 (isOpen_extChartAt_source (A.F x))
      (mem_extChartAt_source (A.F x)) (extend_smooth (A.F x) (basis (A.F x) k)) (coordField x i)
    simp only [component_initial,show ∀ k, alongD A.F g (coordField x i)
      (pull A.F (coordField (A.F x) k)) x = _ from he]
    simp only [push,pushed,coordField,extend_self,coeff]
    erw [frozen_derivative, frozen_derivative, coordinate_symmetry]

def metricPath (V : Variation A) (x : S) (t : ℝ) (i j : Fin N.dim) :=
  g.g (V.map t x) (coordField (A.F x) i (V.map t x)) (coordField (A.F x) j (V.map t x))

theorem metricPath_derivative (V : Variation A) (x : S) (i j : Fin N.dim) :
    HasDerivAt (fun t => metricPath A V x t i j)
      (g.g (A.F x) (leviCivita g (coordField (A.F x) i) (A.F x) (V.speed x)) (basis (A.F x) j) +
       g.g (A.F x) (basis (A.F x) i) (leviCivita g (coordField (A.F x) j) (A.F x) (V.speed x))) 0 := by
  rw [← compatible_coord]
  apply velocity_chain A V (x := x) (φ := fun y => g.g y (coordField (A.F x) i y) (coordField (A.F x) j y))
  exact diff_scalar_on (isOpen_extChartAt_source (A.F x)) (mem_extChartAt_source (A.F x))
    (g.smooth _ (isOpen_extChartAt_source (A.F x)) _ _
      (extend_smooth _ _) (extend_smooth _ _))

theorem pairing_components (a y : N) (hy : y ∈ (extChartAt N.model a).source)
    (u v : Tangent N y) :
    g.g y u v = ∑ i, ∑ j, coframe a i y u * coframe a j y v *
      g.g y (coordField a i y) (coordField a j y) := by
  conv_lhs => rw [← coframe_span hy u, ← coframe_span hy v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_derivative (V : Variation A) (X : TangentField S) (f : S → ℝ)
    (hv : ∀ y, V.speed y = mfderiv S.model N.model A.F y (X y) + f y • A.nu y)
    (x : S) (i j : Fin S.dim) :
    HasDerivAt (fun t => mapGram g (V.map t) x (basis x) i j)
      (gramRate A X f x i j + gramRate A X f x j i) 0 := by
  let a := A.F x
  have hinit (k l : Fin N.dim) :
      metricPath A V x 0 k l = g.g a (basis a k) (basis a l) := by
    unfold metricPath
    rw [V.initial]
    simp only [coordField,extend_self,a]
  have h := pairing_sums (g.g a) (basis a)
    (fun k => leviCivita g (coordField a k) a (V.speed x)) (metricPath A V x)
    (componentPath A V x (basis x i)) (componentPath A V x (basis x j))
    (componentRate A V x (basis x i)) (componentRate A V x (basis x j))
    hinit (metricPath_derivative A V x) (component_derivative A V x (basis x i))
      (component_derivative A V x (basis x j))
  dsimp only [a] at h
  rw [along_sum_rate,along_sum_rate,component_sum,component_sum,
    g.symm (A.F x) (mfderiv S.model N.model A.F x (basis x i)),
    show V.speed = push A.F X + f • A.nu from funext hv] at h
  apply h.congr_of_eventuallyEq
  have ht := (V.smooth x).continuousAt.comp (x := (0 : ℝ))
    (show ContinuousAt (fun t : ℝ => (t,x)) 0 from continuousAt_id.prodMk continuousAt_const)
  have hm : V.map 0 x ∈ (extChartAt N.model a).source := by rw [V.initial]; exact mem_extChartAt_source _
  filter_upwards [ht.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds hm)] with t ht'
  exact pairing_components (g := g) a (V.map t x) ht' _ _

/-- GEO-12 C04.01 with positive normal derivative and outward conormal. -/
theorem formula : Specs.IndexGeometry.GEO12.C0401.formula := by
  intro S N hS g A P V X f hx hf hv
  obtain ⟨K,hk,h0,hc,hd,he⟩ := density_regular A V
  exact formula_of_gram A P V X f hx hf hk h0 hc hd he (gram_derivative A V X f hv)

theorem span_velocity (x : S) (w : Tangent N (A.F x)) :
    ∃ (u : Tangent S x) (c : ℝ), mfderiv S.model N.model A.F x u + c • A.nu x = w := by
  let L : (Tangent S x × ℝ) →ₗ[ℝ] Tangent N (A.F x) :=
    (mfderiv S.model N.model A.F x).toLinearMap.coprod
      (LinearMap.toSpanSingleton ℝ _ (A.nu x))
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,c⟩ he
    change mfderiv S.model N.model A.F x u + c • A.nu x = 0 at he
    have hh := congrArg (g.g (A.F x) (A.nu x)) he
    simp only [map_add, map_smul, A.normal, A.unit, smul_eq_mul, mul_one, zero_add, map_zero] at hh
    have hu : u = 0 := A.immersion.2 x (by simpa [hh] using he)
    simp [hu,hh]
  have hr : Module.finrank ℝ (Tangent S x × ℝ) = Module.finrank ℝ (Tangent N (A.F x)) := by
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_eq_card_basis (basis x),
      Module.finrank_eq_card_basis (basis (A.F x)),Fintype.card_fin,Fintype.card_fin,A.codim]
  obtain ⟨⟨u,c⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hin w
  exact ⟨u,c,h⟩

theorem decompose_speed (V : Variation A) :
    ∃ (X : TangentField S) (f : S → ℝ), VectorFieldOn S univ X ∧ ScalarOn S univ f ∧
    ∀ x, V.speed x = mfderiv S.model N.model A.F x (X x) + f x • A.nu x := by
  let X := fun x => tangentPart g A.induced A.F x (V.speed x)
  let f := fun x => g.g (A.F x) (A.nu x) (V.speed x)
  refine ⟨X,f,tangent_smooth g A.induced A.immersion.1 isOpen_univ (speed_along A V),?_,?_⟩
  · intro x _
    exact (smooth_pair_at (g := g) (A.immersion.1 x) (A.smoothNormal x)
      (smooth_speed A V x)).contMDiffWithinAt
  · intro x
    obtain ⟨u,c,h⟩ := span_velocity A x (V.speed x)
    have hf : f x = c := by
      unfold f
      rw [← h]
      simp [A.normal,A.unit]
    have hx : X x = u := by
      apply metric_ext A.induced x
      intro i
      rw [A.induced.symm x _ (X x),A.induced.symm x _ u]
      unfold X
      rw [tangent_pair,← h,A.pullback]
      simp [A.normal]
    rw [hf,hx,h]

theorem minimal_stationary [CompactSpace S] (ha : A.minimal) : Stationary A P := by
  intro V hv
  obtain ⟨X,f,hX,hf,he⟩ := decompose_speed A V
  obtain ⟨r,hr,hd⟩ := formula S N g A P V X f hX hf he
  have h := fixed_reduction A P V hv X f he hr hd
  rwa [minimal_integral A P ha f] at h

def normalLinear (x : S) : Tangent S x →ₗ[ℝ] Tangent N (A.F x) :=
  let p := A.F x
  let c := fun y => components p (A.F y) (A.nu y)
  (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) p).inverse.toLinearMap.comp
    (mfderiv S.model 𝓘(ℝ, Model N) c x).toLinearMap +
    (leviLinear g (diff_extend (A.nu x))).comp (mfderiv S.model N.model A.F x).toLinearMap

def shapeField : BilinearField S := fun x =>
  (LinearMap.dualMap (mfderiv S.model N.model A.F x).toLinearMap).comp
    ((g.g (A.F x)).comp (normalLinear A x))

theorem mean_smooth : ScalarOn S univ A.meanCurvature := by
  change ScalarOn S univ (contraction A.induced (shapeField A))
  apply contraction_smooth _ _ isOpen_univ
  intro U ho hs X Y hx hy x h
  have H := (along_metric g A.immersion.1 ho h
    (alongD_smooth g A.immersion.1 ho hx ((normal_along A).mono hs))
    (along_push A.immersion.1 ho hy) X).1
  unfold alongPair at H
  simp_rw [normal_eq] at H
  exact H.contMDiffWithinAt

theorem injective_of_det (F : S → N) (x : S)
    (hn : (mapGram g F x (basis x)).det ≠ 0) :
    Function.Injective (mfderiv S.model N.model F x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let w := fun i => (basis x).repr v i
  let D := mapGram g F x (basis x)
  have he : D.mulVec w = 0 := by
    ext i
    have h : g.g (F x) (mfderiv S.model N.model F x (basis x i))
        (mfderiv S.model N.model F x v) = 0 := by rw [hv,map_zero]
    conv_lhs at h => rw [← (basis x).sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simpa only [D,w,Matrix.mulVec,dotProduct,mapGram,Matrix.of_apply,Pi.zero_apply,mul_comm] using h
  have hw : w = 0 := by
    have h := congrArg (Matrix.mulVec D⁻¹) he
    rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D
      (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec] at h
    exact h
  rw [← (basis x).sum_repr v]
  exact Finset.sum_eq_zero fun i _ => by rw [show (basis x).repr v i = 0 from congrFun hw i, zero_smul]

theorem uniform_slice [CompactSpace S] {P : ℝ × S → Prop}
    (h : ∀ x, ∀ᶠ q in 𝓝 ((0 : ℝ),x), P q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, P (t,x) := by
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set S) ⊆ interior {q | P q} := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨u,v,hu,_,h0,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [hu.mem_nhds (h0 (mem_singleton _))] with t ht x
  exact interior_subset (hsub ⟨ht,hv (mem_univ x)⟩)

theorem nearby_immersions [CompactSpace S] (F : ℝ → S → N) (h0 : F 0 = A.F)
    (hf : ∀ x, ∀ᶠ p in 𝓝 ((0 : ℝ),x), ContMDiffAt (productModel S) N.model ∞ (Function.uncurry F) p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Immersion S N (F t) := by
  have H (x : S) : ∀ᶠ p : ℝ × S in 𝓝 ((0 : ℝ),x),
      ContMDiffAt S.model N.model ∞ (F p.1) p.2 ∧
        Function.Injective (mfderiv S.model N.model (F p.1) p.2) := by
    let D := fun p : ℝ × S => (mapGram g (F p.1) p.2 (chartFrame x p.2)).det
    have hc : ContinuousAt D (0,x) :=
      (gram_det_smooth (g := g) F x (hf x).self_of_nhds).continuousAt
    have hp : 0 < D (0,x) := by
      have hb : chartFrame x x = basis x := funext fun i => extend_self x (basis x i)
      simp only [D,h0,hb,mapGram_initial]
      exact (gramPositive A.induced x (basis x)).det_pos
    filter_upwards [hf x,hc.eventually (Ioi_mem_nhds hp)] with p hs hd
    have hslice := hs.comp p.2 (show ContMDiffAt S.model (productModel S) ∞
      (fun y => (p.1,y)) p.2 from contMDiffAt_const.prodMk contMDiffAt_id)
    refine ⟨hslice,?_⟩
    apply injective_of_det (g := g)
    intro h
    have he : 0 < Real.sqrt (D p) := Real.sqrt_pos.mpr hd
    unfold D at he
    rw [density_frame,h,Real.sqrt_zero,mul_zero] at he
    exact lt_irrefl _ he
  exact (uniform_slice H).mono fun _ ht => ⟨fun y => (ht y).1,fun y => (ht y).2⟩

theorem target_nhds (hn : N.model.boundary N = ∅) (a y : N)
    (hy : y ∈ (extChartAt N.model a).source) :
    (extChartAt N.model a).target ∈ 𝓝 (extChartAt N.model a y) := by
  let : BoundarylessManifold N.model N := ModelWithCorners.Boundaryless.of_boundary_eq_empty hn
  have ht : y ∈ (chart N a).source := by simpa using hy
  exact mem_interior_iff_mem_nhds.mp ((N.model.isInteriorPoint_iff_of_mem_atlas
    (n := ∞) (by simp) (chart_mem_atlas _ a) ht).mp BoundarylessManifold.isInteriorPoint)

/-- Realize normal test velocities supported in one ambient chart by coordinate translation. -/
theorem realize_normal [CompactSpace S] (hn : N.model.boundary N = ∅)
    (a : N) (f : S → ℝ) (hf : ScalarOn S univ f)
    (hs : tsupport f ⊆ patch A.F a)
    (hb : ∀ x ∈ S.model.boundary S, f x = 0) :
    ∃ V : Variation A, V.Fixed ∧ ∀ x, V.speed x = f x • A.nu x := by
  classical
  let e := extChartAt N.model a
  let c := fun x => components a (A.F x) (A.nu x)
  let Z := fun p : ℝ × S => e (A.F p.2) + p.1 • (f p.2 • c p.2)
  let F := fun (t : ℝ) (y : S) =>
    if y ∈ patch A.F a then e.symm (Z (t,y)) else A.F y
  have h0 : F 0 = A.F := by
    funext y
    unfold F
    split
    · rename_i hy
      simpa only [Z,zero_smul,add_zero] using e.left_inv (show A.F y ∈ e.source from hy)
    · rfl
  have hfix (x : S) (h : f x = 0) (t : ℝ) : F t x = A.F x := by
    unfold F
    split
    · rename_i hy
      simpa only [Z,h,zero_smul,smul_zero,add_zero] using e.left_inv (show A.F x ∈ e.source from hy)
    · rfl
  have hz (p : ℝ × S) (hp : p.2 ∈ patch A.F a) :
      ContMDiffAt (productModel S) 𝓘(ℝ,Model N) ∞ Z p := by
    have hm : ContMDiffAt N.model 𝓘(ℝ,Model N) ∞ e (A.F p.2) :=
      contMDiffAt_extChartAt' (by simpa [patch] using hp)
    have hφ := hf.contMDiffAt (univ_mem : (univ : Set S) ∈ 𝓝 p.2)
    exact ((hm.comp p.2 (A.immersion.1 p.2)).comp p contMDiffAt_snd).add
      (contMDiffAt_fst.smul ((hφ.comp p contMDiffAt_snd).smul
        ((normal_components A a hp).comp p contMDiffAt_snd)))
  have hz0 (x : S) : Z (0,x) = e (A.F x) := by simp [Z]
  have hnt (x : S) (hx : x ∈ patch A.F a) : e.target ∈ 𝓝 (Z (0,x)) := by
    rw [hz0]
    exact target_nhds hn a _ hx
  have hop := patch_open A.immersion.1 a
  have hF (x : S) : ∀ᶠ p in 𝓝 ((0 : ℝ),x),
      ContMDiffAt (productModel S) N.model ∞ (Function.uncurry F) p := by
    by_cases hx : x ∈ patch A.F a
    · have hd := (hz (0,x) hx).continuousAt
      filter_upwards [(hop.preimage continuous_snd).mem_nhds (show ((0 : ℝ),x) ∈
        Prod.snd ⁻¹' patch A.F a from hx),hd.preimage_mem_nhds
        (interior_mem_nhds.mpr (hnt x hx))] with p hp ht
      have hmem : e.target ∈ 𝓝 (Z p) := mem_interior_iff_mem_nhds.mp ht
      have he : ContMDiffAt 𝓘(ℝ,Model N) N.model ∞ e.symm (Z p) :=
        (contMDiffWithinAt_extChartAt_symm_target a (mem_of_mem_nhds hmem)).contMDiffAt hmem
      apply (he.comp p (hz p hp)).congr_of_eventuallyEq
      filter_upwards [(hop.preimage continuous_snd).mem_nhds hp] with q hq
      exact ite_eq_left (show q.2 ∈ patch A.F a from hq)
    · have he := ((isClosed_tsupport f).isOpen_compl.preimage
        (continuous_snd : Continuous (@Prod.snd ℝ S)))
      have hmem : ((0 : ℝ),x) ∈ Prod.snd ⁻¹' (tsupport f)ᶜ := fun h => hx (hs h)
      filter_upwards [he.mem_nhds hmem] with p hp
      apply ((A.immersion.1 p.2).comp p (show ContMDiffAt (productModel S) S.model ∞
        Prod.snd p from contMDiffAt_snd)).congr_of_eventuallyEq
      filter_upwards [he.mem_nhds hp] with q hq
      exact hfix q.2 (image_eq_zero_of_notMem_tsupport hq) _
  let V : Variation A := ⟨F,h0,fun x => (hF x).self_of_nhds,nearby_immersions A F h0 hF⟩
  refine ⟨V,Eventually.of_forall fun t y hy => hfix y (hb y hy) t,?_⟩
  intro x
  by_cases hx : x ∈ patch A.F a
  · apply (isInvertible_mfderiv_extChartAt (show A.F x ∈ e.source from hx)).injective
    apply funext
    intro k
    have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord a k) (A.F x) :=
      (ContinuousLinearMap.proj k : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
        (contMDiffAt_extChartAt' (by simpa [patch] using hx))
    have hv := velocity_chain A V (hφ.mdifferentiableAt (by simp))
    rw [coord_d hx] at hv
    have hd : HasDerivAt (fun t => ambientCoord a k (V.map t x)) (f x * c x k) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (f x * c x k)).const_add (e (A.F x) k))
      rw [one_mul] at h
      apply h.congr_of_eventuallyEq
      have ht := (hz (0,x) hx).continuousAt.comp (x := (0 : ℝ))
        (show ContinuousAt (fun t : ℝ => (t,x)) 0 from continuousAt_id.prodMk continuousAt_const)
      filter_upwards [ht.preimage_mem_nhds (hnt x hx)] with t ht'
      change e (F t x) k = _
      rw [show F t x = _ from ite_eq_left hx,e.right_inv (show Z (t,x) ∈ e.target from ht')]
      rfl
    rw [map_smul]
    exact hv.unique hd
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    have he : mfderiv R₁ N.model (fun t => V.map t x) 0 = 0 := by
      have eq : (fun t => V.map t x) = fun _ => A.F x := funext (hfix x hfx)
      rw [eq]
      simp
      rfl
    rw [hfx,zero_smul]
    unfold Variation.speed
    rw [he]
    exact speed_zero.transport_zero _ _ _

open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

theorem integral_zero_interior [CompactSpace S] {f : S → ℝ}
    (hc : Continuous f) (hn : 0 ≤ f) (hz : A.integrate P f = 0)
    (x : S) (hx : S.model.IsInteriorPoint x) : f x = 0 := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let G := metric A.induced
  obtain ⟨μ,⟨hr,hfin,he⟩,_⟩ := measure_representation_exists G
  let : μ.Regular := hr
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  let F : C_c(S, ℝ) := ⟨⟨f,hc⟩, isClosed_closure.isCompact⟩
  have hi : (∫ p, f p ∂μ) = 0 := (he F).trans
    ((Support.Integration.volumeComparison S A.induced G (pairing_eq A.induced) P F).trans hz)
  have ha : ∀ᵐ y ∂μ, f y = 0 := (integral_eq_zero_iff_of_nonneg hn
    (hc.integrable_of_hasCompactSupport isClosed_closure.isCompact)).mp hi
  let c := chart S x
  let K := (P202.MetricData.tangentStructure S.presentation).fiberCoordinates
  have hm := S.compatible (chart_mem_atlas _ x)
  have hl : ∀ᵐ p ∂μ.comap (Subtype.val : c.source → S), f p.val = 0 := by
    rw [ae_iff, (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply]
    apply measure_mono_null _ (ae_iff.mp ha)
    rintro _ ⟨q,hq,rfl⟩
    exact hq
  have hw : Continuous (chartWeight G K c hm) := (density_properties G).2.2.1 K c hm
  rw [measure_chart_local G μ he K c hm, ae_withDensity_iff hw.measurable.ennreal_ofReal] at hl
  have hl' : ∀ᵐ p ∂volume.comap (chartEmbedding c), f p.val = 0 := by
    filter_upwards [hl] with p hp
    apply hp
    unfold chartWeight
    rw [(density_coordinates G K c hm p).1]
    exact (ENNReal.ofReal_pos.mpr (density_coordinates G K c hm p).2).ne'
  rw [ae_iff, (chartEmbedding_measurableEmbedding c).comap_apply] at hl'
  by_contra hfx
  have hmem := inter_mem (extChartAt_source_mem_nhds (I := S.model) x)
    (hc.continuousAt.eventually_ne hfx)
  have him := extChartAt_image_nhds_mem_nhds_of_mem_interior_range
    (mem_extChartAt_source (I := S.model) x) hx hmem
  apply (volume.measure_pos_of_mem_nhds him).ne'
  apply measure_mono_null _ hl'
  rintro _ ⟨y,⟨hy,hfy⟩,rfl⟩
  rw [extChartAt_source] at hy
  exact ⟨⟨y,hy⟩,hfy,(Support.AtlasComparison.extValue S x y).symm⟩

theorem dense_interior (S : Manifold) (x : S) : x ∈ closure (S.model.interior S) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let e := extChartAt S.model x
  have he : e '' (U ∩ e.source) ∈ 𝓝[range S.model] e x := by
    rw [show e = extChartAt S.model x from rfl, ← map_extChartAt_nhds]
    exact image_mem_map (inter_mem hU (extChartAt_source_mem_nhds x))
  obtain ⟨W,hW,hwe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  have hr : e x ∈ range S.model := ⟨chart S x x,rfl⟩
  obtain ⟨z,hz,hzi⟩ := mem_closure_iff_nhds.mp
    (S.model.range_subset_closure_interior hr) (interior W) (interior_mem_nhds.mpr hW)
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hwe ⟨interior_subset hz,interior_subset hzi⟩
  have htarget : e y ∈ interior e.target := by
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (isOpen_interior.mem_nhds hz) (isOpen_interior.mem_nhds hzi))
    intro w hw
    obtain ⟨q,hq,rfl⟩ := hwe ⟨interior_subset hw.1,interior_subset hw.2⟩
    exact e.map_source hq.2
  have hc : y ∈ (chart S x).source := by simpa [e] using hy'
  exact ⟨y,hy,(S.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) hc).mpr htarget⟩

theorem test_zero [CompactSpace S] (hn : N.model.boundary N = ∅)
    (ha : Stationary A P) (a : N) (f : S → ℝ) (hf : ScalarOn S univ f)
    (hs : tsupport f ⊆ patch A.F a) (hb : ∀ x ∈ S.model.boundary S, f x = 0) :
    A.integrate P (fun x => f x * A.meanCurvature x) = 0 := by
  obtain ⟨V,hv,he⟩ := realize_normal A hn a f hf hs hb
  have hx : VectorFieldOn S univ (0 : TangentField S) :=
    (Bundle.contMDiff_zeroSection (n := ∞) (IB := S.model) (F := Model S) ℝ
      (TangentSpace S.model : S → Type)).contMDiffOn
  have he' : ∀ x, V.speed x = mfderiv S.model N.model A.F x ((0 : TangentField S) x) +
      f x • A.nu x := by simpa using he
  obtain ⟨r,hr,hd⟩ := formula S N g A P V 0 f hx hf he'
  exact (fixed_reduction A P V hv 0 f he' hr hd).unique (ha V hv)

theorem stationary_minimal [CompactSpace S] (hn : N.model.boundary N = ∅)
    (ha : Stationary A P) : A.minimal := by
  have hc := continuousOn_univ.mp (mean_smooth A).continuousOn
  have hi : S.model.interior S ⊆ {x | A.meanCurvature x = 0} := by
    intro x hx
    let U := patch A.F (A.F x) ∩ S.model.interior S
    have hu : IsOpen U := (patch_open A.immersion.1 _).inter
      (S.model.isOpen_interior (n := ∞) (by simp))
    have hxu : x ∈ U := ⟨patch_self A.F x,hx⟩
    obtain ⟨W,hw,hxw,hwu,_⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hu (singleton_subset_iff.mpr hxu)
    obtain ⟨ψ,hψ,hψs,hψp⟩ := hw.exists_contMDiff_support_eq (n := ⊤) S.model
    let f := fun y => ψ y * A.meanCurvature y
    have hf : ScalarOn S univ f := hψs.contMDiffOn.mul (mean_smooth A)
    have hs : tsupport f ⊆ U := by
      apply Subset.trans _ hwu
      apply closure_mono
      rw [← hψ]
      intro y hy
      exact left_ne_zero_of_mul (show ψ y * A.meanCurvature y ≠ 0 from hy)
    have hb : ∀ y ∈ S.model.boundary S, f y = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => (S.model.isInteriorPoint_iff_not_isBoundaryPoint y).mp (hs h).2 hy
    have hz := test_zero A P hn ha (A.F x) f hf (hs.trans inter_subset_left) hb
    have hpos : 0 ≤ fun y => f y * A.meanCurvature y := by
      intro y
      change 0 ≤ ψ y * A.meanCurvature y * A.meanCurvature y
      rw [mul_assoc,← sq]
      exact mul_nonneg (hψp _) (sq_nonneg _)
    have H := integral_zero_interior A P ((continuousOn_univ.mp hf.continuousOn).mul hc)
      hpos hz x hx
    have hne : ψ x ≠ 0 := by
      change x ∈ Function.support ψ
      rw [hψ]
      exact hxw (mem_singleton x)
    change A.meanCurvature x = 0
    by_contra h
    exact mul_ne_zero (mul_ne_zero hne h) h H
  intro x
  exact closure_minimal hi (isClosed_eq hc continuous_const) (dense_interior S x)

/-- On a compact source, fixed-boundary stationarity is equivalent to minimality. -/
theorem euler : Specs.IndexGeometry.GEO12.C0401.euler := by
  intro S N hS hn g A P
  exact ⟨stationary_minimal A P hn,minimal_stationary A P⟩

end IndexGeometry.GEO12.C0401
