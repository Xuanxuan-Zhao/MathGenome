import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Shift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC04_01

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.C0402
open Geometry FirstVariation C0401 Transport Atlas TensorCalculus Transport.Native
set_option maxHeartbeats 1600000
variable {S N : Manifold} {g : RiemannianMetric N} (A : Hypersurface S N g)
  (P : ChartPartition S) [CompactSpace S]
local notation "R₁" => 𝓘(ℝ, ℝ)

def rate (J : ℝ → S → ℝ) (t : ℝ) (x : S) := deriv (fun r => J r x) t

omit [CompactSpace S] in
theorem rate_smooth {J : ℝ → S → ℝ} {p : ℝ × S}
    (h : ContMDiffAt (productModel S) R₁ ∞ (Function.uncurry J) p) :
    ContMDiffAt (productModel S) R₁ ∞ (Function.uncurry (rate J)) p := by
  have ht := (h.contMDiffAt_tangentMap (X := timeLift S p) (m := ∞)
    (by simp)).comp p (timeLift_smooth S p)
  have hc := (contMDiff_snd_tangentBundle_modelSpace ℝ R₁ (n := ∞)).contMDiffAt.comp p ht
  apply hc.congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (h.of_le (by simp))] with q hq
  exact (time_rate (p := q) hq).2

theorem integral_rate {J : ℝ → S → ℝ}
    (h : ∀ x, ContMDiffAt (productModel S) R₁ ∞ (Function.uncurry J) (0,x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => A.integrate P (J r))
      (A.integrate P (rate J t)) t := by
  let U := fun p : ℝ × S => ContMDiffAt (productModel S) R₁ 1 (Function.uncurry J) p ∧
    ContMDiffAt (productModel S) R₁ 1 (Function.uncurry (rate J)) p
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, U (t,x) := by
    apply uniform_slice (P := U)
    intro x
    exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((h x).of_le (by simp))).and
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
        ((rate_smooth (h x)).of_le (by simp)))
  filter_upwards [eventually_eventually_nhds.mpr hu] with t ht
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, U (s+t,x) :=
    (show Tendsto (fun s : ℝ => s+t) (𝓝 0) (𝓝 t) by
      simpa [ContinuousAt] using (continuousAt_id (x := (0 : ℝ))).add_const t).eventually ht
  obtain ⟨K,hc,h0,hk⟩ := exists_compact_subset (isOpen_interior)
    (mem_interior_iff_mem_nhds.mpr hs)
  have hh (s) (hs : s ∈ K) (x : S) : U (s+t,x) := interior_subset (hk hs) x
  have hd : HasDerivAt (fun s => A.integrate P (J (s+t)))
      (A.integrate P (rate J (0+t))) 0 := by
    apply differentiate_integral A P (fun s => J (s+t)) (fun s => rate J (s+t))
      hc (mem_interior_iff_mem_nhds.mp h0)
    · intro s hS
      exact continuous_iff_continuousAt.mpr fun x =>
        (hh s hS x).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    · intro p hp
      exact ((hh p.1 hp.1 p.2).2.continuousAt.comp (f := fun p : ℝ × S => (p.1+t,p.2))
        ((continuousAt_fst.add_const t).prodMk continuousAt_snd)).continuousWithinAt
    · intro x s hS
      exact HasDerivAt.comp_add_const s t
        (time_rate (p := (s+t,x)) (hh s hS x).1).1.hasDerivAt
  rw [zero_add] at hd
  have he := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hd :
    HasDerivAt (fun s => A.integrate P (J (s+t))) (A.integrate P (rate J t)) (t-t))
  simpa only [sub_add_cancel] using he

theorem area_second (V : Variation A) :
    HasDerivAt (deriv (fun t => mapArea g P (V.map t)))
      (A.integrate P (rate (densityRate A V) 0)) 0 := by
  let J := fun t => relativeDensity A (V.map t)
  have h : ∀ x, ContMDiffAt (productModel S) R₁ ∞ (Function.uncurry J) (0,x) :=
    density_smooth A V
  apply (integral_rate A P (J := rate J) (fun x => rate_smooth (h x))).self_of_nhds.congr_of_eventuallyEq
  simp_rw [mapArea_integrate A P]
  exact (integral_rate A P h).mono fun t ht => ht.deriv

section Matrix
open scoped Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem matrix_rate {G : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ}
    (h : ∀ i j, HasDerivAt (fun t => G t i j) (B i j) 0) :
    HasDerivAt G B 0 := by
  let L : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hd : HasDerivAt (fun t i j => G t i j) (fun i j => B i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

theorem inverse_rate {G : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ}
    (h : HasDerivAt G B 0) (hp : 0 < (G 0).det) :
    HasDerivAt (fun t => (G t)⁻¹) (-((G 0)⁻¹ * B * (G 0)⁻¹)) 0 := by
  have hu := (G 0).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp.ne')
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  simp only [IsUnit.unit_spec, ← Ring.inverse_unit] at hi
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp_hasDerivAt 0 h

theorem sqrt_det_second (G B : ℝ → Matrix n n ℝ) (C : Matrix n n ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, HasDerivAt (fun r => G r i j) (B t i j) t)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0)
    (hp : 0 < (G 0).det) :
    HasDerivAt (deriv (fun t => Real.sqrt (G t).det))
      (((C * (G 0)⁻¹ - B 0 * ((G 0)⁻¹ * B 0 * (G 0)⁻¹)).trace / 2 +
        ((B 0 * (G 0)⁻¹).trace / 2)^2) * Real.sqrt (G 0).det) 0 := by
  have hg := matrix_rate h.self_of_nhds
  have hm := (matrix_rate hB).mul (inverse_rate hg hp)
  let L : Matrix n n ℝ →L[ℝ] ℝ :=
    (show Matrix n n ℝ →ₗ[ℝ] ℝ from Matrix.traceLinearMap _ _ _).toContinuousLinearMap
  have hd := ((L.hasFDerivAt.comp_hasDerivAt 0 hm).div_const 2).mul
    (sqrt_det_derivative G (B 0) h.self_of_nhds hp)
  have he : deriv (fun t => Real.sqrt (G t).det) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (B t * (G t)⁻¹).trace / 2 * Real.sqrt (G t).det := by
    filter_upwards [h, (continuous_id.matrix_det.continuousAt.comp hg.continuousAt).eventually (Ioi_mem_nhds hp)] with t ht ht'
    have hs := sqrt_det_derivative (fun s => G (s+t)) (B t)
      (fun i j => HasDerivAt.comp_add_const 0 t (by rw [zero_add]; exact ht i j))
      (by rw [zero_add]; exact ht')
    simp only [zero_add] at hs
    have hr := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hs :
      HasDerivAt (fun s => Real.sqrt (G (s+t)).det)
        ((B t * (G t)⁻¹).trace / 2 * Real.sqrt (G t).det) (t-t))
    simpa only [sub_add_cancel] using hr.deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [mul_neg, ← sub_eq_add_neg] at hd
  convert hd using 1
  · rfl
  change _ = (C * (G 0)⁻¹ - B 0 * ((G 0)⁻¹ * B 0 * (G 0)⁻¹)).trace / 2 *
    Real.sqrt (G 0).det + (B 0 * (G 0)⁻¹).trace / 2 *
    ((B 0 * (G 0)⁻¹).trace / 2 * Real.sqrt (G 0).det)
  ring

end Matrix

theorem area_of_divergence (V : Variation A) (f : Hypersurface.Test S)
    (X : TangentField S) (hX : VectorFieldOn S univ X)
    (hz : ∀ x ∈ S.model.boundary S, X x = 0)
    (h : ∀ x, rate (densityRate A V) 0 x =
      A.induced.g x (gradient A.induced f.val x) (gradient A.induced f.val x) -
      A.potential x * f.val x * f.val x + divergence A.induced X x) :
    HasDerivAt (deriv (fun t => mapArea g P (V.map t))) (A.smoothQ P f f) 0 := by
  let E := fun x => A.induced.g x (gradient A.induced f.val x) (gradient A.induced f.val x) -
    A.potential x * f.val x * f.val x
  have hr : Continuous (rate (densityRate A V) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hs := rate_smooth (rate_smooth (J := fun t => relativeDensity A (V.map t))
      (p := (0,x)) (density_smooth A V x))
    exact hs.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hd := divergence_continuous A X hX
  have he : Continuous E := by
    have e : E = rate (densityRate A V) 0 - divergence A.induced X := by
      funext x
      rw [Pi.sub_apply, h, add_sub_cancel_right]
    rw [e]
    exact hr.sub hd
  have ha := area_second A P V
  have eq : rate (densityRate A V) 0 = E + divergence A.induced X := funext h
  rw [eq, integrate_add A P he hd, flux_zero A (flux_div A P X hX) hz, add_zero] at ha
  exact ha


omit [CompactSpace S] in
theorem density_second (V : Variation A) (x : S)
    (B : ℝ → Matrix (Fin S.dim) (Fin S.dim) ℝ)
    (C : Matrix (Fin S.dim) (Fin S.dim) ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, HasDerivAt
      (fun r => mapGram g (V.map r) x (basis x) i j) (B t i j) t)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0) :
    let D := (gram A.induced x (basis x))⁻¹
    rate (densityRate A V) 0 x =
      (C * D - B 0 * (D * B 0 * D)).trace / 2 + ((B 0 * D).trace / 2)^2 := by
  let G := fun t => mapGram g (V.map t) x (basis x)
  have he : G 0 = gram A.induced x (basis x) := by
    simp only [G, V.initial, mapGram_initial]
  have hp := (gramPositive A.induced x (basis x)).det_pos
  have hs := sqrt_det_second G B C h hB (by rw [he]; exact hp)
  rw [he] at hs
  have hd := (hs.div_const (volumeDensity A.induced x (basis x))).deriv
  unfold volumeDensity at hd
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne'] at hd
  unfold rate densityRate relativeDensity
  simp_rw [deriv_div_const]
  rw [deriv_div_const] at hd
  exact hd

def gramSpeed (V : Variation A) (x : S) (t : ℝ) :=
  Matrix.of fun i j => deriv (fun r => mapGram g (V.map r) x (basis x) i j) t

def gramAcceleration (V : Variation A) (x : S) :=
  Matrix.of fun i j => deriv (fun r => gramSpeed A V x r i j) 0

omit [CompactSpace S] in
theorem density_second_formula (V : Variation A) (x : S) :
    let D := (gram A.induced x (basis x))⁻¹
    let B := gramSpeed A V x 0
    let C := gramAcceleration A V x
    rate (densityRate A V) 0 x =
      (C * D - B * (D * B * D)).trace / 2 + ((B * D).trace / 2)^2 := by
  let J := fun i j t (y : S) => mapGram g (V.map t) y (chartFrame x y) i j
  have hj (i j) : ContMDiffAt (productModel S) R₁ ∞
      (Function.uncurry (J i j)) (0,x) :=
    smooth_pair_at (g := g) (V.smooth x) (spatial_smooth V.map x (V.smooth x) i)
      (spatial_smooth V.map x (V.smooth x) j)
  have hb : chartFrame x x = basis x := funext fun i => extend_self x (basis x i)
  apply density_second A V x (gramSpeed A V x) (gramAcceleration A V x)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((hj i j).of_le (by simp))
    have ht : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually hn] with t h
    have e := (time_rate (p := (t,x)) h).1.hasDerivAt
    simpa only [Function.uncurry_apply_pair, J, hb, gramSpeed, Matrix.of_apply] using e
  · intro i j
    have e := (time_rate (p := (0,x)) ((rate_smooth (hj i j)).of_le (by simp))).1.hasDerivAt
    simpa only [Function.uncurry_apply_pair, J, hb, rate, gramSpeed, gramAcceleration,
      Matrix.of_apply] using e


omit [CompactSpace S] in
theorem normal_speed (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ x, V.speed x = f.val x • A.nu x) (x : S) (i j : Fin S.dim) :
    gramSpeed A V x 0 i j =
      f.val x * A.secondFundamental x (basis x i) (basis x j) +
      f.val x * A.secondFundamental x (basis x j) (basis x i) := by
  have he : ∀ y, V.speed y = mfderiv S.model N.model A.F y ((0 : TangentField S) y) +
      f.val y • A.nu y := by simpa using hv
  have hz : push A.F (0 : TangentField S) = 0 := by
    funext y
    simp [push, pushed]
  have hp (k l : Fin S.dim) : gramRate A 0 f.val x k l =
      f.val x * A.secondFundamental x (basis x k) (basis x l) := by
    unfold gramRate
    rw [hz, zero_add, alongD_smul g A.immersion.1 isOpen_univ (mem_univ x)
      f.property.1 (normal_along A), normal_eq]
    simp only [coordField, extend_self, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, A.normal, mul_zero, zero_add,
      Hypersurface.secondFundamental]
  exact (gram_derivative A V 0 f.val he x i j).deriv.trans (congrArg₂ (· + ·) (hp i j) (hp j i))

omit [CompactSpace S] in
theorem minimal_speed_trace (ha : A.minimal) (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ x, V.speed x = f.val x • A.nu x) (x : S) :
    (gramSpeed A V x 0 * (gram A.induced x (basis x))⁻¹).trace = 0 := by
  have he : (gramSpeed A V x 0 * (gram A.induced x (basis x))⁻¹).trace =
      f.val x * traceMetric A.induced x (fun u v => A.secondFundamental x v u) +
      f.val x * traceMetric A.induced x (A.secondFundamental x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, normal_speed A V f hv]
    rw [Finset.sum_comm]
    simp only [traceMetric, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      mul_comm, mul_left_comm]
  rw [he, trace_swap]
  change f.val x * A.meanCurvature x + f.val x * A.meanCurvature x = 0
  rw [ha x, mul_zero, add_zero]

theorem minimal_area (ha : A.minimal) (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ x, V.speed x = f.val x • A.nu x) :
    HasDerivAt (deriv (fun t => mapArea g P (V.map t))) (A.integrate P fun x =>
      let D := (gram A.induced x (basis x))⁻¹
      let B := gramSpeed A V x 0
      (gramAcceleration A V x * D - B * (D * B * D)).trace / 2) 0 := by
  have he (x : S) := density_second_formula A V x
  have hd := area_second A P V
  conv at hd =>
    arg 2
    arg 3
    ext x
    rw [he x]
    rw [minimal_speed_trace A ha V f hv x, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact hd

section Green
omit [CompactSpace S]

theorem trace_dual (m : RiemannianMetric S) (x : S) (a : Tangent S x → ℝ)
    (b : Cotangent S x) :
    traceMetric m x (fun u v => a u * b v) = b (sharp m x a) := by
  rw [← trace_swap]
  simp only [traceMetric, sharp, map_sum, map_smul, smul_eq_mul, mul_assoc]

theorem grad_regular (m : RiemannianMetric S) {f : S → ℝ} (hf : ScalarOn S univ f) :
    VectorFieldOn S univ (gradient m f) := by
  apply smooth_of_metric m isOpen_univ
  intro U ho hs Z hz
  apply (directional_smooth ho (hf.mono hs) hz).congr
  intro y _
  exact metricDual S m y (mfderiv S.model R₁ f y).toLinearMap (Z y)

theorem div_product (m : RiemannianMetric S) {f : S → ℝ} (hf : ScalarOn S univ f)
    {Y : TangentField S} (hy : VectorFieldOn S univ Y) (x : S) :
    divergence m (f • Y) x = m.g x (gradient m f x) (Y x) + f x * divergence m Y x := by
  have hl (u : Tangent S x) : leviCivita m (f • Y) x u =
      d f x u • Y x + f x • leviCivita m Y x u := by
    have e := nabla_leibniz m (diff_scalar_on isOpen_univ (mem_univ x) hf)
      (diff_extend u) (diff_of_smooth isOpen_univ (mem_univ x) hy)
    simpa only [nabla, act, extend_self] using e
  rw [m.symm x (gradient m f x)]
  unfold Geometry.gradient
  rw [← trace_dual]
  simp only [divergence, traceMetric, hl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem shape_regular : bilinearOn univ (shapeField A) := by
  intro U ho hs X Y hx hy x h
  have H := (along_metric g A.immersion.1 ho h
    (alongD_smooth g A.immersion.1 ho hx ((normal_along A).mono hs))
    (along_push A.immersion.1 ho hy) X).1
  unfold alongPair at H
  simp_rw [normal_eq] at H
  exact H.contMDiffWithinAt

theorem squared_regular : ScalarOn S univ A.squaredNorm := by
  let B : BilinearField S := fun y =>
    (LinearMap.dualMap (raiseEnd A.induced (shapeField A) y)).comp (shapeField A y)
  have hB : bilinearOn univ B := by
    intro U ho hs X Y hx hy
    have hb : bilinearOn U (shapeField A) :=
      fun W hw h => shape_regular A W hw (h.trans hs)
    exact shape_regular A U ho hs X _ hx (raise_smooth A.induced _ ho hb hy)
  apply (contraction_smooth A.induced B isOpen_univ hB).congr
  intro x _
  unfold Hypersurface.squaredNorm contraction
  congr 1
  funext u v
  simp_rw [mul_comm (A.secondFundamental x u _) _]
  rw [← trace_swap]
  exact trace_dual A.induced x (shapeField A x v) (shapeField A x u)

theorem ricci_regular : ScalarOn S univ (fun x => ricci g (A.F x) (A.nu x) (A.nu x)) := by
  intro x _
  let a := A.F x
  let c := coeff A.F A.nu a
  let R := ricciForm g
  have hp := (isOpen_univ.inter (patch_open A.immersion.1 a)).mem_nhds
    (show x ∈ univ ∩ patch A.F a from ⟨mem_univ _,patch_self _ _⟩)
  have hc (i) : ContMDiffAt S.model R₁ ∞ (c i) x :=
    (normal_along A a i).contMDiffAt hp
  have hr (i j) : ContMDiffAt S.model R₁ ∞ (fun y =>
      R (A.F y) (coordField a i (A.F y)) (coordField a j (A.F y))) x := by
    have h := ricciForm_smooth (U := univ) g _ (isOpen_extChartAt_source a) (subset_univ _)
      (coordField a i) (coordField a j) (extend_smooth a _) (extend_smooth a _)
    exact (h.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds
      (mem_extChartAt_source a))).comp x (A.immersion.1 x)
  have e := ContMDiffAt.sum (t := Finset.univ) fun i _ => ContMDiffAt.sum (t := Finset.univ) fun j _ =>
    (hc i).mul ((hc j).mul (hr i j))
  apply ContMDiffAt.contMDiffWithinAt
  apply e.congr_of_eventuallyEq
  filter_upwards [hp] with y hy
  change R (A.F y) (A.nu y) (A.nu y) = _
  rw [along_expansion hy.2 A.nu]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, c, pull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_left_comm _ _ _

theorem potential_regular : ScalarOn S univ A.potential :=
  (squared_regular A).add (ricci_regular A)

end Green

theorem polarization : Specs.IndexGeometry.GEO12.C0402.polarization := by
  intro S N _ g A P _ f k
  let Y := gradient A.induced k.val
  let X : TangentField S := f.val • Y
  have hy : VectorFieldOn S univ Y := grad_regular A.induced k.property.1
  have hx : VectorFieldOn S univ X := f.property.1.smul_section hy
  have hz : ∀ x ∈ S.model.boundary S, X x = 0 := by
    intro x h
    simp [X, f.property.2 x h]
  have hf := continuousOn_univ.mp f.property.1.continuousOn
  have hk := continuousOn_univ.mp k.property.1.continuousOn
  have hp := continuousOn_univ.mp (potential_regular A).continuousOn
  let L := fun x => -f.val x * A.jacobi k.val x
  have hl : Continuous L := hf.neg.mul ((divergence_continuous A Y hy).add (hp.mul hk))
  have he : A.smoothQ P f k = A.integrate P (L + divergence A.induced X) := by
    unfold Hypersurface.smoothQ
    congr 1
    funext x
    rw [Pi.add_apply, div_product A.induced f.property.1 hy]
    unfold L Hypersurface.jacobi laplacian Y
    ring
  rw [he, integrate_add A P hl (divergence_continuous A X hx),
    flux_zero A (flux_div A P X hx) hz, add_zero]

section SecondForm
omit [CompactSpace S]

theorem h_symm (x : S) (u v : Tangent S x) :
    A.secondFundamental x u v = A.secondFundamental x v u := by
  have hi : Isometric g A.induced A.F :=
    ⟨A.immersion,fun y a b => (A.pullback y a b).symm⟩
  have ho := isOpen_extChartAt_source (I := S.model) x
  have hx := mem_extChartAt_source (I := S.model) x
  have he (a b : Tangent S x) : -A.secondFundamental x a b = alongPair g A.nu
      (secondForm g A.induced A.F (extend x a) (extend x b)) x := by
    have h := second_shape g A.induced hi ho hx (extend_smooth x a) (extend_smooth x b)
      ((normal_along A).mono (subset_univ _)) (fun y _ => A.normal y)
    simpa only [shape, map_neg, LinearMap.neg_apply, tangent_pair, normal_eq,
      extend_self, Hypersurface.secondFundamental] using h
  apply neg_injective
  rw [he, he]
  exact congrArg (g.g (A.F x) (A.nu x)) (second_symm g A.induced A.immersion.1 ho hx
    (extend_smooth x u) (extend_smooth x v))

theorem unit_derivative (x : S) (u : Tangent S x) :
    g.g (A.F x) (A.nu x) (A.normalDerivative x u) = 0 := by
  have h := (along_metric g A.immersion.1 isOpen_univ (mem_univ x)
    (normal_along A) (normal_along A) (extend x u)).2
  have he : alongPair g A.nu A.nu = fun _ => 1 := funext A.unit
  rw [he, act, d, mfderiv_const] at h
  simp only [alongPair, normal_eq, extend_self] at h
  rw [g.symm _ (A.normalDerivative x u)] at h
  change (0 : ℝ) = _ at h
  linarith


theorem quadratic_trace (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ y, V.speed y = f.val y • A.nu y) (x : S) :
    let B := gramSpeed A V x 0
    let D := (gram A.induced x (basis x))⁻¹
    (B * (D * B * D)).trace = 4 * f.val x ^ 2 * A.squaredNorm x := by
  dsimp only
  rw [← Matrix.mul_assoc]
  unfold Hypersurface.squaredNorm
  rw [← trace_swap A.induced]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, traceMetric,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [normal_speed A V f hv]
  rw [h_symm A x (basis x k) (basis x j), h_symm A x (basis x l) (basis x i)]
  ring

theorem derivative_tangent (x : S) (u : Tangent S x) :
    mfderiv S.model N.model A.F x (raiseEnd A.induced (shapeField A) x u) =
      A.normalDerivative x u := by
  obtain ⟨v,c,h⟩ := span_velocity A x (A.normalDerivative x u)
  have hc := congrArg (g.g (A.F x) (A.nu x)) h
  simp only [map_add, map_smul, A.normal, A.unit, smul_eq_mul, mul_one, zero_add,
    unit_derivative] at hc
  rw [hc, zero_smul, add_zero] at h
  have he : raiseEnd A.induced (shapeField A) x u = v := by
    apply metric_ext A.induced x
    intro i
    rw [A.induced.symm x _ (raiseEnd _ _ _ _), A.induced.symm x _ v,
      raise_pair, A.pullback, h]
    rfl
  rw [he,h]

theorem derivative_pair (x : S) (u v : Tangent S x) :
    g.g (A.F x) (A.normalDerivative x u) (A.normalDerivative x v) =
    traceMetric A.induced x (fun w z =>
      A.secondFundamental x u w * A.secondFundamental x v z) := by
  rw [← derivative_tangent A x u, ← derivative_tangent A x v, ← A.pullback,
    A.induced.symm, raise_pair]
  exact (trace_dual A.induced x (shapeField A x u) (shapeField A x v)).symm


theorem metric_trace (m : RiemannianMetric S) (x : S)
    (T : Tangent S x →ₗ[ℝ] Tangent S x) :
    traceMetric m x (fun u v => m.g x (T u) v) = LinearMap.trace ℝ _ T := by
  rw [trace_chart m (mem_extChartAt_source x), LinearMap.trace_eq_matrix_trace ℝ (basis x)]
  simp only [coordField, extend_self, coframe_center, Module.Basis.coord_apply,
    Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]

theorem ricci_tangent_trace (x : S) :
    traceMetric A.induced x (fun u v => rm g (A.F x)
      (mfderiv S.model N.model A.F x u) (A.nu x) (A.nu x)
      (mfderiv S.model N.model A.F x v)) =
    ricci g (A.F x) (A.nu x) (A.nu x) := by
  let p := A.F x
  let n := A.nu x
  let L := (mfderiv S.model N.model A.F x).toLinearMap
  let B := curvatureSlice g (extend p n) (extend p n) p
  have hb (u v : Tangent N p) : B u v = rm g p u n n v := by
    simp only [B, curvatureSlice, LinearMap.coe_mk, AddHom.coe_mk, extend_self]
    rfl
  let C := L.dualMap.comp B
  let T : Tangent N p →ₗ[ℝ] Tangent S x := {
    toFun := fun u => sharp A.induced x (C u)
    map_add' := by
      intro a b
      apply metric_ext A.induced x
      intro i
      rw [map_add (A.induced.g x _), metricDual S, metricDual S, metricDual S,
        map_add, LinearMap.add_apply]
    map_smul' := by
      intro c a
      apply metric_ext A.induced x
      intro i
      rw [map_smul (A.induced.g x _), metricDual S, metricDual S, map_smul]
      rfl }
  have ht (u : Tangent N p) (v : Tangent S x) :
      A.induced.g x (T u) v = B u (L v) := by
    rw [A.induced.symm]
    exact metricDual S A.induced x (C u) v
  have ha (u v : Tangent N p) : g.g p (L (T u)) v = B u v := by
    obtain ⟨w,c,h⟩ := span_velocity A x v
    have hn : B u n = 0 := by
      rw [hb]
      linarith only [lastSkew g u n n n]
    have h0 : g.g p (L (T u)) n = 0 := (g.symm p _ _).trans (A.normal x _)
    change L w + c • n = v at h
    rw [← h, map_add, map_smul, h0, map_add, map_smul, hn]
    exact congrArg (· + c • (0 : ℝ)) ((A.pullback x (T u) w).symm.trans (ht u w))
  have e := LinearMap.trace_comp_comm' L T
  rw [← metric_trace A.induced x, ← metric_trace g p] at e
  simp only [LinearMap.comp_apply, ht, ha, hb] at e
  exact e


def speedPair (V : Variation A) (x : S) (u v : Tangent S x) :=
  g.g (A.F x) (alongD A.F g (extend x u) V.speed x) (alongD A.F g (extend x v) V.speed x)

theorem speed_trace (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ y, V.speed y = f.val y • A.nu y) (x : S) :
    traceMetric A.induced x (speedPair A V x) =
    A.induced.g x (gradient A.induced f.val x) (gradient A.induced f.val x) +
      f.val x ^ 2 * A.squaredNorm x := by
  have he : V.speed = f.val • A.nu := funext hv
  have hp (u v : Tangent S x) : speedPair A V x u v =
      d f.val x u * d f.val x v + f.val x ^ 2 * traceMetric A.induced x (fun w z =>
        A.secondFundamental x u w * A.secondFundamental x v z) := by
    have hn : g.g (A.F x) (A.normalDerivative x u) (A.nu x) = 0 :=
      (g.symm _ _ _).trans (unit_derivative A x u)
    simp only [speedPair, he, alongD_smul g A.immersion.1 isOpen_univ (mem_univ x)
      f.property.1 (normal_along A), normal_eq, act, extend_self, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, A.unit, unit_derivative,
      hn, derivative_pair]
    ring
  have hg : A.induced.g x (gradient A.induced f.val x) (gradient A.induced f.val x) =
      traceMetric A.induced x (fun u v => d f.val x u * d f.val x v) :=
    (metricDual S A.induced x (mfderiv S.model R₁ f.val x).toLinearMap
      (gradient A.induced f.val x)).trans
        (trace_dual A.induced x (d f.val x) (mfderiv S.model R₁ f.val x).toLinearMap).symm
  rw [hg]
  simp only [Hypersurface.squaredNorm, traceMetric, hp, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

def curvaturePair (V : Variation A) (x : S) (u v : Tangent S x) :=
  rm g (A.F x) (V.speed x) (mfderiv S.model N.model A.F x u)
    (V.speed x) (mfderiv S.model N.model A.F x v)

theorem curvature_trace (V : Variation A) (f : Hypersurface.Test S)
    (hv : ∀ y, V.speed y = f.val y • A.nu y) (x : S) :
    traceMetric A.induced x (curvaturePair A V x) =
      -(f.val x ^ 2) * ricci g (A.F x) (A.nu x) (A.nu x) := by
  rw [← ricci_tangent_trace A x]
  simp only [traceMetric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold curvaturePair
  rw [hv, rm_smul, pair_of_last_skew g (lastSkew g), rm_smul,
    pair_of_last_skew g (lastSkew g), firstSkew N g (A.F x) (A.nu x)]
  ring

def accelerationPair (Y : TensorCalculus.Along A.F) (x : S) (u v : Tangent S x) :=
  g.g (A.F x) (alongD A.F g (extend x u) Y x) (mfderiv S.model N.model A.F x v)

def secondPair (V : Variation A) (Y : TensorCalculus.Along A.F) (x : S) (u v : Tangent S x) :=
  speedPair A V x u v + curvaturePair A V x u v + accelerationPair A Y x u v

theorem acceleration_trace (ha : A.minimal) (Y : TensorCalculus.Along A.F) (hy : AlongOn A.F univ Y)
    (x : S) :
    traceMetric A.induced x (accelerationPair A Y x) =
      divergence A.induced (fun y => tangentPart g A.induced A.F y (Y y)) x := by
  let X := fun y => tangentPart g A.induced A.F y (Y y)
  let a := alongPair g A.nu Y
  have hx : VectorFieldOn S univ X := tangent_smooth g A.induced A.immersion.1 isOpen_univ hy
  have hs : ScalarOn S univ a := fun y _ =>
    (along_metric g A.immersion.1 isOpen_univ (mem_univ y) (normal_along A) hy X).1.contMDiffWithinAt
  have he : Y = push A.F X + a • A.nu := by
    funext y
    obtain ⟨u,c,hu⟩ := span_velocity A y (Y y)
    have hc : a y = c := by
      unfold a alongPair
      rw [← hu]
      simp [A.normal,A.unit]
    have ht : X y = u := by
      apply metric_ext A.induced y
      intro i
      rw [A.induced.symm y _ (X y), A.induced.symm y _ u]
      unfold X
      rw [tangent_pair, ← hu, A.pullback]
      simp [A.normal]
    change Y y = mfderiv S.model N.model A.F y (X y) + a y • A.nu y
    rw [hc,ht,hu]
  have h := variation_trace A X a hx hs x
  rw [ha x, mul_zero, add_zero, ← he] at h
  exact h

theorem symmetric_trace (x : S) (B : Tangent S x → Tangent S x → ℝ)
    (C : Matrix (Fin S.dim) (Fin S.dim) ℝ)
    (h : ∀ i j, C i j = B (basis x i) (basis x j) + B (basis x j) (basis x i)) :
    (C * (gram A.induced x (basis x))⁻¹).trace =
      2 * traceMetric A.induced x B := by
  rw [two_mul]
  conv_rhs => lhs; rw [← trace_swap]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h]
  rw [Finset.sum_comm]
  simp only [traceMetric, mul_add, Finset.sum_add_distrib, mul_comm]

end SecondForm

theorem area_of_acceleration (ha : A.minimal) (f : Hypersurface.Test S)
    (V : Variation A) (hv : ∀ x, V.speed x = f.val x • A.nu x)
    (Y : TensorCalculus.Along A.F) (hy : AlongOn A.F univ Y)
    (hz : ∀ x ∈ S.model.boundary S, Y x = 0)
    (hc : ∀ x i j, gramAcceleration A V x i j =
      secondPair A V Y x (basis x i) (basis x j) +
      secondPair A V Y x (basis x j) (basis x i)) :
    HasDerivAt (deriv (fun t => mapArea g P (V.map t))) (A.smoothQ P f f) 0 := by
  let X := fun y => tangentPart g A.induced A.F y (Y y)
  have hx : VectorFieldOn S univ X := tangent_smooth g A.induced A.immersion.1 isOpen_univ hy
  apply area_of_divergence A P V f X hx
  · intro x h
    apply metric_ext A.induced x
    intro i
    rw [A.induced.symm x _ (X x)]
    unfold X
    rw [tangent_pair, hz x h]
    simp
  intro x
  have ht : traceMetric A.induced x (secondPair A V Y x) =
      traceMetric A.induced x (speedPair A V x) +
      traceMetric A.induced x (curvaturePair A V x) +
      traceMetric A.induced x (accelerationPair A Y x) := by
    simp only [traceMetric, secondPair, mul_add, Finset.sum_add_distrib]
  rw [density_second_formula]
  rw [Matrix.trace_sub, minimal_speed_trace A ha V f hv x, quadratic_trace A V f hv x,
    symmetric_trace A x _ _ (hc x), ht, speed_trace A V f hv x, curvature_trace A V f hv x,
    acceleration_trace A ha Y hy x]
  unfold Hypersurface.potential X
  ring

section Acceleration
omit [CompactSpace S]

def coordinateRate (V : Variation A) (a : N) (i : Fin N.dim) :=
  rate (fun t y => ambientCoord a i (V.map t y))

def coordinateAcceleration (V : Variation A) (a : N) (i : Fin N.dim) :=
  rate (coordinateRate A V a i) 0

theorem chart_variation_smooth (V : Variation A) (a : N) (i : Fin N.dim)
    {x : S} (hx : x ∈ patch A.F a) :
    ContMDiffAt (productModel S) R₁ ∞
      (Function.uncurry fun t y => ambientCoord a i (V.map t y)) (0,x) := by
  have hm : V.map 0 x ∈ (extChartAt N.model a).source := by rw [V.initial]; exact hx
  have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord a i) (V.map 0 x) :=
    (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
      (contMDiffAt_extChartAt' (by simpa using hm))
  exact hφ.comp (0,x) (f := Function.uncurry V.map) (V.smooth x)

theorem coordinateAcceleration_smooth (V : Variation A) (a : N) (i : Fin N.dim) :
    ScalarOn S (patch A.F a) (coordinateAcceleration A V a i) := by
  intro x hx
  have h := rate_smooth (rate_smooth (chart_variation_smooth A V a i hx))
  exact (h.comp x (show ContMDiffAt S.model (productModel S) ∞ (fun y => (0,y)) x from
    contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

theorem coordinateRate_deriv (V : Variation A) (a : N) (i : Fin N.dim)
    {x : S} (hx : x ∈ patch A.F a) :
    HasDerivAt (fun t => coordinateRate A V a i t x)
      (coordinateAcceleration A V a i x) 0 :=
  (time_rate (p := (0,x))
    ((rate_smooth (chart_variation_smooth A V a i hx)).of_le (by simp))).1.hasDerivAt

def acceleration (V : Variation A) : TensorCalculus.Along A.F := fun x =>
  ∑ i, (coordinateAcceleration A V (A.F x) i x • basis (A.F x) i +
    coeff A.F V.speed (A.F x) i x •
      leviCivita g (coordField (A.F x) i) (A.F x) (V.speed x))

theorem acceleration_zero (V : Variation A) (hv : V.Fixed)
    (x : S) (hx : x ∈ S.model.boundary S) : acceleration A V x = 0 := by
  have he (i : Fin N.dim) : coordinateAcceleration A V (A.F x) i x = 0 := by
    have h : (fun t => ambientCoord (A.F x) i (V.map t x)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => ambientCoord (A.F x) i (A.F x) := by
      filter_upwards [hv] with t ht
      rw [ht x hx]
    exact (coordinateRate_deriv A V (A.F x) i (patch_self _ _)).unique
      ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [eventually_eventually_nhds.mpr h] with t ht
        have hh : (fun s => ambientCoord (A.F x) i (V.map s x)) =ᶠ[𝓝 t] fun _ => ambientCoord (A.F x) i (A.F x) := ht
        exact hh.deriv_eq.trans (deriv_const _ _)))
  simp [acceleration, he, coeff, speed_zero A V hv x hx]


theorem coordinateRate_initial (V : Variation A) (a : N) (i : Fin N.dim)
    {x : S} (hx : x ∈ patch A.F a) :
    coordinateRate A V a i 0 x = coeff A.F V.speed a i x := by
  have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord a i) (A.F x) :=
    (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
      (contMDiffAt_extChartAt' (by simpa [patch] using hx))
  exact (velocity_chain A V (hφ.mdifferentiableAt (by simp))).deriv.trans
    (coord_d (a := a) hx i _)

theorem coordinateRate_change (V : Variation A) (a b : N) (i : Fin N.dim)
    {x : S} (hx : x ∈ patch A.F a) (hb : x ∈ patch A.F b) :
    (fun t => coordinateRate A V a i t x) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j, coordinateRate A V b j t x *
        coframe a i (V.map t x) (coordField b j (V.map t x)) := by
  let γ := fun t => V.map t x
  have hs : ContMDiffAt R₁ N.model ∞ γ 0 :=
    (V.smooth x).comp (0 : ℝ) (show ContMDiffAt R₁ (productModel S) ∞
      (fun t => (t,x)) 0 from contMDiffAt_id.prodMk contMDiffAt_const)
  have hp (c : N) (hc : x ∈ patch A.F c) :
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (extChartAt N.model c).source :=
    hs.continuousAt.eventually ((isOpen_extChartAt_source c).mem_nhds
      (show γ 0 ∈ _ by simp only [γ,V.initial]; exact hc))
  filter_upwards [hp a hx,hp b hb,(contMDiffAt_iff_contMDiffAt_nhds
    (n := 1) (by simp)).mp (hs.of_le (by simp))] with t ha hb' ht
  let w := mfderiv R₁ N.model γ t (1 : ℝ)
  have he (c : N) (hc : γ t ∈ (extChartAt N.model c).source) (k : Fin N.dim) :
      coordinateRate A V c k t x = coframe c k (γ t) w := by
    have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord c k) (γ t) :=
      (ContinuousLinearMap.proj k : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
        (contMDiffAt_extChartAt' (by simpa using hc))
    have e := mfderiv_comp_apply t (hφ.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt one_ne_zero) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at e
    exact e.trans (coord_d hc k w)
  rw [he a ha i]
  simp_rw [he b hb']
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg (coframe a i (γ t)) (coframe_span hb' w)).symm

theorem acceleration_coeff (V : Variation A) (a : N) (i : Fin N.dim)
    {x : S} (hx : x ∈ patch A.F a) :
    coeff A.F (acceleration A V) a i x =
      coordinateAcceleration A V a i x -
        covectorD g (extend (A.F x) (V.speed x)) (coframe a i) (A.F x) (V.speed x) := by
  let b := A.F x
  let w := V.speed x
  let U := (extChartAt N.model a).source ∩ (extChartAt N.model b).source
  have ho : IsOpen U := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source b)
  have hu : b ∈ U := ⟨hx, mem_extChartAt_source b⟩
  let c := fun j (p : N) => coframe a i p (coordField b j p)
  have hZ (j) : VectorFieldOn N U (coordField b j) :=
    (extend_smooth b (basis b j)).mono inter_subset_right
  have hc (j) : ScalarOn N U (c j) :=
    coframe_smooth i U ho inter_subset_left _ (hZ j)
  have hr := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (coordinateRate_deriv A V b j (patch_self _ x)).mul
      (velocity_chain A V (x := x) (φ := c j) (diff_scalar_on ho hu (hc j)))
  have hd := (coordinateRate_deriv A V a i hx).unique
    (hr.congr_of_eventuallyEq (coordinateRate_change A V a b i hx (patch_self _ x)))
  let D := covectorD g (extend b w) (coframe a i) b
  have he (j) : d (c j) b w = D (basis b j) +
      coframe a i b (leviCivita g (coordField b j) b w) := by
    have hα : CovectorFieldOn N U (coframe a i) :=
      fun W hw hs => coframe_smooth i W hw (hs.trans inter_subset_left)
    have h := covectorD_eval g ho hu hα ((extend_smooth b w).mono inter_subset_right) (hZ j)
    unfold dualD nabla at h
    rw [extend_self, show coordField b j b = basis b j from extend_self _ _] at h
    dsimp only at h
    rw [extend_self] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hw : D w = ∑ j, coeff A.F V.speed b j x * D (basis b j) := by
    simpa only [map_sum, map_smul, smul_eq_mul, coordField, extend_self, coeff, w, b] using
      (congrArg D (coframe_span (mem_extChartAt_source b) w)).symm
  rw [eq_sub_iff_add_eq, hd, hw]
  simp only [coeff, acceleration, map_sum, map_add, map_smul, smul_eq_mul,
    coordinateRate_initial A V b _ (patch_self _ x), V.initial]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have ec : c j b = coframe a i b (basis b j) := by simp only [c,coordField,extend_self]
  rw [he,ec]
  unfold b w
  ring

theorem acceleration_smooth (V : Variation A) : AlongOn A.F univ (acceleration A V) := by
  intro a i
  let U := (extChartAt N.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  let Z := raised g (coframe a i)
  have hz : VectorFieldOn N U Z := raised_smooth g ho (coframe_smooth i)
  let c := coeff A.F V.speed a
  let q := fun j k (p : N) => g.g p (nabla g (coordField a j) Z p) (coordField a k p)
  have hq (j k) : ScalarOn N U (q j k) :=
    g.smooth U ho _ _ (nabla_smooth g ho (extend_smooth a _) hz) (extend_smooth a _)
  have hp (j k) : ScalarOn S (univ ∩ patch A.F a)
      (fun x => c j x * (c k x * q j k (A.F x))) :=
    (speed_along A V a j).mul ((speed_along A V a k).mul
      ((hq j k).comp A.immersion.1.contMDiffOn (fun _ h => h.2)))
  have hs : ScalarOn S (univ ∩ patch A.F a) (fun y =>
      ∑ j, ∑ k, c j y * (c k y * q j k (A.F y))) := by
    intro x hx
    have hm := (isOpen_univ.inter (patch_open A.immersion.1 a)).mem_nhds hx
    exact (ContMDiffAt.sum (t := Finset.univ) fun j _ =>
      ContMDiffAt.sum (t := Finset.univ) fun k _ => (hp j k).contMDiffAt hm).contMDiffWithinAt
  apply (((coordinateAcceleration_smooth A V a i).mono inter_subset_right).sub hs).congr
  intro x hx
  rw [acceleration_coeff A V a i hx.2]
  apply congrArg (coordinateAcceleration A V a i x - ·)
  let L := leviLinear g (diff_of_smooth ho hx.2 hz)
  change g.g (A.F x) (L (extend (A.F x) (V.speed x) (A.F x))) (V.speed x) = _
  rw [extend_self, along_expansion hx.2 V.speed]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, c, pull, pulled]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _


theorem acceleration_expansion (V : Variation A) {a : N} {x : S} (hx : x ∈ patch A.F a) :
    acceleration A V x =
      ∑ j, (coordinateAcceleration A V a j x • coordField a j (A.F x) +
        coeff A.F V.speed a j x • leviCivita g (coordField a j) (A.F x) (V.speed x)) := by
  let p := A.F x
  let w := V.speed x
  have hp : p ∈ (extChartAt N.model a).source := hx
  suffices ∀ i, coeff A.F (acceleration A V) a i x =
      coframe a i (A.F x) (∑ j, (coordinateAcceleration A V a j x • coordField a j (A.F x) +
        coeff A.F V.speed a j x • leviCivita g (coordField a j) (A.F x) (V.speed x))) by
    rw [← coframe_span hp (acceleration A V x), ← coframe_span hp (∑ j,
      (coordinateAcceleration A V a j x • coordField a j (A.F x) +
        coeff A.F V.speed a j x • leviCivita g (coordField a j) (A.F x) (V.speed x)))]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • coordField a i p) (this i)
  intro i
  let D := covectorD g (extend p w) (coframe a i) p
  have he (j) : D (coordField a j p) =
      -coframe a i p (leviCivita g (coordField a j) p w) := by
    let U := (extChartAt N.model a).source ∩ (extChartAt N.model p).source
    have ho : IsOpen U := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source p)
    have hu : p ∈ U := ⟨hp,mem_extChartAt_source p⟩
    have hα : CovectorFieldOn N U (coframe a i) :=
      fun W hw hs => coframe_smooth i W hw (hs.trans inter_subset_left)
    have h := covectorD_eval g ho hu hα ((extend_smooth p w).mono inter_subset_right)
      ((extend_smooth a (basis a j)).mono inter_subset_left)
    have hc : (fun y => coframe a i y (coordField a j y)) =ᶠ[𝓝 p]
        fun _ => if j = i then (1 : ℝ) else 0 :=
      eventuallyEq_of_mem (ho.mem_nhds hu) fun y hy => coframe_basis hy.1 i j
    change D (coordField a j p) = d (fun y => coframe a i y (coordField a j y)) p
      (extend p w p) - coframe a i p (leviCivita g (coordField a j) p (extend p w p)) at h
    rw [d_congr hc, extend_self, d, mfderiv_const] at h
    exact h.trans (zero_sub _)
  rw [acceleration_coeff A V a i hx]
  have hd := congrArg D (coframe_span hp w)
  simp only [map_sum, map_smul, he, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at hd
  rw [← hd, sub_neg_eq_add]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, coframe_basis (x := a) (y := A.F x) hx, mul_ite,
    mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, coeff, w, p]
end Acceleration
section MetricVariation
omit [CompactSpace S]

/-- Mixed partials at an arbitrary time, using only two derivatives in the product.
This is needed in a neighborhood where infinite differentiability at a point
would be too strong. -/
theorem mixed_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {t : ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hi : x ∈ closure (interior s)) (F : ℝ × E → ℝ)
    (hf : ContDiffWithinAt ℝ 2 F (univ ×ˢ s) (t,x)) (v : E) :
    HasDerivAt (fun r => fderivWithin ℝ (fun y => F (r,y)) s x v)
      (fderivWithin ℝ (fun y => deriv (fun r => F (r,y)) t) s x v) t := by
  let U := (univ : Set ℝ) ×ˢ s
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hs
  have hp : (t,x) ∈ U := ⟨mem_univ _,hx⟩
  let D := fderivWithin ℝ F U
  have hd (w : ℝ × E) : HasFDerivWithinAt (fun q => D q w)
      ((fderivWithin ℝ D U (t,x)).flip w) U (t,x) := by
    have h : DifferentiableWithinAt ℝ D U (t,x) :=
      (hf.fderivWithin_right (m := 1) hU (by decide) hp).differentiableWithinAt one_ne_zero
    simpa using h.hasFDerivWithinAt.clm_apply (hasFDerivAt_const w (t,x)).hasFDerivWithinAt
  have he : ∀ᶠ q in 𝓝[U] (t,x), DifferentiableWithinAt ℝ F U q := by
    have h := hf.eventually (by simp)
    rw [insert_eq_of_mem hp] at h
    exact h.mono fun _ e => e.differentiableWithinAt (by decide)
  have hr (y : E) : HasDerivAt (fun r : ℝ => (r,y)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hy (r : ℝ) : HasFDerivWithinAt (fun y => (r,y)) (ContinuousLinearMap.inr ℝ ℝ E) s x :=
    ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
  have htime (y : E) (h : y ∈ s) : ∀ᶠ r : ℝ in 𝓝 t, (r,y) ∈ U :=
    Eventually.of_forall fun _ => ⟨mem_univ _,h⟩
  have h₁ : (fun y => deriv (fun r => F (r,y)) t) =ᶠ[𝓝[s] x] fun y => D (t,y) (1,0) := by
    have h := (hy t).continuousWithinAt.tendsto_nhdsWithin (t := U) (fun _ h => ⟨mem_univ _,h⟩)
    filter_upwards [h.eventually he,self_mem_nhdsWithin] with y hF hm
    exact (hF.hasFDerivWithinAt.comp_hasDerivAt t (hr y) (htime y hm)).deriv
  have h₂ : (fun r => fderivWithin ℝ (fun y => F (r,y)) s x v) =ᶠ[𝓝 t]
      fun r => D (r,x) (0,v) := by
    have h := tendsto_nhdsWithin_iff.mpr ⟨(hr x).continuousAt,htime x hx⟩
    filter_upwards [h.eventually he] with r hF
    exact DFunLike.congr_fun ((hF.hasFDerivWithinAt.comp x (hy r)
      (fun _ hm => ⟨mem_univ _,hm⟩)).fderivWithin (hs x hx)) v
  erw [h₁.fderivWithin_eq_of_mem hx, ((hd (1,0)).comp x (hy t)
    (fun _ h => ⟨mem_univ _,h⟩)).fderivWithin (hs x hx)]
  have sym := hf.isSymmSndFDerivWithinAt (by simp) hU
    (by simpa [U,interior_prod_eq,closure_prod_eq] using hi) hp
  apply HasDerivAt.congr_of_eventuallyEq _ h₂
  convert (hd (0,v)).comp_hasDerivAt t (hr x) (htime x hx) using 1
  · rfl
  exact sym (0,v) (1,0)

theorem mixed_near {x : S} {J : ℝ → S → ℝ}
    (hj : ContMDiffAt (productModel S) R₁ ∞ (Function.uncurry J) (0,x))
    (v : Tangent S x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => d (J r) x v) (d (rate J t) x v) t := by
  let e := extChartAt S.model x
  let F : ℝ × Model S → ℝ := fun p => J p.1 (e.symm p.2)
  have he : e x ∈ range S.model :=
    ⟨chartAt (SmoothManifolds.ModelData.ModelSpace S.dim S.kind) x x,rfl⟩
  have ht : Tendsto (fun r : ℝ => (r,x)) (𝓝 0) (𝓝 (0,x)) :=
    continuousAt_id.prodMk continuousAt_const
  have hJ := ht.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp
    (hj.of_le (by simp)))
  have hD := ht.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    ((rate_smooth hj).of_le (by simp)))
  have hi (r : ℝ) : MDifferentiableAt S.model (productModel S) (fun y => (r,y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  filter_upwards [hJ,hD,eventually_eventually_nhds.mpr hJ] with t h h' hn
  have hf : ContDiffWithinAt ℝ 2 F (univ ×ˢ range S.model) (t,e x) := by
    have k := (contMDiffAt_iff.mp h).2
    unfold productModel at k
    rw [extChartAt_prod, ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ] at k
    exact k
  have hd : MDifferentiableAt S.model R₁ (rate J t) x :=
    (h'.mdifferentiableAt one_ne_zero).comp x (hi t)
  rw [spatial_chart hd]
  apply (mixed_at S.model.uniqueDiffOn he (S.model.range_subset_closure_interior he)
    F hf (tangentSpaceCastModel S.model x v)).congr_of_eventuallyEq
  filter_upwards [hn] with r hr
  exact spatial_chart ((hr.mdifferentiableAt (by decide)).comp x (hi r)) v


/-- Scalar value and two time derivatives at zero. Differentiability on a neighborhood
allows the first derivative product rule to be differentiated once more. -/
structure Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  init : f 0 = a
  first : HasDerivAt f b 0
  near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t
  second : HasDerivAt (deriv f) c 0

theorem Jet.congr {f k : ℝ → ℝ} {a b c : ℝ} (h : Jet f a b c) (e : k =ᶠ[𝓝 0] f) :
    Jet k a b c := by
  refine ⟨e.self_of_nhds.trans h.init,h.first.congr_of_eventuallyEq e,?_,
    h.second.congr_of_eventuallyEq e.deriv⟩
  filter_upwards [e.eventuallyEq_nhds,h.near] with t he ht
  exact ht.congr_of_eventuallyEq he

theorem Jet.mul {f k : ℝ → ℝ} {a b c r s t : ℝ} (h : Jet f a b c) (l : Jet k r s t) :
    Jet (fun u => f u * k u) (a*r) (b*r+a*s) (c*r+2*b*s+a*t) := by
  refine ⟨by rw [h.init,l.init],by simpa only [h.init,l.init] using h.first.fun_mul l.first,
    (h.near.and l.near).mono fun _ p => p.1.mul p.2,?_⟩
  have hd := (h.second.mul l.first).add (h.first.mul l.second)
  rw [h.first.deriv,l.first.deriv,h.init,l.init,show c*r+b*s+(b*s+a*t)=c*r+2*b*s+a*t by ring] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.near,l.near] with u hu hv
  exact (hu.hasDerivAt.mul hv.hasDerivAt).deriv

theorem Jet.sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a b c : ι → ℝ}
    (h : ∀ i, Jet (f i) (a i) (b i) (c i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  have hn := eventually_all.mpr fun i => (h i).near
  refine ⟨Finset.sum_congr rfl fun i _ => (h i).init,
    HasDerivAt.fun_sum fun i _ => (h i).first,?_,?_⟩
  · filter_upwards [hn] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ht i).hasDerivAt).differentiableAt
  · apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).second).congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ht i).hasDerivAt).deriv

def componentAcceleration (V : Variation A) (x : S) (u : Tangent S x) (i : Fin N.dim) :=
  d (coordinateAcceleration A V (A.F x) i) x u

/-- Twice differentiate the spatial components of the variation in a fixed ambient chart. -/
theorem component_jet (V : Variation A) (x : S) (u : Tangent S x) (i : Fin N.dim) :
    Jet (fun t => componentPath A V x u t i) (componentPath A V x u 0 i)
      (componentRate A V x u i) (componentAcceleration A V x u i) := by
  let a := A.F x
  let J := fun t y => ambientCoord a i (V.map t y)
  have hj := chart_variation_smooth A V a i (patch_self A.F x)
  have he : (fun t => componentPath A V x u t i) =ᶠ[𝓝 0] fun t => d (J t) x u := by
    have ht := (V.smooth x).continuousAt.comp (x := (0 : ℝ))
      (show ContinuousAt (fun t : ℝ => (t,x)) 0 from continuousAt_id.prodMk continuousAt_const)
    have hm : V.map 0 x ∈ (extChartAt N.model a).source := by
      rw [V.initial]; exact mem_extChartAt_source _
    filter_upwards [V.immersions,ht.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds hm)]
      with t him htm
    have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord a i) (V.map t x) :=
      (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
        (contMDiffAt_extChartAt' (by simpa using (show V.map t x ∈ (extChartAt N.model a).source from htm)))
    exact ((mfderiv_comp_apply x (hφ.mdifferentiableAt (by simp))
      (him.1.mdifferentiable (by simp) x) u).trans (coord_d (a := a) htm i _)).symm
  have hm := mixed_near hj u
  refine ⟨rfl,component_derivative A V x u i,?_,?_⟩
  · filter_upwards [hm,he.eventuallyEq_nhds] with t h ht
    exact (h.congr_of_eventuallyEq ht).differentiableAt
  · have hd := diff_scalar_on (patch_open A.immersion.1 a) (patch_self A.F x)
      (coordinateAcceleration_smooth A V a i)
    apply (mixed_spatial (rate_smooth hj) hd u).congr_of_eventuallyEq
    filter_upwards [hm,he.eventuallyEq_nhds] with t h ht
    exact (h.congr_of_eventuallyEq ht).deriv

/-- The product rule for two moving vectors in a moving frame, with both frame
derivatives included in the derivatives of the metric entries. -/
theorem pairing_second {ι W : Type} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e C D : ι → W) (B : ℝ → ι → ι → ℝ)
    (u v : ℝ → ι → ℝ) (u' v' u'' v'' : ι → ℝ)
    (h : ∀ i j, Jet (fun t => B t i j) (b (e i) (e j))
      (b (C i) (e j) + b (e i) (C j))
      (b (D i) (e j) + 2 * b (C i) (C j) + b (e i) (D j)))
    (hu : ∀ i, Jet (fun t => u t i) (u 0 i) (u' i) (u'' i))
    (hv : ∀ i, Jet (fun t => v t i) (v 0 i) (v' i) (v'' i))
    {F : ℝ → ℝ} (he : F =ᶠ[𝓝 0] fun t => ∑ i, ∑ j, u t i * v t j * B t i j) :
    deriv (deriv F) 0 =
      b (∑ i, (u'' i • e i + (2*u' i) • C i + u 0 i • D i)) (∑ j, v 0 j • e j) +
      2 * b (∑ i, (u' i • e i + u 0 i • C i)) (∑ j, (v' j • e j + v 0 j • C j)) +
      b (∑ i, u 0 i • e i) (∑ j, (v'' j • e j + (2*v' j) • C j + v 0 j • D j)) := by
  have hj := Jet.sum fun i => Jet.sum fun j => ((hu i).mul (hv j)).mul (h i j)
  rw [(hj.congr he).second.deriv]
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

section Frame
variable (V : Variation A) (x : S)

def frameRate (i : Fin N.dim) :=
  leviCivita g (coordField (A.F x) i) (A.F x) (V.speed x)

def gamma (g : RiemannianMetric N) (p : N) (k i : Fin N.dim) :=
  nabla g (coordField p k) (coordField p i)

def frameSecond (i : Fin N.dim) :=
  ∑ k, (coordinateAcceleration A V (A.F x) k x • gamma g (A.F x) k i (A.F x) +
    coeff A.F V.speed (A.F x) k x • leviCivita g (gamma g (A.F x) k i) (A.F x) (V.speed x))

theorem gamma_smooth (p : N) (k i : Fin N.dim) :
    VectorFieldOn N (extChartAt N.model p).source (gamma g p k i) :=
  nabla_smooth g (isOpen_extChartAt_source p) (extend_smooth p _) (extend_smooth p _)

theorem gamma_sum (p : N) (w : Tangent N p) (i : Fin N.dim) :
    ∑ k, coframe p k p w • gamma g p k i p = leviCivita g (coordField p i) p w := by
  let L := leviLinear g (diff_extend (basis p i))
  have h := congrArg L (coframe_span (mem_extChartAt_source p) w)
  rw [map_sum] at h
  simpa only [map_smul] using! h

theorem metric_chain {Y Z : TangentField N}
    (hy : VectorFieldOn N (extChartAt N.model (A.F x)).source Y)
    (hz : VectorFieldOn N (extChartAt N.model (A.F x)).source Z) :
    HasDerivAt (fun t => g.g (V.map t x) (Y (V.map t x)) (Z (V.map t x)))
      (g.g (A.F x) (leviCivita g Y (A.F x) (V.speed x)) (Z (A.F x)) +
       g.g (A.F x) (Y (A.F x)) (leviCivita g Z (A.F x) (V.speed x))) 0 := by
  have ho := isOpen_extChartAt_source (I := N.model) (A.F x)
  have hp := mem_extChartAt_source (I := N.model) (A.F x)
  have h := velocity_chain A V (x := x) (diff_scalar_on ho hp (g.smooth _ ho _ _ hy hz))
  have e := compatible N g _ ho _ Y Z (extend_smooth _ (V.speed x)) hy hz _ hp
  simp only [nabla, extend_self] at e
  rw [e] at h
  exact h

theorem metric_near (i j : Fin N.dim) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => metricPath A V x r i j)
      (∑ k, coordinateRate A V (A.F x) k t x *
        (g.g (V.map t x) (gamma g (A.F x) k i (V.map t x)) (coordField (A.F x) j (V.map t x)) +
         g.g (V.map t x) (coordField (A.F x) i (V.map t x)) (gamma g (A.F x) k j (V.map t x)))) t := by
  let p := A.F x
  let E := coordField p
  let γ := fun t => V.map t x
  let φ := fun y => g.g y (E i y) (E j y)
  have hs : ContMDiffAt R₁ N.model ∞ γ 0 :=
    (V.smooth x).comp (0 : ℝ) (show ContMDiffAt R₁ (productModel S) ∞
      (fun t => (t,x)) 0 from contMDiffAt_id.prodMk contMDiffAt_const)
  have ho := isOpen_extChartAt_source (I := N.model) p
  have hp : γ 0 ∈ (extChartAt N.model p).source := by
    simp only [γ,V.initial]; exact mem_extChartAt_source _
  filter_upwards [hs.continuousAt.eventually (ho.mem_nhds hp),
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hs.of_le (by simp))] with t h ht
  let w := mfderiv R₁ N.model γ t (1 : ℝ)
  have hE (k) : VectorFieldOn N (extChartAt N.model p).source (E k) := extend_smooth _ _
  have hc (k) : coordinateRate A V p k t x = coframe p k (γ t) w := by
    have hφ : ContMDiffAt N.model R₁ ∞ (ambientCoord p k) (γ t) :=
      (ContinuousLinearMap.proj k : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _
        (contMDiffAt_extChartAt' (by simpa using (show γ t ∈ (extChartAt N.model p).source from h)))
    have he := mfderiv_comp_apply t (hφ.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt one_ne_zero) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at he
    exact he.trans (coord_d h k w)
  have hφ : MDifferentiableAt N.model R₁ φ (γ t) :=
    diff_scalar_on ho h (g.smooth _ ho _ _ (hE i) (hE j))
  have hd := ht.mdifferentiableAt one_ne_zero
  have he := mfderiv_comp_apply t hφ hd (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  have hh := (mdifferentiableAt_iff_differentiableAt.mp (hφ.comp t hd)).hasDerivAt
  convert hh using 1
  · rfl
  change _ = fderiv ℝ (φ ∘ γ) t 1
  change fderiv ℝ (φ ∘ γ) t 1 = mfderiv N.model R₁ φ (γ t) w at he
  rw [he, ← coframe_span h w, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, hc]
  change _ = coframe p k (γ t) w * d φ (γ t) (E k (γ t))
  exact congrArg (_ * ·) (compatible N g _ ho _ _ _ (hE k) (hE i) (hE j) _ h).symm

theorem metric_jet (i j : Fin N.dim) :
    let b := g.g (A.F x)
    let e := basis (A.F x)
    let C := frameRate A V x
    let D := frameSecond A V x
    Jet (fun t => metricPath A V x t i j) (b (e i) (e j))
      (b (C i) (e j) + b (e i) (C j))
      (b (D i) (e j) + 2 * b (C i) (C j) + b (e i) (D j)) := by
  have hn := metric_near A V x i j
  refine ⟨?_,metricPath_derivative A V x i j,hn.mono fun _ h => h.differentiableAt,?_⟩
  · unfold metricPath
    rw [V.initial]
    simp only [coordField,extend_self]
  have hE (k) : VectorFieldOn N (extChartAt N.model (A.F x)).source (coordField (A.F x) k) :=
    extend_smooth _ _
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (coordinateRate_deriv A V (A.F x) k (patch_self _ x)).mul
      ((metric_chain A V x (gamma_smooth (g := g) _ k i) (hE j)).add
       (metric_chain A V x (hE i) (gamma_smooth (g := g) _ k j)))
  have he := hd.congr_of_eventuallyEq (f₁ := deriv (fun t => metricPath A V x t i j))
    (hn.mono fun _ h => h.deriv)
  convert he using 1
  rw [two_mul]
  have hC (k) : frameRate A V x k =
      ∑ l, coeff A.F V.speed (A.F x) l x • gamma g (A.F x) l k (A.F x) :=
    (gamma_sum _ _ _).symm
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    rw [hC i]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    rw [hC j]
  simp only [frameSecond, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.add_apply, coordinateRate_initial A V (A.F x) k (patch_self _ x),
    frameRate, coordField, extend_self, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [V.initial]
  simp only [extend_self]
  ring

end Frame

section Commutation

theorem gamma_symm (g : RiemannianMetric N) (p : N) (i j : Fin N.dim) :
    gamma g p i j =ᶠ[𝓝 p] gamma g p j i := by
  have ho := isOpen_extChartAt_source (I := N.model) p
  filter_upwards [ho.mem_nhds (mem_extChartAt_source p)] with y hy
  exact sub_eq_zero.mp ((torsionFree N g _ ho _ _ (extend_smooth p (basis p i))
    (extend_smooth p (basis p j)) _ hy).trans (bracket_extend p _ _ _ hy))

def gammaD (g : RiemannianMetric N) (p : N) (w : Tangent N p) (i j : Fin N.dim) :=
  leviCivita g (gamma g p i j) p w

theorem gammaD_symm (g : RiemannianMetric N) (p : N) (w : Tangent N p) (i j : Fin N.dim) :
    gammaD g p w i j = gammaD g p w j i := by
  simpa only [nabla,extend_self] using! nabla_congr g (extend p w) (gamma_symm g p i j)

theorem gammaD_expand (g : RiemannianMetric N) (p : N) (w : Tangent N p) (i j : Fin N.dim) :
    gammaD g p w i j = ∑ k, coframe p k p w • gammaD g p (basis p k) i j := by
  let L := leviLinear g (diff_of_smooth (isOpen_extChartAt_source p) (mem_extChartAt_source p)
    (gamma_smooth (g := g) p i j))
  have h := congrArg L (coframe_span (mem_extChartAt_source p) w)
  rw [map_sum] at h
  simpa only [map_smul, coordField, extend_self] using! h.symm

/-- In a coordinate frame the bracket vanishes. Contracting the remaining
difference of connection derivatives gives the ambient curvature. -/
theorem gammaD_commute (g : RiemannianMetric N) (p : N) (w e z : Tangent N p) (j : Fin N.dim) :
    g.g p (∑ i, coframe p i p e • gammaD g p w i j) z -
    g.g p (∑ i, coframe p i p w • gammaD g p e i j) z =
    rm g p w e (basis p j) z := by
  rw [rm_first_sum]
  simp_rw [show ∀ i, gammaD g p w i j = _ from fun i => gammaD_expand g p w i j,
    show ∀ i, gammaD g p e i j = _ from fun i => gammaD_expand g p e i j]
  simp only [Finset.smul_sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rm_second_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rm, TensorCalculus.coordinate_curvature]
  simp only [map_sub, LinearMap.sub_apply, gammaD, gamma, coordField, nabla, extend_self]
  ring

def gammaTerm (g : RiemannianMetric N) (p : N) (w e : Tangent N p) :=
  ∑ i, coframe p i p e • ∑ j, coframe p j p w • gammaD g p w j i

def spatialTerm (g : RiemannianMetric N) (p : N) (w e : Tangent N p) :=
  ∑ i, coframe p i p w • ∑ j, coframe p j p w • gammaD g p e j i

theorem gamma_difference (g : RiemannianMetric N) (p : N) (w e z : Tangent N p) :
    g.g p (gammaTerm g p w e) z - g.g p (spatialTerm g p w e) z = rm g p w e w z := by
  have h : gammaTerm g p w e = ∑ j, coframe p j p w • ∑ i,
      coframe p i p e • gammaD g p w i j := by
    simp only [gammaTerm, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [smul_comm, gammaD_symm g p w j i]
  rw [h, rm_third_sum, spatialTerm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  exact congrArg (_ * ·) (by simpa only [map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using gammaD_commute g p w e z j)

end Commutation

section Spatial
variable (V : Variation A) (x : S) (u : Tangent S x)

def movingFrame (p : N) (i : Fin N.dim) : TensorCalculus.Along A.F :=
  ∑ k, coeff A.F V.speed p k • pull A.F (gamma g p k i)

theorem moving_regular (p : N) (i : Fin N.dim) :
    AlongOn A.F (patch A.F p) (movingFrame A V p i) := by
  apply along_sum
  intro k
  exact (along_pull A.immersion.1 (isOpen_extChartAt_source p) (fun _ h => h)
    (gamma_smooth p k i)).smul ((speed_along A V p k).mono (fun _ h => ⟨mem_univ _,h⟩))

theorem moving_eq {p : N} {y : S} (hy : y ∈ patch A.F p) (i : Fin N.dim) :
    movingFrame A V p i y = leviCivita g (coordField p i) (A.F y) (V.speed y) := by
  let L := leviLinear g (diff_of_smooth (isOpen_extChartAt_source p) hy
    (extend_smooth p (basis p i)))
  have h := congrArg L (coframe_span (x := p) (y := A.F y) hy (V.speed y))
  rw [map_sum] at h
  simp only [map_smul] at h
  simp only [movingFrame, Finset.sum_apply, Pi.smul_apply']
  exact h

theorem moving_deriv (i : Fin N.dim) :
    alongD A.F g (extend x u) (movingFrame A V (A.F x) i) x =
      ∑ k, (componentRate A V x u k • gamma g (A.F x) k i (A.F x) +
        coeff A.F V.speed (A.F x) k x • gammaD g (A.F x)
          (mfderiv S.model N.model A.F x u) k i) := by
  let p := A.F x
  have hs (k) : AlongOn A.F (patch A.F p) (pull A.F (gamma g p k i)) :=
    along_pull A.immersion.1 (isOpen_extChartAt_source p) (fun _ h => h) (gamma_smooth _ _ _)
  have hr (k) : ScalarOn S (patch A.F p) (coeff A.F V.speed p k) :=
    (speed_along A V p k).mono (fun _ h => ⟨mem_univ _,h⟩)
  rw [alongD_sum_smul g A.immersion.1 (patch_open A.immersion.1 p) (patch_self A.F x)
    _ _ hr hs (show movingFrame A V p i =ᶠ[𝓝 x] _ from EventuallyEq.rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [alongD_pull g A.immersion.1 (isOpen_extChartAt_source p)
    (mem_extChartAt_source p) (gamma_smooth p k i)]
  simp only [act, push, pulled, pushed, extend_self, componentRate, gammaD, pull, p]

def variationSecond :=
  ∑ i, (componentAcceleration A V x u i • basis (A.F x) i +
    (2 * componentRate A V x u i) • frameRate A V x i +
    componentPath A V x u 0 i • frameSecond A V x i)

/-- Terms shared by the second time derivative of the differential and
the spatial covariant derivative of the acceleration. -/
def commonPart :=
  ∑ i, (componentAcceleration A V x u i • basis (A.F x) i +
    (2 * componentRate A V x u i) • frameRate A V x i +
    coordinateAcceleration A V (A.F x) i x •
      leviCivita g (coordField (A.F x) i) (A.F x) (mfderiv S.model N.model A.F x u))

theorem time_split :
    variationSecond A V x u = commonPart A V x u +
      gammaTerm g (A.F x) (V.speed x) (mfderiv S.model N.model A.F x u) := by
  let p := A.F x
  let e := mfderiv S.model N.model A.F x u
  have ha : (∑ i, coframe p i p e • ∑ k, coordinateAcceleration A V p k x • gamma g p k i p) =
      ∑ k, coordinateAcceleration A V p k x • leviCivita g (coordField p k) p e := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← gamma_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, (gamma_symm g p k i).self_of_nhds]
  simp only [variationSecond, frameSecond, Finset.sum_add_distrib, smul_add, component_initial,
    commonPart, gammaTerm, gammaD, coeff]
  rw [ha]
  simp only [add_assoc, p, e]

theorem space_split :
    alongD A.F g (extend x u) (acceleration A V) x = commonPart A V x u +
      spatialTerm g (A.F x) (V.speed x) (mfderiv S.model N.model A.F x u) := by
  let p := A.F x
  let r := coeff A.F V.speed p
  let a := coordinateAcceleration A V p
  let E (i) : TensorCalculus.Along A.F := pull A.F (coordField p i)
  let H := movingFrame A V p
  let U := patch A.F p
  have ho := patch_open A.immersion.1 p
  have hx : x ∈ U := patch_self A.F x
  have hr (i) : ScalarOn S U (r i) := (speed_along A V p i).mono (fun _ h => ⟨mem_univ _,h⟩)
  have ha (i) : ScalarOn S U (a i) := coordinateAcceleration_smooth A V p i
  have hE (i) : AlongOn A.F U (E i) := along_pull A.immersion.1
    (isOpen_extChartAt_source p) (fun _ h => h) (extend_smooth p (basis p i))
  have hH (i) : AlongOn A.F U (H i) := moving_regular A V p i
  let T : Fin N.dim → TensorCalculus.Along A.F := fun i => a i • E i + r i • H i
  have ht (i) : AlongOn A.F U (T i) := ((hE i).smul (ha i)).add ((hH i).smul (hr i))
  have he : acceleration A V =ᶠ[𝓝 x] ∑ i, T i := by
    filter_upwards [ho.mem_nhds hx] with y hy
    erw [acceleration_expansion A V hy, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← moving_eq A V hy i]
    rfl
  erw [alongD_congr g _ he, alongD_sum g _ T A.immersion.1 ho hx ht]
  have hi (i) : alongD A.F g (extend x u) (T i) x =
      (componentAcceleration A V x u i • basis p i +
       a i x • leviCivita g (coordField p i) p (mfderiv S.model N.model A.F x u)) +
      (componentRate A V x u i • frameRate A V x i +
       r i x • alongD A.F g (extend x u) (movingFrame A V p i) x) := by
    unfold T
    rw [alongD_add g A.immersion.1 ho hx ((hE i).smul (ha i)) ((hH i).smul (hr i)),
      alongD_smul g A.immersion.1 ho hx (ha i) (hE i),
      alongD_smul g A.immersion.1 ho hx (hr i) (hH i)]
    unfold E H
    rw [alongD_pull (Z := coordField p i) g A.immersion.1 (isOpen_extChartAt_source p)
      (mem_extChartAt_source p) (extend_smooth _ _), moving_eq A V hx i]
    simp only [act, pull, pulled, push, pushed, coordField, extend_self,
      frameRate, componentRate, componentAcceleration, p, a, r]
  have hswap : (∑ i, r i x • ∑ k, componentRate A V x u k • gamma g p k i p) =
      ∑ k, componentRate A V x u k • frameRate A V x k := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold frameRate
    rw [← gamma_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, (gamma_symm g p k i).self_of_nhds]
    rfl
  simp_rw [hi]
  simp only [p, moving_deriv, commonPart, Finset.sum_add_distrib, smul_add,
    two_mul, add_smul]
  rw [hswap]
  unfold spatialTerm a r p coeff
  abel

end Spatial

theorem commute_pair (V : Variation A) (x : S) (u v : Tangent S x) :
    g.g (A.F x) (variationSecond A V x u) (mfderiv S.model N.model A.F x v) =
      curvaturePair A V x u v + accelerationPair A (acceleration A V) x u v := by
  unfold accelerationPair curvaturePair
  rw [time_split, space_split, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    ← gamma_difference]
  ring

/-- The acceleration enters through its spatial derivative. The curvature term
accounts for exchanging spatial and time covariant differentiation. -/
theorem gram_second (V : Variation A) (x : S) (i j : Fin S.dim) :
    gramAcceleration A V x i j =
      secondPair A V (acceleration A V) x (basis x i) (basis x j) +
      secondPair A V (acceleration A V) x (basis x j) (basis x i) := by
  let a := A.F x
  have he : (fun t => mapGram g (V.map t) x (basis x) i j) =ᶠ[𝓝 0] fun t =>
      ∑ k, ∑ l, componentPath A V x (basis x i) t k * componentPath A V x (basis x j) t l *
        metricPath A V x t k l := by
    have ht := (V.smooth x).continuousAt.comp (x := (0 : ℝ))
      (show ContinuousAt (fun t : ℝ => (t,x)) 0 from continuousAt_id.prodMk continuousAt_const)
    have hm : V.map 0 x ∈ (extChartAt N.model a).source := by
      rw [V.initial]; exact mem_extChartAt_source _
    filter_upwards [ht.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds hm)] with t ht'
    exact pairing_components (g := g) a (V.map t x) ht' _ _
  have h := pairing_second (g.g (A.F x)) (basis (A.F x)) (frameRate A V x)
    (frameSecond A V x) (metricPath A V x) (componentPath A V x (basis x i))
    (componentPath A V x (basis x j)) _ _ _ _ (metric_jet A V x)
    (component_jet A V x (basis x i)) (component_jet A V x (basis x j)) he
  have hr (k : Fin S.dim) :
      (∑ l, (componentRate A V x (basis x k) l • basis (A.F x) l +
        componentPath A V x (basis x k) 0 l • frameRate A V x l)) =
      alongD A.F g (extend x (basis x k)) V.speed x := along_sum_rate A V x k
  refine h.trans ?_
  rw [hr, hr, component_sum, component_sum]
  change g.g (A.F x) (variationSecond A V x (basis x i)) _ +
    2 * speedPair A V x (basis x i) (basis x j) +
    g.g (A.F x) _ (variationSecond A V x (basis x j)) = _
  have hs : speedPair A V x (basis x j) (basis x i) = speedPair A V x (basis x i) (basis x j) :=
    g.symm _ _ _
  unfold secondPair
  rw [hs, g.symm _ _ (variationSecond A V x (basis x j)), commute_pair, commute_pair]
  ring

end MetricVariation

theorem secondVariation : Specs.IndexGeometry.GEO12.C0402.secondVariation := by
  intro S N _ g A P ha f V fixed hv
  exact area_of_acceleration A P ha f V hv (acceleration A V) (acceleration_smooth A V)
    (acceleration_zero A V fixed) (gram_second A V)

end IndexGeometry.GEO12.C0402
