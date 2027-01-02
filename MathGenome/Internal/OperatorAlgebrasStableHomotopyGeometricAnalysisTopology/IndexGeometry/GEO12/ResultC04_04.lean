import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.C0404
open Geometry MapEnergy Variation TensorCalculus Transport.Native
variable {M N : Manifold} {f : M → N} (h : RiemannianMetric N)

theorem pullback_eq (hf : Smooth M N f) {U : Set M} (ho : IsOpen U)
    {x : M} (hx : x ∈ U) {S : MapEnergy.Along f} (hs : AlongOn f U S)
    (X : TangentField M) :
    pullbackDerivative h f S x (X x) = alongD f h X S x := by
  let A := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model (f x)) (f x)
  let c : M → Model N := fun y => components (f x) (f y) (S y)
  let v := mfderiv M.model 𝓘(ℝ, Model N) c x (X x)
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x :=
    mdifferentiableAt_pi_space.mpr (coeff_diff hf ho hx hs)
  have hi : A (A.inverse v) = v :=
    ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := N.model) (f x))).inverse_apply_eq.mp rfl).symm
  change A.inverse v + leviCivita h (extend (f x) (S x)) (f x) (push f X x) = _
  rw [← alongD_pull h hf (isOpen_extChartAt_source _) (mem_extChartAt_source _)
    (extend_smooth (f x) (S x)) X]
  apply coframe_ext
  intro i
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (c x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  have hd : d (coeff f S (f x) i) x (X x) = coframe (f x) i (f x) (A.inverse v) := by
    change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ c) x (X x) = π (A (A.inverse v))
    rw [hi, mfderiv_comp_apply x hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have he : coeff f (pull f (extend (f x) (S x))) (f x) i =ᶠ[𝓝 x]
      fun _ => components (f x) (f x) (S x) i := by
    filter_upwards [(patch_open hf _).mem_nhds (patch_self f x)] with y hy
    have eq : components (f x) (f y) (extend (f x) (S x) (f y)) =
        components (f x) (f x) (S x) :=
      ((isInvertible_mfderiv_extChartAt (show f y ∈ (extChartAt N.model (f x)).source from hy)).inverse_apply_eq.mp rfl).symm
    exact congrFun eq i
  rw [map_add, coframe_alongD, coframe_alongD, hd, d_congr he]
  simp only [pull, Transport.pulled, extend_self, d, mfderiv_const, ContinuousLinearMap.zero_apply]
  exact (add_sub_assoc (coframe (f x) i (f x) (A.inverse v)) (0 : ℝ) _).symm.trans (by rw [add_zero])

theorem indexDensity_symm (V W : MapEnergy.Along f) (e : ∀ x, Frame M x) :
    indexDensity h f V W e = indexDensity h f W V e := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · exact h.symm _ _ _
  · let a := differential f x (e x i)
    rw [(curvatureIdentities N h (f x) (V x) a a (W x)).2.1,
      firstSkew N h (f x) a (W x) (V x) a,
      (curvatureIdentities N h (f x) (W x) a (V x) a).1, neg_neg]

theorem field_boundary {F : ℝ → M → N} (ha : admissible F)
    {x : M} (hx : x ∈ M.model.boundary M) : field F x = 0 := by
  obtain ⟨I,ho,hz,_,hb⟩ := ha
  have he : (fun t => F t x) =ᶠ[𝓝 (0 : ℝ)] fun _ => F 0 x :=
    mem_of_superset (ho.mem_nhds hz) fun t ht => hb t ht x hx
  unfold field velocity
  rw [mfderivWithin_univ, he.mfderiv_eq, mfderiv_const]
  rfl

variable (g : RiemannianMetric M)

theorem current_derivative (hf : Smooth M N f) {S : MapEnergy.Along f}
    (hs : AlongOn f univ S) (x : M) (v w : Tangent M x) :
    g.g x (leviCivita g (fun y => tangentPart h g f y (S y)) x v) w =
      h.g (f x) (pullbackDerivative h f S x v) (differential f x w) +
      h.g (f x) (S x) (mapHessian g h f x v w) := by
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have hs' : AlongOn f U S := hs.mono (subset_univ _)
  have hw := along_push hf ho (extend_smooth x w)
  have e := compatible M g U ho (extend x v) _ (extend x w)
    (extend_smooth x v) (tangent_smooth h g hf ho hs') (extend_smooth x w) x hx
  have p := (along_metric h hf ho hx hs' hw (extend x v)).2
  have a := pullback_eq h hf ho hx hs' (extend x v)
  have b := pullback_eq h hf ho hx hw (extend x v)
  unfold alongPair at p
  rw [← a, ← b] at p
  simp only [tangent_pair, nabla, extend_self] at e
  simp only [push, Transport.pushed, extend_self, act] at p
  unfold mapHessian
  simp only [differential, map_sub]
  exact (eq_sub_of_add_eq (e.symm.trans p)).trans (add_sub_assoc _ _ _)

theorem current_divergence (hf : Smooth M N f) {S : MapEnergy.Along f}
    (hs : AlongOn f univ S) (x : M) :
    divergence g (fun y => tangentPart h g f y (S y)) x =
      traceMetric g x (fun v w => h.g (f x) (pullbackDerivative h f S x v)
        (differential f x w)) + h.g (f x) (S x) (tension g h f x) := by
  simp only [divergence, traceMetric, current_derivative h g hf hs, tension, map_sum,
    map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib]

open Support.Integration P202.Geometry.RiemannianVolume
open scoped CompactlySupported
variable [CompactSpace M] (P : ChartPartition M)

theorem divergence_zero {Y : TangentField M} (hy : VectorFieldOn M univ Y)
    (hb : ∀ x ∈ M.model.boundary M, Y x = 0) :
    integral g P (divergence g Y) = 0 := by
  let G := Transport.metric g
  let X : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field Y, fun x => (Transport.smooth_genome isOpen_univ Y).mp hy x (mem_univ x)⟩
  obtain ⟨b⟩ := P202.Geometry.DivergenceGreen.boundary_geometry_exists G
  obtain ⟨Q,hq,he⟩ := chartDivergence g G (Transport.pairing_eq g) (Transport.connection g)
    (Transport.isLeviCivita g) b X Y (fun _ => rfl)
    (fun x => Transport.pointDerivative_eq g isOpen_univ hy (mem_univ x))
    isClosed_closure.isCompact P
  have hz : Q = 0 := by
    ext p
    have hp : p.val ∈ M.model.boundary M := by rw [← boundary_eq]; exact p.property
    rw [hq, hb _ hp, map_zero]
    rfl
  refine he.trans ?_
  have ha := integral_add b.metric Q Q
  rw [hz, add_zero] at ha
  rw [hz]
  linarith

theorem current_integral (hf : Smooth M N f) {S : MapEnergy.Along f}
    (hs : AlongOn f univ S) (hb : ∀ x ∈ M.model.boundary M, S x = 0) :
    integral g P (fun x => traceMetric g x (fun v w =>
        h.g (f x) (pullbackDerivative h f S x v) (differential f x w)) +
      h.g (f x) (S x) (tension g h f x)) = 0 := by
  simp_rw [← current_divergence h g hf hs]
  apply divergence_zero g P (tangent_smooth h g hf isOpen_univ hs)
  intro x hx
  simp [hb x hx, tangentPart, Transport.tanPart, sharp]

omit [CompactSpace M] in
theorem energy_continuous (hf : Smooth M N f) : Continuous (energyDensity g h f) := by
  let B : BilinearField M := fun x =>
    (h.g (f x)).compl₁₂ (differential f x).toLinearMap (differential f x).toLinearMap
  have hb : bilinearOn univ B := by
    intro V ho _ X Y hx hy y hp
    exact (along_metric h hf ho hp (along_push hf ho hx) (along_push hf ho hy) X).1.contMDiffWithinAt
  have hc : Continuous (contraction g B) :=
    continuousOn_univ.mp (contraction_smooth g B isOpen_univ hb).continuousOn
  exact (hc.sqrt.pow 2).div_const 2

open private volumeSeries Series from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
open scoped ENNReal
open Integration

theorem energy_integral_eq (hf : Smooth M N f) :
    energyIntegral g h f P univ = ENNReal.ofReal (integral g P (energyDensity g h f)) ∧
    0 ≤ integral g P (energyDensity g h f) := by
  let F : C_c(M, ℝ) := ⟨⟨_, energy_continuous h g hf⟩, isClosed_closure.isCompact⟩
  let w := fun a x => energyDensity g h f x * weight g a x
  have hw (a x : M) : 0 ≤ w a x :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (Real.sqrt_nonneg _)
  have hs : Series P w (P202.VolumeData.integral (Transport.metric g) F) := by
    apply volumeSeries _ (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
    intro a x hx
    change F x * weight g a x = _
    unfold weight P202.VolumeData.gramMatrix
    have hm : SameMetric g (Transport.metric g) := Transport.pairing_eq g
    unfold SameMetric at hm
    simp only [frameCoords, hm]
  let b := fun i : P.indices =>
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i, w a (e.symm z)
  have hb (i) : 0 ≤ b i := MeasureTheory.integral_nonneg fun _ => hw _ _
  change _ = ENNReal.ofReal (∑' i, b i) ∧ 0 ≤ ∑' i, b i
  refine ⟨?_, tsum_nonneg hb⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hb hs.2.summable]
  unfold energyIntegral integrateDensity
  apply tsum_congr
  intro i
  simp only [inter_univ]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hs.1 i)
    (Eventually.of_forall fun _ => hw _ _)).symm

theorem energy_finite (hf : Smooth M N f) : energyIntegral g h f P univ ≠ ⊤ := by
  rw [(energy_integral_eq h g P hf).1]
  exact ENNReal.ofReal_ne_top

theorem energy_eq (hf : Smooth M N f) : E g h P f = integral g P (energyDensity g h f) := by
  obtain ⟨he,hp⟩ := energy_integral_eq h g P hf
  rw [E, he, ENNReal.toReal_ofReal hp]

omit [CompactSpace M] in
theorem smooth_slices {F : ℝ → M → N} (ha : admissible F) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Smooth M N (F t) := by
  obtain ⟨I,ho,hz,hc,_⟩ := ha
  filter_upwards [ho.mem_nhds hz] with t ht
  intro x
  exact (hc.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (t,x) ∈ I ×ˢ (univ : Set M) from ⟨ht,mem_univ _⟩))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

theorem finite_slices {F : ℝ → M → N} (ha : admissible F) :
    ∀ᶠ t in 𝓝 (0 : ℝ), energyIntegral g h (F t) P univ ≠ ⊤ :=
  (smooth_slices ha).mono fun _ ht => energy_finite h g P ht

theorem integral_add_continuous {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) :
    integral g P (fun x => u x + v x) = integral g P u + integral g P v := by
  let U : C_c(M, ℝ) := ⟨⟨u,hu⟩, isClosed_closure.isCompact⟩
  let V : C_c(M, ℝ) := ⟨⟨v,hv⟩, isClosed_closure.isCompact⟩
  have e := integral_add (Transport.metric g) U V
  simp_rw [volumeComparison M g _ (Transport.pairing_eq g) P] at e
  exact e

theorem integral_derivative {u v : ℝ → M → ℝ} {I : Set ℝ} (ho : IsOpen I) (hz : 0 ∈ I)
    (hu : ∀ t ∈ I, Continuous (u t))
    (hv : ContinuousOn (Function.uncurry v) (I ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => u r x) (v t x) t) :
    HasDerivAt (fun t => integral g P (u t)) (integral g P (v 0)) 0 := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,⟨_,hfin,he⟩,_⟩ := measure_representation_exists (Transport.metric g)
  letI : MeasureTheory.IsFiniteMeasure μ := ⟨hfin univ isCompact_univ⟩
  have eq (a : M → ℝ) (ha : Continuous a) : integral g P a = ∫ x, a x ∂μ := by
    let A : C_c(M, ℝ) := ⟨⟨a,ha⟩, isClosed_closure.isCompact⟩
    exact ((he A).trans (volumeComparison M g _ (Transport.pairing_eq g) P A)).symm
  obtain ⟨K,hk,hn,hs⟩ := exists_compact_subset ho hz
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (hv.mono (prod_mono hs (Subset.rfl)))
  have hv₀ : Continuous (v 0) :=
    hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hz,mem_univ _⟩
  rw [eq _ hv₀]
  have hi : MeasureTheory.Integrable (u 0) μ :=
    (hu 0 hz).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hp := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := v) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hn)
    (by filter_upwards [ho.mem_nhds hz] with t ht using (hu t ht).aestronglyMeasurable)
    hi hv₀.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hC (t,x) ⟨ht,mem_univ _⟩)
    (MeasureTheory.integrable_const C)
    (Eventually.of_forall fun x t ht => hd t (hs ht) x)
  apply hp.2.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with t ht using eq _ (hu t ht)

omit [CompactSpace M] in
theorem divergence_continuous {Y : TangentField M} (hy : VectorFieldOn M univ Y) :
    Continuous (divergence g Y) := by
  let B : BilinearField M := fun x =>
    (g.g x).comp (leviLinear g (diff_of_smooth isOpen_univ (mem_univ x) hy))
  have hb : bilinearOn univ B := by
    intro V ho hs X Z hx hz
    exact g.smooth V ho _ _ (nabla_smooth g ho hx (hy.mono hs)) hz
  exact continuousOn_univ.mp (contraction_smooth g B isOpen_univ hb).continuousOn

def pairingTrace (f : M → N) (S : MapEnergy.Along f) (x : M) :=
  traceMetric g x (fun v w => h.g (f x) (pullbackDerivative h f S x v) (differential f x w))

theorem parts (hf : Smooth M N f) {S : MapEnergy.Along f}
    (hs : AlongOn f univ S) (hb : ∀ x ∈ M.model.boundary M, S x = 0)
    (hc : Continuous (pairingTrace h g f S)) :
    integral g P (pairingTrace h g f S) =
      -(integral g P fun x => h.g (f x) (S x) (tension g h f x)) := by
  have ht : Continuous (fun x => h.g (f x) (S x) (tension g h f x)) := by
    have hd := (divergence_continuous g (tangent_smooth h g hf isOpen_univ hs)).sub hc
    apply hd.congr
    intro x
    rw [Pi.sub_apply, current_divergence h g hf hs]
    exact add_sub_cancel_left _ _
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add_continuous g P hc ht]
  exact current_integral h g P hf hs hb

omit [CompactSpace M] in
theorem field_smooth {F : ℝ → M → N} (ha : admissible F) :
    AlongOn (F 0) univ (field F) := by
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  intro a i x hx
  let c := fun (y : M) (t : ℝ) => extChartAt N.model a (F t y)
  have hs : ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) N.model ∞
      (fun p : ℝ × M => F p.1 p.2) (0,x) :=
    hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩)
  have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (F 0 x) :=
    contMDiffAt_extChartAt' (by simpa [patch] using hx.2)
  have hswap : ContMDiffAt (M.model.prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod M.model) ∞
      (fun p : M × ℝ => (p.2,p.1)) (x,0) := contMDiffAt_snd.prodMk contMDiffAt_fst
  have hcomp : ContMDiffAt (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Model N) ∞
      (Function.uncurry c) (x,0) :=
    by
      have z := (he.comp (0,x) hs).comp_of_eq hswap rfl
      exact z
  have hc := hcomp.mfderiv_apply (m := ∞) c (fun _ => 0) id (fun _ => 1)
    contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  have hcEq := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Model N)) (fun _ : M => (0 : ℝ)) (fun y => c y 0) (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model N) (c y) 0) x
  simp only [id] at hc
  erw [hcEq] at hc
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine (π.contMDiff.contMDiffAt.comp x hc).contMDiffWithinAt.congr_of_mem ?_ hx
  · intro y hy
    have ht : ContMDiffAt 𝓘(ℝ, ℝ) N.model ∞ (fun t => F t y) 0 :=
      (hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
        (show (0,y) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))).comp 0
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have ha' : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) (F 0 y) :=
      mdifferentiableAt_extChartAt (by simpa [patch] using hy.2)
    change π (components a (F 0 y) (field F y)) =
      π (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model N) ((extChartAt N.model a) ∘ (fun t => F t y)) 0 (1 : ℝ))
    rw [field, velocity, mfderivWithin_univ]
    exact congrArg π (mfderiv_comp_apply 0 ha' (ht.mdifferentiableAt (by simp)) (1 : ℝ)).symm

omit [CompactSpace M] in
theorem admissible_slices {F : ℝ → ℝ → M → N} (ha : admissible₂ F) :
    ∀ᶠ s in 𝓝 (0 : ℝ), admissible (F s) := by
  obtain ⟨I,ho,hz,hc,hb⟩ := ha
  filter_upwards [ho.mem_nhds hz] with s hs
  refine ⟨I,ho,hz,?_,fun t ht x hx => (hb s hs t ht x hx).trans (hb s hs 0 hz x hx).symm⟩
  exact hc.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hp => ⟨hs,hp⟩)

theorem harmonic_parts (hf : harmonic g h f) {A : MapEnergy.Along f}
    (ha : AlongOn f univ A) (hb : ∀ x ∈ M.model.boundary M, A x = 0) :
    integral g P (pairingTrace h g f A) = 0 := by
  have he := current_integral h g P hf.1 ha hb
  simp only [hf.2, map_zero, add_zero] at he
  exact he

theorem harmonic_trace_continuous (hf : harmonic g h f) {A : MapEnergy.Along f}
    (ha : AlongOn f univ A) : Continuous (pairingTrace h g f A) := by
  apply (divergence_continuous g (tangent_smooth h g hf.1 isOpen_univ ha)).congr
  intro x
  rw [current_divergence h g hf.1 ha, hf.2, map_zero, add_zero]
  rfl

open scoped MatrixOrder

omit [CompactSpace M] in
theorem trace_nonnegative (x : M) (y : N) (D : Tangent M x →L[ℝ] Tangent N y) :
    0 ≤ traceMetric g x (fun v w => h.g y (D v) (D w)) := by
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (gramPositive g x (basis x)).inv.posSemidef.nonneg
  unfold traceMetric
  rw [ha]
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  let z := ∑ i, A k i • D (basis x i)
  have hz : 0 ≤ h.g y z z := by
    by_cases he : z = 0
    · simp [he]
    exact (h.positive _ _ he).le
  simp only [z, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc] at hz
  refine hz.trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_))
  rw [h.symm y (D (basis x j)) (D (basis x i)), mul_assoc]

omit [CompactSpace M] in
theorem density_trace (x : M) :
    energyDensity g h f x =
      traceMetric g x (fun v w => h.g (f x) (differential f x v) (differential f x w)) / 2 := by
  unfold energyDensity hilbertSchmidt
  rw [Real.sq_sqrt (trace_nonnegative h g x (f x) (differential f x))]

omit [CompactSpace M] in
theorem trace_derivative (x : M) (t : ℝ)
    (B : ℝ → Tangent M x → Tangent M x → ℝ)
    (C : Tangent M x → Tangent M x → ℝ)
    (hd : ∀ v w, HasDerivAt (fun r => B r v w) (C v w + C w v) t) :
    HasDerivAt (fun r => traceMetric g x (B r) / 2) (traceMetric g x C) t := by
  have he : traceMetric g x (fun v w => C v w + C w v) / 2 = traceMetric g x C := by
    have ha : traceMetric g x (fun v w => C v w + C w v) =
        traceMetric g x C + traceMetric g x (fun v w => C w v) := by
      simp only [traceMetric, mul_add, Finset.sum_add_distrib]
    rw [ha, trace_swap]
    ring
  rw [← he]
  apply HasDerivAt.div_const
  unfold traceMetric
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (hd _ _).const_mul _

omit [CompactSpace M] in
theorem trace_in_dual_frame (x : M) (B : Tangent M x →ₗ[ℝ] Cotangent M x)
    (b : Fin M.dim → Tangent M x) (c : Fin M.dim → Cotangent M x)
    (span : ∀ v, ∑ k, c k v • b k = v) :
    traceMetric g x (fun v w => B v w) = ∑ k, B (b k) (sharp g x (c k)) := by
  unfold traceMetric
  have he (i j) : B (basis x i) (basis x j) =
      ∑ k, c k (basis x i) * B (b k) (basis x j) := by
    conv_lhs => rw [← span (basis x i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have sym (i j) : (gram g x (basis x))⁻¹ i j = (gram g x (basis x))⁻¹ j i := by
    have ht : (gram g x (basis x)).transpose = gram g x (basis x) := by
      ext i j
      exact g.symm x _ _
    exact congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A j i)
      ((Matrix.transpose_nonsing_inv _).trans (congrArg Inv.inv ht))
  simp only [he, sharp, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sym i j, mul_assoc]

omit [CompactSpace M] in
theorem trace_orthonormal (x : M) (B : Tangent M x →ₗ[ℝ] Cotangent M x)
    (e : Frame M x) (he : gram g x e = 1) :
    traceMetric g x (fun v w => B v w) = ∑ k, B (e k) (e k) := by
  have hc (k) : g.g x (e k) = e.coord k := by
    apply e.ext
    intro i
    change gram g x e k i = _
    rw [he]
    simp [Matrix.one_apply, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  rw [trace_in_dual_frame g x B e e.coord (fun v => e.sum_repr v)]
  refine Finset.sum_congr rfl fun k _ => congrArg (B (e k)) ?_
  apply metric_ext g
  intro i
  rw [metricDual M, ← hc, g.symm x (basis x i)]

omit [CompactSpace M] in
theorem density_chart (a x : M) (hx : x ∈ (extChartAt M.model a).source) :
    energyDensity g h f x =
      (∑ k, h.g (f x) (differential f x (coordField a k x))
        (differential f x (raised g (coframe a k) x))) / 2 := by
  rw [density_trace]
  exact congrArg (· / 2) (trace_in_dual_frame g x
    ((h.g (f x)).compl₁₂ (differential f x).toLinearMap (differential f x).toLinearMap)
    (fun k => coordField a k x) (fun k => coframe a k x) (coframe_span hx))

section Joint
variable {T L H : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H] [TopologicalSpace T] [ChartedSpace H T]
  {K : ModelWithCorners ℝ L H} [IsManifold K ∞ T]

omit [CompactSpace M] in
theorem spatial_derivative_smooth {u : T → M → ℝ} {t : T} {x : M}
    {X : TangentField M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X)
    (hu : ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x)) :
    ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : T × M => d (u p.1) p.2 (X p.2)) (t,x) := by
  let V := fun y => components x y (X y)
  have hV : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ V x := by
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) x :=
      contMDiffAt_extChartAt' (mem_chart_source _ _)
    have ht := he.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := ∞)).contMDiffAt.comp x (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))
  have hπ : ContMDiffAt (K.prod M.model) M.model ∞
      (fun p : T × M => p.2) (t,x) := contMDiffAt_snd
  have hW := hV.comp_of_eq hπ rfl
  let f := fun (p : T × M) => u p.1
  have hu' : ContMDiffAt ((K.prod M.model).prod M.model) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) ((t,x),x) := by
    have hq : ContMDiffAt ((K.prod M.model).prod M.model)
        (K.prod M.model) ∞ (fun p : (T × M) × M => (p.1.1,p.2)) ((t,x),x) :=
      (contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact hu.comp_of_eq hq rfl
  have h := hu'.mfderiv_apply (m := ∞) f Prod.snd id (V ∘ Prod.snd)
    hπ contMDiffAt_id hW (by simp)
  apply h.congr_of_eventuallyEq
  filter_upwards [hπ.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source _))] with p hp
  have hy : p.2 ∈ (extChartAt M.model x).source := hp
  have hq : p.2 ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).source := by simpa using hy
  have e := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  simp only [id, Function.comp_apply]
  erw [inTangentCoordinates_eq_mfderiv_comp_abuse (I := M.model) (I' := 𝓘(ℝ, ℝ))
    (f := (Prod.snd : T × M → M)) (g := Function.uncurry u) (x₀ := (t,x)) (x := p)
    hq (by simp)]
  erw [show ⇑(extChartAt 𝓘(ℝ, ℝ) (Function.uncurry u (t,x))) = id from rfl, mfderiv_id]
  exact (congrArg (mfderiv M.model 𝓘(ℝ, ℝ) (u p.1) p.2)
    (congrArg (fun L : Tangent M p.2 →L[ℝ] Tangent M p.2 => L (X p.2)) e)).symm

variable {I : Set T} {F : T → M → N} {t : T} {x : M} {U : Set M}

omit [CompactSpace M] in
theorem push_pair_smooth (hi : IsOpen I) (ht : t ∈ I)
    (hf : ContMDiffOn (K.prod M.model) N.model ∞ (Function.uncurry F) (I ×ˢ univ))
    {X Y : TangentField M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (fun p : T × M =>
      h.g (F p.1 p.2) (differential (F p.1) p.2 (X p.2))
        (differential (F p.1) p.2 (Y p.2))) (t,x) := by
  let a := F t x
  let Z := coordField a
  have hm := (hi.prod (isOpen_univ (X := M))).mem_nhds (show (t,x) ∈ I ×ˢ univ from ⟨ht,mem_univ _⟩)
  have hF := hf.contMDiffAt hm
  have ha : a ∈ (extChartAt N.model a).source := mem_extChartAt_source _
  have hh := isOpen_extChartAt_source (I := N.model) a
  let c := fun (W : TangentField M) (i : Fin N.dim) (p : T × M) =>
    d (chartComp (F p.1) a i) p.2 (W p.2)
  have hc (W : TangentField M) (hw : VectorFieldOn M U W) (i : Fin N.dim) :
      ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (c W i) (t,x) := by
    have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
      contMDiffAt_extChartAt' (mem_chart_source _ _)
    apply spatial_derivative_smooth (K := K) (u := fun r => chartComp (F r) a i) ho hx hw
    have z := he.comp_of_eq hF rfl
    have L := (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp (t,x) z
    exact L
  let q := fun (i j : Fin N.dim) y => h.g y (Z i y) (Z j y)
  have hq (i j) : ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (q i j ∘ Function.uncurry F) (t,x) :=
    ((h.smooth _ hh (Z i) (Z j) (extend_smooth a _) (extend_smooth a _)).contMDiffAt
      (hh.mem_nhds ha)).comp (t,x) hF
  have H : ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (fun p =>
      ∑ i, ∑ j, c X i p * (c Y j p * q i j (Function.uncurry F p))) (t,x) :=
    ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (hc X hX i).mul ((hc Y hY j).mul (hq i j))
  apply H.congr_of_eventuallyEq
  filter_upwards [hm, hF.continuousAt.preimage_mem_nhds (hh.mem_nhds ha)] with p hp hy
  have hs : Smooth M N (F p.1) := by
    intro y
    exact (hf.contMDiffAt ((hi.prod isOpen_univ).mem_nhds
      (show (p.1,y) ∈ I ×ˢ (univ : Set M) from ⟨hp.1,mem_univ _⟩))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have e (W : TangentField M) :
      differential (F p.1) p.2 (W p.2) = ∑ i, c W i p • Z i (F p.1 p.2) := by
    have hy' : p.2 ∈ patch (F p.1) a := hy
    have L := along_expansion hy' (push (F p.1) W)
    simp_rw [coeff_push hs hy'] at L
    exact L
  rw [e X, e Y, map_sum (h.g (F p.1 p.2)), LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul (h.g (F p.1 p.2)), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

omit [CompactSpace M] in
theorem density_smooth (hi : IsOpen I) (ht : t ∈ I)
    (hf : ContMDiffOn (K.prod M.model) N.model ∞ (Function.uncurry F) (I ×ˢ univ)) (x : M) :
    ContMDiffAt (K.prod M.model) 𝓘(ℝ, ℝ) ∞ (fun p : T × M => energyDensity g h (F p.1) p.2) (t,x) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have H := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    push_pair_smooth h hi ht hf ho hx (extend_smooth x (basis x i))
      (raised_smooth g ho (coframe_smooth (x := x) i))
  apply (H.mul (contMDiffAt_const (c := (2 : ℝ)⁻¹))).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt (x := (t,x))).preimage_mem_nhds
    (ho.mem_nhds hx)] with p hp
  rw [density_chart h g x p.2 hp, div_eq_mul_inv]
  rfl

end Joint

def timeD (u : ℝ → M → ℝ) (t : ℝ) (x : M) := deriv (fun r => u r x) t

omit [CompactSpace M] in
theorem timeD_smooth {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hu : ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x)) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (timeD u)) (t,x) := by
  let f := fun (p : ℝ × M) (s : ℝ) => u s p.2
  have hu' : ContMDiffAt (((𝓘(ℝ, ℝ)).prod M.model).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) ((t,x),t) := by
    have hq : ContMDiffAt (((𝓘(ℝ, ℝ)).prod M.model).prod 𝓘(ℝ, ℝ))
        ((𝓘(ℝ, ℝ)).prod M.model) ∞ (fun p : (ℝ × M) × ℝ => (p.2,p.1.2)) ((t,x),t) :=
      contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst)
    exact hu.comp_of_eq hq rfl
  have hc := hu'.mfderiv_apply (m := ∞) f Prod.fst id (fun _ => 1)
    contMDiffAt_fst contMDiffAt_id contMDiffAt_const (by simp)
  have he := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (Prod.fst : ℝ × M → ℝ) (Function.uncurry u)
    (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f p) p.1) (t,x)
  simp only [id] at hc
  erw [he] at hc
  simp only [mfderiv_eq_fderiv] at hc
  exact hc

omit [CompactSpace M] in
theorem time_hasDerivAt {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hu : ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x)) :
    HasDerivAt (fun r => u r x) (timeD u t x) t := by
  have he : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => u r x) t :=
    hu.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (contMDiffAt_iff_contDiffAt.mp he).differentiableAt (by simp) |>.hasDerivAt

theorem energy_derivative {F : ℝ → M → N} (ha : admissible F) :
    HasDerivAt (fun t => E g h P (F t))
      (integral g P (timeD (fun t => energyDensity g h (F t)) 0)) 0 := by
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  let u := fun t => energyDensity g h (F t)
  have hs (t) (ht : t ∈ I) : Smooth M N (F t) := by
    intro y
    exact (hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (t,y) ∈ I ×ˢ (univ : Set M) from ⟨ht,mem_univ _⟩))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have hd (t) (ht : t ∈ I) (x : M) :
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x) :=
    density_smooth h g ho ht (F := F) hf x
  have hv : ContinuousOn (Function.uncurry (timeD u)) (I ×ˢ (univ : Set M)) :=
    fun p hp => (timeD_smooth (hd p.1 hp.1 p.2)).continuousAt.continuousWithinAt
  apply (integral_derivative g P (u := u) ho hz
    (fun t ht => energy_continuous h g (hs t ht)) hv
    (fun t ht x => time_hasDerivAt (hd t ht x))).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with t ht using energy_eq h g P (hs t ht)

section Partial
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {S : Set L} {z : L} {t : ℝ} {u : ℝ × L → ℝ}

private theorem param_partial (hz : z ∈ S)
    (hu : DifferentiableWithinAt ℝ u (univ ×ˢ S) (t,z)) :
    HasDerivAt (fun r => u (r,z)) (fderivWithin ℝ u (univ ×ˢ S) (t,z) (1,0)) t := by
  have ha := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const z t)
  have hb := hu.hasFDerivWithinAt.comp_hasFDerivAt t ha
    (Eventually.of_forall fun r => show (r,z) ∈ univ ×ˢ S from ⟨mem_univ _,hz⟩)
  simpa using! hb.hasDerivAt

private theorem spatial_partial (hs : UniqueDiffOn ℝ S) (hz : z ∈ S)
    (hu : DifferentiableWithinAt ℝ u (univ ×ˢ S) (t,z)) (v : L) :
    fderivWithin ℝ (fun y => u (t,y)) S z v =
      fderivWithin ℝ u (univ ×ˢ S) (t,z) (0,v) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have hb := hu.hasFDerivWithinAt.comp z ha.hasFDerivWithinAt
    (show MapsTo (fun y => (t,y)) S (univ ×ˢ S) from fun _ hy => ⟨mem_univ _,hy⟩)
  simpa using! congrArg (fun D : L →L[ℝ] ℝ => D v) (hb.fderivWithin (hs z hz))

theorem mixed_partial (hs : UniqueDiffOn ℝ S) (hz : z ∈ S)
    (hi : z ∈ closure (interior S))
    (hu : ContDiffWithinAt ℝ ∞ u (univ ×ˢ S) (t,z)) (v : L) :
    HasDerivAt (fun r => fderivWithin ℝ (fun y => u (r,y)) S z v)
      (fderivWithin ℝ (fun y => deriv (fun r => u (r,y)) t) S z v) t := by
  let B := (univ : Set ℝ) ×ˢ S
  have hB : UniqueDiffOn ℝ B := uniqueDiffOn_univ.prod hs
  have hp : (t,z) ∈ B := ⟨mem_univ _,hz⟩
  have hcl : (t,z) ∈ closure (interior B) := by
    simpa only [B, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ,
      mem_prod, mem_univ, true_and] using hi
  have hsym := hu.isSymmSndFDerivWithinAt (by simp) hB hcl hp (1,0) (0,v)
  let D := fderivWithin ℝ u B
  let d₁ := fun (w : ℝ × L) p => D p w
  have hD : DifferentiableWithinAt ℝ D B (t,z) :=
    (hu.fderivWithin_right (m := ∞) hB (by simp) hp).differentiableWithinAt (by simp)
  have hh (w : ℝ × L) : DifferentiableWithinAt ℝ (d₁ w) B (t,z) :=
    hD.clm_apply (differentiableWithinAt_const w)
  have he (w a : ℝ × L) :
      fderivWithin ℝ (d₁ w) B (t,z) a = fderivWithin ℝ D B (t,z) a w := by
    have h := hD.hasFDerivWithinAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) w (t,z)).hasFDerivWithinAt
    simpa [d₁] using congrArg (fun Q : (ℝ × L) →L[ℝ] ℝ => Q a) (h.fderivWithin (hB _ hp))
  have H := param_partial hz (hh (0,v))
  rw [he, hsym, ← he (1,0), ← spatial_partial hs hz (hh (1,0))] at H
  have hd : ∀ᶠ p in 𝓝[B] (t,z), DifferentiableWithinAt ℝ u B p := by
    have h := (hu.of_le (m := 1) (by simp)).eventually (by simp)
    rw [insert_eq_of_mem hp] at h
    exact h.mono fun _ h' => h'.differentiableWithinAt (by simp)
  have h1 : Tendsto (fun y => (t,y)) (𝓝[S] z) (𝓝[B] (t,z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Continuous.prodMk_right t).continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ hy => ⟨mem_univ _,hy⟩)⟩
  have ht : (fun y => deriv (fun r => u (r,y)) t) =ᶠ[𝓝[S] z] fun y => d₁ (1,0) (t,y) := by
    filter_upwards [self_mem_nhdsWithin,h1.eventually hd] with y hy h
    exact (param_partial hy h).deriv
  rw [ht.fderivWithin_eq_of_mem hz]
  apply H.congr_of_eventuallyEq
  have h2 : Tendsto (fun r => (r,z)) (𝓝 t) (𝓝[B] (t,z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Continuous.prodMk_left z).continuousAt,
      Eventually.of_forall fun r => show (r,z) ∈ B from ⟨mem_univ _,hz⟩⟩
  filter_upwards [h2.eventually hd] with r hr
  exact spatial_partial hs hz hr v
end Partial

omit [CompactSpace M] in
theorem scalar_swap {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hu : ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x))
    (v : Tangent M x) :
    HasDerivAt (fun r => d (u r) x v) (d (timeD u t) x v) t := by
  let e := extChartAt M.model x
  let z : Model M := e x
  let w : ℝ × Model M → ℝ := fun p => u p.1 (e.symm p.2)
  have hz : z ∈ range M.model := extChartAt_target_subset_range x
    ((extChartAt M.model x).map_source (mem_extChartAt_source _))
  have hw : ContDiffWithinAt ℝ ∞ w (univ ×ˢ range M.model) (t,z) := by
    have h := (contMDiffAt_iff.mp hu).2
    rw [extChartAt_prod, ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id] at h
    exact h
  have H := mixed_partial M.model.uniqueDiffOn hz (M.model.range_subset_closure_interior hz)
    hw (tangentSpaceCastModel M.model x v)
  have eq (b : M → ℝ) (hb : MDifferentiableAt M.model 𝓘(ℝ, ℝ) b x) :
      d b x v = fderivWithin ℝ (fun y => b (e.symm y)) (range M.model) z
        (tangentSpaceCastModel M.model x v) := by
    unfold d mfderiv
    rw [if_pos hb]
    rfl
  have ht : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (timeD u t) x :=
    (timeD_smooth hu).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [eq _ (ht.mdifferentiableAt (by simp))]
  apply H.congr_of_eventuallyEq
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞))).mp (hu.of_le (m := 1) (by simp))
  filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually hnear] with r hr
  have h : ContMDiffAt M.model 𝓘(ℝ, ℝ) 1 (u r) x :=
    hr.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  exact eq _ (h.mdifferentiableAt (by simp))

omit [CompactSpace M] in
theorem scalar_velocity {F : ℝ → M → N} (ha : admissible F) (x : M)
    {b : N → ℝ} (hb : MDifferentiableAt N.model 𝓘(ℝ, ℝ) b (F 0 x)) :
    HasDerivAt (fun t => b (F t x)) (d b (F 0 x) (field F x)) 0 := by
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  have ht : ContMDiffAt 𝓘(ℝ, ℝ) N.model ∞ (fun t => F t x) 0 :=
    (hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (0,x) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))).comp 0
        (contMDiffAt_id.prodMk contMDiffAt_const)
  have hh := ht.mdifferentiableAt (by simp)
  have he := mfderiv_comp_apply 0 hb hh (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  rw [d, field, velocity, mfderivWithin_univ, ← he]
  exact (hb.comp 0 hh).differentiableAt.hasDerivAt

omit [CompactSpace M] in
theorem coeff_swap {F : ℝ → M → N} (ha : admissible F) (x : M) (v : Tangent M x)
    (i : Fin N.dim) :
    HasDerivAt (fun t => coframe (F 0 x) i (F t x) (differential (F t) x v))
      (d (coeff (F 0) (field F) (F 0 x) i) x v) 0 := by
  let a := F 0 x
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let b := π ∘ (extChartAt N.model a)
  have hb (y : N) (hy : y ∈ (extChartAt N.model a).source) :
      ContMDiffAt N.model 𝓘(ℝ, ℝ) ∞ b y :=
    π.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' (by simpa using hy))
  have he (y : N) (hy : y ∈ (extChartAt N.model a).source) (w : Tangent N y) :
      d b y w = coframe a i y w := by
    have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (extChartAt N.model a y) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    have hc : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) y :=
      mdifferentiableAt_extChartAt (by simpa using hy)
    unfold d b
    rw [mfderiv_comp_apply y hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have hs := smooth_slices ha
  have hv := fun y => @scalar_velocity M N F ha y b
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  have hF := hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (0,x) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))
  let u := fun t => b ∘ F t
  have H := scalar_swap (u := u) (t := 0) (x := x)
    ((hb a (mem_extChartAt_source _)).comp_of_eq hF rfl) v
  have hx : timeD u 0 =ᶠ[𝓝 x] coeff (F 0) (field F) a i := by
    filter_upwards [(patch_open hs.self_of_nhds a).mem_nhds (patch_self (F 0) x)] with y hy
    exact (hv y ((hb _ hy).mdifferentiableAt (by simp))).deriv.trans (he _ hy _)
  rw [d_congr hx] at H
  apply H.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t => F t x) 0 :=
    hF.continuousAt.comp_of_eq (Continuous.prodMk_left x).continuousAt rfl
  filter_upwards [hs, ht.preimage_mem_nhds ((isOpen_extChartAt_source (I := N.model) a).mem_nhds
      (mem_extChartAt_source a))] with t hft hy
  exact (he _ hy _).symm.trans (mfderiv_comp_apply x ((hb _ hy).mdifferentiableAt (by simp))
    (hft.mdifferentiable (by simp) x) v).symm

omit [CompactSpace M] in
theorem mixed_expansion {F : ℝ → M → N} (ha : admissible F) (x : M) (v : Tangent M x) :
    let a := F 0 x
    let V := field F x
    let D := differential (F 0) x v
    pullbackDerivative h (F 0) (field F) x v =
      ∑ i, (d (coeff (F 0) (field F) a i) x v • basis a i +
        coframe a i a D • leviCivita h (coordField a i) a V) := by
  intro a V D
  have hs := field_smooth ha
  have hf := (smooth_slices ha).self_of_nhds
  let L := leviLinear h (diff_extend V)
  have eq : (∑ i, coframe a i a D • leviCivita h (coordField a i) a V) =
      leviCivita h (extend a V) a D := by
    have ee (i) : leviCivita h (coordField a i) a V = L (basis a i) :=
      coordinate_symmetry h a V (basis a i)
    simp_rw [ee, ← map_smul, ← map_sum, coframe_center]
    rw [show (∑ i, (basis a).coord i D • basis a i) = D from (basis a).sum_repr D]
    rfl
  rw [Finset.sum_add_distrib, eq]
  unfold pullbackDerivative
  apply congrArg (· + leviCivita h (extend a V) a D)
  let A := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a
  let c : M → Model N := fun y => components a (F 0 y) (field F y)
  let w := mfderiv M.model 𝓘(ℝ, Model N) c x v
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x :=
    mdifferentiableAt_pi_space.mpr (coeff_diff hf isOpen_univ (mem_univ x) hs)
  have hi : A (A.inverse w) = w :=
    ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := N.model) a)).inverse_apply_eq.mp rfl).symm
  have hd (i) : d (coeff (F 0) (field F) a i) x v = (basis a).coord i (A.inverse w) := by
    let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (c x) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    rw [← coframe_center]
    change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ c) x v = π (A (A.inverse w))
    rw [hi, mfderiv_comp_apply x hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  simp_rw [hd]
  exact ((basis a).sum_repr (A.inverse w)).symm

omit [CompactSpace M] in
private theorem metric_sum {y : N} (A B : Fin N.dim → Tangent N y) :
    h.g y (∑ i, A i) (∑ j, B j) = ∑ i, ∑ j, h.g y (A i) (B j) := by
  rw [map_sum (h.g y), LinearMap.sum_apply]
  simp only [map_sum]

omit [CompactSpace M] in
theorem metric_variation {F : ℝ → M → N} (ha : admissible F) (x : M) (v w : Tangent M x) :
    HasDerivAt (fun t => h.g (F t x) (differential (F t) x v) (differential (F t) x w))
      (h.g (F 0 x) (pullbackDerivative h (F 0) (field F) x v) (differential (F 0) x w) +
       h.g (F 0 x) (pullbackDerivative h (F 0) (field F) x w) (differential (F 0) x v)) 0 := by
  let a := F 0 x
  let E := coordField a
  let D := fun t => differential (F t) x
  let c := fun (v : Tangent M x) (i : Fin N.dim) t => coframe a i (F t x) (D t v)
  let b := fun (v : Tangent M x) (i : Fin N.dim) => d (coeff (F 0) (field F) a i) x v
  let R := fun i => leviCivita h (E i) a (field F x)
  let A := fun (v : Tangent M x) i => c v i 0 • basis a i
  let B := fun (v : Tangent M x) i => b v i • basis a i + c v i 0 • R i
  let q := fun i j y => h.g y (E i y) (E j y)
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hx := mem_extChartAt_source (I := N.model) a
  have hc (v i) : HasDerivAt (c v i) (b v i) 0 := coeff_swap ha x v i
  have hq (i j) : HasDerivAt (fun t => q i j (F t x))
      (h.g a (R i) (basis a j) + h.g a (basis a i) (R j)) 0 := by
    have hs := h.smooth _ ho (E i) (E j) (extend_smooth a _) (extend_smooth a _)
    have e := scalar_velocity ha x (b := q i j) (diff_scalar_on ho hx hs)
    rw [show d (q i j) a (field F x) = _ from compatible_coord h a (field F x) i j] at e
    exact e
  have h0 (v) : D 0 v = ∑ i, A v i := by
    have he := coframe_span hx (D 0 v)
    simp only [coordField, extend_self] at he
    exact he.symm
  have h1 (v) : pullbackDerivative h (F 0) (field F) x v = ∑ i, B v i :=
    mixed_expansion h ha x v
  have ht : ContinuousAt (fun t => F t x) 0 := by
    obtain ⟨I,oi,hz,hf,_⟩ := ha
    have hF := hf.contMDiffAt ((oi.prod isOpen_univ).mem_nhds
      (show (0,x) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))
    exact hF.continuousAt.comp_of_eq (Continuous.prodMk_left x).continuousAt rfl
  have hd (i j) : HasDerivAt (fun t => c v i t * (c w j t * q i j (F t x)))
      (h.g a (B v i) (A w j) + h.g a (A v i) (B w j)) 0 := by
    have e := (hc v i).mul ((hc w j).mul (hq i j))
    have eq : q i j (F 0 x) = h.g a (basis a i) (basis a j) := by
      change q i j a = _
      simp only [q, E, coordField, extend_self]
    simp only [Pi.mul_apply, eq] at e
    convert e using 1
    simp only [A, B, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j
  simp only [Finset.sum_add_distrib] at H
  rw [h1 v, h1 w, h.symm _ (∑ i, B w i), h0 w, h0 v, metric_sum, metric_sum]
  apply H.congr_of_eventuallyEq
  filter_upwards [ht.preimage_mem_nhds (ho.mem_nhds hx)] with t ht'
  have hD (v) : differential (F t) x v = ∑ i, c v i t • E i (F t x) :=
    (coframe_span ht' (D t v)).symm
  rw [hD v, hD w, metric_sum]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [CompactSpace M] in
theorem density_derivative {F : ℝ → M → N} (ha : admissible F) :
    timeD (fun t => energyDensity g h (F t)) 0 = pairingTrace h g (F 0) (field F) := by
  funext x
  let B := fun t v w => h.g (F t x) (differential (F t) x v) (differential (F t) x w)
  let C := fun v w => h.g (F 0 x) (pullbackDerivative h (F 0) (field F) x v)
    (differential (F 0) x w)
  have he := trace_derivative g x 0 B C (metric_variation h ha x)
  exact (he.congr_of_eventuallyEq (f₁ := fun t => energyDensity g h (F t) x)
    (Eventually.of_forall fun _ => density_trace h g x)).deriv

omit [CompactSpace M] in
private theorem continuous_time_zero (u : ℝ → M → ℝ) {I : Set ℝ} (hz : 0 ∈ I)
    (hd : ∀ t ∈ I, ∀ x : M, ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x)) :
    Continuous (timeD u 0) := by
  have hv : ContinuousOn (Function.uncurry (timeD u)) (I ×ˢ (univ : Set M)) :=
    fun p hp => (timeD_smooth (hd p.1 hp.1 p.2)).continuousAt.continuousWithinAt
  exact hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hz,mem_univ _⟩

omit [CompactSpace M] in
theorem pairing_continuous {F : ℝ → M → N} (ha : admissible F) :
    Continuous (pairingTrace h g (F 0) (field F)) := by
  rw [← density_derivative h g ha]
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  let u := fun t => energyDensity g h (F t)
  have hd (t) (ht : t ∈ I) (x : M) :
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t,x) :=
    density_smooth h g ho ht (F := F) hf x
  exact continuous_time_zero u hz hd

theorem first_raw {F : ℝ → M → N} (ha : admissible F) :
    HasDerivAt (fun t => E g h P (F t))
      (integral g P (pairingTrace h g (F 0) (field F))) 0 := by
  rw [← density_derivative h g ha]
  exact energy_derivative h g P ha

theorem first : Specs.IndexGeometry.GEO12.C0404.first := by
  intro M N _ g h P F ha
  refine ⟨finite_slices h g P ha, ?_⟩
  have H := first_raw h g P ha
  rw [parts h g P (smooth_slices ha).self_of_nhds (field_smooth ha)
    (fun _ hx => field_boundary ha hx) (pairing_continuous h g ha)] at H
  exact H

omit [CompactSpace M] in
theorem partial_smooth {u : ℝ → ℝ → M → ℝ} {s : ℝ} {x : M}
    (hu : ContMDiffAt (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => u p.1.1 p.1.2 p.2) ((s,0),x)) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => timeD (u p.1) 0 p.2) (s,x) := by
  let f := fun (p : ℝ × M) (t : ℝ) => u p.1 t p.2
  have hu' : ContMDiffAt (((𝓘(ℝ, ℝ)).prod M.model).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) ((s,x),0) := by
    have hq : ContMDiffAt (((𝓘(ℝ, ℝ)).prod M.model).prod 𝓘(ℝ, ℝ))
        (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod M.model) ∞
        (fun p : (ℝ × M) × ℝ => ((p.1.1,p.2),p.1.2)) ((s,x),0) :=
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd).prodMk
        (contMDiffAt_snd.comp _ contMDiffAt_fst)
    exact hu.comp_of_eq hq rfl
  have hc := hu'.mfderiv_apply (m := ∞) f (fun _ => 0) id (fun _ => 1)
    contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  have he := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (fun _ : ℝ × M => (0 : ℝ)) (fun p => f p 0)
    (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f p) 0) (s,x)
  simp only [id] at hc
  erw [he] at hc
  simp only [mfderiv_eq_fderiv] at hc
  exact hc

def firstDensity (F : ℝ → ℝ → M → N) (s : ℝ) :=
  pairingTrace h g (F s 0) (field (F s))

omit [CompactSpace M] in
theorem firstDensity_smooth {F : ℝ → ℝ → M → N} (ha : admissible₂ F) :
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ (∀ s ∈ I, admissible (F s)) ∧
      ∀ s ∈ I, ∀ x : M, ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (firstDensity h g F)) (s,x) := by
  obtain ⟨I,ho,hz,hf,hb⟩ := ha
  have ha' (s) (hs : s ∈ I) : admissible (F s) := by
    refine ⟨I,ho,hz,?_,fun t ht x hx => (hb s hs t ht x hx).trans (hb s hs 0 hz x hx).symm⟩
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hp => ⟨hs,hp⟩)
  refine ⟨I,ho,hz,ha',?_⟩
  intro s hs x
  let G := fun p : ℝ × ℝ => F p.1 p.2
  have hq : ContMDiffOn (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod M.model)
      ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod M.model)) ∞
      (fun p : (ℝ × ℝ) × M => (p.1.1,p.1.2,p.2)) ((I ×ˢ I) ×ˢ univ) :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  have hG : ContMDiffOn (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod M.model) N.model ∞
      (Function.uncurry G) ((I ×ˢ I) ×ˢ univ) :=
    hf.comp hq (fun _ hp => ⟨hp.1.1,hp.1.2,hp.2⟩)
  have e := density_smooth (K := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) h g (ho.prod ho) (show (s,0) ∈ I ×ˢ I from ⟨hs,hz⟩) hG x
  apply (partial_smooth (u := fun r t => energyDensity g h (F r t)) e).congr_of_eventuallyEq
  filter_upwards [(ContinuousAt.preimage_mem_nhds (continuousAt_fst (p := (s,x)))
    (ho.mem_nhds hs))] with p hp
  exact congrFun (density_derivative h g (ha' p.1 hp)).symm p.2

theorem mixed_derivative {F : ℝ → ℝ → M → N} (ha : admissible₂ F) :
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => E g h P (F s t)) 0) ∧
    HasDerivAt (fun s => deriv (fun t => E g h P (F s t)) 0)
      (integral g P (timeD (firstDensity h g F) 0)) 0 := by
  obtain ⟨I,ho,hz,ha',hd⟩ := firstDensity_smooth h g ha
  have ht (s) (hs : s ∈ I) := first_raw h g P (ha' s hs)
  constructor
  · filter_upwards [ho.mem_nhds hz] with s hs using (ht s hs).differentiableAt
  have hv : ContinuousOn (Function.uncurry (timeD (firstDensity h g F))) (I ×ˢ (univ : Set M)) :=
    fun p hp => (timeD_smooth (hd p.1 hp.1 p.2)).continuousAt.continuousWithinAt
  apply (integral_derivative g P (u := firstDensity h g F) ho hz
    (fun s hs => pairing_continuous h g (ha' s hs)) hv
    (fun s hs x => time_hasDerivAt (hd s hs x))).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with s hs using (ht s hs).deriv

def derivativeLinear (f : M → N) (W : MapEnergy.Along f) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent N (f x) :=
  let a := f x
  let c := fun y => components a (f y) (W y)
  let L := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse
  (L.comp (mfderiv M.model 𝓘(ℝ, Model N) c x)).toLinearMap +
    (leviLinear h (diff_extend (W x))).comp (differential f x).toLinearMap

omit [CompactSpace M] in
theorem pairing_orthonormal (f : M → N) (W : MapEnergy.Along f) (x : M)
    (e : Frame M x) (he : gram g x e = 1) :
    pairingTrace h g f W x =
      ∑ i, h.g (f x) (pullbackDerivative h f W x (e i)) (differential f x (e i)) :=
  trace_orthonormal g x ((h.g (f x)).compl₁₂ (derivativeLinear h f W x)
    (differential f x).toLinearMap) e he

def mixedTerm (F : ℝ → ℝ → M → N) (x : M) (v : Tangent M x) (s : ℝ) :=
  h.g (F s 0 x) (pullbackDerivative h (F s 0) (field (F s)) x v)
    (differential (F s 0) x v)

def variationTerm (u : M → N) (V W A : MapEnergy.Along u) (x : M) (v : Tangent M x) :=
  h.g (u x) (pullbackDerivative h u A x v) (differential u x v) +
    (h.g (u x) (pullbackDerivative h u V x v) (pullbackDerivative h u W x v) -
      rm h (u x) (V x) (differential u x v) (differential u x v) (W x))

theorem hessian_of_mixed_terms {F : ℝ → ℝ → M → N} (ha : admissible₂ F)
    (hf : harmonic g h (F 0 0)) (e : ∀ x, Frame M x) (he : ∀ x, gram g x (e x) = 1)
    (A : MapEnergy.Along (F 0 0)) (hs : AlongOn (F 0 0) univ A)
    (hb : ∀ x ∈ M.model.boundary M, A x = 0)
    (hd : ∀ x v, HasDerivAt (mixedTerm h F x v)
      (variationTerm h (F 0 0) (field (fun r => F r 0)) (field (F 0)) A x v) 0) :
    HasDerivAt (fun s => deriv (fun t => E g h P (F s t)) 0)
      (integral g P (indexDensity h (F 0 0) (field (fun s => F s 0)) (field (F 0)) e)) 0 := by
  let J := indexDensity h (F 0 0) (field (fun s => F s 0)) (field (F 0)) e
  let U := pairingTrace h g (F 0 0) A
  have eq : timeD (firstDensity h g F) 0 = fun x => U x + J x := by
    funext x
    have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd x (e x i)
    have hq : (fun s => firstDensity h g F s x) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => ∑ i, mixedTerm h F x (e x i) s) :=
      Eventually.of_forall fun s => pairing_orthonormal h g _ _ x _ (he x)
    refine (H.congr_of_eventuallyEq hq).deriv.trans ?_
    unfold U J variationTerm indexDensity
    rw [Finset.sum_add_distrib, pairing_orthonormal h g _ _ x _ (he x)]
  obtain ⟨I,_,hz,_,hw⟩ := firstDensity_smooth h g ha
  have hv := continuous_time_zero (firstDensity h g F) hz hw
  have hu := harmonic_trace_continuous h g hf hs
  have hj : Continuous J := by
    apply (hv.sub hu).congr
    intro x
    rw [Pi.sub_apply, eq]
    exact add_sub_cancel_left _ _
  have H := (mixed_derivative h g P ha).2
  rw [eq, integral_add_continuous g P hu hj, harmonic_parts h g P hf hs hb, zero_add] at H
  exact H

section Covariant
variable {G : ℝ → M → N} {x : M}
  {S T : ∀ s, Tangent N (G s x)} {a b : Tangent N (G 0 x)}

def HasCovD (G : ℝ → M → N) (x : M) (S : ∀ s, Tangent N (G s x))
    (a : Tangent N (G 0 x)) : Prop :=
  ∀ (U : Set N), IsOpen U → G 0 x ∈ U → ∀ Z : TangentField N, VectorFieldOn N U Z →
    HasDerivAt (fun s => h.g (G s x) (S s) (Z (G s x)))
      (h.g (G 0 x) a (Z (G 0 x)) +
        h.g (G 0 x) (S 0) (leviCivita h Z (G 0 x) (field G x))) 0

variable {h}
omit [CompactSpace M] in
theorem HasCovD.unique (hs : HasCovD h G x S a) (ht : HasCovD h G x S b) : a = b := by
  apply metric_ext h
  intro i
  have e := (hs _ (isOpen_extChartAt_source _) (mem_extChartAt_source _)
    _ (extend_smooth (G 0 x) (basis (G 0 x) i))).unique
    (ht _ (isOpen_extChartAt_source _) (mem_extChartAt_source _)
    _ (extend_smooth (G 0 x) (basis (G 0 x) i)))
  rw [extend_self] at e
  rw [h.symm _ _ a, h.symm _ _ b]
  exact add_right_cancel e

omit [CompactSpace M] in
theorem HasCovD.congr (hs : HasCovD h G x S a) (he : T =ᶠ[𝓝 0] S) :
    HasCovD h G x T a := by
  intro U ho hx Z hz
  rw [he.self_of_nhds]
  apply (hs U ho hx Z hz).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [ht]

omit [CompactSpace M] in
theorem HasCovD.add (hs : HasCovD h G x S a) (ht : HasCovD h G x T b) :
    HasCovD h G x (fun t => S t + T t) (a + b) := by
  intro U ho hx Z hz
  have e := (hs U ho hx Z hz).add (ht U ho hx Z hz)
  simp only [map_add, LinearMap.add_apply]
  rw [add_add_add_comm]
  exact e

omit [CompactSpace M] in
theorem HasCovD.smul (hs : HasCovD h G x S a) {r : ℝ → ℝ} {d : ℝ} (hr : HasDerivAt r d 0) :
    HasCovD h G x (fun t => r t • S t) (d • S 0 + r 0 • a) := by
  intro U ho hx Z hz
  have e := hr.mul (hs U ho hx Z hz)
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [add_assoc, ← mul_add]
  exact e

omit [CompactSpace M] in
theorem covD_sum {ι : Type} [Fintype ι] (S : ι → ∀ s, Tangent N (G s x))
    (A : ι → Tangent N (G 0 x)) (hs : ∀ i, HasCovD h G x (S i) (A i)) :
    HasCovD h G x (fun t => ∑ i, S i t) (∑ i, A i) := by
  intro U ho hx Z hz
  have e := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hs i U ho hx Z hz
  simp only [Finset.sum_add_distrib] at e
  simp only [map_sum, LinearMap.sum_apply]
  exact e

variable (h)
omit [CompactSpace M] in
theorem covD_pull (ha : admissible G) {V : Set N} (hv : IsOpen V) (hy : G 0 x ∈ V)
    {Y : TangentField N} (hY : VectorFieldOn N V Y) :
    HasCovD h G x (fun t => Y (G t x)) (leviCivita h Y (G 0 x) (field G x)) := by
  intro U ho hx Z hz
  let B := V ∩ U ∩ (extChartAt N.model (G 0 x)).source
  have hb : IsOpen B := (hv.inter ho).inter (isOpen_extChartAt_source _)
  have hp : G 0 x ∈ B := ⟨⟨hy,hx⟩,mem_extChartAt_source _⟩
  have h1 : VectorFieldOn N B Y := hY.mono (inter_subset_left.trans inter_subset_left)
  have h2 : VectorFieldOn N B Z := hz.mono (inter_subset_left.trans inter_subset_right)
  have e := scalar_velocity ha x (diff_scalar_on hb hp (h.smooth B hb _ _ h1 h2))
  have q := compatible N h B hb _ Y Z
    ((extend_smooth (G 0 x) (field G x)).mono inter_subset_right) h1 h2 _ hp
  simp only [nabla, extend_self] at q
  rw [q] at e
  exact e

omit [CompactSpace M] in
theorem covD_push (ha : admissible G) (x : M) (v : Tangent M x) :
    HasCovD h G x (fun t => differential (G t) x v)
      (pullbackDerivative h (G 0) (field G) x v) := by
  let y := G 0 x
  let c := fun i t => coframe y i (G t x) (differential (G t) x v)
  let E := coordField y
  let S := fun i t => c i t • E i (G t x)
  let B := fun i => d (coeff (G 0) (field G) y i) x v • E i y +
      c i 0 • leviCivita h (E i) y (field G x)
  have hs (i) : HasCovD h G x (S i) (B i) :=
    (covD_pull h ha (isOpen_extChartAt_source _) (mem_extChartAt_source _)
      (extend_smooth y (basis y i))).smul (coeff_swap ha x v i)
  have e : pullbackDerivative h (G 0) (field G) x v = ∑ i, B i := by
    simpa only [B,E,c,y,coordField,extend_self] using mixed_expansion h ha x v
  rw [e]
  apply (covD_sum S B hs).congr
  obtain ⟨I,oi,hz,hf,_⟩ := ha
  have hF := hf.contMDiffAt ((oi.prod isOpen_univ).mem_nhds
    (show (0,x) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))
  have ht : ContinuousAt (fun t => G t x) 0 :=
    hF.continuousAt.comp_of_eq (Continuous.prodMk_left x).continuousAt rfl
  filter_upwards [ht.preimage_mem_nhds ((isOpen_extChartAt_source (I := N.model) y).mem_nhds
    (mem_extChartAt_source y))] with t ht'
  exact (coframe_span ht' (differential (G t) x v)).symm

omit [CompactSpace M] in
theorem curve_continuous (ha : admissible G) (x : M) : ContinuousAt (fun t => G t x) 0 := by
  obtain ⟨I,oi,hz,hf,_⟩ := ha
  have hF := hf.contMDiffAt ((oi.prod isOpen_univ).mem_nhds
    (show (0,x) ∈ I ×ˢ (univ : Set M) from ⟨hz,mem_univ _⟩))
  exact hF.continuousAt.comp_of_eq (Continuous.prodMk_left x).continuousAt rfl

omit [CompactSpace M] in
theorem pair_push (ha : admissible G) (hs : HasCovD h G x S a) (v : Tangent M x) :
    HasDerivAt (fun t => h.g (G t x) (S t) (differential (G t) x v))
      (h.g (G 0 x) a (differential (G 0) x v) +
       h.g (G 0 x) (S 0) (pullbackDerivative h (G 0) (field G) x v)) 0 := by
  let y := G 0 x
  let E := coordField y
  let c := fun i t => coframe y i (G t x) (differential (G t) x v)
  let d' := fun i => d (coeff (G 0) (field G) y i) x v
  let Z := fun i => leviCivita h (E i) y (field G x)
  have he (i) : HasDerivAt (fun t => c i t * h.g (G t x) (S t) (E i (G t x)))
      (h.g y a (c i 0 • basis y i) +
        h.g y (S 0) (d' i • basis y i + c i 0 • Z i)) 0 := by
    have hb := hs _ (isOpen_extChartAt_source y) (mem_extChartAt_source y)
      (E i) (extend_smooth y _)
    have hc : HasDerivAt (c i) (d' i) 0 := coeff_swap ha x v i
    have e := hc.mul hb
    have e0 : E i (G 0 x) = basis y i := extend_self y _
    simp only [e0] at e
    convert e using 1
    change _ = d' i * h.g y (S 0) (basis y i) + c i 0 * (h.g y a (basis y i) + h.g y (S 0) (Z i))
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hp := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib, ← map_sum, ← map_sum] at hp
  have e0 : (∑ i, c i 0 • basis y i) = differential (G 0) x v := by
    simp only [c, y, coframe_center]
    exact (basis _).sum_repr _
  rw [e0, ← mixed_expansion h ha x v] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [(curve_continuous ha x).preimage_mem_nhds
    ((isOpen_extChartAt_source (I := N.model) y).mem_nhds (mem_extChartAt_source y))] with t ht
  have eq : differential (G t) x v = ∑ i, c i t • E i (G t x) :=
    (coframe_span ht (differential (G t) x v)).symm
  rw [eq, map_sum]
  simp only [map_smul, smul_eq_mul]

end Covariant

abbrev Family (G : ℝ → M → N) := ∀ t, MapEnergy.Along (G t)

section Family
variable {G : ℝ → M → N} (W : Family G)

def compF (a : N) (i : Fin N.dim) (t : ℝ) := coeff (G t) (W t) a i

def JointAlong : Prop := ∀ (a : N) (i : Fin N.dim) (x : M), x ∈ patch (G 0) a →
  ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (compF W a i)) (0,x)

def targetDerivative (h : RiemannianMetric N) (G : ℝ → M → N) (Z : TangentField N) :
    MapEnergy.Along (G 0) := fun x => leviCivita h Z (G 0 x) (field G x)

def localAcceleration (a : N) : MapEnergy.Along (G 0) := fun x =>
  ∑ i, timeD (compF W a i) 0 x • coordField a i (G 0 x) +
    ∑ i, compF W a i 0 x • targetDerivative h G (coordField a i) x

def acceleration : MapEnergy.Along (G 0) := fun x => localAcceleration h W (G 0 x) x

omit [CompactSpace M] in
theorem acceleration_covD (ha : admissible G) (hw : JointAlong W)
    {a : N} {x : M} (hx : x ∈ patch (G 0) a) :
    HasCovD h G x (fun s => W s x) (localAcceleration h W a x) := by
  have hy : G 0 x ∈ (extChartAt N.model a).source := hx
  let B := fun i => timeD (compF W a i) 0 x • coordField a i (G 0 x) +
    compF W a i 0 x • targetDerivative h G (coordField a i) x
  let S := fun i t => compF W a i t x • coordField a i (G t x)
  have e (i) : HasCovD h G x (S i) (B i) :=
    (covD_pull h ha (isOpen_extChartAt_source a) hy (extend_smooth a (basis a i))).smul
      (time_hasDerivAt (hw a i x hx))
  rw [localAcceleration, ← Finset.sum_add_distrib]
  apply (covD_sum S B e).congr
  filter_upwards [(curve_continuous ha x).preimage_mem_nhds
    ((isOpen_extChartAt_source (I := N.model) a).mem_nhds hy)] with t ht
  exact (coframe_span ht (W t x)).symm

omit [CompactSpace M] in
theorem acceleration_local (ha : admissible G) (hw : JointAlong W)
    {a : N} {x : M} (hx : x ∈ patch (G 0) a) :
    acceleration h W x = localAcceleration h W a x :=
  (acceleration_covD h W ha hw (patch_self (G 0) x)).unique (acceleration_covD h W ha hw hx)

omit [CompactSpace M] in
theorem target_expansion {a : N} {Z : TangentField N}
    (hz : VectorFieldOn N (extChartAt N.model a).source Z)
    {x : M} (hx : x ∈ patch (G 0) a) :
    targetDerivative h G Z x =
      ∑ i, coeff (G 0) (field G) a i x • pull (G 0) (nabla h (coordField a i) Z) x := by
  let L := leviLinear h (diff_of_smooth (isOpen_extChartAt_source a)
    (show G 0 x ∈ (extChartAt N.model a).source from hx) hz)
  change L (field G x) = _
  conv_lhs => rw [along_expansion hx (field G)]
  simp only [map_sum, map_smul]
  rfl

omit [CompactSpace M] in
theorem field_coeff (ha : admissible G) (a : N) (i : Fin N.dim) :
    ScalarOn M (patch (G 0) a) (coeff (G 0) (field G) a i) :=
  (field_smooth ha a i).mono (fun x hx => ⟨mem_univ _,hx⟩)

omit [CompactSpace M] in
theorem target_smooth (ha : admissible G) {a : N} {Z : TangentField N}
    (hz : VectorFieldOn N (extChartAt N.model a).source Z) :
    AlongOn (G 0) (patch (G 0) a) (targetDerivative h G Z) := by
  have hf := (smooth_slices ha).self_of_nhds
  have ho := isOpen_extChartAt_source (I := N.model) a
  let Y := fun i => pull (G 0) (nabla h (coordField a i) Z)
  have hr (i) : AlongOn (G 0) (patch (G 0) a) (Y i) :=
    along_pull hf ho (fun _ h => h) (nabla_smooth h ho (extend_smooth a _) hz)
  have he := along_sum Finset.univ _ (fun i => (hr i).smul (field_coeff ha a i))
  intro b i
  apply (he b i).congr
  intro x hx
  apply congrArg (coframe b i (G 0 x))
  erw [Finset.sum_apply]
  exact target_expansion h hz hx.1

omit [CompactSpace M] in
theorem dot_smooth (hw : JointAlong W) (a : N) (i : Fin N.dim) :
    ScalarOn M (patch (G 0) a) (timeD (compF W a i) 0) := by
  intro x hx
  exact ((timeD_smooth (hw a i x hx)).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

omit [CompactSpace M] in
theorem comp_smooth (hw : JointAlong W) (a : N) (i : Fin N.dim) :
    ScalarOn M (patch (G 0) a) (compF W a i 0) := by
  intro x hx
  exact ((hw a i x hx).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

omit [CompactSpace M] in
theorem accel_expansion (ha : admissible G) (hw : JointAlong W)
    {a : N} {x : M} (hx : x ∈ patch (G 0) a) :
    acceleration h W =ᶠ[𝓝 x]
      ∑ i, (timeD (compF W a i) 0 • pull (G 0) (coordField a i) +
        compF W a i 0 • targetDerivative h G (coordField a i)) := by
  filter_upwards [(patch_open (smooth_slices ha).self_of_nhds a).mem_nhds hx] with y hy
  rw [acceleration_local h W ha hw hy, localAcceleration, ← Finset.sum_add_distrib]
  erw [Finset.sum_apply]
  rfl

omit [CompactSpace M] in
theorem accel_smooth (ha : admissible G) (hw : JointAlong W) :
    AlongOn (G 0) univ (acceleration h W) := by
  intro a j
  have hf := (smooth_slices ha).self_of_nhds
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hE (i) : VectorFieldOn N (extChartAt N.model a).source (coordField a i) :=
    extend_smooth a _
  have hY (i) : AlongOn (G 0) (patch (G 0) a) (pull (G 0) (coordField a i)) :=
    along_pull hf ho (fun _ h => h) (hE i)
  have he := along_sum Finset.univ _ (fun i =>
    ((hY i).smul (dot_smooth W hw a i)).add
      ((target_smooth h ha (hE i)).smul (comp_smooth W hw a i)))
  apply ((he a j).mono (show univ ∩ patch (G 0) a ⊆ patch (G 0) a ∩ patch (G 0) a
    from fun _ hx => ⟨hx.2,hx.2⟩)).congr
  intro x hx
  exact congrArg (coframe a j (G 0 x)) (accel_expansion h W ha hw hx.2).self_of_nhds

omit [CompactSpace M] in
theorem accel_boundary (ha : admissible G) (hw : JointAlong W)
    (hb : ∀ᶠ s in 𝓝 0, ∀ x ∈ M.model.boundary M, W s x = 0) :
    ∀ x ∈ M.model.boundary M, acceleration h W x = 0 := by
  intro x hx
  apply (acceleration_covD h W ha hw (patch_self (G 0) x)).unique
  intro U ho hy Z hz
  simp only [hb.self_of_nhds x hx, map_zero, LinearMap.zero_apply, add_zero]
  apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hb] with s hs
  rw [hs x hx, map_zero, LinearMap.zero_apply]
end Family

section Commutator
variable {G : ℝ → M → N} {x : M}

omit [CompactSpace M] in
theorem commute_pull (ha : admissible G) (X : TangentField M)
    {Z : TangentField N} (hz : VectorFieldOn N (extChartAt N.model (G 0 x)).source Z)
    (w : Tangent N (G 0 x)) :
    ∃ b, HasCovD h G x (fun t => alongD (G t) h X (pull (G t) Z) x) b ∧
      h.g (G 0 x) (b - alongD (G 0) h X (targetDerivative h G Z) x) w =
        rm h (G 0 x) (field G x) (push (G 0) X x) (Z (G 0 x)) w := by
  let a := G 0 x
  let E := coordField a
  let Y := fun i => nabla h (E i) Z
  let u := fun i t => coeff (G t) (push (G t) X) a i x
  let c := coeff (G 0) (field G) a
  let r := fun i => act X (c i) x
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hy := mem_extChartAt_source (I := N.model) a
  have hE (i) : VectorFieldOn N (extChartAt N.model a).source (E i) := extend_smooth a _
  have hY (i) : VectorFieldOn N (extChartAt N.model a).source (Y i) :=
    nabla_smooth h ho (hE i) hz
  have hf := (smooth_slices ha).self_of_nhds
  have hx : x ∈ patch (G 0) a := patch_self _ _
  have hp := patch_open hf a
  let B := fun i => r i • Y i a + u i 0 • targetDerivative h G (Y i) x
  have hd (i) : HasCovD h G x (fun t => u i t • Y i (G t x)) (B i) :=
    (covD_pull h ha ho hy (hY i)).smul (coeff_swap ha x (X x) i)
  refine ⟨∑ i, B i, ?_, ?_⟩
  · apply (covD_sum _ B hd).congr
    filter_upwards [smooth_slices ha, (curve_continuous ha x).preimage_mem_nhds
      (ho.mem_nhds hy)] with t ht ht'
    exact alongD_pull_expansion h ht ho ht' (a := a) ht' hz X
  have he : targetDerivative h G Z =ᶠ[𝓝 x] ∑ i, c i • pull (G 0) (Y i) := by
    filter_upwards [hp.mem_nhds hx] with y hm
    erw [Finset.sum_apply]
    exact target_expansion h hz hm
  have hv (i) : AlongOn (G 0) (patch (G 0) a) (pull (G 0) (Y i)) :=
    along_pull hf ho (fun _ hy => hy) (hY i)
  have H : alongD (G 0) h X (targetDerivative h G Z) x =
      (∑ i, r i • Y i a) + ∑ i, ∑ j, c i x • u j 0 • nabla h (E j) (Y i) a := by
    rw [alongD_sum_smul h hf hp hx c _ (field_coeff ha a) hv he, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [alongD_pull_expansion h hf ho hy hx (hY i), Finset.smul_sum]
    rfl
  have K : ∑ i, B i =
      (∑ i, r i • Y i a) + ∑ i, ∑ j, u i 0 • c j x • nabla h (E j) (Y i) a := by
    unfold B
    rw [Finset.sum_add_distrib]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [target_expansion h (hY i) hx, Finset.smul_sum]
    rfl
  have q (i j) : h.g a (nabla h (E j) (Y i) a - nabla h (E i) (Y j) a) w =
      rm h a (basis a j) (basis a i) (Z a) w := by
    have L := representsCurvature N h _ ho (E j) (E i) Z (hE j) (hE i) hz a hy w
    have h0 : nabla h (bracket (E j) (E i)) Z a = 0 := by
      let D := leviLinear h (diff_of_smooth ho hy hz)
      change D (bracket (E j) (E i) a) = 0
      unfold E coordField
      rw [bracket_extend a _ _ a hy, map_zero]
    rw [curvature, h0, sub_zero] at L
    simpa only [Y, E, coordField, extend_self] using L
  rw [H, K, add_sub_add_left_eq_sub]
  rw [Finset.sum_comm (f := fun i j => c i x • u j 0 • nabla h (E j) (Y i) a)]
  rw [rm_second_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rm_first_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (c j x), ← smul_sub, ← smul_sub, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, q]
  rfl

set_option maxHeartbeats 600000 in
omit [CompactSpace M] in
theorem commute_family (ha : admissible G) (X : TangentField M)
    (W : Family G) (hw : JointAlong W) (hs : ∀ᶠ s in 𝓝 0, AlongOn (G s) univ (W s))
    (w : Tangent N (G 0 x)) :
    ∃ b, HasCovD h G x (fun t => alongD (G t) h X (W t) x) b ∧
      h.g (G 0 x) (b - alongD (G 0) h X (acceleration h W) x) w =
        rm h (G 0 x) (field G x) (push (G 0) X x) (W 0 x) w := by
  let a := G 0 x
  let E := coordField a
  let c := compF W a
  let r := fun i => timeD (c i) 0
  let Y := fun i => pull (G 0) (E i)
  let Z := fun i => targetDerivative h G (E i)
  let L := fun i t => alongD (G t) h X (pull (G t) (E i)) x
  have ho := isOpen_extChartAt_source (I := N.model) a
  have hy := mem_extChartAt_source (I := N.model) a
  have hE (i) : VectorFieldOn N (extChartAt N.model a).source (E i) := extend_smooth a _
  have hf := (smooth_slices ha).self_of_nhds
  have hx : x ∈ patch (G 0) a := patch_self _ _
  have hp := patch_open hf a
  have hY (i) : AlongOn (G 0) (patch (G 0) a) (Y i) :=
    along_pull hf ho (fun _ h => h) (hE i)
  have hZ (i) : AlongOn (G 0) (patch (G 0) a) (Z i) := target_smooth h ha (hE i)
  have hL (i) : ∃ b, HasCovD h G x (L i) b ∧
      h.g a (b - alongD (G 0) h X (Z i) x) w =
        rm h a (field G x) (push (G 0) X x) (basis a i) w := by
    have H := commute_pull h ha X (x := x) (hE i) w
    have e : E i (G 0 x) = basis a i := extend_self a _
    rw [e] at H
    exact H
  choose b hb hR using hL
  let S := fun i t => act X (c i t) x • E i (G t x) + c i t x • L i t
  let B := fun i => (act X (r i) x • E i a + act X (c i 0) x • Z i x) +
    (r i x • L i 0 + c i 0 x • b i)
  have hd (i) : HasCovD h G x (S i) (B i) := by
    have ht : HasDerivAt (fun t => act X (c i t) x) (act X (r i) x) 0 :=
      scalar_swap (hw a i x hx) (X x)
    exact ((covD_pull h ha ho hy (hE i)).smul ht).add
      ((hb i).smul (time_hasDerivAt (hw a i x hx)))
  refine ⟨∑ i, B i, ?_, ?_⟩
  · apply (covD_sum S B hd).congr
    filter_upwards [smooth_slices ha, hs, (curve_continuous ha x).preimage_mem_nhds
      (ho.mem_nhds hy)] with t ht hwt ht'
    exact alongD_expand h ht isOpen_univ (mem_univ x) hwt (a := a) ht' X
  let A := fun i => r i • Y i + c i 0 • Z i
  have hA (i) : AlongOn (G 0) (patch (G 0) a) (A i) :=
    ((hY i).smul (dot_smooth W hw a i)).add ((hZ i).smul (comp_smooth W hw a i))
  have eq : acceleration h W =ᶠ[𝓝 x] ∑ i, A i := accel_expansion h W ha hw hx
  erw [alongD_congr h X eq, alongD_sum h _ A hf hp hx hA X, ← Finset.sum_sub_distrib,
    map_sum, LinearMap.sum_apply, rm_third_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ScalarOn M (patch (G 0) a) (r i) := dot_smooth W hw a i
  have h2 : ScalarOn M (patch (G 0) a) (c i 0) := comp_smooth W hw a i
  have he : B i - alongD (G 0) h X (A i) x =
      c i 0 x • (b i - alongD (G 0) h X (Z i) x) := by
    unfold A B
    rw [alongD_add h hf hp hx ((hY i).smul h1) ((hZ i).smul h2),
      alongD_smul h hf hp hx h1 (hY i), alongD_smul h hf hp hx h2 (hZ i), smul_sub]
    change (act X (r i) x • Y i x + act X (c i 0) x • Z i x) +
      (r i x • alongD (G 0) h X (Y i) x + c i 0 x • b i) - _ = _
    abel
  rw [he, map_smul, LinearMap.smul_apply, hR]
  rfl

omit [CompactSpace M] in
theorem term_derivative (ha : admissible G) (W : Family G) (hw : JointAlong W)
    (hs : ∀ᶠ s in 𝓝 0, AlongOn (G s) univ (W s)) (x : M) (v : Tangent M x) :
    HasDerivAt (fun s => h.g (G s x) (pullbackDerivative h (G s) (W s) x v)
      (differential (G s) x v))
      (variationTerm h (G 0) (field G) (W 0) (acceleration h W) x v) 0 := by
  let X := extend x v
  have ex : X x = v := extend_self _ _
  obtain ⟨b,hb,he⟩ := commute_family h ha X W hw hs (differential (G 0) x v)
  have H := pair_push h ha hb v
  have eq (s) (hf : Smooth M N (G s)) (hW : AlongOn (G s) univ (W s)) :
      pullbackDerivative h (G s) (W s) x v = alongD (G s) h X (W s) x := by
    rw [← pullback_eq h hf isOpen_univ (mem_univ x) hW X, ex]
  have hf := (smooth_slices ha).self_of_nhds
  have eA := pullback_eq h hf isOpen_univ (mem_univ x) (accel_smooth h W ha hw) X
  rw [ex] at eA
  have eX : push (G 0) X x = differential (G 0) x v := by
    unfold push Transport.pushed
    rw [ex]
    rfl
  rw [map_sub, LinearMap.sub_apply, ← eA, eX,
    (curvatureIdentities N h _ _ _ _ _).1] at he
  have H' := H.congr_of_eventuallyEq
    (f₁ := fun s => h.g (G s x) (pullbackDerivative h (G s) (W s) x v)
      (differential (G s) x v)) (by
        filter_upwards [smooth_slices ha,hs] with s h1 h2
        rw [eq s h1 h2])
  unfold variationTerm
  rw [eq 0 hf hs.self_of_nhds, h.symm (G 0 x) (pullbackDerivative h (G 0) (field G) x v)]
  convert H' using 1
  linarith
end Commutator

omit [CompactSpace M] in
theorem admissible_axis {F : ℝ → ℝ → M → N} (ha : admissible₂ F) :
    admissible (fun s => F s 0) := by
  obtain ⟨I,ho,hz,hf,hb⟩ := ha
  refine ⟨I,ho,hz,?_,fun s hs => hb s hs 0 hz⟩
  have e : ContMDiff ((𝓘(ℝ, ℝ)).prod M.model)
      ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod M.model)) ∞
      (fun p : ℝ × M => (p.1, (0 : ℝ), p.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  exact hf.comp e.contMDiffOn (fun _ hp => ⟨hp.1,hz,hp.2⟩)

omit [CompactSpace M] in
theorem joint_field {F : ℝ → ℝ → M → N} (ha : admissible₂ F) :
    JointAlong (G := fun s => F s 0) (fun s => field (F s)) := by
  intro a i x hx
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let b := π ∘ (extChartAt N.model a)
  have hb (y : N) (hy : y ∈ (extChartAt N.model a).source) :
      ContMDiffAt N.model 𝓘(ℝ, ℝ) ∞ b y :=
    π.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' (by simpa using hy))
  have he (y : N) (hy : y ∈ (extChartAt N.model a).source) (w : Tangent N y) :
      d b y w = coframe a i y w := by
    have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (extChartAt N.model a y) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    have hc : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) y :=
      mdifferentiableAt_extChartAt (by simpa using hy)
    unfold d b
    rw [mfderiv_comp_apply y hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have hs := admissible_slices ha
  have haxis := admissible_axis ha
  obtain ⟨I,ho,hz,hf,_⟩ := ha
  have hq : ContMDiffOn (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod M.model)
      ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod M.model)) ∞
      (fun p : (ℝ × ℝ) × M => (p.1.1,p.1.2,p.2)) ((I ×ˢ I) ×ˢ univ) :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  have hG := (hf.comp hq (fun _ hp => ⟨hp.1.1,hp.1.2,hp.2⟩)).contMDiffAt
    (((ho.prod ho).prod isOpen_univ).mem_nhds
      (show ((0,0),x) ∈ (I ×ˢ I) ×ˢ univ from ⟨⟨hz,hz⟩,mem_univ _⟩))
  have hL := (hb (F 0 0 x) hx).comp_of_eq hG rfl
  apply (partial_smooth (u := fun s t => b ∘ F s t) (s := 0) (x := x) hL).congr_of_eventuallyEq
  obtain ⟨K,hk,h0,H,_⟩ := haxis
  have hC := (H.contMDiffAt ((hk.prod isOpen_univ).mem_nhds
    (show (0,x) ∈ K ×ˢ univ from ⟨h0,mem_univ _⟩))).continuousAt
  filter_upwards [(continuousAt_fst (p := (0,x))).eventually hs,
    hC.preimage_mem_nhds ((isOpen_extChartAt_source (I := N.model) a).mem_nhds hx)] with p hp hy
  exact ((scalar_velocity hp p.2 ((hb _ hy).mdifferentiableAt (by simp))).deriv.trans
    (he _ hy _)).symm

theorem second : Specs.IndexGeometry.GEO12.C0404.second := by
  intro M N _ g h P F ha hf e he
  let G := fun s => F s 0
  let W : Family G := fun s => field (F s)
  have hG := admissible_axis ha
  have hW : JointAlong W := joint_field ha
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), AlongOn (G s) univ (W s) :=
    (admissible_slices ha).mono fun _ hm => field_smooth hm
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ M.model.boundary M, W s x = 0 :=
    (admissible_slices ha).mono fun _ hm _ hx => field_boundary hm hx
  exact ⟨(mixed_derivative h g P ha).1, hessian_of_mixed_terms h g P ha hf e he
    (acceleration (G := G) h W) (accel_smooth h W hG hW) (accel_boundary h W hG hW hb)
    (term_derivative h hG W hW hs)⟩

end IndexGeometry.GEO12.C0404
