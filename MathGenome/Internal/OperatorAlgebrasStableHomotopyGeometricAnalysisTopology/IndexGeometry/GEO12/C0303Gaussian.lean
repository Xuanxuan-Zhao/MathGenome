import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Gaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
noncomputable section
open scoped Manifold ContDiff Topology Matrix
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
namespace Gaussian
set_option maxHeartbeats 900000
section Spatial
variable {M : Manifold} {E : SmoothBundle M ℂ} {U : Set M}
  (A : Data E) {f : M → ℂ} {u : Field E}

def direction (f : M → ℂ) (X : TangentField M) (x : M) : ℂ :=
  mfderiv M.model 𝓘(ℝ, ℂ) f x (X x)

theorem direction_smooth (ho : IsOpen U) (hf : ScalarOn M U f)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    ScalarOn M U (direction f X) := by
  intro x hx
  have ht := (hf.contMDiffAt (ho.mem_nhds hx)).contMDiffAt_tangentMap
    (X := (⟨x,X x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).contMDiffAt.comp x
    (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))).contMDiffWithinAt

theorem section_scale (hf : ScalarOn M U f) (hu : E.SectionOn U u) :
    E.SectionOn U (fun z => f z • u z) := by
  intro a i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := by fun_prop
  exact hm.contMDiff.comp_contMDiffOn ((hf.mono inter_subset_left).prodMk_space (hu a i))

theorem section_sum {v : Field E} (hu : E.SectionOn U u) (hv : E.SectionOn U v) :
    E.SectionOn U (fun z => u z + v z) := by
  intro a i
  simp only [map_add,Pi.add_apply]
  exact (hu a i).add (hv a i)

theorem covD_scale (ho : IsOpen U) (hf : ScalarOn M U f) (hu : E.SectionOn U u)
    {x : M} (hx : x ∈ U) (v : Tangent M x) :
    covD A.D (fun z => f z • u z) x v =
      (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x v)) • u x + f x • covD A.D u x v :=
  A.D.leibniz U ho f u hf hu x hx v

theorem covD_add (ho : IsOpen U) {v : Field E} (hu : E.SectionOn U u) (hv : E.SectionOn U v)
    {x : M} (hx : x ∈ U) (w : Tangent M x) :
    covD A.D (fun z => u z + v z) x w = covD A.D u x w + covD A.D v x w := by
  unfold covD
  rw [A.D.add U ho u v hu hv x hx]; rfl

theorem second_scale (ho : IsOpen U) (hf : ScalarOn M U f) (hu : E.SectionOn U u)
    {X : TangentField M} (hX : VectorFieldOn M U X) {x : M} (hx : x ∈ U)
    (v : Tangent M x) :
    covD A.D (bundleNabla A.D X (fun z => f z • u z)) x v =
      (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (direction f X) x v)) • u x +
      direction f X x • covD A.D u x v +
      ((@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x v)) • bundleNabla A.D X u x +
      f x • covD A.D (bundleNabla A.D X u) x v) := by
  have hd := direction_smooth ho hf hX
  have hn : E.SectionOn U (bundleNabla A.D X u) := A.D.smooth U ho _ _ hu hX
  have h₁ := section_scale hd hu
  have h₂ := section_scale hf hn
  have he := A.D.locality U ho (bundleNabla A.D X (fun z => f z • u z)) _
    (A.D.smooth U ho _ _ (section_scale hf hu) hX) (section_sum h₁ h₂)
    (fun z hz => covD_scale A ho hf hu hz (X z)) x hx
  calc
    _ = covD A.D (fun z => direction f X z • u z + f z • bundleNabla A.D X u z) x v := by
      unfold covD
      rw [he]
    _ = _ := by rw [covD_add A ho h₁ h₂ hx, covD_scale A ho hd hu hx,
      covD_scale A ho hf hn hx]


def secondTerm (u : Field E) (x : M) (i j : Fin M.dim) :=
  covD A.D (bundleNabla A.D (coordField x j) u) x (basis x i) -
    covD A.D u x (leviCivita A.g (coordField x j) x (basis x i))

def productTerm (f : M → ℂ) (u : Field E) (x : M) (i j : Fin M.dim) : E.fiber x :=
  let X := coordField x j
  let v := basis x i
  let d₂ := @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (direction f X) x v)
  let d₁ := @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x (leviCivita A.g X x v))
  (d₂ - d₁) • u x + direction f X x • covD A.D u x v +
    (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x v)) • covD A.D u x (basis x j)

theorem secondTerm_scale (ho : IsOpen U) (hf : ScalarOn M U f) (hu : E.SectionOn U u)
    {x : M} (hx : x ∈ U) (i j : Fin M.dim) :
    secondTerm A (fun z => f z • u z) x i j =
      productTerm A f u x i j + f x • secondTerm A u x i j := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source _)
  have hp : x ∈ W := ⟨hx,mem_extChartAt_source _⟩
  have hv : E.SectionOn W u := fun a k =>
    (hu a k).mono (inter_subset_inter_left _ inter_subset_left)
  have hX : VectorFieldOn M W (coordField x j) :=
    (Transport.Native.extend_smooth x (basis x j)).mono inter_subset_right
  unfold secondTerm
  rw [second_scale A hw (hf.mono inter_subset_left) hv hX hp,covD_scale A ho hf hu hx]
  unfold productTerm bundleNabla
  dsimp only
  rw [show coordField x j x = basis x j from Transport.Native.extend_self x _,
    sub_smul,smul_sub]
  abel

def productTrace (f : M → ℂ) (u : Field E) (x : M) : E.fiber x :=
  ∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) • productTerm A f u x i j

theorem L_scale (ho : IsOpen U) (hf : ScalarOn M U f) (hu : E.SectionOn U u)
    {x : M} (hx : x ∈ U) :
    L A (fun z => f z • u z) x = f x • L A u x - productTrace A f u x := by
  let G := fun i j => ((gram A.g x (basis x))⁻¹ i j : ℂ)
  change -(∑ i, ∑ j, G i j • secondTerm A (fun z => f z • u z) x i j) +
    A.V x (f x • u x) =
    f x • (-(∑ i, ∑ j, G i j • secondTerm A u x i j) + A.V x (u x)) -
      (∑ i, ∑ j, G i j • productTerm A f u x i j)
  simp only [secondTerm_scale A ho hf hu hx,smul_add,Finset.sum_add_distrib,map_smul,
    smul_neg,Finset.smul_sum]
  simp_rw [smul_comm (f x) (G _ _)]
  abel


end Spatial

open TensorCalculus Transport.Native
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
  {U : Set M} {f : M → ℝ} {s : Field E} {x : M}

theorem d_complex (hf : DiffScalar x f) (v : Tangent M x) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun z => (f z : ℂ)) x v) = (d f x v : ℂ) := by
  change @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (Complex.ofRealCLM ∘ f) x v) = _
  rw [mfderiv_comp x (Complex.ofRealCLM.mdifferentiableAt) hf,
    ContinuousLinearMap.mfderiv_eq]
  rfl

theorem gradient_pair (g : RiemannianMetric M) (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (show Tangent M x →ₗ[ℝ] ℝ from
    (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap) v

theorem gradient_smooth (g : RiemannianMetric M) (ho : IsOpen U) (hf : ScalarOn M U f) :
    VectorFieldOn M U (gradient g f) := by
  apply smooth_of_metric g ho
  intro B hb hsub Z hz
  simp only [gradient_pair]
  exact directional_smooth hb (hf.mono hsub) hz

theorem real_productTerm (ho : IsOpen U) (hf : ScalarOn M U f) (hx : x ∈ U)
    (s : Field E) (i j : Fin M.dim) :
    productTerm A (fun z => (f z : ℂ)) s x i j =
      (A.g.g x (leviCivita A.g (gradient A.g f) x (basis x i)) (basis x j) : ℂ) • s x +
      (d f x (basis x j) : ℂ) • covD A.D s x (basis x i) +
      (d f x (basis x i) : ℂ) • covD A.D s x (basis x j) := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source _)
  have hp : x ∈ W := ⟨hx,mem_extChartAt_source _⟩
  have hX (k) : VectorFieldOn M W (coordField x k) :=
    (extend_smooth x (basis x k)).mono inter_subset_right
  have he (k) : coordField x k x = basis x k := extend_self x _
  have hd := directional_smooth hw (hf.mono inter_subset_left) (hX j)
  have eq : direction (fun z => (f z : ℂ)) (coordField x j) =ᶠ[𝓝 x]
      fun z => (d f z (coordField x j z) : ℂ) := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact d_complex (diff_scalar_on ho hz hf) _
  have hc := compatible M A.g W hw _ _ _ (hX i) (hX j)
    ((gradient_smooth A.g ho hf).mono inter_subset_left) x hp
  simp only [gradient_pair,nabla,he] at hc
  unfold productTerm
  dsimp only
  have ee : @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (direction (fun z => (f z : ℂ)) (coordField x j)) x (basis x i)) =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun z => (d f z (coordField x j z) : ℂ)) x (basis x i)) := by
    rw [eq.mfderiv_eq]; rfl
  rw [ee,eq.eq_of_nhds,d_complex (diff_scalar_on hw hp hd),
    d_complex (diff_scalar_on ho hx hf),d_complex (diff_scalar_on ho hx hf),hc,he,
    A.g.symm x (basis x j),Complex.ofReal_add,add_sub_cancel_left]


theorem covD_gradient (f : M → ℝ) (s : Field E) (x : M) :
    covD A.D s x (gradient A.g f x) =
      ∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) •
        (d f x (basis x j) : ℂ) • covD A.D s x (basis x i) := by
  change RestrictScalars.addEquiv ℝ ℂ (E.fiber x)
    (A.D.D s x (sharp A.g x (d f x))) = _
  simp only [sharp,map_sum,map_smul,RestrictScalars.addEquiv_map_smul,
    map_mul,mul_smul]
  rfl

theorem L_real_scale (ho : IsOpen U) (hf : ScalarOn M U f) (hs : E.SectionOn U s)
    (hx : x ∈ U) :
    L A (fun z => (f z : ℂ) • s z) x = (f x : ℂ) • L A s x -
      ((Geometry.laplacian A.g f x : ℂ) • s x +
        covD A.D s x (gradient A.g f x) + covD A.D s x (gradient A.g f x)) := by
  have ht : (gram A.g x (basis x))⁻¹ᵀ = (gram A.g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact A.g.symm x _ _
  have hsym (i j) : (gram A.g x (basis x))⁻¹ j i = (gram A.g x (basis x))⁻¹ i j :=
    congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B i j) ht
  have hfc : ScalarOn M U (fun z => (f z : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hf
  rw [L_scale A ho hfc hs hx,covD_gradient]
  unfold productTrace Geometry.laplacian divergence traceMetric
  simp only [real_productTerm A ho hf hx,smul_add,Finset.sum_add_distrib,
    Complex.ofReal_sum,Finset.sum_smul,Complex.ofReal_mul,mul_smul]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]

theorem divergence_scale (g : RiemannianMetric M) {Y Z : TangentField M}
    (hf : DiffScalar x f) (hY : DiffField x Y) (he : Z =ᶠ[𝓝 x] f • Y) :
    divergence g Z x = d f x (Y x) + f x * divergence g Y x := by
  have hn (v : Tangent M x) :
      leviCivita g Z x v = d f x v • Y x + f x • leviCivita g Y x v := by
    have h := (nabla_congr g (extend x v) he).trans
      (nabla_leibniz g hf (diff_extend v) hY)
    simpa only [nabla,act,extend_self] using h
  have hd : d f x (Y x) = ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j *
      (d f x (basis x i) * g.g x (Y x) (basis x j)) := by
    rw [← gradient_pair g f x (Y x)]
    unfold Geometry.gradient sharp
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      ext k l
      exact g.symm x _ _
    have h : (gram g x (basis x))⁻¹ j i = (gram g x (basis x))⁻¹ i j :=
      congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B i j) ht
    rw [h,mul_assoc]
  rw [hd]
  unfold divergence traceMetric
  simp only [hn,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def weightFn (n : ℕ) (t q : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-q / (2*t))

theorem weight_deriv (n : ℕ) (t q : ℝ) :
    HasDerivAt (weightFn n t) (-weightFn n t q / (2*t)) q := by
  have h := (((hasDerivAt_id' q).neg.div_const (2*t)).exp).const_mul
    ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))
  convert h using 1 <;> first | rfl | (simp only [weightFn,Pi.neg_apply]; ring)

theorem d_comp_real (hf : DiffScalar x f) {F : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt F a (f x)) (v : Tangent M x) :
    d (F ∘ f) x v = a * d f x v := by
  unfold d
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr h.differentiableAt) hf,
    mfderiv_eq_fderiv,h.hasFDerivAt.fderiv]
  exact mul_comm _ _

theorem weighted_product (ho : IsOpen U) (hf : ScalarOn M U f) (hs : E.SectionOn U s)
    (hx : x ∈ U) (t : ℝ) (_ht : 0 < t) :
    let h := weightFn M.dim t ∘ f
    let Y := Geometry.gradient A.g f
    L A (fun z => (h z : ℂ) • s z) x =
      (h x : ℂ) • (L A s x + ((1/t : ℝ) : ℂ) • covD A.D s x (Y x) +
        ((divergence A.g Y x/(2*t) - d f x (Y x)/(4*t^2) : ℝ) : ℂ) • s x) := by
  intro h Y
  let F := weightFn M.dim t
  let p := fun z => -h z / (2*t)
  have hw : ContDiff ℝ ∞ F :=
    contDiff_const.mul ((contDiff_id.neg.div_const _).exp)
  have hh : ScalarOn M U h := hw.contMDiff.comp_contMDiffOn hf
  have he : Geometry.gradient A.g h =ᶠ[𝓝 x] p • Y := by
    filter_upwards [ho.mem_nhds hx] with z hz
    apply metric_ext A.g
    intro i
    rw [gradient_pair,Pi.smul_apply',map_smul,smul_eq_mul]
    exact (d_comp_real (diff_scalar_on ho hz hf) (weight_deriv M.dim t (f z)) _).trans
      (by rw [show Y = Geometry.gradient A.g f from rfl,gradient_pair]; rfl)
  have hp : HasDerivAt (fun q => -F q / (2*t)) (-p x / (2*t)) (f x) :=
    (weight_deriv M.dim t (f x)).neg.div_const _
  have hd : DiffScalar x p :=
    (mdifferentiableAt_iff_differentiableAt.mpr hp.differentiableAt).comp x
      (diff_scalar_on ho hx hf)
  have hl : Geometry.laplacian A.g h x =
      -p x / (2*t) * d f x (Y x) + p x * divergence A.g Y x := by
    exact (divergence_scale A.g hd (diff_of_smooth ho hx (gradient_smooth A.g ho hf)) he).trans
      (congrArg (· + p x * divergence A.g Y x) (d_comp_real (diff_scalar_on ho hx hf) hp _))
  have hv : covD A.D s x (Geometry.gradient A.g h x) =
      (p x : ℂ) • covD A.D s x (Y x) := by
    rw [he.eq_of_nhds,Pi.smul_apply']
    exact map_smul (A.D.D s x) (p x) (Y x)
  rw [L_real_scale A ho hh hs hx,hl,hv]
  dsimp only [p]
  push_cast
  module

section Support
variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

def metricForm (g : RiemannianMetric M) (y : M) : X M →L[ℝ] X M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (show X M →ₗ[ℝ] X M →L[ℝ] ℝ from
      { toFun := fun v => (show X M →ₗ[ℝ] ℝ from g.g y v).toContinuousLinearMap
        map_add' := by intro v w; ext u; exact congrArg (fun f : Tangent M y →ₗ[ℝ] ℝ => f u) (map_add (g.g y) v w)
        map_smul' := by intro t v; ext u; exact congrArg (fun f : Tangent M y →ₗ[ℝ] ℝ => f u) (map_smul (g.g y) t v) })

theorem radius_continuous (g : RiemannianMetric M) (y : M) :
    Continuous (radius g y) :=
  ((metricForm g y).continuous.clm_apply continuous_id).sqrt

theorem radius_smul (g : RiemannianMetric M) (y : M) (v : X M) (t : ℝ) :
    radius g y (t • v) = |t| * radius g y v := by
  change Real.sqrt (metricForm g y (t • v) (t • v)) = _
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rfl
theorem tube_open (y : M) : IsOpen {x | tube A N x y} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ht := (N.e y).open_target.mem_nhds hx.1
  have hc := (radius_continuous A.g y).continuousAt.comp
    ((N.e y).continuousOn_symm.continuousAt ht)
  exact inter_mem ht (hc (gt_mem_nhds hx.2))

theorem radius_sq_smooth (g : RiemannianMetric M) (y : M) :
    ContDiff ℝ ∞ (fun v => (radius g y v)^2) := by
  have h : (fun v => (radius g y v)^2) = fun v => metricForm g y v v := by
    funext v
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · change 0 ≤ metricForm g y v v
      simp [hv]
    exact (g.positive y v hv).le
  rw [h]
  exact (metricForm g y).contDiff.clm_apply contDiff_id

def halfSquare (y : M) (z : M) := radius A.g y ((N.e y).symm z) ^ 2 / 2

theorem halfSquare_smooth (y : M) :
    ScalarOn M {z | tube A N z y} (halfSquare A N y) :=
  ((radius_sq_smooth A.g y).div_const 2).contMDiff.comp_contMDiffOn
    ((N.inverse y).mono fun _ hz => hz.1)

theorem halfSquare_exp (y : M) {v : X M} (hv : v ∈ (N.e y).source) :
    halfSquare A N y (N.e y v) = metricForm A.g y v v / 2 := by
  unfold halfSquare radius
  rw [(N.e y).left_inv hv,Real.sq_sqrt]
  · rfl
  by_cases h : v = 0
  · change 0 ≤ metricForm A.g y v v
    simp [h]
  exact (A.g.positive y v h).le

theorem d_halfSquare_exp (y : M) {v : X M} (hv : v ∈ (N.e y).source) (w : X M) :
    d (halfSquare A N y) (N.e y v) (normalDifferential N hv w) =
      metricForm A.g y v w := by
  let B := metricForm A.g y
  have he : halfSquare A N y ∘ N.e y =ᶠ[𝓝 v] fun u => B u u / 2 :=
    ((N.e y).open_source.eventually_mem hv).mono fun u hu => halfSquare_exp A N y hu
  have hf : DiffScalar (N.e y v) (halfSquare A N y) :=
    (((radius_sq_smooth A.g y).div_const 2).contMDiff.contMDiffAt.comp _
      ((N.inverse y).contMDiffAt ((N.e y).open_target.mem_nhds
        ((N.e y).map_source hv)))).mdifferentiableAt (by simp)
  have hd := (B.hasFDerivAt.clm_apply (hasFDerivAt_id v)).mul_const ((2 : ℝ)⁻¹)
  have hm := mfderiv_comp v hf ((normal_differentiable N y).mdifferentiableAt hv)
  simp only [div_eq_mul_inv] at he
  simp only [id_eq] at hd
  rw [mfderiv_eq_fderiv,he.fderiv_eq,hd.fderiv] at hm
  have ha := congrArg (fun D : X M →L[ℝ] ℝ => D w) hm.symm
  refine ha.trans ?_
  change (2 : ℝ)⁻¹ * (B v w + B w v) = B v w
  rw [show B w v = B v w from A.g.symm y _ _]
  ring

theorem gaussian_of_radial (μ : Volume A.g) (y : M) (s : Field E)
    (hs : E.SectionOn {z | tube A N z y} s) (x : M) (hx : tube A N x y)
    (t : ℝ) (ht : 0 < t)
    (hg : Geometry.gradient A.g (halfSquare A N y) x = radialVector A N hx)
    (hl : ∀ b, orthonormal A.g y b →
      Geometry.laplacian A.g (halfSquare A N y) x = (M.dim : ℝ) +
        deriv (fun u : ℝ => Real.log (jac A N y (u • (N.e y).symm x) b)) 1) :
    let r := fun z => radius A.g y ((N.e y).symm z)
    let h := fun z => (4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) *
      Real.exp (-(r z ^ 2) / (4*t))
    L A (fun z => (h z : ℂ) • s z) x =
      (h x : ℂ) • (L A s x + ((1/t : ℝ) : ℂ) • radialOp A N y s x +
        (((M.dim : ℝ)/(2*t) - r x ^ 2/(4*t^2) : ℝ) : ℂ) • s x) := by
  intro r h
  have he : h = weightFn M.dim t ∘ halfSquare A N y := by
    funext z
    simp only [h,r,weightFn,halfSquare,Function.comp_apply]
    congr 2
    ring
  have hn : d (halfSquare A N y) x (radialVector A N hx) = r x ^ 2 := by
    let v := (N.e y).symm x
    have hv := (N.e y).map_target hx.1
    have aux (z : M) (e : N.e y v = z) :
        d (halfSquare A N y) z (e ▸ normalDifferential N hv v) = metricForm A.g y v v := by
      subst z
      exact d_halfSquare_exp A N y hv v
    refine (aux x ((N.e y).right_inv hx.1)).trans ?_
    have hh := halfSquare_exp A N y hv
    rw [(N.e y).right_inv hx.1] at hh
    exact (div_left_inj' (two_ne_zero : (2:ℝ) ≠ 0)).mp hh.symm
  obtain ⟨b,hb⟩ := frame_exists A.g y
  have hw := weighted_product A (tube_open A N y) (halfSquare_smooth A N y) hs hx t ht
  dsimp only at hw
  unfold Geometry.laplacian at hl
  rw [hl b hb,hg,hn,← he] at hw
  rw [hw,(normalGeometry A μ N).formula y s x hx b hb]
  unfold radialFormula
  dsimp only
  push_cast
  module
end Support
section NormalFields
open VectorField
variable {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀) (y : M)

def pushed (F : X M → X M) : TangentField M :=
  mpullback M.model 𝓘(ℝ,X M) (N.e y).symm (fun v => F v)

theorem pushed_exp (F : X M → X M) {v : X M} (hv : v ∈ (N.e y).source) :
    pushed N y F (N.e y v) = normalDifferential N hv (F v) := by
  let D := (normal_differentiable N y).mfderiv hv
  change D.symm.toContinuousLinearMap.inverse (F ((N.e y).symm (N.e y v))) = D (F v)
  rw [(N.e y).left_inv hv,ContinuousLinearMap.inverse_equiv]
  rfl

theorem flat_smooth {F : X M → X M} (hF : ContDiff ℝ ∞ F) (p : X M) :
    ContMDiffAt 𝓘(ℝ,X M) (𝓘(ℝ,X M).prod 𝓘(ℝ,X M)) ∞
      (fun q => (⟨q,F q⟩ : TangentBundle 𝓘(ℝ,X M) (X M))) p :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr hF.contDiffAt

theorem pushed_smooth {F : X M → X M} (hF : ContDiff ℝ ∞ F) :
    VectorFieldOn M (N.e y).target (pushed N y F) := by
  intro z hz
  have hi := (N.inverse y).contMDiffAt ((N.e y).open_target.mem_nhds hz)
  exact ((flat_smooth hF _).mpullback_vectorField_preimage hi
    ⟨(normal_differentiable N y).symm.mfderiv hz,rfl⟩ (by simp)).contMDiffWithinAt

abbrev euler := pushed N y id
abbrev parallelCoord (w : X M) := pushed N y (fun _ => w)

theorem radial_bracket (w : X M) {z : M} (hz : z ∈ (N.e y).target) :
    bracket (parallelCoord N y w) (euler N y) z = parallelCoord N y w z := by
  have hi := (N.inverse y).contMDiffAt ((N.e y).open_target.mem_nhds hz)
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  refine (mpullback_mlieBracket
    ((flat_smooth (contDiff_const (c := w)) _).mdifferentiableAt (by simp))
    ((flat_smooth (M := M) contDiff_id _).mdifferentiableAt (by simp)) hi
    (by simp)).symm.trans ?_
  have ee : mlieBracket 𝓘(ℝ,X M) (fun _ => w) (fun p => p) = (fun _ => w) := by
    refine (mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := X M) (V := fun _ => w) (W := fun p => p) (s := univ)).trans ?_
    change lieBracketWithin ℝ (fun _ : X M => w) id univ = fun _ => w
    funext p
    simp [lieBracketWithin]
  exact congrArg (fun V => mpullback M.model 𝓘(ℝ,X M) (N.e y).symm V z) ee

local notation "J" => Geometry.unitInterval

theorem ray_mem {v : X M} (hv : v ∈ (N.e y).source) {t : ℝ} (ht : t ∈ J) :
    t • v ∈ (N.e y).source := by
  rw [N.source] at hv ⊢
  change radius A.g y (t • v) < N.R
  rw [radius_smul,abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2) hv

theorem ray_velocity {v : X M} (hv : v ∈ (N.e y).source)
    {c : ℝ → M} (hc : geodesic A.g c J) (h0 : liftPath c 0 = (y,v))
    {t : ℝ} (ht : t ∈ J) :
    euler N y (c t) = t • velocity c J t := by
  let f : ℝ → X M := fun s => s • v
  have hm := ray_mem N y hv ht
  have he : N.e y ∘ f =ᶠ[𝓝[J] t] c :=
    eventually_mem_nhdsWithin.mono fun s hs => radial_path N y v hc h0 s hs (ray_mem N y hv hs)
  have hf : HasDerivAt f v t := by simpa using! (hasDerivAt_id' t).smul_const v
  have hf' := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
    (hf.differentiableAt.differentiableWithinAt (s := J))
  have ha := mfderiv_comp_mfderivWithin t
    ((normal_differentiable N y).mdifferentiableAt hm) hf' (unitUnique ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at ha
  have hb := he.mfderivWithin_eq_of_mem (I := 𝓘(ℝ,ℝ)) (I' := M.model) ht
  have hw : fderivWithin ℝ f J t 1 = v := hf.hasDerivWithinAt.derivWithin (unitUnique ht)
  have hd : normalDifferential N hm (fderivWithin ℝ f J t 1) = (liftPath c t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace M.model ((N.e y ∘ f) t) =>
      @id (X M) (L (1:ℝ))) (ha.symm.trans hb)
  rw [hw] at hd
  change (show X M from euler N y (c t)) = t • (liftPath c t).2
  unfold euler
  rw [← hd,← radial_path N y v hc h0 t ht hm,pushed_exp N y id hm]
  exact map_smul (normalDifferential N hm) t v

theorem euler_energy {z : M} (hz : z ∈ (N.e y).target) :
    A.g.g z (euler N y z) (euler N y z) = 2 * halfSquare A N y z := by
  let v := (N.e y).symm z
  have hv := (N.e y).map_target hz
  obtain ⟨c,hc,h0,h1⟩ := path_exists N y v hv
  have ht : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  let en := fun p : State M => A.g.g p.1 p.2 p.2
  have he : en (liftPath c 1) = en (liftPath c 0) := energy_constant hc ht
  rw [h0] at he
  have h : A.g.g (c 1) (euler N y (c 1)) (euler N y (c 1)) = metricForm A.g y v v := by
    rw [ray_velocity N y hv hc h0 ht,one_smul]
    exact he
  rw [h1] at h
  have hh := halfSquare_exp A N y hv
  have eq : N.e y v = z := (N.e y).right_inv hz
  rw [← eq]
  rw [h,hh]
  ring

theorem euler_pair (w : X M) {v : X M} (hv : v ∈ (N.e y).source) :
    let z := N.e y v
    let W := parallelCoord N y w
    let R := euler N y
    A.g.g z (R z) (leviCivita A.g W z (R z) + W z) = metricForm A.g y v w := by
  intro z W R
  have hz := (N.e y).map_source hv
  have ho := (N.e y).open_target
  have hw : VectorFieldOn M (N.e y).target W := pushed_smooth N y contDiff_const
  have hr : VectorFieldOn M (N.e y).target R := pushed_smooth N y contDiff_id
  have he : (fun a => A.g.g a (R a) (R a)) =ᶠ[𝓝 z] fun a => 2 * halfSquare A N y a :=
    (ho.eventually_mem hz).mono fun a ha => euler_energy N y ha
  have ht := torsionFree M A.g _ ho W R hw hr z hz
  rw [show bracket W R z = W z from radial_bracket N y w hz] at ht
  have hh := compatible M A.g _ ho W R R hw hr hr z hz
  have hf : ScalarOn M (N.e y).target (halfSquare A N y) :=
    ((radius_sq_smooth A.g y).div_const 2).contMDiff.comp_contMDiffOn (N.inverse y)
  have hd := d_comp_real (diff_scalar_on ho hz hf)
    ((hasDerivAt_id' (halfSquare A N y z)).const_mul 2) (W z)
  rw [d_congr he,show (fun a => 2 * halfSquare A N y a) =
    (fun a : ℝ => 2 * a) ∘ halfSquare A N y from rfl,hd,mul_one,
    A.g.symm z (nabla A.g W R z),sub_eq_iff_eq_add.mp ht,add_comm (W z)] at hh
  have hn : d (halfSquare A N y) z (W z) = metricForm A.g y v w := by
    unfold W parallelCoord z
    rw [pushed_exp N y _ hv]
    exact d_halfSquare_exp A N y hv w
  rw [hn] at hh
  unfold nabla at hh
  linarith

theorem gauss_exp {v : X M} (hv : v ∈ (N.e y).source) (w : X M) :
    A.g.g (N.e y v) (euler N y (N.e y v)) (parallelCoord N y w (N.e y v)) =
      metricForm A.g y v w := by
  obtain ⟨c,hc,h0,h1⟩ := path_exists N y v hv
  let W := parallelCoord N y w
  let V := velocity c J
  let P := fun t => A.g.g (c t) (V t) (W (c t))
  let a := metricForm A.g y v w
  have hw : VectorFieldOn M (N.e y).target W := pushed_smooth N y contDiff_const
  have hstart : P 0 = a := by
    let G := fun p : State M => A.g.g p.1 p.2 (W p.1)
    change G (liftPath c 0) = _
    rw [h0]
    have e : (show X M from W y) = w := by
      have he : (show X M from W (N.e y 0)) = w := by
        unfold W parallelCoord
        rw [pushed_exp N y _ (zero_mem N y)]
        exact derivative_zero N y w
      rw [center_eq N y] at he
      exact he
    change metricForm A.g y v (W y) = a
    exact congrArg (metricForm A.g y v) e
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun u => u * P u - u * a) 0 J t := by
    have hm := ray_mem N y hv ht
    have he := radial_path N y v hc h0 t ht hm
    have hz : c t ∈ (N.e y).target := he ▸ (N.e y).map_source hm
    let B := leviCivita A.g W (c t) (V t)
    have hh : HasDerivWithinAt P (A.g.g (c t) (V t) B) J t :=
      test_velocity hc ht (N.e y).open_target hz hw
    have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := J)
    have eq : 1 * P t + t * A.g.g (c t) (V t) B - 1 * a = 0 := by
      by_cases ht0 : t = 0
      · simp [ht0,hstart]
      have h := euler_pair N y w hm
      dsimp only at h
      rw [he,ray_velocity N y hv hc h0 ht] at h
      have hl : leviCivita A.g W (c t) (t • V t) = t • B := by
        have hl := nabla_smul_left A.g (f := fun _ => t) mdifferentiableAt_const
          (diff_extend (V t)) (diff_of_smooth (N.e y).open_target hz hw)
        simpa only [nabla,Pi.smul_apply',extend_self] using hl
      change A.g.g (c t) (t • V t) (leviCivita A.g W (c t) (t • V t) + W (c t)) =
        metricForm A.g y (t • v) w at h
      rw [hl] at h
      simp only [map_smul,LinearMap.smul_apply,smul_apply,
        map_add,smul_eq_mul] at h
      apply mul_left_cancel₀ ht0
      unfold P a
      linear_combination h
    have h := (hi.mul hh).sub (hi.mul_const a)
    rw [eq] at h
    exact h
  have h := constant_of_derivWithin_zero (f := fun u => u * P u - u * a)
    (fun _ h => (hd _ h).differentiableWithinAt)
    (fun _ h => (hd _ (Ico_subset_Icc_self h)).derivWithin
      (unitUnique (Ico_subset_Icc_self h))) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [one_mul,zero_mul,sub_self,sub_eq_zero] at h
  rw [← h1,ray_velocity N y hv hc h0 (right_mem_Icc.mpr zero_le_one),one_smul]
  exact h

theorem gradient_euler {z : M} (hz : z ∈ (N.e y).target) :
    Geometry.gradient A.g (halfSquare A N y) z = euler N y z := by
  rw [← (N.e y).right_inv hz]
  have hv := (N.e y).map_target hz
  apply metric_ext A.g
  intro i
  obtain ⟨w,hw⟩ := (normalDifferential N hv).surjective
    (basis (N.e y ((N.e y).symm z)) i)
  rw [← hw,gradient_pair,d_halfSquare_exp A N y hv w,A.g.symm]
  have h := gauss_exp N y hv w
  unfold parallelCoord at h
  rw [pushed_exp N y (fun _ => w) hv] at h
  exact h.symm

theorem gradient_radial {z : M} (hz : tube A N z y) :
    Geometry.gradient A.g (halfSquare A N y) z = radialVector A N hz := by
  rw [gradient_euler N y hz.1]
  have hv := (N.e y).map_target hz.1
  let v := (N.e y).symm z
  have aux (a : M) (e : N.e y v = a) :
      euler N y a = e ▸ normalDifferential N hv v := by
    subst a
    exact pushed_exp N y id hv
  exact aux z ((N.e y).right_inv hz.1)

theorem ray_derivative {v : X M} (hv : v ∈ (N.e y).source)
    {f : M → ℝ} (hf : ScalarOn M (N.e y).target f) :
    HasDerivAt (fun t : ℝ => f (N.e y (t • v)))
      (d f (N.e y v) (euler N y (N.e y v))) 1 := by
  let F := f ∘ N.e y
  have ha := diff_scalar_on (N.e y).open_target ((N.e y).map_source hv) hf
  have hb := (normal_differentiable N y).mdifferentiableAt hv
  have hm := mfderiv_comp v ha hb
  rw [mfderiv_eq_fderiv] at hm
  have hg : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).smul_const v
  have hF : DifferentiableAt ℝ F ((1:ℝ) • v) := by
    rw [one_smul]
    exact mdifferentiableAt_iff_differentiableAt.mp (ha.comp _ hb)
  have h := hF.hasFDerivAt.comp_hasDerivAt 1 hg
  rw [one_smul] at h
  unfold euler
  rw [pushed_exp N y id hv]
  have e : fderiv ℝ F v v = d f (N.e y v) (normalDifferential N hv v) :=
    congrArg (fun L : X M →L[ℝ] ℝ => L v) hm
  rw [e] at h
  exact h

def jacMatrix (v : X M) (b : Frame M y) (t : ℝ) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  let D := mfderiv 𝓘(ℝ,X M) M.model (N.e y) (t • v)
  Matrix.of fun i j => A.g.g (N.e y (t • v)) (D (b i)) (D (b j))

def rate (z : M) (u w : Tangent M z) :=
  A.g.g z (leviCivita A.g (euler N y) z u - u) w

theorem jacMatrix_deriv {v : X M} (hv : v ∈ (N.e y).source)
    (b : Frame M y) (i j : Fin M.dim) :
    let z := N.e y v
    let e := b.map (normalDifferential N hv)
    HasDerivAt (fun t => jacMatrix N y v b t i j)
      (rate N y z (e i) (e j) + rate N y z (e j) (e i)) 1 := by
  intro z e
  let W := fun k => parallelCoord N y (b k)
  have hw (k) : VectorFieldOn M (N.e y).target (W k) := pushed_smooth N y contDiff_const
  have hr : VectorFieldOn M (N.e y).target (euler N y) := pushed_smooth N y contDiff_id
  have ho := (N.e y).open_target
  have hz := (N.e y).map_source hv
  have eq (k) : W k z = e k := pushed_exp N y _ hv
  have ht (k) : nabla A.g (euler N y) (W k) z =
      leviCivita A.g (euler N y) z (e k) - e k := by
    have ht := torsionFree M A.g _ ho _ _ (hw k) hr z hz
    rw [show bracket (W k) (euler N y) z = W k z from radial_bracket N y _ hz] at ht
    rw [← eq k]
    change nabla A.g (euler N y) (W k) z = nabla A.g (W k) (euler N y) z - W k z
    rw [← ht]; abel
  have hc := compatible M A.g _ ho _ _ _ hr (hw i) (hw j) z hz
  rw [ht i,ht j,eq i,eq j,A.g.symm z (e i)] at hc
  have hd := ray_derivative N y hv (A.g.smooth _ ho _ _ (hw i) (hw j))
  rw [hc] at hd
  apply hd.congr_of_eventuallyEq
  have hm : (1:ℝ) • v ∈ (N.e y).source := by rwa [one_smul]
  filter_upwards [(continuous_id.smul (continuous_const (y := v))).continuousAt
    ((N.e y).open_source.mem_nhds hm)] with t ht'
  change t • v ∈ (N.e y).source at ht'
  unfold W parallelCoord
  rw [pushed_exp N y (fun _ => b i) ht',pushed_exp N y (fun _ => b j) ht']
  rfl

theorem trace_metric_self (g : RiemannianMetric M) (z : M) :
    traceMetric g z (fun u w => g.g z u w) = (M.dim : ℝ) := by
  let G := gram g z (basis z)
  have h : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G
    (isUnit_iff_ne_zero.mpr (gramPositive g z _).det_pos.ne')
  calc
    _ = (G⁻¹ * G).trace := by
      simp only [traceMetric,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg ((G⁻¹ i j) * ·) (g.symm z _ _)
    _ = _ := by simp [h]

theorem rate_trace (z : M) :
    let b := basis z
    let D := Matrix.of fun i j => rate N y z (b i) (b j) + rate N y z (b j) (b i)
    ((gram A.g z b)⁻¹ * D).trace =
      2 * (divergence A.g (euler N y) z - (M.dim : ℝ)) := by
  intro b D
  have he : traceMetric A.g z (rate N y z) =
      divergence A.g (euler N y) z - (M.dim : ℝ) := by
    unfold rate
    simp only [map_sub,LinearMap.sub_apply]
    rw [trace_sub,trace_metric_self]
    rfl
  rw [← he,two_mul]
  have hs := trace_swap A.g (x := z) (rate N y z)
  rw [← hs] -- compare via the two traces separately
  conv_rhs => rhs; rw [hs]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,Matrix.of_apply,
    mul_add,Finset.sum_add_distrib,traceMetric,b]

theorem jac_log_deriv_basis {v : X M} (hv : v ∈ (N.e y).source)
    (b : Frame M y) (hb : b.map (normalDifferential N hv) = basis (N.e y v)) :
    HasDerivAt (fun t : ℝ => Real.log (jac A N y (t • v) b))
      (divergence A.g (euler N y) (N.e y v) - (M.dim : ℝ)) 1 := by
  let z := N.e y v
  let D := Matrix.of fun i j => rate N y z (basis z i) (basis z j) +
    rate N y z (basis z j) (basis z i)
  have hg : jacMatrix N y v b 1 = gram A.g z (basis z) := by
    rw [show basis z = b.map (normalDifferential N hv) from hb.symm]
    unfold jacMatrix
    rw [one_smul]
    rfl
  have hd (i j) : HasDerivAt (fun t => jacMatrix N y v b t i j) (D i j) 1 := by
    have h := jacMatrix_deriv N y hv b i j
    dsimp only at h
    rw [hb] at h
    exact h
  have hp : 0 < (jacMatrix N y v b 1).det := by
    rw [hg]
    exact (gramPositive A.g z _).det_pos
  have h := (P202.Geometry.VolumeFirstVariation.sqrt_det_derivative
    (jacMatrix N y v b) D 1 hd hp).log (Real.sqrt_pos.mpr hp).ne'
  have ht : ((jacMatrix N y v b 1)⁻¹ * D).trace =
      2 * (divergence A.g (euler N y) z - (M.dim : ℝ)) := by
    rw [hg]
    exact rate_trace N y z
  rw [ht] at h
  have hn := (Real.sqrt_pos.mpr hp).ne'
  convert h using 1
  all_goals first | rfl | (unfold z; field_simp)

theorem jac_log_deriv (μ : Volume A.g) {v : X M} (hv : v ∈ (N.e y).source)
    (b : Frame M y) :
    deriv (fun t : ℝ => Real.log (jac A N y (t • v) b)) 1 =
      divergence A.g (euler N y) (N.e y v) - (M.dim : ℝ) := by
  let c := (basis (N.e y v)).map (normalDifferential N hv).symm
  have hc : c.map (normalDifferential N hv) = basis (N.e y v) := by
    ext i
    simp [c]
  have hd := jac_log_deriv_basis N y hv c hc
  have hn : |(c.toMatrix b).det| ≠ 0 := by
    intro h
    have e := jac_change N μ hv c b
    rw [h,zero_mul] at e
    exact (jac_pos N μ hv b).ne' e
  apply HasDerivAt.deriv
  apply (hd.const_add (Real.log |(c.toMatrix b).det|)).congr_of_eventuallyEq
  have hm : (1:ℝ) • v ∈ (N.e y).source := by rwa [one_smul]
  filter_upwards [(continuous_id.smul (continuous_const (y := v))).continuousAt
    ((N.e y).open_source.mem_nhds hm)] with t ht
  change t • v ∈ (N.e y).source at ht
  rw [jac_change N μ ht c b,Real.log_mul hn (jac_pos N μ ht c).ne']

theorem laplacian_halfSquare (μ : Volume A.g) {z : M} (hz : z ∈ (N.e y).target)
    (b : Frame M y) :
    Geometry.laplacian A.g (halfSquare A N y) z = (M.dim : ℝ) +
        deriv (fun t : ℝ => Real.log (jac A N y (t • (N.e y).symm z) b)) 1 := by
  have he : Geometry.gradient A.g (halfSquare A N y) =ᶠ[𝓝 z] euler N y :=
    ((N.e y).open_target.eventually_mem hz).mono fun a ha => gradient_euler N y ha
  have hn (u : Tangent M z) : leviCivita A.g (Geometry.gradient A.g (halfSquare A N y)) z u =
      leviCivita A.g (euler N y) z u := by
    have h := nabla_congr A.g (extend z u) he
    simpa only [nabla,extend_self] using h
  rw [jac_log_deriv N y μ ((N.e y).map_target hz) b,(N.e y).right_inv hz,add_sub_cancel]
  simp only [Geometry.laplacian,divergence,hn]

end NormalFields

end Gaussian
open Gaussian
theorem gaussianProduct : gaussianProductType := by
  intro M E A μ r₀ N y s hs x hx t ht
  exact gaussian_of_radial A N μ y s hs x hx t ht (gradient_radial N y hx)
    (fun b _ => laplacian_halfSquare N y μ hx.1 b)

end IndexGeometry.GEO12.Heat.Radial.C0303
