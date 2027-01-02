import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureExteriorYM
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureInequality

noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.Puncture.Limit.PunctureExteriorYM
open Gauge Geometry C601 CurvatureEstimate TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {n : ℕ} {U : Set M} {x : M}
  {A : Form M n 1} {F : Form M n 2} (g : RiemannianMetric M) (G : StructureGroup n)
  {f : M → ℝ} {ψ : M → Mat n}

lemma hessian_symm (o : IsOpen U) (hf : ScalarOn M U f) (hx : x ∈ U)
    (u v : Tangent M x) :
    g.g x (leviCivita g (Geometry.gradient g f) x u) v =
    g.g x (leviCivita g (Geometry.gradient g f) x v) u := by
  let W := U ∩ (extChartAt M.model x).source
  have ow : IsOpen W := o.inter (isOpen_extChartAt_source x)
  have hw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  have e (a) : VectorFieldOn M W (extend x a) := (extend_smooth x a).mono inter_subset_right
  have dual (y : M) (a : Tangent M y) : g.g y (Geometry.gradient g f y) a = d f y a := by
    rw [g.symm]
    exact metricDual M g y (mfderiv M.model 𝓘(ℝ,ℝ) f y).toLinearMap a
  have eq (a b : Tangent M x) := compatible M g W ow _ _ _ (e a)
    ((gradient_smooth g o hf).mono inter_subset_left) (e b) x hw
  have k := act_commute ow hw (hf.mono inter_subset_left) (e u) (e v)
  unfold act at k
  rw [bracket_extend x u v x hw.2] at k
  simp only [d,ext_self,map_zero] at k
  have h := eq u v
  have l := eq v u
  simp only [nabla,ext_self,dual] at h l
  rw [coordinate_symmetry g x v u] at l
  unfold d at h l
  linarith only [h,l,k]

lemma sharp_metric (v : Tangent M x) : sharp g x (g.g x v) = v := by
  apply sub_eq_zero.mp
  by_contra ne
  have h := g.positive _ _ ne
  rw [map_sub, metricDual M g x (g.g x v), g.symm x v, sub_self] at h
  exact lt_irrefl _ h

lemma hessian_cancel (o : IsOpen U) (hf : ScalarOn M U f) (hx : x ∈ U)
    (F : Form M n 2) (a : Mat n) :
    traceMetric g x (fun u v =>
      G.inner (F x ![v,leviCivita g (Geometry.gradient g f) x u]) a) = 0 := by
  let H := leviCivita g (Geometry.gradient g f) x
  let B := fun u v w z : Tangent M x => g.g x (H u) w * G.inner (F x ![v,z]) a
  have eq (u v : Tangent M x) :
      G.inner (F x ![v,H u]) a = traceMetric g x (B u v) := by
    rw [← trace_swap g (B u v), ← sharp_metric g (H u)]
    simp only [sharp, ← rightMap_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, traceMetric, B, mul_assoc]
  change traceMetric g x (fun u v => G.inner (F x ![v,H u]) a) = 0
  simp_rw [eq]
  have k := trace_exchange g B
  have flip (u v w z : Tangent M x) : B u v w z = -B w z u v := by
    unfold B H
    rw [hessian_symm g o hf hx u w, flip2 F z v, map_neg, LinearMap.neg_apply,mul_neg]
  conv_rhs at k => enter [3,w,z,3,u,v]; rw [flip]
  simp only [traceMetric,mul_neg,Finset.sum_neg_distrib] at k ⊢
  linarith only [k]

/-- The metric dual of the one-form pairing F(·, grad f) with the test coefficient. -/
def flux (F : Form M n 2) (ψ : M → Mat n) (f : M → ℝ) : TangentField M :=
  fun y => sharp g y (fun v => G.inner (F y ![v,Geometry.gradient g f y]) (ψ y))

lemma flux_pair (F : Form M n 2) (ψ : M → Mat n) (f : M → ℝ) (v : Tangent M x) :
    g.g x v (flux g G F ψ f x) = G.inner (F x ![v,Geometry.gradient g f x]) (ψ x) := by
  let l : Cotangent M x := {
    toFun := fun w => G.inner (F x ![w,Geometry.gradient g f x]) (ψ x)
    map_add' := by intros; rw [firstMap_add,map_add,LinearMap.add_apply]
    map_smul' := by intros; rw [firstMap_smul,map_smul,LinearMap.smul_apply]; rfl }
  exact metricDual M g x l v

lemma flux_smooth (o : IsOpen U) (sf : SmoothOnForm U F)
    (hp : SmoothMatrix U ψ) (hf : ScalarOn M U f) :
    VectorFieldOn M U (flux g G F ψ f) := by
  apply smooth_of_metric g o
  intro W ow sub Y sy
  simp_rw [flux_pair]
  intro y hy
  exact (inner_smooth G (pair_smooth ow
    (show SmoothOnForm W F from fun V h s => sf V h (s.trans sub)) hy sy
    ((gradient_smooth g o hf).mono sub))
    (show S y ψ from fun i j => (hp i j).contMDiffAt (o.mem_nhds (sub hy)))).contMDiffWithinAt

def cov (A : Form M n 1) (ψ : M → Mat n) (x : M) (v : Tangent M x) :=
  diff ψ x v + part A x v * ψ x - ψ x * part A x v

lemma flux_derivative (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hp : SmoothMatrix U ψ) (mp : ∀ y ∈ U, ψ y ∈ G.lie) (hf : ScalarOn M U f)
    (hx : x ∈ U) (u v : Tangent M x) :
    g.g x (leviCivita g (flux g G F ψ f) x u) v =
    G.inner (first g A F x u v (Geometry.gradient g f x)) (ψ x) +
    G.inner (F x ![v,leviCivita g (Geometry.gradient g f) x u]) (ψ x) +
    G.inner (F x ![v,Geometry.gradient g f x]) (cov A ψ x u) := by
  let W := U ∩ (extChartAt M.model x).source
  have ow : IsOpen W := o.inter (isOpen_extChartAt_source x)
  have hw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  have e (a) : VectorFieldOn M W (extend x a) := (extend_smooth x a).mono inter_subset_right
  have sf : SmoothOnForm W F := fun V hv sub => h.1 V hv (sub.trans inter_subset_left)
  have sg : VectorFieldOn M W (Geometry.gradient g f) :=
    (gradient_smooth g o hf).mono inter_subset_left
  have c := compatible M g W ow _ _ _ (e u) (e v)
    ((flux_smooth g G o h.1 hp hf).mono inter_subset_left) x hw
  have b := first_fields (A := A) g ow sf hw (diff_extend u) (e v) sg
  have a := adjD_metric (A := A) (X := extend x u) G (pair_smooth ow sf hw (e v) sg)
    (show S x ψ from fun i j => (hp i j).contMDiffAt (o.mem_nhds hx))
    (curvature_mem G o s ha h hx _ _) (mp x hx) (ha x hx _)
  rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp b.symm)] at a
  simp only [flux_pair,nabla,ext_self] at c
  simp only [C601.pair,nabla,ext_self,map_add,LinearMap.add_apply,
    adjD,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,dir,ev] at a
  rw [g.symm x v] at c
  unfold cov
  linarith only [c,a]

/-- Yang–Mills kills the derivative of F. Skew symmetry kills the Hessian of f. -/
lemma flux_divergence (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (ym : YangMillsOn U g A) (hp : SmoothMatrix U ψ) (mp : ∀ y ∈ U, ψ y ∈ G.lie)
    (hf : ScalarOn M U f) (hx : x ∈ U) :
    divergence g (flux g G F ψ f) x = traceMetric g x (fun u v =>
      G.inner (F x ![v,Geometry.gradient g f x]) (cov A ψ x u)) := by
  have hz := congrArg (fun a => G.inner a (ψ x)) (divergence_zero g o ym h hx
    (Geometry.gradient g f x))
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,map_zero,LinearMap.zero_apply] at hz
  unfold divergence
  simp_rw [flux_derivative g G o s ha h hp mp hf hx]
  rw [tr_add,tr_add,hessian_cancel g G o hf hx,add_zero]
  unfold traceMetric
  rw [hz,zero_add]
lemma trace_basis {d : ℕ} (g : RiemannianMetric M) (x : M) (hd : M.dim = d)
    (e : Module.Basis (Fin d) ℝ (Tangent M x))
    (B : Tangent M x → Tangent M x → ℝ)
    (hl : ∀ z, IsLinearMap ℝ (fun v => B v z))
    (hr : ∀ v, IsLinearMap ℝ (B v)) :
    traceMetric g x B = ∑ i, ∑ j,
      (Matrix.of (fun a b => g.g x (e a) (e b)))⁻¹ i j * B (e i) (e j) := by
  subst d
  obtain ⟨h,hm,_⟩ := Transport.existence g
  let L := Atlas.tangentEquiv M x
  let C : LinearMap.BilinForm ℝ (Tangent M x) := {
    toFun := fun u => (hr u).mk' _
    map_add' := fun u v => LinearMap.ext fun w => (hl w).map_add u v
    map_smul' := fun t v => LinearMap.ext fun w => (hl w).map_smul t v }
  let D := C.compl₁₂ L.symm.toLinearMap L.symm.toLinearMap
  have k := P202.Geometry.VolumeFirstVariation.metricTrace_eq_gram_trace_transpose
    h x D (e.map L)
  change P202.RicciData.metricTrace h x D = _ at k
  rw [Transport.metricTrace_eq hm] at k
  simp only [D,L,LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,Module.Basis.map_apply,
    LinearEquiv.symm_apply_apply,hm x,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.of_apply] at k
  exact k


lemma cov_linear (A : Form M n 1) (ψ : M → Mat n) (x : M) :
    IsLinearMap ℝ (cov A ψ x) := by
  have hd (u v : Tangent M x) : diff ψ x (u+v) = diff ψ x u + diff ψ x v := by
    ext i j
    exact map_add (mvfderiv M.model (fun y => ψ y i j) x) u v
  have hs (c : ℝ) (u : Tangent M x) : diff ψ x (c • u) = c • diff ψ x u := by
    ext i j
    exact map_smul (mvfderiv M.model (fun y => ψ y i j) x) c u
  have he (u : Tangent M x) : part A x u = L A x u := rfl
  constructor
  · intro u v
    simp only [cov,hd,he,map_add,add_mul,mul_add]
    abel
  · intro c u
    simp only [cov,hs,he,map_smul,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub]

lemma inner_grad_basis {k : ℕ} (hd : M.dim = k)
    (e : Module.Basis (Fin k) ℝ (Tangent M x)) (F : Form M n 2)
    (v : Tangent M x) (a : Mat n) (f : M → ℝ) :
    G.inner (F x ![v,Geometry.gradient g f x]) a = ∑ j, ∑ t,
      (Matrix.of (fun i l => g.g x (e i) (e l)))⁻¹ j t *
        (G.inner (F x ![v,e j]) a * d f x (e t)) := by
  let B := fun u w : Tangent M x => G.inner (F x ![v,u]) a * d f x w
  have l (z) : IsLinearMap ℝ (fun u => B u z) := by
    constructor
    · intros; simp only [B,← rightMap_apply,map_add,LinearMap.add_apply,add_mul]
    · intros; simp only [B,← rightMap_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  have r (z) : IsLinearMap ℝ (B z) := by
    constructor
    · intros; simp only [B,d,map_add,mul_add]
    · intros; simp only [B,d,map_smul,smul_eq_mul,mul_left_comm]
  refine Eq.trans ?_ (trace_basis g x hd e B l r)
  simp only [traceMetric,B,Geometry.gradient,sharp,← rightMap_apply,map_sum,
    LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc,mul_comm]

lemma trace_cov_basis {k : ℕ} (hd : M.dim = k)
    (e : Module.Basis (Fin k) ℝ (Tangent M x)) (F : Form M n 2)
    (A : Form M n 1) (ψ : M → Mat n) (f : M → ℝ) (t : Fin k)
    (df : ∀ j, d f x (e j) = if j = t then 1 else 0) :
    let K := (Matrix.of (fun i l => g.g x (e i) (e l)))⁻¹
    traceMetric g x (fun u v =>
      G.inner (F x ![v,Geometry.gradient g f x]) (cov A ψ x u)) =
      ∑ i, ∑ j, ∑ s, K i s * K j t * G.inner (F x ![e i,e j]) (cov A ψ x (e s)) := by
  rw [trace_swap g (fun v u => G.inner (F x ![v,Geometry.gradient g f x]) (cov A ψ x u))]
  rw [trace_basis g x hd e]
  · simp_rw [inner_grad_basis g G hd e,df]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  · intro z
    constructor
    · intros; simp only [firstMap_add,map_add,LinearMap.add_apply]
    · intros; simp only [firstMap_smul,map_smul,LinearMap.smul_apply]
  · intro z
    exact ((G.inner _).comp ((cov_linear A ψ x).mk' _)).isLinear

lemma compact_flux {K : Set M} (o : IsOpen U) (sf : SmoothOnForm U F)
    (hp : SmoothMatrix U ψ) (hf : ScalarOn M U f)
    (hk : IsCompact K) (sub : K ⊆ U) (off : ∀ y ∉ K, ψ y = 0)
    (hb : Disjoint K (M.model.boundary M)) (P : ChartPartition M) :
    let D := divergence g (flux g G F ψ f)
    Continuous D ∧ tsupport D ⊆ K ∧ Gauge.integral g P D = 0 := by
  let Y := flux g G F ψ f
  have z (y : M) (hy : y ∉ K) : Y y = 0 := by
    simp [Y, flux, sharp, off y hy]
  have zero (y : M) (hy : y ∉ K) : Y =ᶠ[𝓝 y] 0 := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with w hw
    exact z w hw
  have sy : VectorFieldOn M univ Y := by
    intro y _
    by_cases h : y ∈ U
    · exact ((flux_smooth g G o sf hp hf).contMDiffAt (o.mem_nhds h)).contMDiffWithinAt
    have hz : VectorFieldOn M univ (0 : TangentField M) := Bundle.contMDiffOn_zeroSection _ _
    apply ContMDiffAt.contMDiffWithinAt
    apply (hz.contMDiffAt (isOpen_univ.mem_nhds (mem_univ y))).congr_of_eventuallyEq
    filter_upwards [zero y (mt (@sub y) h)] with w hw
    simp only [hw]
  refine ⟨continuousOn_univ.mp (divergence_smooth g isOpen_univ sy).continuousOn,
    closure_minimal ?_ hk.isClosed, divergence_zero_integral g P sy hk hb z⟩
  intro y hy
  by_contra hn
  exact hy (div_off g sy (zero y hn))

open GaugeSpaces GaugeClosed CurvatureRegularityD0202
theorem dTest_mul {u v : X → Mat n} {x : X}
    (hu : ∀ i j, DifferentiableAt ℝ (fun y => u y i j) x)
    (hv : ∀ i j, DifferentiableAt ℝ (fun y => v y i j) x) (i : I) :
    dTest (fun y => u y * v y) i x = u x * dTest v i x + dTest u i x * v x := by
  apply Matrix.ext
  intro a b
  simp only [dTest,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [fderiv_fun_sum (A := fun k y => u y a k * v y k b)
    (fun k _ => (hu a k).mul (hv k b)), _root_.sum_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (hu a k) (hv k b)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

lemma dTest_comp {p : Patch} {R : ℝ} {x : X} (hz : R • x ∈ p.e.source)
    {f : p.M → Mat n} (hf : S (p.e (R • x)) f) (i : I) :
    dTest (fun y => f (p.e (R • y))) i x =
      Gauge.diff f (p.e (R • x)) (p.push (R • x) (R • unitVec i)) := by
  ext u v
  have hd := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have k := mfderiv_comp_apply (R • x) (hf.md u v) hd (R • unitVec i)
  rw [mfderiv_eq_fderiv] at k
  let L := R • ContinuousLinearMap.id ℝ X
  let g := (fun y => f y u v) ∘ p.e
  have dg : DifferentiableAt ℝ g (L x) := ((hf.md u v).comp _ hd).differentiableAt
  change fderiv ℝ (g ∘ L) x (EuclideanSpace.single i 1) = _
  rw [fderiv_comp x dg L.differentiableAt,L.fderiv]
  change fderiv ℝ g (R • x) (R • unitVec i) = _ at k
  simp only [ContinuousLinearMap.comp_apply,L,_root_.smul_apply,ContinuousLinearMap.id_apply]
  rw [← show unitVec i = EuclideanSpace.single i 1 by simp [unitVec]]
  exact k


lemma dTest_congr {u v : X → Mat n} {x : X} (he : u =ᶠ[𝓝 x] v) (i : I) :
    dTest u i x = dTest v i x := by
  ext a b
  have eq : (fun y => u y a b) =ᶠ[𝓝 x] fun y => v y a b :=
    he.mono fun _ h => congrArg (fun m => m a b) h
  exact DFunLike.congr_fun eq.fderiv_eq _

/-- Differentiate ψh = hφ so that only the given derivative of h is needed. -/
lemma cov_transport {p : Patch} {R : ℝ} {x : X} (hz : R • x ∈ p.e.source)
    {ψ : p.M → Mat n} {h φ : X → Mat n} {A : Form p.M n 1} {b : Forms n 2}
    (hp : S (p.e (R • x)) ψ)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => φ y i j) x)
    (hu : Unitary (h x))
    (he : ∀ᶠ y in 𝓝 x, ψ (p.e (R • y)) * h y = h y * φ y)
    (i : I) (dh : dTest h i x = h x * value (b i) x - pullA p R A i x * h x) :
    (h x)ᴴ * cov A ψ (p.e (R • x)) (p.push (R • x) (R • unitVec i)) * h x =
      covTest b φ i x := by
  let u := fun y => ψ (p.e (R • y))
  have du : ∀ a c, DifferentiableAt ℝ (fun y => u y a c) x := by
    intro a c
    have hd := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    exact ((hp.md a c).comp _ hd).differentiableAt.comp x
      (show DifferentiableAt ℝ (fun y : X => R • y) x by fun_prop)
  have k := dTest_congr (u := fun y => u y * h y) (v := fun y => h y * φ y) he i
  rw [dTest_mul du hh,dTest_mul hh ht,dh] at k
  have l : u x * h x = h x * φ x := he.self_of_nhds
  have eq : (dTest u i x + pullA p R A i x * u x - u x * pullA p R A i x) * h x =
      h x * covTest b φ i x := by
    simp only [mul_sub,sub_mul,add_mul,← mul_assoc,l] at k ⊢
    unfold covTest
    simp only [mul_add,mul_sub,← mul_assoc]
    rw [show pullA p R A i x * u x * h x = pullA p R A i x * h x * φ x by
      rw [mul_assoc,l,mul_assoc]]
    rw [show dTest u i x * h x = _ from eq_sub_of_add_eq' k]
    abel
  rw [mul_assoc, show cov A ψ (p.e (R • x)) (p.push (R • x) (R • unitVec i)) =
      dTest u i x + pullA p R A i x * u x - u x * pullA p R A i x by
        unfold u; rw [dTest_comp hz hp]; rfl, eq, ← mul_assoc, hu.1, one_mul]

def component (p : Patch) (R : ℝ) (b : Forms n 2) (t : I) (φ : X → Mat n) (x : X) :=
  p.density (R • x) * ∑ i, ∑ j, ∑ s,
    (metricField p R x)⁻¹ i s * (metricField p R x)⁻¹ j t *
      G.inner (strength b i j x) (covTest b φ s x)

lemma component_off (p : Patch) (R : ℝ) (b : Forms n 2) (t : I) (φ : X → Mat n)
    {x : X} (hx : x ∉ tsupport φ) : component G p R b t φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have he (s : I) : dTest φ s x = 0 := by
    rw [dTest_congr h]
    ext i j
    simp [dTest]
  simp [component,covTest,he,show φ x = 0 from h.self_of_nhds]

/-- Skew symmetry identifies the two terms of the alternating derivative after summation. -/
lemma combine (p : Patch) (R : ℝ) (b : Forms n 2) (φ : I → X → Mat n) (x : X) :
    Real.sqrt (metricField p R x).det / 2 * ∑ i, ∑ j, ∑ s, ∑ t,
      (metricField p R x)⁻¹ i s * (metricField p R x)⁻¹ j t * G.inner (strength b i j x)
        (covTest b (φ t) s x - covTest b (φ s) t x) =
    ∑ t, component G p R b t (φ t) x := by
  let K := (metricField p R x)⁻¹
  let B := fun i j s t => K i s * K j t * G.inner (strength b i j x) (covTest b (φ t) s x)
  have flip (i j : I) : strength b i j x = - strength b j i x := by
    unfold strength
    abel
  have eq (i j s t : I) : K i s * K j t * G.inner (strength b i j x) (covTest b (φ s) t x)
      = -B j i t s := by
    unfold B
    rw [flip i j,map_neg,LinearMap.neg_apply,mul_neg,mul_comm (K i s)]
  have swap : (∑ i, ∑ j, ∑ s, ∑ t, B j i t s) = ∑ i, ∑ j, ∑ s, ∑ t, B i j s t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have shift : (∑ t, ∑ i, ∑ j, ∑ s, B i j s t) = ∑ i, ∑ j, ∑ s, ∑ t, B i j s t := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change p.density (R • x) / 2 * ∑ i, ∑ j, ∑ s, ∑ t,
    K i s * K j t * G.inner (strength b i j x) (_ - _) = _
  simp only [map_sub,mul_sub,eq,Finset.sum_sub_distrib,Finset.sum_neg_distrib,swap,
    component,← Finset.mul_sum]
  rw [← mul_sub]
  change p.density (R • x) / 2 * ((∑ i, ∑ j, ∑ s, ∑ t, B i j s t) -
    -(∑ i, ∑ j, ∑ s, ∑ t, B i j s t)) = p.density (R • x) * ∑ t, ∑ i, ∑ j, ∑ s, B i j s t
  rw [shift]
  ring

lemma sum_vanishes (a : I → X → ℝ) (h : ∀ t, vanishes BoundaryHodge.ball (a t)) :
    vanishes BoundaryHodge.ball (fun x => ∑ t, a t x) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (a i) (volume.restrict (BoundaryHodge.ball : Set X)) :=
    fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi,(integral_finsetSum _ hi).trans
    (Finset.sum_eq_zero fun i _ => (h i).2)⟩

variable {p : Patch} {R r : ℝ}
def region (p : Patch) (R r : ℝ) : Set p.M :=
  p.e '' ((fun x : X => R • x) '' (shell r 1 : Set X))

lemma scaled_mem (hR : 0 < R) (hr : 0 < r) {x : X} (hx : x ∈ shell r 1) :
    R • x ∈ Metric.ball (0 : X) R \ {0} := by
  have nx : ‖R • x‖ = R * ‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hR.le]
  refine ⟨?_,norm_pos_iff.mp (nx.symm ▸ mul_pos hR (hr.trans hx.1))⟩
  rw [Metric.mem_ball,dist_zero_right,nx]
  exact mul_lt_of_lt_one_right hR hx.2

lemma source_mem (hR : 0 < R) (hp : R < p.R) {x : X} (hx : ‖x‖ < 1) :
    R • x ∈ p.e.source := by
  rw [p.src,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le]
  exact (mul_lt_of_lt_one_right hR hx).trans hp

lemma region_open (hR : 0 < R) (hp : R < p.R) : IsOpen (region p R r) := by
  apply p.e.isOpen_image_of_subset_source
  · exact (Homeomorph.smulOfNeZero R hR.ne').isOpenMap _ (shell r 1).isOpen
  rintro _ ⟨x,hx,rfl⟩
  exact source_mem hR hp hx.2

lemma region_sub (p : Patch) (hR : 0 < R) (hr : 0 < r) :
    region p R r ⊆ p.e '' (Metric.ball 0 R \ {0}) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,scaled_mem hR hr hx,rfl⟩

def coord (p : Patch) (t : I) (y : p.M) : ℝ := p.e.symm y t

lemma coord_smooth (p : Patch) (t : I) : ScalarOn p.M p.e.target (coord p t) := by
  intro y hy
  exact (EuclideanSpace.proj t : X →L[ℝ] ℝ).contDiff.contDiffAt.comp_contMDiffWithinAt
    (p.invSmooth y hy)

lemma coord_deriv {z : X} (hz : z ∈ p.e.source) (t j : I) :
    d (coord p t) (p.e z) (p.push z (unitVec j)) = if j = t then 1 else 0 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj t
  have h := mfderiv_comp_apply z (((coord_smooth p t).contMDiffAt
    (p.e.open_target.mem_nhds (p.e.map_source hz))).mdifferentiableAt (by simp))
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) (unitVec j)
  rw [mfderiv_eq_fderiv] at h
  have e : coord p t ∘ p.e =ᶠ[𝓝 z] L := by
    filter_upwards [p.e.open_source.mem_nhds hz] with y hy
    simp [coord,p.e.left_inv hy,L]
  rw [e.fderiv_eq,L.fderiv] at h
  refine h.symm.trans ?_
  change unitVec j t = _
  simp [unitVec,eq_comm]

def lifted (p : Patch) (R : ℝ) (h φ : X → Mat n) (y : p.M) : Mat n :=
  open Classical in
  if y ∈ p.e.target then
    let z := R⁻¹ • p.e.symm y
    h z * φ z * (h z)ᴴ
  else 0

lemma lifted_eval (hR : 0 < R) (hp : R < p.R) (h φ : X → Mat n)
    {x : X} (hx : ‖x‖ < 1) :
    lifted p R h φ (p.e (R • x)) = h x * φ x * (h x)ᴴ := by
  have z := source_mem hR hp hx
  simp only [lifted,ite_eq_left (p.e.map_source z),p.e.left_inv z,inv_smul_smul₀ hR.ne']

lemma lifted_off (hR : 0 < R) (p : Patch) (h φ : X → Mat n)
    (y : p.M) (hy : y ∉ (fun x => p.e (R • x)) '' tsupport φ) :
    lifted p R h φ y = 0 := by
  by_cases a : y ∈ p.e.target
  · have z : R⁻¹ • p.e.symm y ∉ tsupport φ := fun hz =>
      hy ⟨_,hz,by dsimp only; rw [smul_inv_smul₀ hR.ne',p.e.right_inv a]⟩
    simp [lifted,a,image_eq_zero_of_notMem_tsupport z]
  simp [lifted,a]

lemma lifted_smooth (hR : 0 < R) (hp : R < p.R) {h φ : X → Mat n}
    (hh : ∀ u v, ContDiffOn ℝ ∞ (fun x => h x u v) (shell r 1))
    (ht : ∀ u v, ContDiff ℝ ∞ (fun x => φ x u v)) :
    SmoothMatrix (region p R r) (lifted p R h φ) := by
  intro i j y hy
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
  let Y := p.e (R • x)
  have hy : Y ∈ p.e.target := p.e.map_source (source_mem hR hp hx.2)
  let z := fun w => R⁻¹ • p.e.symm w
  have sz : ContMDiffAt p.M.model 𝓘(ℝ,X) ∞ z Y :=
    (show ContDiff ℝ ∞ (fun w : X => R⁻¹ • w) by fun_prop).contDiffAt.comp_contMDiffAt
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hy))
  have zx : z Y = x := by
    unfold z Y
    rw [p.e.left_inv (source_mem hR hp hx.2),inv_smul_smul₀ hR.ne']
  have sh : S Y (h ∘ z) := fun u v =>
    ((hh u v).contDiffAt ((shell r 1).isOpen.mem_nhds (show z Y ∈ shell r 1 by rwa [zx]))).comp_contMDiffAt sz
  have st : S Y (φ ∘ z) := fun u v => (ht u v).contDiffAt.comp_contMDiffAt sz
  apply ContMDiffAt.contMDiffWithinAt
  apply (((sh.times st).times sh.star) i j).congr_of_eventuallyEq
  filter_upwards [p.e.open_target.mem_nhds hy] with w hw
  simp only [lifted,ite_eq_left hw,z,Pi.mul_apply,Function.comp_apply]
theorem chart_vector (p : Patch) (v : V) :
    ∃ Y : ∀ x : p.M, Tangent p.M x, VectorFieldOn p.M p.e.target Y ∧
      ∀ z ∈ p.e.source, Y (p.e z) = p.push z v := by
  classical
  have lift (x : p.M) : ∃ w : Tangent p.M x,
      ∀ z ∈ p.e.source, ∀ h : p.e z = x, h ▸ p.push z v = w := by
    by_cases hx : x ∈ p.e '' p.e.source
    · obtain ⟨y,hy,rfl⟩ := hx
      refine ⟨p.push y v,fun z hz h => ?_⟩
      have := p.e.injOn hz hy h
      subst z
      rfl
    exact ⟨0,fun z hz h => (hx ⟨z,hz,h⟩).elim⟩
  choose Y hY using lift
  have eq (z : V) (hz : z ∈ p.e.source) : Y (p.e z) = p.push z v :=
    (hY (p.e z) z hz rfl).symm
  refine ⟨Y,?_,eq⟩
  intro x hx
  let c := fun y => (⟨p.e.symm y,v⟩ : TangentBundle 𝓘(ℝ,V) V)
  have sc : ContMDiffAt p.M.model (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞ c x :=
    (contMDiff_vectorSpace_iff_contDiff.mpr
      (show ContDiff ℝ ∞ (fun _ : V => v) from contDiff_const)).contMDiffAt.comp x
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hx))
  have t := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds
    (p.e.map_target hx))).contMDiffAt_tangentMap (X := c x) (m := ∞) (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.comp x sc).congr_of_eventuallyEq
  filter_upwards [p.e.open_target.mem_nhds hx] with y hy
  obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hy
  have ce : c (p.e z) = (⟨z,v⟩ : TangentBundle 𝓘(ℝ,V) V) := by
    unfold c
    rw [p.e.left_inv hz]
  rw [Function.comp_apply,ce,eq z hz]
  rfl

lemma density_cont (p : Patch) : ContinuousOn p.density p.e.source := by
  have coeff (u v : X) : ContinuousOn (fun z => p.metric z u v) p.e.source := by
    obtain ⟨Y,sy,ey⟩ := chart_vector p u
    obtain ⟨Z,sz,ez⟩ := chart_vector p v
    apply ((p.g.smooth _ p.e.open_target _ _ sy sz).continuousOn.comp p.e.continuousOn
      p.e.mapsTo).congr
    intro y hy
    simp only [Function.comp_apply,ey y hy,ez y hy,Patch.metric]
  let f : X → Matrix I I ℝ := fun y => Matrix.of fun i j => p.metric y (unitVec i) (unitVec j)
  have hf : ContinuousOn f p.e.source := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun j => coeff _ _
  exact (continuous_id.matrix_det.comp_continuousOn hf).sqrt

lemma push_bij {z : X} (hz : z ∈ p.e.source) : Function.Bijective (p.push z) := by
  have h : p.e.MDifferentiable 𝓘(ℝ,V) p.M.model :=
    ⟨p.smooth.mdifferentiableOn (by simp),p.invSmooth.mdifferentiableOn (by simp)⟩
  exact h.mfderiv_bijective hz

lemma on_shell {a b : X → ℝ} (v : vanishes BoundaryHodge.ball a)
    (eq : a =ᵐ[volume.restrict (shell r 1 : Set X)] b)
    (off : ∀ x ∈ BoundaryHodge.ball, x ∉ shell r 1 → a x = b x) :
    vanishes BoundaryHodge.ball b := by
  have e : a =ᵐ[volume.restrict (BoundaryHodge.ball : Set X)] b := by
    rw [EventuallyEq,ae_restrict_iff' BoundaryHodge.ball.isOpen.measurableSet]
    rw [EventuallyEq,ae_restrict_iff' (shell r 1).isOpen.measurableSet] at eq
    filter_upwards [eq] with x hx h
    by_cases k : x ∈ shell r 1
    · exact hx k
    exact off x h k
  exact ⟨v.1.congr e,(integral_congr_ae e.symm).trans v.2⟩

/-- Two powers of R come from the curvature and one from the test derivative.
The coordinate function used in the flux is unscaled. -/
def scaledDiv (p : Patch) (R : ℝ) (D : p.M → ℝ) (x : X) :=
  R^3 * (p.density (R • x) * D (p.e (R • x)))

lemma scaled_integrable (hR : 0 < R) (hp : R < p.R) {D : p.M → ℝ} (hc : Continuous D) :
    IntegrableOn (scaledDiv p R D) (BoundaryHodge.ball : Set X) := by
  have inc : MapsTo (fun x : X => R • x) (Metric.closedBall 0 1) p.e.source := by
    intro x hx
    rw [p.src,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le]
    exact (mul_le_of_le_one_right hR.le (by simpa [Metric.mem_closedBall] using hx)).trans_lt hp
  have sc : Continuous (fun x : X => R • x) := by fun_prop
  have cd := (density_cont p).comp sc.continuousOn inc
  have ce := p.e.continuousOn.comp sc.continuousOn inc
  exact ((continuousOn_const.mul (cd.mul (hc.comp_continuousOn ce))).integrableOn_compact
    (isCompact_closedBall (0 : X) 1)).mono_set Metric.ball_subset_closedBall

lemma cov_mem (o : IsOpen U) (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie)
    (hp : SmoothMatrix U ψ) (mp : ∀ y ∈ U, ψ y ∈ G.lie) (hx : x ∈ U)
    (v : Tangent M x) : cov A ψ x v ∈ G.lie := by
  rw [cov,add_sub_assoc]
  exact G.lie.add_mem (diff_mem (show S x ψ from fun i j =>
    (hp i j).contMDiffAt (o.mem_nhds hx)) v _ (eventually_of_mem (o.mem_nhds hx) mp))
    (bracket_mem G (ha x hx v) (mp x hx))

lemma scale_pair (F : Form M n 2) (A : Form M n 1) (ψ : M → Mat n)
    (R : ℝ) (u v w : Tangent M x) :
    G.inner (F x ![R • u,R • v]) (cov A ψ x (R • w)) =
    R^3 * G.inner (F x ![u,v]) (cov A ψ x w) := by
  rw [firstMap_smul,← rightMap_apply,map_smul,(cov_linear A ψ x).map_smul]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,rightMap_apply]
  ring

lemma scaled_zero (hR : 0 < R) (hp : R < p.R) {D : p.M → ℝ}
    (P : ChartPartition p.M) (hc : Continuous D) (hk : HasCompactSupport D)
    (sub : tsupport D ⊆ p.e '' Metric.ball 0 R) (hz : Gauge.integral p.g P D = 0) :
    vanishes BoundaryHodge.ball (scaledDiv p R D) := by
  rw [p.volume_change P hp.le ((density_cont p).mono (p.sub hp.le)) D hc hk sub] at hz
  have e := zoom_integral (fun y => p.density y * D (p.e y)) 0 hR
  simp only [zoom,zero_add,hz,mul_zero] at e
  refine ⟨scaled_integrable hR hp hc,?_⟩
  change (∫ x in Metric.ball (0 : X) 1, R^3 * (p.density (R • x) * D (p.e (R • x)))) = 0
  rw [integral_const_mul,e,mul_zero]

variable {G} {A : Form p.M n 1} {F : Form p.M n 2} {b : Forms n 2}
  {φ h : X → Mat n}

/-- Express the flux divergence in the chart and apply invariance on the Lie algebra. -/
lemma component_eq (hR : 0 < R) (hp : R < p.R) (t : I)
    (s : SmoothOnForm (region p R r) A)
    (ha : ∀ y ∈ region p R r, ∀ v, part A y v ∈ G.lie)
    (hf : Curvature (region p R r) A F) (ym : YangMillsOn (region p R r) p.g A)
    {ψ : p.M → Mat n} (sp : SmoothMatrix (region p R r) ψ)
    (mp : ∀ y ∈ region p R r, ψ y ∈ G.lie)
    (sf : ScalarOn p.M (region p R r) (coord p t))
    (hh : ∀ u v, ContDiffOn ℝ ∞ (fun x => h x u v) (shell r 1))
    (hu : ∀ x ∈ shell r 1, h x ∈ G.carrier)
    (ht : Test BoundaryHodge.ball G φ)
    (he : ∀ x ∈ shell r 1, ψ (p.e (R • x)) * h x = h x * φ x)
    {x : X} (hx : x ∈ shell r 1)
    (dh : ∀ i, dTest h i x = h x * value (b i) x - pullA p R A i x * h x)
    (fb : ∀ i j, strength b i j x = (h x)ᴴ * pullF p R F i j x * h x) :
    scaledDiv p R (divergence p.g (flux p.g G F ψ (coord p t))) x =
      component G p R b t φ x := by
  have o : IsOpen (region p R r) := region_open hR hp
  have hy : p.e (R • x) ∈ region p R r := ⟨_,⟨_,hx,rfl⟩,rfl⟩
  have z := source_mem hR hp hx.2
  let L := LinearEquiv.ofBijective (p.push (R • x)).toLinearMap (push_bij z)
  have dψ := cov_transport (A := A) (b := b) z (show S (p.e (R • x)) ψ from
    fun a c => (sp a c).contMDiffAt (o.mem_nhds hy))
    (fun a c => ((hh a c).contDiffAt ((shell r 1).isOpen.mem_nhds hx)).differentiableAt (by simp))
    (fun a c => (ht.2.2.2 a c).differentiable (by simp) x)
    (G.unitary _ (hu x hx)) (eventually_of_mem ((shell r 1).isOpen.mem_nhds hx) he)
  unfold scaledDiv component
  rw [flux_divergence p.g G o s ha hf ym sp mp sf hy,
    trace_cov_basis p.g G p.dim (unitVec.map L) F A ψ (coord p t) t (coord_deriv z t),
    mul_left_comm]
  congr 1
  simp only [metricField,Patch.metric,Module.Basis.map_apply,L,LinearEquiv.ofBijective_apply,
    ContinuousLinearMap.coe_coe,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [fb,← dψ k (dh k)]
  unfold pullF
  rw [G.invariant _ (hu x hx) _ (curvature_mem G o s ha hf hy _ _)
    _ (cov_mem G o ha sp mp hy _)]
  simp only [map_smul,scale_pair]
  ring

lemma component_vanishes (d : Data p G) (hR : 0 < R) (hp : R < p.R)
    (orig : original d R A F) (hr : 0 < r) (ap : approx G p R r A b h)
    (fb : ∀ᵐ x ∂volume.restrict (shell r 1 : Set X), ∀ i k,
      strength b i k x = (h x)ᴴ * pullF p R F i k x * h x)
    (t : I) (ht : Test BoundaryHodge.ball G φ)
    (hs : tsupport φ ⊆ (shell r 1 : Set X)) :
    vanishes BoundaryHodge.ball (component G p R b t φ) := by
  obtain ⟨_,sa,ma,hf,ym⟩ := orig
  obtain ⟨_,_,_,hh,hu,dh⟩ := ap
  let W := region p R r
  let K := (fun x => p.e (R • x)) '' tsupport φ
  let ψ := lifted p R h φ
  have o : IsOpen W := region_open hR hp
  have sub := region_sub p hR hr
  have wt : W ⊆ p.e.target := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact p.e.map_source (source_mem hR hp hx.2)
  have ks : K ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,hs hx,rfl⟩,rfl⟩
  have hk : IsCompact K := IsCompact.image_of_continuousOn ht.1
    (p.e.continuousOn.comp (show Continuous (fun x : X => R • x) by fun_prop).continuousOn
      (fun x hx => source_mem hR hp (hs hx).2))
  have sp : SmoothMatrix W ψ := lifted_smooth hR hp hh ht.2.2.2
  have mp : ∀ y ∈ W, ψ y ∈ G.lie := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    unfold ψ
    rw [lifted_eval hR hp h φ hx.2]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      conjugate_mem G (ht.2.2.1 x) (G.inv _ (hu x hx))
  have sf := (coord_smooth p t).mono wt
  have sw : SmoothOnForm W A := fun V hv hvw => sa V hv (hvw.trans sub)
  have mw : ∀ y ∈ W, ∀ v, part A y v ∈ G.lie := fun y hy => ma y (sub hy)
  have fw : Curvature W A F := ⟨fun V hv hvw => hf.1 V hv (hvw.trans sub),
    fun y hy => hf.2 y (sub hy)⟩
  have yw : YangMillsOn W p.g A := by
    obtain ⟨H,c,a⟩ := ym
    exact ⟨H,⟨fun V hv hvw => c.1 V hv (hvw.trans sub),fun y hy => c.2 y (sub hy)⟩,
      fun y hy => a y (sub hy)⟩
  obtain ⟨P⟩ := chartPartition (p.e 0)
  obtain ⟨hc,cs,hz⟩ := compact_flux p.g G o fw.1 sp sf hk ks (lifted_off hR p h φ)
    (Disjoint.mono_left (ks.trans wt) p.inside) P
  have hk' := hk.of_isClosed_subset (isClosed_tsupport _) cs
  apply on_shell (r := r) (scaled_zero hR hp P hc hk'
    (cs.trans (ks.trans (sub.trans (image_mono sdiff_subset)))) hz)
  · filter_upwards [dh,fb,ae_restrict_mem (shell r 1).isOpen.measurableSet] with x a c hx
    refine component_eq hR hp t sw mw fw yw sp mp sf hh hu ht ?_ hx a c
    intro y hy
    unfold ψ
    rw [lifted_eval hR hp h φ hy.2,mul_assoc _ (h y)ᴴ,(G.unitary _ (hu y hy)).1,mul_one]
  intro x hx hn
  have nx : ‖x‖ < 1 := by simpa [BoundaryHodge.ball,Metric.mem_ball] using hx
  have no : p.e (R • x) ∉ K := by
    rintro ⟨y,hy,e⟩
    have eq := p.e.injOn (source_mem hR hp (hs hy).2) (source_mem hR hp nx) e
    have yx := smul_right_injective X hR.ne' eq
    exact hn (yx ▸ hs hy)
  rw [component_off G p R b t φ (mt (@hs x) hn)]
  simp only [scaledDiv,image_eq_zero_of_notMem_tsupport (mt (@cs _) no),mul_zero]

end IndexGeometry.GEO12.YM.Puncture.Limit.PunctureExteriorYM

namespace IndexGeometry.GEO12.YM.Puncture.Limit
open PunctureExteriorYM
set_option synthInstance.maxSize 4096
theorem exterior_tests : Specs.IndexGeometry.GEO12.punctureExteriorYM := by
  intro n G p d R hR hp A F orig r hr _ b h ap fb φ ht hs
  simp_rw [combine G p R b φ]
  exact sum_vanishes _ fun t => component_vanishes d hR hp orig hr ap fb t (ht t) (hs t)
end IndexGeometry.GEO12.YM.Puncture.Limit
