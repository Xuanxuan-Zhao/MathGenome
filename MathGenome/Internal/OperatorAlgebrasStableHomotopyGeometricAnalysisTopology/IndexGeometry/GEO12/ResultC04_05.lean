import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul

noncomputable section
open scoped Manifold ContDiff
open Filter Topology Set
namespace IndexGeometry.GEO12.Bochner
open Geometry TensorCalculus Transport.Native
open MapEnergy (differential energyDensity mapHessian tension pullbackDerivative)
variable {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
  {u : M → N} {x : M} {b : Frame M x}

namespace MapFormula

theorem frame_exists (x : M) : ∃ b : Frame M x, orthonormal g x b := by
  let : FiniteDimensional ℝ (Tangent M x) := Module.Finite.of_basis (basis x)
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := g.g x) ⟨g.symm x⟩
  have hd : Module.finrank ℝ (Tangent M x) = M.dim := by
    rw [Module.finrank_eq_card_basis (basis x), Fintype.card_fin]
  let e := finCongr hd
  let a := fun i => Real.sqrt (g.g x (c i) (c i))
  have hp i := g.positive x (c i) (c.ne_zero i)
  let w := fun i => (Units.mk0 (a i) (Real.sqrt_pos.mpr (hp i)).ne')⁻¹
  refine ⟨(c.unitsSMul w).reindex e, ?_⟩
  unfold orthonormal
  ext i j
  simp only [gram, Matrix.of_apply, Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply,
    Matrix.one_apply]
  change g.g x ((a (e.symm i))⁻¹ • c (e.symm i)) ((a (e.symm j))⁻¹ • c (e.symm j)) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hp _).le, inv_mul_cancel₀ (hp _).ne']
  · rw [ite_eq_right hij, hc (e.symm.injective.ne hij), mul_zero, mul_zero]

theorem expand (hb : orthonormal g x b) (v : Tangent M x) :
    ∑ i, g.g x (b i) v • b i = v := by
  have he (i) : g.g x (b i) = b.coord i := by
    apply b.ext
    intro j
    have E : g.g x (b i) (b j) = (1 : Matrix (Fin M.dim) _ ℝ) i j :=
      congrArg (fun A : Matrix (Fin M.dim) _ ℝ => A i j) hb
    simp [E, Matrix.one_apply, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  simp only [he, Module.Basis.coord_apply, b.sum_repr]

theorem trace_frame (hb : orthonormal g x b) (B : Tangent M x →ₗ[ℝ] Cotangent M x) :
    traceMetric g x (fun v w => B v w) = ∑ i, B (b i) (b i) := by
  have E i : B (b i) (b i) =
      ∑ j, (basis x).coord j (b i) * B (basis x j) (b i) := by
    conv_lhs => arg 1; rw [← (basis x).sum_repr (b i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [E]
  rw [Finset.sum_comm]
  unfold traceMetric
  refine Finset.sum_congr rfl fun j _ => ?_
  have H := coord_inverse g (sharp g x (B (basis x j))) j
  simp only [g.symm x (sharp g x _), metricDual M g x (B (basis x j))] at H
  rw [← H]
  conv_lhs => rw [← expand g hb (sharp g x (B (basis x j)))]
  simp only [map_sum, map_smul, smul_eq_mul, metricDual M g x (B (basis x j)), mul_comm]

def pullMetric (u : M → N) : BilinearField M := fun y =>
  (h.g (u y)).compl₁₂ (differential u y).toLinearMap (differential u y).toLinearMap

theorem nonneg (v : Tangent M x) : 0 ≤ g.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.positive x v hv).le

theorem energy_trace (u : M → N) : energyDensity g h u = fun y =>
    contraction g (pullMetric h u) y / 2 := by
  funext y
  obtain ⟨c,hc⟩ := frame_exists g y
  change Real.sqrt (contraction g (pullMetric h u) y) ^ 2 / 2 = _
  rw [Real.sq_sqrt]
  unfold contraction
  rw [trace_frame g hc (pullMetric h u y)]
  exact Finset.sum_nonneg fun i _ => nonneg h (differential u y (c i))

theorem energy_frame (u : M → N) (hb : orthonormal g x b) :
    2 * energyDensity g h u x = ∑ i, h.g (u x) (differential u x (b i)) (differential u x (b i)) := by
  rw [energy_trace, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact trace_frame g hb (pullMetric h u x)

variable {U : Set M} {X Y : TangentField M} {S : Along u}

theorem derivative_eq (hu : Smooth M N u) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn u U S) (X : TangentField M) :
    pullbackDerivative h u S x (X x) = alongD u h X S x := by
  let a := u x
  let Z := extend a (S x)
  let c := fun y => components a (u y) (S y)
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x :=
    mdifferentiableAt_pi_space.mpr fun i => coeff_diff hu ho hx hs i
  have hz := alongD_pull h hu (isOpen_extChartAt_source a) (mem_extChartAt_source a)
    (extend_smooth a (S x)) X
  let L := mfderiv M.model 𝓘(ℝ, Model N) c x (X x)
  let A := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a
  have hA : A (A.inverse L) = L :=
    ((isInvertible_mfderiv_extChartAt (I := N.model) (mem_extChartAt_source a)).inverse_apply_eq.mp rfl).symm
  change A.inverse L + leviCivita h (extend a (S x)) a (push u X x) = _
  rw [← hz]
  apply coframe_ext
  intro i
  have hL : coframe a i a (A.inverse L) = d (coeff u S a i) x (X x) := by
    let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (c x) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    change (A (A.inverse L)) i = mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ c) x (X x)
    rw [hA, mfderiv_comp_apply x hp hc, mfderiv_eq_fderiv, π.fderiv]
    rfl
  have he : coeff u (pull u Z) a i =ᶠ[𝓝 x] fun _ => components a a (S x) i := by
    filter_upwards [(patch_open hu a).mem_nhds (patch_self u x)] with y hy
    exact congrFun ((isInvertible_mfderiv_extChartAt (I := N.model)
      (show u y ∈ (extChartAt N.model a).source from hy)).inverse_apply_eq.mp
        (show _ = Z (u y) from rfl)).symm i
  have h0 : d (coeff u (pull u Z) a i) x (X x) = 0 := by
    rw [d_congr he, d, mfderiv_const]
    rfl
  have hZ : pull u Z x = S x := extend_self _ _
  rw [map_add, hL, coframe_alongD, coframe_alongD, h0, hZ]
  ring

theorem transfer (u : M → N) (hb : orthonormal g x b) {c : Frame N (u x)}
    (hc : orthonormal h (u x) c) (A : Tangent M x →ₗ[ℝ] Tangent N (u x)) :
    (∑ i, h.g (u x) (A (b i)) (differential u x (b i))) =
    ∑ j, h.g (u x) (c j) (A (tangentPart h g u x (c j))) := by
  have E i : h.g (u x) (A (b i)) (differential u x (b i)) =
      ∑ j, g.g x (b i) (tangentPart h g u x (c j)) * h.g (u x) (c j) (A (b i)) := by
    conv_lhs => rw [h.symm, ← expand h hc (differential u x (b i))]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, g.symm x (b i), tangent_pair]
    rfl
  simp_rw [E]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← expand g hb (tangentPart h g u x (c j))]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem ricci_bound (u : M → N) (hb : orthonormal g x b) (K : ℝ)
    (hr : ∀ y v, -K * g.g y v v ≤ ricci g y v v) :
    -K * (2 * energyDensity g h u x) ≤
    ∑ i, h.g (u x) (differential u x (sharp g x (ricci g x (b i)))) (differential u x (b i)) := by
  obtain ⟨c,hc⟩ := frame_exists h (u x)
  let A := (differential u x).toLinearMap
  let R := raiseEnd g (ricciForm g) x
  rw [energy_frame g h u hb]
  change -K * (∑ i, h.g (u x) (A (b i)) (differential u x (b i))) ≤
    ∑ i, h.g (u x) ((A.comp R) (b i)) (differential u x (b i))
  rw [transfer g h u hb hc A, transfer g h u hb hc (A.comp R), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let v := tangentPart h g u x (c j)
  have e (w) : h.g (u x) (c j) (A w) = g.g x v w :=
    (tangent_pair h g (f := u) (c j) w).symm
  rw [LinearMap.comp_apply, e, e, g.symm x v (R _)]
  exact (hr x v).trans_eq (raise_pair g (ricciForm g) x v v).symm

theorem pullMetric_smooth (hu : Smooth M N u) : bilinearOn U (pullMetric h u) := by
  intro V ho _ X Y hX hY y hy
  exact (along_metric h hu ho hy (along_push hu ho hX)
    (along_push hu ho hY) X).1.contMDiffWithinAt

theorem energy_smooth (hu : Smooth M N u) : ScalarOn M univ (energyDensity g h u) := by
  rw [energy_trace]
  simp only [div_eq_mul_inv]
  exact (contraction_smooth g _ isOpen_univ (pullMetric_smooth h hu)).mul contMDiffOn_const

theorem second_eq (hu : Smooth M N u) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    secondForm h g u X Y x = mapHessian g h u x (X x) (Y x) := by
  have aux {P Q : TangentField M} (hq : VectorFieldOn M U Q) :
      secondForm h g u P Q x =
      pullbackDerivative h u (push u Q) x (P x) -
        differential u x (leviCivita g Q x (P x)) := by
    rw [derivative_eq h hu ho hx (along_push hu ho hq)]
    rfl
  let Z := extend x (Y x)
  have hz := extend_smooth x (Y x)
  have he : secondForm h g u Y X x = secondForm h g u Z X x := by
    rw [aux hX, aux hX, show Z x = Y x from extend_self _ _]
  have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have hm : x ∈ U ∩ (extChartAt M.model x).source := ⟨hx, mem_extChartAt_source _⟩
  rw [second_symm h g hu ho hx hX hY, he,
    second_symm h g hu hv hm (hz.mono inter_subset_right) (hX.mono inter_subset_left)]
  change alongD u h X (push u Z) x - _ = pullbackDerivative h u (push u Z) x (X x) - _
  rw [derivative_eq h hu (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (along_push hu (isOpen_extChartAt_source x) hz) X]
  rfl

theorem hessian_symm (hu : Smooth M N u) (v w : Tangent M x) :
    mapHessian g h u x v w = mapHessian g h u x w v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have he := second_symm h g hu ho hx (extend_smooth x v) (extend_smooth x w)
  rw [second_eq g h hu ho hx (extend_smooth x v) (extend_smooth x w),
    second_eq g h hu ho hx (extend_smooth x w) (extend_smooth x v), extend_self, extend_self] at he
  exact he

theorem metric_derivative (hu : Smooth M N u) (p v w : Tangent M x) :
    bilinearD g (pullMetric h u) x p v w =
      h.g (u x) (mapHessian g h u x p v) (differential u x w) +
      h.g (u x) (differential u x v) (mapHessian g h u x p w) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := (along_metric h hu ho hx (along_push hu ho (extend_smooth x v))
    (along_push hu ho (extend_smooth x w)) (extend x p)).2
  have E (a : Tangent M x) : alongD u h (extend x p) (push u (extend x a)) x =
      mapHessian g h u x p a + differential u x (leviCivita g (extend x a) x p) := by
    have r := second_eq g h hu ho hx (extend_smooth x p) (extend_smooth x a)
    simp only [secondForm, Pi.sub_apply, push, Transport.pushed, nabla, extend_self] at r
    exact sub_eq_iff_eq_add.mp r
  unfold act alongPair at e
  rw [E, E] at e
  simp only [push, Transport.pushed, extend_self, map_add, LinearMap.add_apply] at e
  unfold bilinearD pullMetric
  simp only [LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, differential] at *
  linarith only [e]

theorem energy_derivative (hu : Smooth M N u) (p : Tangent M x) :
    d (energyDensity g h u) x p =
    traceMetric g x fun v w =>
      h.g (u x) (mapHessian g h u x p v) (differential u x w) := by
  let A := contraction g (pullMetric h u)
  have ha : DiffScalar x A := diff_scalar_on isOpen_univ (mem_univ x)
    (contraction_smooth g _ isOpen_univ (pullMetric_smooth h hu))
  have e : energyDensity g h u = fun y => A y * (2 : ℝ)⁻¹ := by
    rw [energy_trace]
    simp only [A, div_eq_mul_inv]
  rw [e, d_mul ha (mdifferentiableAt_const), show d (fun _ : M => (2 : ℝ)⁻¹) x p = 0 by
    rw [d, mfderiv_const]; rfl]
  unfold A
  rw [contraction_derivative g _ isOpen_univ (mem_univ x) (pullMetric_smooth h hu)]
  let B := fun v w => h.g (u x) (mapHessian g h u x p v) (differential u x w)
  have eq : traceMetric g x (bilinearD g (pullMetric h u) x p) =
      traceMetric g x B + traceMetric g x (fun v w => B w v) := by
    simp only [traceMetric, B, metric_derivative g h hu,
      h.symm (u x) (differential u x _) (mapHessian g h u x p _), mul_add,
      Finset.sum_add_distrib]
  rw [eq, trace_swap g B]
  change _ = traceMetric g x B
  ring

theorem flow_slice {I : Set ℝ} {F : ℝ → M → N} (hf : MapEnergy.heatFlow g h I F)
    {t : ℝ} (ht : t ∈ I) : Smooth M N (F t) := by
  have H : ContMDiff M.model ((𝓘(ℝ, ℝ)).prod M.model) ∞ (fun x : M => (t,x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp (hf.1.comp H.contMDiffOn (fun _ _ => ⟨ht, mem_univ _⟩))

def tensionTerm (u : M → N) (x : M) (b : Frame M x) : ℝ :=
  ∑ i, h.g (u x) (pullbackDerivative h u (tension g h u) x (b i)) (differential u x (b i))

theorem pointwise_bound (hu : Smooth M N u) (hb : orthonormal g x b)
    (K : ℝ) (hr : ∀ y v, -K * g.g y v v ≤ ricci g y v v)
    (hn : ∀ y v w, rm h y v w w v ≤ 0)
    (formula : Specs.IndexGeometry.GEO12.Bochner.identity) :
    tensionTerm g h u x b - laplacian g (energyDensity g h u) x ≤
    2 * K * energyDensity g h u x := by
  let A := fun k i => mapHessian g h u x (b k) (b i)
  let V := fun i => differential u x (b i)
  have hA : 0 ≤ ∑ i, ∑ k, h.g (u x) (A k i) (A k i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => nonneg h _
  have hN : (∑ i, ∑ k, rm h (u x) (V k) (V i) (V i) (V k)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun k _ => hn _ _ _
  rw [formula g h u hu x b hb]
  unfold tensionTerm
  dsimp only [A, V] at *
  linarith only [hN, hA, ricci_bound g h u hb K hr]

theorem estimate_of_derivative (formula : Specs.IndexGeometry.GEO12.Bochner.identity)
    (dt : ∀ {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
      (I : Set ℝ) (F : ℝ → M → N), I.OrdConnected → MapEnergy.heatFlow g h I F →
      ∀ t ∈ I, ∀ (x : M) (b : Frame M x), orthonormal g x b →
        HasDerivWithinAt (fun s => energyDensity g h (F s) x)
          (tensionTerm g h (F t) x b) I t) :
    Specs.IndexGeometry.GEO12.Bochner.estimate := by
  intro M N g h K hr hn I F hi hf t ht x
  obtain ⟨b,hb⟩ := frame_exists g x
  exact ⟨_, dt g h I F hi hf t ht x b hb,
    pointwise_bound g h (flow_slice g h hf ht) hb K hr hn formula⟩

theorem derivative_trace_frame (hb : orthonormal g x b) (B : BilinearField M)
    (ho : IsOpen U) (hx : x ∈ U) (hs : bilinearOn U B) (p : Tangent M x) :
    d (contraction g B) x p = ∑ i, bilinearD g B x p (b i) (b i) := by
  let C : BilinearField M := fun y => (B y).flip
  have hc : bilinearOn U C := fun V hv hu Y Z hY hZ => hs V hv hu Z Y hZ hY
  have e (v w) : bilinearD g B x p v w = bilinearD g C x p w v := by
    simp only [bilinearD, C, LinearMap.flip_apply]
    ring
  let L := fun (D : BilinearField M) (v : Tangent M x) =>
    g.g x (leviCivita g (fun y => raiseEnd g D y (extend x v y)) x p -
      raiseEnd g D x (leviCivita g (extend x v) x p))
  let A : Tangent M x →ₗ[ℝ] Cotangent M x := {
    toFun := L B
    map_add' := by
      intro v w
      ext z
      change L B (v+w) z = L B v z + L B w z
      simp only [L, ← bilinearD_end g B ho hx hs, e, bilinearD_end g C ho hx hc, map_add]
    map_smul' := by
      intro r v
      ext z
      change L B (r • v) z = r • L B v z
      simp only [L, ← bilinearD_end g B ho hx hs, e, bilinearD_end g C ho hx hc, map_smul] }
  rw [contraction_derivative g B ho hx hs]
  rw [show bilinearD g B x p = fun v w => A v w from funext fun v => funext fun w => bilinearD_end g B ho hx hs p v w]
  exact trace_frame g hb A

theorem laplace_frame (hb : orthonormal g x b) {f : M → ℝ} (hf : ScalarOn M univ f) :
    laplacian g f x = ∑ i, (d (act (extend x (b i)) f) x (b i) -
      d f x (leviCivita g (extend x (b i)) x (b i))) := by
  let α : OneForm M := fun y => (mvfderiv M.model f y).toLinearMap
  have ha : CovectorFieldOn M univ α := fun V hv hs Y hY =>
    directional_smooth hv (hf.mono hs) hY
  have hg : VectorFieldOn M univ (gradient g f) := raised_smooth g isOpen_univ ha
  let L := leviLinear g (diff_of_smooth isOpen_univ (mem_univ x) hg)
  refine (trace_frame g hb ((g.g x).comp L)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := covectorD_eval g (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (show CovectorFieldOn M (extChartAt M.model x).source α from
      fun V hv _ => ha V hv (subset_univ _)) (extend_smooth x (b i)) (extend_smooth x (b i))
  simp only [covectorD, nabla, dualD, extend_self] at e
  exact e

def hessLeft (u : M → N) (x : M) (w : Tangent M x) :
    Tangent M x →ₗ[ℝ] Tangent N (u x) :=
  let V := push u (extend x w)
  let c := fun y => components (u x) (u y) (V y)
  let A := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model (u x)) (u x)).inverse
  A.toLinearMap.comp (mfderiv M.model 𝓘(ℝ, Model N) c x).toLinearMap +
    (leviLinear h (diff_extend (V x))).comp (differential u x).toLinearMap -
    (differential u x).toLinearMap.comp (leviLinear g (diff_extend w))

def H (hu : Smooth M N u) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] Tangent N (u x) where
  toFun v := hessLeft g h u x v
  map_add' v w := by
    ext z
    change mapHessian g h u x z (v+w) = mapHessian g h u x z v + mapHessian g h u x z w
    rw [hessian_symm g h hu z, hessian_symm g h hu z, hessian_symm g h hu z]
    exact map_add (hessLeft g h u x z) v w
  map_smul' r v := by
    ext z
    change mapHessian g h u x z (r • v) = r • mapHessian g h u x z v
    rw [hessian_symm g h hu z, hessian_symm g h hu z]
    exact map_smul (hessLeft g h u x z) r v

def energyForm (hu : Smooth M N u) (X : TangentField M) : BilinearField M := fun y =>
  (h.g (u y)).compl₁₂ (H g h hu y (X y)) (differential u y).toLinearMap

def tensionForm (hu : Smooth M N u) (S : Along u) : BilinearField M := fun y =>
  (H g h hu y).compr₂ (h.g (u y) (S y))

theorem energyForm_eval (hu : Smooth M N u) (X : TangentField M) (y : M) (v w : Tangent M y) :
    energyForm g h hu X y v w =
    h.g (u y) (mapHessian g h u y v (X y)) (differential u y w) := rfl

theorem tensionForm_eval (hu : Smooth M N u) (S : Along u) (y : M) (v w : Tangent M y) :
    tensionForm g h hu S y v w = h.g (u y) (S y) (mapHessian g h u y w v) := rfl

theorem energyForm_trace (hu : Smooth M N u) (X : TangentField M) :
    act X (energyDensity g h u) = contraction g (energyForm g h hu X) := by
  funext y
  rw [act, energy_derivative g h hu]
  simp only [contraction, traceMetric, energyForm_eval, hessian_symm g h hu (X y)]

theorem tensionForm_trace (hu : Smooth M N u) (S : Along u) :
    contraction g (tensionForm g h hu S) = alongPair h S (tension g h u) := by
  funext y
  change traceMetric g y (fun v w => h.g (u y) (S y) (mapHessian g h u y w v)) = _
  rw [trace_swap g (fun v w => h.g (u y) (S y) (mapHessian g h u y v w))]
  simp only [alongPair, tension, map_sum, map_smul, smul_eq_mul, traceMetric]

theorem energyForm_smooth (hu : Smooth M N u) (hX : VectorFieldOn M U X) :
    bilinearOn U (energyForm g h hu X) := by
  intro V hv hs Y Z hy hz
  apply ContMDiffOn.congr (f := alongPair h (secondForm h g u Y X) (push u Z))
  · exact fun y hm => (along_metric h hu hv hm
      (second_smooth h g hu hv hy (hX.mono hs)) (along_push hu hv hz) Y).1.contMDiffWithinAt
  intro y hm
  rw [energyForm_eval, alongPair, second_eq g h hu hv hm hy (hX.mono hs)]
  rfl

theorem tensionForm_smooth (hu : Smooth M N u) (hs : AlongOn u U S) :
    bilinearOn U (tensionForm g h hu S) := by
  intro V hv ht Y Z hy hz
  apply ContMDiffOn.congr (f := alongPair h S (secondForm h g u Z Y))
  · exact fun y hm => (along_metric h hu hv hm (hs.mono ht)
      (second_smooth h g hu hv hz hy) Y).1.contMDiffWithinAt
  intro y hm
  rw [tensionForm_eval, alongPair, second_eq g h hu hv hm hz hy]

theorem tension_smooth (hu : Smooth M N u) : AlongOn u univ (tension g h u) := by
  intro a i
  let S := pull u (raised h (coframe a i))
  have hs : AlongOn u (univ ∩ patch u a) S :=
    along_pull hu (isOpen_extChartAt_source a) (fun _ hy => hy.2)
      (raised_smooth h (isOpen_extChartAt_source a) (coframe_smooth i))
  have he := contraction_smooth g _ (isOpen_univ.inter (patch_open hu a))
    (tensionForm_smooth g h hu hs)
  rw [tensionForm_trace] at he
  apply he.congr
  intro y _
  exact (metricDual N h (u y) (coframe a i (u y)) (tension g h u y)).symm.trans (h.symm _ _ _)

def E (hu : Smooth M N u) (x : M) (p v : Tangent M x) :=
  bilinearD g (energyForm g h hu (extend x p)) x p v v -
    energyForm g h hu (nabla g (extend x p) (extend x p)) x v v

def T (hu : Smooth M N u) (x : M) (p v : Tangent M x) :=
  bilinearD g (tensionForm g h hu (push u (extend x v))) x v p p -
    tensionForm g h hu (alongD u h (extend x v) (push u (extend x v))) x p p

theorem laplace_sum (hu : Smooth M N u) (hb : orthonormal g x b) :
    laplacian g (energyDensity g h u) x = ∑ i, ∑ k, E g h hu x (b k) (b i) := by
  rw [laplace_frame g hb (energy_smooth g h hu)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  let X := extend x (b k)
  have he : d (energyDensity g h u) x (leviCivita g X x (b k)) =
      contraction g (energyForm g h hu (nabla g X X)) x := by
    rw [← energyForm_trace, act, nabla, show X x = b k from extend_self _ _]
  rw [he, energyForm_trace g h hu, derivative_trace_frame g hb _ (isOpen_extChartAt_source x)
    (mem_extChartAt_source x) (energyForm_smooth g h hu (extend_smooth x (b k)))]
  unfold E contraction
  rw [trace_frame g hb (energyForm g h hu (nabla g X X) x), Finset.sum_sub_distrib]

theorem tension_sum (hu : Smooth M N u) (hb : orthonormal g x b) (v : Tangent M x) :
    h.g (u x) (pullbackDerivative h u (tension g h u) x v) (differential u x v) =
    ∑ k, T g h hu x (b k) v := by
  let X := extend x v
  let S := push u X
  let A := alongD u h X S
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hs := along_push hu ho (extend_smooth x v)
  have hτ := (tension_smooth g h hu).mono (subset_univ (extChartAt M.model x).source)
  have e := (along_metric h hu ho hx hs hτ X).2
  have eq : alongPair h (push u (extend x v)) (alongD u h X (tension g h u)) x =
      h.g (u x) (pullbackDerivative h u (tension g h u) x v) (differential u x v) := by
    rw [alongPair, ← derivative_eq h hu ho hx hτ, h.symm]
    simp only [push, Transport.pushed, X, extend_self, differential]
  rw [eq, ← tensionForm_trace g h hu,
    ← tensionForm_trace g h hu (alongD u h X (push u (extend x v))), act,
    show X x = v from extend_self _ _,
    derivative_trace_frame g hb _ ho hx (tensionForm_smooth g h hu hs)] at e
  unfold T
  rw [Finset.sum_sub_distrib, ← trace_frame g hb (tensionForm g h hu A x)]
  exact (sub_eq_iff_eq_add'.mpr e).symm

theorem ricci_sum (hb : orthonormal g x b) (v : Tangent M x) :
    sharp g x (ricci g x v) = -∑ k, Transport.RAt g x (b k) v (b k) := by
  apply metric_ext g
  intro i
  rw [sharp_basis, ricci, map_neg, map_sum, ← Finset.sum_neg_distrib]
  let B := curvatureSlice g (extend x v) (extend x (basis x i)) x
  have e (z w) : B z w = rm g x z v (basis x i) w := by
    change rm g x z (extend x v x) (extend x (basis x i) x) w = _
    rw [extend_self, extend_self]
  rw [← show (fun a z => B a z) = (fun a z => rm g x a v (basis x i) z) from
    funext fun a => funext (e a), trace_frame g hb B]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e, lastSkew, g.symm x (basis x i)]
  rfl

def third (u : M → N) (X Y Z : TangentField M) (x : M) :=
  alongD u h X (secondForm h g u Y Z) x -
    secondForm h g u (nabla g X Y) Z x - secondForm h g u Y (nabla g X Z) x

theorem E_eval (hu : Smooth M N u) (p v : Tangent M x) :
    E g h hu x p v =
    h.g (u x) (third g h u (extend x p) (extend x v) (extend x p) x) (differential u x v) +
    h.g (u x) (mapHessian g h u x p v) (mapHessian g h u x p v) := by
  let X := extend x p
  let Y := extend x v
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hp := extend_smooth x p
  have hv := extend_smooth x v
  have he : (fun y => energyForm g h hu X y (Y y) (Y y)) =ᶠ[𝓝 x]
      alongPair h (secondForm h g u Y X) (push u Y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [energyForm_eval, alongPair, second_eq g h hu ho hy hv hp]
    rfl
  have hd := (along_metric h hu ho hx (second_smooth h g hu ho hv hp)
    (along_push hu ho hv) X).2
  unfold act at hd
  rw [show X x = p from extend_self _ _] at hd
  rw [E, bilinearD, d_congr he, hd, third]
  have ha := second_eq g h hu ho hx hp hv
  have hb : alongD u h X (push u Y) x =
      mapHessian g h u x p v + differential u x (leviCivita g Y x p) := by
    simp only [secondForm, Pi.sub_apply, push, Transport.pushed, nabla, extend_self] at ha
    exact sub_eq_iff_eq_add.mp ha
  simp only [alongPair, hb, energyForm_eval,
    second_eq g h hu ho hx (nabla_smooth g ho hp hv) hp,
    second_eq g h hu ho hx hv (nabla_smooth g ho hp hp),
    second_eq g h hu ho hx hv hp, X, Y, nabla, extend_self, hessian_symm g h hu v p,
    push, Transport.pushed, differential, map_add, map_sub, LinearMap.sub_apply]
  ring

theorem T_eval (hu : Smooth M N u) (p v : Tangent M x) :
    T g h hu x p v =
    h.g (u x) (third g h u (extend x v) (extend x p) (extend x p) x) (differential u x v) := by
  let X := extend x p
  let Y := extend x v
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hp := extend_smooth x p
  have hv := extend_smooth x v
  have he : (fun y => tensionForm g h hu (push u Y) y (X y) (X y)) =ᶠ[𝓝 x]
      alongPair h (push u Y) (secondForm h g u X X) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [tensionForm_eval, alongPair, second_eq g h hu ho hy hp hp]
  have hd := (along_metric h hu ho hx (along_push hu ho hv)
    (second_smooth h g hu ho hp hp) Y).2
  unfold act at hd
  rw [show Y x = v from extend_self _ _] at hd
  rw [T, bilinearD, d_congr he, hd, third, h.symm (u x) (_ - _) _]
  simp only [alongPair, tensionForm_eval, Y,
    second_eq g h hu ho hx (nabla_smooth g ho hv hp) hp,
    second_eq g h hu ho hx hp (nabla_smooth g ho hv hp),
    second_eq g h hu ho hx hp hp]
  simp only [nabla, extend_self, push, Transport.pushed, differential, map_sub]
  ring

theorem commute (hu : Smooth M N u) (p v : Tangent M x) :
    E g h hu x p v =
    h.g (u x) (mapHessian g h u x p v) (mapHessian g h u x p v) + T g h hu x p v -
    h.g (u x) (differential u x (Transport.RAt g x p v p)) (differential u x v) -
    rm h (u x) (differential u x p) (differential u x v) (differential u x v) (differential u x p) := by
  let X := extend x p
  let Y := extend x v
  have hc : third g h u X Y X x - third g h u Y X X x =
      ambientR h u X Y X x - push u (curvature g X Y X) x :=
    (differentialCommutator M N u h g hu _ (isOpen_extChartAt_source x) X Y X
      (extend_smooth x p) (extend_smooth x v) (extend_smooth x p) x (mem_extChartAt_source x)).2
  have he : ambientR h u X Y X x =
      Transport.RAt h (u x) (differential u x p) (differential u x v) (differential u x p) := by
    simp only [ambientR, X, Y, push, Transport.pushed, extend_self, differential]
  rw [he] at hc
  rw [E_eval g h hu, T_eval g h hu, sub_eq_iff_eq_add.mp hc,
    lastSkew h (differential u x p) (differential u x v) (differential u x v) (differential u x p)]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, rm, Transport.RAt,
    push, Transport.pushed, X, Y, differential]
  ring

section Time
variable {I : Set ℝ} {t : ℝ}

theorem mixed {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set V} {z : V} (ht : t ∈ I) (hz : z ∈ s)
    (hi : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s)
    (hi' : t ∈ closure (interior I)) (hs' : z ∈ closure (interior s))
    {f : ℝ × V → W} (hf : ContDiffWithinAt ℝ ∞ f (I ×ˢ s) (t,z)) (v : V) :
    HasDerivWithinAt (fun r => fderivWithin ℝ (fun y => f (r,y)) s z v)
      (fderivWithin ℝ (fun y => fderivWithin ℝ (fun r => f (r,y)) I t 1) s z v) I t := by
  let d := fderivWithin ℝ f (I ×ˢ s)
  have hu := hi.prod hs
  have hm : (t,z) ∈ I ×ˢ s := ⟨ht,hz⟩
  have hc : (t,z) ∈ closure (interior (I ×ˢ s)) := by
    rw [interior_prod_eq, closure_prod_eq]
    exact ⟨hi',hs'⟩
  have sym := (hf.isSymmSndFDerivWithinAt (by simp) hu hc hm).eq (1,0) (0,v)
  have hd := ((hf.fderivWithin_right (m := 1) hu (by simp) hm).differentiableWithinAt
    one_ne_zero).hasFDerivWithinAt
  have a := (hasFDerivWithinAt_id (𝕜 := ℝ) t I).prodMk (hasFDerivWithinAt_const z t I)
  have b := (hasFDerivWithinAt_const (𝕜 := ℝ) t z s).prodMk (hasFDerivWithinAt_id z s)
  have hd1 := ((hd.comp t a (fun _ hr => And.intro hr hz)).clm_apply
    (hasFDerivWithinAt_const (0,v) t I)).hasDerivWithinAt
  have hd2 := ((hd.comp z b (fun _ hy => And.intro ht hy)).clm_apply
    (hasFDerivWithinAt_const (1, (0 : V)) z s)).fderivWithin (hs z hz)
  have hnear : ∀ᶠ q in 𝓝[I ×ˢ s] (t,z), DifferentiableWithinAt ℝ f (I ×ˢ s) q := by
    have hh := (hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    rw [insert_eq_of_mem hm] at hh
    exact hh.mono fun q hq => hq.differentiableWithinAt one_ne_zero
  have he : (fun y => fderivWithin ℝ (fun r => f (r,y)) I t 1) =ᶠ[𝓝[s] z]
      fun y => d (t,y) (1,0) := by
    filter_upwards [self_mem_nhdsWithin, b.continuousWithinAt.tendsto_nhdsWithin (t := I ×ˢ s)
      (fun _ hy => And.intro ht hy) hnear] with y hy₀ hy
    have e := (hy.hasFDerivWithinAt.comp (f := fun r => (r,y)) t ((hasFDerivWithinAt_id t I).prodMk
      (hasFDerivWithinAt_const y t I)) (fun _ hr => And.intro hr hy₀)).fderivWithin (hi t ht)
    exact DFunLike.congr_fun e 1
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz)]
  unfold d
  simp only [Function.comp_apply] at hd2
  rw [hd2]
  have he' : (fun r => fderivWithin ℝ (fun y => f (r,y)) s z v) =ᶠ[𝓝[I] t]
      fun r => d (r,z) (0,v) := by
    filter_upwards [self_mem_nhdsWithin, a.continuousWithinAt.tendsto_nhdsWithin (t := I ×ˢ s)
      (fun _ hr => And.intro hr hz) hnear] with r hr hy
    have e := (hy.hasFDerivWithinAt.comp (f := fun y => (r,y)) z ((hasFDerivWithinAt_const r z s).prodMk
      (hasFDerivWithinAt_id z s)) (fun _ hy => And.intro hr hy)).fderivWithin (hs z hz)
    exact DFunLike.congr_fun e v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hd1 ⊢
  rw [← sym]
  exact hd1.congr_of_eventuallyEq he' (he'.eq_of_nhdsWithin ht)

variable {F : ℝ → M → N}

theorem curve_diff (hf : MapEnergy.heatFlow g h I F) (ht : t ∈ I) (x : M) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) N.model (fun r => F r x) I t := by
  have H : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod M.model) ∞ (fun r : ℝ => (r,x)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (hf.1.comp H.contMDiffOn (fun _ hr => ⟨hr,mem_univ _⟩) t ht).mdifferentiableWithinAt (by simp)

theorem chart_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ → N} (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) N.model c I t)
    (ht : UniqueDiffWithinAt ℝ I t) {f : N → V} (hf : MDifferentiableAt N.model 𝓘(ℝ, V) f (c t)) :
    fderivWithin ℝ (f ∘ c) I t 1 = mfderiv N.model 𝓘(ℝ, V) f (c t) (velocity c I t) := by
  have he := mfderiv_comp_mfderivWithin t hf hc (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ht)
  rw [mfderivWithin_eq_fderivWithin] at he
  exact DFunLike.congr_fun he (1 : ℝ)

theorem spatial_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : MDifferentiableAt M.model 𝓘(ℝ, V) f x) (v : Tangent M x) :
    fderivWithin ℝ (fun y => f ((extChartAt M.model x).symm y)) (range M.model)
      (extChartAt M.model x x) (tangentSpaceCastModel M.model x v) =
    mfderiv M.model 𝓘(ℝ, V) f x v := by
  rw [mfderiv, ite_eq_left hf]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def,
    PartialEquiv.refl_coe, id]
  rfl

theorem component_time (hf : MapEnergy.heatFlow g h I F) (ht : t ∈ I)
    (hi : UniqueDiffOn ℝ I) (ht' : t ∈ closure (interior I)) (v : Tangent M x) :
    let a := F t x
    HasDerivWithinAt (fun r => components a (F r x) (differential (F r) x v))
      (mfderiv M.model 𝓘(ℝ, Model N)
        (fun y => components a (F t y) (tension g h (F t) y)) x v) I t := by
  let a := F t x
  let e := extChartAt M.model x
  let z := e x
  let R := range M.model
  let P := fun q : ℝ × Model M => (q.1,e.symm q.2)
  let f := fun q : ℝ × Model M => extChartAt N.model a (F q.1 (e.symm q.2))
  have hz : z ∈ R := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have ez : e.symm z = x := e.left_inv (mem_extChartAt_source x)
  have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) ((𝓘(ℝ, ℝ)).prod M.model) ∞ P
      (I ×ˢ R) (t,z) := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, ℝ) ∞ Prod.fst (I ×ˢ R) (t,z) :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr contDiff_fst.contDiffWithinAt
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, Model M) ∞ Prod.snd (I ×ˢ R) (t,z) :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr contDiff_snd.contDiffWithinAt
    exact h1.prodMk ((contMDiffWithinAt_extChartAt_symm_range_self x).comp (t,z) h2
      (fun _ hq => hq.2))
  have hF := (hf.1 (P (t,z)) ⟨ht,mem_univ _⟩).comp (t,z) hp
    (fun _ hq => ⟨hq.1,mem_univ _⟩)
  have hd : ContDiffWithinAt ℝ ∞ f (I ×ˢ R) (t,z) := by
    apply contMDiffWithinAt_iff_contDiffWithinAt.mp
    have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
      contMDiffAt_extChartAt' (mem_chart_source _ _)
    exact he.comp_contMDiffWithinAt_of_eq hF (show F t (e.symm z) = a by rw [ez])
  have hu := flow_slice g h hf ht
  have hm := mixed ht hz hi M.model.uniqueDiffOn ht' (M.model.range_subset_closure_interior hz)
    hd (tangentSpaceCastModel M.model x v)
  let C := fun y => components a (F t y) (tension g h (F t) y)
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) C x :=
    mdifferentiableAt_pi_space.mpr fun i =>
      coeff_diff hu isOpen_univ (mem_univ x) (tension_smooth g h hu) i
  have eq : (fun y => fderivWithin ℝ (fun r => f (r,y)) I t 1) =ᶠ[𝓝[R] z]
      fun y => C (e.symm y) := by
    have hc' : ContinuousWithinAt e.symm R z :=
      (contMDiffWithinAt_extChartAt_symm_range_self (n := ∞) x).continuousWithinAt
    filter_upwards [hc' ((patch_open hu a).mem_nhds (by rw [ez]; exact patch_self _ _))] with y hy
    have H : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) (F t (e.symm y)) :=
      mdifferentiableAt_extChartAt (by simpa [patch] using hy)
    exact (chart_deriv (curve_diff g h hf ht (e.symm y)) (hi t ht) H).trans
      (congrArg _ (hf.2 t ht (e.symm y)))
  rw [eq.fderivWithin_eq (eq.eq_of_nhdsWithin hz), spatial_deriv hc] at hm
  have he : (fun r => components a (F r x) (differential (F r) x v)) =ᶠ[𝓝[I] t]
      fun r => fderivWithin ℝ (fun y => f (r,y)) R z (tangentSpaceCastModel M.model x v) := by
    filter_upwards [self_mem_nhdsWithin, (curve_diff g h hf ht x).continuousWithinAt
      ((isOpen_extChartAt_source (I := N.model) a).mem_nhds (mem_extChartAt_source a))] with r hr hy
    have H : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) (F r x) :=
      mdifferentiableAt_extChartAt (by simpa using hy)
    have K := (flow_slice g h hf hr).mdifferentiable (by simp) x
    exact (mfderiv_comp_apply x H K v).symm.trans (spatial_deriv (H.comp x K) v).symm
  exact hm.congr_of_eventuallyEq he (he.eq_of_nhdsWithin ht)

theorem differentiate_square {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℝ V]
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sym : ∀ v w, G v w = G w v)
    (L : V →ₗ[ℝ] V) (B : ι → V)
    (c : ι → ℝ → ℝ) (c' : ι → ℝ) (A : ι → ι → ℝ → ℝ)
    (hc : ∀ i, HasDerivWithinAt (c i) (c' i) I t)
    (ha : ∀ i j, A i j t = G (B i) (B j))
    (hd : ∀ i j, HasDerivWithinAt (A i j)
      (G (L (B i)) (B j) + G (B i) (L (B j))) I t) :
    let v := ∑ i, c i t • B i
    let w := ∑ i, c' i • B i
    HasDerivWithinAt (fun s => ∑ i, ∑ j, c i s * (c j s * A i j s))
      (2 * G (w + L v) v) I t := by
  have H := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hc i).mul ((hc j).mul (hd i j))))
  let v := ∑ i, c i t • B i
  let w := ∑ i, c' i • B i
  have e : 2 * G (w + L v) v = G w v + G v w + (G (L v) v + G v (L v)) := by
    rw [sym v w, sym v (L v), map_add, LinearMap.add_apply]
    ring
  dsimp only
  rw [e]
  convert H using 1
  simp only [v, w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, Pi.mul_apply, ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sym (B j) (B i), sym (L (B j)) (B i), sym (B j) (L (B i))]
  ring

theorem speed_square (hf : MapEnergy.heatFlow g h I F) (ht : t ∈ I)
    (hi : UniqueDiffOn ℝ I) (ht' : t ∈ closure (interior I)) (v : Tangent M x) :
    HasDerivWithinAt (fun r => h.g (F r x) (differential (F r) x v) (differential (F r) x v))
      (2 * h.g (F t x) (pullbackDerivative h (F t) (tension g h (F t)) x v)
        (differential (F t) x v)) I t := by
  let a := F t x
  let γ := fun r => F r x
  let W := fun r => differential (F r) x v
  let p := tension g h (F t) x
  let L := leviLinear h (diff_extend p)
  let C := fun r => components a (γ r) (W r)
  let D : Model N := mfderiv M.model 𝓘(ℝ, Model N)
    (fun y => components a (F t y) (tension g h (F t) y)) x v
  let c := fun i r => C r i
  let A := fun i j r => h.g (γ r) (coordField a i (γ r)) (coordField a j (γ r))
  have H : HasDerivWithinAt C D I t := component_time g h hf ht hi ht' v
  have hc (i : Fin N.dim) : HasDerivWithinAt (c i) (D i) I t :=
    (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t H
  have ha (i j) : A i j t = h.g a (basis a i) (basis a j) := by
    change h.g a (extend a _ a) (extend a _ a) = _
    rw [extend_self, extend_self]
  have hd (i j) : HasDerivWithinAt (A i j)
      (h.g a (L (basis a i)) (basis a j) + h.g a (basis a i) (L (basis a j))) I t := by
    let f := fun y => h.g y (coordField a i y) (coordField a j y)
    have hγ := curve_diff g h hf ht x
    have h1 : DiffScalar a f :=
      metric_diff h (diff_extend (basis a i)) (diff_extend (basis a j))
    have h2 : DifferentiableWithinAt ℝ (f ∘ γ) I t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (h1.comp_mdifferentiableWithinAt t hγ)
    have e := h2.hasFDerivWithinAt.hasDerivWithinAt
    rw [chart_deriv hγ (hi t ht) h1, hf.2 t ht x] at e
    have h3 : d f a p =
        h.g a (L (basis a i)) (basis a j) + h.g a (basis a i) (L (basis a j)) := by
      unfold f
      rw [compatible_coord, coordField, coordField, coordinate_symmetry h a p,
        coordinate_symmetry h a p]
      rfl
    rw [← h3]
    exact e
  have H' := differentiate_square (h.g a) (h.symm a) L (basis a) c D A hc ha hd
  have he : (fun r => h.g (γ r) (W r) (W r)) =ᶠ[𝓝[I] t]
      fun r => ∑ i, ∑ j, c i r * (c j r * A i j r) := by
    filter_upwards [(curve_diff g h hf ht x).continuousWithinAt
      ((isOpen_extChartAt_source (I := N.model) a).mem_nhds (mem_extChartAt_source a))] with r hr
    conv_lhs => rw [← coframe_span (show γ r ∈ (extChartAt N.model a).source from hr) (W r)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change c j r * (c i r * A i j r) = _
    ring
  have hv : (∑ i, c i t • basis a i) = W t := by
    have e := coframe_span (mem_extChartAt_source (I := N.model) a) (W t)
    simp only [coordField, extend_self] at e
    exact e
  let J : Model N →L[ℝ] Tangent N a := (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse
  have hw : (∑ i, D i • basis a i) = J D := by
    have hb (i) : basis a i = J (Pi.basisFun ℝ (Fin N.dim) i) := by
      rw [← coord_basis]
      exact (extend_self a (basis a i)).symm
    simp only [hb, ← map_smul, ← map_sum]
    have e := (Pi.basisFun ℝ (Fin N.dim)).sum_repr D
    simp only [Pi.basisFun_repr] at e
    rw [e]
  dsimp only at H'
  rw [hv, hw] at H'
  exact H'.congr_of_eventuallyEq he (he.eq_of_nhdsWithin ht)

theorem energy_time (hi : I.OrdConnected) (hf : MapEnergy.heatFlow g h I F)
    (ht : t ∈ I) (hb : orthonormal g x b) :
    HasDerivWithinAt (fun r => energyDensity g h (F r) x)
      (tensionTerm g h (F t) x b) I t := by
  by_cases hI : I.Subsingleton
  · exact HasFDerivWithinAt.of_subsingleton hI
  have hconv : Convex ℝ I := hi.convex
  have hn := hconv.nontrivial_iff_nonempty_interior.mp (not_subsingleton_iff.mp hI)
  have hu := uniqueDiffOn_convex hconv hn
  have hm : t ∈ closure (interior I) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure ht
  have he := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    speed_square g h hf ht hu hm (b i))
  simp_rw [← energy_frame g h _ hb] at he
  rw [← Finset.mul_sum] at he
  have e := he.div_const 2
  simpa only [tensionTerm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Pi.div_apply] using e

end Time

end MapFormula

open MapFormula

theorem identity : Specs.IndexGeometry.GEO12.Bochner.identity := by
  intro M N g h u hu x b hb
  dsimp only
  rw [laplace_sum g h hu hb]
  simp_rw [commute g h hu, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← tension_sum g h hu hb, ricci_sum g hb]
  simp only [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem estimate : Specs.IndexGeometry.GEO12.Bochner.estimate :=
  estimate_of_derivative identity (fun g h _ _ hi hf _ ht _ _ hb =>
    energy_time g h hi hf ht hb)

end IndexGeometry.GEO12.Bochner
