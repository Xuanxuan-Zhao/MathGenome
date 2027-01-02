import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeturckOrdinaryJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeturckCovariantJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicRoughSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Deturck
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Pullback

noncomputable section
open IndexGeometry.GEO12.Deturck.OrdinaryJet
  (chartGram chart_positive chart_dual conn inv inv_diff inv_derivative)
open Set
namespace IndexGeometry.GEO12.Deturck
open Geometry RicciFlow IndexGeometry.GEO12.Pullback Transport.Native
namespace Symbol
variable {n : ℕ}
abbrev Hess (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- The part of ∂ₐ Γᵢⱼᵦ in which the derivative hits a first metric derivative. -/
def gamma (H : Hess n) (a i j b : Fin n) :=
  (H a i j b + H a j i b - H a b i j) / 2

def terms (H : Hess n) (i j a b : Fin n) :=
  -2 * (gamma H a i j b - gamma H i a j b) +
    gamma H i a b j + gamma H j a b i

theorem cancellation (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ a b, A a b = A b a)
    (H : Hess n) (hd : ∀ a b i j, H a b i j = H b a i j)
    (hs : ∀ a b i j, H a b i j = H a b j i) (i j : Fin n) :
    ∑ a, ∑ b, A a b * terms H i j a b = ∑ a, ∑ b, A a b * H a b i j := by
  let F := fun a b => A a b * (terms H i j a b - H a b i j)
  have h (a b) : F a b = -F b a := by
    dsimp only [F, terms, gamma]
    rw [hA b a]
    simp only [hd, hs]
    ring
  have hz : (∑ a, ∑ b, F a b) = -(∑ a, ∑ b, F a b) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b
  simp only [F, mul_sub, Finset.sum_sub_distrib] at hz
  linarith

end Symbol
variable {M : Manifold} {f : Auto M} {g k : RiemannianMetric M}

theorem immersion (f : Auto M) : Immersion M M f :=
  ⟨f.contMDiff, fun x => (push f x).injective⟩

def pulled (f : Auto M) (g : RiemannianMetric M) :=
  TensorCalculus.inducedMetric g (immersion f)

theorem isPull_pulled (f : Auto M) (g : RiemannianMetric M) : IsPull f g (pulled f g) :=
  fun _ _ _ => rfl

theorem IsPull.isometry (hp : IsPull f g k) : TensorCalculus.Isometric g k f :=
  ⟨immersion f, fun x v w => (hp x v w).symm⟩

theorem IsPull.second_zero (hp : IsPull f g k) (x : M) (u v : Tangent M x) :
    TensorCalculus.secondForm g k f (extend x u) (extend x v) x = 0 := by
  have hn := TensorCalculus.second_normal g k hp.isometry
    (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (extend_smooth x u) (extend_smooth x v)
  generalize he : TensorCalculus.secondForm g k f (extend x u) (extend x v) x = z at *
  by_contra hz
  obtain ⟨a, ha⟩ := (push f x).surjective z
  have h : g.g (f x) z (push f x a) = 0 := hn a
  rw [ha] at h
  exact (g.positive _ _ hz).ne' h

theorem IsPull.rm_eq (hp : IsPull f g k) (x : M) (u v w z : Tangent M x) :
    rm g (f x) (push f x u) (push f x v) (push f x w) (push f x z) =
    rm k x u v w z := by
  have h := TensorCalculus.gauss_identity g k hp.isometry
    (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (extend_smooth x u) (extend_smooth x v) (extend_smooth x w) (extend_smooth x z)
  simp only [Transport.pushed, TensorCalculus.push, TensorCalculus.alongPair, hp.second_zero,
    map_zero, extend_self, add_zero, sub_zero] at h
  exact h

def curvatureEnd (g : RiemannianMetric M) (x : M) (v w : Tangent M x) :=
  TensorCalculus.raiseEnd g (TensorCalculus.curvatureSlice g (extend x v) (extend x w)) x

theorem curvatureEnd_pair (g : RiemannianMetric M) (x : M) (v w u z : Tangent M x) :
    g.g x (curvatureEnd g x v w u) z = rm g x u v w z := by
  unfold curvatureEnd
  rw [TensorCalculus.raise_pair]
  change rm g x u (extend x v x) (extend x w x) z = _
  rw [extend_self, extend_self]

theorem ricci_trace (g : RiemannianMetric M) (x : M) (v w : Tangent M x) :
    ricci g x v w = LinearMap.trace ℝ _ (curvatureEnd g x v w) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (basis x), Matrix.trace, ricci, traceMetric]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change _ = (basis x).coord i (curvatureEnd g x v w (basis x i))
  rw [TensorCalculus.coord_inverse g]
  simp only [curvatureEnd_pair]

theorem IsPull.ricci_eq (hp : IsPull f g k) (x : M) (v w : Tangent M x) :
    ricci g (f x) (push f x v) (push f x w) = ricci k x v w := by
  let e := (push f x).toLinearEquiv
  have h : curvatureEnd g (f x) (push f x v) (push f x w) =
      e.conj (curvatureEnd k x v w) := by
    apply LinearMap.ext
    intro u
    obtain ⟨u, rfl⟩ := e.surjective u
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply metric_ext g (f x)
    intro i
    obtain ⟨z, hz⟩ := (push f x).surjective (basis (f x) i)
    rw [← hz, g.symm, g.symm _ (push f x z)]
    change g.g (f x) (curvatureEnd g (f x) (push f x v) (push f x w) (push f x u))
      (push f x z) = g.g (f x) (push f x (curvatureEnd k x v w u)) (push f x z)
    rw [curvatureEnd_pair, hp.rm_eq, ← hp, curvatureEnd_pair]
  rw [ricci_trace, ricci_trace, h, LinearMap.trace_conj']

open scoped ContDiff in
theorem pulled_start (hf : ∀ x, f x = x) (g : RiemannianMetric M) : pulled f g = g := by
  have he : f = Diffeomorph.refl M.model M ∞ := by ext x; exact hf x
  rw [he]
  suffices h : (pulled (Diffeomorph.refl M.model M ∞) g).g = g.g by
    generalize pulled (Diffeomorph.refl M.model M ∞) g = k at *
    cases k
    cases g
    cases h
    rfl
  funext x
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change g.g x (mfderiv M.model M.model id x v) (mfderiv M.model M.model id x w) = _
  rw [mfderiv_id]
  rfl

def pairing (G : ℝ → RiemannianMetric M) (φ : ℝ → Auto M)
    (x : M) (v w : Tangent M x) (r : ℝ × ℝ) :=
  (G r.1).g (φ r.2 x) (push (φ r.2) x v) (push (φ r.2) x w)

/-- Separate the two time variables before differentiating along the diagonal. -/
theorem flow_of_variation {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {h : RiemannianMetric M} {G : ℝ → RiemannianMetric M} {φ : ℝ → Auto M}
    (hg : Solution h G I)
    (hs : SmoothMetrics (fun t => pulled (φ t) (G t)) I)
    (hd : ∀ (x : M) (v w : Tangent M x), DifferentiableOn ℝ (pairing G φ x v w) (I ×ˢ I))
    (hv : ∀ t ∈ I, ∀ (x : M) (v w : Tangent M x),
      HasDerivWithinAt (fun s => pairing G φ x v w (t,s))
        (-lieMetric (G t) (W (G t) h) (φ t x) (push (φ t) x v) (push (φ t) x w)) I t) :
    IsFlow (fun t => pulled (φ t) (G t)) I := by
  refine ⟨hs, ?_⟩
  intro t ht x v w
  have h₁ : HasDerivWithinAt (fun u => pairing G φ x v w (u,t))
      (rhs (G t) h (φ t x) (push (φ t) x v) (push (φ t) x w)) I t :=
    hg.2 t ht (φ t x) (push (φ t) x v) (push (φ t) x w)
  have h₂ := diagonal_derivative (pairing G φ x v w) I t (hI t ht) ht
    (hd x v w (t,t) ⟨ht,ht⟩)
  rw [h₁.derivWithin (hI t ht), (hv t ht x v w).derivWithin (hI t ht), rhs,
    add_neg_cancel_right, (isPull_pulled (φ t) (G t)).ricci_eq] at h₂
  exact h₂


def chartHess (g : RiemannianMetric M) (c x : M) : Symbol.Hess M.dim :=
  fun a b i j => partialC c a (partialC c b (component g c i j)) x

theorem chartHess_comm (g : RiemannianMetric M) (c x : M)
    (hx : x ∈ (Sobolev.chart c).source) (a b i j : Ix M) :
    chartHess g c x a b i j = chartHess g c x b a i j := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hf : ScalarOn M (Sobolev.chart c).source (component g c i j) :=
    g.smooth _ ho _ _ (extend_smooth c (basis c i)) (extend_smooth c (basis c j))
  apply sub_eq_zero.mp
  change act (coordField c a) (act (coordField c b) (component g c i j)) x -
    act (coordField c b) (act (coordField c a) (component g c i j)) x = 0
  unfold coordField
  rw [act_commute ho hx hf (extend_smooth c _) (extend_smooth c _), act,
    TensorCalculus.bracket_extend c _ _ x hx]
  exact map_zero (mfderiv M.model _ _ x)

theorem chartHess_symm (g : RiemannianMetric M) (c x : M) (a b i j : Ix M) :
    chartHess g c x a b i j = chartHess g c x a b j i := by
  have he : component g c i j = component g c j i := funext fun y => g.symm y _ _
  unfold chartHess
  rw [he]

theorem chart_cancellation (g : RiemannianMetric M) (c x : M)
    (hx : x ∈ (Sobolev.chart c).source) (i j : Ix M) :
    ∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.terms (chartHess g c x) i j a b =
    ∑ a, ∑ b, (chartGram g c x)⁻¹ a b * partialC c a (partialC c b (component g c i j)) x := by
  refine Symbol.cancellation _ ?_ _ (chartHess_comm g c x hx) (chartHess_symm g c x) i j
  intro a b
  simpa using (chart_positive g c x hx).inv.isHermitian.apply b a
open Filter
open scoped Topology

def twice (g : RiemannianMetric M) (c x : M) (a i j b : Ix M) :=
  g.g x (nabla g (coordField c a) (conn g c i j) x) (coordField c b x)

def product (g : RiemannianMetric M) (c x : M) (i j a b : Ix M) :=
  g.g x (conn g c i j x) (conn g c a b x)

section
variable (g : RiemannianMetric M) (c x : M) (hx : x ∈ (Sobolev.chart c).source)
include hx

theorem conn_swap (i j : Ix M) : conn g c i j =ᶠ[𝓝 x] conn g c j i := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  filter_upwards [ho.mem_nhds hx] with y hy
  exact sub_eq_zero.mp ((TensorCalculus.torsionFree M g _ ho _ _
    (extend_smooth c (basis c i)) (extend_smooth c (basis c j)) y hy).trans
    (TensorCalculus.bracket_extend c _ _ y hy))

theorem twice_swap (a i j b : Ix M) : twice g c x a i j b = twice g c x a j i b := by
  unfold twice
  rw [TensorCalculus.nabla_congr g (coordField c a) (conn_swap g c x hx i j)]

theorem product_swap (i j a b : Ix M) :
    product g c x i j a b = product g c x j i a b := by
  unfold product
  rw [(conn_swap g c x hx i j).self_of_nhds]

theorem hessian_expand (a i j b : Ix M) :
    chartHess g c x a i j b = twice g c x a i j b + product g c x i j a b +
      (product g c x i b a j + twice g c x a i b j) := by
  have h := TensorCalculus.twice_metric g (isOpen_extChartAt_source c) hx
    (extend_smooth c (basis c a)) (extend_smooth c (basis c i))
    (extend_smooth c (basis c j)) (extend_smooth c (basis c b))
  rw [g.symm x (nabla g (extend c (basis c a)) (extend c (basis c j)) x),
    g.symm x (extend c (basis c j) x)] at h
  exact h

theorem gamma_eq (a i j b : Ix M) :
    Symbol.gamma (chartHess g c x) a i j b =
      twice g c x a i j b + product g c x i j a b := by
  unfold Symbol.gamma
  simp only [hessian_expand g c x hx, twice_swap g c x hx, product_swap g c x hx]
  ring

end

section
variable (g : RiemannianMetric M) (c x : M) (hx : x ∈ (Sobolev.chart c).source)
include hx

theorem rm_chart (a i j b : Ix M) :
    rm g x (coordField c a x) (coordField c i x) (coordField c j x) (coordField c b x) =
    Symbol.gamma (chartHess g c x) a i j b - Symbol.gamma (chartHess g c x) i a j b -
      product g c x i j a b + product g c x a j i b := by
  have hz : leviCivita g (coordField c j) x 0 = 0 := by
    have he := TensorCalculus.leviCivita_neg g x (coordField c j) 0
    rw [neg_zero] at he
    apply metric_ext g x
    intro l
    have hh := congrArg (g.g x (basis x l)) he
    rw [map_neg] at hh
    rw [map_zero]
    linarith
  have h0 : nabla g (bracket (coordField c a) (coordField c i)) (coordField c j) x = 0 := by
    unfold nabla
    rw [show bracket (coordField c a) (coordField c i) x = 0 from
      TensorCalculus.bracket_extend c _ _ x hx, hz]
  rw [← TensorCalculus.representsCurvature M g _ (isOpen_extChartAt_source c)
    (coordField c a) (coordField c i) (coordField c j) (extend_smooth c _)
    (extend_smooth c _) (extend_smooth c _) x hx, curvature, h0, sub_zero,
    map_sub, LinearMap.sub_apply, gamma_eq g c x hx, gamma_eq g c x hx]
  unfold twice conn
  ring

theorem ricci_chart (v w : Tangent M x) :
    ricci g x v w = ∑ a, ∑ b, (chartGram g c x)⁻¹ a b *
      rm g x (coordField c a x) v w (coordField c b x) := by
  have ht := TensorCalculus.trace_chart g hx (curvatureEnd g x v w)
  simp only [curvatureEnd_pair, chart_dual g c x hx] at ht
  exact ht

end

structure SameJet (g k : RiemannianMetric M) (c x : M) : Prop where
  mem : x ∈ (Sobolev.chart c).source
  value : ∀ i j, component g c i j x = component k c i j x
  first : ∀ a i j, partialC c a (component g c i j) x = partialC c a (component k c i j) x

namespace SameJet
variable {c x : M} (H : SameJet g k c x)
include H

theorem gram_eq : chartGram g c x = chartGram k c x := Matrix.ext H.value

theorem pair_eq (u v : Tangent M x) : g.g x u v = k.g x u v := by
  have h (i j) : g.g x (coordField c i x) (coordField c j x) =
      k.g x (coordField c i x) (coordField c j x) := H.value i j
  rw [← TensorCalculus.coframe_span H.mem u, ← TensorCalculus.coframe_span H.mem v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]

theorem conn_eq (i j : Ix M) : conn g c i j x = conn k c i j x := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (a : Ix M) : DiffField x (coordField c a) :=
    diff_of_smooth ho H.mem (extend_smooth c (basis c a))
  have he (l : Ix M) : g.g x (coordField c l x) (conn g c i j x) =
      k.g x (coordField c l x) (conn k c i j x) := by
    rw [conn, conn, TensorCalculus.koszul_field g (hc i) (hc j) (hc l),
        TensorCalculus.koszul_field k (hc i) (hc j) (hc l)]
    have h (a b d : Ix M) :
        Geometry.d (fun y => g.g y (coordField c b y) (coordField c d y)) x (coordField c a x) =
        Geometry.d (fun y => k.g y (coordField c b y) (coordField c d y)) x (coordField c a x) :=
      H.first a b d
    simp only [TensorCalculus.expression, h, H.pair_eq]
  apply metric_ext k x
  intro a
  rw [← H.pair_eq, ← TensorCalculus.coframe_span H.mem (basis x a)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he]

theorem product_eq (i j a b : Ix M) : product g c x i j a b = product k c x i j a b := by
  rw [product, product, H.conn_eq, H.conn_eq, H.pair_eq]

theorem ricci_sub (i j : Ix M) :
    ricci g x (coordField c i x) (coordField c j x) -
    ricci k x (coordField c i x) (coordField c j x) =
    ∑ a, ∑ b, (chartGram g c x)⁻¹ a b *
      ((Symbol.gamma (chartHess g c x) a i j b - Symbol.gamma (chartHess g c x) i a j b) -
       (Symbol.gamma (chartHess k c x) a i j b - Symbol.gamma (chartHess k c x) i a j b)) := by
  rw [ricci_chart g c x H.mem, ricci_chart k c x H.mem, ← H.gram_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rm_chart g c x H.mem, rm_chart k c x H.mem, H.product_eq, H.product_eq]
  ring

end SameJet

namespace Gauge
open Bundle TensorCalculus
variable (g h : RiemannianMetric M) (Z : TangentField M) (x : M)

def B (X Y : TangentField M) := g.g x (Z x) (nabla g X Y x - nabla h X Y x)

theorem left (Y : TangentField M) (hY : DiffField x Y) :
    TensorialAt M.model (Model M) (V := Tangent M) (fun X => B g h Z x X Y) x where
  smul := by
    intro f X hf hX
    simp only [B, nabla_smul_left g hf hX hY, nabla_smul_left h hf hX hY,
      ← smul_sub, map_smul]
  add := by
    intro X T hX hT
    simp only [B, nabla_add_left g hX hT hY, nabla_add_left h hX hT hY,
      map_sub, map_add]
    ring

theorem right (X : TangentField M) (hX : DiffField x X) :
    TensorialAt M.model (Model M) (V := Tangent M) (B g h Z x X) x where
  smul := by
    intro f Y hf hY
    simp only [B, nabla_leibniz g hf hX hY, nabla_leibniz h hf hX hY,
      add_sub_add_left_eq_sub, ← smul_sub, map_smul]
  add := by
    intro Y T hY hT
    simp only [B, nabla_add_right g hX hY hT, nabla_add_right h hX hY hT, map_sub, map_add]
    ring

def form : BilinearField M := fun y =>
  (TensorialAt.mkHom₂ (B g h Z y) y (left g h Z y) (right g h Z y)).toLinearMap₁₂

theorem form_eval {X Y : TangentField M} (hX : DiffField x X) (hY : DiffField x Y) :
    form g h Z x (X x) (Y x) = B g h Z x X Y :=
  TensorialAt.mkHom₂_apply (left g h Z x) (right g h Z x) hX hY

theorem pairing_eq : g.g x (Z x) (W g h x) = contraction g (form g h Z) x := by
  have he (i j : Ix M) : form g h Z x (basis x i) (basis x j) =
      g.g x (Z x) (leviCivita g (coordField x j) x (basis x i) -
        leviCivita h (coordField x j) x (basis x i)) := by
    have ht := form_eval g h Z x (diff_extend (basis x i)) (diff_extend (basis x j))
    simp only [B, nabla, extend_self] at ht
    exact ht
  simp only [W, contraction, traceMetric, he, map_sum, map_smul, smul_eq_mul]

theorem form_smooth {U : Set M} (hZ : VectorFieldOn M U Z) :
    bilinearOn U (form g h Z) := by
  intro V ho hs X Y hX hY
  apply ((g.smooth _ ho _ _ (hZ.mono hs) (nabla_smooth g ho hX hY)).sub
    (g.smooth _ ho _ _ (hZ.mono hs) (nabla_smooth h ho hX hY))).congr
  intro y hy
  rw [form_eval g h Z y (diff_of_smooth ho hy hX) (diff_of_smooth ho hy hY), B, map_sub]

theorem smooth : VectorFieldOn M univ (W g h) := by
  apply smooth_of_metric g isOpen_univ
  intro V ho _ Y hY
  exact (contraction_smooth g _ ho (form_smooth g h Y hY)).congr fun y _ => pairing_eq g h Y y

end Gauge
namespace Gauge
open TensorCalculus
open scoped Matrix
variable (g h : RiemannianMetric M) (c x : M)
def slot (a b j : Ix M) (y : M) := B g h (coordField c j) y (coordField c a) (coordField c b)
def test (j : Ix M) (y : M) := g.g y (coordField c j y) (W g h y)
variable (hx : x ∈ (Sobolev.chart c).source)
include hx

theorem test_eq (j : Ix M) :
    test g h c j x = ∑ a, ∑ b, inv g c a b x * slot g h c a b j x := by
  have hc (i : Ix M) : DiffField x (coordField c i) :=
    diff_of_smooth (isOpen_extChartAt_source c) hx (extend_smooth c _)
  rw [test, pairing_eq, contraction_chart g _ hx]
  simp only [chart_dual g c x hx, raise_pair, form_eval g h _ x (hc _) (hc _), inv, slot]

end Gauge

open Gauge
namespace SameJet
variable {c x : M} (H : SameJet g k c x)
include H

theorem inv_eq (a b : Ix M) : inv g c a b x = inv k c a b x := by
  rw [inv, inv, H.gram_eq]

theorem inv_deriv_eq (a b j : Ix M) :
    partialC c j (inv g c a b) x = partialC c j (inv k c a b) x := by
  suffices he : (fun i => partialC c j (inv g c i b) x) =
      (fun i => partialC c j (inv k c i b) x) from congrFun he a
  apply Matrix.mulVec_injective_of_det_ne_zero (chart_positive g c x H.mem).det_pos.ne'
  funext i
  have hg := inv_derivative g c x H.mem i b j
  have hk := inv_derivative k c x H.mem i b j
  simp only [H.value, H.first, H.inv_eq, Finset.sum_add_distrib] at hg
  rw [Finset.sum_add_distrib] at hk
  change ∑ l, component g c i l x * partialC c j (inv g c l b) x =
    ∑ l, component g c i l x * partialC c j (inv k c l b) x
  simp only [H.value]
  exact add_right_cancel (hg.trans hk.symm)

theorem slot_eq (h : RiemannianMetric M) (a b j : Ix M) :
    slot g h c a b j x = slot k h c a b j x := by
  change g.g x (coordField c j x) (conn g c a b x - conn h c a b x) =
    k.g x (coordField c j x) (conn k c a b x - conn h c a b x)
  rw [H.pair_eq, H.conn_eq]

theorem W_eq (h : RiemannianMetric M) : W g h x = W k h x := by
  have ht (j) : test g h c j x = test k h c j x := by
    rw [test_eq g h c x H.mem, test_eq k h c x H.mem]
    simp only [H.inv_eq, H.slot_eq]
  unfold test at ht
  apply metric_ext k x
  intro i
  rw [← H.pair_eq, ← TensorCalculus.coframe_span H.mem (basis x i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ht]

theorem nabla_eq {X Y : TangentField M} (hX : DiffField x X) (hY : DiffField x Y) :
    nabla g X Y x = nabla k X Y x := by
  apply sub_eq_zero.mp
  apply metric_ext g x
  intro i
  have hc (a : Ix M) : DiffField x (coordField c a) :=
    diff_of_smooth (isOpen_extChartAt_source c) H.mem (extend_smooth c _)
  have hz (T : TangentField M) (a b) :
      form g k T x (coordField c a x) (coordField c b x) = 0 := by
    rw [form_eval g k T x (hc a) (hc b)]
    change g.g x (T x) (conn g c a b x - conn k c a b x) = _
    rw [H.conn_eq, sub_self, map_zero]
  have he := form_eval g k (coordField x i) x hX hY
  unfold B coordField at he
  rw [extend_self] at he
  rw [map_zero, ← he, ← TensorCalculus.coframe_span H.mem (X x),
    ← TensorCalculus.coframe_span H.mem (Y x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hz, smul_zero,
    Finset.sum_const_zero]

end SameJet

namespace Gauge
open TensorCalculus
variable (g h : RiemannianMetric M) (c x : M) (hx : x ∈ (Sobolev.chart c).source)
include hx
theorem slot_diff (a b j : Ix M) : DiffScalar x (slot g h c a b j) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (i) : VectorFieldOn M (Sobolev.chart c).source (coordField c i) :=
    extend_smooth c (basis c i)
  exact metric_diff g (diff_of_smooth ho hx (hc j))
    (mdifferentiableAt_sub_section
      (diff_of_smooth ho hx (nabla_smooth g ho (hc a) (hc b)))
      (diff_of_smooth ho hx (nabla_smooth h ho (hc a) (hc b))))

theorem slot_deriv (a b i j : Ix M) :
    partialC c i (slot g h c a b j) x =
    Symbol.gamma (chartHess g c x) i a b j -
      (g.g x (conn g c i j x) (conn h c a b x) +
       g.g x (coordField c j x) (nabla g (coordField c i) (conn h c a b) x)) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (l) : VectorFieldOn M (Sobolev.chart c).source (coordField c l) :=
    extend_smooth c (basis c l)
  have hs (m : RiemannianMetric M) : VectorFieldOn M (Sobolev.chart c).source (conn m c a b) :=
    nabla_smooth m ho (hc a) (hc b)
  let F := fun (m : RiemannianMetric M) (y : M) => g.g y (coordField c j y) (conn m c a b y)
  have hd (m) : DiffScalar x (F m) :=
    metric_diff g (diff_of_smooth ho hx (hc j)) (diff_of_smooth ho hx (hs m))
  have he : slot g h c a b j = fun y => F g y - F h y := by
    funext y
    exact map_sub (g.g y (coordField c j y)) _ _
  rw [partialC, he, d_sub (hd g) (hd h)]
  unfold F
  rw [compatible M g _ ho _ _ _ (hc i) (hc j) (hs g) x hx,
    compatible M g _ ho _ _ _ (hc i) (hc j) (hs h) x hx, gamma_eq g c x hx,
    g.symm x (coordField c j x), g.symm x (nabla g (coordField c i) (coordField c j) x)
      (conn g c a b x)]
  unfold twice product conn
  ring

theorem test_deriv (i j : Ix M) :
    partialC c i (test g h c j) x =
      ∑ a, ∑ b, (inv g c a b x * partialC c i (slot g h c a b j) x +
        slot g h c a b j x * partialC c i (inv g c a b) x) := by
  let F := fun (a b : Ix M) (y : M) => inv g c a b y * slot g h c a b j y
  have hd (a b) : DiffScalar x (F a b) :=
    (inv_diff g c x hx a b).mul (slot_diff g h c x hx a b j)
  have hs (a) : DiffScalar x (fun y => ∑ b, F a b y) := by
    apply (MDifferentiableAt.sum (t := Finset.univ) (f := F a)
      (fun b _ => hd a b)).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (Finset.sum_apply _ _ _).symm
  have he : test g h c j =ᶠ[𝓝 x] fun y => ∑ a, ∑ b, F a b y :=
    eventuallyEq_of_mem ((isOpen_extChartAt_source c).mem_nhds hx)
      (fun y hy => test_eq g h c y hy j)
  rw [partialC, d_congr he, d_sum Finset.univ _ hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d_sum Finset.univ _ (hd a)]
  exact Finset.sum_congr rfl fun b _ =>
    d_mul (inv_diff g c x hx a b) (slot_diff g h c x hx a b j) _

theorem lie_eq (i j : Ix M) :
    lieMetric g (W g h) x (coordField c i x) (coordField c j x) =
      (partialC c i (test g h c j) x - g.g x (conn g c i j x) (W g h x)) +
      (partialC c j (test g h c i) x - g.g x (conn g c j i x) (W g h x)) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (l) : VectorFieldOn M (Sobolev.chart c).source (coordField c l) :=
    extend_smooth c (basis c l)
  have hw := (smooth g h).mono (subset_univ (Sobolev.chart c).source)
  unfold partialC test lieMetric
  rw [compatible M g _ ho _ _ _ (hc i) (hc j) hw x hx,
    compatible M g _ ho _ _ _ (hc j) (hc i) hw x hx,
    g.symm x (leviCivita g (W g h) x (coordField c i x))]
  unfold conn nabla
  ring

end Gauge

namespace SameJet
variable {c x : M} (H : SameJet g k c x)
include H

theorem test_sub (h : RiemannianMetric M) (i j : Ix M) :
    partialC c i (test g h c j) x - partialC c i (test k h c j) x =
      ∑ a, ∑ b, (chartGram g c x)⁻¹ a b *
       (Symbol.gamma (chartHess g c x) i a b j - Symbol.gamma (chartHess k c x) i a b j) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (l) : VectorFieldOn M (Sobolev.chart c).source (coordField c l) :=
    extend_smooth c (basis c l)
  rw [test_deriv g h c x H.mem, test_deriv k h c x H.mem, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hn : nabla g (coordField c i) (conn h c a b) x =
      nabla k (coordField c i) (conn h c a b) x :=
    H.nabla_eq (diff_of_smooth ho H.mem (hc i))
      (diff_of_smooth ho H.mem (TensorCalculus.nabla_smooth h ho (hc a) (hc b)))
  rw [slot_deriv g h c x H.mem, slot_deriv k h c x H.mem, H.slot_eq, H.inv_deriv_eq,
    H.inv_eq, H.conn_eq, H.pair_eq, H.pair_eq, hn, H.gram_eq]
  unfold inv
  ring

theorem lie_sub (h : RiemannianMetric M) (i j : Ix M) :
    lieMetric g (W g h) x (coordField c i x) (coordField c j x) -
    lieMetric k (W k h) x (coordField c i x) (coordField c j x) =
      (partialC c i (test g h c j) x - partialC c i (test k h c j) x) +
      (partialC c j (test g h c i) x - partialC c j (test k h c i) x) := by
  rw [lie_eq g h c x H.mem, lie_eq k h c x H.mem, H.W_eq, H.conn_eq, H.conn_eq,
    H.pair_eq, H.pair_eq]
  ring

theorem rhs_sub (h : RiemannianMetric M) (i j : Ix M) :
    rhs g h x (coordField c i x) (coordField c j x) -
    rhs k h x (coordField c i x) (coordField c j x) =
    (∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.terms (chartHess g c x) i j a b) -
    (∑ a, ∑ b, (chartGram k c x)⁻¹ a b * Symbol.terms (chartHess k c x) i j a b) := by
  unfold rhs
  rw [add_sub_add_comm, ← mul_sub, H.ricci_sub, H.lie_sub, H.test_sub, H.test_sub, H.gram_eq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold Symbol.terms
  ring

end SameJet

theorem prove_principal : principal := by
  intro M _ g k h c x hx hv hd i j
  have H : SameJet g k c x := ⟨hx, hv, hd⟩
  have he := H.rhs_sub h i j
  rw [chart_cancellation g c x hx, chart_cancellation k c x hx] at he
  unfold remainder
  unfold chartGram at he
  linarith only [he]


/-- The remaining local calculation for the change of gauge. The last
derivative varies only the diffeomorphism, holding the metric fixed. -/
def Variation (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M)
    (I : Set ℝ) (φ : ℝ → Auto M) : Prop :=
  SmoothMetrics (fun t => pulled (φ t) (G t)) I ∧
  (∀ (x : M) (v w : Tangent M x), DifferentiableOn ℝ (pairing G φ x v w) (I ×ˢ I)) ∧
  ∀ t ∈ I, ∀ (x : M) (v w : Tangent M x),
    HasDerivWithinAt (fun s => pairing G φ x v w (t,s))
      (-lieMetric (G t) (W (G t) h) (φ t x) (push (φ t) x v) (push (φ t) x w)) I t

theorem pullback_step (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {h : RiemannianMetric M} {G : ℝ → RiemannianMetric M}
    (hg : Solution h G (Icc 0 b))
    (hs : SmoothFieldOnStrip (Icc 0 b) (fun t => -W (G t) h))
    (hv : ∀ φ, Generates (Icc 0 b) (fun t => -W (G t) h) φ →
      Variation h G (Icc 0 b) φ) :
    ∃ (φ : ℝ → Auto M) (k : ℝ → RiemannianMetric M),
      Generates (Icc 0 b) (fun t => -W (G t) h) φ ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ t ∈ Icc 0 b, IsPull (φ t) (G t) (k t)) ∧ k 0 = G 0 ∧ IsFlow k (Icc 0 b) := by
  obtain ⟨φ, hφ, h₀, _⟩ := IndexGeometry.GEO12.Pullback.existence M hM.2 0 b hb _ hs
    (.inl hM.1) 0 (left_mem_Icc.mpr hb.le)
  obtain ⟨hk, hd, hl⟩ := hv φ hφ
  exact ⟨φ, fun t => pulled (φ t) (G t), hφ, h₀, fun t _ => isPull_pulled _ _,
    pulled_start h₀ _, flow_of_variation (uniqueDiffOn_Icc hb) hg hk hd hl⟩

end IndexGeometry.GEO12.Deturck

open Set Filter
open scoped ContDiff Manifold Topology
namespace IndexGeometry.GEO12.Deturck.Motion
open Geometry RicciFlow
variable {M : Manifold} {I : Set ℝ}

section
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H N] {S : Set N}

theorem transported {F : ℝ × M → M}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) M.model ∞ F (I ×ˢ univ))
    (hu : UniqueDiffOn ℝ I) {t : N → ℝ} {x : N → M} {v : ∀ y, Tangent M (x y)}
    (ht : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ t S) (hm : MapsTo t S I)
    (hv : ContMDiffOn J M.model.tangent ∞
      (fun y => (⟨x y, v y⟩ : TangentBundle M.model M)) S) :
    ContMDiffOn J M.model.tangent ∞ (fun y =>
      (⟨F (t y, x y), mfderiv M.model M.model (fun z => F (t y,z)) (x y) (v y)⟩ :
        TangentBundle M.model M)) S := by
  have hu' : UniqueMDiffOn (𝓘(ℝ, ℝ).prod M.model) (I ×ˢ (univ : Set M)) :=
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr hu).prod uniqueMDiffOn_univ
  have hz : ContMDiffOn J 𝓘(ℝ, ℝ).tangent ∞
      (fun y => (⟨t y, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) S :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)).comp_contMDiffOn ht
  have hp := (contMDiff_equivTangentBundleProd_symm (n := ∞)).comp_contMDiffOn (hz.prodMk hv)
  have hd := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu').comp hp
    (fun y hy => ⟨hm hy, mem_univ _⟩)
  apply hd.congr
  intro y hy
  have he := mfderivWithin_comp (x y) (f := fun z : M => (t y,z))
    (hf.mdifferentiableOn (by simp) (t y, x y) ⟨hm hy, mem_univ _⟩)
    ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt)
    (fun _ _ => ⟨hm hy, mem_univ _⟩) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_prod_right] at he
  change (⟨F (t y,x y), mfderiv M.model M.model (F ∘ fun z : M => (t y,z)) (x y) (v y)⟩ :
    TangentBundle M.model M) = _
  rw [he]
  rfl

end

set_option maxHeartbeats 700000 in
theorem exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (F : ℝ × E → ℝ) (x v : E)
    (hf : ContDiffWithinAt ℝ ∞ F (Icc a b ×ˢ univ) (t,x)) :
    HasDerivWithinAt (fun s => fderiv ℝ (fun y => F (s,y)) x v)
      (fderiv ℝ (fun y => derivWithin (fun s => F (s,y)) (Icc a b) t) x v) (Icc a b) t := by
  let S := Icc a b ×ˢ (univ : Set E)
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hx : (t,x) ∈ S := ⟨ht,mem_univ _⟩
  have hi : (t,x) ∈ closure (interior S) := by
    simpa only [S, interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo hab.ne, closure_univ] using hx
  let D := fderivWithin ℝ F S
  have hd : DifferentiableWithinAt ℝ D S (t,x) :=
    (hf.fderivWithin_right (m := 1) hu (by simp) hx).differentiableWithinAt one_ne_zero
  have hs := hf.isSymmSndFDerivWithinAt (by simp) hu hi hx
  have he : ∀ᶠ p in 𝓝[S] (t,x), DifferentiableWithinAt ℝ F S p := by
    have h := (hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)
    rw [insert_eq_of_mem hx] at h
    exact h.mono fun _ hp => hp.differentiableWithinAt one_ne_zero
  have h1 (y : E) : HasDerivWithinAt (fun s => (s,y)) ((1:ℝ),(0:E)) (Icc a b) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const _ _ _)
  have h2 (s : ℝ) : HasFDerivAt (fun y : E => (s,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have htend := (h1 x).continuousWithinAt.tendsto_nhdsWithin
    (show MapsTo (fun s => (s,x)) (Icc a b) S from fun _ h => ⟨h,mem_univ _⟩)
  have hy : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[S] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(h2 t).continuousAt, Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩⟩
  have ey : (fun y => derivWithin (fun s => F (s,y)) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y => D (t,y) (1,0)) := by
    filter_upwards [hy.eventually he] with y h
    exact (h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,y)) t (h1 y)
      (fun _ h => ⟨h,mem_univ _⟩)).derivWithin (uniqueDiffOn_Icc hab t ht)
  have dy := (hd.hasFDerivWithinAt.comp_hasFDerivAt (f := fun y => (t,y)) x (h2 t)
    (Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩)).clm_apply (hasFDerivAt_const ((1:ℝ), (0:E)) x)
  have dt := (hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,x)) t (h1 x)
    (fun _ h => ⟨h,mem_univ _⟩)).clm_apply (hasDerivWithinAt_const t (Icc a b) ((0:ℝ),v))
  rw [ey.fderiv_eq]
  apply (dt.congr_deriv ?_).congr_of_eventuallyEq_of_mem _ ht
  · simp only [Function.comp_def] at dy
    rw [dy.fderiv]
    simpa [D, S] using hs (1,0) (0,v)
  · filter_upwards [htend.eventually he, self_mem_nhdsWithin] with s h hst
    exact DFunLike.congr_fun (h.hasFDerivWithinAt.comp_hasFDerivAt (f := fun y => (s,y)) x (h2 s)
      (Eventually.of_forall fun _ => ⟨hst,mem_univ _⟩)).fderiv v

variable [BoundarylessManifold M.model M]
theorem chart_regular (x : M) :
    ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (Sobolev.chart x).symm (Sobolev.chart x x) := by
  have hi : Sobolev.chart x x ∈ interior (Sobolev.chart x).target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  exact (contMDiffWithinAt_extChartAt_symm_target x (interior_subset hi)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hi)

theorem coord_d (x : M) (v : Tangent M x) {f : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x) :
    fderiv ℝ (f ∘ (Sobolev.chart x).symm) (Sobolev.chart x x) (components x x v) =
      d f x v := by
  let e := Sobolev.chart x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have he : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) :=
    hf.comp_of_eq _ ((chart_regular x).mdifferentiableAt (by simp)) (e.left_inv hx)
  have heq : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx] with y hy
    exact congrArg f (e.left_inv hy)
  have ht := mfderiv_comp_apply x he (mdifferentiableAt_extChartAt (mem_chart_source _ x)) v
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at ht
  exact ht.symm

theorem exchange_m {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (F : ℝ × M → ℝ) (x : M) (v : Tangent M x)
    (hf : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ F (Icc a b ×ˢ univ) (t,x))
    (hd : ∀ᶠ s in 𝓝[Icc a b] t, MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => F (s,y)) x)
    {L : M → ℝ} (hl : MDifferentiableAt M.model 𝓘(ℝ, ℝ) L x)
    (he : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => F (s,y)) (L y) (Icc a b) t) :
    HasDerivWithinAt (fun s => d (fun y => F (s,y)) x v) (d L x v) (Icc a b) t := by
  let e := Sobolev.chart x
  have hx : x ∈ e.source := mem_extChartAt_source x
  let P := fun z : ℝ × Model M => (z.1, e.symm z.2)
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) ∞ P (t,e x) :=
    contDiffAt_fst.contMDiffAt.prodMk ((chart_regular x).comp (f := Prod.snd) (t,e x) contDiffAt_snd.contMDiffAt)
  have hc := (hf.comp_of_eq (s := Icc a b ×ˢ univ) hp.contMDiffWithinAt
    (fun _ h => ⟨h.1,mem_univ _⟩) (Prod.ext rfl (e.left_inv hx))).contDiffWithinAt
  have h := exchange hab ht (F ∘ P) (e x) (components x x v) hc
  have heq : (fun y => derivWithin (fun s => (F ∘ P) (s,y)) (Icc a b) t) =ᶠ[𝓝 (e x)]
      L ∘ e.symm := by
    have hh : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (show ContinuousAt e.symm (e x) from
        (chart_regular x).continuousAt).tendsto
    filter_upwards [hh.eventually he] with y hy
    exact hy.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [heq.fderiv_eq, coord_d x v hl] at h
  exact h.congr_of_eventuallyEq_of_mem (hd.mono fun s hs => (coord_d x v hs).symm) ht

open IndexGeometry.GEO12.Pullback Transport.Native

omit [BoundarylessManifold M.model M] in
theorem along {φ : ℝ → Auto M} {X : ℝ → TangentField M}
    (hφ : Generates I X φ) (hu : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
    (x : M) {f : M → ℝ} (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (φ t x)) :
    HasDerivWithinAt (fun s => f (φ s x)) (d f (φ t x) (X t (φ t x))) I t := by
  let c := fun s => φ s x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c I :=
    hφ.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ h => ⟨h,mem_univ _⟩)
  have h := (hc t ht).mdifferentiableWithinAt (by simp)
  have hd : HasDerivWithinAt (f ∘ c) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (f ∘ c) I t (1 : ℝ) : ℝ) I t := by
    rw [mfderivWithin_eq_fderivWithin]
    exact ((hf.comp_mdifferentiableWithinAt t h).differentiableWithinAt).hasFDerivWithinAt.hasDerivWithinAt
  rw [mfderiv_comp_mfderivWithin t hf h
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hu t ht))] at hd
  rw [← hφ.2 t ht x]
  exact hd

variable {a b t : ℝ} {φ : ℝ → Auto M} {Y : ℝ → TangentField M}

theorem moving_d (hab : a < b) (ht : t ∈ Icc a b)
    (hφ : Generates (Icc a b) (fun s => -Y s) φ)
    (hY : VectorFieldOn M univ (Y t))
    (x : M) (v : Tangent M x) {U : Set M} (ho : IsOpen U) (hx : φ t x ∈ U)
    {f : M → ℝ} (hf : ScalarOn M U f) :
    HasDerivWithinAt (fun s => d f (φ s x) (push (φ s) x v))
      (-d (act (Y t) f) (φ t x) (push (φ t) x v)) (Icc a b) t := by
  let F := fun z : ℝ × M => f (φ z.1 z.2)
  let L := fun y => -act (Y t) f (φ t y)
  have hd : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (act (Y t) f) (φ t x) :=
    ((directional_smooth ho hf (hY.mono (subset_univ U))).contMDiffAt
      (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => F (s,y)) (L y) (Icc a b) t := by
    filter_upwards [(φ t).continuous.continuousAt (ho.mem_nhds hx)] with y hy
    have h := along hφ (uniqueDiffOn_Icc hab) ht y
      ((hf.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
    simp only [d, Pi.neg_apply, map_neg] at h
    exact h
  have hU : ∀ᶠ s in 𝓝[Icc a b] t, φ s x ∈ U := by
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (fun s => φ s x) (Icc a b) :=
      hφ.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ h => ⟨h,mem_univ _⟩)
    exact (hc t ht).continuousWithinAt (ho.mem_nhds hx)
  have dh := hU.mono fun s hs => ((hf.contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt
    (by simp)).comp x ((φ s).mdifferentiable (by simp) x)
  have hm := exchange_m hab ht F x v
    ((hf.contMDiffAt (ho.mem_nhds hx)).comp_contMDiffWithinAt (t,x)
      (hφ.1 (t,x) ⟨ht,mem_univ _⟩)) dh
    (L := L) ((hd.comp x ((φ t).mdifferentiable (by simp) x)).neg) he
  have de : d L x v = -d (act (Y t) f) (φ t x) (push (φ t) x v) := by
    change mfderiv M.model _ (-(act (Y t) f ∘ φ t)) x v = _
    rw [mfderiv_neg, mfderiv_comp x hd
      ((φ t).mdifferentiable (by simp) x)]
    rfl
  rw [de] at hm
  apply hm.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [hU] with s hs
  exact (mfderiv_comp_apply x ((hf.contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by simp))
    ((φ s).mdifferentiable (by simp) x) v).symm

def axisFn (p : M) (i : Fin M.dim) (y : M) := Sobolev.chart p y i

omit [BoundarylessManifold M.model M] in
theorem axis_smooth (p : M) (i : Fin M.dim) :
    ScalarOn M (Sobolev.chart p).source (axisFn p i) := by
  intro y hy
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (Sobolev.chart p) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y
    he).contMDiffWithinAt

open TensorCalculus
omit [BoundarylessManifold M.model M] in
theorem d_axis (p : M) (i : Fin M.dim) (y : M) (hy : y ∈ (Sobolev.chart p).source)
    (v : Tangent M y) : d (axisFn p i) y v = coframe p i y v := by
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (Sobolev.chart p) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (Sobolev.chart p y) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  change mfderiv M.model _ (π ∘ Sobolev.chart p) y v = _
  rw [mfderiv_comp_apply y hp (he.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, π.fderiv]
  rfl

omit [BoundarylessManifold M.model M] in
theorem d_axis_act (p : M) (i : Fin M.dim) (Z : TangentField M)
    (hZ : VectorFieldOn M univ Z) (v : Tangent M p) :
    -d (act Z (axisFn p i)) p v = coframe p i p (bracket Z (extend p v) p) := by
  have ho := isOpen_extChartAt_source (I := M.model) p
  have hx := mem_extChartAt_source (I := M.model) p
  have h := act_commute ho hx (axis_smooth p i) (hZ.mono (subset_univ _)) (extend_smooth p v)
  have hc : act (extend p v) (axisFn p i) =ᶠ[𝓝 p] fun _ => components p p v i := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [act, d_axis p i y hy]
    have eq : components p y (extend p v y) = components p p v :=
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    exact congrFun eq i
  have hz : act Z (act (extend p v) (axisFn p i)) p = 0 := by
    unfold act d at *
    rw [hc.mfderiv_eq, mfderiv_const]
    rfl
  rw [hz, zero_sub, act, extend_self, act, d_axis p i p hx] at h
  exact h

theorem moving_coframe (hab : a < b) (ht : t ∈ Icc a b)
    (hφ : Generates (Icc a b) (fun s => -Y s) φ)
    (hY : VectorFieldOn M univ (Y t))
    (x : M) (v : Tangent M x) (i : Fin M.dim) :
    HasDerivWithinAt (fun s => coframe (φ t x) i (φ s x) (push (φ s) x v))
      (coframe (φ t x) i (φ t x)
        (bracket (Y t) (extend (φ t x) (push (φ t) x v)) (φ t x))) (Icc a b) t := by
  have hm := moving_d hab ht hφ hY x v (isOpen_extChartAt_source (φ t x))
    (mem_extChartAt_source _) (axis_smooth (φ t x) i)
  rw [d_axis_act _ _ _ hY] at hm
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (fun s => φ s x) (Icc a b) :=
    hφ.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ h => ⟨h,mem_univ _⟩)
  apply hm.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [(hc t ht).continuousWithinAt
    ((isOpen_extChartAt_source (I := M.model) (φ t x)).mem_nhds (mem_extChartAt_source _))]
    with s hs
  exact (d_axis _ _ _ hs _).symm
end IndexGeometry.GEO12.Deturck.Motion
open Set Filter
open scoped ContDiff Manifold Topology
namespace IndexGeometry.GEO12.Deturck.Motion
open Geometry RicciFlow Transport.Native IndexGeometry.GEO12.Pullback
variable {M : Manifold} {I : Set ℝ}

open TensorCalculus Transport.Native
section
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H N] {S : Set N}

theorem evaluate {G : ℝ → RiemannianMetric M} (hg : SmoothMetrics G I)
    {t : N → ℝ} {x : N → M} {v w : ∀ y, Tangent M (x y)}
    (ht : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ t S) (hm : MapsTo t S I)
    (hx : ContMDiffOn J M.model ∞ x S)
    (hv : ContMDiffOn J M.model.tangent ∞
      (fun y => (⟨x y, v y⟩ : TangentBundle M.model M)) S)
    (hw : ContMDiffOn J M.model.tangent ∞
      (fun y => (⟨x y, w y⟩ : TangentBundle M.model M)) S) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun y => (G (t y)).g (x y) (v y) (w y)) S := by
  intro p hp
  let c := x p
  let U := (extChartAt M.model c).source
  have ho : IsOpen U := isOpen_extChartAt_source c
  have hc : x p ∈ U := mem_extChartAt_source c
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model c) (x p) :=
    contMDiffAt_extChartAt' (by simpa [U] using hc)
  have co (u : ∀ y, Tangent M (x y)) (hu : ContMDiffOn J M.model.tangent ∞
      (fun y => (⟨x y, u y⟩ : TangentBundle M.model M)) S) (i : Fin M.dim) :
      ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞ (fun y => coframe c i (x y) (u y)) S p := by
    have htan := he.contMDiffAt_tangentMap
      (X := (⟨x p, u p⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
    have hco := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := ∞)).contMDiffAt.comp _ htan
    exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp
      _ hco).comp_contMDiffWithinAt p (hu p hp)
  have hmem : x ⁻¹' U ∈ 𝓝[S] p := (hx p hp).continuousWithinAt (ho.mem_nhds hc)
  have hG (i j : Fin M.dim) : ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞
      (fun y => component (G (t y)) c i j (x y)) S p := by
    have hs := hg U ho _ _ (extend_smooth c (basis c i)) (extend_smooth c (basis c j))
    have hh := hs.comp ((ht.prodMk hx).mono (inter_subset_left (t := x ⁻¹' U)))
      (fun y hy => ⟨hm hy.1,hy.2⟩)
    exact (hh p ⟨hp,hc⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hmem)
  have eq (y) (hy : x y ∈ U) : (G (t y)).g (x y) (v y) (w y) =
      ∑ i, ∑ j, coframe c i (x y) (v y) *
        (coframe c j (x y) (w y) * component (G (t y)) c i j (x y)) := by
    conv_lhs => rw [← coframe_span hy (v y), ← coframe_span hy (w y)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, component]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  apply ContMDiffWithinAt.congr_of_eventuallyEq (f := fun y => ∑ i, ∑ j, coframe c i (x y) (v y) *
    (coframe c j (x y) (w y) * component (G (t y)) c i j (x y))) _ _ (eq p hc)
  · exact ContMDiffWithinAt.sum fun i _ => ContMDiffWithinAt.sum fun j _ =>
      (co v hv i).mul ((co w hw j).mul (hG i j))
  · exact eventuallyEq_of_mem hmem eq

end

variable {φ : ℝ → Auto M} {G : ℝ → RiemannianMetric M}

theorem smooth_pull (hu : UniqueDiffOn ℝ I) (hg : SmoothMetrics G I) (hφ : Family I φ) :
    SmoothMetrics (fun s => pulled (φ s) (G s)) I := by
  intro U ho X Y hx hy
  have tr (Z : TangentField M) (hz : VectorFieldOn M U Z) :=
    transported (F := fun z => φ z.1 z.2) hφ hu (J := 𝓘(ℝ, ℝ).prod M.model)
      (S := I ×ˢ U) (x := Prod.snd) (v := fun z => Z z.2)
      contMDiffOn_fst (fun _ h => h.1) (hz.comp contMDiffOn_snd (fun _ h => h.2))
  exact evaluate hg contMDiffOn_fst (fun _ h => h.1)
    (hφ.mono (prod_mono_right (subset_univ U))) (tr X hx) (tr Y hy)

theorem regular (hu : UniqueDiffOn ℝ I) (hg : SmoothMetrics G I) (hφ : Family I φ)
    (x : M) (v w : Tangent M x) : DifferentiableOn ℝ (pairing G φ x v w) (I ×ˢ I) := by
  have tr (u : Tangent M x) :=
    transported (F := fun z => φ z.1 z.2) hφ hu (J := 𝓘(ℝ, ℝ × ℝ))
      (S := I ×ˢ I) (t := Prod.snd) (x := fun _ => x) (v := fun _ => u)
      contDiffOn_snd.contMDiffOn (fun _ h => h.2) contMDiffOn_const
  have hc := hφ.comp (f := fun r : ℝ × ℝ => (r.2,x))
    (s := I ×ˢ I) (contDiffOn_snd.contMDiffOn.prodMk contMDiffOn_const)
    (fun _ h => ⟨h.2,mem_univ _⟩)
  exact (evaluate hg contDiffOn_fst.contMDiffOn (fun _ h => h.1) hc
    (tr v) (tr w)).contDiffOn.differentiableOn (by simp)

theorem expansion (g : RiemannianMetric M) (c y : M)
    (hy : y ∈ (Sobolev.chart c).source) (u v : Tangent M y) :
    g.g y u v = ∑ i, ∑ j, (coframe c i y u * coframe c j y v) * component g c i j y := by
  conv_lhs => rw [← coframe_span hy u, ← coframe_span hy v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, component]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

theorem coframe_extend (c y : M) (hy : y ∈ (Sobolev.chart c).source)
    (u : Tangent M c) (i : Fin M.dim) :
    coframe c i y (extend c u y) = coframe c i c u := by
  have eq : components c y (extend c u y) = components c c u :=
    ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
  exact congrFun eq i

theorem moving_terms {ι : Type} [Fintype ι]
    (A B : ι → ℝ → ℝ) (C : ι → ι → ℝ → ℝ) (A' B' : ι → ℝ)
    {t : ℝ} (ha : ∀ i, HasDerivWithinAt (A i) (A' i) I t)
    (hb : ∀ i, HasDerivWithinAt (B i) (B' i) I t)
    (hc : ∀ i j, DifferentiableWithinAt ℝ (C i j) I t) :
    HasDerivWithinAt (fun s => ∑ i, ∑ j,
      (A i s * B j s - A i t * B j t) * C i j s)
      ((∑ i, ∑ j, A' i * B j t * C i j t) + ∑ i, ∑ j, A i t * B' j * C i j t) I t := by
  simp only [← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
  have h := (((ha i).mul (hb j)).sub_const (A i t * B j t)).mul (hc i j).hasDerivWithinAt
  simpa only [Pi.mul_apply, sub_self, zero_mul, add_zero, add_mul] using! h

variable {a b t : ℝ} {Y : ℝ → TangentField M}
variable [BoundarylessManifold M.model M]

theorem moving_pair (hab : a < b) (ht : t ∈ Icc a b)
    (hφ : Generates (Icc a b) (fun s => -Y s) φ)
    (hY : VectorFieldOn M univ (Y t)) (g : RiemannianMetric M)
    (x : M) (v w : Tangent M x) :
    let c := φ t x
    let u := push (φ t) x v
    let z := push (φ t) x w
    HasDerivWithinAt (fun s => (g.g (φ s x) (push (φ s) x v) (push (φ s) x w)) -
      g.g (φ s x) (extend c u (φ s x)) (extend c z (φ s x)))
      (g.g c (bracket (Y t) (extend c u) c) z + g.g c u (bracket (Y t) (extend c z) c))
      (Icc a b) t := by
  intro c u z
  let A := fun (r : Tangent M x) (i : Ix M) (s : ℝ) => coframe c i (φ s x) (push (φ s) x r)
  let D := fun (r : Tangent M x) (i : Ix M) =>
    coframe c i c (bracket (Y t) (extend c (push (φ t) x r)) c)
  let C := fun i j s => component g c i j (φ s x)
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hx := mem_extChartAt_source (I := M.model) c
  have hd (i j) : DifferentiableWithinAt ℝ (C i j) (Icc a b) t :=
    (along hφ (uniqueDiffOn_Icc hab) ht x (f := component g c i j) ((OrdinaryJet.comp_smooth g c c hx i j).mdifferentiableAt (by simp))).differentiableWithinAt
  have h := moving_terms (A v) (A w) C (D v) (D w) (moving_coframe hab ht hφ hY x v)
    (moving_coframe hab ht hφ hY x w) hd
  rw [expansion g c c hx _ z, expansion g c c hx u _]
  apply h.congr_of_eventuallyEq_of_mem _ ht
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (fun s => φ s x) (Icc a b) :=
    hφ.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ h => ⟨h,mem_univ _⟩)
  filter_upwards [(hc t ht).continuousWithinAt (ho.mem_nhds hx)] with s hs
  rw [expansion g c (φ s x) hs, expansion g c (φ s x) hs]
  simp only [coframe_extend c (φ s x) hs, sub_mul, Finset.sum_sub_distrib]
  rfl

theorem frozen (hab : a < b) (ht : t ∈ Icc a b)
    (hφ : Generates (Icc a b) (fun s => -Y s) φ)
    (hY : VectorFieldOn M univ (Y t)) (g : RiemannianMetric M)
    (x : M) (v w : Tangent M x) :
    HasDerivWithinAt (fun s => g.g (φ s x) (push (φ s) x v) (push (φ s) x w))
      (-lieMetric g (Y t) (φ t x) (push (φ t) x v) (push (φ t) x w)) (Icc a b) t := by
  let c := φ t x
  let u := push (φ t) x v
  let z := push (φ t) x w
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hx := mem_extChartAt_source (I := M.model) c
  have hy := hY.mono (subset_univ (Sobolev.chart c).source)
  have hu := extend_smooth c u
  have hz := extend_smooth c z
  let B := fun y => g.g y (extend c u y) (extend c z y)
  have hb : MDifferentiableAt M.model 𝓘(ℝ, ℝ) B c :=
    ((g.smooth _ ho _ _ hu hz).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := along hφ (uniqueDiffOn_Icc hab) ht x hb
  have hm := moving_pair hab ht hφ hY g x v w
  have he := hm.add hd
  change HasDerivWithinAt (fun s => g.g (φ s x) (push (φ s) x v) (push (φ s) x w) - B (φ s x) + B (φ s x)) _ _ _ at he
  simp only [sub_add_cancel] at he
  apply he.congr_deriv
  change g.g c (bracket (Y t) (extend c u) c) z + g.g c u (bracket (Y t) (extend c z) c) +
      d B c (-(Y t c)) = -lieMetric g (Y t) c u z
  unfold B
  rw [d_neg_dir, compatible M g _ ho _ _ _ hy hu hz c hx,
    ← torsionFree M g _ ho _ _ hy hu c hx, ← torsionFree M g _ ho _ _ hy hz c hx]
  simp only [extend_self, map_sub, LinearMap.sub_apply, nabla, lieMetric]
  ring

theorem variation (hab : a < b) (hg : SmoothMetrics G (Icc a b)) (h : RiemannianMetric M)
    (hφ : Generates (Icc a b) (fun s => -W (G s) h) φ) :
    Variation h G (Icc a b) φ := by
  exact ⟨smooth_pull (uniqueDiffOn_Icc hab) hg hφ.1, regular (uniqueDiffOn_Icc hab) hg hφ.1,
    fun t ht x v w => frozen hab ht hφ (Gauge.smooth (G t) h) (G t) x v w⟩

end IndexGeometry.GEO12.Deturck.Motion

namespace IndexGeometry.GEO12.Deturck
open Geometry RicciFlow IndexGeometry.GEO12.Pullback
variable {M : Manifold}

theorem change_of_gauge (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {h : RiemannianMetric M} {G : ℝ → RiemannianMetric M}
    (hg : Solution h G (Icc 0 b))
    (hs : SmoothFieldOnStrip (Icc 0 b) (fun t => -W (G t) h)) :
    ∃ (φ : ℝ → Auto M) (k : ℝ → RiemannianMetric M),
      Generates (Icc 0 b) (fun t => -W (G t) h) φ ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ t ∈ Icc 0 b, IsPull (φ t) (G t) (k t)) ∧ k 0 = G 0 ∧ IsFlow k (Icc 0 b) := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  exact pullback_step hM hb hg hs (fun _ hφ => Motion.variation hb hg.1 h hφ)

end IndexGeometry.GEO12.Deturck

open scoped ContDiff Manifold Topology
open Set Filter
namespace IndexGeometry.GEO12.Deturck.Strip
open Geometry RicciFlow IndexGeometry.GEO12.Pullback Support.AtlasComparison
variable {M : Manifold} {b r : ℝ}

theorem time_coord (hb : 0 < b) (hr : r ∈ Icc 0 b) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ Function.Involutive A ∧
      (∀ t ∈ Icc 0 b, 0 ≤ A t) ∧ ∀ᶠ s in 𝓝 (A r), 0 ≤ s → A s ∈ Icc 0 b := by
  rcases hr.2.eq_or_lt with he | he
  · subst r
    refine ⟨fun s => b-s, contDiff_const.sub contDiff_id, fun x => sub_sub_cancel _ _,
      fun t ht => sub_nonneg.mpr ht.2, ?_⟩
    simp only [sub_self]
    filter_upwards [gt_mem_nhds hb] with s hs h
    exact ⟨sub_nonneg.mpr hs.le, sub_le_self _ h⟩
  · refine ⟨id, contDiff_id, fun _ => rfl, fun _ h => h.1, ?_⟩
    filter_upwards [gt_mem_nhds he] with s hs h
    exact ⟨h,hs.le⟩

variable [BoundarylessManifold M.model M]
theorem local_extension (hb : 0 < b) (hr : r ∈ Icc 0 b) (p : M)
    (f : ℝ × M → Model M)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M) ∞ f
      (Icc 0 b ×ˢ (Sobolev.chart p).source)) :
    ∃ H : ℝ × M → Model M, (∀ᶠ z in 𝓝 (r,p), ContMDiffAt (𝓘(ℝ, ℝ).prod M.model)
      𝓘(ℝ, Model M) ∞ H z) ∧ H =ᶠ[𝓝[Icc 0 b ×ˢ univ] (r,p)] f := by
  obtain ⟨A,hA,hi,hn,ha⟩ := time_coord hb hr
  let e := Sobolev.chart p
  let Q := fun z : ℝ × M => (Fin.snoc (α := fun _ => ℝ) (e z.2) (A z.1) : Seeley.Space M.dim)
  let P := fun z : Seeley.Space M.dim => (A (z (Fin.last M.dim)), e.symm (fun i => z i.castSucc))
  have he (z : ℝ × M) (hz : z.2 ∈ e.source) : P (Q z) = z := by
    simp only [P,Q,Fin.snoc_last,Fin.snoc_castSucc,hi _,e.left_inv hz, Prod.mk.eta]
  have hQ (z : ℝ × M) (hz : z.2 ∈ e.source) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Seeley.Space M.dim) ∞ Q z := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Q, Fin.snoc_last]
      exact hA.contMDiff.contMDiffAt.comp z contMDiffAt_fst
    | cast j =>
      simp only [Q, Fin.snoc_castSucc]
      have h : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z.2 :=
        contMDiffAt_extChartAt' (by simpa [e] using hz)
      exact ((ContinuousLinearMap.proj j : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp
        z.2 h).comp z contMDiffAt_snd
  let L := fun z : Seeley.Space M.dim => z (Fin.last M.dim)
  let R := fun z : Seeley.Space M.dim => (fun i : Fin M.dim => z i.castSucc)
  have hl : ContDiff ℝ ∞ L := (ContinuousLinearMap.proj _ : Seeley.Space M.dim →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ ∞ R := contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj _ : Seeley.Space M.dim →L[ℝ] ℝ).contDiff
  let q := Q (r,p)
  have hq : L q = A r := Fin.snoc_last _ _
  have hrq : R q = e p := funext fun i => Fin.snoc_castSucc _ _ _
  have htarget : e p ∈ interior e.target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  let D := {z | z ∈ Seeley.posSide M.dim ∧ A (L z) ∈ Icc 0 b ∧ R z ∈ interior e.target}
  have hD : D ∈ 𝓝[Seeley.posSide M.dim] q := by
    have h1 : Tendsto L (𝓝 q) (𝓝 (A r)) := hq ▸ hl.continuous.continuousAt
    have h2 : Tendsto R (𝓝 q) (𝓝 (e p)) := hrq ▸ hR.continuous.continuousAt
    filter_upwards [self_mem_nhdsWithin,
      (h1.eventually ha).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (h2 (isOpen_interior.mem_nhds htarget))] with z hz ht hu
    exact ⟨hz, ht hz, hu⟩
  have hd : ContDiffOn ℝ ∞ (f ∘ P) D := by
    have hp : ContMDiffOn 𝓘(ℝ, Seeley.Space M.dim) (𝓘(ℝ, ℝ).prod M.model) ∞ P D := by
      intro z hz
      have h := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p
        (show R z ∈ e.target from interior_subset hz.2.2)).contMDiffAt
          (mem_interior_iff_mem_nhds.mp hz.2.2)
      exact ((hA.comp hl).contMDiff.contMDiffAt.prodMk
        (h.comp z hR.contMDiff.contMDiffAt)).contMDiffWithinAt
    exact (hf.comp hp (fun z hz => ⟨hz.2.1,e.map_target (interior_subset hz.2.2)⟩)).contDiffOn
  obtain ⟨U,ho,hp,H,hs,hagree⟩ := localizeExtension (Seeley.halfSpaceExtension M.dim)
    q (Model M) (f ∘ P) D hD hd
  have h0 := (hQ (r,p) (mem_extChartAt_source _)).continuousAt
  have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (r,p), z.2 ∈ e.source :=
    continuousAt_snd ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  refine ⟨H ∘ Q, ?_, ?_⟩
  · filter_upwards [hsrc,h0 (ho.mem_nhds hp)] with z hz hu
    exact (hs.contDiffAt (ho.mem_nhds hu)).contMDiffAt.comp z (hQ z hz)
  · have ht : Tendsto Q (𝓝[Icc 0 b ×ˢ univ] (r,p)) (𝓝[Seeley.posSide M.dim] q) := by
      apply h0.continuousWithinAt.tendsto_nhdsWithin
      intro z hz
      change 0 ≤ L (Q z)
      simpa only [L,Q,Fin.snoc_last] using hn z.1 hz.1
    filter_upwards [ht.eventually hagree,hsrc.filter_mono nhdsWithin_le_nhds] with z hz hu
    exact hz.trans (congrArg f (he z hu))

theorem lift_extension (hb : 0 < b) (X : ℝ → TangentField M)
    (hf : ∀ p : M, ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M) ∞
      (fun z : ℝ × M => components p z.2 (X z.1 z.2))
      (Icc 0 b ×ˢ (Sobolev.chart p).source)) :
    SmoothFieldOnStrip (Icc 0 b) X := by
  rintro ⟨r,p⟩ ⟨hr,_⟩
  obtain ⟨H,hH,he⟩ := local_extension hb hr p _ (hf p)
  let e := Sobolev.chart p
  let T := fun z : ℝ × M => (⟨e z.2, H z⟩ : TangentBundle 𝓘(ℝ, Model M) (Model M))
  let Y := tangentMap 𝓘(ℝ, Model M) M.model e.symm ∘ T
  have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (r,p), z.2 ∈ e.source :=
    continuousAt_snd ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  have hi : e p ∈ interior e.target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have hec : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e p :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have htar : ∀ᶠ z : ℝ × M in 𝓝 (r,p), e.target ∈ 𝓝 (e z.2) := by
    filter_upwards [(hec.continuousAt.comp (x := (r,p)) continuousAt_snd)
      (isOpen_interior.mem_nhds hi)] with z hz
    exact mem_interior_iff_mem_nhds.mp hz
  refine ⟨Y, ?_, ?_⟩
  · filter_upwards [hH,hsrc,htar] with z hz hsz htz
    have he' : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z.2 :=
      contMDiffAt_extChartAt' (by simpa [e] using hsz)
    have hT : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M).tangent ∞ T z := by
      apply Bundle.contMDiffAt_totalSpace.mpr
      refine ⟨he'.comp z contMDiffAt_snd, ?_⟩
      simpa only [T, trivializationAt_model_space_apply] using! hz
    have hs := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p
      (show e z.2 ∈ e.target from mem_of_mem_nhds htz)).contMDiffAt htz
    exact (hs.contMDiffAt_tangentMap (X := T z) (m := ∞) (by simp)).comp z hT
  · filter_upwards [he,hsrc.filter_mono nhdsWithin_le_nhds, htar.filter_mono nhdsWithin_le_nhds]
      with z hz hsz htz
    have hD := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := M.model)
      (x := p) hsz
    rw [mfderivWithin_of_mem_nhds (mem_of_superset htz (extChartAt_target_subset_range p))] at hD
    unfold Y T
    rw [Function.comp_apply, hz]
    change (⟨e.symm (e z.2), _⟩ : TangentBundle M.model M) = _
    exact Bundle.TotalSpace.ext (e.left_inv hsz) (heq_of_eq (DFunLike.congr_fun hD _))

variable {I : Set ℝ}
abbrev RegularOn (I : Set ℝ) (U : Set M) (F : ℝ × M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ F (I ×ˢ U)

omit [BoundarylessManifold M.model M] in
theorem spatial {F : ℝ × M → ℝ} (hu : UniqueDiffOn ℝ I) {U : Set M} (ho : IsOpen U)
    (hf : RegularOn I U F) {X : TangentField M} (hX : VectorFieldOn M U X) :
    RegularOn I U (fun z => d (fun y => F (z.1,y)) z.2 (X z.2)) := by
  have hu' : UniqueMDiffOn (𝓘(ℝ, ℝ).prod M.model) (I ×ˢ U) :=
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr hu).prod ho.uniqueMDiffOn
  have hz : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ).tangent ∞
      (fun z : ℝ × M => (⟨z.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (I ×ˢ U) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)).comp_contMDiffOn contMDiffOn_fst
  have hp := (contMDiff_equivTangentBundleProd_symm (n := ∞)).comp_contMDiffOn
    (hz.prodMk (hX.comp contMDiffOn_snd (fun _ h => h.2)))
  have hd := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu').comp hp
    (fun _ h => h)
  apply ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn hd).congr
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  have he := mfderivWithin_comp y (s := U) (f := fun z : M => (s,z))
    (hf.mdifferentiableOn (by simp) (s,y) ⟨hs,hy⟩)
    ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt)
    (fun _ hz => ⟨hs,hz⟩) (ho.uniqueMDiffOn y hy)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hy), mfderivWithin_of_mem_nhds (ho.mem_nhds hy),
    mfderiv_prod_right] at he
  exact DFunLike.congr_fun he (X y)

open scoped Matrix
open Transport.Native
variable {G : ℝ → RiemannianMetric M}
omit [BoundarylessManifold M.model M] in
theorem det_smooth {U : Set M} (A : ℝ × M → Matrix (Ix M) (Ix M) ℝ)
    (h : ∀ i j, RegularOn I U (fun z => A z i j)) :
    RegularOn I U (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  intro z hz
  exact ContMDiffWithinAt.sum fun σ _ => contMDiffWithinAt_const.mul
    (ContMDiffWithinAt.prod fun i _ => h (σ i) i z hz)

omit [BoundarylessManifold M.model M] in
theorem gram_smooth (hg : SmoothMetrics G I) (c : M) (i j : Ix M) :
    RegularOn I (Sobolev.chart c).source (fun z => component (G z.1) c i j z.2) :=
  hg _ (isOpen_extChartAt_source c) _ _ (extend_smooth c _) (extend_smooth c _)

omit [BoundarylessManifold M.model M] in
theorem inv_smooth (hg : SmoothMetrics G I) (c : M) (i j : Ix M) :
    RegularOn I (Sobolev.chart c).source (fun z => OrdinaryJet.inv (G z.1) c i j z.2) := by
  let A := fun z : ℝ × M => chartGram (G z.1) c z.2
  let u := fun k => (1 : Matrix (Ix M) (Ix M) ℝ) k j
  let v := fun (z : ℝ × M) k => OrdinaryJet.inv (G z.1) c k j z.2
  have ha (k l) : RegularOn I (Sobolev.chart c).source (fun z => A z k l) :=
    gram_smooth hg c k l
  have hc : RegularOn I (Sobolev.chart c).source (fun z => ((A z).updateCol i u).det) := by
    apply det_smooth
    intro k l
    by_cases h : l = i
    · subst l
      simp only [Matrix.updateCol_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateCol_ne h]
      exact ha _ _
  have hn (z : ℝ × M) (hz : z ∈ I ×ˢ (Sobolev.chart c).source) : (A z).det ≠ 0 :=
    (chart_positive (G z.1) c z.2 hz.2).det_pos.ne'
  apply (((det_smooth A ha).inv₀ hn).mul hc).congr
  intro z hz
  have he : A z *ᵥ v z = u := OrdinaryJet.inverse_system (G z.1) c z.2 hz.2 j
  change v z i = (A z).det⁻¹ * ((A z).updateCol i u).det
  rw [← Matrix.cramer_apply, ← he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hn z hz)]

open TensorCalculus
omit [BoundarylessManifold M.model M] in
theorem slot_smooth (hu : UniqueDiffOn ℝ I) (hg : SmoothMetrics G I)
    (h : RiemannianMetric M) (c : M) (a b j : Ix M) :
    RegularOn I (Sobolev.chart c).source (fun z => Gauge.slot (G z.1) h c a b j z.2) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (l : Ix M) : VectorFieldOn M (Sobolev.chart c).source (coordField c l) :=
    extend_smooth c (basis c l)
  have hd (l i k) := spatial hu ho (gram_smooth hg c i k) (hc l)
  have he := hg _ ho _ _ (hc j) (nabla_smooth h ho (hc a) (hc b))
  apply (((((hd a b j).add (hd b j a)).sub (hd j a b)).div₀
    (contMDiffOn_const (c := (2:ℝ))) (fun _ _ => two_ne_zero)).sub he).congr
  rintro ⟨t,y⟩ ⟨_,hy⟩
  have H (l) := diff_of_smooth ho hy (hc l)
  have hb (i k) : bracket (coordField c i) (coordField c k) y = 0 :=
    bracket_extend c _ _ y hy
  simp only [Gauge.slot, Gauge.B, map_sub, koszul_field (G t) (H a) (H b) (H j),
    expression, hb, map_zero, sub_zero, add_zero, component, Pi.add_apply]
  rfl

omit [BoundarylessManifold M.model M] in
theorem test_smooth (hu : UniqueDiffOn ℝ I) (hg : SmoothMetrics G I)
    (h : RiemannianMetric M) (c : M) (j : Ix M) :
    RegularOn I (Sobolev.chart c).source (fun z => Gauge.test (G z.1) h c j z.2) := by
  let F := fun a b (z : ℝ × M) => OrdinaryJet.inv (G z.1) c a b z.2 * Gauge.slot (G z.1) h c a b j z.2
  suffices H : RegularOn I (Sobolev.chart c).source (fun z => ∑ a, ∑ b, F a b z) from
    H.congr fun z hz => Gauge.test_eq (G z.1) h c z.2 hz.2 j
  intro z hz
  exact ContMDiffWithinAt.sum fun a _ => ContMDiffWithinAt.sum fun b _ =>
    (inv_smooth hg c a b z hz).mul (slot_smooth hu hg h c a b j z hz)

omit [BoundarylessManifold M.model M] in
theorem gauge_coordinates (hu : UniqueDiffOn ℝ I) (hg : SmoothMetrics G I)
    (h : RiemannianMetric M) (c : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M) ∞
      (fun z : ℝ × M => components c z.2 (-W (G z.1) h z.2))
      (I ×ˢ (Sobolev.chart c).source) := by
  apply contMDiffOn_pi_module_iff.mpr
  intro i
  let F := fun j (z : ℝ × M) => OrdinaryJet.inv (G z.1) c i j z.2 * Gauge.test (G z.1) h c j z.2
  have hh : RegularOn I (Sobolev.chart c).source (fun z => ∑ j, F j z) := by
    intro z hz
    exact ContMDiffWithinAt.sum fun j _ =>
      (inv_smooth hg c i j z hz).mul (test_smooth hu hg h c j z hz)
  apply hh.neg.congr
  intro z hz
  change coframe c i z.2 (-W (G z.1) h z.2) = -(∑ j, F j z)
  rw [map_neg, chart_dual (G z.1) c z.2 hz.2]
  simp only [F, OrdinaryJet.inv, Gauge.test, (G z.1).symm z.2 (W (G z.1) h z.2)]

theorem gauge_strip (hb : 0 < b) (hg : SmoothMetrics G (Icc 0 b)) (h : RiemannianMetric M) :
    SmoothFieldOnStrip (Icc 0 b) (fun t => -W (G t) h) :=
  lift_extension hb _ (gauge_coordinates (uniqueDiffOn_Icc hb) hg h)

end IndexGeometry.GEO12.Deturck.Strip

namespace IndexGeometry.GEO12.Deturck
open Geometry RicciFlow IndexGeometry.GEO12.Pullback
variable {M : Manifold}

/-- The solution of the modified PDE alone suffices for the forward construction. -/
theorem pull_solution (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {h : RiemannianMetric M} {G : ℝ → RiemannianMetric M}
    (hg : Solution h G (Icc 0 b)) :
    ∃ (φ : ℝ → Auto M) (k : ℝ → RiemannianMetric M),
      Generates (Icc 0 b) (fun t => -W (G t) h) φ ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ t ∈ Icc 0 b, IsPull (φ t) (G t) (k t)) ∧ k 0 = G 0 ∧ IsFlow k (Icc 0 b) := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  exact change_of_gauge hM hb hg (Strip.gauge_strip hb hg.1 h)

theorem shortTime_iff : shortTime ↔
    ∀ {M : Manifold}, Closed M → ∀ g₀ h : RiemannianMetric M,
      ∃ b : ℝ, 0 < b ∧ ∃ g : ℝ → RiemannianMetric M, g 0 = g₀ ∧ Solution h g (Icc 0 b) := by
  constructor
  · intro H M hM g₀ h
    obtain ⟨b,hb,g,_,_,he,hg,_⟩ := H hM g₀ h
    exact ⟨b,hb,g,he,hg⟩
  · intro H M hM g₀ h
    obtain ⟨b,hb,g,he,hg⟩ := H hM g₀ h
    obtain ⟨φ,k,hφ,hid,hp,hk,hr⟩ := pull_solution hM hb hg
    exact ⟨b,hb,g,φ,k,he,hg,hφ,hid,hp,hk.trans he,hr⟩

end IndexGeometry.GEO12.Deturck

open scoped ContDiff Manifold Topology
open Set Filter
namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry RicciFlow TensorCalculus Transport.Native
variable {M : Manifold}

def symmetric (x : M) : Submodule ℝ (Tangent M x →ₗ[ℝ] Cotangent M x) where
  carrier := {B | ∀ u v, B u v = B v u}
  add_mem' := by
    intro A B ha hb u v
    simp only [LinearMap.add_apply, ha u v, hb u v]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a B hb u v
    simp only [LinearMap.smul_apply, hb u v]

abbrev Form (x : M) := ↥(symmetric x)
abbrev Pair (M : Manifold) := {p : Ix M × Ix M // p.1 ≤ p.2}
abbrev rank (M : Manifold) := Fintype.card (Pair M)
abbrev Vec (M : Manifold) := Fin (rank M) → ℝ
def index (M : Manifold) := Fintype.equivFin (Pair M)
def entry (i j : Ix M) : Fin (rank M) :=
  index M ⟨(min i j, max i j), min_le_max⟩

theorem entry_comm (i j : Ix M) : entry (M := M) i j = entry (M := M) j i := by
  simp only [entry, min_comm i j, max_comm i j]

theorem entry_surj (l : Fin (rank M)) : ∃ i j : Ix M, entry (M := M) i j = l := by
  obtain ⟨⟨⟨i,j⟩,h⟩,rfl⟩ := (index M).surjective l
  change i ≤ j at h
  exact ⟨i,j,by simp [entry,min_eq_left h,max_eq_right h]⟩

def encode (c x : M) : Form x →ₗ[ℝ] Vec M where
  toFun B l := B.val (coordField c ((index M).symm l).val.1 x)
    (coordField c ((index M).symm l).val.2 x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem encode_entry (c x : M) (B : Form x) (i j : Ix M) :
    encode c x B (entry (M := M) i j) = B.val (coordField c i x) (coordField c j x) := by
  have h : ∀ u v, B.val u v = B.val v u := B.property
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, entry, Equiv.symm_apply_apply]
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hji, max_eq_left hji, h]

def decode (c x : M) (w : Vec M) : Form x :=
  ⟨∑ i, ∑ j, (coframe c i x).smulRight (w (entry (M := M) i j) • coframe c j x), by
    intro u v
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [entry_comm (M := M) j i]
    ring⟩

theorem decode_apply (c x : M) (w : Vec M) (u v : Tangent M x) :
    (decode c x w).val u v = ∑ i, ∑ j, coframe c i x u *
      (w (entry (M := M) i j) * coframe c j x v) := by
  simp only [decode, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul]

theorem encode_decode (c x : M) (hx : x ∈ (Sobolev.chart c).source) (w : Vec M) :
    encode c x (decode c x w) = w := by
  funext l
  obtain ⟨i,j,rfl⟩ := entry_surj l
  rw [encode_entry, decode_apply]
  simp [coframe_basis hx]

theorem decode_encode (c x : M) (hx : x ∈ (Sobolev.chart c).source) (B : Form x) :
    decode c x (encode c x B) = B := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [decode_apply]
  conv_rhs => rw [← coframe_span hx u, ← coframe_span hx v]
  simp only [encode_entry, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

def atChart (c x : M) (hx : x ∈ (Sobolev.chart c).source) : Form x ≃ₗ[ℝ] Vec M :=
  { encode c x with
    invFun := decode c x
    left_inv := decode_encode c x hx
    right_inv := encode_decode c x hx }

open Classical in
def coord (c x : M) : Form x ≃ₗ[ℝ] Vec M :=
  if hx : x ∈ (Sobolev.chart c).source then atChart c x hx
  else atChart x x (mem_extChartAt_source x)

theorem coord_apply {c x : M} (hx : x ∈ (Sobolev.chart c).source) (B : Form x) (i j : Ix M) :
    coord c x B (entry (M := M) i j) = B.val (coordField c i x) (coordField c j x) := by
  rw [coord, dite_eq_left hx]
  exact encode_entry c x B i j

theorem coord_symm {c x : M} (hx : x ∈ (Sobolev.chart c).source) (v : Vec M) :
    (coord c x).symm v = decode c x v := by
  rw [coord, dite_eq_left hx]
  rfl

theorem decode_smooth {c : M} {U : Set M} (ho : IsOpen U) (hs : U ⊆ (Sobolev.chart c).source)
    {X Y : TangentField M} (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y)
    {v : M → Vec M} (hv : ∀ l, ScalarOn M U (fun y => v y l)) :
    ScalarOn M U (fun y => (decode c y (v y)).val (X y) (Y y)) := by
  simp only [decode_apply]
  intro x h
  exact ContMDiffWithinAt.sum fun i _ => ContMDiffWithinAt.sum fun j _ =>
    (coframe_smooth i U ho hs X hx x h).mul
      ((hv _ x h).mul (coframe_smooth j U ho hs Y hy x h))

def bundle (M : Manifold) : SmoothBundle M ℝ where
  rank := rank M
  fiber := Form
  group x := @Submodule.addCommGroup ℝ (Tangent M x →ₗ[ℝ] Cotangent M x) _ _ _ (symmetric x)
  module x := inferInstanceAs (Module ℝ (Form x))
  patch c := (Sobolev.chart c).source
  opened := isOpen_extChartAt_source
  covers := mem_extChartAt_source
  coord := coord
  transition := by
    intro a b v l
    obtain ⟨i,j,rfl⟩ := entry_surj l
    have ho := (isOpen_extChartAt_source (I := M.model) a).inter (isOpen_extChartAt_source (I := M.model) b)
    apply (decode_smooth (c := b) ho inter_subset_right
      ((extend_smooth a (basis a i)).mono inter_subset_left)
      ((extend_smooth a (basis a j)).mono inter_subset_left)
      (v := fun _ => v) (fun _ => contMDiffOn_const)).congr
    intro y hy
    rw [coord_apply hy.1, coord_symm hy.2]
    rfl

abbrev Field (M : Manifold) := ∀ x : M, Form x
def asTensor (s : Field M) : BilinearField M := fun y => (s y).val

theorem section_iff {U : Set M} (ho : IsOpen U) (s : Field M) :
    (bundle M).SectionOn U s ↔ bilinearOn U (asTensor s) := by
  constructor
  · intro h V hv hs X Y hx hy p hp
    let A := V ∩ (Sobolev.chart p).source
    have ha : IsOpen A := hv.inter (isOpen_extChartAt_source p)
    have he (l) : ScalarOn M A (fun y => coord p y (s y) l) :=
      (h p l).mono (inter_subset_inter_left _ hs)
    have hr : ScalarOn M A (fun y => asTensor s y (X y) (Y y)) := by
      apply (decode_smooth (c := p) ha inter_subset_right (hx.mono inter_subset_left)
        (hy.mono inter_subset_left) he).congr
      intro y hy'
      rw [← coord_symm hy'.2, LinearEquiv.symm_apply_apply]
      rfl
    exact (hr.contMDiffAt (ha.mem_nhds ⟨hp,mem_extChartAt_source p⟩)).contMDiffWithinAt
  · intro h c l
    obtain ⟨i,j,rfl⟩ := entry_surj l
    have he := h _ (ho.inter (isOpen_extChartAt_source c)) inter_subset_left _ _
      ((extend_smooth c (basis c i)).mono inter_subset_right)
      ((extend_smooth c (basis c j)).mono inter_subset_right)
    exact he.congr fun y hy => coord_apply hy.2 _ _ _

def sectionOf (g : RiemannianMetric M) : Field M := fun x => ⟨g.g x, g.symm x⟩

theorem section_smooth (g : RiemannianMetric M) :
    (bundle M).SectionOn univ (sectionOf g) :=
  (section_iff isOpen_univ _).mpr fun U ho _ X Y => g.smooth U ho X Y

def Positive (s : Field M) := ∀ x v, v ≠ 0 → 0 < (s x).val v v

def metric (s : Field M) (hs : (bundle M).SectionOn univ s) (hp : Positive s) :
    RiemannianMetric M where
  g := asTensor s
  symm x := (s x).property
  positive := hp
  smooth U ho := (section_iff isOpen_univ s).mp hs U ho (subset_univ _)

open Geometry RicciFlow TensorCalculus Transport.Native
variable {M : Manifold} {x : M} {s : Field M}

def Regular (s : Field M) (x : M) :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ (bundle M).SectionOn U s

theorem Regular.diff (h : Regular s x) {X Y : TangentField M}
    (hx : DiffField x X) (hy : DiffField x Y) :
    DiffScalar x (fun y => (s y).val (X y) (Y y)) := by
  obtain ⟨U,ho,hu,hs⟩ := h
  have he (Z : TangentField M) (hz : DiffField x Z) (i : Ix M) :
      DiffScalar x (fun y => coframe x i y (Z y)) := by
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) x :=
      contMDiffAt_extChartAt' (mem_chart_source _ _)
    have ht := he.contMDiffAt_tangentMap (X := (⟨x, Z x⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)
    have hc := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := ∞)).contMDiffAt.comp _ ht
    exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp
      _ hc).mdifferentiableAt (by simp) |>.comp x hz
  have hm := (isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)
  have hf (i) : DiffScalar x (fun y => coord x y (s y) i) :=
    ((hs x i).contMDiffAt (inter_mem (ho.mem_nhds hu) hm)).mdifferentiableAt (by simp)
  let F := fun i j (y : M) => coframe x i y (X y) *
    (coord x y (s y) (entry (M := M) i j) * coframe x j y (Y y))
  have H : DiffScalar x (∑ i, ∑ j, F i j) := MDifferentiableAt.sum fun i _ =>
    MDifferentiableAt.sum fun j _ => (he X hx i).mul ((hf _).mul (he Y hy j))
  apply H.congr_of_eventuallyEq
  filter_upwards [hm] with y h
  simp only [Finset.sum_apply]
  have h1 := decode_apply x y (coord x y (s y)) (X y) (Y y)
  rw [← coord_symm h, LinearEquiv.symm_apply_apply] at h1
  exact h1

variable (g : RiemannianMetric M)
def raw (s : Field M) (x : M) (p : Tangent M x) (X Y : TangentField M) :=
  d (fun y => (s y).val (X y) (Y y)) x p -
    (s x).val (leviCivita g X x p) (Y x) - (s x).val (X x) (leviCivita g Y x p)

theorem raw_symm (s : Field M) (p : Tangent M x) (X Y : TangentField M) :
    raw g s x p X Y = raw g s x p Y X := by
  have he (y : M) (u v : Tangent M y) : (s y).val u v = (s y).val v u := (s y).property u v
  unfold raw
  rw [funext fun y => he y (X y) (Y y), he x (leviCivita g X x p), he x (X x)]
  ring

theorem raw_left (h : Regular s x) (p : Tangent M x) (Y : TangentField M)
    (hy : DiffField x Y) :
    TensorialAt M.model (Model M) (V := Tangent M) (fun X => raw g s x p X Y) x where
  smul := by
    intro f X hf hx
    have hn := nabla_leibniz g hf (diff_extend p) hx
    simp only [nabla, act, extend_self] at hn
    simp only [raw, hn, Pi.smul_apply', map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_add, LinearMap.add_apply, d_mul hf (h.diff hx hy)]
    ring
  add := by
    intro X Z hx hz
    have hn := nabla_add_right g (diff_extend p) hx hz
    simp only [nabla, extend_self] at hn
    simp only [raw, hn, Pi.add_apply, map_add, LinearMap.add_apply, d_add (h.diff hx hy) (h.diff hz hy)]
    ring

theorem raw_right (h : Regular s x) (p : Tangent M x) (X : TangentField M)
    (hx : DiffField x X) :
    TensorialAt M.model (Model M) (V := Tangent M) (raw g s x p X) x := by
  rw [show raw g s x p X = fun Y => raw g s x p Y X from funext (raw_symm g s p X)]
  exact raw_left g h p X hx

def formD (h : Regular s x) (p : Tangent M x) : Form x :=
  ⟨(TensorialAt.mkHom₂ (raw g s x p) x (raw_left g h p) (raw_right g h p)).toLinearMap₁₂,
    by
      intro u v
      have he (a b : Tangent M x) := TensorialAt.mkHom₂_apply
        (raw_left g h p) (raw_right g h p) (diff_extend a) (diff_extend b)
      simp only [extend_self] at he
      exact (he u v).trans ((raw_symm g s p _ _).trans (he v u).symm)⟩

theorem formD_eval (h : Regular s x) (p : Tangent M x) {X Y : TangentField M}
    (hx : DiffField x X) (hy : DiffField x Y) :
    (formD g h p).val (X x) (Y x) = raw g s x p X Y :=
  TensorialAt.mkHom₂_apply (raw_left g h p) (raw_right g h p) hx hy

theorem formD_ext (h : Regular s x) (p u v : Tangent M x) :
    (formD g h p).val u v = raw g s x p (extend x u) (extend x v) := by
  simpa only [extend_self] using formD_eval g h p (diff_extend u) (diff_extend v)

theorem ext_form {A B : Form x} (h : ∀ u v, A.val u v = B.val u v) : A = B :=
  Subtype.ext (LinearMap.ext fun u => LinearMap.ext (h u))

def derivativeAt (h : Regular s x) : Tangent M x →ₗ[ℝ] Form x where
  toFun := formD g h
  map_add' := by
    intro p q
    have hn (v : Tangent M x) := nabla_add_left g (diff_extend p) (diff_extend q) (diff_extend v)
    simp only [nabla, Pi.add_apply, extend_self] at hn
    apply ext_form
    intro u v
    change (formD g h (p+q)).val u v = (formD g h p).val u v + (formD g h q).val u v
    simp only [formD_ext, raw, hn, d_add_dir, map_add, LinearMap.add_apply]
    ring
  map_smul' := by
    intro a p
    have hf : DiffScalar x (fun _ => a) := mdifferentiableAt_const
    have hn (v : Tangent M x) := nabla_smul_left g hf (diff_extend p) (diff_extend v)
    simp only [nabla, Pi.smul_apply', extend_self] at hn
    apply ext_form
    intro u v
    change (formD g h (a • p)).val u v = a * (formD g h p).val u v
    simp only [formD_ext, raw, hn, d_smul_dir, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

open Classical in
def derivative (s : Field M) (x : M) : Tangent M x →ₗ[ℝ] Form x :=
  if h : Regular s x then derivativeAt g h else 0

theorem derivative_eq (h : Regular s x) (p : Tangent M x) {X Y : TangentField M}
    (hx : DiffField x X) (hy : DiffField x Y) :
    (derivative g s x p).val (X x) (Y x) = raw g s x p X Y := by
  rw [derivative, dite_eq_left h]
  exact formD_eval g h p hx hy

theorem derivative_ext (h : Regular s x) (p u v : Tangent M x) :
    (derivative g s x p).val u v = raw g s x p (extend x u) (extend x v) := by
  rw [derivative, dite_eq_left h]
  exact formD_ext g h p u v

theorem derivative_smooth {U : Set M} (ho : IsOpen U) {X : TangentField M}
    (hs : (bundle M).SectionOn U s) (hx : VectorFieldOn M U X) :
    (bundle M).SectionOn U (fun y => derivative g s y (X y)) := by
  apply (section_iff ho _).mpr
  intro V hv hvu Y Z hy hz
  have h := (section_iff ho s).mp hs V hv hvu
  have h1 := directional_smooth hv (h Y Z hy hz) (hx.mono hvu)
  have h2 := h _ Z (nabla_smooth g hv (hx.mono hvu) hy) hz
  have h3 := h Y _ hy (nabla_smooth g hv (hx.mono hvu) hz)
  apply ((h1.sub h2).sub h3).congr
  intro y hm
  exact derivative_eq g (s := s) ⟨U,ho,hvu hm,hs⟩ (X y)
    (diff_of_smooth hv hm hy) (diff_of_smooth hv hm hz)

theorem derivative_local {U : Set M} (ho : IsOpen U) {t : Field M}
    (hs : (bundle M).SectionOn U s) (ht : (bundle M).SectionOn U t)
    (he : ∀ y ∈ U, s y = t y) (hx : x ∈ U) :
    derivative g s x = derivative g t x := by
  apply LinearMap.ext
  intro p
  apply ext_form
  intro u v
  rw [derivative_ext g ⟨U,ho,hx,hs⟩, derivative_ext g ⟨U,ho,hx,ht⟩]
  unfold raw
  rw [he x hx]
  have heq : (fun y => (s y).val (extend x u y) (extend x v y)) =ᶠ[𝓝 x]
      fun y => (t y).val (extend x u y) (extend x v y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [he y hy]
  rw [d_congr heq]

theorem derivative_add {U : Set M} (ho : IsOpen U) {t : Field M}
    (hs : (bundle M).SectionOn U s) (ht : (bundle M).SectionOn U t) (hx : x ∈ U) :
    derivative g (fun y => s y + t y) x = derivative g s x + derivative g t x := by
  have ha : Regular (fun y => s y + t y) x := by
    refine ⟨U,ho,hx,?_⟩
    intro c i
    apply ((hs c i).add (ht c i)).congr
    intro y _
    change coord c y (s y + t y) i = _
    rw [map_add]
    rfl
  have h1 : Regular s x := ⟨U,ho,hx,hs⟩
  have h2 : Regular t x := ⟨U,ho,hx,ht⟩
  apply LinearMap.ext
  intro p
  apply ext_form
  intro u v
  change _ = (derivative g s x p).val u v + (derivative g t x p).val u v
  rw [derivative_ext g ha, derivative_ext g h1, derivative_ext g h2]
  simp only [raw, Submodule.coe_add, LinearMap.add_apply, d_add
    (h1.diff (diff_extend u) (diff_extend v)) (h2.diff (diff_extend u) (diff_extend v))]
  ring

theorem derivative_leibniz {U : Set M} (ho : IsOpen U) {f : M → ℝ}
    (hf : ScalarOn M U f) (hs : (bundle M).SectionOn U s) (hx : x ∈ U) (p : Tangent M x) :
    derivative g (fun y => f y • s y) x p =
      d f x p • s x + f x • derivative g s x p := by
  have ha : Regular (fun y => f y • s y) x := by
    refine ⟨U,ho,hx,?_⟩
    intro c i
    apply ((hf.mono inter_subset_left).mul (hs c i)).congr
    intro y _
    change coord c y (f y • s y) i = _
    rw [map_smul]
    rfl
  have h1 : Regular s x := ⟨U,ho,hx,hs⟩
  apply ext_form
  intro u v
  change _ = d f x p * (s x).val u v + f x * (derivative g s x p).val u v
  rw [derivative_ext g ha, derivative_ext g h1]
  have h2 := d_mul (diff_scalar_on ho hx hf) (h1.diff (diff_extend u) (diff_extend v)) p
  simp only [raw, Submodule.coe_smul_of_tower, LinearMap.smul_apply, smul_eq_mul,
    h2, extend_self]
  ring

def connection : (bundle M).Connection where
  D := derivative g
  smooth _ ho _ _ hs hx := derivative_smooth g ho hs hx
  locality _ ho _ _ hs ht he _ hx := derivative_local g ho hs ht he hx
  add _ ho _ _ hs ht _ hx := derivative_add g ho hs ht hx
  leibniz _ ho _ _ hf hs _ hx p := derivative_leibniz g ho hf hs hx p

end IndexGeometry.GEO12.Deturck.MetricBundle

open Set Filter
open scoped ContDiff Matrix Topology
namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry Parabolic
variable {M : Manifold}

def matrix (v : Vec M) : Matrix (Ix M) (Ix M) ℝ :=
  Matrix.of fun i j => v (entry (M := M) i j)

theorem hermitian (v : Vec M) : (matrix v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, matrix, entry_comm (M := M) j i]

def value (v : Vec M) (ξ : Model M) := ∑ i, ∑ j, v (entry (M := M) i j) * ξ i * ξ j

theorem value_eq (v : Vec M) (ξ : Model M) :
    value v ξ = star ξ ⬝ᵥ (matrix v *ᵥ ξ) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, matrix,
    Matrix.of_apply, value, mul_comm, mul_left_comm]

theorem value_positive (v : Vec M) :
    (matrix v).PosDef ↔ ∀ ξ : Model M, ξ ≠ 0 → 0 < value v ξ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right (hermitian v)]
  simp only [value_eq]

theorem positive_sphere (v : Vec M) :
    (matrix v).PosDef ↔ ∀ ξ : Metric.sphere (0 : Model M) 1, 0 < value v ξ.val := by
  rw [value_positive]
  constructor
  · intro h ξ
    apply h ξ.val
    intro hz
    have ht := ξ.property
    simp [hz] at ht
  · intro h ξ hξ
    have hn := norm_pos_iff.mpr hξ
    let u := ‖ξ‖⁻¹ • ξ
    have hu : u ∈ Metric.sphere (0 : Model M) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn.ne']
    have he : value v ξ = ‖ξ‖ ^ 2 * value v u := by
      have hh : ‖ξ‖ • u = ξ := smul_inv_smul₀ hn.ne' ξ
      conv_lhs => rw [← hh]
      simp only [value, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    exact mul_pos (pow_pos hn _) (h ⟨u,hu⟩)

theorem open_positive (M : Manifold) :
    IsOpen {v : Vec M | (matrix v).PosDef} := by
  let S := Metric.sphere (0 : Model M) 1
  let f := fun p : Vec M × S => value p.1 p.2.val
  have hf : Continuous f := by
    unfold f value
    have hu (i : Ix M) : Continuous (fun p : Vec M × S => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hv (l : Fin (rank M)) : Continuous (fun p : Vec M × S => p.1 l) :=
      (continuous_apply l).comp continuous_fst
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hv _).mul (hu i)).mul (hu j)
  have hc := isClosedMap_fst_of_compactSpace _ (isClosed_le hf (continuous_const (y := 0)))
  rw [← isClosed_compl_iff]
  convert hc using 1
  ext v
  simp [positive_sphere, mem_image, f, S]

abbrev Jet (M : Manifold) := Systems.Jet (bundle M)

def allowed (c : M) : Set (Jet M) :=
  {z | z.1 ∈ (Sobolev.chart c).target ∧ (matrix (M := M) z.2.2.1).PosDef}

def principalMatrix (z : Jet M) : Systems.Mat M :=
  fun i j => (matrix (M := M) z.2.2.1)⁻¹ i j

theorem target_open (hM : Closed M) (c : M) : IsOpen (Sobolev.chart c).target := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let x := (Sobolev.chart c).symm y
  have hx : x ∈ (Sobolev.chart c).source := (Sobolev.chart c).map_target hy
  have hi : Sobolev.chart c x ∈ interior (Sobolev.chart c).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ c) (by simpa [Sobolev.chart] using hx)).mp
      BoundarylessManifold.isInteriorPoint
  rw [show Sobolev.chart c x = y from (Sobolev.chart c).right_inv hy] at hi
  exact mem_interior_iff_mem_nhds.mp hi

theorem allowed_open (hM : Closed M) (c : M) : IsOpen (allowed c) :=
  ((target_open hM c).preimage (continuous_fst (X := Model M))).inter
    ((open_positive M).preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))

theorem allowed_domain {c : M} {z : Jet M} (hz : z ∈ allowed c) :
    z.1 ∈ Sobolev.domain (bundle M) c univ := by
  have hm := (Sobolev.chart c).map_target hz.1
  exact ⟨_,⟨⟨hm,hm⟩,trivial⟩,(Sobolev.chart c).right_inv hz.1⟩

theorem principal_positive {c : M} {z : Jet M} (hz : z ∈ allowed c) :
    Systems.Positive (principalMatrix z) := by
  have h := hz.2.inv
  constructor
  · intro i j
    simpa only [star_trivial] using! h.isHermitian.apply j i
  · intro ξ hξ
    simpa only [Systems.quad, principalMatrix, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h.dotProduct_mulVec_pos hξ

theorem coord_positive {x c : M} (hx : x ∈ (Sobolev.chart c).source) (B : Form x) :
    (matrix (coord c x B)).PosDef ↔ ∀ v, v ≠ 0 → 0 < B.val v v := by
  rw [value_positive]
  let V := fun ξ : Model M => ∑ i, ξ i • coordField c i x
  have eq (ξ) : value (coord c x B) ξ = B.val (V ξ) (V ξ) := by
    simp only [value, coord_apply hx, V, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [eq]
  constructor
  · intro H v hv
    let ξ := fun i => TensorCalculus.coframe c i x v
    have he : V ξ = v := TensorCalculus.coframe_span hx v
    have hn : ξ ≠ 0 := by
      intro hz
      rw [hz] at he
      exact hv (he.symm.trans (by simp [V]))
    exact he ▸ H ξ hn
  · intro H ξ hξ
    apply H
    intro hz
    apply hξ
    funext i
    have ht := congrArg (TensorCalculus.coframe c i x) hz
    simpa [V, map_sum, TensorCalculus.coframe_basis hx] using ht

theorem allowed_jet {c x : M} (hx : x ∈ (Sobolev.chart c).source)
    (D : (bundle M).Connection) (t : ℝ) (s : Field M) :
    Systems.jet D c t s x ∈ allowed c ↔ ∀ v, v ≠ 0 → 0 < (s x).val v v := by
  exact (and_iff_right ((Sobolev.chart c).map_source hx)).trans (coord_positive hx (s x))

theorem actual_matrix (g : RiemannianMetric M) (D : (bundle M).Connection)
    (t : ℝ) {c x : M} (hx : x ∈ (Sobolev.chart c).source) :
    principalMatrix (M := M) (Systems.jet D c t (sectionOf g) x) =
      fun i j => (chartGram g c x)⁻¹ i j := by
  have he : matrix (coord c x (sectionOf g x)) = chartGram g c x := by
    ext i j
    exact coord_apply hx (sectionOf g x) i j
  rw [← he]
  rfl

theorem principal_smooth (c : M) :
    ContDiffOn ℝ ∞ (principalMatrix (M := M)) (allowed c) := by
  let f : Jet M → OrdinaryJet.Data M := fun z =>
    (fun i j => z.2.2.1 (entry (M := M) i j), 0, 0, 0)
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    (OrdinaryJet.smooth_A (M := M) i j).comp hf.contDiffOn (fun _ hz => hz.2)

end IndexGeometry.GEO12.Deturck.MetricBundle

open scoped ContDiff Manifold Topology
open Set Filter
namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry RicciFlow Parabolic
variable {M : Manifold}

abbrev Lower (M : Manifold) := M → Jet M → Vec M
def system (B : Lower M) : Systems.QuasilinearData (bundle M) :=
  ⟨allowed, fun _ => principalMatrix (M := M), B⟩

def background (hM : Closed M) (h : RiemannianMetric M) (P : Sobolev.Partition (bundle M) univ) :
    Systems.Background (bundle M) := ⟨hM,h,connection h,P⟩

theorem admissible_iff (A : Systems.Background (bundle M)) (B : Lower M) (t : ℝ) (s : Field M) :
    Systems.admissible A (system B) t s ↔ Positive s :=
  forall_congr' fun x => allowed_jet (mem_extChartAt_source x) A.conn t s

theorem quasilinear (A : Systems.Background (bundle M)) (B : Lower M)
    (hb : ∀ c, ContDiffOn ℝ ∞ (B c) (allowed c))
    (he : ∀ (c x : M), x ∈ (Sobolev.chart c).source → ∀ t (v : Field M) U, IsOpen U →
      x ∈ U → (bundle M).SectionOn U v → (∀ w, w ≠ 0 → 0 < (v x).val w w) →
      Systems.quasiAt A (system B) c t v x = Systems.quasiAt A (system B) x t v x) :
    Systems.QuasilinearSystem A (system B) := by
  refine ⟨fun c => ⟨allowed_open A.closed c, fun _ hz =>
    ⟨allowed_domain hz,principal_positive hz⟩, principal_smooth c, hb c⟩, ?_⟩
  intro c x hx t v U ho hu hv
  have ha := allowed_jet hx.1 A.conn t v
  exact ⟨ha.trans (allowed_jet (mem_extChartAt_source x) A.conn t v).symm,
    fun h => he c x hx.1 t v U ho hu hv (ha.mp h)⟩

abbrev Path (M : Manifold) := Systems.Path (bundle M)
variable {I : Set ℝ} {v : Path M}

theorem path_coord (h : Systems.SmoothPath I v) (c : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Vec M) ∞
      (fun z : ℝ × M => coord c z.2 (v z.1 z.2)) (I ×ˢ (Sobolev.chart c).source) := by
  have he : ContMDiffOn M.model 𝓘(ℝ, Model M) ∞ (Sobolev.chart c) (Sobolev.chart c).source :=
    fun _ hx => (contMDiffAt_extChartAt' (by simpa using hx)).contMDiffWithinAt
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M × ℝ) ∞
      (fun z : ℝ × M => (Sobolev.chart c z.2,z.1)) (I ×ˢ (Sobolev.chart c).source) :=
    (he.comp contMDiffOn_snd (fun _ hz => hz.2)).prodMk_space contMDiffOn_fst
  apply ((h c).contMDiffOn.comp hc
    (fun z hz => ⟨⟨z.2,⟨⟨hz.2,hz.2⟩,trivial⟩,rfl⟩,hz.1⟩)).congr
  intro z hz
  exact congrArg (fun y => coord c y (v z.1 y)) ((Sobolev.chart c).left_inv hz.2).symm

theorem slice_section (h : Systems.SmoothPath I v) {t : ℝ} (ht : t ∈ I) :
    (bundle M).SectionOn univ (v t) := by
  intro c i
  have hc : ContMDiffOn M.model 𝓘(ℝ, Vec M) ∞ (fun y => coord c y (v t y))
      (univ ∩ (Sobolev.chart c).source) :=
    (path_coord h c).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨ht,hy.2⟩)
  exact (ContinuousLinearMap.proj i : Vec M →L[ℝ] ℝ).contMDiff.comp_contMDiffOn hc

theorem path_smooth (h : Systems.SmoothPath I v) {G : ℝ → RiemannianMetric M}
    (he : ∀ t ∈ I, sectionOf (G t) = v t) : SmoothMetrics G I := by
  intro U ho X Y hx hy z hz
  let c := z.2
  let V := U ∩ (Sobolev.chart c).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source c)
  have hm : z.2 ∈ V := ⟨hz.2,mem_extChartAt_source c⟩
  have hs : I ×ˢ V ∈ 𝓝[I ×ˢ U] z :=
    mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd ((isOpen_extChartAt_source (I := M.model) c).mem_nhds (mem_extChartAt_source c)))))
      (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  apply ContMDiffWithinAt.mono_of_mem_nhdsWithin _ hs
  suffices H : Strip.RegularOn I V (fun p => (G p.1).g p.2 (X p.2) (Y p.2)) from H z ⟨hz.1,hm⟩
  have hw (Z : TangentField M) (hZ : VectorFieldOn M U Z) (i : Ix M) :
      Strip.RegularOn I V (fun p => TensorCalculus.coframe c i p.2 (Z p.2)) :=
    (TensorCalculus.coframe_smooth i V hv inter_subset_right Z
      (hZ.mono inter_subset_left)).comp contMDiffOn_snd (fun _ h => h.2)
  have hcoord (l) : Strip.RegularOn I V (fun p => coord c p.2 (v p.1 p.2) l) :=
    (ContinuousLinearMap.proj l : Vec M →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      ((path_coord h c).mono (fun _ h => ⟨h.1,h.2.2⟩))
  have hd : Strip.RegularOn I V (fun p => (decode c p.2 (coord c p.2 (v p.1 p.2))).val
      (X p.2) (Y p.2)) := by
    simp only [decode_apply]
    intro p hp
    exact ContMDiffWithinAt.sum fun i _ => ContMDiffWithinAt.sum fun j _ =>
      (hw X hx i p hp).mul ((hcoord _ p hp).mul (hw Y hy j p hp))
  apply hd.congr
  intro p hp
  have eq : decode c p.2 (coord c p.2 (v p.1 p.2)) = sectionOf (G p.1) p.2 := by
    rw [← coord_symm hp.2.2]
    exact ((coord c p.2).symm_apply_apply _).trans (congrFun (he _ hp.1).symm p.2)
  rw [eq]
  rfl

def evalMap (x : M) (u w : Tangent M x) : Vec M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ((coord x x).symm a).val u w
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }

theorem eval_time (h : Systems.SmoothPath I v) {t : ℝ} (ht : t ∈ I) (x : M)
    (u w : Tangent M x) :
    HasDerivWithinAt (fun s => (v s x : Form x).val u w)
      ((Systems.timeDerivative I v t x : Form x).val u w) I t := by
  have hh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec M) ∞ (fun y => coord x x (v y x)) I :=
    (path_coord h x).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hy => ⟨hy,mem_extChartAt_source x⟩)
  have hd := (hh.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hc := (evalMap x u w).hasFDerivAt.comp_hasDerivWithinAt t hd
  have he (s) : (v s x : Form x).val u w = evalMap x u w (coord x x (v s x)) := by
    exact congrArg (fun a : Form x => a.val u w) ((coord x x).symm_apply_apply _).symm
  exact hc.congr_of_mem (fun s _ => he s) ht

theorem recover {A : Systems.Background (bundle M)} {B : Lower M}
    {g₀ h : RiemannianMetric M} {b : ℝ} (hb : 0 < b)
    (h0 : v 0 = sectionOf g₀)
    (hs : C06_05.SmoothSolution A (system B) 0 (Icc 0 b) v)
    (he : ∀ (g : RiemannianMetric M) (t : ℝ) (x : M) (u w : Tangent M x),
      (Systems.quasiAt A (system B) x t (sectionOf g) x : Form x).val u w = rhs g h x u w) :
    ∃ G : ℝ → RiemannianMetric M, G 0 = g₀ ∧ Solution h G (Icc 0 b) := by
  classical
  let G := fun t => if ht : t ∈ Icc 0 b then
    metric (v t) (slice_section hs.1 ht) ((admissible_iff A B t (v t)).mp (hs.2 t ht).1)
    else g₀
  have hG (t) (ht : t ∈ Icc 0 b) : sectionOf (G t) = v t := by
    rw [show G t = _ from dite_eq_left ht]
    rfl
  have hinit : G 0 = g₀ := by
    have H := congrArg asTensor ((hG 0 (left_mem_Icc.mpr hb.le)).trans h0)
    have e : (G 0).g = g₀.g := H
    generalize G 0 = g at *
    cases g
    cases g₀
    cases e
    rfl
  refine ⟨G,hinit,path_smooth hs.1 hG,?_⟩
  intro t ht x u w
  have hd := eval_time hs.1 ht x u w
  have ee : Systems.timeDerivative (Icc 0 b) v t x =
      Systems.quasiAt A (system B) x t (sectionOf (G t)) x := by
    rw [(hs.2 t ht).2,hG t ht,Systems.evolution]
    exact add_zero _
  rw [ee,he] at hd
  exact hd.congr_of_mem (fun s hs => congrArg (fun y : Form x => y.val u w)
    (congrFun (hG s hs) x)) ht
end IndexGeometry.GEO12.Deturck.MetricBundle

open scoped ContDiff Manifold Topology
open Set Filter
namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry RicciFlow Parabolic
variable {M : Manifold}

theorem extend_metric (hM : Closed M) (h : RiemannianMetric M) (x : M) (v : Field M)
    {U : Set M} (ho : IsOpen U) (hu : x ∈ U) (hv : (bundle M).SectionOn U v)
    (hp : ∀ w, w ≠ 0 → 0 < (v x).val w w) :
    ∃ g : RiemannianMetric M, ∀ᶠ y in 𝓝 x, v y = sectionOf g y := by
  let : CompactSpace M := hM.1
  have hx : x ∈ (Sobolev.chart x).source := mem_extChartAt_source x
  have hc : ContinuousAt (fun y => coord x y (v y)) x :=
    continuousAt_pi.mpr fun i => ((hv x i).contMDiffAt
      ((ho.inter (isOpen_extChartAt_source x)).mem_nhds ⟨hu,hx⟩)).continuousAt
  have hn := hc.preimage_mem_nhds ((open_positive M).mem_nhds ((coord_positive hx _).mpr hp))
  obtain ⟨V,hs,hoV,hxV⟩ := mem_nhds_iff.mp (inter_mem
    ((ho.inter (isOpen_extChartAt_source x)).mem_nhds ⟨hu,hx⟩) hn)
  obtain ⟨f,h0,h1,hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
    hoV.isClosed_compl (isClosed_singleton (x := x))
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr hxV))
  let s : Field M := fun y => f y • v y + (1 - f y) • sectionOf h y
  have hz (y : M) (hy : y ∉ V) : ∀ᶠ z in 𝓝 y, s z = sectionOf h z := by
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hy)] with z he
    simp [s,he]
  have hpos : Positive s := by
    intro y w hw
    by_cases hy : y ∈ V
    · have ha := (coord_positive (hs hy).1.2 (v y)).mp (hs hy).2 w hw
      have hb := h.positive y w hw
      change 0 < f y * (v y).val w w + (1 - f y) * h.g y w w
      rcases (hf y).1.eq_or_lt with he|he
      · rw [← he]; simpa
      exact add_pos_of_pos_of_nonneg (mul_pos he ha)
        (mul_nonneg (sub_nonneg.mpr (hf y).2) hb.le)
    rw [(hz y hy).self_of_nhds]
    exact h.positive y w hw
  have hsec : (bundle M).SectionOn univ s := by
    intro c i y hy
    have hh := (section_smooth h c i).contMDiffAt
      ((isOpen_univ.inter ((bundle M).opened c)).mem_nhds hy)
    by_cases hV : y ∈ V
    · have ha := (hv c i).contMDiffAt
        ((ho.inter ((bundle M).opened c)).mem_nhds ⟨(hs hV).1.1,hy.2⟩)
      have hd := f.contMDiff y
      change ContMDiffWithinAt M.model 𝓘(ℝ, ℝ) ∞ (fun z => coord c z (s z) i) _ y
      simp only [s,map_add,map_smul]
      exact ((hd.mul ha).add (((contMDiffAt_const (c := (1 : ℝ))).sub hd).mul hh)).contMDiffWithinAt
    apply ContMDiffAt.contMDiffWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [hz y hV] with z he
    rw [he]
  refine ⟨metric s hsec hpos,?_⟩
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with y he
  change v y = s y
  simp [s,he]

theorem first_local (D : (bundle M).Connection) {v w : Field M} {x : M}
    (h : ∀ᶠ y in 𝓝 x, v y = w y) (u : Tangent M x) :
    Systems.first D v x u = Systems.first D w x u := by
  have he : (fun y => (bundle M).coord x y (v y)) =ᶠ[𝓝 x]
      fun y => (bundle M).coord x y (w y) := h.mono fun y hy => by dsimp; rw [hy]
  unfold Systems.first
  rw [he.mfderiv_eq,h.self_of_nhds]
  rfl

theorem quasi_local (A : Systems.Background (bundle M)) (B : Lower M)
    (c : M) (t : ℝ) {v w : Field M} {x : M} (h : ∀ᶠ y in 𝓝 x, v y = w y) :
    Systems.quasiAt A (system B) c t v x = Systems.quasiAt A (system B) c t w x := by
  have hj : Systems.jet A.conn c t v x = Systems.jet A.conn c t w x := by
    unfold Systems.jet
    simp only [h.self_of_nhds,first_local A.conn h]
  have hs (i j : Ix M) : Systems.second A.metric A.conn c v x i j =
      Systems.second A.metric A.conn c w x i j := by
    unfold Systems.second
    rw [first_local A.conn h]
    congr 1
    apply first_local
    exact h.eventually_nhds.mono fun y hy => first_local A.conn hy _
  unfold Systems.quasiAt Systems.principal
  simp only [hj,hs]

def Realizes (A : Systems.Background (bundle M)) (h : RiemannianMetric M) (B : Lower M) : Prop :=
  (∀ c, ContDiffOn ℝ ∞ (B c) (allowed c)) ∧
  ∀ (g : RiemannianMetric M) (t : ℝ) (c x : M), x ∈ (Sobolev.chart c).source →
    ∀ (u w : Tangent M x),
      (Systems.quasiAt A (system B) c t (sectionOf g) x : Form x).val u w = rhs g h x u w

theorem Realizes.isSystem {A : Systems.Background (bundle M)} {h : RiemannianMetric M}
    {B : Lower M} (hr : Realizes A h B) : Systems.QuasilinearSystem A (system B) := by
  apply quasilinear A B hr.1
  intro c x hx t v U ho hu hv hp
  obtain ⟨g,hg⟩ := extend_metric A.closed h x v ho hu hv hp
  rw [quasi_local A B c t hg,quasi_local A B x t hg]
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro w
  exact (hr.2 g t c x hx u w).trans (hr.2 g t x x (mem_extChartAt_source x) u w).symm

theorem shortTime_of_coefficients
    (coeff : ∀ {N : Manifold} (hN : Closed N) (h : RiemannianMetric N)
      (P : Sobolev.Partition (bundle N) univ), ∃ B, Realizes (background hN h P) h B) :
    Deturck.shortTime := by
  apply shortTime_iff.mpr
  intro N hN g₀ h
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists hN (bundle N)
  obtain ⟨B,hr⟩ := coeff hN h P
  let A := background hN h P
  have hi := (admissible_iff A B 0 (sectionOf g₀)).mpr g₀.positive
  obtain ⟨b,hb,v,h0,hs⟩ := C06_05.smooth_short_time A (system B) 0 hr.isSystem (Or.inl rfl)
    0 _ (section_smooth g₀) hi
  exact ⟨b,hb,recover hb h0 hs (fun g t x => hr.2 g t x x (mem_extChartAt_source x))⟩

end IndexGeometry.GEO12.Deturck.MetricBundle

namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry RicciFlow Parabolic
variable {M : Manifold}
open TensorCalculus Transport.Native

def rhsForm (g h : RiemannianMetric M) (x : M) : Form x :=
  let L := leviLinear g (diff_of_smooth isOpen_univ (mem_univ x) (Gauge.smooth g h))
  let T := (g.g x).comp L
  ⟨(-2 : ℝ) • ricciForm g x + (T + T.flip), by
    intro u v
    change -2 * ricci g x u v + (g.g x (L u) v + g.g x (L v) u) =
      -2 * ricci g x v u + (g.g x (L v) u + g.g x (L u) v)
    rw [Transport.ricci_symmetric g x u v, add_comm (g.g x (L u) v)]⟩

theorem rhsForm_apply (g h : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    (rhsForm g h x).val u v = rhs g h x u v := by
  unfold rhs lieMetric
  rw [g.symm x u]
  rfl

abbrev Formula (M : Manifold) := M → Jet M → Ix M → Ix M → ℝ

def lowerOf (F : Formula M) : Lower M := fun c z l =>
  F c z ((index M).symm l).val.1 ((index M).symm l).val.2

theorem realizes_of_components (A : Systems.Background (bundle M)) (h : RiemannianMetric M)
    (F : Formula M)
    (hf : ∀ c i j, ContDiffOn ℝ ∞ (fun z => F c z i j) (allowed c))
    (he : ∀ (g : RiemannianMetric M) (t : ℝ) (c x : M), x ∈ (Sobolev.chart c).source →
      ∀ i j : Ix M, F c (Systems.jet A.conn c t (sectionOf g) x) i j =
        rhs g h x (coordField c i x) (coordField c j x) -
        (Systems.principal A.metric A.conn c (fun a b => (chartGram g c x)⁻¹ a b) (sectionOf g) x :
          Form x).val (coordField c i x) (coordField c j x)) :
    Realizes A h (lowerOf F) := by
  refine ⟨fun c => contDiffOn_pi.mpr fun i => hf c _ _,?_⟩
  intro g t c x hx u w
  suffices e : (Systems.quasiAt A (system (lowerOf F)) c t (sectionOf g) x : Form x) =
      rhsForm g h x by rw [e,rhsForm_apply]
  unfold Systems.quasiAt
  dsimp only [system]
  rw [actual_matrix g A.conn t hx]
  rw [add_comm]
  apply eq_sub_iff_add_eq.mp
  apply ((bundle M).coord c x).injective
  refine (((bundle M).coord c x).apply_symm_apply _).trans ?_
  erw [map_sub]
  funext l
  have hc (s : (bundle M).fiber x) : (bundle M).coord c x s = encode c x s := by
    change coord c x s = _
    rw [coord,dite_eq_left hx]
    rfl
  erw [hc (rhsForm g h x),hc]
  refine (he g t c x hx ((index M).symm l).val.1 ((index M).symm l).val.2).trans ?_
  rw [← rhsForm_apply]
  rfl
end IndexGeometry.GEO12.Deturck.MetricBundle

namespace IndexGeometry.GEO12.Deturck
open Geometry TensorCalculus Transport.Native
open scoped ContDiff
variable {M : Manifold}

namespace Gauge
variable (g h : RiemannianMetric M) (c x : M)

def loweredSlot (a b j : Ix M) :=
  g.g x (coordField c j x) (conn g c a b x) - CovariantJet.lower g h c a b j x

def firstTerms (i j : Ix M) :=
  (∑ a, ∑ b, (loweredSlot g h c x a b j * partialC c i (inv g c a b) x -
    inv g c a b x * partialC c i (CovariantJet.lower g h c a b j) x)) -
  ∑ k, components c x (conn g c i j x) k *
    (∑ a, ∑ b, inv g c a b x * loweredSlot g h c x a b k)

theorem slot_lower (a b j : Ix M) :
    slot g h c a b j x = loweredSlot g h c x a b j :=
  map_sub (g.g x (coordField c j x)) _ _

variable (hx : x ∈ (Sobolev.chart c).source)
include hx

theorem slot_partial (i a b j : Ix M) :
    partialC c i (slot g h c a b j) x =
    Symbol.gamma (chartHess g c x) i a b j -
      partialC c i (CovariantJet.lower g h c a b j) x := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have hc (k) : VectorFieldOn M (Sobolev.chart c).source (coordField c k) :=
    extend_smooth c (basis c k)
  rw [slot_deriv g h c x hx]
  exact congrArg (Symbol.gamma (chartHess g c x) i a b j - ·)
    (compatible M g _ ho _ _ _ (hc i) (hc j) (nabla_smooth h ho (hc a) (hc b)) x hx).symm

theorem firstTerms_eq (i j : Ix M) :
    partialC c i (test g h c j) x - g.g x (conn g c i j x) (W g h x) =
    (∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.gamma (chartHess g c x) i a b j) +
    firstTerms g h c x i j := by
  have hp : g.g x (conn g c i j x) (W g h x) =
      ∑ k, components c x (conn g c i j x) k * test g h c k x := by
    conv_lhs => rw [← coframe_span hx (conn g c i j x)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  rw [test_deriv g h c x hx, hp, firstTerms, ← add_sub_assoc]
  have ht (k) : test g h c k x = ∑ a, ∑ b, inv g c a b x * loweredSlot g h c x a b k := by
    rw [test_eq g h c x hx]
    simp only [slot_lower]
  simp only [ht]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slot_partial g h c x hx,slot_lower]
  unfold inv
  ring

theorem remainder_eq (i j : Ix M) :
    remainder g h c x i j =
      2 * (∑ a, ∑ b, (chartGram g c x)⁻¹ a b *
        (product g c x i j a b - product g c x a j i b)) +
        firstTerms g h c x i j + firstTerms g h c x j i := by
  have he :
      -2 * ricci g x (coordField c i x) (coordField c j x) +
      (∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.gamma (chartHess g c x) i a b j) +
      (∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.gamma (chartHess g c x) j a b i) =
      (∑ a, ∑ b, (chartGram g c x)⁻¹ a b * Symbol.terms (chartHess g c x) i j a b) +
      2 * (∑ a, ∑ b, (chartGram g c x)⁻¹ a b *
        (product g c x i j a b - product g c x a j i b)) := by
    rw [ricci_chart g c x hx]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [rm_chart g c x hx, Symbol.terms]
    ring
  rw [chart_cancellation g c x hx] at he
  rw [remainder,rhs,lie_eq g h c x hx,firstTerms_eq g h c x hx,firstTerms_eq g h c x hx]
  unfold chartGram at *
  linarith only [he]

end Gauge

theorem smooth_remainder (hM : Closed M) :
    ∃ R : OrdinaryJet.Data M → Ix M → Ix M → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun z => R z i j) (OrdinaryJet.positive M)) ∧
      ∀ (g h : RiemannianMetric M) (c x : M), x ∈ (Sobolev.chart c).source →
        ∀ i j, R (OrdinaryJet.actual g h c x) i j = remainder g h c x i j := by
  obtain ⟨R,hR,he⟩ := OrdinaryJet.represent hM
  refine ⟨R,hR,?_⟩
  intro g h c x hx i j
  rw [Gauge.remainder_eq g h c x hx]
  exact he g h c x hx i j

end IndexGeometry.GEO12.Deturck

namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry TensorCalculus Transport.Native Parabolic
open scoped ContDiff Topology
open Filter Set
variable {M : Manifold}

/-- Restore both orders of each symmetric pair in a system jet. -/
def unpack (z : Jet M) : CovariantJet.Jet M :=
  (z.1, fun i j => z.2.2.1 (entry (M := M) i j),
    fun a i j => z.2.2.2 a (entry (M := M) i j))

theorem unpack_smooth (M : Manifold) : ContDiff ℝ ∞ (unpack (M := M)) := by
  unfold unpack
  fun_prop

def evalPair (x : M) (u v : Tangent M x) : (bundle M).fiber x →ₗ[ℝ] ℝ where
  toFun s := (s : Form x).val u v
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable (hM : Closed M) (h : RiemannianMetric M) (P : Sobolev.Partition (bundle M) univ)
variable (g : RiemannianMetric M) (c x : M) (hx : x ∈ (Sobolev.chart c).source)

include hx in
theorem derivative_component (b i j : Ix M) :
    (derivative h (sectionOf g) x (coordField c b x)).val (coordField c i x) (coordField c j x) =
      CovariantJet.first g h c b i j x := by
  have hd (k) : DiffField x (coordField c k) :=
    diff_of_smooth (isOpen_extChartAt_source c) hx (extend_smooth c (basis c k))
  exact derivative_eq h (s := sectionOf g) ⟨univ,isOpen_univ,mem_univ x,section_smooth g⟩
    (coordField c b x) (hd i) (hd j)

include hx in
theorem unpack_jet (t : ℝ) :
    unpack (M := M) (Systems.jet (background hM h P).conn c t (sectionOf g) x) =
      CovariantJet.jet g h c x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i j
    exact coord_apply hx (sectionOf g x) i j
  · funext a i j
    have he := Reference.first_cov (background hM h P) isOpen_univ (mem_univ x)
      (section_smooth g) (coordField c a x)
    change coord c x (Systems.first (background hM h P).conn (sectionOf g) x
      (coordField c a x)) (entry (M := M) i j) = _
    rw [he]
    refine (coord_apply hx (derivative h (sectionOf g) x (coordField c a x)) i j).trans ?_
    exact derivative_component h g c x hx a i j

include hx in
theorem second_component (a b i j : Ix M) :
    evalPair x (coordField c i x) (coordField c j x)
      (Systems.second h (background hM h P).conn c (sectionOf g) x a b) =
    CovariantJet.hessian g h c x a b i j := by
  let V := (Sobolev.chart c).source
  have ho : IsOpen V := isOpen_extChartAt_source c
  have hc (k) : VectorFieldOn M V (coordField c k) := extend_smooth c (basis c k)
  have hd (k) : DiffField x (coordField c k) := diff_of_smooth ho hx (hc k)
  have hg : (bundle M).SectionOn V (sectionOf g) := fun p l =>
    (section_smooth g p l).mono (inter_subset_inter_left _ (subset_univ V))
  let s : Field M := fun y => derivative h (sectionOf g) y (coordField c b y)
  have hs : Regular s x := ⟨V,ho,hx,derivative_smooth h ho hg (hc b)⟩
  let D := derivative h (sectionOf g) x
  let e := fun k => coordField c k x
  have h1 (r l) : (s x).val (e r) (e l) = CovariantJet.first g h c b r l x :=
    derivative_component h g c x hx b r l
  have ht : (fun y => (s y).val (coordField c i y) (coordField c j y)) =ᶠ[𝓝 x]
      CovariantJet.first g h c b i j :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => derivative_component h g c y hy b i j
  have hl : (s x).val (conn h c a i x) (e j) =
      ∑ k, CovariantJet.coeff h c a i k x * CovariantJet.first g h c b k j x := by
    rw [← coframe_span hx (conn h c a i x)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (h1 k j)
  have hr : (s x).val (e i) (conn h c a j x) =
      ∑ k, CovariantJet.coeff h c a j k x * CovariantJet.first g h c b i k x := by
    rw [← coframe_span hx (conn h c a j x)]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (h1 i k)
  have hb : (D (conn h c a b x)).val (e i) (e j) =
      ∑ k, CovariantJet.coeff h c a b k x * CovariantJet.first g h c k i j x := by
    have eq : (evalPair x (e i) (e j)).comp D (conn h c a b x) =
        ∑ k, CovariantJet.coeff h c a b k x * CovariantJet.first g h c k i j x := by
      rw [← coframe_span hx (conn h c a b x), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul,smul_eq_mul]
      exact congrArg (_ * ·) (derivative_component h g c x hx k i j)
    exact eq
  unfold Systems.second Systems.axis
  rw [map_sub, Reference.cov_second (background hM h P) ho hx hg (hc b),
    Reference.first_cov (background hM h P) ho hx hg]
  change (derivative h s x (e a)).val (coordField c i x) (coordField c j x) -
    (D (conn h c a b x)).val (e i) (e j) = _
  rw [derivative_eq h hs _ (hd i) (hd j),hb]
  change d _ x (e a) - (s x).val (conn h c a i x) (e j) -
    (s x).val (e i) (conn h c a j x) - _ = _
  rw [d_congr ht,hl,hr]
  simp only [CovariantJet.hessian, CovariantJet.correction, CovariantJet.jet,
    Finset.sum_add_distrib, partialC, e]
  ring

include hx in
theorem principal_component (i j : Ix M) :
    (Systems.principal h (background hM h P).conn c (fun a b => (chartGram g c x)⁻¹ a b)
      (sectionOf g) x : Form x).val (coordField c i x) (coordField c j x) =
      ∑ a, ∑ b, (chartGram g c x)⁻¹ a b * CovariantJet.hessian g h c x a b i j := by
  change evalPair x (coordField c i x) (coordField c j x)
    (Systems.principal h (background hM h P).conn c (fun a b => (chartGram g c x)⁻¹ a b)
      (sectionOf g) x) = _
  simp only [Systems.principal,map_sum,map_smul,smul_eq_mul,
    second_component hM h P g c x hx]
  rfl

end IndexGeometry.GEO12.Deturck.MetricBundle

namespace IndexGeometry.GEO12.Deturck.MetricBundle
open Geometry Parabolic
open scoped ContDiff
variable {M : Manifold}

/-- The difference between the coordinate and covariant second derivatives
must be added to the ordinary remainder when using the bundle equation. -/
theorem chart_formula (hM : Closed M) (h : RiemannianMetric M)
    (P : Sobolev.Partition (bundle M) univ) (c : M) :
    ∃ F : Jet M → Ix M → Ix M → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun z => F z i j) (allowed c)) ∧
      ∀ (g : RiemannianMetric M) (t : ℝ) (x : M), x ∈ (Sobolev.chart c).source →
        ∀ i j : Ix M, F (Systems.jet (background hM h P).conn c t (sectionOf g) x) i j =
          rhs g h x (coordField c i x) (coordField c j x) -
          (Systems.principal h (background hM h P).conn c (fun a b => (chartGram g c x)⁻¹ a b)
            (sectionOf g) x : Form x).val (coordField c i x) (coordField c j x) := by
  obtain ⟨R,hR,hre⟩ := smooth_remainder hM
  obtain ⟨D,B,E,K,hD,hB,hE,hK,he⟩ := CovariantJet.convert hM h c
  let data : CovariantJet.Jet M → OrdinaryJet.Data M := fun u => (u.2.1,D u,B u,E u)
  let F : Jet M → Ix M → Ix M → ℝ := fun z i j =>
    R (data (unpack z)) i j + ∑ a, ∑ b, principalMatrix z a b * K (unpack z) a b i j
  refine ⟨F,?_,?_⟩
  · have hs : ContDiffOn ℝ ∞ data (CovariantJet.domain c) := by
      have hd : ContDiffOn ℝ ∞ D (CovariantJet.domain c) :=
        contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr (hD a b)
      have hb : ContDiffOn ℝ ∞ B (CovariantJet.domain c) :=
        contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr (hB a b)
      have he' : ContDiffOn ℝ ∞ E (CovariantJet.domain c) :=
        contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
          contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hE a b i)
      exact (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (hd.prodMk (hb.prodMk he'))
    have hm : MapsTo (unpack (M := M)) (allowed c) (CovariantJet.domain c) :=
      fun _ hz => hz.1
    have hu := (unpack_smooth M).contDiffOn (s := allowed c)
    intro i j
    refine ((hR i j).comp (hs.comp hu hm) (fun z hz => hz.2)).add ?_
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp (principal_smooth c) a) b).mul
      ((hK a b i j).comp hu hm)
  · intro g t x hx i j
    obtain ⟨h1,h2,h3,h4⟩ := he g x hx
    have eq : data (CovariantJet.jet g h c x) = OrdinaryJet.actual g h c x := by
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact funext fun a => funext fun r => funext (h1 a r)
      · exact funext fun a => funext fun b => funext (h2 a b)
      · exact funext fun l => funext fun a => funext fun b => funext (h3 l a b)
    unfold F
    rw [unpack_jet hM h P g c x hx t, actual_matrix g _ t hx, eq, hre g h c x hx,
      principal_component hM h P g c x hx]
    simp only [h4, remainder, chartGram, mul_sub, Finset.sum_sub_distrib]
    ring

theorem coefficients (hM : Closed M) (h : RiemannianMetric M)
    (P : Sobolev.Partition (bundle M) univ) :
    ∃ B, Realizes (background hM h P) h B := by
  choose F hF using chart_formula hM h P
  exact ⟨lowerOf F, realizes_of_components _ h F (fun c => (hF c).1)
    (fun g t c x => (hF c).2 g t x)⟩

end IndexGeometry.GEO12.Deturck.MetricBundle

namespace IndexGeometry.GEO12.Deturck

theorem prove_shortTime : shortTime :=
  MetricBundle.shortTime_of_coefficients MetricBundle.coefficients

end IndexGeometry.GEO12.Deturck
