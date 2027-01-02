import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bochner
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.ScalarBochner

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.TensorCalculus
open IndexGeometry.GEO12.Transport.Native
namespace IndexGeometry.GEO12.Bochner

theorem leviCivitaBochner : Specs.IndexGeometry.GEO12.Bochner.leviCivitaBochner :=
  Geo0702.scalar_bochner

variable {M : Manifold} (g : RiemannianMetric M) {X : TangentField M} {x : M}
set_option maxHeartbeats 900000

def firstLinear (h : VectorFieldOn M Set.univ X) : BilinearField M := fun y =>
  (g.g y).comp ({
    toFun := leviCivita g X y
    map_add' := by
      intro a b
      have e := nabla_add_left g (diff_extend (x := y) a) (diff_extend b)
        (diff_of_smooth isOpen_univ (Set.mem_univ y) h)
      simpa only [nabla, Pi.add_apply, extend_self] using e
    map_smul' := by
      intro c a
      have hc : DiffScalar y (fun _ => c) := mdifferentiableAt_const
      have e := nabla_smul_left g hc (diff_extend a)
        (diff_of_smooth isOpen_univ (Set.mem_univ y) h)
      simpa only [nabla, Pi.smul_apply', extend_self, RingHom.id_apply] using e
    } : Tangent M y →ₗ[ℝ] Tangent M y)

theorem trace_first (h : VectorFieldOn M Set.univ X) (p : Tangent M x) :
    d (divergence g X) x p = traceMetric g x (derivTwo g (first g X) x p) := by
  have hb : bilinearOn Set.univ (firstLinear g h) := by
    intro V hv hs Y Z hy hz
    exact g.smooth V hv _ _ (nabla_smooth g hv hy (h.mono hs)) hz
  exact contraction_derivative g (firstLinear g h) isOpen_univ (Set.mem_univ x) hb p

theorem second (h : VectorFieldOn M Set.univ X) (p u v : Tangent M x) :
    derivTwo g (first g X) x p u v =
      g.g x (leviCivita g (nabla g (extend x u) X) x p) v -
      g.g x (leviCivita g X x (leviCivita g (extend x u) x p)) v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := compatible M g _ ho _ _ _ (extend_smooth x p)
    (nabla_smooth g ho (extend_smooth x u) (h.mono (Set.subset_univ _)))
    (extend_smooth x v) x hx
  simp only [nabla, extend_self] at e
  unfold derivTwo first
  rw [e]
  ring

theorem commute (h : VectorFieldOn M Set.univ X) (p u v : Tangent M x) :
    derivTwo g (first g X) x p u v - derivTwo g (first g X) x u p v =
      rm g x p u (X x) v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := representsCurvature M g _ ho _ _ _ (extend_smooth x p)
    (extend_smooth x u) (h.mono (Set.subset_univ _)) x hx v
  have hz : leviCivita g X x 0 = 0 := by
    have a := nabla_add_left g (diff_extend (x := x) 0) (diff_extend 0)
      (diff_of_smooth isOpen_univ (Set.mem_univ x) h)
    simp only [nabla, Pi.add_apply, extend_self, zero_add] at a
    exact (add_left_cancel (a.symm.trans (add_zero _).symm))
  simp only [curvature, nabla, extend_self, bracket_extend x p u x hx, hz, sub_zero,
    map_sub, LinearMap.sub_apply] at e
  rw [second g h, second g h, coordinate_symmetry g x p u, ← e]
  unfold nabla
  ring

theorem exterior_eq {α : OneForm M} (ha : CovectorFieldOn M Set.univ α)
    (u v : Tangent M x) :
    exterior α x u v = first g (raised g α) x u v - first g (raised g α) x v u := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h (a b : Tangent M x) := covectorD_eval g ho hx
    (α := α) (fun B hb _ => ha B hb (Set.subset_univ _)) (extend_smooth x a) (extend_smooth x b)
  simp only [covectorD, dualD, nabla, extend_self] at h
  unfold exterior first
  rw [h, h, coordinate_symmetry g x u v]
  ring

theorem deriv_exterior {α : OneForm M} (ha : CovectorFieldOn M Set.univ α)
    (p u v : Tangent M x) :
    derivTwo g (exterior α) x p u v =
    derivTwo g (first g (raised g α)) x p u v - derivTwo g (first g (raised g α)) x p v u := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := raised_smooth g isOpen_univ ha
  have hd (a b : Tangent M x) : DiffScalar x
      (fun y => first g (raised g α) y (extend x a y) (extend x b y)) :=
    diff_scalar_on ho hx (g.smooth _ ho _ _
      (nabla_smooth g ho (extend_smooth x a) (h.mono (Set.subset_univ _))) (extend_smooth x b))
  unfold derivTwo
  simp only [exterior_eq g ha, d_sub (hd u v) (hd v u)]
  ring

theorem contracted (h : VectorFieldOn M Set.univ X) (w : Tangent M x) :
    traceMetric g x (fun u v => derivTwo g (first g X) x u w v) -
      d (divergence g X) x w = ricci g x w (X x) := by
  rw [trace_first g h, ← trace_sub]
  simp only [commute g h, ricci]

theorem weitzenbock : Specs.IndexGeometry.GEO12.Bochner.weitzenbock := by
  intro M g α ha x w
  have h := contracted g (raised_smooth g isOpen_univ ha) w
  unfold hodgeOne roughOne deltaTwo deltaOne
  rw [d_neg]
  simp only [deriv_exterior g ha, trace_sub]
  unfold divergence first at h
  unfold first
  linarith only [h]

def df (f : M → ℝ) : OneForm M := fun y => (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap

theorem df_smooth {f : M → ℝ} (hf : ScalarOn M Set.univ f) :
    CovectorFieldOn M Set.univ (df f) :=
  fun _ ho hs _ hX => directional_smooth ho (hf.mono hs) hX

theorem hessian_symm {f : M → ℝ} (hf : ScalarOn M Set.univ f) (u v : Tangent M x) :
    first g (gradient g f) x u v = first g (gradient g f) x v u := by
  apply sub_eq_zero.mp
  change first g (raised g (df f)) x u v - first g (raised g (df f)) x v u = 0
  rw [← exterior_eq g (df_smooth hf)]
  have h := coordinate_act_commute (hf.mono (Set.subset_univ _)) u v
  simp only [act, extend_self] at h
  exact sub_eq_zero.mpr h

theorem third_symm {f : M → ℝ} (hf : ScalarOn M Set.univ f) (p u v : Tangent M x) :
    derivTwo g (first g (gradient g f)) x p u v =
    derivTwo g (first g (gradient g f)) x p v u := by
  unfold derivTwo
  have he : (fun y => first g (gradient g f) y (extend x u y) (extend x v y)) =
      fun y => first g (gradient g f) y (extend x v y) (extend x u y) :=
    funext fun _ => hessian_symm g hf _ _
  rw [he, hessian_symm g hf _ v, hessian_symm g hf u _]
  ring

theorem norm_second (h : VectorFieldOn M Set.univ X) (u v : Tangent M x) :
    first g (gradient g (fun y => g.g y (X y) (X y))) x u v =
      2 * (g.g x (leviCivita g X x u) (leviCivita g X x v) +
        derivTwo g (first g X) x u v (X x)) := by
  let F := fun y => g.g y (X y) (X y)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have ht := h.mono (Set.subset_univ (extChartAt M.model x).source)
  have hf : ScalarOn M Set.univ F := g.smooth _ isOpen_univ _ _ h h
  have e := covectorD_eval g ho hx (α := df F)
    (fun B hb _ => df_smooth hf B hb (Set.subset_univ _)) (extend_smooth x u) (extend_smooth x v)
  simp only [covectorD, dualD, nabla, extend_self] at e
  have a := twice_metric g ho hx (extend_smooth x u) (extend_smooth x v) ht ht
  have b := compatible M g _ ho _ _ _
    (nabla_smooth g ho (extend_smooth x u) (extend_smooth x v)) ht ht x hx
  simp only [act, nabla, extend_self] at a b
  unfold act nabla at a
  change g.g x (leviCivita g (raised g (df F)) x u) v = _
  rw [e, second g h]
  change d (fun y => d F y (extend x v y)) x u -
    d F x (leviCivita g (extend x v) x u) = _
  unfold F nabla
  rw [a, b, g.symm x (leviCivita g X x v) (leviCivita g X x u),
    g.symm x (X x) (leviCivita g (fun y => leviCivita g X y (extend x v y)) x u),
    g.symm x (X x) (leviCivita g X x (leviCivita g (extend x v) x u))]
  ring

theorem trace_double (A B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => 2 * (A u v + B u v)) / 2 =
    traceMetric g x A + traceMetric g x B := by
  simp only [traceMetric, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem scalarBochner : Specs.IndexGeometry.GEO12.Bochner.scalarBochner := by
  intro M g f hf x
  let X := gradient g f
  have h : VectorFieldOn M Set.univ X := raised_smooth g isOpen_univ (df_smooth hf)
  have e := contracted g h (X x)
  have t (u v : Tangent M x) :
      first g (gradient g (fun y => g.g y (X y) (X y))) x u v =
        2 * (g.g x (leviCivita g X x u) (leviCivita g X x v) +
          derivTwo g (first g X) x u (X x) v) :=
    (norm_second g h u v).trans (by rw [show derivTwo g (first g X) x u v (X x) =
        derivTwo g (first g X) x u (X x) v from third_symm g hf u v (X x)])
  change traceMetric g x (first g (gradient g (fun y => g.g y (X y) (X y))) x) / 2 =
    hessianSq g f x + g.g x (X x) (sharp g x (df (divergence g X) x)) + ricci g x (X x) (X x)
  rw [metricDual, funext (fun u => funext (t u)), trace_double]
  change hessianSq g f x + _ = hessianSq g f x + d (divergence g X) x (X x) + _
  linarith only [e]

end IndexGeometry.GEO12.Bochner
