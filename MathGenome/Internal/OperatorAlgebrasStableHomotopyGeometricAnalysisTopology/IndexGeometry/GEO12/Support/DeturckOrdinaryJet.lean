import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeturckOrdinaryJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus

noncomputable section
open Filter
open scoped Matrix Topology ContDiff
namespace IndexGeometry.GEO12.Deturck.OrdinaryJet
open Geometry TensorCalculus Transport.Native
variable {M : Manifold}

def chartGram (g : RiemannianMetric M) (c x : M) :=
  Matrix.of (fun i j => component g c i j x)

theorem chart_positive (g : RiemannianMetric M) (c x : M)
    (hx : x ∈ (Sobolev.chart c).source) : (chartGram g c x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, chartGram, Matrix.of_apply,
      component, g.symm x (coordField c j x) (coordField c i x)]
  intro v hv
  have hn : ∑ i, v i • coordField c i x ≠ 0 := by
    intro hz
    apply hv
    funext i
    have ht := congrArg (TensorCalculus.coframe c i x) hz
    simpa [map_sum, TensorCalculus.coframe_basis hx] using ht
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, chartGram, component, Matrix.of_apply,
    Finset.mul_sum, g.symm, mul_comm, mul_left_comm, mul_assoc] using g.positive x _ hn

def conn (g : RiemannianMetric M) (c : M) (i j : Ix M) :=
  nabla g (coordField c i) (coordField c j)
section
variable (g : RiemannianMetric M) (c x : M) (hx : x ∈ (Sobolev.chart c).source)
include hx
theorem chart_dual (u : Tangent M x) (i : Ix M) :
    TensorCalculus.coframe c i x u =
    ∑ j, (chartGram g c x)⁻¹ i j * g.g x u (coordField c j x) := by
  let v := fun j => TensorCalculus.coframe c j x u
  have he : (chartGram g c x).mulVec v = fun j => g.g x u (coordField c j x) := by
    funext j
    rw [g.symm x u]
    conv_rhs => rw [← TensorCalculus.coframe_span hx u]
    simp only [Matrix.mulVec, dotProduct, v, chartGram, Matrix.of_apply, component,
      map_sum, map_smul, smul_eq_mul, mul_comm]
  have hu := chart_positive g c x hx
  have ht := Matrix.mulVec_mulVec v (chartGram g c x)⁻¹ (chartGram g c x)
  rw [he, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu.det_pos.ne'),
    Matrix.one_mulVec] at ht
  exact congrFun ht.symm i

end
section
variable (g : RiemannianMetric M) (c x : M)
def inv (a b : Ix M) (y : M) := (chartGram g c y)⁻¹ a b
variable (hx : x ∈ (Sobolev.chart c).source)
include hx
theorem inverse_system (b : Ix M) :
    chartGram g c x *ᵥ (fun a => inv g c a b x) =
      fun i => (1 : Matrix (Ix M) (Ix M) ℝ) i b := by
  funext i
  exact congrArg (fun A : Matrix (Ix M) (Ix M) ℝ => A i b)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (chart_positive g c x hx).det_pos.ne'))

theorem comp_smooth (i j : Ix M) : SmoothScalar x (component g c i j) :=
  (g.smooth _ (isOpen_extChartAt_source c) _ _ (extend_smooth c (basis c i))
    (extend_smooth c (basis c j))).contMDiffAt ((isOpen_extChartAt_source c).mem_nhds hx)

theorem inv_diff (a b : Ix M) : DiffScalar x (inv g c a b) := by
  have ht := smooth_solution (chartGram g c)
    (fun _ i => (1 : Matrix (Ix M) (Ix M) ℝ) i b) (fun y i => inv g c i b y)
    (comp_smooth g c x hx) (fun _ => contMDiffAt_const)
    (chart_positive g c x hx).det_pos.ne'
    (eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hx)
      (fun y hy => inverse_system g c y hy b)) a
  exact ht.mdifferentiableAt (by simp)

theorem inv_derivative (i b j : Ix M) :
    ∑ a, (component g c i a x * partialC c j (inv g c a b) x +
      inv g c a b x * partialC c j (component g c i a) x) = 0 := by
  have hd (a) : DiffScalar x (component g c i a) :=
    (comp_smooth g c x hx i a).mdifferentiableAt (by simp)
  have he : (fun y => ∑ a, component g c i a y * inv g c a b y) =ᶠ[𝓝 x]
      (fun _ => (1 : Matrix (Ix M) (Ix M) ℝ) i b) := by
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx] with y hy
    exact congrFun (inverse_system g c y hy b) i
  have ht := d_congr he (coordField c j x)
  rw [d_sum Finset.univ (fun a y => component g c i a y * inv g c a b y)
    (fun a => (hd a).mul (inv_diff g c x hx a b))] at ht
  simp only [d_mul (hd _) (inv_diff g c x hx _ b)] at ht
  refine ht.trans ?_
  unfold d
  rw [mfderiv_const]
  rfl

theorem solve_derivative (i a b : Ix M) :
    partialC c i (inv g c a b) x =
    ∑ k, (chartGram g c x)⁻¹ a k *
      (-(∑ l, inv g c l b x * partialC c i (component g c k l) x)) := by
  let v := fun l => partialC c i (inv g c l b) x
  have he : chartGram g c x *ᵥ v = fun k =>
      -(∑ l, inv g c l b x * partialC c i (component g c k l) x) := by
    funext k
    have ht := inv_derivative g c x hx k b i
    rw [Finset.sum_add_distrib] at ht
    exact eq_neg_of_add_eq_zero_left ht
  have ht := Matrix.mulVec_mulVec v (chartGram g c x)⁻¹ (chartGram g c x)
  rw [he, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (chart_positive g c x hx).det_pos.ne'), Matrix.one_mulVec] at ht
  exact congrFun ht.symm a
end

def A (z : Data M) := (Matrix.of z.1)⁻¹
def lower (z : Data M) (a b k : Ix M) :=
  (z.2.1 a b k + z.2.1 b k a - z.2.1 k a b) / 2
def upper (z : Data M) (a b k : Ix M) :=
  ∑ l, A z k l * lower z a b l
def pair (z : Data M) (i j a b : Ix M) :=
  ∑ k, upper z i j k * lower z a b k
def inverseD (z : Data M) (i a b : Ix M) :=
  ∑ k, A z a k * (-(∑ l, A z l b * z.2.1 i k l))
def slot (z : Data M) (a b k : Ix M) :=
  lower z a b k - z.2.2.1 a b k
def traceSlot (z : Data M) (k : Ix M) :=
  ∑ a, ∑ b, A z a b * slot z a b k
def U (z : Data M) (i j : Ix M) :=
  (∑ a, ∑ b, (slot z a b j * inverseD z i a b - A z a b * z.2.2.2 i a b j)) -
    ∑ k, upper z i j k * traceSlot z k
def residual (z : Data M) (i j : Ix M) :=
  2 * (∑ a, ∑ b, A z a b * (pair z i j a b - pair z a j i b)) +
    U z i j + U z j i

def positive (M : Manifold) : Set (Data M) := {z | (Matrix.of z.1).PosDef}
theorem smooth_A (i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => A z i j) (positive M) := by
  let A := fun z : Data M => Matrix.of z.1
  have ha (i j) : ContDiffOn ℝ ∞ (fun z => A z i j) (positive M) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp
      (show ContDiffOn ℝ ∞ (fun z : Data M => z.1) (positive M) from
        contDiff_fst.contDiffOn) i) j
  have det (B : Data M → Matrix (Ix M) (Ix M) ℝ)
      (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) (positive M)) :
      ContDiffOn ℝ ∞ (fun z => (B z).det) (positive M) := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h (σ i) i)
  let u := fun k => (1 : Matrix (Ix M) (Ix M) ℝ) k j
  have hc : ContDiffOn ℝ ∞ (fun z => ((A z).updateCol i u).det) (positive M) := by
    apply det
    intro k l
    by_cases h : l = i
    · subst l
      simp only [Matrix.updateCol_self]
      exact contDiffOn_const
    · simp only [Matrix.updateCol_ne h]
      exact ha _ _
  have hn (z : Data M) (hz : z ∈ positive M) : (A z).det ≠ 0 := hz.det_pos.ne'
  apply (((det A ha).inv hn).mul hc).congr
  intro z hz
  let v := fun k => (A z)⁻¹ k j
  have he : A z *ᵥ v = u := by
    funext k
    exact congrArg (fun B : Matrix (Ix M) (Ix M) ℝ => B k j)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn z hz)))
  change v i = (A z).det⁻¹ * ((A z).updateCol i u).det
  rw [← Matrix.cramer_apply, ← he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hn z hz)]

theorem smooth_residual (i j : Ix M) :
    ContDiffOn ℝ ∞ (fun z => residual z i j) (positive M) := by
  have d (a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => z.2.1 a b k) (positive M) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
      (show ContDiffOn ℝ ∞ (fun z : Data M => z.2.1) (positive M) from
        (contDiff_fst.comp contDiff_snd).contDiffOn) a) b) k
  have bg (a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => z.2.2.1 a b k) (positive M) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
      (show ContDiffOn ℝ ∞ (fun z : Data M => z.2.2.1) (positive M) from
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn) a) b) k
  have db (l a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => z.2.2.2 l a b k) (positive M) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
      (show ContDiffOn ℝ ∞ (fun z : Data M => z.2.2.2) (positive M) from
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn) l) a) b) k
  have lo (a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => lower z a b k) (positive M) :=
    (((d a b k).add (d b k a)).sub (d k a b)).div_const 2
  have up (a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => upper z a b k) (positive M) :=
    ContDiffOn.sum fun l _ => (smooth_A k l).mul (lo a b l)
  have pr (r s a b : Ix M) : ContDiffOn ℝ ∞ (fun z => pair z r s a b) (positive M) :=
    ContDiffOn.sum fun k _ => (up r s k).mul (lo a b k)
  have di (l a b : Ix M) : ContDiffOn ℝ ∞ (fun z => inverseD z l a b) (positive M) :=
    ContDiffOn.sum fun k _ => (smooth_A a k).mul
      (ContDiffOn.sum fun r _ => (smooth_A r b).mul (d l k r)).neg
  have sl (a b k : Ix M) : ContDiffOn ℝ ∞ (fun z => slot z a b k) (positive M) :=
    (lo a b k).sub (bg a b k)
  have tr (k : Ix M) : ContDiffOn ℝ ∞ (fun z => traceSlot z k) (positive M) :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (smooth_A a b).mul (sl a b k)
  have u (r s : Ix M) : ContDiffOn ℝ ∞ (fun z => U z r s) (positive M) :=
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((sl a b s).mul (di r a b)).sub ((smooth_A a b).mul (db r a b s))).sub
      (ContDiffOn.sum fun k _ => (up r s k).mul (tr k))
  exact ((contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (smooth_A a b).mul ((pr i j a b).sub (pr a j i b)))).add (u i j)).add (u j i)

section
variable (g h : RiemannianMetric M) (c x : M)

def actual : Data M :=
  ((fun a b => component g c a b x),
   (fun a b k => partialC c a (component g c b k) x),
   (fun a b k => g.g x (coordField c k x) (conn h c a b x)),
   fun i a b k => partialC c i (fun y => g.g y (coordField c k y) (conn h c a b y)) x)

variable (hx : x ∈ (Sobolev.chart c).source)
include hx

theorem lower_actual (a b k : Ix M) :
    lower (actual g h c x) a b k = g.g x (coordField c k x) (conn g c a b x) := by
  have hc (r : Ix M) : DiffField x (coordField c r) :=
    diff_of_smooth (isOpen_extChartAt_source c) hx (extend_smooth c (basis c r))
  rw [conn, koszul_field g (hc a) (hc b) (hc k)]
  simp only [expression, coordField, bracket_extend c _ _ x hx, map_zero,
    sub_zero, add_zero]
  rfl

theorem upper_actual (a b k : Ix M) :
    upper (actual g h c x) a b k = coframe c k x (conn g c a b x) := by
  rw [upper, chart_dual g c x hx]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lower_actual g h c x hx, g.symm x (coordField c l x)]
  rfl

theorem pair_actual (i j a b : Ix M) :
    pair (actual g h c x) i j a b = g.g x (conn g c i j x) (conn g c a b x) := by
  conv_rhs => lhs; rw [← coframe_span hx (conn g c i j x)]
  simp only [pair, upper_actual g h c x hx, lower_actual g h c x hx,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem inverseD_actual (i a b : Ix M) :
    inverseD (actual g h c x) i a b = partialC c i (inv g c a b) x :=
  (solve_derivative g c x hx i a b).symm
end

theorem represent : representation := by
  intro M _
  refine ⟨residual, smooth_residual, ?_⟩
  intro g h c x hx i j
  dsimp only
  conv_lhs => change residual (actual g h c x) i j
  simp only [residual, U, traceSlot, slot, pair_actual g h c x hx,
    upper_actual g h c x hx, lower_actual g h c x hx, inverseD_actual g h c x hx]
  rfl

end IndexGeometry.GEO12.Deturck.OrdinaryJet
