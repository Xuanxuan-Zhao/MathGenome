import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureTruncation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Metric Filter Set Manifold
open scoped InnerProductSpace Topology ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry C601 CurvatureRegularityD0202
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

open CurvatureEstimate
open private curvatureAt_congr from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureMagnitude

namespace Truncate
variable {M : IndexGeometry.GEO12.Manifold} {U : Set M} {x : M}
    {A : Form M n 1} {b : M → ℝ}

lemma curvature (o : IsOpen U) (s : SmoothOnForm U A) : Curvature U A (C601.F o s) := by
  refine ⟨Fs o s,fun y hy v => ?_⟩
  rw [Fe o s hy, C601.curv]

/-- The Leibniz rule for the curvature of a scalar multiple of a connection form. -/
lemma product (o : IsOpen U) (s : SmoothOnForm U A) (hx : x ∈ U)
    (hb : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ b x) (u v : Tangent M x) :
    curvatureAt (b • A) x u v =
      b x • curvatureAt A x u v +
      (b x ^ 2 - b x) • (part A x u * part A x v - part A x v * part A x u) +
      (Geometry.d b x u • part A x v - Geometry.d b x v • part A x u) := by
  have de (w t : Tangent M x) :
      dir (extend x w) (ev (b • A) (extend x t)) x =
        b x • dir (extend x w) (ev A (extend x t)) x +
        Geometry.d b x w • part A x t := by
    change dir _ (b • ev A (extend x t)) x = _
    rw [dir_smul (hb.mdifferentiableAt (by simp)) (evD o s hx (extDF _)),ext_self]
    simp only [ev,ext_self]
    rfl
  rw [C601.curv,C601.curv,Rext,Rext,de,de]
  have be (w : Tangent M x) : ev (b • A) (extend x w) x = b x • part A x w := by
    unfold ev; rw [ext_self]; rfl
  simp only [be,show ∀ w : Tangent M x, ev A (extend x w) x = part A x w by simp [ev],
    smul_mul_assoc,mul_smul_comm,smul_smul]
  module

def bump : ContDiffBump (0 : V) := ⟨1/2,1,by norm_num,by norm_num⟩
def profile (z : V) : ℝ := 1 - bump z
lemma smooth_profile : ContDiff ℝ ∞ profile := contDiff_const.sub bump.contDiff
def dil (r : ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ V
def cut (p : Patch) (r : ℝ) : p.M → ℝ := (profile ∘ dil r) ∘ p.e.symm

lemma cut_smooth {x : p.M} (hx : x ∈ p.e.target) (r : ℝ) :
    ContMDiffAt p.M.model 𝓘(ℝ,ℝ) ∞ (cut p r) x :=
  ((smooth_profile.comp (dil r).contDiff).contMDiff _).comp x
    (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hx))

variable {z : V} {r : ℝ}
lemma dil_norm (hr : 0 < r) (z : V) : ‖dil r z‖ = ‖z‖ / r := by
  change ‖r⁻¹ • z‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

lemma cut_zero (hz : z ∈ p.e.source) (hr : 0 < r) (h : ‖z‖ ≤ r/2) :
    cut p r (p.e z) = 0 := by
  have m : dil r z ∈ closedBall 0 bump.rIn := by
    rw [mem_closedBall_zero_iff,dil_norm hr,div_le_iff₀ hr]
    change _ ≤ 1/2 * r
    linarith
  simp [cut,p.e.left_inv hz,profile,bump.one_of_mem_closedBall m]

lemma cut_one (hz : z ∈ p.e.source) (hr : 0 < r) (h : r ≤ ‖z‖) :
    cut p r (p.e z) = 1 := by
  have m : bump.rOut ≤ dist (dil r z) 0 := by
    rw [dist_zero_right,dil_norm hr]
    exact (one_le_div hr).mpr h
  simp [cut,p.e.left_inv hz,profile,bump.zero_of_le_dist m]

lemma cut_bound (p : Patch) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → ∀ z ∈ p.e.source, ‖z‖ ≤ r → ∀ v : V,
    r * |Geometry.d (cut p r) (p.e z) (p.push z v)| ≤ D * ‖v‖ := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn
    (smooth_profile.continuous_fderiv (by simp)).continuousOn
  refine ⟨max D 0,le_max_right ..,?_⟩
  intro r hr z hz up v
  have eq : cut p r ∘ p.e =ᶠ[𝓝 z] profile ∘ dil r := by
    filter_upwards [p.e.open_source.mem_nhds hz] with y hy
    simp [cut,p.e.left_inv hy]
  have h := mfderiv_comp_apply z
    ((cut_smooth (p.e.map_source hz) r).mdifferentiableAt (by simp))
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv,eq.fderiv_eq,
    fderiv_comp z (smooth_profile.differentiable (by simp) _) (dil r).differentiableAt,
    (dil r).fderiv,ContinuousLinearMap.comp_apply] at h
  have m : dil r z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,dil_norm hr,div_le_one hr]; exact up
  change fderiv ℝ profile (dil r z) (dil r v) = Geometry.d (cut p r) (p.e z) (p.push z v) at h
  rw [← h]
  rw [← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((fderiv ℝ profile (dil r z)).le_of_opNorm_le
    ((hD _ m).trans (le_max_left D 0)) (dil r v)) hr.le).trans
  rw [dil_norm hr]
  exact le_of_eq (by field_simp)


def pairOp (G : StructureGroup n) : Mat n →L[ℝ] Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (show Mat n →ₗ[ℝ] Mat n →L[ℝ] ℝ from {
    toFun := fun a => (G.inner a).toContinuousLinearMap
    map_add' := by intro a b; ext y; simp
    map_smul' := by intro c a; ext y; simp })

def pack (n : ℕ) : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

lemma coeff_bound (L : V →ₗ[ℝ] Mat n) {η K : ℝ} (hη : 0 ≤ η)
    (h : ∀ k, ∀ i j, ‖L (unitVec k) i j‖ ≤ η) (v : V) (hv : ‖v‖ ≤ K) :
    ‖L v‖ ≤ 4 * (K * (‖pack n‖ * η)) := by
  have hk (k) : ‖L (unitVec k)‖ ≤ ‖pack n‖ * η := by
    apply ((pack n).le_opNorm (fun i j => L (unitVec k) i j)).trans
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hη).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hη).mpr (h k i)) (norm_nonneg _)
  conv_lhs => rw [← unitVec.sum_repr v,map_sum]
  apply (norm_sum_le _ _).trans
  have hc (i : Fin 4) : ‖unitVec.repr v i‖ ≤ K := by
    rw [unitVec, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change ‖⟪unitVec i,v⟫_ℝ‖ ≤ K
    apply (norm_inner_le_norm _ _).trans
    rw [show ‖unitVec i‖ = 1 from (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 i,one_mul]
    exact hv
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      ‖L (unitVec.repr v i • unitVec i)‖ ≤ K * (‖pack n‖ * η) by
    rw [map_smul,norm_smul]
    exact mul_le_mul (hc i) (hk i) (norm_nonneg _) ((norm_nonneg v).trans hv))).trans
  simp

def error (T C B : ℝ) := T + (B*B + B*B) + (C*B + C*B)

lemma scaled_bound {t a b T C B : ℝ} {X Y Z : Mat n}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : |a| ≤ C) (hb : |b| ≤ C)
    (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) (hz : ‖Z‖ ≤ T) :
    ‖t • Z + (t^2-t) • (X*Y-Y*X) + (a • Y - b • X)‖ ≤ error T C B := by
  have hB := (norm_nonneg _).trans hx
  have hC := (abs_nonneg _).trans ha
  have one (s : ℝ) (hs : |s| ≤ 1) (U : Mat n) : ‖s • U‖ ≤ ‖U‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((one _ (by rw [abs_of_nonneg ht.1]; exact ht.2) _).trans hz)
      ((one _ (abs_le.mpr ⟨by nlinarith [ht.2],by nlinarith [ht.1,ht.2]⟩) _).trans
        ((norm_sub_le _ _).trans (add_le_add ?_ ?_))))) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hB)
  · exact (norm_mul_le _ _).trans (mul_le_mul hy hx (norm_nonneg _) hB)
  · rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul ha hy (norm_nonneg _) hC
  · rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul hb hx (norm_nonneg _) hC

lemma rescale (r t a b : ℝ) (X Y Z : Mat n) :
    r^2 • (t • Z + (t^2-t) • (X*Y-Y*X) + (a • Y - b • X)) =
    t • (r^2 • Z) + (t^2-t) • ((r • X)*(r • Y)-(r • Y)*(r • X)) +
      ((r*a) • (r • Y) - (r*b) • (r • X)) := by
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  module

lemma push_bij (hz : z ∈ p.e.source) : Function.Bijective (p.push z) := by
  have h : p.e.MDifferentiable 𝓘(ℝ,V) p.M.model :=
    ⟨p.smooth.mdifferentiableOn (by simp),p.invSmooth.mdifferentiableOn (by simp)⟩
  exact h.mfderiv_bijective hz

lemma density_cont (hz : z ∈ p.e.source) : ContinuousAt p.density z := by
  have diag (v : V) : ContinuousAt (fun y => p.metric y v v) z :=
    (metric_diag_continuous hz v).comp (f := fun y => (y,v)) (by fun_prop)
  have coeff (u v : V) : ContinuousAt (fun y => p.metric y u v) z := by
    have eq : (fun y => p.metric y u v) =
        fun y => (p.metric y (u+v) (u+v) - p.metric y u u - p.metric y v v)/2 := by
      funext y
      simp only [Patch.metric,map_add,LinearMap.add_apply]
      rw [p.g.symm _ (p.push y v) (p.push y u)]
      ring
    rw [eq]
    exact (((diag _).sub (diag _)).sub (diag _)).div_const _
  let f : V → Matrix (Fin 4) (Fin 4) ℝ :=
    fun y => Matrix.of fun i j => p.metric y (unitVec i) (unitVec j)
  have hf : ContinuousAt f z := continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => coeff _ _
  exact ((continuous_id.matrix_det.continuousAt).comp hf).sqrt

/-- The smallest metric value on the Euclidean unit sphere stays positive
on the compact half-ball. This controls the coordinate lifts of unit vectors. -/
lemma inverse_bound (p : Patch) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall (0:V) (p.R/2), ∀ v : V,
      p.metric z v v = 1 → ‖v‖ ≤ K := by
  let S := closedBall (0:V) (p.R/2) ×ˢ sphere (0:V) 1
  have comp : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have src {x : V} (hx : x ∈ closedBall (0:V) (p.R/2)) : x ∈ p.e.source := by
    rw [p.src]; exact closedBall_subset_ball (half_lt_self p.pos) hx
  have ne : S.Nonempty := by
    refine ⟨(0,unitVec 0),mem_closedBall_self (half_pos p.pos).le,?_⟩
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 _
  have c : ContinuousOn (fun q : V × V => p.metric q.1 q.2 q.2) S :=
    fun q h => (metric_diag_continuous (src h.1) _).continuousWithinAt
  obtain ⟨⟨y,w⟩,⟨hy,hw⟩,m⟩ := comp.exists_isMinOn ne c
  have pos : 0 < p.metric y w w := by
    apply p.g.positive
    apply (map_ne_zero_iff _ (push_bij (src hy)).1).mpr
    rw [mem_sphere_zero_iff_norm] at hw
    exact norm_pos_iff.mp (hw.symm ▸ one_pos)
  refine ⟨Real.sqrt (p.metric y w w)⁻¹,Real.sqrt_nonneg _,?_⟩
  intro z hz v hv
  by_cases h : v = 0
  · simp [h]
  have nh := norm_ne_zero_iff.mpr h
  have H : (z,‖v‖⁻¹ • v) ∈ S := by
    refine ⟨hz,?_⟩
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ nh]
  have l : p.metric y w w ≤ p.metric z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := m H
  unfold Patch.metric at hv
  simp only [Patch.metric,map_smul,LinearMap.smul_apply,smul_eq_mul,hv,mul_one] at l
  rw [← mul_inv] at l
  have b := one_div_le_one_div_of_le pos l
  simp only [one_div,inv_inv] at b
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact b)


lemma frame_estimate {g : RiemannianMetric M} {H : Form M n 2}
    (o : IsOpen U) (s : SmoothOnForm U A) (lie : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie)
    (h : Curvature U A H) (hx : x ∈ U) {e : IndexGeometry.GEO12.Frame M x}
    (he : orthonormal g x e) {B : ℝ}
    (hb : ∀ i j, ‖r^2 • H x ![e i,e j]‖ ≤ B) :
    r^4 * size g H G x ^ 2 ≤ (M.dim:ℝ) * ((M.dim:ℝ) * (‖pairOp G‖ * B * B)) / 2 := by
  rw [size,Real.sq_sqrt (formPair_nonneg g G o s lie h hx),formPair_frame g G he h.1 h.1 hx,
    ← mul_div_assoc,Finset.mul_sum]
  have bd (i j) : r^4 * G.inner (H x ![e i,e j]) (H x ![e i,e j]) ≤ ‖pairOp G‖ * B * B := by
    let Y := H x ![e i,e j]
    have eq : r^4 * G.inner Y Y = pairOp G (r^2 • Y) (r^2 • Y) := by
      change _ = G.inner _ _
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring
    apply eq.le.trans
    apply (le_abs_self _).trans
    apply ((pairOp G).le_opNorm₂ (r^2 • Y) (r^2 • Y)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i j) (norm_nonneg (pairOp G))) (hb i j)
      (norm_nonneg _) (mul_nonneg (norm_nonneg (pairOp G)) ((norm_nonneg _).trans (hb i j)))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bd i j).trans
  simp

lemma original_component {g : RiemannianMetric M} {H : Form M n 2}
    (o : IsOpen U) (s : SmoothOnForm U A) (lie : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie)
    (h : Curvature U A H) (hx : x ∈ U) {e : IndexGeometry.GEO12.Frame M x}
    (he : orthonormal g x e) {L η : ℝ} (hl : 0 ≤ L)
    (l : ∀ a ∈ G.lie, ‖a‖ ≤ L * len G a)
    (hs : r^2 * size g H G x ≤ η) (i j) :
    ‖r^2 • H x ![e i,e j]‖ ≤ L * (2 * η) := by
  have hf : 0 ≤ size g H G x := Real.sqrt_nonneg _
  have b : len G (H x ![e i,e j]) ≤ 2 * size g H G x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(curvature_component g G he o s lie h hx i j).trans (by nlinarith)⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
  apply (mul_le_mul_of_nonneg_left ((l _ (curvature_mem G o s lie h hx _ _)).trans
    (mul_le_mul_of_nonneg_left b hl)) (sq_nonneg r)).trans
  rw [show r^2 * (L * (2 * size g H G x)) = L * (2 * (r^2 * size g H G x)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) hl

lemma small_component {A : Form p.M n 1} {D K η : ℝ}
    (hz : z ∈ p.e.source) (hr : 0 < r) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (inv : ∀ v, p.metric z v v = 1 → ‖v‖ ≤ K)
    (dc : ∀ v, r * |Geometry.d (cut p r) (p.e z) (p.push z v)| ≤ D * ‖v‖)
    (ha : ∀ k i j, r * ‖part A (p.e z) (p.push z (unitVec k)) i j‖ ≤ η)
    {u : Tangent p.M (p.e z)} (hu : p.g.g _ u u = 1) :
    |r * Geometry.d (cut p r) (p.e z) u| ≤ D * K ∧
    ‖r • part A (p.e z) u‖ ≤ 4 * (K * (‖pack n‖ * η)) := by
  obtain ⟨v,rfl⟩ := (push_bij hz).2 u
  have hv := inv v hu
  rw [abs_mul,abs_of_pos hr]
  refine ⟨(dc v).trans (mul_le_mul_of_nonneg_left hv hD),?_⟩
  apply coeff_bound (r • (C601.L A (p.e z)).comp (p.push z).toLinearMap) hη _ v hv
  intro k i j
  change ‖r • part A (p.e z) (p.push z (unitVec k)) i j‖ ≤ η
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact ha k i j


variable {R S : ℝ}

lemma zero_near (hz : z ∈ p.e.source) (h : ‖z‖ < r/2) (hr : 0 < r)
    (A : Form p.M n 1) : ∀ᶠ x in 𝓝 (p.e z), (cut p r • A) x = 0 := by
  have o := p.e.isOpen_image_of_subset_source (p.e.open_source.inter
    (isOpen_lt continuous_norm (continuous_const (y := r/2)))) inter_subset_left
  filter_upwards [o.mem_nhds (show p.e z ∈ _ from ⟨z,⟨hz,h⟩,rfl⟩)] with x hx
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hx
  change cut p r (p.e y) • A (p.e y) = _
  rw [cut_zero hy hr (le_of_lt hy'),zero_smul]

lemma smooth_cut {A : Form p.M n 1} (hs : 0 < S) (hp : S ≤ p.R)
    (hr : 0 < r) (s : SmoothOnForm (deleted p S) A)
    (lie : ∀ y ∈ deleted p S, ∀ v, part A y v ∈ G.lie) :
    SmoothOnForm (p.domain S) (cut p r • A) ∧
    (∀ y ∈ p.domain S, ∀ v, part (cut p r • A) y v ∈ G.lie) := by
  rw [← p.image hs hp]
  constructor
  · intro W o sub X hX i j x hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    have m := p.sub hp hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases y0 : y = 0
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [zero_near m (by simpa [y0] using half_pos hr) hr A] with a ha
      rw [ha]; rfl
    have mem : p.e y ∈ deleted p S := ⟨y,⟨hy,y0⟩,rfl⟩
    have v : ∀ᶠ a in 𝓝 (p.e y), VF a (X 0) := by
      filter_upwards [o.mem_nhds hx] with a ha
      exact (hX 0).contMDiffAt (o.mem_nhds ha)
    have se := evS (deleted_open hp) s mem v
    apply ((cut_smooth (p.e.map_source m) r).smul (se i j)).congr_of_eventuallyEq
    filter_upwards with a
    rw [alt1]; rfl
  · rintro _ ⟨y,hy,rfl⟩ v
    by_cases y0 : y = 0
    · rw [part,(zero_near (p.sub hp hy) (by simpa [y0] using half_pos hr) hr A).self_of_nhds]
      exact G.lie.zero_mem
    exact G.lie.smul_mem (cut p r (p.e y)) (lie _ ⟨y,⟨hy,y0⟩,rfl⟩ v)

lemma zero_size {g : RiemannianMetric M} {H : Form M n 2}
    (h : Curvature U A H) (hx : x ∈ U) (h0 : ∀ᶠ y in 𝓝 x, A y = 0) :
    size g H G x = 0 := by
  have e (X : TangentField M) : ev A X =ᶠ[𝓝 x] fun _ => (0 : Mat n) := by
    filter_upwards [h0] with y hy
    rw [ev,part,hy]; rfl
  have dz (X Y : TangentField M) : dir X (ev A Y) x = 0 := by
    rw [dir_congr (e Y)]
    ext i j
    exact DFunLike.congr_fun (mvfderiv_const (I := M.model) (x := x) ((0 : Mat n) i j)) (X x)
  have zH (v) : H x v = 0 := by
    rw [h.2 x hx,C601.curv,Rext,dz,dz,(e _).self_of_nhds,(e _).self_of_nhds]
    simp
  simp [size,formPair,zH]

lemma exterior_cut {A : Form p.M n 1} {d : Data p G} (hp : S ≤ p.R)
    (hr : 0 < r) (hrs : R ≤ S) (he : d.exterior A S 0) :
    d.exterior (cut p r • A) R r := by
  obtain ⟨u,s,h,c⟩ := he
  have sub : p.e '' {y : V | r < ‖y‖ ∧ ‖y‖ < R} ⊆ p.e '' {y : V | 0 < ‖y‖ ∧ ‖y‖ < S} :=
    image_mono fun _ hy => ⟨hr.trans hy.1,hy.2.trans_le hrs⟩
  refine ⟨u,fun i j k => (s i j k).mono (inter_subset_inter_right _ sub),?_,
    fun i j x hx => c i j x ⟨hx.1,sub hx.2⟩⟩
  rintro i x ⟨hi,hx⟩
  obtain ⟨m,t⟩ := h i x ⟨hi,sub hx⟩
  refine ⟨m,fun v => ?_⟩
  obtain ⟨y,⟨lo,up⟩,rfl⟩ := hx
  change cut p r (p.e y) • part A (p.e y) v = _
  rw [cut_one (p.sub (hrs.trans hp) (mem_ball_zero_iff.mpr up)) hr lo.le,one_smul,t]

lemma mag {A : Form p.M n 1} {H : Form p.M n 2} {d : Data p G}
    (hp : S ≤ p.R) (he : d.exterior A S 0) (s : SmoothOnForm (deleted p S) A)
    (hc : Curvature (deleted p S) A H) {x : p.M} (hx : x ∈ deleted p S) :
    size p.g H G x = d.magnitude x := by
  unfold exterior at he
  dsimp only at he
  rw [← deleted_eq] at he
  obtain ⟨u,su,h,_⟩ := he
  obtain ⟨i,hi⟩ := mem_iUnion.mp (d.deleted_cover hp hx)
  have sa : SmoothOnForm (d.U i ∩ deleted p S) A :=
    fun V o sub => s V o (sub.trans inter_subset_right)
  have c : Curvature (d.U i ∩ deleted p S) A H :=
    ⟨fun V o sub => hc.1 V o (sub.trans inter_subset_right),fun y hy => hc.2 y hy.2⟩
  exact d.magnitude_transform i ((d.opened i).inter (deleted_open hp)) inter_subset_left
    sa c (su i) (fun y hy => (h i y hy).1) (fun y hy => (h i y hy).2) x ⟨hi,hx⟩


/-- Polynomial upper bound for the rescaled energy density when both
the rescaled original curvature and the rescaled frame coefficients are at most η. -/
def majorant (p : Patch) (G : StructureGroup n) (P K D L η : ℝ) :=
  let B := error (L * (2 * η)) (D * K) (4 * (K * (‖pack n‖ * η)))
  P * ((p.M.dim:ℝ) * ((p.M.dim:ℝ) * (‖pairOp G‖ * B * B)) / 2)

lemma choose_eta (p : Patch) (G : StructureGroup n) (P K D L : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ majorant p G P K D L η ≤ δ := by
  let f := majorant p G P K D L
  have c : Continuous f := by unfold f majorant error; fun_prop
  have h : f 0 < δ := by simpa [f,majorant,error] using hδ
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ f t ≤ δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (c.continuousAt (x := 0) (gt_mem_nhds h))] with t ht ht' using ⟨ht,le_of_lt ht'⟩
  exact ev.exists

lemma on_shell {A : Form p.M n 1} {H : Form p.M n 2} {d : Data p G}
    {P K D L η : ℝ} (hr : 0 < r) (rs : r < S) (hp : S ≤ p.R)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (hl : 0 ≤ L)
    (l : ∀ a ∈ G.lie, ‖a‖ ≤ L * len G a)
    (lo : r/2 ≤ ‖z‖) (up : ‖z‖ ≤ r)
    (dens : p.density z ≤ P)
    (inv : ∀ v, p.metric z v v = 1 → ‖v‖ ≤ K)
    (dc : ∀ v, r * |Geometry.d (cut p r) (p.e z) (p.push z v)| ≤ D * ‖v‖)
    (s : SmoothOnForm (deleted p S) A)
    (lie : ∀ y ∈ deleted p S, ∀ v, part A y v ∈ G.lie)
    (he : d.exterior A S 0)
    (ha : ∀ k i j, r * ‖part A (p.e z) (p.push z (unitVec k)) i j‖ ≤ η)
    (dec : r^2 * d.magnitude (p.e z) ≤ η)
    (o : IsOpen (p.domain S)) (sb : SmoothOnForm (p.domain S) (cut p r • A))
    (lb : ∀ y ∈ p.domain S, ∀ v, part (cut p r • A) y v ∈ G.lie)
    (hc : Curvature (p.domain S) (cut p r • A) H) :
    r^4 * (p.density z * size p.g H G (p.e z)^2) ≤ majorant p G P K D L η := by
  have m := mem_ball_zero_iff.mpr (up.trans_lt rs)
  have hz := p.sub hp m
  have hx : p.e z ∈ p.domain S := p.image (hr.trans rs) hp ▸ mem_image_of_mem p.e m
  have hw : p.e z ∈ deleted p S := ⟨z,⟨m,norm_pos_iff.mp ((half_pos hr).trans_le lo)⟩,rfl⟩
  have ow := deleted_open hp
  have c := curvature ow s
  rw [← mag hp he s c hw] at dec
  obtain ⟨e,ee⟩ := frame_exists p.g (p.e z)
  have small (i) := small_component hz hr hη hD inv dc ha (u := e i)
    (show p.g.g _ (e i) (e i) = 1 by
      change gram p.g _ e i i = _
      rw [show gram p.g _ e = 1 from ee,Matrix.one_apply_eq])
  have ht : cut p r (p.e z) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr bump.le_one,sub_le_self _ bump.nonneg⟩
  rw [mul_left_comm]
  let B := error (L * (2 * η)) (D * K) (4 * (K * (‖pack n‖ * η)))
  apply mul_le_mul dens (frame_estimate (r := r) (B := B) o sb lb hc hx ee ?_)
    (by positivity) ((Real.sqrt_nonneg _).trans dens)
  intro i j
  have orig := original_component ow s lie c hw ee hl l dec i j
  rw [c.2 _ hw,Matrix.cons_val_zero,Matrix.cons_val_one] at orig
  rw [hc.2 _ hx,Matrix.cons_val_zero,Matrix.cons_val_one,
    product ow s hw (cut_smooth (p.e.map_source hz) r),rescale]
  exact scaled_bound ht (small i).1 (small j).1 (small i).2 (small j).2 orig


lemma away {A : Form p.M n 1} {H : Form p.M n 2} {d : Data p G}
    (hs : 0 < S) (hp : S ≤ p.R) (hr : 0 < r)
    (he : d.exterior A S 0) (s : SmoothOnForm (deleted p S) A)
    (hc : Curvature (p.domain S) (cut p r • A) H)
    (hz : z ∈ ball (0:V) S) (hn : ¬ (r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r)) :
    p.density z * size p.g H G (p.e z)^2 ≤ d.energy z := by
  have m := p.sub hp hz
  have hx : p.e z ∈ p.domain S := p.image hs hp ▸ mem_image_of_mem p.e hz
  unfold energy
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  by_cases lo : ‖z‖ < r/2
  · rw [zero_size hc hx (zero_near m lo hr A),zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have up := lt_of_not_ge fun h => hn ⟨le_of_not_gt lo,h⟩
  have hw : p.e z ∈ deleted p S := ⟨z,⟨hz,norm_pos_iff.mp (hr.trans up)⟩,rfl⟩
  have germ : ∀ᶠ y in 𝓝 (p.e z), ∀ v, part (cut p r • A) y v = part A y v := by
    have o := p.e.isOpen_image_of_subset_source (p.e.open_source.inter
      (isOpen_lt (continuous_const (y := r)) continuous_norm)) inter_subset_left
    filter_upwards [o.mem_nhds (show p.e z ∈ _ from ⟨z,⟨m,up⟩,rfl⟩)] with y hy
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hy
    intro v
    change cut p r (p.e w) • part A (p.e w) v = _
    rw [cut_one hw hr (le_of_lt hw'),one_smul]
  have c := curvature (deleted_open hp) s
  have eq : H (p.e z) = C601.F (deleted_open hp) s (p.e z) := by
    ext v : 1
    rw [hc.2 _ hx,c.2 _ hw,curvatureAt_congr germ]
  rw [← mag hp he s c hw]
  simp only [size,formPair,eq,le_refl]

lemma integrable {H : Form p.M n 2} (hs : 0 < S) (hp : S ≤ p.R) (hrs : R < S)
    (o : IsOpen (p.domain S)) (h : SmoothOnForm (p.domain S) H) (G : StructureGroup n) :
    IntegrableOn (fun z => p.density z * size p.g H G (p.e z)^2) (ball 0 R) := by
  have sub : closedBall (0:V) R ⊆ ball 0 S := closedBall_subset_ball hrs
  have m := sub.trans (p.sub hp)
  have maps : MapsTo p.e (closedBall 0 R) (p.domain S) := by
    rw [← p.image hs hp]
    exact fun z hz => mem_image_of_mem p.e (sub hz)
  have c : ContinuousOn p.density (closedBall 0 R) :=
    fun z hz => (density_cont (m hz)).continuousWithinAt
  have cs := (size_continuous p.g G o h).comp (p.e.continuousOn.mono m) maps
  exact ((c.mul (cs.pow 2)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

end Truncate

open Truncate CurvatureEstimate

/-- Truncate in a small frame on the deleted ball of radius 2R. The resulting
connection is smooth across the origin and has uniformly small rescaled
curvature density on the closed transition shell. -/
theorem truncation (d : Data p G) (_hi : IntegrableOn d.energy (ball 0 p.R))
    (hd : d.decay) :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, 0 < R → R < a →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ (B : Form p.M n 1) (H : Form p.M n 2),
      SmoothOnForm (p.domain R) B ∧
      (∀ x ∈ p.domain R, ∀ v, part B x v ∈ G.lie) ∧
      Curvature (p.domain R) B H ∧
      (∀ z : V, ‖z‖ ≤ r/2 → B (p.e z) = 0) ∧ d.exterior B R r ∧
      let E := fun z => p.density z * size p.g H G (p.e z) ^ 2
      IntegrableOn E (ball 0 R) ∧ (∀ z ∈ {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}, r^4 * E z ≤ δ) ∧
      (∀ z ∈ ball 0 R, z ∉ {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} → E z ≤ d.energy z) := by
  obtain ⟨a,ha,ap,frames⟩ := d.smallFrames_of_decay hd
  refine ⟨a/2,half_pos ha,?_⟩
  intro R hR haR δ hδ
  let S := 2*R
  have rs : R < S := by unfold S; linarith
  have hs := hR.trans rs
  have sa : S < a := by unfold S; linarith
  have hp := sa.le.trans ap
  have o : IsOpen (p.domain S) := by
    rw [← p.image hs hp]
    exact p.e.isOpen_image_of_subset_source isOpen_ball (p.sub hp)
  have sub : p.domain R ⊆ p.domain S := by
    rw [← p.image hs hp,← p.image hR (rs.le.trans hp)]
    exact image_mono (ball_subset_ball rs.le)
  have c : ContinuousOn p.density (closedBall 0 R) :=
    fun z hz => (density_cont (p.sub hp (closedBall_subset_ball rs hz))).continuousWithinAt
  obtain ⟨P,hP⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn c
  obtain ⟨K,_,inv⟩ := inverse_bound p
  obtain ⟨D,hD,dc⟩ := cut_bound p
  obtain ⟨L,hl,l⟩ := lie_matrix_bound G
  obtain ⟨η,hη,small⟩ := choose_eta p G P K D L hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
    frames S hs sa η hη,hd η hη] with r hr hrr hf dec
  change 0 < r at hr
  change r < R at hrr
  obtain ⟨A,s,lie,he,ha⟩ := hf
  obtain ⟨sb,lb⟩ := smooth_cut hs hp hr s lie
  have hc := curvature o sb
  refine ⟨cut p r • A,C601.F o sb,fun W w t => sb W w (t.trans sub),
    fun x hx => lb x (sub hx),⟨fun W w t => hc.1 W w (t.trans sub),
    fun x hx => hc.2 x (sub hx)⟩,?_,exterior_cut hp hr rs.le he,
    Truncate.integrable hs hp rs o hc.1 G,?_,?_⟩
  · intro z hz
    have m := p.sub hp (mem_ball_zero_iff.mpr (hz.trans_lt ((half_lt_self hr).trans (hrr.trans rs))))
    change cut p r (p.e z) • A (p.e z) = _
    rw [cut_zero m hr hz,zero_smul]
  · rintro z ⟨lo,up⟩
    have m := mem_ball_zero_iff.mpr (up.trans_lt hrr)
    have hz := p.sub (rs.le.trans hp) m
    have b : p.density z ≤ P := (le_abs_self _).trans (hP z (ball_subset_closedBall m))
    have k : z ∈ closedBall (0:V) (p.R/2) :=
      mem_closedBall_zero_iff.mpr (up.trans (by unfold S at hp; linarith))
    exact (on_shell hr (hrr.trans rs) hp hη.le hD hl l lo up b (inv z k) (dc r hr z hz up)
      s lie he (ha z lo up) (dec z lo (up.trans (by linarith))).le o sb lb hc).trans small
  · intro z hz hn
    exact away hs hp hr he s hc (ball_subset_ball rs.le hz) hn

end IndexGeometry.GEO12.YM.Puncture.Data

