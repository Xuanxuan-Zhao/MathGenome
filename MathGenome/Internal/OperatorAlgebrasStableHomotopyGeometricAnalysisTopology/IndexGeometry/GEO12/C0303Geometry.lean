import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Geometry
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FieldSimp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
set_option maxHeartbeats 800000
section NormalCoordinates
variable {M : Manifold} {E : SmoothBundle M ℂ}
  {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀)

theorem normal_mem {y : M} {v : X M} (hv : radius A.g y v < r₀) :
    v ∈ (N.e y).source := by
  rw [N.source]
  exact hv.trans N.lt

theorem normal_tube {y : M} {v : X M} (hv : radius A.g y v < r₀) :
    tube A N (N.e y v) y := by
  have h := normal_mem N hv
  exact ⟨(N.e y).map_source h, by rwa [(N.e y).left_inv h]⟩

theorem normal_differentiable (y : M) :
    (N.e y).MDifferentiable 𝓘(ℝ, X M) M.model :=
  ⟨(N.smooth y).mdifferentiableOn (by simp), (N.inverse y).mdifferentiableOn (by simp)⟩

def normalDifferential {y : M} {v : X M} (hv : v ∈ (N.e y).source) :
    Tangent M y ≃ₗ[ℝ] Tangent M (N.e y v) :=
  ((normal_differentiable N y).mfderiv hv).toLinearEquiv

theorem jac_density (μ : Volume A.g) {y : M} {v : X M}
    (hv : v ∈ (N.e y).source) (b : Frame M y) :
    jac A N y v b = μ.d.value (N.e y v) (b.map (normalDifferential N hv)) := by
  rw [μ.value]
  rfl

theorem jac_pos (μ : Volume A.g) {y : M} {v : X M}
    (hv : v ∈ (N.e y).source) (b : Frame M y) : 0 < jac A N y v b := by
  rw [jac_density N μ hv]
  exact μ.d.positive _ _

theorem jac_change (μ : Volume A.g) {y : M} {v : X M}
    (hv : v ∈ (N.e y).source) (b c : Frame M y) :
    jac A N y v c = |(b.toMatrix c).det| * jac A N y v b := by
  rw [jac_density N μ hv, jac_density N μ hv,
    μ.d.change _ (b.map (normalDifferential N hv)) (c.map (normalDifferential N hv))]
  congr 3
  rw [Module.Basis.toMatrix_map]
  congr 1
  ext i
  simp

theorem jac_independent (μ : Volume A.g) {y : M} {v : X M}
    (hv : v ∈ (N.e y).source) {b c : Frame M y}
    (hb : orthonormal A.g y b) (hc : orthonormal A.g y c) :
    jac A N y v c = jac A N y v b := by
  have h := μ.d.change y b c
  unfold orthonormal at hb hc
  simp [μ.value, volumeDensity, hb, hc] at h
  rw [jac_change N μ hv b c, ← h, one_mul]
end NormalCoordinates

variable {M : Manifold} {E : SmoothBundle M ℂ}
  {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀)

theorem radialOp_eq (μ : Volume A.g) (y : M) (s : Field E) (x : M)
    (h : tube A N x y) (b : Frame M y) (hb : orthonormal A.g y b) :
    radialOp A N y s x = radialFormula A N y s x h b := by
  let v := (N.e y).symm x
  have hv : (1 : ℝ) • v ∈ (N.e y).source := by
    rw [one_smul]
    exact (N.e y).map_target h.1
  have he : (fun t : ℝ => Real.log (jac A N y (t • v) (frame_exists A.g y).choose)) =ᶠ[𝓝 1]
      (fun t : ℝ => Real.log (jac A N y (t • v) b)) := by
    filter_upwards [(continuous_id.smul (continuous_const (y := v))).continuousAt
      ((N.e y).open_source.mem_nhds hv)] with t ht
    exact congrArg Real.log (jac_independent N μ ht hb (frame_exists A.g y).choose_spec)
  rw [radialOp, dite_eq_left h]
  unfold radialFormula
  dsimp only
  rw [he.deriv_eq]

theorem radialOp_off (y : M) (s : Field E) (x : M) (h : ¬tube A N x y) :
    radialOp A N y s x = 0 := by rw [radialOp, dite_eq_right h]

theorem radius_frame_sq (g : RiemannianMetric M) (y : M) {b : Frame M y} (hb : orthonormal g y b) (v : X M) :
    radius g y (b.equivFun.symm v) ^ 2 = ∑ i, v i ^ 2 := by
  have he (i j : Fin M.dim) : g.g y (b i) (b j) = if i = j then 1 else 0 := by
    change gram g y b i j = _
    rw [show gram g y b = 1 from hb,Matrix.one_apply]
  unfold radius
  rw [Real.sq_sqrt]
  · rw [Module.Basis.equivFun_symm_apply]
    simp [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,he,sq]
  · by_cases h : b.equivFun.symm v = 0
    · rw [h,map_zero]
    exact (g.positive y _ h).le
def chartChange (a x : M) (hx : x ∈ (chart a).source) : Tangent M x ≃ₗ[ℝ] Tangent M x :=
  (show X M ≃ₗ[ℝ] X M from
    { (tangentCoordChange M.model x a x).toLinearMap with
      invFun := tangentCoordChange M.model a x x
      left_inv := fun v => (tangentCoordChange_comp (I := M.model)
        (w := x) (x := a) (y := x) (z := x) (v := v)
        ⟨⟨mem_extChartAt_source _,hx⟩,mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _))
      right_inv := fun v => (tangentCoordChange_comp (I := M.model)
        (w := a) (x := x) (y := a) (z := x) (v := v)
        ⟨⟨hx,mem_extChartAt_source _⟩,hx⟩).trans (tangentCoordChange_self hx) })

open scoped Classical in
def chartBasis (a x : M) : Frame M x :=
  if h : x ∈ (chart a).source then
    (basis x).map (chartChange a x h).symm else basis x

theorem chartBasis_eq (a x : M) (hx : x ∈ (chart a).source) (i : Fin M.dim) :
    chartBasis a x i = coordField a i x := by
  have hz : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).source := by
    simpa only [extChartAt_source] using hx
  unfold coordField Geometry.extend components
  symm
  apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self,(hasMFDerivAt_extChartAt (I := M.model) hz).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hz]
  simp only [chartBasis,dite_eq_left hx,Module.Basis.map_apply]
  exact ((chartChange a x hx).apply_symm_apply (basis x i)).symm
section OrthonormalFrames
variable {M : Manifold} (g : RiemannianMetric M)
    {x : M} (b : Frame M x) (i : Fin M.dim)

def unitVector : Tangent M x := (Real.sqrt (g.g x (b i) (b i)))⁻¹ • b i

theorem unitVector_norm : g.g x (unitVector g b i) (unitVector g b i) = 1 := by
  have hp := g.positive x _ (b.ne_zero i)
  have hq := Real.sqrt_pos.mpr hp
  simp only [unitVector,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  exact (Real.sq_sqrt hp.le).symm

def projectFrame (j : Fin M.dim) : Tangent M x :=
  if j = i then unitVector g b i
  else b j - g.g x (unitVector g b i) (b j) • unitVector g b i

theorem projectFrame_span : ⊤ ≤ Submodule.span ℝ (range (projectFrame g b i)) := by
  let S := Submodule.span ℝ (range (projectFrame g b i))
  have h (j) : projectFrame g b i j ∈ S := Submodule.subset_span (mem_range_self j)
  have hi : unitVector g b i ∈ S := by simpa [projectFrame] using h i
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases he : j = i
  · subst j
    have hp := Real.sqrt_pos.mpr (g.positive x _ (b.ne_zero i))
    have hm := S.smul_mem (Real.sqrt (g.g x (b i) (b i))) hi
    unfold unitVector at hm
    rw [smul_inv_smul₀ hp.ne'] at hm
    exact hm
  · have hm := S.add_mem (h j) (S.smul_mem (g.g x (unitVector g b i) (b j)) hi)
    simpa only [projectFrame,ite_eq_right he,sub_add_cancel] using! hm

def orthogonalStep : Frame M x :=
  basisOfTopLeSpanOfCardEqFinrank _ (projectFrame_span g b i)
    (Module.finrank_eq_card_basis b).symm

theorem orthogonalStep_apply (j : Fin M.dim) :
    orthogonalStep g b i j = projectFrame g b i j := by
  unfold orthogonalStep
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

theorem orthogonalStep_row (j : Fin M.dim) :
    g.g x (orthogonalStep g b i i) (orthogonalStep g b i j) = if i = j then 1 else 0 := by
  simp only [orthogonalStep_apply,projectFrame,ite_true]
  by_cases h : j = i
  · subst j
    simp [unitVector_norm]
  · simp [h,Ne.symm h,map_sub,map_smul,unitVector_norm]

theorem orthogonalStep_keep {k : Fin M.dim} (hki : k ≠ i)
    (h : ∀ j, g.g x (b k) (b j) = if k = j then 1 else 0) (j : Fin M.dim) :
    g.g x (orthogonalStep g b i k) (orthogonalStep g b i j) = if k = j then 1 else 0 := by
  have hz : g.g x (b k) (unitVector g b i) = 0 := by simp [unitVector,h,hki]
  have hz' := (g.symm x (unitVector g b i) (b k)).trans hz
  simp only [orthogonalStep_apply,projectFrame,ite_eq_right hki,hz',zero_smul,sub_zero]
  split
  · subst j; simp [hz,hki]
  · simp [map_sub,map_smul,hz,h]


theorem orthogonalStep_smooth {W : Set M} (ho : IsOpen W)
    {B : ∀ z, Frame M z} (hB : FrameOn M W B) :
    FrameOn M W (fun z => orthogonalStep g (B z) i) := by
  have hp (z : M) := g.positive z _ ((B z).ne_zero i)
  have hr : ScalarOn M W (fun z => Real.sqrt (g.g z (B z i) (B z i))) := by
    intro z hz
    exact (Real.contDiffAt_sqrt (n := ∞) (hp z).ne').contMDiffAt.comp_contMDiffWithinAt
      z (g.smooth W ho _ _ (hB i) (hB i) z hz)
  have hv : VectorFieldOn M W (fun z => unitVector g (B z) i) :=
    (hr.inv₀ (fun z _ => (Real.sqrt_pos.mpr (hp z)).ne')).smul_section (hB i)
  intro j
  simp only [orthogonalStep_apply,projectFrame]
  by_cases he : j = i
  · simp only [ite_eq_left he]; exact hv
  simp only [ite_eq_right he]
  exact (hB j).sub_section ((g.smooth W ho _ _ hv (hB j)).smul_section hv)

theorem smooth_orthonormalize {W : Set M} (ho : IsOpen W)
    {B : ∀ z, Frame M z} (hB : FrameOn M W B) :
    ∃ C : ∀ z, Frame M z, FrameOn M W C ∧ ∀ z, orthonormal g z (C z) := by
  have aux (s : Finset (Fin M.dim)) :
      ∃ C : ∀ z, Frame M z, FrameOn M W C ∧ ∀ z, ∀ i ∈ s, ∀ j,
        g.g z (C z i) (C z j) = if i = j then 1 else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨B,hB,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨C,hC,he⟩ := ih
      refine ⟨fun z => orthogonalStep g (C z) k, orthogonalStep_smooth g k ho hC,?_⟩
      intro z l hl j
      rcases Finset.mem_insert.mp hl with h | h
      · subst l; exact orthogonalStep_row g _ _ _
      exact orthogonalStep_keep g (C z) k (fun h' => hk (h' ▸ h)) (he z l h) j
  obtain ⟨C,hC,he⟩ := aux Finset.univ
  refine ⟨C,hC,fun z => ?_⟩
  unfold orthonormal
  ext k j
  rw [Matrix.one_apply]
  exact he z k (Finset.mem_univ _) j

theorem chart_orthonormal_frame (a : M) :
    ∃ C : ∀ z, Frame M z, FrameOn M (chart a).source C ∧ ∀ z, orthonormal g z (C z) := by
  apply smooth_orthonormalize g (isOpen_extChartAt_source a) (B := chartBasis a)
  intro j
  apply (Transport.Native.extend_smooth a (basis a j)).congr
  intro z hz
  dsimp only
  rw [chartBasis_eq a z hz j]
  rfl

end OrthonormalFrames

def sizeVector (v : X M) := Real.sqrt (∑ i, v i ^ 2)

theorem radius_frame (g : RiemannianMetric M) (y : M) {b : Frame M y}
    (hb : orthonormal g y b) (v : X M) :
    radius g y (b.equivFun.symm v) = sizeVector (M := M) v := by
  unfold sizeVector
  rw [← radius_frame_sq g y hb]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm

theorem disk_isCompact (c : ℝ) :
    IsCompact {v : X M | sizeVector (M := M) v ≤ c} := by
  apply (isCompact_closedBall (0 : X M) c).of_isClosed_subset
  · exact isClosed_le (Continuous.sqrt (by fun_prop)) continuous_const
  intro v hv
  change Real.sqrt (∑ i, v i ^ 2) ≤ c at hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    ((Real.sqrt_nonneg _).trans hv)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))).trans hv

def sublevel (c : ℝ) : Set (M × M) := {p |
    tube A N p.1 p.2 ∧ radius A.g p.2 ((N.e p.2).symm p.1) ≤ c}

theorem compact_of_joint
    (joint : ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
      (∀ x, orthonormal A.g x (b x)) →
      ∀ p : M × X M, p.1 ∈ (chart a).source → sizeVector (M := M) p.2 < N.R →
        ContinuousAt (centeredExp A N b) p)
    (c : ℝ) (hc : c < r₀) : IsCompact (sublevel N c) := by
  let : CompactSpace M := A.closed.1
  choose K hK hS hC using fun a : M =>
    local_compact_nhds ((isOpen_extChartAt_source (I := M.model) a).mem_nhds
      (mem_extChartAt_source a))
  obtain ⟨t,ht⟩ := finite_cover_nhds hK
  choose b hb ho using chart_orthonormal_frame A.g
  let D := {v : X M | sizeVector (M := M) v ≤ c}
  let f := fun (a : M) (p : M × X M) => (centeredExp A N (b a) p,p.1)
  have eq : sublevel N c = ⋃ a ∈ t, f a '' (K a ×ˢ D) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨h,hr⟩
      obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp (ht.symm.subset (mem_univ y))
      let v := (N.e y).symm x
      refine mem_iUnion₂.mpr ⟨a,ha,(y,(b a y).equivFun v),⟨hy,?_⟩,?_⟩
      · change sizeVector (M := M) ((b a y).equivFun v) ≤ c
        rw [← radius_frame A.g y (ho a y)]
        exact le_trans (congrArg (radius A.g y) (show (b a y).equivFun.symm ((b a y).equivFun v) = v from (b a y).equivFun.symm_apply_apply v)).le hr
      · exact Prod.ext ((congrArg (N.e y) ((b a y).equivFun.symm_apply_apply v)).trans ((N.e y).right_inv h.1)) rfl
    · intro hp
      obtain ⟨a,_,⟨y',w⟩,⟨_,hw⟩,he⟩ := mem_iUnion₂.mp hp
      change (N.e y' ((b a y').equivFun.symm w),y') = (x,y) at he
      cases he
      have hr := (radius_frame A.g y (ho a y) w).le.trans hw
      refine ⟨normal_tube N (hr.trans_lt hc),?_⟩
      dsimp only
      rwa [(N.e y).left_inv (normal_mem N (hr.trans_lt hc))]
  rw [eq]
  apply t.isCompact_biUnion
  intro a _
  apply ((hC a).prod (disk_isCompact (M := M) c)).image_of_continuousOn
  intro p hp
  exact ((joint a (b a) (hb a) (ho a) p (hS a hp.1)
    (lt_of_le_of_lt hp.2 (hc.trans N.lt))).prodMk continuousAt_fst).continuousWithinAt

def capped (p : M × M) : ℝ :=
  if tube A N p.1 p.2 then radius A.g p.2 ((N.e p.2).symm p.1) else r₀

theorem continuousAt_off (compact : ∀ c, c < r₀ → IsCompact (sublevel N c))
    (p : M × M) (h : ¬ tube A N p.1 p.2) : ContinuousAt (capped N) p := by
  apply tendsto_order.mpr
  rw [show capped N p = r₀ by rw [capped, ite_eq_right h]]
  constructor
  · intro c hc
    have hm : p ∈ (sublevel N c)ᶜ := fun hp => h hp.1
    filter_upwards [(compact c hc).isClosed.isOpen_compl.mem_nhds hm] with q hq
    unfold capped
    split
    · exact lt_of_not_ge fun hn => hq ⟨by assumption,hn⟩
    · exact hc
  · intro c hc
    exact Eventually.of_forall fun q => by
      unfold capped
      split
      next ht => exact ht.2.trans hc
      exact hc

variable (A) in
structure LocalGeometry (P : Normal A.g r₀) : Prop where
  symmetry : ∀ x y, tube A P x y → tube A P y x ∧
    radius A.g y ((P.e y).symm x) = radius A.g x ((P.e x).symm y)
  center : ∀ y, P.e y 0 = y
  normalized : ∀ y b, orthonormal A.g y b → jac A P y 0 b = 1
  joint : ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
    (∀ x, orthonormal A.g x (b x)) →
    ∀ p : M × X M, p.1 ∈ (chart a).source → Real.sqrt (∑ i, p.2 i ^ 2) < P.R →
      ContinuousAt (centeredExp A P b) p ∧
      ∀ d, centeredExp A P b p ∈ (chart d).source →
        ContDiffAt ℝ ∞ (fun q : X M × X M =>
          chart d (centeredExp A P b ((chart a).symm q.1,q.2))) (chart a p.1,p.2)
  inverseSmooth : ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
    (∀ x, orthonormal A.g x (b x)) →
    ∀ d x y, tube A P x y → y ∈ (chart a).source → x ∈ (chart d).source →
      let v := fun p : X M × X M =>
        (P.e ((chart a).symm p.2)).symm ((chart d).symm p.1)
      ContDiffAt ℝ ∞ (fun p => (b ((chart a).symm p.2)).equivFun (v p))
        (chart d x, chart a y) ∧
      ContDiffAt ℝ ∞ (fun p => jac A P ((chart a).symm p.2) (v p)
        (b ((chart a).symm p.2))) (chart d x, chart a y)
  openTube : IsOpen {p : M × M | tube A P p.1 p.2}

def pairAt (a d : M) (p : ℝ × X M × X M) : M × M :=
  ((chart a).symm p.2.1,(chart d).symm p.2.2)

theorem target_domain (a : M) {w : X M} (h : w ∈ domain E a univ) :
    w ∈ (chart a).target := by
  obtain ⟨x,hx,rfl⟩ := h
  exact (chart a).map_source hx.1.1

theorem continuous_pairAt (a d : M) {p : ℝ × X M × X M} (hp : p ∈ patchTime E a d) :
    ContinuousAt (pairAt a d) p := by
  have h1 : ContinuousAt (fun q : ℝ × X M × X M => q.2.1) p := by fun_prop
  have h2 : ContinuousAt (fun q : ℝ × X M × X M => q.2.2) p := by fun_prop
  exact ((continuousAt_extChartAt_symm'' (target_domain a hp.2.1)).comp (f := fun q : ℝ × X M × X M => q.2.1) h1).prodMk
    ((continuousAt_extChartAt_symm'' (target_domain d hp.2.2)).comp (f := fun q : ℝ × X M × X M => q.2.2) h2)

theorem square_inside (G : LocalGeometry A N) (a d : M) (p : ℝ × X M × X M)
    (hp : p ∈ patchTime E a d) (h : tube A N (pairAt a d p).1 (pairAt a d p).2) :
    ContDiffAt ℝ ∞ (fun q => extendedRadius A N a d q ^ 2) p := by
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g d
  let L := fun q : X M × X M => (b ((chart d).symm q.2)).equivFun
    ((N.e ((chart d).symm q.2)).symm ((chart a).symm q.1))
  have ha := target_domain a hp.2.1
  have hd := target_domain d hp.2.2
  have hl : ContDiffAt ℝ ∞ L p.2 := by
    have hh := (G.inverseSmooth d b hb ho a _ _ h
      ((chart d).map_target hd) ((chart a).map_target ha)).1
    change ContDiffAt ℝ ∞ L (chart a ((chart a).symm p.2.1), chart d ((chart d).symm p.2.2)) at hh
    rwa [(chart a).right_inv ha,(chart d).right_inv hd] at hh
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × X M × X M => ∑ i, L q.2 i ^ 2) p := by
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_apply ℝ (fun _ : Fin M.dim => ℝ) i (L p.2)).comp p (hl.comp p contDiffAt_snd)).pow 2
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuous_pairAt a d hp (G.openTube.mem_nhds h)] with q hq
  let y := (chart d).symm q.2.2
  let v := (N.e y).symm ((chart a).symm q.2.1)
  change capped N (pairAt a d q) ^ 2 = _
  rw [capped,ite_eq_left (show tube A N (pairAt a d q).1 (pairAt a d q).2 from hq)]
  have hh := radius_frame_sq A.g y (ho y) ((b y).equivFun v)
  exact (congrArg (fun w : Tangent M y => radius A.g y w ^ 2)
    ((b y).equivFun.symm_apply_apply v)).symm.trans hh

theorem assemble (μ : Volume A.g) (G : LocalGeometry A N) : Properties A N := by
  have hc := compact_of_joint N (fun a b hb ho p hp hv => (G.joint a b hb ho p hp hv).1)
  refine ⟨G.symmetry,G.center,G.normalized,G.joint,G.inverseSmooth,
    fun x y h b => jac_pos N μ ((N.e y).map_target h.1) b,
    fun x y h b c hb hc => jac_independent N μ ((N.e y).map_target h.1) hc hb,
    ?_,?_,fun c _ h => hc c h,radialOp_eq N μ,radialOp_off N⟩
  · intro a d p hp
    by_cases ht : tube A N (pairAt a d p).1 (pairAt a d p).2
    · have he : (fun q => Real.sqrt (extendedRadius A N a d q ^ 2)) =
          extendedRadius A N a d := by
        funext q
        apply Real.sqrt_sq
        change 0 ≤ capped N (pairAt a d q)
        unfold capped
        split
        · exact Real.sqrt_nonneg _
        · exact N.pos.le
      rw [← he]
      exact (square_inside N G a d p hp ht).continuousAt.sqrt.continuousWithinAt
    · exact ((continuousAt_off N hc _ ht).comp (continuous_pairAt a d hp)).continuousWithinAt
  · intro a d p hp hr
    apply ContDiffAt.contDiffWithinAt
    apply square_inside N G a d p hp
    by_contra hn
    change capped N (pairAt a d p) < r₀ at hr
    rw [capped,ite_eq_right hn] at hr
    exact lt_irrefl _ hr

theorem normalized_of_derivative (y : M) (h : N.e y 0 = y)
    (hd : ∀ v : X M, (show X M from mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0 v) = v)
    (b : Frame M y) (hb : orthonormal A.g y b) : jac A N y 0 b = 1 := by
  let D : X M → X M := fun v => mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0 v
  let B := fun (z : M) (u v : X M) => A.g.g z u v
  have eq : (Matrix.of fun i j => B (N.e y 0) (D (b i)) (D (b j))) = gram A.g y b := by
    ext i j
    change B (N.e y 0) (D (b i)) (D (b j)) = B y (b i) (b j)
    rw [h, show D (b i) = b i from hd _, show D (b j) = b j from hd _]
  change Real.sqrt (Matrix.det (Matrix.of fun i j => B (N.e y 0) (D (b i)) (D (b j)))) = 1
  rw [eq,show gram A.g y b = 1 from hb,Matrix.det_one,Real.sqrt_one]


/-- Inverting the endpoint map in charts only requires injectivity of
the differential in the velocity variable. The output order is (end,base). -/
theorem endpoint_inverse {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    (F : V × V → V) (a v : V) (hf : ContDiffAt ℝ ∞ F (a,v))
    (hv : Function.Injective (fderiv ℝ (fun w => F (a,w)) v)) :
    ∃ L : V × V → V, ContDiffAt ℝ ∞ L (F (a,v),a) ∧ L (F (a,v),a) = v ∧
      ∀ᶠ q in 𝓝 (F (a,v),a), F (q.2,L q) = q.1 := by
  let D := fderiv ℝ F (a,v)
  have hd : HasFDerivAt F D (a,v) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hinc : HasFDerivAt (fun w : V => (a,w)) (ContinuousLinearMap.inr ℝ V V) v :=
    (hasFDerivAt_const (𝕜 := ℝ) a v).prodMk (hasFDerivAt_id v)
  have he : fderiv ℝ (fun w => F (a,w)) v = D.comp (ContinuousLinearMap.inr ℝ V V) :=
    (hd.comp v hinc).fderiv
  rw [he] at hv
  let T := D.prod (ContinuousLinearMap.fst ℝ V V)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨u,w⟩ h
    change (D (u,w),u) = (0,0) at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    subst u
    have hw : w = 0 := hv (h1.trans (map_zero _).symm)
    exact Prod.ext rfl hw
  let e := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let H := fun p : V × V => (F p,p.1)
  have hs : ContDiffAt ℝ ∞ H (a,v) := hf.prodMk contDiffAt_fst
  have ht : HasFDerivAt H (e : V × V →L[ℝ] V × V) (a,v) :=
    hd.prodMk (hasFDerivAt_fst)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let U := hs.toOpenPartialHomeomorph H ht hn
  have hu : H (a,v) ∈ U.target := hs.image_mem_toOpenPartialHomeomorph_target ht hn
  refine ⟨fun q => (U.symm q).2, (hs.to_localInverse ht hn).snd,
    congrArg Prod.snd (hs.localInverse_apply_image ht hn),?_⟩
  filter_upwards [U.open_target.mem_nhds hu] with q hq
  have eq : (F (U.symm q),(U.symm q).1) = q := U.right_inv hq
  rw [← show (U.symm q).1 = q.2 from congrArg Prod.snd eq]
  exact congrArg Prod.fst eq

def coordExp (a d : M) (b : ∀ z, Frame M z) (p : X M × X M) :=
  chart d (centeredExp A N b ((chart a).symm p.1,p.2))

def coordLog (a d : M) (b : ∀ z, Frame M z) (p : X M × X M) :=
  (b ((chart a).symm p.2)).equivFun
    ((N.e ((chart a).symm p.2)).symm ((chart d).symm p.1))

theorem local_log (a d : M) (b : ∀ z, Frame M z) (ho : ∀ z, orthonormal A.g z (b z))
    (y : M) (v : X M) (hy : y ∈ (chart a).source)
    (hv : sizeVector (M := M) v < r₀)
    (hx : centeredExp A N b (y,v) ∈ (chart d).source)
    (hc : ContinuousAt (centeredExp A N b) (y,v))
    (hf : ContDiffAt ℝ ∞ (coordExp N a d b) (chart a y,v))
    (hi : Function.Injective (fderiv ℝ (fun w => coordExp N a d b (chart a y,w)) v)) :
    let p := (chart d (centeredExp A N b (y,v)),chart a y)
    ContDiffAt ℝ ∞ (coordLog N a d b) p ∧
      ∀ᶠ q : X M × X M in 𝓝 p, tube A N ((chart d).symm q.1) ((chart a).symm q.2) := by
  let p := (chart d (centeredExp A N b (y,v)),chart a y)
  obtain ⟨L,hs,he,hr⟩ := endpoint_inverse _ _ _ hf hi
  have e : coordExp N a d b (chart a y,v) = p.1 := by
    simp only [coordExp,(chart a).left_inv hy,p]
  rw [e] at hs he hr
  change ContDiffAt ℝ ∞ L p at hs
  change L p = v at he
  let B := fun q : X M × X M => (chart a).symm q.2
  have eb : B p = y := (chart a).left_inv hy
  have cb : ContinuousAt B p := (continuousAt_extChartAt_symm' hy).comp
    (f := Prod.snd) continuousAt_snd
  have ct : ContinuousAt (fun q => centeredExp A N b (B q,L q)) p := by
    have hh : ContinuousAt (centeredExp A N b) (B p,L p) := by rwa [eb,he]
    exact hh.comp (f := fun q => (B q,L q)) (cb.prodMk hs.continuousAt)
  have hm : centeredExp A N b (B p,L p) ∈ (chart d).source := by rwa [eb,he]
  have cs : Continuous (sizeVector (M := M)) := by unfold sizeVector; fun_prop
  have hl : sizeVector (M := M) (L p) < r₀ := he.symm ▸ hv
  have hall : ∀ᶠ q in 𝓝 p, coordLog N a d b q = L q ∧
      tube A N ((chart d).symm q.1) (B q) := by
    filter_upwards [hr,ct ((isOpen_extChartAt_source d).mem_nhds hm),
      (cs.continuousAt.comp hs.continuousAt) (gt_mem_nhds hl)] with q hq hd hlt
    let u := (b (B q)).equivFun.symm (L q)
    have hu : radius A.g (B q) u < r₀ := (radius_frame A.g _ (ho _) _).trans_lt hlt
    have eq : (chart d).symm q.1 = N.e (B q) u :=
      (congrArg (chart d).symm hq.symm).trans ((chart d).left_inv hd)
    refine ⟨?_,eq.symm ▸ normal_tube N hu⟩
    change (b (B q)).equivFun ((N.e (B q)).symm ((chart d).symm q.1)) = L q
    rw [eq,(N.e (B q)).left_inv (normal_mem N hu)]
    exact (b (B q)).equivFun.apply_symm_apply _
  exact ⟨hs.congr_of_eventuallyEq (hall.mono fun _ h => h.1),hall.mono fun _ h => h.2⟩

theorem fiber_injective (a d : M) (b : ∀ z, Frame M z) (ho : ∀ z, orthonormal A.g z (b z))
    (y : M) (v : X M) (hy : y ∈ (chart a).source)
    (hv : sizeVector (M := M) v < r₀)
    (hx : centeredExp A N b (y,v) ∈ (chart d).source) :
    Function.Injective (fderiv ℝ (fun w => coordExp N a d b (chart a y,w)) v) := by
  let B : X M ≃L[ℝ] X M :=
    (show X M ≃ₗ[ℝ] X M from (b y).equivFun.symm).toContinuousLinearEquiv
  have hm : B v ∈ (N.e y).source := normal_mem N ((radius_frame A.g y (ho y) v).trans_lt hv)
  change N.e y (B v) ∈ (extChartAt M.model d).source at hx
  have hz : N.e y (B v) ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) d).source := by
    simpa only [extChartAt_source] using hx
  have hd := (hasMFDerivAt_extChartAt (I := M.model) hz).mdifferentiableAt.hasMFDerivAt.comp
    (B v) ((normal_differentiable N y).mdifferentiableAt hm).hasMFDerivAt
  have hf := (hasMFDerivAt_iff_hasFDerivAt.mp hd).comp v B.hasFDerivAt
  simp only [coordExp,(chart a).left_inv hy]
  change Function.Injective (fderiv ℝ ((extChartAt M.model d ∘ N.e y) ∘ B) v)
  rw [hf.fderiv]
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hx
  intro u w h
  apply B.injective
  apply ((normal_differentiable N y).mfderiv hm).injective
  apply e.injective
  rw [← ContinuousLinearEquiv.coe_coe e,he]
  exact h

def Joint : Prop := ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
    (∀ x, orthonormal A.g x (b x)) →
    ∀ p : M × X M, p.1 ∈ (chart a).source → Real.sqrt (∑ i, p.2 i ^ 2) < N.R →
      ContinuousAt (centeredExp A N b) p ∧
      ∀ d, centeredExp A N b p ∈ (chart d).source →
        ContDiffAt ℝ ∞ (fun q : X M × X M =>
          chart d (centeredExp A N b ((chart a).symm q.1,q.2))) (chart a p.1,p.2)

theorem inverse_of_joint (hj : Joint N) (a d : M) (b : ∀ z, Frame M z)
    (hb : FrameOn M (chart a).source b) (ho : ∀ z, orthonormal A.g z (b z))
    (x y : M) (h : tube A N x y) (hy : y ∈ (chart a).source) (hx : x ∈ (chart d).source) :
    ContDiffAt ℝ ∞ (coordLog N a d b) (chart d x, chart a y) ∧
      ∀ᶠ q : X M × X M in 𝓝 (chart d x,chart a y),
        tube A N ((chart d).symm q.1) ((chart a).symm q.2) := by
  let v := (b y).equivFun ((N.e y).symm x)
  have eq : centeredExp A N b (y,v) = x :=
    (congrArg (N.e y) ((b y).equivFun.symm_apply_apply _)).trans ((N.e y).right_inv h.1)
  have hv : sizeVector (M := M) v < r₀ := by
    rw [← radius_frame A.g y (ho y)]
    exact (congrArg (radius A.g y) ((b y).equivFun.symm_apply_apply _)).trans_lt h.2
  have hd : centeredExp A N b (y,v) ∈ (chart d).source := eq.symm ▸ hx
  obtain ⟨hc,hf⟩ := hj a b hb ho (y,v) hy (hv.trans N.lt)
  have hl := local_log N a d b ho y v hy hv hd hc (hf d hd)
    (fiber_injective N a d b ho y v hy hv hd)
  dsimp only at hl
  rwa [eq] at hl

theorem open_of_joint (hj : Joint N) : IsOpen {p : M × M | tube A N p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g y
  have he := (inverse_of_joint N hj y x b hb ho x y h
    (mem_extChartAt_source _) (mem_extChartAt_source _)).2
  have hc : ContinuousAt (fun p : M × M => (chart x p.1,chart y p.2)) (x,y) :=
    ((continuousAt_extChartAt x).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((continuousAt_extChartAt y).comp (f := Prod.snd) continuousAt_snd)
  filter_upwards [hc.eventually he,continuousAt_fst ((isOpen_extChartAt_source
    (I := M.model) x).mem_nhds (mem_extChartAt_source _)),
    continuousAt_snd ((isOpen_extChartAt_source (I := M.model) y).mem_nhds
      (mem_extChartAt_source _))] with p hp hx hy
  change tube A N ((chart x).symm (chart x p.1)) ((chart y).symm (chart y p.2)) at hp
  rwa [(chart x).left_inv hx,(chart y).left_inv hy] at hp
def frameMap {y : M} (b : Frame M y) : X M ≃L[ℝ] X M :=
  (show X M ≃ₗ[ℝ] X M from b.equivFun.symm).toContinuousLinearEquiv

def normalMap {y : M} (b : Frame M y) : OpenPartialHomeomorph (X M) M :=
  (frameMap b).toHomeomorph.toOpenPartialHomeomorph.trans (N.e y)

theorem normalMap_source {y : M} {b : Frame M y} {v : X M} :
    v ∈ (normalMap N b).source ↔ frameMap b v ∈ (N.e y).source :=
  and_iff_right trivial

def normalJac {y : M} (b : Frame M y) (v : X M) := jac A N y (frameMap b v) b

def normalD {y : M} (b : Frame M y) (v : X M) : X M →L[ℝ] X M :=
  (show X M →L[ℝ] X M from mfderiv 𝓘(ℝ, X M) M.model (N.e y) (frameMap b v)).comp
    (frameMap b).toContinuousLinearMap

theorem normalJac_det (μ : Volume A.g) {y : M} {b : Frame M y} {v : X M}
    (hv : v ∈ (normalMap N b).source) :
    normalJac N b v = |(normalD N b v).det| *
      μ.d.value (normalMap N b v) (Pi.basisFun ℝ (Fin M.dim)) := by
  have h := (normalMap_source N).mp hv
  unfold normalJac
  rw [jac_density N μ h, μ.d.change _ (Pi.basisFun ℝ (Fin M.dim))]
  have eq : ⇑(b.map (normalDifferential N h)) =
      (normalD N b v).toLinearMap ∘ (Pi.basisFun ℝ (Fin M.dim)) := by
    funext i
    change normalDifferential N h (b i) =
      normalDifferential N h (b.equivFun.symm (Pi.basisFun ℝ (Fin M.dim) i))
    simp
  rw [eq]
  have hd := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim)) (normalD N b v).toLinearMap
  rw [LinearMap.toMatrix_eq_basisToMatrix] at hd
  exact congrArg (fun z : ℝ => |z| * μ.d.value (normalMap N b v) (Pi.basisFun ℝ (Fin M.dim))) hd

theorem coord_det_ne (a x : M) (hx : x ∈ (chart a).source) :
    (tangentCoordChange M.model x a x).toLinearMap.det ≠ 0 := by
  have he : (tangentCoordChange M.model a x x).toLinearMap.comp
      (tangentCoordChange M.model x a x).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro w
    exact (tangentCoordChange_comp (I := M.model) (w := x) (x := a) (y := x) (z := x) (v := w)
        ⟨⟨mem_extChartAt_source _,hx⟩,mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _))
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

theorem chart_normal_deriv {y : M} {b : Frame M y} {v : X M} (a : M)
    (hv : v ∈ (normalMap N b).source) (ha : normalMap N b v ∈ (chart a).source) :
    HasFDerivAt (chart a ∘ normalMap N b)
      ((tangentCoordChange M.model (normalMap N b v) a (normalMap N b v)).comp
        (normalD N b v)) v := by
  have h := (normalMap_source N).mp hv
  have hz : N.e y (frameMap b v) ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).source := by
    change normalMap N b v ∈ _
    simpa only [extChartAt_source] using ha
  have hd := (hasMFDerivAt_extChartAt (I := M.model) hz).comp (frameMap b v)
    ((normal_differentiable N y).mdifferentiableAt h).hasMFDerivAt
  rw [mfderiv_chartAt_eq_tangentCoordChange hz] at hd
  exact (hasMFDerivAt_iff_hasFDerivAt.mp hd).comp v (frameMap b).hasFDerivAt


theorem jac_real (μ : Volume A.g) {y : M} {b : Frame M y} {v : X M} (a : M)
    (hv : v ∈ (normalMap N b).source) (ha : normalMap N b v ∈ (chart a).source) :
    |(fderiv ℝ (chart a ∘ normalMap N b) v).det| * rho μ.d a (normalMap N b v) =
      normalJac N b v := by
  rw [(chart_normal_deriv N a hv ha).fderiv,normalJac_det N μ hv]
  unfold rho
  have detcomp (f g : X M →L[ℝ] X M) : (f.comp g).det = f.det * g.det :=
    LinearMap.det_comp f.toLinearMap g.toLinearMap
  rw [detcomp,abs_mul]
  have h := abs_ne_zero.mpr (coord_det_ne a _ ha)
  change |(tangentCoordChange M.model (normalMap N b v) a
    (normalMap N b v)).toLinearMap.det| * |(normalD N b v).det| * _ = _
  field_simp
theorem rho_eq (d : PositiveDensity M) (a x : M) (hx : x ∈ (chart a).source) :
    rho d a x = d.value x (chartBasis a x) := by
  have h := d.change x (chartBasis a x) (basis x)
  have hd : ((chartBasis a x).toMatrix (basis x)).det =
      (tangentCoordChange M.model x a x).toLinearMap.det := by
    rw [chartBasis,dite_eq_left hx,Module.Basis.toMatrix_map]
    have h' := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim))
      (tangentCoordChange M.model x a x).toLinearMap
    rw [LinearMap.toMatrix_eq_basisToMatrix] at h'
    exact h'
  rw [hd,mul_comm] at h
  exact (div_eq_iff (abs_ne_zero.mpr (coord_det_ne a x hx))).mpr h

theorem rho_smooth (d : PositiveDensity M) (a : M) :
    ScalarOn M (chart a).source (rho d a) := by
  have h : FrameOn M (chart a).source (chartBasis a) := by
    intro i
    apply (Transport.Native.extend_smooth a (basis a i)).congr
    intro z hz
    dsimp only
    rw [chartBasis_eq a z hz i]
    rfl
  exact (d.smooth _ (isOpen_extChartAt_source a) _ h).congr (fun x hx => rho_eq d a x hx)

theorem target_nhds (cl : Closed M) (a x : M) (hx : x ∈ (chart a).source) :
    (chart a).target ∈ 𝓝 (chart a x) := by
  have hi : M.model.IsInteriorPoint x := by
    rw [M.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ M.model.boundary M
    rw [cl.2]
    simp
  have hx' : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).source := by
    simpa only [extChartAt_source] using hx
  exact mem_interior_iff_mem_nhds.mp
    ((M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) hx').mp hi)

theorem density_chart (cl : Closed M) (d : PositiveDensity M) (a x : M)
    (hx : x ∈ (chart a).source) :
    ContDiffAt ℝ ∞ (rho d a ∘ (chart a).symm) (chart a x) := by
  have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    (target_nhds cl a x hx)
  have h : (chart a).symm (chart a x) ∈ (chart a).source := (chart a).map_target
    ((chart a).map_source hx)
  exact contMDiffAt_iff_contDiffAt.mp (((rho_smooth d a).contMDiffAt
    ((isOpen_extChartAt_source a).mem_nhds h)).comp _ hi)

theorem smooth_det {D : X M × X M → X M →L[ℝ] X M} {p : X M × X M}
    (h : ContDiffAt ℝ ∞ D p) : ContDiffAt ℝ ∞ (fun q => (D q).det) p := by
  have he (q) : (D q).det = (LinearMap.toMatrix' (D q).toLinearMap).det :=
    (LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim)) (D q).toLinearMap).symm
  simp only [he,Matrix.det_apply',LinearMap.toMatrix'_apply]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod
  intro i _
  exact (contDiffAt_apply ℝ (fun _ : Fin M.dim => ℝ) (σ i) _).comp p
    (h.clm_apply contDiffAt_const)

def velocityD (a d : M) (b : ∀ z, Frame M z) (p : X M × X M) :=
  fderiv ℝ (fun w => coordExp N a d b (p.1,w)) p.2

def coordJac (a d : M) (b : ∀ z, Frame M z) (p : X M × X M) :=
  let y := (chart a).symm p.2
  jac A N y ((N.e y).symm ((chart d).symm p.1)) (b y)

theorem jac_in_coords (μ : Volume A.g) (a d : M) (b : ∀ z, Frame M z)
    (p : X M × X M) (hx : p.1 ∈ (chart d).target)
    (ht : tube A N ((chart d).symm p.1) ((chart a).symm p.2)) :
    |(velocityD N a d b (p.2,coordLog N a d b p)).det| *
      (rho μ.d d ∘ (chart d).symm) p.1 = coordJac N a d b p := by
  let y := (chart a).symm p.2
  let x := (chart d).symm p.1
  let v := coordLog N a d b p
  have ev : frameMap (b y) v = (N.e y).symm x :=
    (b y).equivFun.symm_apply_apply _
  have em : normalMap N (b y) v = x :=
    (congrArg (N.e y) ev).trans ((N.e y).right_inv ht.1)
  have hv : v ∈ (normalMap N (b y)).source := by
    rw [normalMap_source,ev]
    exact (N.e y).map_target ht.1
  have hd : normalMap N (b y) v ∈ (chart d).source := by
    rw [em]
    exact (chart d).map_target hx
  have hh := jac_real N μ d hv hd
  unfold normalJac at hh
  rw [em,ev] at hh
  exact hh

theorem jac_smooth_of_joint (μ : Volume A.g) (hj : Joint N)
    (a d : M) (b : ∀ z, Frame M z) (hb : FrameOn M (chart a).source b)
    (ho : ∀ z, orthonormal A.g z (b z)) (x y : M) (ht : tube A N x y)
    (hy : y ∈ (chart a).source) (hx : x ∈ (chart d).source) :
    ContDiffAt ℝ ∞ (coordJac N a d b) (chart d x,chart a y) := by
  let p := (chart d x,chart a y)
  let L := coordLog N a d b
  let v := (b y).equivFun ((N.e y).symm x)
  have ev : L p = v := congrArg₂ (fun z w : M => (b z).equivFun ((N.e z).symm w))
    ((chart a).left_inv hy) ((chart d).left_inv hx)
  have hv : sizeVector (M := M) v < r₀ := by
    rw [← radius_frame A.g y (ho y)]
    exact (congrArg (radius A.g y) ((b y).equivFun.symm_apply_apply _)).trans_lt ht.2
  have eq : centeredExp A N b (y,v) = x :=
    (congrArg (N.e y) ((b y).equivFun.symm_apply_apply _)).trans ((N.e y).right_inv ht.1)
  have hf : ContDiffAt ℝ ∞ (coordExp N a d b) (chart a y,v) :=
    (hj a b hb ho (y,v) hy (hv.trans N.lt)).2 d (eq.symm ▸ hx)
  have hD : ContDiffAt ℝ ∞ (velocityD N a d b) (p.2,L p) := by
    rw [ev]
    apply ContDiffAt.fderiv (n := ∞) (f := fun q : X M × X M =>
      fun w => coordExp N a d b (q.1,w)) (g := Prod.snd) _ contDiffAt_snd (by simp)
    exact hf.comp ((p.2,v),v) (f := fun q : (X M × X M) × X M => (q.1.1,q.2)) (by fun_prop)
  obtain ⟨hl,he⟩ := inverse_of_joint N hj a d b hb ho x y ht hy hx
  let J := fun q : X M × X M => (velocityD N a d b (q.2,L q)).det
  have hJ : ContDiffAt ℝ ∞ J p :=
    (smooth_det hD).comp p (f := fun q => (q.2,L q)) (contDiffAt_snd.prodMk hl)
  have heq : coordJac N a d b =ᶠ[𝓝 p] fun q =>
      |J q| * (rho μ.d d ∘ (chart d).symm) q.1 := by
    have hm : ∀ᶠ q : X M × X M in 𝓝 p, q.1 ∈ (chart d).target :=
      continuousAt_fst (target_nhds A.closed d x hx)
    filter_upwards [hm,he] with q hq h
    exact (jac_in_coords N μ a d b q hq h).symm
  have hn : J p ≠ 0 := by
    have hp : 0 < coordJac N a d b p := by
      have ep : coordJac N a d b p = jac A N y ((N.e y).symm x) (b y) :=
        congrArg₂ (fun z w : M => jac A N z ((N.e z).symm w) (b z))
          ((chart a).left_inv hy) ((chart d).left_inv hx)
      rw [ep]
      exact jac_pos N μ ((N.e y).map_target ht.1) _
    intro hz
    rw [heq.eq_of_nhds,hz,abs_zero,zero_mul] at hp
    exact lt_irrefl _ hp
  exact ((hJ.abs hn).mul ((density_chart A.closed μ.d d x hx).comp p
    (f := Prod.fst) contDiffAt_fst)).congr_of_eventuallyEq heq

theorem of_flow_data (μ : Volume A.g)
    (hs : ∀ x y, tube A N x y → tube A N y x ∧
      radius A.g y ((N.e y).symm x) = radius A.g x ((N.e x).symm y))
    (hz : ∀ y, N.e y 0 = y)
    (hd : ∀ y (v : X M), (show X M from mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0 v) = v)
    (hj : Joint N) : Properties A N := by
  refine assemble N μ ⟨hs,hz,fun y => normalized_of_derivative N y (hz y) (hd y),
    hj,?_,open_of_joint N hj⟩
  intro a b hb ho d x y ht hy hx
  exact ⟨(inverse_of_joint N hj a d b hb ho x y ht hy hx).1,
    jac_smooth_of_joint N μ hj a d b hb ho x y ht hy hx⟩

end IndexGeometry.GEO12.Heat.Radial.C0303
end

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev TensorCalculus Transport.Native
set_option maxHeartbeats 1000000
variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E} {r₀ : ℝ}
  (N : Normal A.g r₀) {g : RiemannianMetric M} {c : ℝ → M} {t : ℝ}
local notation "J" => Geometry.unitInterval

theorem unitUnique {s : ℝ} (hs : s ∈ J) : UniqueDiffWithinAt ℝ J s :=
  uniqueDiffOn_Icc zero_lt_one s hs

theorem curve_scalar {U : Set M} (hu : U ∈ 𝓝 (c t))
    {f : M → ℝ} (hf : ScalarOn M U f) (hc : geodesic g c J) (ht : t ∈ J) :
    HasDerivWithinAt (fun r => f (c r)) (d f (c t) (velocity c J t)) J t := by
  have ha := (hf.contMDiffAt hu).mdifferentiableAt (by simp)
  have hb := (hc.1 t ht).mdifferentiableWithinAt (by simp)
  have h := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (ha.comp_mdifferentiableWithinAt t hb)).hasDerivWithinAt
  have he := mfderiv_comp_mfderivWithin t ha hb (unitUnique ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hh : derivWithin (f ∘ c) J t = d f (c t) (velocity c J t) :=
    congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ,ℝ) ((f ∘ c) t) =>
      @id ℝ (D (1:ℝ))) he
  rw [hh] at h
  exact h

/-- Differentiate the difference between a parallel velocity and its frozen extension.
The coefficients of the difference vanish at the base time, so continuity of the
test field in this frame suffices for the product rule. -/
theorem frozen_difference (hc : geodesic g c J) (ht : t ∈ J)
    (W : ∀ s, Tangent M (c s))
    (hw : ∀ i, DifferentiableWithinAt ℝ (fun s =>
      g.g (c s) (coordField (c t) i (c s)) (W s)) J t) :
    let V := velocity c J
    let Y := Geometry.extend (c t) (V t)
    HasDerivWithinAt (fun s => g.g (c s) (V s) (W s) - g.g (c s) (Y (c s)) (W s))
      (-g.g (c t) (leviCivita g Y (c t) (V t)) (W t)) J t := by
  let V := velocity c J
  let x := c t
  let Y := Geometry.extend x (V t)
  let L := leviCivita g Y x (V t)
  let u := fun s => components x (c s) (V s)
  let f := fun i s => g.g (c s) (coordField x i (c s)) (W s)
  have h (i : Fin M.dim) : HasDerivWithinAt (fun s => (u s i - u t i) * f i s)
      (-(components x x L i) * f i t) J t := by
    have hu : HasDerivWithinAt (fun s => u s i) (-(components x x L i)) J t :=
      hasDerivWithinAt_pi.mp (hc.2 t ht) i
    simpa only [sub_self,zero_mul,add_zero] using!
      (hu.sub_const (u t i)).mul (show DifferentiableWithinAt ℝ (f i) J t from hw i).hasDerivWithinAt
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  have span (s : ℝ) (hz : c s ∈ (chart x).source) (w : Tangent M (c s)) :
      ∑ i, components x (c s) w i * f i s = g.g (c s) w (W s) := by
    have he := congrArg (fun z => g.g (c s) z (W s)) (coframe_span hz w)
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    exact he
  have h0 : c t ∈ (chart x).source := mem_extChartAt_source _
  simp only [neg_mul,Finset.sum_neg_distrib] at hs
  rw [span t h0 L] at hs
  refine hs.congr_of_eventuallyEq_of_mem ?_ ht
  · filter_upwards [(hc.1.continuousOn t ht) ((isOpen_extChartAt_source x).mem_nhds h0)] with s hz
    have he : components x (c s) (Y (c s)) = u t :=
      ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (span s hz (V s)).symm
      (by rw [← span s hz (Y (c s)),he])

theorem test_velocity (hc : geodesic g c J) (ht : t ∈ J)
    {U : Set M} (hu : IsOpen U) (hx : c t ∈ U)
    {W : TangentField M} (hw : VectorFieldOn M U W) :
    HasDerivWithinAt (fun s => g.g (c s) (velocity c J s) (W (c s)))
      (g.g (c t) (velocity c J t) (leviCivita g W (c t) (velocity c J t))) J t := by
  let x := c t
  let V := velocity c J
  let Y := Geometry.extend x (V t)
  let B := (chart x).source ∩ U
  have ho : IsOpen B := (isOpen_extChartAt_source x).inter hu
  have hm : x ∈ B := ⟨mem_extChartAt_source _,hx⟩
  have hy : VectorFieldOn M B Y := (extend_smooth x (V t)).mono inter_subset_left
  have hz : VectorFieldOn M B W := hw.mono inter_subset_right
  have h1 := frozen_difference hc ht (fun s => W (c s)) fun i =>
    (curve_scalar (ho.mem_nhds hm) (g.smooth B ho (coordField x i) W
      ((extend_smooth x (basis x i)).mono inter_subset_left) hz) hc ht).differentiableWithinAt
  have h2 := curve_scalar (ho.mem_nhds hm) (g.smooth B ho Y W hy hz) hc ht
  have h3 := compatible M g B ho Y Y W hy hy hz x hm
  have ey : Y x = V t := extend_self _ _
  unfold nabla at h3
  rw [ey] at h3
  have ha := h1.fun_add h2
  simp only [Y,x,V,sub_add_cancel] at ha
  change HasDerivWithinAt _ (-g.g x (leviCivita g Y x (V t)) (W x) +
    d (fun z => g.g z (Y z) (W z)) x (V t)) J t at ha
  rw [h3,neg_add_cancel_left] at ha
  exact ha

def energy (g : RiemannianMetric M) (c : ℝ → M) (s : ℝ) :=
  g.g (c s) (velocity c J s) (velocity c J s)

theorem energy_derivative (hc : geodesic g c J) (ht : t ∈ J) :
    HasDerivWithinAt (energy g c) 0 J t := by
  let V := velocity c J
  let x := c t
  have h1 := frozen_difference hc ht V fun i => by
    simp_rw [g.symm _ (coordField _ _ _) (V _)]
    exact (test_velocity hc ht (isOpen_extChartAt_source x) (mem_extChartAt_source _)
      (extend_smooth x (basis x i))).differentiableWithinAt
  have h2 := test_velocity hc ht (isOpen_extChartAt_source x) (mem_extChartAt_source _)
    (extend_smooth x (V t))
  have he := h1.fun_add h2
  simp only [V,x,g.symm _ (Geometry.extend _ _ _) (velocity _ _ _),
    g.symm _ (leviCivita _ _ _ _) (velocity _ _ _),sub_add_cancel,neg_add_cancel] at he
  exact he

theorem energy_constant (hc : geodesic g c J) (ht : t ∈ J) :
    energy g c t = energy g c 0 :=
  constant_of_derivWithin_zero (f := energy g c)
    (fun _ h => (energy_derivative hc h).differentiableWithinAt)
    (fun _ h => (energy_derivative hc (Ico_subset_Icc_self h)).derivWithin
      (unitUnique (Ico_subset_Icc_self h))) t ht

theorem propagate {S : Set ℝ} (hs : IsPreconnected S) (P : ℝ → Prop)
    (h : ∀ t ∈ S, ∀ᶠ s in 𝓝[S] t, P s ↔ P t)
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hp : P u) : P v := by
  have hc : ContinuousOn (fun t => decide (P t)) S := by
    intro t ht
    apply (continuousWithinAt_const (b := decide (P t))).congr_of_eventuallyEq
    · filter_upwards [h t ht] with s he
      simp only [he]
    · rfl
  have he := hs.constant hc hu hv
  simpa [hp] using he

section Uniqueness
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem unique_germ (F : V → V) (f k : ℝ → V) {a b : ℝ}
    (ht : t ∈ Icc a b) (he : f t = k t)
    (hF : ContDiffAt ℝ 1 F (f t))
    (hf : ∀ᶠ s in 𝓝[Icc a b] t, HasDerivWithinAt f (F (f s)) (Icc a b) s)
    (hk : ∀ᶠ s in 𝓝[Icc a b] t, HasDerivWithinAt k (F (k s)) (Icc a b) s) :
    f =ᶠ[𝓝[Icc a b] t] k := by
  obtain ⟨K,U,hu,hL⟩ := hF.exists_lipschitzOnWith
  have cf := (hf.self_of_nhdsWithin ht).continuousWithinAt
  have ck := (hk.self_of_nhdsWithin ht).continuousWithinAt
  obtain ⟨l,r,⟨hl,hr⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp ((hf.and hk).and
      ((cf.eventually (show ∀ᶠ z in 𝓝 (f t), z ∈ U from hu)).and
       (ck.eventually (show ∀ᶠ z in 𝓝 (k t), z ∈ U by rwa [← he])))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hl hr)] with s hs h
  have aux (z : ℝ) (hz : z ∈ uIcc t s) :=
    hh ((ordConnected_Ioo.uIcc_subset (show t ∈ Ioo l r from ⟨hl,hr⟩) h) hz)
      ((ordConnected_Icc.uIcc_subset ht hs) hz)
  rcases le_total t s with hts | hst
  · rw [uIcc_of_le hts] at aux
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => U)
      (a := t) (b := s) (f := f) (g := k) (fun _ _ => hL)
      (fun z hz => (aux z hz).1.1.continuousWithinAt.mono (Icc_subset_Icc ht.1 hs.2))
      (fun z hz => ((aux z (Ico_subset_Icc_self hz)).1.1.mono
        (Icc_subset_Icc ht.1 hs.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hz))
      (fun z hz => (aux z (Ico_subset_Icc_self hz)).2.1)
      (fun z hz => (aux z hz).1.2.continuousWithinAt.mono (Icc_subset_Icc ht.1 hs.2))
      (fun z hz => ((aux z (Ico_subset_Icc_self hz)).1.2.mono
        (Icc_subset_Icc ht.1 hs.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hz))
      (fun z hz => (aux z (Ico_subset_Icc_self hz)).2.2) he (right_mem_Icc.mpr hts)
  · rw [uIcc_of_ge hst] at aux
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => U)
      (a := s) (b := t) (f := f) (g := k) (fun _ _ => hL)
      (fun z hz => (aux z hz).1.1.continuousWithinAt.mono (Icc_subset_Icc hs.1 ht.2))
      (fun z hz => ((aux z (Ioc_subset_Icc_self hz)).1.1.mono
        (Icc_subset_Icc hs.1 ht.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hz))
      (fun z hz => (aux z (Ioc_subset_Icc_self hz)).2.1)
      (fun z hz => (aux z hz).1.2.continuousWithinAt.mono (Icc_subset_Icc hs.1 ht.2))
      (fun z hz => ((aux z (Ioc_subset_Icc_self hz)).1.2.mono
        (Icc_subset_Icc hs.1 ht.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hz))
      (fun z hz => (aux z (Ioc_subset_Icc_self hz)).2.2) he (left_mem_Icc.mpr hst)
end Uniqueness

section LocalFlow
open D13Unified D13Unified.Ch06.StateDerivative D13Unified.Ch11.Flow
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Partial flow for a smooth vector field on an open chart domain. -/
theorem chart_flow (F : V → V) (D : Set V) (ho : IsOpen D)
    (hs : ContDiffOn ℝ ∞ F D) (z : V) (hz : z ∈ D) :
    ∃ (Φ : ℝ → V → V) (T : Set ℝ) (U : Set V), T ∈ 𝓝 0 ∧ U ∈ 𝓝 z ∧
      ∀ w ∈ U, Φ 0 w = w ∧ ∀ s ∈ T, Φ s w ∈ D ∧
        HasDerivAt (fun r => Φ r w) (F (Φ s w)) s ∧ ContDiffAt ℝ ∞ (Φ s) w := by
  let B : AutonomousODE V := ⟨D,ho,D.domRestrict F,continuousOn_iff_continuous_domRestrict.mp hs.continuousOn⟩
  have eq : EqOn B.eval F D := by
    intro x hx
    change Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue B x = _
    rw [Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue,
      dite_eq_left (show x ∈ B.domain from hx)]
    rfl
  have hB : ContDiffOn ℝ ∞ B.eval B.domain := hs.congr eq
  have h1 : ContDiffOn ℝ 1 B.eval B.domain := hB.of_le (by simp)
  obtain ⟨hop,_,hm⟩ := flow_regularity 1 le_rfl B (by simpa using! h1)
  have h0 := (flow_zero B h1 z hz).1
  obtain ⟨T,hT,U,hU,hsub⟩ := mem_prod_iff.mp (show flowDomain B ∈ 𝓝 (0:ℝ) ×ˢ 𝓝 z by
    rw [← nhds_prod_eq]; exact hop.mem_nhds h0)
  refine ⟨flow B,T,U,hT,hU,?_⟩
  intro w hw
  have hw' : w ∈ B.domain := (hsub (show ((0:ℝ),w) ∈ T ×ˢ U from ⟨mem_of_mem_nhds hT,hw⟩)).1
  refine ⟨(flow_zero B h1 w hw').2,?_⟩
  intro s h
  have hp : (s,w) ∈ flowDomain B := hsub ⟨h,hw⟩
  have hmem : flow B s w ∈ D := hm (s,w) hp
  refine ⟨hmem,?_,?_⟩
  · have hd := (flow_ivp B h1 hw').1.2.2 s hp.2
    rw [AutonomousODE.toODE_eval,eq hmem] at hd
    exact hd
  · apply contDiffAt_infty.mpr
    intro n
    have hh := (flow_regularity (n+1) (Nat.succ_pos _) B
      (contDiffOn_infty.mp hB _)).2.1.contDiffAt (hop.mem_nhds hp)
    exact ((hh.comp w (f := fun x => (s,x)) (contDiffAt_const.prodMk contDiffAt_id))).of_le
      (by exact_mod_cast Nat.le_succ n)
end LocalFlow

structure Gauge (g : RiemannianMetric M) where
  a : M
  b : ∀ x, Frame M x
  smooth : FrameOn M (chart a).source b
  ortho : ∀ x, orthonormal g x (b x)

def gaugeAt (g : RiemannianMetric M) (x : M) : Gauge g :=
  ⟨x, (chart_orthonormal_frame g x).choose,
    (chart_orthonormal_frame g x).choose_spec.1,(chart_orthonormal_frame g x).choose_spec.2⟩

abbrev State (M : Manifold) := M × X M
abbrev Flat (M : Manifold) := X M × X M

namespace Gauge
variable (B : Gauge g)
abbrev src := (chart B.a).source
abbrev tgt := (chart B.a).target
def code (p : State M) : Flat M := (chart B.a p.1,(B.b p.1).equivFun p.2)
def read (p : Flat M) : State M := ((chart B.a).symm p.1,
  (B.b ((chart B.a).symm p.1)).equivFun.symm p.2)

theorem read_code {p : State M} (hp : p.1 ∈ B.src) : B.read (B.code p) = p := by
  rcases p with ⟨x,v⟩
  change x ∈ (chart B.a).source at hp
  unfold read code
  dsimp only
  rw [(chart B.a).left_inv hp]
  exact Prod.ext rfl ((B.b x).equivFun.symm_apply_apply v)

theorem code_read {p : Flat M} (hp : p.1 ∈ B.tgt) : B.code (B.read p) = p :=
  Prod.ext ((chart B.a).right_inv hp) ((B.b _).equivFun.apply_symm_apply _)

theorem coeff_eq (x : M) (v : X M) (i : Fin M.dim) :
    (B.b x).equivFun v i = g.g x v (B.b x i) := by
  have h (j) : g.g x (B.b x j) (B.b x i) = if j = i then 1 else 0 := by
    change gram g x (B.b x) j i = _
    rw [show gram g x (B.b x) = 1 from B.ortho x,Matrix.one_apply]
  have he := congrArg (fun z => g.g x z (B.b x i)) ((B.b x).sum_repr v)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact he

def rhs (p : Flat M) : Flat M :=
  let z := (chart B.a).symm p.1
  (fun i => ∑ j, p.2 j * coframe B.a i z (B.b z j),
   fun i => ∑ j, ∑ k, p.2 j * (p.2 k * g.g z (B.b z j)
      (leviCivita g (fun u => B.b u i) z (B.b z k))))

theorem rhs_code (x : M) (v : X M) (hx : x ∈ B.src) :
    B.rhs (B.code (x,v)) =
      (components B.a x v, fun i => g.g x v (leviCivita g (fun u => B.b u i) x v)) := by
  dsimp only [rhs,code]
  rw [(chart B.a).left_inv hx]
  apply Prod.ext
  · funext i
    have he := congrArg (coframe B.a i x) ((B.b x).sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he
  · funext i
    let L := leviLinear g (diff_of_smooth (isOpen_extChartAt_source B.a) hx (B.smooth i))
    have aux (w : Tangent M x) :
        ∑ k, (B.b x).equivFun v k * g.g x w (L (B.b x k)) = g.g x w (L v) := by
      have he := congrArg (fun z => g.g x w (L z)) ((B.b x).sum_repr v)
      simp only [map_sum,map_smul,smul_eq_mul] at he
      exact he
    change (∑ j, ∑ k, (B.b x).equivFun v j *
      ((B.b x).equivFun v k * g.g x (B.b x j) (L (B.b x k)))) = g.g x v (L v)
    simp only [← Finset.mul_sum,aux]
    have he := congrArg (fun z => g.g x z (L v)) ((B.b x).sum_repr v)
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at he
    exact he

theorem scalar_chart (cl : Closed M) {f : M → ℝ} (hf : ScalarOn M B.src f)
    {p : X M} (hp : p ∈ B.tgt) :
    ContDiffAt ℝ ∞ (fun q => f ((chart B.a).symm q)) p := by
  have hx := (chart B.a).map_target hp
  have hm := target_nhds cl B.a _ hx
  rw [(chart B.a).right_inv hp] at hm
  exact contMDiffAt_iff_contDiffAt.mp
    ((hf.contMDiffAt ((isOpen_extChartAt_source B.a).mem_nhds hx)).comp p
      ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) B.a).contMDiffAt hm))

theorem smooth_rhs (cl : Closed M) (p : Flat M) (hp : p.1 ∈ B.tgt) :
    ContDiffAt ℝ ∞ B.rhs p := by
  have ho := isOpen_extChartAt_source (I := M.model) B.a
  have hw (i : Fin M.dim) : ContDiffAt ℝ ∞ (fun q : Flat M => q.2 i) p := by fun_prop
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply ContDiffAt.sum
    intro j _
    exact (hw j).mul ((B.scalar_chart cl (coframe_smooth i _ ho (Subset.refl _) _
      (B.smooth j)) hp).comp p (f := Prod.fst) contDiffAt_fst)
  · apply contDiffAt_pi.mpr
    intro i
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro k _
    exact (hw j).mul ((hw k).mul ((B.scalar_chart cl (g.smooth _ ho _ _
      (B.smooth j) (nabla_smooth g ho (B.smooth k) (B.smooth i))) hp).comp p
        (f := Prod.fst) contDiffAt_fst))

end Gauge

structure Trajectory (g : RiemannianMetric M) (p : ℝ → State M) : Prop where
  base : ContinuousOn (fun s => (p s).1) J
  ode : ∀ (B : Gauge g) (s : ℝ), s ∈ J → (p s).1 ∈ B.src →
    HasDerivWithinAt (fun r => B.code (p r)) (B.rhs (B.code (p s))) J s

def liftPath (c : ℝ → M) (s : ℝ) : State M := (c s,velocity c J s)

theorem lift_trajectory (hc : geodesic g c J) : Trajectory g (liftPath c) := by
  refine ⟨hc.1.continuousOn,?_⟩
  intro B s hs hx
  change c s ∈ B.src at hx
  erw [liftPath,B.rhs_code _ (velocity c J s) hx]
  have ha := (contMDiffAt_extChartAt' (I := M.model) (n := ∞)
    (x := B.a) (by simpa only [extChartAt_source] using hx)).mdifferentiableAt (by simp)
  have hb := (hc.1 s hs).mdifferentiableWithinAt (by simp)
  have hd := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (ha.comp_mdifferentiableWithinAt s hb)).hasDerivWithinAt
  have he := mfderiv_comp_mfderivWithin s ha hb (unitUnique hs).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hh : derivWithin (chart B.a ∘ c) J s = components B.a (c s) (velocity c J s) :=
    congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ,X M) ((chart B.a ∘ c) s) =>
      @id (X M) (D (1:ℝ))) he
  change HasDerivWithinAt (chart B.a ∘ c) (derivWithin (chart B.a ∘ c) J s) J s at hd
  rw [hh] at hd
  refine hd.prodMk (hasDerivWithinAt_pi.mpr ?_)
  intro i
  change HasDerivWithinAt (fun r => (B.b (c r)).equivFun (velocity c J r) i) _ J s
  refine (test_velocity hc hs (isOpen_extChartAt_source _) hx (B.smooth i)).congr_of_mem ?_ hs
  exact fun r _ => B.coeff_eq (c r) (velocity c J r) i

def dilate (k : ℝ) (p : State M) : State M := (p.1,k • p.2)

theorem Trajectory.affine {p : ℝ → State M} (hp : Trajectory g p) (k l : ℝ)
    (h : MapsTo (fun r => k*r+l) J J) :
    Trajectory g (fun r => dilate k (p (k*r+l))) := by
  have hf (s : ℝ) : HasDerivAt (fun r => k*r+l) k s := by
    simpa using ((hasDerivAt_id' s).const_mul k).add_const l
  refine ⟨hp.base.comp (fun s _ => (hf s).continuousAt.continuousWithinAt) h,?_⟩
  intro B s hs hx
  let f := fun r => k*r+l
  let q := fun r => B.code (p (f r))
  have hd : HasDerivWithinAt q (k • B.rhs (q s)) J s :=
    (hp.ode B (k*s+l) (h hs) hx).scomp s (h := fun r => k*r+l) (hf s).hasDerivWithinAt h
  have he (r : ℝ) : B.code (dilate k (p (k*r+l))) = ((q r).1,k • (q r).2) := by
    refine Prod.ext rfl ?_
    exact map_smul (B.b _).equivFun k _
  simp_rw [he]
  have hh : B.rhs ((q s).1,k • (q s).2) =
      ((k • B.rhs (q s)).1,k • (k • B.rhs (q s)).2) := by
    ext i <;> simp only [Gauge.rhs,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Prod.smul_snd,
      Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro j _
    · ring
    · apply Finset.sum_congr rfl
      intro m _
      ring
  rw [hh]
  let R := (ContinuousLinearMap.fst ℝ (X M) (X M)).prod (k • ContinuousLinearMap.snd ℝ (X M) (X M))
  exact R.hasFDerivAt.comp_hasDerivWithinAt s hd

theorem eventually_different {α β : Type} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f k : α → β} {x y : β} (hf : Tendsto f l (𝓝 x))
    (hk : Tendsto k l (𝓝 y)) (h : x ≠ y) : ∀ᶠ r in l, f r ≠ k r := by
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation h
  filter_upwards [hf (hu.mem_nhds hx),hk (hv.mem_nhds hy)] with s hs hr he
  exact Set.disjoint_left.mp hd hs (he.symm ▸ hr)

namespace Trajectory
variable {p q : ℝ → State M}

theorem in_chart (hp : Trajectory g p) (B : Gauge g) (ht : t ∈ J)
    (hx : (p t).1 ∈ B.src) : ∀ᶠ s in 𝓝[J] t, (p s).1 ∈ B.src :=
  hp.base t ht ((isOpen_extChartAt_source B.a).mem_nhds hx)

theorem unique (cl : Closed M) (hp : Trajectory g p) (hq : Trajectory g q)
    (h : p 0 = q 0) : EqOn p q J := by
  intro v hv
  refine propagate isPreconnected_Icc (fun s => p s = q s) ?_
    (left_mem_Icc.mpr zero_le_one) hv h
  intro s hs
  by_cases hb : (p s).1 = (q s).1
  · let B := gaugeAt g (p s).1
    have hx : (p s).1 ∈ B.src := mem_extChartAt_source _
    have hy : (q s).1 ∈ B.src := hb ▸ hx
    have hu := hp.in_chart B hs hx
    have hw := hq.in_chart B hs hy
    by_cases he : p s = q s
    · have ha := unique_germ B.rhs (fun r => B.code (p r)) (fun r => B.code (q r))
        hs (congrArg B.code he) ((B.smooth_rhs cl _ ((chart B.a).map_source hx)).of_le (by simp))
        ((eventually_mem_nhdsWithin.and hu).mono fun r hr => hp.ode B r hr.1 hr.2)
        ((eventually_mem_nhdsWithin.and hw).mono fun r hr => hq.ode B r hr.1 hr.2)
      filter_upwards [ha,hu,hw] with r hr hrp hrq
      exact iff_of_true ((B.read_code hrp).symm.trans
        ((congrArg B.read hr).trans (B.read_code hrq))) he
    · have hn : B.code (p s) ≠ B.code (q s) := fun e =>
        he ((B.read_code hx).symm.trans ((congrArg B.read e).trans (B.read_code hy)))
      filter_upwards [eventually_different (hp.ode B s hs hx).continuousWithinAt
        (hq.ode B s hs hy).continuousWithinAt hn] with r hr
      exact iff_of_false (fun e => hr (congrArg B.code e)) he
  · filter_upwards [eventually_different (hp.base s hs) (hq.base s hs) hb] with r hr
    exact iff_of_false (fun e => hr (congrArg Prod.fst e)) (fun e => hb (congrArg Prod.fst e))
end Trajectory

theorem path_exists (y : M) (v : X M) (hv : v ∈ (N.e y).source) :
    ∃ c : ℝ → M, geodesic A.g c J ∧ liftPath c 0 = (y,v) ∧ c 1 = N.e y v := by
  obtain ⟨c,hc,⟨h,hv'⟩,he⟩ := N.exp y v hv
  refine ⟨c,hc,Prod.ext h ?_,he⟩
  have aux {x z : M} (h' : x = z) (w : Tangent M x) :
      (show X M from (show Tangent M z from h' ▸ w)) = (show X M from w) := by
    subst z
    rfl
  exact (aux h _).symm.trans hv'

theorem endpoint (p : ℝ → State M) (hp : Trajectory A.g p)
    (y : M) (v : X M) (hv : v ∈ (N.e y).source) (he : p 0 = (y,v)) :
    N.e y v = (p 1).1 := by
  obtain ⟨c,hc,h0,h1⟩ := path_exists N y v hv
  exact h1.symm.trans (congrArg Prod.fst ((lift_trajectory hc).unique A.closed hp
    (h0.trans he.symm) (right_mem_Icc.mpr zero_le_one)))

theorem zero_mem (y : M) : 0 ∈ (N.e y).source :=
  normal_mem N (by change Real.sqrt (A.g.g y (0 : Tangent M y) 0) < r₀; simpa using N.pos)

theorem center_eq (y : M) : N.e y 0 = y := by
  obtain ⟨c,hc,h0,_⟩ := path_exists N y 0 (zero_mem N y)
  have hp := (lift_trajectory hc).affine 0 0 (by intro s _; simp [Geometry.unitInterval])
  have he := endpoint N _ hp y 0 (zero_mem N y) (by simp [h0,dilate])
  simpa [h0,dilate] using he

theorem symmetry (x y : M) (h : tube A N x y) : tube A N y x ∧
    radius A.g y ((N.e y).symm x) = radius A.g x ((N.e x).symm y) := by
  let v := (N.e y).symm x
  obtain ⟨c,hc,h0,h1⟩ := path_exists N y v ((N.e y).map_target h.1)
  have he : c 1 = x := h1.trans ((N.e y).right_inv h.1)
  let w := -(liftPath c 1).2
  have hr : radius A.g x w = radius A.g y v := by
    let e := fun p : State M => A.g.g p.1 p.2 p.2
    have ee : e (liftPath c 1) = e (liftPath c 0) :=
      energy_constant hc (right_mem_Icc.mpr zero_le_one)
    rw [h0] at ee
    unfold radius
    rw [← he]
    change Real.sqrt (A.g.g (c 1) (-velocity c J 1) (-velocity c J 1)) = _
    simp only [map_neg,LinearMap.neg_apply,neg_neg]
    exact congrArg Real.sqrt ee
  have hp := (lift_trajectory hc).affine (-1) 1 (by
    intro s hs
    change 0 ≤ s ∧ s ≤ 1 at hs
    change 0 ≤ -1*s+1 ∧ -1*s+1 ≤ 1
    constructor <;> linarith)
  have hm := normal_mem N (y := x) (v := w) (hr.trans_lt h.2)
  have hw : N.e x w = y := by
    have ee := endpoint N _ hp x w hm (by
      simp only [mul_zero,zero_add,dilate,neg_one_smul]
      exact Prod.ext he rfl)
    simpa only [mul_one,neg_add_cancel,dilate,h0] using ee
  have hl : (N.e x).symm y = w := hw ▸ (N.e x).left_inv hm
  refine ⟨⟨hw ▸ (N.e x).map_source hm,?_⟩,?_⟩
  · rw [hl]
    exact hr.trans_lt h.2
  · rw [hl]
    exact hr.symm

theorem radial_path (y : M) (v : X M) (hc : geodesic A.g c J)
    (h0 : liftPath c 0 = (y,v)) (s : ℝ) (hs : s ∈ J) (hm : s • v ∈ (N.e y).source) :
    N.e y (s • v) = c s := by
  have hp := (lift_trajectory hc).affine s 0 (by
    intro r hr
    simp only [add_zero]
    exact ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_left hr.1 hs.2).trans hr.2⟩)
  simpa only [mul_one,add_zero,dilate,liftPath] using
    endpoint N _ hp y (s • v) hm (by simp [dilate,h0])

theorem derivative_zero_small (y : M) (v : X M) (hv : v ∈ (N.e y).source) :
    (show X M from mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0 v) = v := by
  obtain ⟨c,hc,h0,_⟩ := path_exists N y v hv
  let f : ℝ → X M := fun s => s • v
  have hf : HasDerivAt f v 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hz : f 0 = 0 := zero_smul _ _
  have hj : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have he : N.e y ∘ f =ᶠ[𝓝[J] 0] c := by
    have hm : f 0 ∈ (N.e y).source := hz.symm ▸ zero_mem N y
    filter_upwards [self_mem_nhdsWithin, hf.continuousAt.continuousWithinAt
      ((N.e y).open_source.mem_nhds hm)] with s hs h
    exact radial_path N y v hc h0 s hs h
  have hf' := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
    (hf.differentiableAt.differentiableWithinAt (s := J))
  have ha := mfderiv_comp_mfderivWithin_of_eq
    ((normal_differentiable N y).mdifferentiableAt (zero_mem N y)) hf'
    (unitUnique hj).uniqueMDiffWithinAt hz
  rw [mfderivWithin_eq_fderivWithin] at ha
  have hb := he.mfderivWithin_eq_of_mem (I := 𝓘(ℝ,ℝ)) (I' := M.model) hj
  have hw : fderivWithin ℝ f J 0 1 = v := hf.hasDerivWithinAt.derivWithin (unitUnique hj)
  let D : X M →L[ℝ] X M := mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0
  have hd : D (fderivWithin ℝ f J 0 1) = (liftPath c 0).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) (0:ℝ) →L[ℝ] TangentSpace M.model ((N.e y ∘ f) 0) =>
      @id (X M) (L (1:ℝ))) (ha.symm.trans hb)
  rw [hw,h0] at hd
  exact hd

theorem derivative_zero (y : M) (v : X M) :
    (show X M from mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0 v) = v := by
  have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, s • v ∈ (N.e y).source :=
    (continuous_id.smul (continuous_const (y := v))).continuousWithinAt
      ((N.e y).open_source.mem_nhds (by simpa using zero_mem N y))
  obtain ⟨s,hs,he⟩ := (eventually_mem_nhdsWithin.and hm).exists
  let D : X M →L[ℝ] X M := mfderiv 𝓘(ℝ, X M) M.model (N.e y) 0
  have h : D (s • v) = s • v := derivative_zero_small N y _ he
  rw [map_smul] at h
  exact (smul_right_injective (X M) (ne_of_gt (show 0 < s from hs))) h

theorem follow_chart (cl : Closed M) {p : ℝ → State M} (hp : Trajectory g p)
    (B : Gauge g) (k : ℝ → Flat M) {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (hk : ∀ r ∈ uIcc u v, (k r).1 ∈ B.tgt ∧ HasDerivAt k (B.rhs (k r)) r)
    (h0 : (p u).1 ∈ B.src) (he : B.code (p u) = k u) :
    (p v).1 ∈ B.src ∧ B.code (p v) = k v := by
  let S := uIcc u v
  have hsub : S ⊆ J := ordConnected_Icc.uIcc_subset hu hv
  refine propagate isPreconnected_Icc (fun r => (p r).1 ∈ B.src ∧ B.code (p r) = k r)
    ?_ (left_mem_uIcc) (right_mem_uIcc) ⟨h0,he⟩
  intro s hs
  have hj := hsub hs
  have hb := (hp.base s hj).mono hsub
  have hc := (hk s hs).2.continuousAt
  by_cases hx : (p s).1 ∈ B.src
  · have hw := (hp.in_chart B hj hx).filter_mono (nhdsWithin_mono s hsub)
    by_cases ha : B.code (p s) = k s
    · have hf := unique_germ B.rhs (B.code ∘ p) k hs ha
        ((B.smooth_rhs cl _ ((chart B.a).map_source hx)).of_le (by simp))
        ((eventually_mem_nhdsWithin.and hw).mono fun r hr =>
          (hp.ode B r (hsub hr.1) hr.2).mono hsub)
        (eventually_mem_nhdsWithin.mono fun r hr => (hk r hr).2.hasDerivWithinAt)
      filter_upwards [hw,hf] with r hr her
      exact iff_of_true ⟨hr,her⟩ ⟨hx,ha⟩
    · filter_upwards [eventually_different ((hp.ode B s hj hx).continuousWithinAt.mono hsub)
        hc.continuousWithinAt ha] with r hr
      exact iff_of_false (fun e => hr e.2) (fun e => ha e.2)
  · have hn : (p s).1 ≠ (chart B.a).symm (k s).1 := fun e =>
      hx (e.symm ▸ (chart B.a).map_target (hk s hs).1)
    have hl := (continuousAt_extChartAt_symm'' (hk s hs).1).comp
      (f := fun r => (k r).1) hc.fst
    filter_upwards [eventually_different hb hl.continuousWithinAt hn] with r hr
    apply iff_of_false _ (fun e => hx e.1)
    rintro ⟨hrx,hrk⟩
    apply hr
    change (p r).1 = (chart B.a).symm (k r).1
    rw [← hrk]
    exact ((chart B.a).left_inv hrx).symm

theorem Gauge.open_tgt (B : Gauge g) (cl : Closed M) : IsOpen B.tgt := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h := target_nhds cl B.a _ ((chart B.a).map_target hz)
  rwa [(chart B.a).right_inv hz] at h

/-- For times near a fixed time, all trajectories starting in a neighborhood
of the indicated phase agree with a single smooth time map. -/
theorem short_step (cl : Closed M) (B : Gauge g) (z : Flat M) (hz : z.1 ∈ B.tgt)
    (τ : ℝ) : ∃ T ∈ 𝓝 τ, ∃ U ∈ 𝓝 z, ∀ s ∈ T, ∀ r ∈ T, s ∈ J → r ∈ J →
      ∃ F : Flat M → Flat M, (∀ w ∈ U, ContDiffAt ℝ ∞ F w) ∧
        ∀ p : ℝ → State M, Trajectory g p → (p s).1 ∈ B.src → B.code (p s) ∈ U →
          (p r).1 ∈ B.src ∧ B.code (p r) = F (B.code (p s)) := by
  let D : Set (Flat M) := {w | w.1 ∈ B.tgt}
  have ho : IsOpen D := (B.open_tgt cl).preimage continuous_fst
  obtain ⟨Φ,W,U,hW,hU,hΦ⟩ := chart_flow B.rhs D ho
    (fun q hq => (B.smooth_rhs cl q hq).contDiffWithinAt) z hz
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ,τ), p.1 - p.2 ∈ W :=
    (continuousAt_fst.sub continuousAt_snd) (by simpa using hW)
  rw [nhds_prod_eq] at h
  obtain ⟨T₁,h₁,T₂,h₂,hh⟩ := mem_prod_iff.mp h
  obtain ⟨l,b,ht,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem h₁ h₂)
  refine ⟨Ioo l b,Ioo_mem_nhds ht.1 ht.2,U,hU,?_⟩
  intro s hs r hr hsj hrj
  have hd (t) (ht : t ∈ uIcc s r) : t-s ∈ W :=
    hh (show (t,s) ∈ T₁ ×ˢ T₂ from ⟨(H (ordConnected_Ioo.uIcc_subset hs hr ht)).1,(H hs).2⟩)
  refine ⟨Φ (r-s),fun w hw => ((hΦ w hw).2 _ (hd _ right_mem_uIcc)).2.2,?_⟩
  intro p hp hx hu
  let w := B.code (p s)
  refine follow_chart cl hp B (fun t => Φ (t-s) w) hsj hrj ?_ hx ?_
  · intro t ht
    obtain ⟨hm,he,_⟩ := (hΦ w hu).2 _ (hd t ht)
    refine ⟨hm,?_⟩
    simpa only [Function.comp_def,one_smul] using!
      he.scomp t ((hasDerivAt_id' t).sub_const s)
  · rw [sub_self,(hΦ w hu).1]

structure Regular (g : RiemannianMetric M) (f : Flat M → State M) (z : Flat M) : Prop where
  base : ContMDiffAt 𝓘(ℝ, Flat M) M.model ∞ (fun q => (f q).1) z
  coords : ∀ B : Gauge g, (f z).1 ∈ B.src → ContDiffAt ℝ ∞ (B.code ∘ f) z

theorem regular_of_chart (cl : Closed M) (f : Flat M → State M) (z : Flat M)
    (B : Gauge g) (hm : ∀ᶠ q in 𝓝 z, (f q).1 ∈ B.src)
    (hc : ContDiffAt ℝ ∞ (B.code ∘ f) z) : Regular g f z := by
  have hx := hm.self_of_nhds
  have hbase : ContMDiffAt 𝓘(ℝ, Flat M) M.model ∞ (fun q => (f q).1) z := by
    have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) B.a).contMDiffAt
      (target_nhds cl B.a _ hx)
    have h1 : ContDiffAt ℝ ∞ (fun q => chart B.a (f q).1) z := hc.fst
    apply (hi.comp z (f := fun q => chart B.a (f q).1)
      (contMDiffAt_iff_contDiffAt.mpr h1)).congr_of_eventuallyEq
    exact hm.mono fun q hq => ((chart B.a).left_inv hq).symm
  refine ⟨hbase,?_⟩
  intro C hy
  have h1 : ContDiffAt ℝ ∞ (fun q => chart C.a (f q).1) z :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := M.model)
      (x := C.a) (n := ∞) (by simpa only [extChartAt_source] using hy)).comp z hbase)
  refine h1.prodMk (contDiffAt_pi.mpr ?_)
  intro i
  let w := fun q => (B.code (f q)).2
  have hw : ContDiffAt ℝ ∞ w z := hc.snd
  let h := fun j q => g.g (f q).1 (B.b (f q).1 j) (C.b (f q).1 i)
  have hh (j) : ContDiffAt ℝ ∞ (h j) z := by
    have ho := (isOpen_extChartAt_source (I := M.model) B.a).inter
      (isOpen_extChartAt_source (I := M.model) C.a)
    have hs := g.smooth _ ho _ _ ((B.smooth j).mono inter_subset_left)
      ((C.smooth i).mono inter_subset_right)
    exact contMDiffAt_iff_contDiffAt.mp
      ((hs.contMDiffAt (ho.mem_nhds ⟨hx,hy⟩)).comp z hbase)
  have hs : ContDiffAt ℝ ∞ (fun q => ∑ j, w q j * h j q) z :=
    ContDiffAt.sum fun j _ => ((contDiffAt_pi.mp hw j).mul (hh j))
  apply hs.congr_of_eventuallyEq
  exact Eventually.of_forall fun q => by
    have he := congrArg (fun v => g.g (f q).1 v (C.b (f q).1 i))
      ((B.b (f q).1).sum_repr (f q).2)
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    exact (C.coeff_eq _ _ i).trans he.symm

/-- A family may be defined arbitrarily away from the distinguished parameter.
Only nearby parameters must represent geodesics. -/
theorem propagate_regular (cl : Closed M) (P : Flat M → ℝ → State M) (z : Flat M)
    (ht : ∀ᶠ q in 𝓝 z, Trajectory g (P q)) (h0 : Regular g (fun q => P q 0) z) :
    Regular g (fun q => P q 1) z := by
  let R := fun s => Regular g (fun q => P q s) z
  refine propagate isPreconnected_Icc R ?_ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) h0
  intro s hs
  let B := gaugeAt g (P z s).1
  have hx : (P z s).1 ∈ B.src := mem_extChartAt_source _
  obtain ⟨T,hT,U,hU,he⟩ := short_step cl B (B.code (P z s)) ((chart B.a).map_source hx) s
  have hp := ht.self_of_nhds
  have hn : ∀ᶠ u in 𝓝[J] s, u ∈ T ∧ (P z u).1 ∈ B.src ∧ B.code (P z u) ∈ U :=
    (show ∀ᶠ u in 𝓝[J] s, u ∈ T from mem_nhdsWithin_of_mem_nhds hT).and
      ((hp.in_chart B hs hx).and ((hp.ode B s hs hx).continuousWithinAt.eventually
        (show ∀ᶠ w in 𝓝 (B.code (P z s)), w ∈ U from hU)))
  have step (u v : ℝ) (hu : u ∈ J) (hv : v ∈ J)
      (h : u ∈ T ∧ (P z u).1 ∈ B.src ∧ B.code (P z u) ∈ U)
      (hU' : U ∈ 𝓝 (B.code (P z u))) (hv' : v ∈ T) (hr : R u) : R v := by
    obtain ⟨F,hf,hf'⟩ := he u h.1 v hv' hu hv
    have hw := hr.coords B h.2.1
    have hm : ∀ᶠ q in 𝓝 z, (P q v).1 ∈ B.src ∧ B.code (P q v) = F (B.code (P q u)) := by
      filter_upwards [ht,hr.base.continuousAt ((isOpen_extChartAt_source B.a).mem_nhds h.2.1),
        hw.continuousAt hU'] with q hq h1 h2
      exact hf' (P q) hq h1 h2
    exact regular_of_chart cl _ z B (hm.mono fun q hq => hq.1)
      (((hf _ h.2.2).comp z (f := B.code ∘ fun q => P q u) hw).congr_of_eventuallyEq
        (hm.mono fun q hq => hq.2))
  have hi : ∀ᶠ u in 𝓝[J] s, U ∈ 𝓝 (B.code (P z u)) :=
    (hp.ode B s hs hx).continuousWithinAt.eventually (eventually_eventually_nhds.mpr hU)
  filter_upwards [hn,hi,self_mem_nhdsWithin] with u hu hi' hu'
  exact ⟨step u s hu' hs hu hi' (mem_of_mem_nhds hT),
    step s u hs hu' (hn.self_of_nhdsWithin hs) hU hu.1⟩

theorem chart_family (B : Gauge A.g) (z : Flat M) (hz : z.1 ∈ B.tgt)
    (hv : sizeVector (M := M) z.2 < N.R) :
    ContMDiffAt 𝓘(ℝ, Flat M) M.model ∞ (fun q : Flat M =>
      centeredExp A N B.b ((chart B.a).symm q.1,q.2)) z := by
  have hex (q : Flat M) : ∃ p : ℝ → State M, p 0 = B.read q ∧
      (sizeVector (M := M) q.2 < N.R →
        Trajectory A.g p ∧ (p 1).1 = centeredExp A N B.b ((chart B.a).symm q.1,q.2)) := by
    by_cases h : sizeVector (M := M) q.2 < N.R
    · let y := (chart B.a).symm q.1
      let v : X M := (B.b y).equivFun.symm q.2
      have hm : v ∈ (N.e y).source := by
        rw [N.source]
        exact (radius_frame A.g y (B.ortho y) q.2).trans_lt h
      obtain ⟨c,hc,h0,h1⟩ := path_exists N y v hm
      exact ⟨liftPath c,h0,fun _ => ⟨lift_trajectory hc,h1⟩⟩
    exact ⟨fun _ => B.read q,rfl,fun h' => (h h').elim⟩
  choose P h0 he using hex
  have hm : ∀ᶠ q : Flat M in 𝓝 z, q.1 ∈ B.tgt :=
    continuousAt_fst ((B.open_tgt A.closed).mem_nhds hz)
  have cs : Continuous (sizeVector (M := M)) := by unfold sizeVector; fun_prop
  have hr : ∀ᶠ q : Flat M in 𝓝 z, sizeVector (M := M) q.2 < N.R :=
    (cs.continuousAt.comp (f := Prod.snd) continuousAt_snd) (gt_mem_nhds hv)
  have hreg : Regular A.g (fun q => P q 0) z := by
    apply regular_of_chart A.closed _ _ B
    · filter_upwards [hm] with q hq
      rw [h0]
      exact (chart B.a).map_target hq
    · apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hm] with q hq
      exact (congrArg B.code (h0 q)).trans (B.code_read hq)
  have hf := propagate_regular A.closed P z (hr.mono fun q hq => (he q hq).1) hreg
  exact hf.base.congr_of_eventuallyEq (hr.mono fun q hq => (he q hq).2.symm)

theorem joint_exp : Joint N := by
  intro a b hb ho p hx hv
  let B : Gauge A.g := ⟨a,b,hb,ho⟩
  let z : Flat M := (chart a p.1,p.2)
  let f := fun q : Flat M => centeredExp A N b ((chart a).symm q.1,q.2)
  have hf : ContMDiffAt 𝓘(ℝ, Flat M) M.model ∞ f z :=
    chart_family N B z ((chart a).map_source hx) hv
  constructor
  · have hu : ContinuousAt (fun q : M × X M => (chart a q.1,q.2)) p :=
      ((continuousAt_extChartAt' hx).comp (f := Prod.fst) continuousAt_fst).prodMk
        continuousAt_snd
    apply (hf.continuousAt.comp (f := fun q : M × X M => (chart a q.1,q.2)) hu).congr
    filter_upwards [continuousAt_fst ((isOpen_extChartAt_source a).mem_nhds hx)] with q hq
    simp only [Function.comp_apply,f,(chart a).left_inv hq]
  · intro d hd
    have hm : f z ∈ (chart d).source := by
      simpa only [f,z,(chart a).left_inv hx,Prod.mk.eta] using hd
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := M.model)
      (x := d) (n := ∞) (by simpa only [extChartAt_source] using hm)).comp z hf)

theorem normalGeometry : normalGeometryType := by
  intro M E A μ r₀ N
  exact of_flow_data N μ (symmetry N) (center_eq N) (derivative_zero N) (joint_exp N)
end IndexGeometry.GEO12.Heat.Radial.C0303
end
