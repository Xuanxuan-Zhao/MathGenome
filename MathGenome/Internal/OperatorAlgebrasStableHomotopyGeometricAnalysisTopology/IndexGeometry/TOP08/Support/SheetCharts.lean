import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SheetCharts
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
noncomputable section
namespace IndexGeometry.TOP08.SheetCharts
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open JointTopology Bundle FiberBundle Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {p q n : ℕ}
abbrev mat (A : E p →L[ℝ] E q) := LinearMap.toMatrix' A.toLinearMap

abbrev triv (a : M) := trivializationAt (E M.dim) (GEO12.Tangent M) a
def coord (a x : M) : E M.dim →L[ℝ] E M.dim := (triv a).continuousLinearMapAt ℝ x

def chartFrame (a x : M) : GEO12.Frame M x :=
  if hx : x ∈ (triv a).baseSet then
    (triv a).basisAt (Pi.basisFun ℝ (Fin M.dim)) hx else Pi.basisFun ℝ (Fin M.dim)

theorem chartFrameOn (a : M) : GEO12.FrameOn M (triv a).baseSet (chartFrame a) := by
  intro i
  let b := Pi.basisFun ℝ (Fin M.dim)
  have h : GEO12.VectorFieldOn M (triv a).baseSet ((triv a).localFrame b i) :=
    (triv a).contMDiffOn_localFrame_baseSet ∞ b i
  apply ContMDiffOn.congr h
  intro x hx
  simp only [chartFrame,(triv a).localFrame_apply_of_mem_baseSet b hx,b]
  split
  · rfl
  · contradiction

theorem coord_matrix {a x : M} (hx : x ∈ (triv a).baseSet) :
    (chartFrame a x).toMatrix (Pi.basisFun ℝ (Fin M.dim)) = mat (coord a x) := by
  ext i j
  rw [chartFrame]
  split
  case isFalse => contradiction
  rw [Module.Basis.toMatrix_apply,mat,LinearMap.toMatrix'_apply]
  simp only [Bundle.Trivialization.basisAt,Module.Basis.map_repr,Pi.basisFun_apply,
    LinearEquiv.symm_symm]
  rw [LinearEquiv.trans_apply,Pi.basisFun_repr]
  exact congrFun ((triv a).continuousLinearMapAt_apply_of_mem (R:=ℝ) hx (Pi.single j 1)).symm i


theorem sign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    sign (r*s) = sign r * sign s := by
  rcases lt_or_gt_of_ne hr with h|h <;> rcases lt_or_gt_of_ne hs with k|k
  · simp [sign,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [sign,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [sign,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [sign,h,k,mul_pos h k]

def frameSign (o : GEO12.Orientation M) (a x : M) : ℤ :=
  sign (o.sign x (chartFrame a x))

theorem chartSign_eq (o : GEO12.Orientation M) {a x : M} (hx : x ∈ (triv a).baseSet) :
    chartSign o x = sign (mat (coord a x)).det * frameSign o a x := by
  have hn : o.sign x (chartFrame a x) ≠ 0 := by
    intro e
    have q := o.unit x (chartFrame a x)
    simp [e] at q
  change sign (o.sign x (Pi.basisFun ℝ (Fin M.dim))) = _
  erw [o.change x (chartFrame a x) (Pi.basisFun ℝ (Fin M.dim)),coord_matrix hx,sign_mul _ hn]
  · congr 1
    unfold sign
    split <;> norm_num
  · split <;> norm_num

theorem sign_stable {Z : Type} [TopologicalSpace Z] {x : Z} {f : Z → ℝ}
    (c : ContinuousAt f x) (ne : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ sign (f y) = sign (f x) := by
  rcases lt_or_gt_of_ne ne with h|h
  · filter_upwards [c (gt_mem_nhds h)] with y hy
    exact ⟨ne_of_lt hy,by simp [sign,(not_lt.mpr (le_of_lt (show f y < 0 from hy))),h.not_gt]⟩
  filter_upwards [c (lt_mem_nhds h)] with y hy
  exact ⟨ne_of_gt hy,by simp [sign,show 0 < f y from hy,h]⟩

theorem frameSign_stable (o : GEO12.Orientation M) (a : M) :
    ∀ᶠ x in 𝓝 a, x ∈ (triv a).baseSet ∧ frameSign o a x = frameSign o a a := by
  have ha : a ∈ (triv a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hn := (triv a).open_baseSet.mem_nhds ha
  have c := (o.continuous _ (triv a).open_baseSet _ (chartFrameOn a)).continuousAt hn
  have ne : o.sign a (chartFrame a a) ≠ 0 := by
    intro e
    have h := o.unit a (chartFrame a a)
    simp [e] at h
  filter_upwards [hn,sign_stable c ne] with y hy e
  exact ⟨hy,e.2⟩

abbrev D (n : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

theorem inverse_sign (B : E n ≃L[ℝ] E n) :
    LinearSignSpec.sign (((D n).trans B.symm).trans (D n).symm) =
      sign (mat B.toContinuousLinearMap).det := by
  have h := LinearEquiv.det_conj B.toLinearEquiv.symm (D n).symm.toLinearEquiv
  unfold LinearSignSpec.sign sign mat
  rw [LinearMap.det_toMatrix']
  erw [h, map_inv, Units.val_inv_eq_inv_val]
  simp only [inv_pos, LinearEquiv.coe_det]
  rfl

theorem coord_self (a : M) : coord a a = ContinuousLinearMap.id ℝ _ := by
  unfold coord triv GEO12.Tangent
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ a)]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore M.model M).coordChange_self (achart _ a) a (mem_chart_source _ a) v

def changeInv (a y : M) (hy : y ∈ (triv a).baseSet) : E M.dim ≃L[ℝ] E M.dim :=
  ((triv a).continuousLinearEquivAt ℝ y hy).symm

theorem change_sign (o : GEO12.Orientation M) (a y : M) (hy : y ∈ (triv a).baseSet)
    (hs : frameSign o a y = frameSign o a a) :
    chartSign o a =
      LinearSignSpec.sign (((D M.dim).trans (changeInv a y hy)).trans (D M.dim).symm) *
        chartSign o y := by
  have ha : a ∈ (triv a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [chartSign_eq o ha,chartSign_eq o hy,hs,coord_self,changeInv,inverse_sign]
  erw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hy]
  change sign (LinearMap.toMatrix' (LinearMap.id : E M.dim →ₗ[ℝ] E M.dim)).det * _ =
    sign (mat (coord a y)).det * _
  rw [LinearMap.toMatrix'_id,Matrix.det_one,← mul_assoc]
  simp only [sign]
  split_ifs <;> norm_num at *

theorem centered {g : E n → E n} {u : E n} {A : E n ≃L[ℝ] E n}
    (hg : ContDiffAt ℝ 1 g u) (hd : HasFDerivAt g A.toContinuousLinearMap u) :
    ChartSignSpec.Germ (fun v => g (v + u) - g u) A := by
  have h : (fun v : E n => v + u) 0 = u := zero_add _
  refine ⟨by simp,?_,?_⟩
  · rw [← h] at hg
    exact (hg.comp 0 (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  · rw [← h] at hd
    have hc := hd.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : E n)).add_const u)
    exact hc.sub_const (g u)

abbrev extC (a : M) := extChartAt M.model a

def shift (a y : M) (v : E M.dim) :=
  extC y ((extC a).symm (v + extC a y)) - extC y y

theorem shift_germ (a y : M) (hy : y ∈ (triv a).baseSet)
    (hs : y ∈ (extC a).source) (ht : extC a y ∈ interior (extC a).target) :
    ChartSignSpec.Germ (shift a y) (changeInv a y hy) := by
  let g := extC y ∘ (extC a).symm
  have hr : range M.model ∈ 𝓝 (extC a y) :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp ht) (extChartAt_target_subset_range (I := M.model) a)
  have hmem : extC a y ∈ ((extC a).symm.trans (extC y)).source :=
    ⟨(extC a).map_source hs, by change (extC a).symm (extC a y) ∈ (extC y).source; rw [(extC a).left_inv hs]; exact mem_extChartAt_source _⟩
  have hg : ContDiffAt ℝ 1 g (extC a y) :=
    (contDiffWithinAt_ext_coord_change (I := M.model) (n := ∞) y a hmem).contDiffAt hr |>.of_le (by simp)
  have he : (changeInv a y hy).toContinuousLinearMap = fderiv ℝ g (extC a y) := by
    unfold changeInv
    erw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq' _ hy]
    have hc : y ∈ (extChartAt M.model a).source := hs
    rw [extChartAt_source] at hc
    unfold triv GEO12.Tangent
    rw [TangentBundle.symmL_trivializationAt_eq_core hc, tangentBundleCore_coordChange_achart,
      fderivWithin_of_mem_nhds hr]
  have hd := (hg.differentiableAt one_ne_zero).hasFDerivAt
  rw [← he] at hd
  have h := centered (A := changeInv a y hy) hg hd
  have eq : g (extC a y) = extC y y := congrArg (extC y) ((extC a).left_inv hs)
  rw [eq] at h
  exact h

def innerChart (a : M) : OpenPartialHomeomorph M (E M.dim) where
  toFun := extC a
  invFun := (extC a).symm
  source := (extC a).source ∩ (extC a) ⁻¹' interior (extC a).target
  target := interior (extC a).target
  map_source' := fun _ h => h.2
  map_target' := by
    intro u hu
    have h := interior_subset hu
    exact ⟨(extC a).map_target h, show extC a ((extC a).symm u) ∈ interior (extC a).target by
      rwa [(extC a).right_inv h]⟩
  left_inv' := fun _ h => (extC a).left_inv h.1
  right_inv' := fun _ h => (extC a).right_inv (interior_subset h)
  open_source := (continuousOn_extChartAt (I := M.model) a).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := M.model) a) isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt (I := M.model) a).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm (I := M.model) a).mono interior_subset

variable {b : M}

theorem haus (hp : IsCoveringMap (down (b := b))) : T2Space (Total b) := by
  constructor
  intro x y hn
  by_cases h : down x = down y
  · exact hp.isSeparatedMap x y h hn
  obtain ⟨s,t,hs,ht,hx,hy,hd⟩ := t2_separation h
  exact ⟨down ⁻¹' s,down ⁻¹' t,hs.preimage hp.continuous,ht.preimage hp.continuous,
    hx,hy,hd.preimage _⟩

theorem lift_shift (hcDown : Continuous (down (b := b))) {a : M} {t : Total b}
    (e l : OpenPartialHomeomorph (Total b) (E M.dim))
    (he : ∀ w, e w = extC a (down w))
    (hl : ∀ w, l w = extC (down t) (down w))
    (ht : t ∈ e.source) (hu : t ∈ l.source)
    (hs : down t ∈ (extC a).source) :
    ∀ᶠ v in 𝓝 (0 : E M.dim),
      e.symm (v + e t) = l.symm (shift a (down t) v + l t) := by
  have hc : Tendsto (fun v => v + e t) (𝓝 0) (𝓝 (e t)) := by
    simpa using (continuousAt_id (x := (0 : E M.dim))).add_const (e t) |>.tendsto
  have hd : Tendsto (fun v => e.symm (v + e t)) (𝓝 0) (𝓝 t) := by
    simpa only [Function.comp_def,e.left_inv ht] using
      ((e.continuousAt_symm (e.map_source ht)).tendsto.comp hc)
  have hw : ∀ᶠ w in 𝓝 t, down w ∈ (extC a).source := by
    exact hcDown.continuousAt (extChartAt_source_mem_nhds' hs)
  filter_upwards [hc.eventually (e.open_target.eventually_mem (e.map_source ht)),
    hd.eventually (l.open_source.eventually_mem hu),hd.eventually hw] with v hv hz h
  change v + e t ∈ e.target at hv
  have eq : (extC a).symm (v + extC a (down t)) = down (e.symm (v + e t)) := by
    rw [← he t]
    exact ((congrArg (extC a).symm ((he (e.symm (v + e t))).symm.trans
      (e.right_inv hv))).symm.trans ((extC a).left_inv h))
  rw [shift,hl t,sub_add_cancel,eq,← hl,l.left_inv hz]

theorem preferred : SheetChartsSpec.preferred := by
  intro M _ b o X _ _ _ f hf
  have hp : IsCoveringMap (down (b := b)) :=
    P202.Topology.covering_to_library (((Covering.manifold M.model M).2.2.2 b).2.1.1)
  choose d hd hd' using fun x => hp.isLocalHomeomorph (f x)
  let a := fun x => down (f x)
  let e := fun x => (d x).trans (innerChart (a x))
  have he : ∀ x w, e x w = extC (a x) (down w) := by
    intro x w
    exact congrArg (extC (a x)) (congrFun (hd' x).symm w)
  have hx : ∀ x, f x ∈ (e x).source := by
    intro x
    refine ⟨hd x,?_⟩
    change d x (f x) ∈ (innerChart (a x)).source
    rw [← hd' x]
    exact ⟨mem_extChartAt_source _,ModelWithCorners.isInteriorPoint_iff.mp
      (hf (mem_range_self x))⟩
  refine ⟨haus hp,e,hx,fun x => Eventually.of_forall (he x),?_⟩
  intro x
  have ha : Continuous a := hp.continuous.comp f.continuous
  filter_upwards [ha.continuousAt.eventually (frameSign_stable o (a x)),
    f.continuous.continuousAt.eventually ((e x).open_source.eventually_mem (hx x))] with z hz ht
  have h : a z ∈ (innerChart (a x)).source := by
    change f z ∈ (e x).source at ht
    have h' : d x (f z) ∈ (innerChart (a x)).source := ht.2
    rwa [← hd' x] at h'
  exact ⟨shift (a x) (a z),changeInv _ _ hz.1,shift_germ _ _ hz.1 h.1 h.2,
    lift_shift hp.continuous (e x) (e z) (he x) (he z) ht (hx z) h.1,change_sign o _ _ hz.1 hz.2⟩

end IndexGeometry.TOP08.SheetCharts
end
