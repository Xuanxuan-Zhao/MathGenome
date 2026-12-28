import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_6

namespace JointTopology.SurfaceGerm.Cusp
open Filter Topology ContDiff
noncomputable section
open private yeq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCuspDivision
open private composeChanges from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_6

private lemma smoothModel : ContDiff ℝ ∞ model := by unfold model; fun_prop

private lemma modelY : Y model = fun p => p.1 + 3*p.2^2 := by
  funext p
  unfold Y
  simpa [model,Pi.pow_def,Pi.add_def] using
    (((hasDerivAt_id' p.2).const_mul p.1).add ((hasDerivAt_id' p.2).pow 3)).deriv

private lemma modelYY : Y (Y model) = fun p => 6*p.2 := by
  rw [modelY]
  funext p
  unfold Y
  have h := ((((hasDerivAt_id' p.2).pow 2).const_mul (3:ℝ)).const_add p.1).deriv
  simp only [Pi.pow_def] at h
  rw [h]
  push_cast
  ring

private lemma shift (p : Plane) : LocalChange (fun z => z - p) p 0 := by
  refine ⟨sub_self _, Eventually.of_forall fun z => ?_, fun z => z + p,
    Eventually.of_forall fun z => ?_, Eventually.of_forall fun z => sub_add_cancel _ _,
    Eventually.of_forall fun z => add_sub_cancel_right _ _⟩ <;> fun_prop

private lemma modelFold (p : Plane) (h : Y model p = 0) (k : Y (Y model) p ≠ 0) :
    IsFold (GraphMap model) p := by
  let g : Scalar := fun z => model (z + p) - model p
  have sg : ContDiff ℝ ∞ g := by unfold g model; fun_prop
  have tr (f : Scalar) (z : Plane) (hf : ContDiffAt ℝ ∞ f (z+p)) :
      HasFDerivAt (fun w => f (w+p)) (fderiv ℝ f (z+p)) z := by
    simpa [Function.comp_def] using! (hf.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).add_const p)
  have e : (fun z => fderiv ℝ g z (0,1)) = fun z => Y model (z+p) := by
    funext z
    unfold g
    rw [((tr model z smoothModel.contDiffAt).sub_const (model p)).fderiv,
      yeq smoothModel.contDiffAt]
  have d : fderiv ℝ g 0 (0,1) = 0 := by simpa [h] using congrFun e 0
  have dd : fderiv ℝ (fun z => fderiv ℝ g z (0,1)) 0 (0,1) ≠ 0 := by
    have sy (z : Plane) : ContDiffAt ℝ ∞ (Y model) z := by rw [modelY]; fun_prop
    rw [e, (tr (Y model) 0 (sy _)).fderiv, zero_add, ← yeq (sy p)]
    exact k
  obtain ⟨a,b,ha,hb,he⟩ := foldNormalForm g
    (Eventually.of_forall fun _ => sg.contDiffAt) (by simp [g]) d dd
  have t := shift (GraphMap model p)
  rw [show (0 : Plane) = GraphMap g 0 by simp [GraphMap,g]; rfl] at t
  refine ⟨_,_,composeChanges (shift p) ha,composeChanges t hb,?_⟩
  have ht : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun z : Plane => z - p)).tendsto p
  filter_upwards [ht.eventually he] with z hz
  change b (GraphMap model z - GraphMap model p) = _
  rw [show GraphMap model z - GraphMap model p = GraphMap g (z-p) by
    simp [GraphMap,g,Prod.mk_sub_mk]]
  exact hz

theorem discriminant : Contracts.discriminant := by
  have diff (p : Plane) : DifferentiableAt ℝ model p :=
    smoothModel.contDiffAt.differentiableAt (by simp)
  have locus (p : Plane) : RankOne (GraphMap model) p ↔ p.1 = -3*p.2^2 := by
    rw [DGerms.locus model p (diff p), ← yeq smoothModel.contDiffAt, modelY]
    simp [eq_neg_iff_add_eq_zero]
  have value (y : ℝ) : GraphMap model (-3*y^2,y) = (-3*y^2,-2*y^3) := by
    refine Prod.ext rfl ?_
    simp only [GraphMap, model]
    ring
  have y0 : Y model 0 = 0 := by simp [modelY]
  have yy0 : Y (Y model) 0 = 0 := by simp [modelYY]
  have xy : X (Y model) 0 = 1 := by
    rw [modelY]
    simp [X]
  have yyy : Y (Y (Y model)) 0 = 6 := by
    rw [modelYY]
    simp [Y]
  refine ⟨?_,locus,value,?_,congrFun modelYY,?_,y0,yy0,xy,yyy,?_⟩
  · intro p
    have hd : HasFDerivAt (GraphMap model)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ model p)) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk (diff p).hasFDerivAt
    dsimp only
    rw [hd.fderiv]
    change 1 * fderiv ℝ model p (0,1) - 0 * fderiv ℝ model p (1,0) = _
    rw [one_mul,zero_mul,sub_zero,← yeq smoothModel.contDiffAt,modelY]
  · ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨p.2, (value p.2).symm.trans ?_⟩
      exact congrArg (GraphMap model) (Prod.ext ((locus p).mp hp).symm rfl)
    · rintro ⟨y,rfl⟩
      exact ⟨_,(locus (-3*y^2,y)).mpr rfl,value y⟩
  · intro p hp hn
    have hy : p.2 ≠ 0 := by
      intro he
      exact hn (Prod.ext (by simpa [he] using (locus p).mp hp) he)
    have k : Y (Y model) p ≠ 0 := by rw [modelYY]; exact mul_ne_zero (by norm_num) hy
    refine ⟨k,modelFold p ?_ k⟩
    rw [yeq smoothModel.contDiffAt]
    exact (DGerms.locus model p (diff p)).mp hp
  · exact cuspNormalForm model (by simp [model])
      ⟨Eventually.of_forall fun _ => smoothModel.contDiffAt,y0,yy0,
       by rw [xy]; norm_num, by rw [yyy]; norm_num⟩

end
end JointTopology.SurfaceGerm.Cusp
