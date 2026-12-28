import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DScaledKinkIndex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DKinkZeros
noncomputable section
namespace JointTopology.NormalIndex
open Filter Kink DoubleData NormalFrame Matrix Module
open scoped Topology ContDiff
set_option maxHeartbeats 900000
variable {m : ℕ} [NeZero m]
local notation "P" => Pi.basisFun ℝ (Fin m)
local notation "B" => Module.Basis.prod P P
local notation "E" => Module.Basis.reindex (Pi.basisFun ℝ (Fin (m+m))) finSumFinEquiv.symm

private def liftLin (m : ℕ) [NeZero m] : X m →L[ℝ] X m × X m :=
  LinearMap.toContinuousLinearMap {
    toFun := liftQ
    map_add' := by
      intro a b
      ext i <;> by_cases h : i = 0 <;> simp [liftQ,axis,h]
    map_smul' := by
      intro c a
      ext i <;> by_cases h : i = 0 <;> simp [liftQ,axis,h] }

private def orientationDet (A : X m × X m →L[ℝ] X (m+m)) :=
  (LinearMap.toMatrix B E A.toLinearMap).det

omit [NeZero m] in
private lemma orientation_cont {H : X m × X m → X (m+m)}
    (h : ContinuousAt (fderiv ℝ H) 0) :
    ContinuousAt (fun q => orientationDet (fderiv ℝ H q)) 0 := by
  let g := fun q => LinearMap.toMatrix B E (fderiv ℝ H q).toLinearMap
  refine (continuous_id.matrix_det.continuousAt (x := g 0)).comp (f := g) ?_
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [g,LinearMap.toMatrix_apply,Module.Basis.repr_reindex_apply,Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe]
  exact continuousAt_pi.mp (h.clm_apply continuousAt_const) _

omit [NeZero m] in
private lemma orientation_nonzero {A : X m × X m →L[ℝ] X (m+m)}
    (h : A.IsInvertible) : orientationDet A ≠ 0 := by
  obtain ⟨e,rfl⟩ := h
  exact (e.toLinearEquiv.isUnit_det B E).ne_zero

omit [NeZero m] in
private lemma scaledSheetDerivative (d : ℝ) (hd : 0 < d) (z : (X m)) (H : (X m) × (X m) → (X (m+m)))
    (G : (X m) → (X m) × (X m)) (x : (X m)) (hg : DifferentiableAt ℝ G x)
    (hh : DifferentiableAt ℝ H (d • G x)) :
    HasFDerivAt (fun t => H (d • G (d⁻¹ • (t-z))))
      ((fderiv ℝ H (d • G x)).comp (fderiv ℝ G x)) (z + d • x) := by
  let u := fun t : (X m) => d⁻¹ • (t-z)
  have eq : u (z + d • x) = x := by simp [u,inv_smul_smul₀ hd.ne']
  have dg : DifferentiableAt ℝ G (u (z + d • x)) := eq.symm ▸ hg
  have dh : DifferentiableAt ℝ H (d • G (u (z + d • x))) := by rw [eq]; exact hh
  have du : HasFDerivAt u (d⁻¹ • ContinuousLinearMap.id ℝ (X m)) (z + d • x) :=
    ((hasFDerivAt_id _).sub_const z).const_smul d⁻¹
  have h := dh.hasFDerivAt.comp (z + d • x) (f := d • (G ∘ u)) ((dg.hasFDerivAt.comp _ du).const_smul d)
  rw [eq] at h
  have a : d • ((fderiv ℝ G x).comp (d⁻¹ • ContinuousLinearMap.id ℝ (X m))) =
      fderiv ℝ G x := by
    apply ContinuousLinearMap.ext
    intro p
    simp [smul_inv_smul₀ hd.ne']
  rw [a] at h
  exact h

private lemma signFormula (A : X m × X m →L[ℝ] X (m+m))
    (θ : ℝ → ℝ) (b x : X m) {d : ℝ} (hd : 0 < d) :
    zeroSign E P (A.toLinearMap.comp (fderiv ℝ (F θ 3 b) x).toLinearMap)
      ((A.toLinearMap.comp (liftLin m).toLinearMap).comp
        (d⁻¹ • (fderiv ℝ (coords b) x).toLinearMap)) =
    Real.sign (orientationDet A) * indexE θ 3 b x := by
  have hf : LinearMap.toMatrix P B (fderiv ℝ (F θ 3 b) x).toLinearMap =
      frame (F θ 3 b) x := by
    ext i j
    cases i <;> simp [frame,LinearMap.toMatrix_apply]
  have hq : LinearMap.toMatrix P B (liftLin m).toLinearMap = qFrame m := by
    ext i j
    cases i <;> simp [qFrame,LinearMap.toMatrix_apply,liftLin]
  have hj : (fderiv ℝ (coords b) x).toLinearMap.det = (jac b x).det := by
    rw [← LinearMap.det_toMatrix P]
    congr 1
  rw [liftChange,LinearMap.det_smul,hj,realSign_mul,Real.sign_of_pos (pow_pos (inv_pos.mpr hd) _),
    one_mul]
  unfold zeroSign orderedSign orientationDet indexE basisDet
  rw [LinearMap.toMatrix_comp P B E,LinearMap.toMatrix_comp P B E,hf,hq,
    ← leftBlocks, Matrix.det_mul, realSign_mul, realSign_mul, mul_assoc]

private lemma liftDerivative (A : X m → X m × X m →L[ℝ] X (m+m))
    (z b x : X m) {d : ℝ} (hd : 0 < d)
    (ha : DifferentiableAt ℝ A (z + d • x))
    (hc : ContDiffAt ℝ ∞ (coords b) x) (hz : liftQ (coords b x) = 0) :
    (fderiv ℝ (fun u => A u (liftLin m (coords b (d⁻¹ • (u-z))))) (z + d • x)).toLinearMap =
      (((A (z + d • x)).toLinearMap.comp (liftLin m).toLinearMap).comp
        (d⁻¹ • (fderiv ℝ (coords b) x).toLinearMap)) := by
  let y := fun u : X m => d⁻¹ • (u-z)
  let t := z + d • x
  have hy : y t = x := by simp [t,y,inv_smul_smul₀ hd.ne']
  have dy : HasFDerivAt y (d⁻¹ • ContinuousLinearMap.id ℝ (X m)) t :=
    ((hasFDerivAt_id _).sub_const z).const_smul d⁻¹
  have dc : DifferentiableAt ℝ (coords b) (y t) := by
    rw [hy]
    exact hc.differentiableAt (by simp)
  have dk := ha.hasFDerivAt.clm_apply ((liftLin m).hasFDerivAt.comp t
    (dc.hasFDerivAt.comp t dy))
  have zero : (liftLin m ∘ coords b ∘ y) t = 0 := by
    simp only [Function.comp_apply,hy]
    exact hz
  rw [zero,map_zero,add_zero,hy] at dk
  change (fderiv ℝ (fun u => A u ((liftLin m ∘ coords b ∘ y) u)) t).toLinearMap = _
  rw [dk.fderiv]
  ext v i
  simp

private lemma vertical (z : X m) (G : X m → X (m+m)) (L : X m →L[ℝ] X (m+m))
    (p : X m × X m) (hg : ContDiffAt ℝ ∞ G (z+p.1)) :
    fderiv ℝ (fun q : X m × X m => G (z+q.1) + L q.2) p (normalE m) =
      L (Pi.single 0 1) := by
  have dh := ((hg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_fst.const_add z)).add (L.hasFDerivAt.comp p hasFDerivAt_snd)
  erw [dh.fderiv]
  have ax : axis m 1 = Pi.single 0 1 := by
    ext i
    by_cases hi : i = 0 <;> simp [axis,hi]
  simp [normalE,ax]

private lemma rangeLift (z : X m) (H : X m × X m → X (m+m))
    (f : X m → X m × X m) (hf : ContDiff ℝ ∞ f)
    {d : ℝ} (hd : 0 < d) (u : X m) (v : X m × X m) (w : X (m+m))
    (hh : DifferentiableAt ℝ H (d • f (d⁻¹ • (u-z))))
    (hw : fderiv ℝ H (d • f (d⁻¹ • (u-z))) (normalE m) = w)
    (hv : sectionE f (d⁻¹ • (u-z)) = (tangentRange f (d⁻¹ • (u-z))).mkQ v) :
    w - fderiv ℝ H (d • f (d⁻¹ • (u-z))) v ∈
      Set.range (fderiv ℝ (fun a => H (d • f (d⁻¹ • (a-z)))) u) := by
  let y := d⁻¹ • (u-z)
  obtain ⟨a,ha⟩ := (Submodule.Quotient.eq (tangentRange f y)).mp hv
  have der := scaledSheetDerivative d hd z H f y (hf.differentiable (by simp) y) hh
  have eq : z + d • y = u := by simp [y,smul_inv_smul₀ hd.ne']
  rw [eq] at der
  refine ⟨a,?_⟩
  rw [der.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f y a = normalE m - v at ha
  rw [ha,map_sub,hw]

open private near_sign from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign

theorem scaledKinkIndex : scaledKinkIndexType := by
  intro m inst _ z G hg L H w inv
  have ct : Continuous (fun q : X m × X m => z + q.1) := continuous_const.add continuous_fst
  have hg' : ∀ᶠ q : X m × X m in 𝓝 0, ContDiffAt ℝ ∞ G (z + q.1) :=
    (ct.tendsto 0).eventually (by simpa using hg)
  have sm : ∀ᶠ q in 𝓝 (0 : X m × X m), ContDiffAt ℝ ∞ H q := by
    filter_upwards [hg'] with q hq
    exact (hq.comp q (contDiffAt_const.add contDiffAt_fst)).add
      (L.contDiff.contDiffAt.comp q contDiffAt_snd)
  have hc : ContinuousAt (fderiv ℝ H) 0 :=
    (sm.self_of_nhds.fderiv_right (m := (1 : WithTop ℕ∞)) (by simp)).continuousAt
  let β := Real.sign (orientationDet (fderiv ℝ H 0))
  have hn := orientation_nonzero inv
  have hs := near_sign (orientation_cont hc) hn
  let V := {q : X m × X m | (∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ H p ∧
    ContDiffAt ℝ ∞ G (z+p.1)) ∧ Real.sign (orientationDet (fderiv ℝ H q)) = β}
  have hV : V ∈ 𝓝 0 := (eventually_eventually_nhds.mpr (sm.and hg')).and hs
  have hb : β = 1 ∨ β = -1 := (Real.sign_apply_eq_of_ne_zero _ hn).symm
  refine ⟨V,hV,β,hb,?_⟩
  intro θ b hf hm d hd r hr x hx R t
  let f := F θ 3 b
  let y := fun u : X m => d⁻¹ • (u-z)
  let p := fun u => d • f (y u)
  let A := fun u => fderiv ℝ H (p u)
  let K := fun u => A u (liftLin m (coords b (y u)))
  have yt : y t = x := by simp [y,t,inv_smul_smul₀ hd.ne']
  have pt : p t = d • f x := by rw [show p t = d • f (y t) from rfl,yt]
  have sy : ContDiff ℝ ∞ y := by unfold y; fun_prop
  have sp : ContDiff ℝ ∞ p := (hf.1.comp sy).const_smul _
  have ty : Tendsto y (𝓝 t) (𝓝 x) := yt ▸ sy.continuous.tendsto t
  have tp : Tendsto p (𝓝 t) (𝓝 (d • f x)) := pt ▸ sp.continuous.tendsto t
  have sh : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ H (p u) ∧ ContDiffAt ℝ ∞ G (z+(p u).1) :=
    tp.eventually hx.1
  have sa : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ A u := by
    filter_upwards [sh] with u hu
    exact (hu.1.fderiv_right (m := ∞) (by simp)).comp u sp.contDiffAt
  have nz : x 0 ≠ 0 := by simpa [x] using (near_root (m := m) (R := 3) (by norm_num) hr).2
  have sc : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ (coords b) (y u) := by
    filter_upwards [ty.eventually ((continuous_apply (0 : Fin m) : Continuous (fun v : X m => v 0)).continuousAt.eventually_ne nz)] with u hu
    exact smooth_coords _ _ hu
  have hzero : liftQ (coords b x) = 0 := by
    unfold x
    ext i <;> by_cases ei : i = 0 <;>
      simp only [liftQ,coords,denom_axis,axis_zero] <;>
      simp [axis,ei,← sq,root_eq.mp hr]
  obtain ⟨repr,cs,_,nj,_⟩ := hm.2 r hr
  refine ⟨K,?_,?_,?_,?_⟩
  · filter_upwards [sa,sc] with u hu hv
    exact hu.clm_apply ((liftLin m).contDiff.contDiffAt.comp u (hv.comp u sy.contDiffAt))
  · unfold K
    rw [yt,show liftLin m (coords b x) = 0 from hzero,map_zero]
  · filter_upwards [sh,ty.eventually repr] with u hu hv
    exact rangeLift z H f hf.1 hd u (liftQ (coords b (y u))) w
      (hu.1.differentiableAt (by simp)) (vertical z G L (p u) hu.2) hv.2
  · have hH : ContDiffAt ℝ ∞ H (d • f x) := hx.1.self_of_nhds.1
    have dr := scaledSheetDerivative d hd z H f x (hf.1.differentiable (by simp) x)
      (hH.differentiableAt (by simp))
    have dk := liftDerivative A z b x hd (sa.self_of_nhds.differentiableAt (by simp)) cs hzero
    have at' : A t = fderiv ℝ H (d • f x) := by unfold A; rw [pt]
    have hj : zeroSign ((Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm) (Pi.basisFun ℝ (Fin m)) (fderiv ℝ R t).toLinearMap (fderiv ℝ K t).toLinearMap =
        β * indexE θ 3 b x := by
      change (fderiv ℝ K t).toLinearMap = ((A t).toLinearMap.comp
        (liftLin m).toLinearMap).comp (d⁻¹ • (fderiv ℝ (coords b) x).toLinearMap) at dk
      rw [dk,at',show fderiv ℝ R t = _ from dr.fderiv]
      exact (signFormula _ θ b x hd).trans (congrArg (· * indexE θ 3 b x) hx.2)
    refine ⟨?_,hj⟩
    rw [hj]
    exact mul_ne_zero (by rcases hb with h|h <;> norm_num [h])
      (mt Real.sign_eq_zero_iff.mp (mul_ne_zero repr.self_of_nhds.1 nj))

end JointTopology.NormalIndex
