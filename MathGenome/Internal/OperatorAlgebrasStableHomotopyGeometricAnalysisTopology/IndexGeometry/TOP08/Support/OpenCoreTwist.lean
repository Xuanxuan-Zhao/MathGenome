import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTwist
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import Mathlib.Geometry.Manifold.SmoothApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTransport

noncomputable section
open IndexGeometry.TOP05.BordismSpec
open scoped ContDiff unitInterval
namespace IndexGeometry.TOP08.OpenCoreTwist
open CoreSpec OpenCoreSpec Metric
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {k j d n : ℕ}
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
abbrev Aut (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] := U ≃ₗ[ℝ] U
abbrev IdE (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] := LinearEquiv.refl ℝ U

def Joint {P : Type} [TopologicalSpace P] (L : P → U ≃ₗ[ℝ] W) :=
  Continuous (fun z : P × U => L z.1 z.2)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
lemma Joint.eval {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {L : P → U ≃ₗ[ℝ] W} (h : Joint L) {p : X → P} {v : X → U}
    (hp : Continuous p) (hv : Continuous v) : Continuous (fun x => L (p x) (v x)) :=
  Continuous.comp h (hp.prodMk hv)

lemma continuous_inverse_eval {P U W : Type} [TopologicalSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : P → U ≃ₗ[ℝ] W) (h : Continuous (fun z : P × U => L z.1 z.2)) :
    Continuous (fun z : P × W => (L z.1).symm z.2) := by
  let J := fun p => (L p).toContinuousLinearEquiv
  let A := fun p => (J p : U →L[ℝ] W)
  have ca : Continuous A :=
    continuous_clm_apply.mpr (fun u => h.comp (continuous_id.prodMk (continuous_const (y := u))))
  have cb : Continuous (fun p => (J p).symm.toContinuousLinearMap) := by
    simp_rw [← ContinuousLinearMap.inverse_equiv]
    apply continuous_iff_continuousAt.mpr
    intro p
    have hu : ContinuousAt ContinuousLinearMap.inverse (A p) :=
      (contDiffAt_map_inverse (n := 1) (J p)).continuousAt
    exact hu.comp (ca.continuousAt (x := p))
  exact (cb.comp continuous_fst).clm_apply continuous_snd

def Deform (A B : Disk k → Aut U) : Prop :=
  ∃ H : I × Disk k → Aut U, Joint H ∧ (∀ x, H (0,x) = A x) ∧
    (∀ x, H (1,x) = B x) ∧ ∀ t x, ‖x.val‖ = 1 → H (t,x) = IdE U

lemma Deform.trans {A B C : Disk k → Aut U} (h : Deform A B) (g : Deform B C) :
    Deform A C := by
  obtain ⟨H,cH,h0,h1,hr⟩ := h
  obtain ⟨G,cG,g0,g1,gr⟩ := g
  have cb : Joint B := by
    unfold Joint
    simp_rw [← g0]
    exact cG.eval (continuous_const.prodMk continuous_fst) continuous_snd
  have ci : Joint (fun x => (B x).symm) := continuous_inverse_eval B cb
  refine ⟨fun z => ((H z).trans (B z.2).symm).trans (G z),?_,?_,?_,?_⟩
  · exact cG.eval continuous_fst (ci.eval continuous_fst.snd (cH.eval continuous_fst continuous_snd))
  · intro x
    ext1 v
    simp [h0,g0]
  · intro x
    ext1 v
    simp [h1,g1]
  · intro t x hx
    have hb := (g0 x).symm.trans (gr 0 x hx)
    dsimp only
    rw [gr t x hx,hr t x hx,hb]
    rfl

def Stable (A : Disk k → Aut U) : Prop :=
  Joint A ∧ ∀ x, ‖x.val‖ = 1 → A x = IdE U

lemma Deform.last {A B : Disk k → Aut U} (h : Deform A B) : Stable B := by
  obtain ⟨H,cH,_,h1,hr⟩ := h
  refine ⟨?_,fun x hx => (h1 x).symm.trans (hr 1 x hx)⟩
  unfold Joint
  simp_rw [← h1]
  exact cH.eval (continuous_const.prodMk continuous_fst) continuous_snd

lemma Deform.block {A B : Disk k → Aut W} (h : Deform A B) (U : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U] :
    Deform (fun x => (IdE U).prodCongr (A x)) (fun x => (IdE U).prodCongr (B x)) := by
  obtain ⟨H,cH,h0,h1,hr⟩ := h
  refine ⟨fun z => (IdE U).prodCongr (H z),?_,?_,?_,?_⟩
  · exact continuous_snd.fst.prodMk (cH.eval continuous_fst continuous_snd.snd)
  · intro x; dsimp only; rw [h0]
  · intro x; dsimp only; rw [h1]
  · intro t x hx; dsimp only; rw [hr t x hx]; rfl

lemma removeShear (A : Disk k → Aut (U × W)) (ha : Stable A)
    (fix : ∀ x u, A x (u,0) = (u,0)) :
    ∃ B : Disk k → Aut W, Deform A (fun x => (IdE U).prodCongr (B x)) ∧ Stable B := by
  let b x := (LinearMap.snd ℝ U W).comp
    ((A x).toLinearMap.comp (LinearMap.inr ℝ U W))
  have bi (x) : Function.Injective (b x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have e : A x (0,w) = A x ((A x (0,w)).1,0) := by
      rw [fix]
      exact Prod.ext rfl hw
    exact congrArg Prod.snd ((A x).injective e)
  let B x := LinearEquiv.ofBijective (b x) ⟨bi x,(LinearMap.injective_iff_surjective.mp (bi x))⟩
  have cb : Joint B := (ha.1.eval continuous_fst (continuous_const.prodMk continuous_snd)).snd
  have br (x : Disk k) (hx : ‖x.val‖ = 1) : B x = IdE W := by
    ext1 w
    change (A x (0,w)).2 = w
    rw [ha.2 _ hx]; rfl
  let D (z : I × Disk k) := (A z.2).toLinearMap -
    z.1.val • ((LinearMap.inl ℝ U W).comp ((LinearMap.fst ℝ U W).comp
      ((A z.2).toLinearMap.comp ((LinearMap.inr ℝ U W).comp (LinearMap.snd ℝ U W)))))
  have form (z : I × Disk k) (u : U) (w : W) :
      D z (u,w) = (u + (A z.2 (0,w)).1 - z.1.val • (A z.2 (0,w)).1,B z.2 w) := by
    change A z.2 (u,w) - z.1.val • ((A z.2 (0,w)).1, (0 : W)) = _
    rw [show (u,w) = (u,(0 : W)) + (0,w) by simp,map_add,fix]
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_sub,Prod.snd_add,Prod.smul_snd,zero_add,smul_zero,sub_zero]
      rfl
  have di (z) : Function.Injective (D z) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,w⟩ h
    rw [form] at h
    have hw := (B z.2).injective ((congrArg Prod.snd h).trans (map_zero _).symm)
    subst w
    simpa [fix] using h
  refine ⟨B,⟨fun z => LinearEquiv.ofBijective (D z)
    ⟨di z,LinearMap.injective_iff_surjective.mp (di z)⟩,?_,?_,?_,?_⟩,cb,br⟩
  · exact (ha.1.eval continuous_fst.snd continuous_snd).sub
      (continuous_fst.fst.subtype_val.smul ((ha.1.eval continuous_fst.snd
        (continuous_const.prodMk continuous_snd.snd)).fst.prodMk continuous_const))
  · intro x
    ext1 p
    change D (0,x) p = _
    simp [D]
  · intro x
    ext1 p
    change D (1,x) (p.1,p.2) = (p.1,B x p.2)
    rw [form]; simp
  · intro t x hx
    ext1 p
    change D (t,x) (p.1,p.2) = (p.1,p.2)
    rw [form,br x hx,ha.2 x hx]
    simp [IdE]
lemma polar_sq (x : Sphere (k+1)) : x.val 0 ^ 2 + ‖polar x‖ ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow,Fin.sum_univ_succ] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h.symm

def upper (k : ℕ) : C(Disk k,Sphere (k+1)) where
  toFun y := ⟨WithLp.toLp 2 (Fin.cons (Real.sqrt (1-‖y.val‖^2)) (fun i => y.val i)),by
    have h := y.property
    rw [Metric.mem_closedBall,dist_zero_right] at h
    have hh : 0 ≤ 1-‖y.val‖^2 := by nlinarith [norm_nonneg y.val]
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Real.sq_sqrt hh]
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop

lemma upper_zero (y : Disk k) : (upper k y).val 0 = Real.sqrt (1-‖y.val‖^2) := by
  simp [upper]
lemma upper_polar (y : Disk k) : polar (upper k y) = y.val := by
  ext i
  simp [polar,upper]
def latitude (k : ℕ) : C(Sphere (k+1),Disk k) where
  toFun x := ⟨polar x,by
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [polar_sq x,sq_nonneg (x.val 0)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val

def lower (k : ℕ) : C(Disk k,Sphere (k+1)) where
  toFun x := ⟨-(upper k ⟨-x.val,by simpa only [mem_closedBall,dist_zero_right,norm_neg] using x.property⟩).val,by
    rw [mem_sphere_zero_iff_norm,norm_neg]
    exact mem_sphere_zero_iff_norm.mp (Subtype.property _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((upper k).continuous.comp (continuous_subtype_val.neg.subtype_mk _)).subtype_val.neg

lemma lower_zero (x : Disk k) : (lower k x).val 0 = -Real.sqrt (1-‖x.val‖^2) := by
  simp [lower,upper]

lemma equator (x : Disk k) (hx : ‖x.val‖ = 1) : lower k x = upper k x := by
  apply Subtype.ext
  ext i
  cases i using Fin.cases with
  | zero => rw [lower_zero,upper_zero,hx]; norm_num
  | succ i => simp [lower,upper]

lemma reduce (A : Disk k → Aut (U × W)) (ha : Stable A) (dim : k < Module.finrank ℝ W) :
    ∃ B : Disk k → Aut W, Deform A (fun x => (IdE U).prodCongr (B x)) ∧ Stable B := by
  let G := U × W
  let a (x : Sphere (k+1)) := if 0 ≤ x.val 0 then A (latitude k x) else IdE (U × W)
  have eq (x : Sphere (k+1)) (hx : 0 = x.val 0) : A (latitude k x) = IdE (U × W) := by
    apply ha.2
    change ‖polar x‖ = 1
    nlinarith [polar_sq x,norm_nonneg (polar x)]
  have ca : Joint a := by
    unfold Joint
    refine Continuous.congr (continuous_if_le (continuous_const (y := (0:ℝ)))
      ((PiLp.continuous_apply 2 _ 0).comp continuous_fst.subtype_val)
      (ha.1.eval ((latitude k).continuous.comp continuous_fst) continuous_snd).continuousOn
      continuous_snd.continuousOn (fun z h => by simp only [Function.comp_apply,eq z.1 h,IdE,LinearEquiv.refl_apply])) ?_
    intro z
    simp only [Function.comp_apply,a]
    split <;> rfl
  have au (x : Disk k) : a (upper k x) = A x := by
    have e : latitude k (upper k x) = x := Subtype.ext (upper_polar x)
    simp [a,upper_zero,Real.sqrt_nonneg,e]
  have al (x : Disk k) : a (lower k x) = IdE (U × W) := by
    unfold a
    split
    · rename_i h
      exact eq _ (le_antisymm h (by rw [lower_zero]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)))
    · rfl
  let f : C(Sphere (k+1), U →L[ℝ] (U × W)) :=
    ⟨fun x => ((a x).toLinearMap.comp (LinearMap.inl ℝ U W)).toContinuousLinearMap,
      continuous_clm_apply.mpr fun u => ca.eval continuous_id (continuous_const (y := (u,0)))⟩
  obtain ⟨T,bt,t0,t1⟩ := RelativeCore.Completion.complete (H := W) f
    (fun x _ _ h => congrArg Prod.fst ((a x).injective h)) Module.finrank_prod.symm dim
  let D z := LinearEquiv.ofBijective (T z).toLinearMap (bt z)
  have cd : Joint D := (T.continuous.comp continuous_fst).clm_apply continuous_snd
  have ci : Joint (fun z => (D z).symm) := continuous_inverse_eval D cd
  let H (z : I × Disk k) := ((A z.2).trans (D (z.1,upper k z.2)).symm).trans (D (z.1,lower k z.2))
  have dh : Deform A (fun x => H (1,x)) := by
    refine ⟨H,?_,?_,fun _ => rfl,?_⟩
    · exact cd.eval (continuous_fst.fst.prodMk ((lower k).continuous.comp continuous_fst.snd))
        (ci.eval (continuous_fst.fst.prodMk ((upper k).continuous.comp continuous_fst.snd))
          (ha.1.eval continuous_fst.snd continuous_snd))
    · intro x
      have e : D (0,lower k x) = D (0,upper k x) := by
        ext1 v; exact DFunLike.congr_fun (t0 _ _) v
      ext1 v
      simp [H,e]
    · intro t x hx
      ext1 v
      simp [H,equator x hx,ha.2 x hx,IdE]
  have fix (x : Disk k) (u : U) : H (1,x) (u,0) = (u,0) := by
    have e (y : Sphere (k+1)) : D (1,y) (u,0) = a y (u,0) := t1 y u
    change D (1,lower k x) ((D (1,upper k x)).symm (A x (u,0))) = _
    rw [← au x,← e,LinearEquiv.symm_apply_apply,e,al]
    rfl
  obtain ⟨B,hb,sb⟩ := removeShear _ dh.last fix
  exact ⟨B,dh.trans hb,sb⟩

def clampDisk (k : ℕ) : C(E k, Disk k) where
  toFun x := ⟨(max 1 ‖x‖)⁻¹ • x,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < max 1 ‖x‖)).mpr (by simp)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.max continuous_id.norm).inv₀ (fun _ => by positivity)).smul continuous_id

lemma clamp_out (x : E k) (h : 1 ≤ ‖x‖) : ‖(clampDisk k x).val‖ = 1 := by
  have p : 0 < ‖x‖ := by linarith
  change ‖(max 1 ‖x‖)⁻¹ • x‖ = 1
  rw [max_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']

lemma concentrate (hk : 3 ≤ k) (A : Disk k → Aut U) (ha : Stable A) :
    ∃ (K : Set (E k)) (p : C(E k,Disk k)), IsCompact K ∧
      K ⊆ {x | 1/2 < ‖x‖ ∧ ‖x‖ < 1} ∧ (∀ x ∉ K, ‖(p x).val‖ = 1) ∧
      Deform A (fun x => A (p x.val)) := by
  let : NeZero k := ⟨by omega⟩
  obtain ⟨c,hc⟩ := exists_norm_eq (E k) (show (0:ℝ) ≤ 3/4 by norm_num)
  let f (t : I) (x : E k) := (1+7*t.val) • x - (8*t.val) • c
  let p : C(E k,Disk k) := ⟨fun x => clampDisk k (f 1 x), by unfold f; fun_prop⟩
  refine ⟨closedBall c (1/8),p,isCompact_closedBall _ _,?_,?_,?_⟩
  · intro x hx
    have e := abs_le.mp ((abs_norm_sub_norm_le x c).trans (mem_closedBall.mp hx))
    change 1/2 < ‖x‖ ∧ ‖x‖ < 1
    constructor <;> linarith
  · intro x hx
    apply clamp_out
    have h := lt_of_not_ge (mt mem_closedBall.mpr hx)
    rw [dist_eq_norm] at h
    have e : f 1 x = (8:ℝ) • (x-c) := by norm_num [f,smul_sub]
    rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨fun z => A (clampDisk k (f z.1 z.2.val)),?_,?_,fun x => rfl,?_⟩
  · apply ha.1.eval _ continuous_snd
    unfold f
    fun_prop
  · intro x
    apply congrArg A
    apply Subtype.ext
    have h := mem_closedBall_zero_iff.mp x.property
    simp [clampDisk,f,max_eq_left h]
  · intro t x hx
    apply ha.2
    apply clamp_out
    have h := norm_sub_norm_le ((1+7*t.val) • x.val) ((8*t.val) • c)
    have ht := t.property.1
    rw [norm_smul,norm_smul,hx,hc,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h
    unfold f
    linarith

def Annular (K : Set (E k)) := K ⊆ {x | 1/2 < ‖x‖ ∧ ‖x‖ < 1}

lemma offRim {K : Set (E k)} (hk : Annular K) (x : Disk k) (hx : ‖x.val‖ = 1) :
    x.val ∉ K := fun h => (hk h).2.ne hx

lemma smoothSmall (hk : 3 ≤ k) (A : Disk k → Aut U) (ha : Stable A) :
    ∃ (K : Set (E k)) (B : E k → Aut U), IsCompact K ∧ Annular K ∧
      (∀ x ∉ K, B x = IdE U) ∧ ContDiff ℝ ∞ (fun x => (B x).toLinearMap.toContinuousLinearMap) ∧
      Deform A (fun x => B x.val) := by
  obtain ⟨K,p,hK,sub,out,hp⟩ := concentrate hk A ha
  let a x := (A x).toLinearMap.toContinuousLinearMap
  have ca : Continuous a := continuous_clm_apply.mpr fun v =>
    ha.1.eval continuous_id (continuous_const (y := v))
  obtain ⟨δ,hd,inc⟩ := (isCompact_range ca).exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective (Set.range_subset_iff.mpr fun x => (A x).injective)
  let e := ContinuousLinearMap.id ℝ U
  obtain ⟨g,cg,near,supp⟩ := ((ca.comp p.continuous).sub (continuous_const (y := e))).exists_contDiff_approx
    ⊤ continuous_const (fun _ => hd)
  let b x := g x + e
  have cb : ContDiff ℝ ∞ b := cg.add contDiff_const
  let m (t : I) (x : E k) := a (p x) + t.val • (b x - a (p x))
  have bij (t : I) (x) : Function.Bijective (m t x).toLinearMap := by
    have hi : Function.Injective (m t x).toLinearMap := by
      apply inc
      apply mem_thickening_iff.mpr
      refine ⟨a (p x),Set.mem_range_self _,?_⟩
      have h : ‖b x - a (p x)‖ < δ := by
        have hh := near x
        rw [dist_eq_norm,Pi.sub_apply,Function.comp_apply] at hh
        rwa [show b x - a (p x) = g x - (a (p x) - e) by unfold b; abel]
      rw [dist_eq_norm,show m t x - a (p x) = t.val • (b x - a (p x)) by unfold m; abel,
        norm_smul,Real.norm_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt h
    exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let H t x := LinearEquiv.ofBijective (m t x).toLinearMap (bij t x)
  have endm (x) : m 1 x = b x := by simp [m]
  have off (t : I) (x) (hx : x ∉ K) : H t x = IdE U := by
    have ea : a (p x) = e := by unfold a; rw [ha.2 _ (out x hx)]; rfl
    have zero : g x = 0 := by
      by_contra hn
      have nz : (a ∘ p) x - e ≠ 0 := supp hn
      exact nz (by simp [ea])
    have me : m t x = e := by simp [m,b,zero,ea]
    ext1 v
    exact DFunLike.congr_fun me v
  refine ⟨K,H 1,hK,sub,off 1,?_,hp.trans ?_⟩
  · convert cb using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun (endm x) v
  refine ⟨fun z => H z.1 z.2.val,?_,?_,fun _ => rfl,fun t x hx => off t _ (offRim sub x hx)⟩
  · have cm : Continuous (fun z : I × Disk k => m z.1 z.2.val) := by
      have c := cb.continuous
      unfold m
      fun_prop
    exact (cm.comp continuous_fst).clm_apply continuous_snd
  · intro x
    ext1 v
    exact DFunLike.congr_fun (show m 0 x.val = a (p x.val) by simp [m]) v

open InnerProductSpace
open private smoothGS from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTransport

lemma interpolate (B R : E k → Aut U) (cb : Joint B) (cr : Joint R)
    (off : ∀ x : Disk k, ‖x.val‖ = 1 → B x.val = IdE U)
    (ro : ∀ x : Disk k, ‖x.val‖ = 1 → R x.val = IdE U)
    (di : ∀ z : I × Disk k, Function.Injective
      ((1-z.1.val) • (B z.2.val).toLinearMap + z.1.val • (R z.2.val).toLinearMap)) :
    Deform (fun x => B x.val) (fun x => R x.val) := by
  let D (z : I × Disk k) := (1-z.1.val) • (B z.2.val).toLinearMap +
    z.1.val • (R z.2.val).toLinearMap
  refine ⟨fun z => LinearEquiv.ofBijective (D z) ⟨di z,LinearMap.injective_iff_surjective.mp (di z)⟩,
    ?_,?_,?_,?_⟩
  · exact (((continuous_const (y := (1:ℝ))).sub continuous_fst.fst.subtype_val).smul
      (cb.eval continuous_fst.snd.subtype_val continuous_snd)).add
      (continuous_fst.fst.subtype_val.smul (cr.eval continuous_fst.snd.subtype_val continuous_snd))
  · intro x
    ext1 v
    change D (0,x) v = B x.val v
    simp [D]
  · intro x
    ext1 v
    change D (1,x) v = R x.val v
    simp [D]
  · intro t x hx
    ext1 v
    change D (t,x) v = v
    simp [D,off x hx,ro x hx,IdE,sub_smul]

lemma orthogonalize (A : Disk k → Aut (E (k+1))) (ha : Stable A) (hk : 3 ≤ k) :
    ∃ ρ : SupportedRotation k, Deform A (fun x => (ρ.rot x.val).toLinearEquiv) := by
  obtain ⟨K,B,hK,sub,off,cb,hb⟩ := smoothSmall hk A ha
  let p := EuclideanSpace.basisFun (Fin (k+1)) ℝ
  let f (x : E k) (i : Fin (k+1)) := B x (p i)
  have li (x) : LinearIndependent ℝ (f x) :=
    p.orthonormal.linearIndependent.map' (B x).toLinearMap (LinearMap.ker_eq_bot.mpr (B x).injective)
  have dim : Module.finrank ℝ (E (k+1)) = Fintype.card (Fin (k+1)) := by simp [E]
  let q x := gramSchmidtOrthonormalBasis dim (f x)
  let R x := p.equiv (q x) (Equiv.refl _)
  have qi (x i) : q x i = gramSchmidtNormed ℝ (f x) i :=
    gramSchmidtOrthonormalBasis_apply dim ((gramSchmidtNormed_linearIndependent (li x)).ne_zero i)
  have cq (i) : ContDiff ℝ ∞ (fun x => q x i) := by
    simp_rw [qi]
    apply contDiffOn_univ.mp
    exact smoothGS f Set.univ (fun l => (cb.clm_apply (contDiff_const (c := p l))).contDiffOn)
      (fun x _ => li x) i
  have cr : ContDiff ℝ ∞ (fun z : E k × E (k+1) => R z.1 z.2) := by
    simp only [R,p,OrthonormalBasis.equiv_apply_euclideanSpace]
    apply ContDiff.sum
    intro i _
    exact (((PiLp.proj 2 (fun _ : Fin (k+1) => ℝ) i : E (k+1) →L[ℝ] ℝ).contDiff).comp
      contDiff_snd).smul ((cq i).comp contDiff_fst)
  have ro (x) (hx : x ∉ K) : R x = LinearIsometryEquiv.refl ℝ _ := by
    apply p.toBasis.ext_linearIsometryEquiv
    intro i
    change R x (p i) = p i
    rw [show R x (p i) = q x i from OrthonormalBasis.equiv_apply_basis _ _ _ i]
    have fe : f x = ⇑p := by funext l; unfold f; rw [off x hx]; rfl
    unfold q
    rw [fe,gramSchmidtOrthonormalBasis_apply_of_orthogonal dim p.orthonormal.2
      (p.orthonormal.ne_zero i),p.orthonormal.norm_eq_one]
    simp
  refine ⟨⟨R,cr,K,hK,sub,ro⟩,hb.trans ?_⟩
  let D (z : I × Disk k) := (1-z.1.val) • (B z.2.val).toLinearMap +
    z.1.val • (R z.2.val).toLinearEquiv.toLinearMap
  have di (z) : Function.Injective (D z) := by
    apply LinearMap.injective_of_linearIndependent p.toBasis.span_eq
    let a : RelativeCore.Completion.Mono (k+1) (k+1) := ⟨f z.2.val,li _⟩
    have e : (D z) ∘ p.toBasis = RelativeCore.Completion.mix a z.1 := by
      funext i
      change _ + z.1.val • R z.2.val (p i) = _
      rw [show R z.2.val (p i) = q z.2.val i from OrthonormalBasis.equiv_apply_basis _ _ _ i,qi]
      rfl
    rw [e]
    exact RelativeCore.Completion.mix_independent a z.1
  exact interpolate B (fun x => (R x).toLinearEquiv)
    ((cb.continuous.comp continuous_fst).clm_apply continuous_snd) cr.continuous
    (fun x hx => off _ (offRim sub x hx))
    (fun x hx => congrArg LinearIsometryEquiv.toLinearEquiv (ro _ (offRim sub x hx))) di

def swapColumns (k j : ℕ) : ((E k × V j) × E (k+1)) ≃ₗ[ℝ] (Coord k × V j) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma conjugate {J : Disk k → U ≃ₗ[ℝ] W} {L : Disk k → Aut W}
    (cj : Joint J) (hl : Stable L) :
    Stable (fun x => ((J x).trans (L x)).trans (J x).symm) := by
  have ci : Joint (fun x => (J x).symm) := continuous_inverse_eval J cj
  refine ⟨ci.eval continuous_fst (hl.1.eval continuous_fst
    (cj.eval continuous_fst continuous_snd)),?_⟩
  intro x hx
  ext1 v
  simp [hl.2 x hx,IdE]

lemma cancel {J : Disk k → U ≃ₗ[ℝ] W} {L : Disk k → Aut W} {B : Disk k → Aut U}
    (cj : Joint J) (h : Deform (fun x => ((J x).trans (L x)).trans (J x).symm) B) :
    Deform (fun x => (J x).symm.trans ((B x).symm.trans ((J x).trans (L x))))
      (fun _ => IdE W) := by
  have cb := h.last
  have ci : Joint (fun x => (J x).symm) := continuous_inverse_eval J cj
  have bi : Joint (fun x => (B x).symm) := continuous_inverse_eval B cb.1
  obtain ⟨H,ch,h0,h1,hr⟩ := h
  refine ⟨fun z => (J z.2).symm.trans ((B z.2).symm.trans ((H z).trans (J z.2))),?_,?_,?_,?_⟩
  · exact cj.eval continuous_fst.snd (ch.eval continuous_fst
      (bi.eval continuous_fst.snd (ci.eval continuous_fst.snd continuous_snd)))
  · intro x
    ext1 v
    simp [h0]
  · intro x
    ext1 v
    simp [h1,IdE]
  · intro t x hx
    ext1 v
    simp [hr t x hx,cb.2 x hx,IdE]

theorem correction : OpenCoreSpec.correction := by
  intro k hk j d J L cj cl rimL
  let P := swapColumns k j
  let D x := P.trans (J x)
  have cd : Joint D := Continuous.comp cj
    (continuous_fst.prodMk (P.toContinuousLinearEquiv.continuous.comp continuous_snd))
  have s := conjugate (L := L) cd ⟨cl,rimL⟩
  obtain ⟨B,hB,sB⟩ := reduce _ s (by simp [E])
  obtain ⟨ρ,hρ⟩ := orthogonalize B sB hk
  obtain ⟨H,ch,h0,h1,hr⟩ := cancel (L := L) cd
    (hB.trans (hρ.block (E k × V j)))
  exact ⟨ρ,fun t x => H (t,x),ch,h0,h1,hr⟩

end IndexGeometry.TOP08.OpenCoreTwist
