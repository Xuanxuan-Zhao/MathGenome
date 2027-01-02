import Mathlib.Topology.Homotopy.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingAngles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryTraceTangents
noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.TOP05.BordismSpec Set Filter
namespace IndexGeometry.TOP08.SurgeryTraceTangents
variable {W : Type} [TopologicalSpace W]
open Module Matrix
/-- Read a varying linear operator from its values on a continuous moving
basis. There is no preferred global trivialization of the coefficients. -/
theorem continuous_in_basis {I K H : Type} [Fintype I]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : W → Basis I ℝ K) (P : W → K →ₗ[ℝ] H)
    (hb : ∀ i, Continuous fun w => B w i)
    (hp : ∀ i, Continuous fun w => P w (B w i)) :
    Continuous (fun y : W × K => P y.1 y.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y
  let b := B y.1
  have hc (i : I) : Continuous (fun v => b.repr v i) :=
    (b.coord i).continuous_of_finiteDimensional
  have hm : Continuous fun w => b.toMatrix (B w) :=
    continuous_matrix fun i j => (hc i).comp (hb j)
  have hi : Continuous (fun w => (B w).toMatrix b) := by
    have eq (w : W) : (B w).toMatrix b = (b.toMatrix (B w))⁻¹ :=
      (Matrix.inv_eq_left_inv ((B w).toMatrix_mul_toMatrix_flip b)).symm
    simp_rw [eq]
    apply continuous_iff_continuousAt.mpr
    intro w
    have h : IsUnit (b.toMatrix (B w)).det := by
      have ht := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip (B w))
      rw [Matrix.det_mul, Matrix.det_one] at ht
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (ht.trans_ne one_ne_zero))
    exact (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt h.unit)).comp
      (f := fun x => b.toMatrix (B x)) (hm.continuousAt (x := w))
  have cv : Continuous fun z : W × K =>
      ((B z.1).toMatrix b) *ᵥ (fun i => b.repr z.2 i) :=
    (hi.comp continuous_fst).matrix_mulVec (continuous_pi fun i => (hc i).comp continuous_snd)
  have c := continuous_finsetSum Finset.univ (fun (i : I) _ =>
    ((continuous_apply i).comp cv).smul ((hp i).comp continuous_fst))
  apply Continuous.continuousAt (c.congr ?_)
  intro z
  change ∑ i, ((B z.1).toMatrix b *ᵥ b.repr z.2) i • P z.1 (B z.1 i) = _
  rw [Basis.toMatrix_mulVec_repr]
  simpa only [map_sum,map_smul] using congrArg (P z.1) ((B z.1).sum_repr z.2)
end IndexGeometry.TOP08.SurgeryTraceTangents
namespace IndexGeometry.TOP08.Angles
open JointTopology.HandleData Surgery
open scoped Real
open private z c rot turn patch smoothZ smoothRot zray angle turn_ray patch_open
  turn_smooth upperPolar in_patch from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingAngles

namespace TraceRim

def theta (u : Plane) := (rot u).arg + c

theorem polar (u : Plane) : ray ‖z u‖ (theta u) = u := by
  apply Complex.equivRealProdCLM.symm.injective
  change z _ = z u
  rw [zray,theta,Complex.ofReal_add,add_mul,Complex.exp_add,← mul_assoc]
  have h : ‖rot u‖ = ‖z u‖ := by
    rw [rot,norm_mul,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,mul_one]
  rw [← h,Complex.norm_mul_exp_arg_mul_I,rot,mul_assoc,← Complex.exp_add,
    neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]

theorem theta_smooth {u : Plane} (h : u ∈ patch) : ContDiffAt ℝ ∞ theta u := by
  have hl : ContDiffAt ℝ ∞ (fun v => Complex.log (rot v)) u :=
    ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp u smoothRot.contDiffAt
  unfold theta
  simp_rw [← Complex.log_im]
  exact (Complex.imCLM.contDiff.contDiffAt.comp u hl).add contDiffAt_const

theorem recover {r t : ℝ} (hr : 0 < r) (ht : t-c ∈ Ioo (-π) π) :
    theta (ray r t) = t := by
  have he : rot (ray r t) = r * Complex.exp ((↑(t - c) : ℂ) * Complex.I) := by
    rw [rot,zray,mul_assoc,← Complex.exp_add,Complex.ofReal_sub,sub_mul,neg_mul,sub_eq_add_neg]
  unfold theta
  rw [he,Complex.exp_mul_I,Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1,ht.2.le⟩,sub_add_cancel]

theorem upper_regular (u : Upper) (hu : u.val ≠ 0) :
    u.val ∈ patch ∧ 0 < ‖z u.val‖ ∧ theta u.val ∈ Icc 0 π := by
  obtain ⟨r,t,hr,ht,e⟩ := sectorEquiv.1 u
  have h : 0 < r := hr.lt_of_ne (by
    intro he
    exact hu (by rw [e,← he]; simp [ray]))
  have ha := angle h (t := t) ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩
  rw [e]
  refine ⟨ha.2,?_,?_⟩
  · rw [zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hr]
    exact h
  · rwa [theta,ha.1,sub_add_cancel]

theorem turn_inverse (u : Upper) (hu : u.val ≠ 0) {k : ℝ} (hk : k ∈ Icc 1 (3/2)) :
    turn k⁻¹ ∘ turn k =ᶠ[𝓝 u.val] id := by
  obtain ⟨hp,hr,ht⟩ := upper_regular u hu
  have hb : k * theta u.val - c ∈ Ioo (-π) π := by
    have h0 := mul_nonneg (show 0 ≤ k by linarith [hk.1]) ht.1
    have h1 := mul_le_mul hk.2 ht.2 ht.1 (by norm_num)
    unfold c
    constructor <;> linarith [Real.pi_pos]
  have hc : ContinuousAt (fun v => k * theta v - c) u.val :=
    (continuousAt_const.mul (theta_smooth hp).continuousAt).sub continuousAt_const
  filter_upwards [hc.eventually (isOpen_Ioo.eventually_mem hb),
    (smoothZ.continuous.norm.continuousAt (lt_mem_nhds hr))] with v hv hn
  change ray ‖z (ray ‖z v‖ (k * theta v))‖ (k⁻¹ * theta (ray ‖z v‖ (k * theta v))) = v
  rw [recover hn hv,inv_mul_cancel_left₀ (by linarith [hk.1] : k ≠ 0),
    zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),polar]

theorem regular_derivative (u : Upper) (hu : u.val ≠ 0) {k : ℝ} (hk : k ∈ Icc 1 (3/2)) :
    Function.Bijective (fderiv ℝ (turn k) u.val) := by
  obtain ⟨hp,hr,ht⟩ := upper_regular u hu
  have h : turn k u.val ∈ patch := by
    exact (angle hr (t := k * theta u.val) ⟨mul_nonneg (by linarith [hk.1]) ht.1,
      by nlinarith [mul_le_mul hk.2 ht.2 ht.1 (by norm_num : (0:ℝ) ≤ 3/2)]⟩).2
  have hd := ((turn_smooth k⁻¹ h).differentiableAt (by simp)).hasFDerivAt.comp u.val
    ((turn_smooth k hp).differentiableAt (by simp)).hasFDerivAt
  have he := (hd.congr_of_eventuallyEq (turn_inverse u hu hk).symm).fderiv
  rw [fderiv_id] at he
  suffices hi : Function.Injective (fderiv ℝ (turn k) u.val) from
    ⟨hi,LinearMap.injective_iff_surjective (f := (fderiv ℝ (turn k) u.val).toLinearMap) |>.mp hi⟩
  intro v w h
  have hv := DFunLike.congr_fun he v
  have hw := DFunLike.congr_fun he w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hv hw
  exact hv.trans ((congrArg _ h).trans hw.symm)

theorem derivative_cont (k : ℝ) {u : Plane} (hu : u ∈ patch) :
    ContinuousAt (fun q : ℝ × Plane => fderiv ℝ (turn q.1) q.2) (k,u) := by
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun q : ℝ × Plane => turn q.1))
      ((k,u),u) := by
    have hn : z u ≠ 0 := fun h => Complex.slitPlane_ne_zero hu (by rw [rot,h,zero_mul])
    have hr := smoothZ.contDiffAt.norm ℂ hn
    have ht := theta_smooth hu
    change ContDiffAt ℝ ∞ (fun q : (ℝ × Plane) × Plane =>
      ray ‖z q.2‖ (q.1.1 * theta q.2)) ((k,u),u)
    unfold ray
    have cr : ContDiffAt ℝ ∞ (fun q : (ℝ × Plane) × Plane => ‖z q.2‖) ((k,u),u) :=
      hr.comp (f := Prod.snd) ((k,u),u) contDiffAt_snd
    have ct : ContDiffAt ℝ ∞ (fun q : (ℝ × Plane) × Plane => theta q.2) ((k,u),u) :=
      ht.comp (f := Prod.snd) ((k,u),u) contDiffAt_snd
    fun_prop
  exact (hs.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).continuousAt

def scale (a : ℝ) (u : Upper) := max 1 (min (3/2) (‖z u.val‖ / a))

theorem scale_bounds (a : ℝ) (u : Upper) : scale a u ∈ Icc 1 (3/2) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

open scoped Classical in
def correction (a : ℝ) (u : Upper) : Plane ≃ₗ[ℝ] Plane :=
  if h : u.val = 0 then LinearEquiv.refl ℝ _ else
    LinearEquiv.ofBijective (fderiv ℝ (turn (scale a u)) u.val).toLinearMap
      (regular_derivative u h (scale_bounds a u))

theorem correction_apply (a : ℝ) {u : Upper} (hu : u.val ≠ 0) (v : Plane) :
    correction a u v = fderiv ℝ (turn (scale a u)) u.val v := by
  rw [correction,dite_eq_right hu]
  rfl

theorem correction_small {a : ℝ} (ha : 0 < a) {u : Upper} (h : ‖z u.val‖ ≤ a) :
    correction a u = LinearEquiv.refl ℝ Plane := by
  by_cases hu : u.val = 0
  · rw [correction,dite_eq_left hu]
  have h1 : scale a u = 1 := max_eq_left (min_le_of_right_le ((div_le_one ha).mpr h))
  have e : turn 1 = id := by
    ext x : 1
    change ray ‖z x‖ (1 * theta x) = x
    rw [one_mul,polar]
  apply LinearEquiv.ext
  intro v
  rw [correction_apply a hu,h1,e,fderiv_id]
  rfl

theorem correction_large {a : ℝ} (ha : 0 < a) {u : Upper} (h : 2*a ≤ ‖z u.val‖)
    (v : Plane) :
    correction a u v = fderiv ℝ (turn (3/2)) u.val v := by
  have hu : u.val ≠ 0 := by
    intro he
    rw [he,show z 0 = 0 from rfl,norm_zero] at h
    linarith
  have hk : scale a u = 3/2 := by
    rw [scale,min_eq_left ((le_div_iff₀ ha).mpr (by linarith)),max_eq_right (by norm_num)]
  rw [correction_apply a hu,hk]

theorem correction_cont {a : ℝ} (ha : 0 < a) :
    Continuous fun q : Upper × Plane => correction a q.1 q.2 := by
  have cr : Continuous fun q : Upper × Plane => ‖z q.1.val‖ :=
    (smoothZ.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm
  have cs : Continuous fun q : Upper × Plane => scale a q.1 :=
    continuous_const.max (continuous_const.min (cr.div_const _))
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases h : q.1.val = 0
  · have h0 : ‖z q.1.val‖ < a := by rwa [h,show z 0 = 0 from rfl,norm_zero]
    apply continuous_snd.continuousAt.congr
    filter_upwards [cr.continuousAt (gt_mem_nhds h0)] with y hy
    rw [correction_small ha (le_of_lt hy)]
    rfl
  · have hd := derivative_cont (scale a q.1) (upper_regular q.1 h).1
    have hh := hd.comp (x := q) (cs.prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt
    apply (hh.clm_apply continuous_snd.continuousAt).congr
    filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (eventually_ne_nhds h)] with y hy
    exact (correction_apply a hy y.2).symm

theorem correction_inverse_cont {a : ℝ} (ha : 0 < a) :
    Continuous fun q : Upper × Plane => (correction a q.1).symm q.2 := by
  let b := Module.finBasis ℝ Plane
  apply SurgeryTraceTangents.continuous_in_basis
    (fun u => b.map (correction a u)) (fun u => (correction a u).symm.toLinearMap)
  · intro i
    exact (correction_cont ha).comp (continuous_id.prodMk (continuous_const (y := b i)))
  · intro i
    simp only [Module.Basis.map_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact continuous_const

/-- The correction belongs to the actual sector map, independent of
which homeomorphism witnessing the upstream angle formula was selected. -/
theorem rim_comparison (e : Upper ≃ₜ Wide)
    (he : ∀ (r t : ℝ), 0 ≤ r → t ∈ Icc 0 π → ∀ x : Upper,
      x.val = ray r t → (e x).val = ray r (3/2*t)) (a : ℝ) (ha : 0 < a) :
    ∃ (f : Plane → Plane) (C : Upper → Plane ≃ₗ[ℝ] Plane),
      (∀ u : Upper, f u.val = (e u).val) ∧
      (∀ u : Upper, u.val ≠ 0 → ContDiffAt ℝ ∞ f u.val) ∧
      Continuous (fun y : Upper × Plane => C y.1 y.2) ∧
      Continuous (fun y : Upper × Plane => (C y.1).symm y.2) ∧
      (∀ r t : ℝ, 0 ≤ r → r ≤ a → ∀ u : Upper, u.val = ray r t →
        C u = LinearEquiv.refl ℝ Plane) ∧
      (∀ r t : ℝ, 2*a ≤ r → ∀ u : Upper, u.val = ray r t →
        ∀ v, C u v = fderiv ℝ f u.val v) := by
  refine ⟨turn (3/2),correction a,?_,fun u h => turn_smooth _ (upper_regular u h).1,
    correction_cont ha,correction_inverse_cont ha,?_,?_⟩
  · intro u
    obtain ⟨r,t,hr,ht,h⟩ := sectorEquiv.1 u
    rw [he r t hr ht u h,h]
    exact turn_ray _ hr ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩
  · intro r t hr h u hu
    apply correction_small ha
    rwa [hu,zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hr]
  · intro r t h u hu
    apply correction_large ha
    rwa [hu,zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ r)]

end TraceRim
end IndexGeometry.TOP08.Angles

namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal Module
open scoped RealInnerProductSpace
variable {p r : ℕ}

def sphereD (x : S p) : DiskSpace p →ₗ[ℝ] DiskSpace (p+1) :=
  (mvfderiv 𝓘(ℝ,DiskSpace p) (fun a : S p => a.val) x).toLinearMap

/-- Inward radial speed followed by angular velocity. -/
def polarMap (x : S p) (ρ : ℝ) : ℝ × DiskSpace p →ₗ[ℝ] DiskSpace (p+1) :=
  ρ • ((sphereD x).comp (LinearMap.snd ℝ _ _)) -
    (LinearMap.fst ℝ _ _).smulRight x.val

theorem polarMap_injective (x : S p) {ρ : ℝ} (h : ρ ≠ 0) :
    Function.Injective (polarMap x ρ) := by
  let : Fact (finrank ℝ (JointTopology.HandleData.V (p+1)) = p+1) := ⟨by simp [JointTopology.HandleData.V]⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨t,v⟩ he
  change ρ • sphereD x v - t • x.val = 0 at he
  have eq := sub_eq_zero.mp he
  let K := Submodule.span ℝ {x.val}
  have ho : sphereD x v ∈ Kᗮ := by
    unfold K
    rw [← range_mvfderiv_subtypeVal (n := p) x]
    exact ⟨v,rfl⟩
  have hz : t • x.val = 0 := by
    apply (Submodule.disjoint_def.mp K.orthogonal_disjoint)
    · exact K.smul_mem _ (Submodule.mem_span_singleton_self _)
    · rw [← eq]
      exact Kᗮ.smul_mem _ ho
  have hx : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hv : sphereD x v = 0 := (smul_eq_zero.mp (eq.trans hz)).resolve_left h
  have hi : Function.Injective (sphereD x) := injective_mvfderiv_subtypeVal_sphere (n := p) x
  exact Prod.ext ((smul_eq_zero.mp hz).resolve_right hx) (hi (hv.trans (map_zero _).symm))

def polarEquiv (x : S p) {ρ : ℝ} (h : ρ ≠ 0) :
    (ℝ × DiskSpace p) ≃ₗ[ℝ] DiskSpace (p+1) :=
  (polarMap x ρ).linearEquivOfInjective (polarMap_injective x h)
    (by simp [finrank_prod,DiskSpace,JointTopology.HandleData.V,Nat.add_comm])

def wallEquiv (u : Foot p r) :
    (ℝ × DiskSpace p × DiskSpace (r+1)) ≃ₗ[ℝ] Directions p r :=
  (LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    ((polarEquiv u.1 one_ne_zero).prodCongr (LinearEquiv.refl ℝ _))

theorem wallEquiv_apply (u : Foot p r) (t : ℝ) (v : DiskSpace p × DiskSpace (r+1)) :
    wallEquiv u (t,v) = wallVector u t v := by
  change ((1:ℝ) • sphereD u.1 v.1 - t • u.1.val,v.2) = _
  rw [one_smul]
  rfl

open JointTopology.HandleData
abbrev Slice (p r : ℕ) := Plane × DiskSpace p × DiskSpace r

/-- The raw plane has coordinates (second radius minus one, depth).
Both disk polar maps take *inward* speeds. -/
def speeds (p r : ℕ) (C : Plane ≃ₗ[ℝ] Plane) :
    Slice p r ≃ₗ[ℝ] (ℝ × DiskSpace p) × ℝ × DiskSpace r :=
  ((C.trans ((LinearEquiv.prodComm ℝ ℝ ℝ).trans (LinearEquiv.neg ℝ))).prodCongr
    (LinearEquiv.refl ℝ _)).trans (LinearEquiv.prodProdProdComm ℝ _ _ _ _)

def diskFrame (z : RingFace p r) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (C : Plane ≃ₗ[ℝ] Plane) : Slice p r ≃ₗ[ℝ] Directions p r :=
  (speeds p r C).trans ((polarEquiv z.1 ha).prodCongr (polarEquiv z.2 hb))

def footFrame (z : RingFace p r) {b : ℝ} (hb : b ≠ 0)
    (C : Plane ≃ₗ[ℝ] Plane) :
    Slice p r ≃ₗ[ℝ] ℝ × DiskSpace p × DiskSpace (r+1) :=
  (speeds p r C).trans (((LinearEquiv.refl ℝ _).prodCongr
    (polarEquiv z.2 hb)).trans (LinearEquiv.prodAssoc ℝ _ _ _))

theorem diskFrame_apply (z : RingFace p r) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (C : Plane ≃ₗ[ℝ] Plane) (v : Slice p r) :
    diskFrame z ha hb C v =
      (a • sphereD z.1 v.2.1 + (C v.1).2 • z.1.val,
       b • sphereD z.2 v.2.2 + (C v.1).1 • z.2.val) := by
  change (a • sphereD z.1 v.2.1 - (-(C v.1).2) • z.1.val,
       b • sphereD z.2 v.2.2 - (-(C v.1).1) • z.2.val) = _
  simp only [neg_smul,sub_neg_eq_add]

variable {M : GEO12.Manifold}

def attachEquiv (A : Datum M p r) (u : Foot p r) :
    (DiskSpace p × DiskSpace (r+1)) ≃ₗ[ℝ] GEO12.Tangent M (A.a u) :=
  LinearEquiv.ofBijective (differential (M := M) A.a (u.1,u.2.val)).toLinearMap
    (A.rank _ u.2.property)

def cylFrame (A : Datum M p r) (z : RingFace p r) (y : D r) {b : ℝ}
    (hb : b ≠ 0) (C : Plane ≃ₗ[ℝ] Plane) :
    Slice p r ≃ₗ[ℝ] ℝ × GEO12.Tangent M (A.a (z.1,y)) :=
  (footFrame z hb C).trans ((LinearEquiv.refl ℝ _).prodCongr (attachEquiv A (z.1,y)))

theorem seam (A : Datum M p r) (z : RingFace p r) (y : D r) {b : ℝ}
    (hb : b ≠ 0) (C : Plane ≃ₗ[ℝ] Plane) (t : ℝ) (v : DiskSpace p × DiskSpace (r+1)) :
    (cylFrame A z y hb C).symm (t,differential (M := M) A.a (z.1,y.val) v) =
    (diskFrame z one_ne_zero hb C).symm (wallVector (z.1,y) t v) := by
  rw [← wallEquiv_apply]
  let w := (footFrame z hb C).symm (t,v)
  have eq : footFrame z hb C w = (t,v) := LinearEquiv.apply_symm_apply _ _
  have hl : cylFrame A z y hb C w = (t,differential (M := M) A.a (z.1,y.val) v) := by
    rw [cylFrame,LinearEquiv.trans_apply,eq]
    rfl
  have hr : diskFrame z one_ne_zero hb C w = wallEquiv (z.1,y) (t,v) :=
    congrArg (wallEquiv (z.1,y)) eq
  exact ((cylFrame A z y hb C).symm_apply_eq.mpr hl.symm).trans
    ((diskFrame z one_ne_zero hb C).symm_apply_eq.mpr hr.symm).symm

section Continuity
variable {X K B : Type} [TopologicalSpace X]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- Recover continuity in a moving injective frame, by projecting onto
the frame at the point under consideration. -/
theorem recover (F : X → K →ₗ[ℝ] B) (v : X → K) (x : X)
    (hi : Function.Injective (F x)) (hc : ∀ w, ContinuousAt (fun y => F y w) x)
    (hv : ContinuousAt (fun y => F y (v y)) x) : ContinuousAt v x := by
  obtain ⟨P,hp⟩ := (F x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let G := fun y => (P.comp (F y)).toContinuousLinearMap
  have h : G x = 1 := by
    unfold G
    rw [hp]
    rfl
  have cg : ContinuousAt G x := continuousAt_clm_apply.mpr fun w =>
    P.continuous_of_finiteDimensional.continuousAt.comp (hc w)
  have hu : IsUnit (G x) := h.symm ▸ isUnit_one
  have ci : ContinuousAt Ring.inverse (G x) := NormedRing.inverse_continuousAt hu.unit
  have cv := P.continuous_of_finiteDimensional.continuousAt.comp hv
  apply ((ci.comp cg).clm_apply cv).congr
  filter_upwards [cg.eventually (Units.isOpen.eventually_mem hu)] with y hy
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel (G y) hy) (v y))


open Bundle
theorem recoverTime {V H N : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace H] [TopologicalSpace N]
    (I : ModelWithCorners ℝ V H) [ChartedSpace H N] [IsManifold I 1 N]
    (g : X → N)
    (F : ∀ y, (ℝ × TangentSpace I (g y)) →ₗ[ℝ] B)
    (v : ∀ y, ℝ × TangentSpace I (g y)) (x : X) (cg : ContinuousAt g x)
    (hi : Function.Injective (F x))
    (hc : ∀ (t : ℝ) (w : ∀ y, TangentSpace I (g y)),
      ContinuousAt (fun y => (⟨g y,w y⟩ : TangentBundle I N)) x →
      ContinuousAt (fun y => F y (t,w y)) x)
    (hv : ContinuousAt (fun y => F y (v y)) x) :
    ContinuousAt (fun y => ((v y).1,(⟨g y,(v y).2⟩ : TangentBundle I N))) x := by
  let e := trivializationAt V (TangentSpace I) (g x)
  have hx : g x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hn := cg.eventually (e.open_baseSet.eventually_mem hx)
  let L (y : X) := (LinearMap.id (R := ℝ) (M := ℝ)).prodMap (e.symmL ℝ (g y)).toLinearMap
  let w (y : X) := ((v y).1,(e ⟨g y,(v y).2⟩).2)
  have cw : ContinuousAt w x := by
    apply recover (fun y => (F y).comp (L y))
    · apply hi.comp
      rintro ⟨s,u⟩ ⟨t,z⟩ he
      have hu : e.symmL ℝ (g x) u = e.symmL ℝ (g x) z := congrArg Prod.snd he
      have hw := congrArg (e.continuousLinearMapAt ℝ (g x)) hu
      rw [e.continuousLinearMapAt_symmL hx,e.continuousLinearMapAt_symmL hx] at hw
      have hs : s = t := congrArg Prod.fst he
      exact Prod.ext hs hw
    · rintro ⟨t,u⟩
      apply hc t (fun y => e.symmL ℝ (g y) u)
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨cg, (continuousAt_const (y := u)).congr ?_⟩
      filter_upwards [hn] with y hy
      change u = (e ⟨g y,e.symmL ℝ (g y) u⟩).2
      rw [e.symmL_apply hy,e.mk_symm hy,e.apply_symm_apply' hy]
    · apply hv.congr
      filter_upwards [hn] with y hy
      apply congrArg (F y)
      exact Prod.ext rfl (by
        change (v y).2 = e.symmL ℝ (g y) (e ⟨g y,(v y).2⟩).2
        rw [e.symmL_apply hy,e.symm_apply_apply_mk hy])
  refine cw.fst.prodMk ?_
  rw [FiberBundle.continuousAt_totalSpace]
  exact ⟨cg,cw.snd⟩


theorem inverseAlong (D : X → Submodule ℝ B) (g : X → M) (cg : Continuous g)
    (L : ∀ y, (ℝ × GEO12.Tangent M (g y)) ≃ₗ[ℝ] D y)
    (c : ∀ (t : ℝ), Continuous fun a : {z : X × TangentBundle M.model M //
      z.2.proj = g z.1} => (L a.val.1 (t,a.val.2.2)).val) :
    Continuous fun a : {z : X × B // z.2 ∈ D z.1} =>
      let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
      (v.1,(⟨g a.val.1,v.2⟩ : TangentBundle M.model M)) := by
  let Z := {z : X × B // z.2 ∈ D z.1}
  let q := fun a : Z => a.val.1
  have cq : Continuous q := continuous_subtype_val.fst
  let v := fun a : Z => (L a.val.1).symm ⟨a.val.2,a.property⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  apply recoverTime M.model (g ∘ q) (fun b => (D (q b)).subtype.comp (L (q b)).toLinearMap)
    v a (cg.comp cq).continuousAt (Subtype.val_injective.comp (L (q a)).injective)
  · intro t w hw
    let k : Z → {z : X × TangentBundle M.model M // z.2.proj = g z.1} :=
      fun y => ⟨(q y,⟨g (q y),w y⟩),rfl⟩
    have ck : ContinuousAt k a := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (cq.continuousAt.prodMk hw)
    exact (c t).continuousAt.comp ck
  · apply continuous_subtype_val.snd.continuousAt.congr
    filter_upwards with y
    exact congrArg Subtype.val ((L (q y)).apply_symm_apply ⟨y.val.2,y.property⟩).symm

theorem inverseFixed (D : X → Submodule ℝ B) (J : ∀ x, K ≃ₗ[ℝ] D x)
    (c : ∀ w, Continuous fun x => (J x w).val) :
    Continuous fun a : {z : X × B // z.2 ∈ D z.1} =>
      (J a.val.1).symm ⟨a.val.2,a.property⟩ := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply recover (fun y : {z : X × B // z.2 ∈ D z.1} =>
    (D y.val.1).subtype.comp (J y.val.1).toLinearMap) _ a
    (Subtype.val_injective.comp (J a.val.1).injective)
  · exact fun w => ((c w).comp continuous_subtype_val.fst).continuousAt
  · apply continuous_subtype_val.snd.continuousAt.congr
    filter_upwards with y
    exact congrArg Subtype.val ((J y.val.1).apply_symm_apply ⟨y.val.2,y.property⟩).symm

end Continuity

open NormalSpec NormalMapSpec PDSpec
variable {d m : ℕ}

def productD (m : ℕ) (u : M → Coord d) (x : M) :
    (ℝ × GEO12.Tangent M x) →ₗ[ℝ] Ambient (d+m) :=
  (LinearMap.id (R := ℝ) (M := ℝ)).prodMap
    (NormalBundles.join.comp ((LinearMap.inl ℝ _ (Coord m)).comp (derivative M u x)))

theorem productD_injective {u : M → Coord d} (hu : Embedded M u) (m : ℕ) (x : M) :
    Function.Injective (productD (M := M) m u x) := by
  rintro ⟨s,v⟩ ⟨t,w⟩ he
  have ht : s = t := congrArg Prod.fst he
  have hw : NormalBundles.join (derivative M u x v,(0 : Coord m)) =
      NormalBundles.join (derivative M u x w,0) := congrArg Prod.snd he
  exact Prod.ext ht (hu.2.2 x (congrArg Prod.fst (NormalBundles.join_inj hw)))

def ontoPlane {B K : Type} [AddCommGroup B] [Module ℝ B] [AddCommGroup K] [Module ℝ K]
    (F : K →ₗ[ℝ] B) (hi : Function.Injective F) (T : Submodule ℝ B)
    (he : (T : Set B) = Set.range F) : K ≃ₗ[ℝ] T :=
  (LinearEquiv.ofInjective F hi).trans (LinearEquiv.ofEq _ _ (SetLike.coe_injective he.symm))

theorem productComparison {X : Type} [TopologicalSpace X]
    {u : M → Coord d} (hu : Embedded M u) (m : ℕ)
    (g : X → M) (cg : Continuous g) (T : X → Submodule ℝ (Ambient (d+m)))
    (he : ∀ x, (T x : Set _) = Set.range (fun v : ℝ × GEO12.Tangent M (g x) =>
      (v.1, Fin.append (derivative M u (g x) v.2) (0 : Coord m)))) :
    ∃ L : ∀ y, (ℝ × GEO12.Tangent M (g y)) ≃ₗ[ℝ] T y,
      (∀ y t v, (L y (t,v)).val =
        (t, Fin.append (derivative M u (g y) v) (0 : Coord m))) ∧
      Continuous fun a : {z : X × Ambient (d+m) // z.2 ∈ T z.1} =>
        let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
        (v.1,(⟨g a.val.1,v.2⟩ : TangentBundle M.model M)) := by
  let L := fun y => ontoPlane _ (productD_injective hu m (g y)) (T y) (he y)
  refine ⟨L,fun _ _ _ => rfl,inverseAlong T g cg L ?_⟩
  intro t
  let X' := {z : X × TangentBundle M.model M // z.2.proj = g z.1}
  let j := fun a : X' => a.val.2
  have cj : Continuous j := continuous_subtype_val.snd
  have cv := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord d)).continuous.snd.comp
    (hu.1.continuous_tangentMap (by simp))).comp cj
  have cp := (NormalBundles.join (d := d) (e := m)).continuous_of_finiteDimensional
  apply (continuous_const (y := t) |>.prodMk
    (cp.comp (cv.prodMk (continuous_const (y := (0 : Coord m)))))).congr
  rintro ⟨⟨x,⟨y,v⟩⟩,h⟩
  change y = g x at h
  subst y
  rfl

abbrev Angular (p : ℕ) := TangentBundle 𝓘(ℝ,DiskSpace p) (S p)

theorem polar_cont {X : Type} [TopologicalSpace X] (g : X → S p) (cg : Continuous g)
    (ρ : X → ℝ) (cr : Continuous ρ) (hr : ∀ x, ρ x ≠ 0)
    (v : X → DiskSpace (p+1)) (cv : Continuous v) :
    Continuous fun x =>
      let w := (polarEquiv (g x) (hr x)).symm (v x)
      (w.1,(⟨g x,w.2⟩ : Angular p)) := by
  have : Fact (finrank ℝ (DiskSpace (p+1)) = p+1) := ⟨by simp [DiskSpace,JointTopology.HandleData.V]⟩
  let u := fun x => (polarEquiv (g x) (hr x)).symm (v x)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply recoverTime 𝓘(ℝ,DiskSpace p) g (fun y => polarMap (g y) (ρ y)) u x cg.continuousAt
    (polarMap_injective _ (hr x))
  · intro t w hw
    have h : ContMDiff 𝓘(ℝ,DiskSpace p) 𝓘(ℝ,DiskSpace (p+1)) ∞
        (fun z : S p => z.val) := contMDiff_coe_sphere
    have c := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,DiskSpace (p+1))).continuous.snd.comp
      (h.continuous_tangentMap (by simp))).continuousAt.comp hw
    exact (cr.continuousAt.smul c).sub
      (continuousAt_const.smul (continuous_subtype_val.comp cg).continuousAt)
  · apply cv.continuousAt.congr
    filter_upwards with y
    exact ((polarEquiv (g y) (hr y)).apply_symm_apply (v y)).symm

section SliceContinuity
variable {X : Type} [TopologicalSpace X] (z : X → RingFace p r)
    (cz : Continuous z) (a b : X → ℝ) (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ x, a x ≠ 0) (hb : ∀ x, b x ≠ 0)
    (C : X → Plane ≃ₗ[ℝ] Plane)
    (cc : ∀ v : X → Plane, Continuous v → Continuous fun x => (C x).symm (v x))

def bundleSlice (z : RingFace p r) (w : Slice p r) : Plane × Angular p × Angular r :=
  (w.1,⟨z.1,w.2.1⟩,⟨z.2,w.2.2⟩)

include cz ca cb cc in
theorem diskFrame_cont (v : X → Directions p r) (cv : Continuous v) :
    Continuous fun x => bundleSlice (z x)
      ((diskFrame (z x) (ha x) (hb x) (C x)).symm (v x)) := by
  have c₁ := polar_cont _ cz.fst _ ca ha _ cv.fst
  have c₂ := polar_cont _ cz.snd _ cb hb _ cv.snd
  exact (cc _ ((c₂.fst.prodMk c₁.fst).neg)).prodMk (c₁.snd.prodMk c₂.snd)

include cz cb cc in
theorem footFrame_cont (t : X → ℝ) (ct : Continuous t)
    (v : X → DiskSpace p) (cv : Continuous fun x => (⟨(z x).1,v x⟩ : Angular p))
    (w : X → DiskSpace (r+1)) (cw : Continuous w) :
    Continuous fun x => bundleSlice (z x)
      ((footFrame (z x) (hb x) (C x)).symm (t x,v x,w x)) := by
  have c₂ := polar_cont _ cz.snd _ cb hb _ cw
  exact (cc _ ((c₂.fst.prodMk ct).neg)).prodMk (cv.prodMk c₂.snd)

end SliceContinuity

abbrev FootTangent (p r : ℕ) :=
  TangentBundle (model p r) (S p × DiskSpace (r+1))

def footBase (u : Foot p r) : S p × DiskSpace (r+1) := (u.1,u.2.val)

theorem attach_cont {X : Type} [TopologicalSpace X] (A : Datum M p r)
    (u : X → Foot p r)
    (v : X → DiskSpace p × DiskSpace (r+1))
    (cv : Continuous fun x => (⟨footBase (u x),v x⟩ : FootTangent p r)) :
    Continuous fun x =>
      (⟨A.a (u x),attachEquiv A (u x) (v x)⟩ : TangentBundle M.model M) := by
  have h := A.smooth.continuousOn_tangentMapWithin (by simp) (IndexGeometry.TOP08.Rounding.cut_unique p r)
  apply (h.comp_continuous cv (fun x => (u x).2.property)).congr
  intro x
  have he : Surgery.extend (M := M) A.a (footBase (u x)) = A.a (u x) := by
    rw [Surgery.extend, dite_eq_left (show ‖(footBase (u x)).2‖ ≤ 1 from (u x).2.property)]
    rfl
  exact Bundle.TotalSpace.ext he (heq_of_eq rfl)

theorem attach_inverse_cont {X : Type} [TopologicalSpace X] (A : Datum M p r)
    {f : M → Coord d} (hf : Embedded M f)
    (u : X → Foot p r) (cu : Continuous u)
    (v : ∀ x, GEO12.Tangent M (A.a (u x)))
    (cv : Continuous fun x => (⟨A.a (u x),v x⟩ : TangentBundle M.model M)) :
    Continuous fun x =>
      (⟨footBase (u x),(attachEquiv A (u x)).symm (v x)⟩ : FootTangent p r) := by
  let F (x : X) := (LinearMap.id (R := ℝ) (M := ℝ)).prodMap
    ((derivative M f (A.a (u x))).comp (attachEquiv A (u x)).toLinearMap)
  let w := fun x => ((0:ℝ),(attachEquiv A (u x)).symm (v x))
  have cg : Continuous (footBase ∘ u) := cu.fst.prodMk (continuous_subtype_val.comp cu.snd)
  have c := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord d)).continuous.snd.comp
    (hf.1.continuous_tangentMap (by simp))
  apply continuous_iff_continuousAt.mpr
  intro x
  suffices h : ContinuousAt (fun y =>
      ((w y).1,(⟨footBase (u y),(w y).2⟩ : FootTangent p r))) x from h.snd
  apply recoverTime (model p r) (footBase ∘ u) F w x cg.continuousAt
  · rintro ⟨t,a⟩ ⟨s,b⟩ e
    have ht : t = s := congrArg Prod.fst e
    have hw : derivative M f (A.a (u x)) (attachEquiv A (u x) a) =
        derivative M f (A.a (u x)) (attachEquiv A (u x) b) := congrArg Prod.snd e
    exact Prod.ext ht ((attachEquiv A (u x)).injective (hf.2.2 _ hw))
  · intro t j hj
    have h := A.smooth.continuousOn_tangentMapWithin (by simp) (IndexGeometry.TOP08.Rounding.cut_unique p r)
    have hh := h.continuousWithinAt (x := (⟨footBase (u x),j x⟩ : FootTangent p r))
      (u x).2.property
    have ct := hh.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hj,Eventually.of_forall (fun y => (u y).2.property)⟩)
    apply (continuousAt_const (y := t) |>.prodMk (c.continuousAt.comp (show ContinuousAt _ x from ct))).congr
    filter_upwards with y
    have he : Surgery.extend (M := M) A.a (footBase (u y)) = A.a (u y) := by
      rw [Surgery.extend, dite_eq_left (show ‖(footBase (u y)).2‖ ≤ 1 from (u y).2.property)]
      rfl
    change (t,derivative M f (Surgery.extend (M := M) A.a (footBase (u y)))
      (attachEquiv A (u y) (j y))) = (t,derivative M f (A.a (u y)) (attachEquiv A (u y) (j y)))
    rw [he]
  · apply ((continuous_const (y := (0:ℝ))).prodMk (c.comp cv)).continuousAt.congr
    filter_upwards with y
    change ((0:ℝ),derivative M f (A.a (u y)) (v y)) =
      (0,derivative M f (A.a (u y)) (attachEquiv A (u y) ((attachEquiv A (u y)).symm (v y))))
    rw [LinearEquiv.apply_symm_apply]


theorem cylFrame_cont {X : Type} [TopologicalSpace X] (A : Datum M p r)
    {f : M → Coord d} (hf : Embedded M f)
    (z : X → RingFace p r) (cz : Continuous z) (y : X → D r) (cy : Continuous y)
    (b : X → ℝ) (cb : Continuous b) (hb : ∀ x, b x ≠ 0)
    (C : X → Plane ≃ₗ[ℝ] Plane)
    (cc : ∀ v : X → Plane, Continuous v → Continuous fun x => (C x).symm (v x))
    (t : X → ℝ) (ct : Continuous t) (v : ∀ x, GEO12.Tangent M (A.a ((z x).1,y x)))
    (cv : Continuous fun x =>
      (⟨A.a ((z x).1,y x),v x⟩ : TangentBundle M.model M)) :
    Continuous fun x => bundleSlice (z x)
      ((cylFrame A (z x) (y x) (hb x) (C x)).symm (t x,v x)) := by
  have ca := attach_inverse_cont A hf _ (cz.fst.prodMk cy) v cv
  have h : Continuous (equivTangentBundleProd 𝓘(ℝ,DiskSpace p) (S p)
      𝓘(ℝ,DiskSpace (r+1)) (DiskSpace (r+1))) :=
    (contMDiff_equivTangentBundleProd (n := ∞)).continuous
  have cw := h.comp ca
  exact footFrame_cont z cz b cb hb C cc t ct _ cw.fst _
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,DiskSpace (r+1))).continuous.snd.comp cw.snd)

section Embedded
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N : GEO12.Manifold} (f : N → B) (x : N)
    (hi : Function.Injective (mfderiv N.model 𝓘(ℝ,B) f x))
    (T : Submodule ℝ B)
    (he : LinearMap.range (mfderiv N.model 𝓘(ℝ,B) f x).toLinearMap = T)

def imageFrame (hi : Function.Injective (mfderiv N.model 𝓘(ℝ,B) f x))
    (T : Submodule ℝ B)
    (he : LinearMap.range (mfderiv N.model 𝓘(ℝ,B) f x).toLinearMap = T) :
    GEO12.Tangent N x ≃ₗ[ℝ] T :=
  ontoPlane (mfderiv N.model 𝓘(ℝ,B) f x).toLinearMap hi T (congrArg SetLike.coe he.symm)

theorem imageFrame_cont {X : Type} [TopologicalSpace X] (g : X → N)
    (hg : ∀ y, ContMDiffAt N.model 𝓘(ℝ,B) ∞ f (g y))
    (inj : ∀ y, Function.Injective (mfderiv N.model 𝓘(ℝ,B) f (g y)))
    (D : X → Submodule ℝ B)
    (ran : ∀ y, LinearMap.range (mfderiv N.model 𝓘(ℝ,B) f (g y)).toLinearMap = D y)
    (v : ∀ y, GEO12.Tangent N (g y))
    (hv : Continuous fun y => (⟨g y,v y⟩ : TangentBundle N.model N)) :
    Continuous fun y => (imageFrame f (g y) (inj y) (D y) (ran y) (v y)).val := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have h := (hg y).continuousAt_tangentMap (x₀ := ⟨g y,v y⟩) (by simp)
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,B)).continuous.snd.continuousAt.comp
    (h.comp (f := fun y => (⟨g y,v y⟩ : TangentBundle N.model N)) (x := y) hv.continuousAt)

end Embedded

/-- Wall equality is independent of the realization of the smooth slice
in the ambient plane. The target subspaces may have different base indices. -/
theorem seam_ambient {B : Type} [AddCommGroup B] [Module ℝ B]
    (A : Datum M p r) (z : RingFace p r) (y : D r) {b : ℝ}
    (hb : b ≠ 0) (C : Plane ≃ₗ[ℝ] Plane) {T T' : Submodule ℝ B}
    (Q : Slice p r ≃ₗ[ℝ] T) (Q' : Slice p r ≃ₗ[ℝ] T')
    (eq : ∀ w, (Q w).val = (Q' w).val)
    (t : ℝ) (v : DiskSpace p × DiskSpace (r+1)) :
    (((cylFrame A z y hb C).symm.trans Q)
      (t,differential (M := M) A.a (z.1,y.val) v)).val =
    (((diskFrame z one_ne_zero hb C).symm.trans Q') (wallVector (z.1,y) t v)).val := by
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,seam]
  exact eq _

set_option maxHeartbeats 1800000
/-- Convert the forward frames into the exact simultaneous comparison
statement used by the embedding construction. -/
theorem assemble {X : TopCat.{0}} {n : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    (m : ℕ) (W : Set (Ambient (R.rep.b.ambient+m))) (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))) (U : Set R.rep.M)
    (L : ∀ z : R.rep.M × unitInterval, (ℝ × GEO12.Tangent R.rep.M z.1) ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h)))
    (cl : ∀ t : ℝ, Continuous fun a :
        {z : (R.rep.M × unitInterval) × TangentBundle R.rep.M.model R.rep.M //
          z.2.proj = z.1.1} => (L a.val.1 (t,a.val.2.2)).val)
    (cj : ∀ w, Continuous fun h => (J h w).val)
    (eq : ∀ u : Foot p r, ∀ t v,
      (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
        (J (wall u) (wallVector u t v)).val)
    (prod : ∀ x s, x ∈ U ∨ s = 0 → ∀ t v,
      (L (x,s) (t,v)).val = productD (M := R.rep.M) m R.rep.b.emb x (t,v)) :
  let Tangents := {q : W × Ambient (R.rep.b.ambient+m) | q.2 ∈ D q.1}
  ∃ (L : ∀ z : R.rep.M × unitInterval, (ℝ × GEO12.Tangent R.rep.M z.1) ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h))),
  (∀ u : Foot p r, ∀ t v,
    (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
      (J (wall u) (wallVector u t v)).val) ∧
  (Continuous fun a : (Prod.map (e ∘ cylinder A) id ⁻¹' Tangents) =>
    let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
    (v.1,(⟨a.val.1.1,v.2⟩ : TangentBundle R.rep.M.model R.rep.M))) ∧
  (Continuous fun a : (Prod.map (e ∘ Surgery.block A) id ⁻¹' Tangents) =>
    (J a.val.1).symm ⟨a.val.2,a.property⟩) ∧
  (∀ x t v, (L (x,0) (t,v)).val =
    (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))) ∧
  ∀ x ∈ U, ∀ s : unitInterval,
      ∀ t v, (L (x,s) (t,v)).val =
        (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m)) := by
  exact ⟨L,J,eq,inverseAlong (fun a => D (e (cylinder A a))) Prod.fst continuous_fst L cl,
    inverseFixed (fun a => D (e (Surgery.block A a))) J cj,
    fun x => prod x 0 (.inr rfl),fun x hx s => prod x s (.inl hx)⟩

section Intrinsic
variable {X : TopCat.{0}} {n : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    {G : Germs A} (P : Presentation A G)
    {m : ℕ} {W : Set (Ambient (R.rep.b.ambient+m))} (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))) (U : Set R.rep.M)

abbrev Points := R.rep.M × unitInterval
abbrev Vectors := {a : Points R × TangentBundle R.rep.M.model R.rep.M //
  a.2.proj = a.1.1}
abbrev SpaceVec (R : NormalMapSpec.PairMap Y n z) (m : ℕ) := Ambient (R.rep.b.ambient+m)

def realizer : P.W → SpaceVec R m := Subtype.val ∘ e ∘ P.body.symm
def df (y : P.W) := mfderiv P.W.model 𝓘(ℝ,SpaceVec R m) (realizer R A P e) y

def Regular : Prop :=
  ∀ y : P.W, (¬ ∃ (x : R.rep.M) (s : unitInterval), x ∈ bd R.rep.M ∧
      (s = 0 ∨ s = 1) ∧ P.body (cylinder A (x,s)) = y) →
    ContMDiffAt P.W.model 𝓘(ℝ, SpaceVec R m) ∞ (realizer R A P e) y ∧
    Function.Injective (df R A P e y) ∧
    LinearMap.range (df R A P e y).toLinearMap = D (e (P.body.symm y))

abbrev leftBase (a : Points R) := P.body (cylinder A a)
abbrev rightBase (h : Surgery.Normal.Handle p r) := P.body (Surgery.block A h)

theorem regular_left (reg : Regular R A P e D) (a : Points R) (ha : a.1 ∉ bd R.rep.M) :
    ContMDiffAt P.W.model 𝓘(ℝ, SpaceVec R m) ∞ (realizer R A P e) (leftBase R A P a) ∧
    Function.Injective (df R A P e (leftBase R A P a)) ∧
    LinearMap.range (df R A P e (leftBase R A P a)).toLinearMap = D (e (cylinder A a)) := by
  have h := reg (leftBase R A P a) (by
    rintro ⟨x,s,hx,_,he⟩
    have he' := (IndexGeometry.TOP08.Rounding.trace_legs A).1.injective (P.body.injective he)
    exact ha (he' ▸ hx))
  simpa only [leftBase,Homeomorph.symm_apply_apply] using h

theorem regular_right (reg : Regular R A P e D) (a : Surgery.Normal.Handle p r) :
    ContMDiffAt P.W.model 𝓘(ℝ, SpaceVec R m) ∞ (realizer R A P e) (rightBase R A P a) ∧
    Function.Injective (df R A P e (rightBase R A P a)) ∧
    LinearMap.range (df R A P e (rightBase R A P a)).toLinearMap = D (e (Surgery.block A a)) := by
  have h := reg (rightBase R A P a) (by
    rintro ⟨x,s,hx,_,he⟩
    have hr := (IndexGeometry.TOP08.Rounding.cylinder_meets_block (P.body.injective he)).1
    exact Set.disjoint_left.mp R.rep.M.model.disjoint_interior_boundary (A.inside hr) hx)
  simpa only [rightBase,Homeomorph.symm_apply_apply] using h

/-- Data on the smooth body, prior to application of the ambient differential.
The cylinder field can be zero over the old boundary. -/
structure BodyFrames where
  left : ∀ a : Points R, (ℝ × GEO12.Tangent R.rep.M a.1) →ₗ[ℝ]
    GEO12.Tangent P.W (leftBase R A P a)
  full : ∀ a : Points R, a.1 ∉ bd R.rep.M → Function.Bijective (left a)
  right : ∀ h : Surgery.Normal.Handle p r, Directions p r ≃ₗ[ℝ] GEO12.Tangent P.W (rightBase R A P h)
  cl : ∀ (t : ℝ) (a : Vectors R), a.val.1.1 ∉ bd R.rep.M →
    ContinuousAt (fun b : Vectors R =>
      (⟨leftBase R A P b.val.1,left b.val.1 (t,b.val.2.2)⟩ : TangentBundle P.W.model P.W)) a
  cr : ∀ w, Continuous fun h =>
    (⟨rightBase R A P h,right h w⟩ : TangentBundle P.W.model P.W)
  compat : ∀ (u : Foot p r) t v,
    (⟨leftBase R A P (A.a u,1),left (A.a u,1)
      (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)⟩ : TangentBundle P.W.model P.W) =
    ⟨rightBase R A P (wall u),right (wall u) (wallVector u t v)⟩
  prod : ∀ (a : Points R), a.1 ∉ bd R.rep.M → a.1 ∈ U ∨ a.2 = 0 → ∀ w,
    df R A P e (leftBase R A P a) (left a w) = productD (M := R.rep.M) m R.rep.b.emb a.1 w


theorem of_body (reg : Regular R A P e D) (ho : IsOpen U) (hc : bd R.rep.M ⊆ U)
    (hp : ∀ (x : R.rep.M), x ∈ U → ∀ s : unitInterval,
      (D (e (cylinder A (x,s))) : Set _) = Set.range (fun v : ℝ × GEO12.Tangent R.rep.M x =>
        (v.1, Fin.append (derivative R.rep.M R.rep.b.emb x v.2) (0 : Coord m))))
    (B : BodyFrames R A P e U) :
  let Tangents := {q : W × Ambient (R.rep.b.ambient+m) | q.2 ∈ D q.1}
  ∃ (L : ∀ z : R.rep.M × unitInterval, (ℝ × GEO12.Tangent R.rep.M z.1) ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h))),
  (∀ u : Foot p r, ∀ t v,
    (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
      (J (wall u) (wallVector u t v)).val) ∧
  (Continuous fun a : (Prod.map (e ∘ cylinder A) id ⁻¹' Tangents) =>
    let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
    (v.1,(⟨a.val.1.1,v.2⟩ : TangentBundle R.rep.M.model R.rep.M))) ∧
  (Continuous fun a : (Prod.map (e ∘ Surgery.block A) id ⁻¹' Tangents) =>
    (J a.val.1).symm ⟨a.val.2,a.property⟩) ∧
  (∀ x t v, (L (x,0) (t,v)).val =
    (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))) ∧
  ∀ x ∈ U, ∀ s : unitInterval,
      ∀ t v, (L (x,s) (t,v)).val =
        (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m)) := by
  classical
  let L (a : Points R) : (ℝ × GEO12.Tangent R.rep.M a.1) ≃ₗ[ℝ] D (e (cylinder A a)) :=
    if h : a.1 ∈ bd R.rep.M then
      ontoPlane _ (productD_injective R.rep.b.regular m a.1) _ (hp a.1 (hc h) a.2)
    else
      (LinearEquiv.ofBijective (B.left a) (B.full a h)).trans
        (imageFrame (realizer R A P e) (leftBase R A P a)
          (regular_left R A P e D reg a h).2.1 _ (regular_left R A P e D reg a h).2.2)
  let J := fun h => (B.right h).trans
    (imageFrame (realizer R A P e) (rightBase R A P h)
      (regular_right R A P e D reg h).2.1 _ (regular_right R A P e D reg h).2.2)
  have off (a : Points R) (ha : a.1 ∉ bd R.rep.M) (w) :
      (L a w).val = df R A P e (leftBase R A P a) (B.left a w) := by
    simp only [L,dite_eq_right ha]
    rfl
  have prod (a : Points R) (ha : a.1 ∈ U ∨ a.2 = 0) (w) :
      (L a w).val = productD (M := R.rep.M) m R.rep.b.emb a.1 w := by
    by_cases h : a.1 ∈ bd R.rep.M
    · simp only [L,dite_eq_left h]
      rfl
    exact (off a h w).trans (B.prod a h ha w)
  refine assemble R A m W e D U L J ?_ ?_ ?_ (fun x s h t v => prod (x,s) h (t,v))
  · intro t
    apply continuous_iff_continuousAt.mpr
    intro a
    have cg : Continuous fun a : Vectors R => a.val.1.1 := continuous_subtype_val.fst.fst
    by_cases ha : a.val.1.1 ∈ U
    · have cv := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord R.rep.b.ambient)).continuous.snd.comp
        (R.rep.b.regular.1.continuous_tangentMap (by simp))).comp
          (show Continuous fun a : Vectors R => a.val.2 from continuous_subtype_val.snd)
      have cp := (NormalBundles.join (d := R.rep.b.ambient) (e := m)).continuous_of_finiteDimensional
      apply ((continuous_const (y := t)).prodMk
        (cp.comp (cv.prodMk (continuous_const (y := (0 : Coord m)))))).continuousAt.congr
      filter_upwards [cg.continuousAt.eventually (ho.eventually_mem ha)] with b hb
      rw [prod b.val.1 (.inl hb)]
      rcases b with ⟨⟨⟨x,s⟩,⟨y,v⟩⟩,he⟩
      change y = x at he
      subst y
      rfl
    · have h : a.val.1.1 ∉ bd R.rep.M := fun h => ha (hc h)
      let u := fun b : Vectors R =>
        (⟨leftBase R A P b.val.1,B.left b.val.1 (t,b.val.2.2)⟩ : TangentBundle P.W.model P.W)
      have cf := (regular_left R A P e D reg a.val.1 h).1.continuousAt_tangentMap
        (x₀ := u a) (by simp)
      have ct := cf.comp (f := u) (x := a) (B.cl t a h)
      have co : IsOpen (bd R.rep.M)ᶜ :=
        (R.rep.M.model.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
      apply ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,SpaceVec R m)).continuous.snd.continuousAt.comp
        ct).congr
      filter_upwards [cg.continuousAt.eventually (co.eventually_mem h)] with b hb
      exact (off b.val.1 hb _).symm
  · intro w
    exact imageFrame_cont (realizer R A P e) (rightBase R A P)
      (fun h => (regular_right R A P e D reg h).1)
      (fun h => (regular_right R A P e D reg h).2.1)
      (fun h => D (e (Surgery.block A h)))
      (fun h => (regular_right R A P e D reg h).2.2) _ (B.cr w)
  · intro u t v
    have h : A.a u ∉ bd R.rep.M := Set.disjoint_left.mp
      R.rep.M.model.disjoint_interior_boundary (A.inside (mem_range_self u))
    rw [off (A.a u,1) h]
    exact congrArg (fun w : TangentBundle P.W.model P.W => df R A P e w.proj w.2)
      (B.compat u t v)

end Intrinsic

/-- Remaining chart construction. Only values, not prescribed ranges,
are needed for the product calculation in the smooth part. -/
def bodyProblem : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
  ∀ (G : Germs A) (P : Presentation A G), Surgery.Rounding.Ends G P →
  ∀ (m : ℕ) (W : Set (Ambient (R.rep.b.ambient+m))) (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))),
  Regular R A P e D →
  ∀ (U : Set R.rep.M) (δ : ℝ), IsOpen U → bd R.rep.M ⊆ U → (∀ u, A.a u ∉ U) → 0 < δ →
  (∀ (x : R.rep.M) (s : unitInterval), x ∈ U ∨ s.val < δ →
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m))) →
    Nonempty (BodyFrames R A P e U)

theorem comparisons_of_body (h : bodyProblem) : SurgeryTraceTangentsSpec.comparisons := by
  intro X n p r Y z R A hn G P H m W e D f reg U δ ho hc ha hδ hp
  obtain ⟨B⟩ := h R A hn G P H m W e D reg U δ ho hc ha hδ
    (fun x s hx => (hp x s hx).1)
  exact of_body R A P e D U reg ho hc (fun x hx s => (hp x s (.inl hx)).2) B

/-- An arbitrary germ in the statement, even one not built by the
rounding construction, has no return of its positive strip into the
attaching region. Its injectivity excludes the entire inner annulus,
and connectedness excludes the remaining smaller disk. -/
theorem outward_free {A : Datum M p r} (G : Germs A) :
    IndexGeometry.TOP08.Rounding.OutwardFree G := by
  intro z hz
  let K := A.a '' {u : Foot p r | ‖u.2.val‖ ≤ 1 - G.width}
  have hw := G.small
  have : CompactSpace (D r) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using!
      isCompact_closedBall (0 : DiskSpace (r+1)) 1
  have hk : IsClosed K := ((isClosed_le
    (show Continuous fun u : Foot p r => ‖u.2.val‖ from
      (continuous_subtype_val.comp continuous_snd).norm)
    continuous_const).isCompact.image A.embedding.continuous).isClosed
  have dis : Disjoint (exterior A) K := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨u,hu,rfl⟩
    exact he ⟨u,lt_of_le_of_lt hu (sub_lt_self _ hw.1),rfl⟩
  let v : unitInterval → Ioo (-G.width) G.width := fun t =>
    ⟨t.val*z.2.val,lt_of_lt_of_le (neg_neg_of_pos hw.1) (mul_nonneg t.property.1 hz.le),
      lt_of_le_of_lt (mul_le_of_le_one_left hz.le t.property.2) z.2.property.2⟩
  let f : unitInterval → M := fun t => G.radial (z.1,v t)
  have cf : Continuous f := G.patch.1.continuous.comp (continuous_const.prodMk
    ((continuous_subtype_val.mul continuous_const).subtype_mk _))
  have small (t : unitInterval) (u : Foot p r) (he : A.a u = f t)
      (h : 1 - G.width < ‖u.2.val‖) : ‖u.2.val‖ = 1 ∧ t.val = 0 := by
    have hn := u.2.property
    obtain ⟨b,hb⟩ := IndexGeometry.TOP08.Rounding.disk_angular u.2 (by linarith [hw.2])
    let w : Ioo (-G.width) G.width :=
      ⟨‖u.2.val‖-1,by constructor <;> linarith [hw.1]⟩
    have eq := G.patch.1.injective ((G.agrees ((u.1,b),w) u.2 hb).trans he)
    have ev : ‖u.2.val‖ - 1 = t.val*z.2.val := congrArg (fun a => a.2.val) eq
    have h0 := mul_nonneg t.property.1 hz.le
    have h1 : ‖u.2.val‖ = 1 := by linarith
    exact ⟨h1,(mul_eq_zero.mp (show t.val*z.2.val = 0 by linarith)).resolve_right hz.ne'⟩
  have cover : range f ⊆ exterior A ∪ K := by
    rintro _ ⟨t,rfl⟩
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨u,hu,he⟩ := not_not.mp h
    refine ⟨u,le_of_not_gt fun hn => hu.ne (small t u he hn).1,he⟩
  have h0 : f 0 ∈ exterior A := by
    rintro ⟨u,hu,he⟩
    have eq := (G.agrees (z.1,v 0) (edge z.1.2) (by simp [v,edge])).symm.trans he.symm
    have eu := A.embedding.injective eq
    have : ‖u.2.val‖ = 1 := eu ▸ mem_sphere_zero_iff_norm.mp z.1.2.property
    exact hu.ne this
  have h1 : f 1 = G.radial z := congrArg G.radial (Prod.ext rfl (Subtype.ext (by simp [v])))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range cf)
    _ _ (IndexGeometry.TOP08.Rounding.exterior_closed A) hk cover
    (by rw [disjoint_iff_inter_eq_empty.mp dis,inter_empty]) with h|h
  · rintro ⟨u,hu⟩
    have he := h (mem_range_self (f := f) 1)
    have hh := hu.trans h1.symm
    have hn : ‖u.2.val‖ = 1 := le_antisymm u.2.property
      (le_of_not_gt fun hl => he ⟨u,hl,hh⟩)
    exact one_ne_zero (small 1 u hh (by linarith [hw.1])).2
  · exact (Set.disjoint_left.mp dis h0 (h (mem_range_self 0))).elim

end IndexGeometry.TOP08.SurgeryTraceTangents
open Filter Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Filter Set
open scoped Topology
namespace Transport
variable {B X : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace X]

/-- Idempotents with these ranges. No orthogonality is needed for transport. -/
structure Projection (D : X → Submodule ℝ B) where
  op : X → B →L[ℝ] B
  cont : Continuous op
  mem : ∀ x v, op x v ∈ D x
  fix : ∀ x v, v ∈ D x → op x v = v

def step (P Q : B →L[ℝ] B) := Q * P + (1 - Q) * (1 - P)

omit [FiniteDimensional ℝ B] in
lemma step_self (P : B →L[ℝ] B) (h : P * P = P) : step P P = 1 := by
  simp only [step,sub_mul,mul_sub,mul_one,one_mul,h,sub_self,sub_zero,add_sub_cancel]

/-- Compactness gives a single time subdivision for every path in the family. -/
theorem grid [CompactSpace X] {D : X × unitInterval → Submodule ℝ B} (P : Projection D) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ (∃ n, t n = 1) ∧
      ∀ n x, IsUnit (step (P.op (x,t n)) (P.op (x,t (n+1)))) := by
  let O : Set (X × unitInterval × unitInterval) :=
    {a | IsUnit (step (P.op (a.1,a.2.1)) (P.op (a.1,a.2.2)))}
  have ho : IsOpen O := by
    have c : Continuous fun a : X × unitInterval × unitInterval =>
        step (P.op (a.1,a.2.1)) (P.op (a.1,a.2.2)) := by
      unfold step
      have h := P.cont
      fun_prop
    exact Units.isOpen.preimage c
  have near (s : unitInterval) : ∃ V : Set unitInterval, IsOpen V ∧ s ∈ V ∧
      ∀ x, ∀ u ∈ V, ∀ v ∈ V, (x,u,v) ∈ O := by
    have sub : (univ : Set X) ×ˢ {(s,s)} ⊆ O := by
      rintro ⟨x,w⟩ ⟨_,hw⟩
      change w = (s,s) at hw
      subst w
      change IsUnit (step (P.op (x,s)) (P.op (x,s)))
      rw [step_self _ (ContinuousLinearMap.ext fun v => P.fix _ _ (P.mem _ v))]
      exact isUnit_one
    obtain ⟨U,V,_,hv,hu,hs,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho sub
    obtain ⟨l,r,hl,hr,hsl,hsr,hlr⟩ := isOpen_prod_iff.mp hv s s (hs rfl)
    exact ⟨l ∩ r,hl.inter hr,⟨hsl,hsr⟩,fun x _ h₁ _ h₂ =>
      h ⟨hu trivial,hlr ⟨h₁.1,h₂.2⟩⟩⟩
  choose V hv hs h using near
  obtain ⟨t,h0,hm,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hv
    (fun s _ => mem_iUnion.mpr ⟨s,hs s⟩)
  refine ⟨t,h0,⟨n,hn n le_rfl⟩,?_⟩
  intro k x
  obtain ⟨s,hk⟩ := ht k
  have le := hm (Nat.le_succ k)
  exact h s x _ (hk ⟨le_rfl,le⟩) _ (hk ⟨le,le_rfl⟩)

omit [FiniteDimensional ℝ B] in
lemma step_bij {D : X → Submodule ℝ B} (P : Projection D) (x y : X)
    (hu : IsUnit (step (P.op x) (P.op y))) :
    BijOn (step (P.op x) (P.op y)) (D x) (D y) := by
  let T := step (P.op x) (P.op y)
  have hi : Function.Injective T := by
    have h : Function.LeftInverse (⇑(Ring.inverse T)) (⇑T) := fun v =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel T hu) v
    exact h.injective
  have h (v : B) : T (P.op x v) = P.op y (T v) := by
    simp only [T,step,add_apply,sub_apply,
      mul_apply_eq_comp,one_apply_eq_self,map_sub,map_add,
      P.fix _ _ (P.mem _ _),sub_self,map_zero,add_zero]
  refine ⟨?_,hi.injOn,?_⟩
  · intro v hv
    rw [← P.fix x v hv,h]
    exact P.mem _ _
  · intro v hv
    let w := (Ring.inverse T) v
    have e : T w = v := DFunLike.congr_fun (Ring.mul_inverse_cancel T hu) v
    exact ⟨P.op x w,P.mem _ _,(h w).trans (by rw [e,P.fix _ _ hv])⟩

/-- Ambient linear transport along a compact family of paths of planes.
The same subdivision is used for the whole family. -/
theorem along [CompactSpace X] {D : X × unitInterval → Submodule ℝ B} (P : Projection D) :
    ∃ T : X → B →L[ℝ] B, Continuous T ∧ (∀ x, BijOn (T x) (D (x,0)) (D (x,1))) ∧
      ∀ x, (∀ s, D (x,s) = D (x,0)) → ∀ v ∈ D (x,0), T x v = v := by
  obtain ⟨t,h0,⟨n,hn⟩,ht⟩ := grid P
  suffices h : ∀ k, ∃ T : X → B →L[ℝ] B, Continuous T ∧
      (∀ x, BijOn (T x) (D (x,0)) (D (x,t k))) ∧
      ∀ x, (∀ s, D (x,s) = D (x,0)) → ∀ v ∈ D (x,0), T x v = v by
    simpa only [hn] using h n
  intro k
  induction k with
  | zero =>
    rw [h0]
    exact ⟨fun _ => 1,continuous_const,fun _ => bijOn_id _,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,cT,bT,fT⟩ := ih
    let S := fun x => step (P.op (x,t k)) (P.op (x,t (k+1)))
    have cS : Continuous S := by
      have h := P.cont
      unfold S step
      fun_prop
    refine ⟨fun x => S x * T x,cS.mul cT,fun x => (step_bij P _ _ (ht k x)).comp (bT x),?_⟩
    intro x hx v hv
    rw [mul_apply_eq_comp,fT x hx v hv]
    have hv' (s : unitInterval) := P.fix (x,s) v (by rwa [hx])
    simp only [S,step,add_apply,sub_apply,
      mul_apply_eq_comp,one_apply_eq_self,hv',sub_self,map_zero,add_zero]

open IndexGeometry.TOP05
open Surgery.Normal
variable {N : GEO12.Manifold} {d : ℕ}

theorem project_image (g : X → N) (cg : Continuous g) (f : N → B)
    (smooth : ∀ x, ContMDiffAt N.model 𝓘(ℝ,B) ∞ f (g x))
    (inj : ∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ,B) f (g x)))
    (D : X → Submodule ℝ B)
    (ran : ∀ x, LinearMap.range (mfderiv N.model 𝓘(ℝ,B) f (g x)).toLinearMap = D x) :
    Nonempty (Projection D) := by
  let n := Module.finrank ℝ B
  let E : B ≃ₗ[ℝ] Coord n := LinearEquiv.ofFinrankEq _ _ (by simp [Coord,BordismSpec.V,n])
  let j := fun x => E.toLinearMap.comp (mfderiv N.model 𝓘(ℝ,B) f (g x)).toLinearMap
  have hij (x) : Function.Injective (j x) := E.injective.comp (inj x)
  have cj (U : Set X) (v : ∀ x, GEO12.Tangent N (g x))
      (hv : ContinuousOn (fun x => (⟨g x,v x⟩ : TangentBundle N.model N)) U) :
      ContinuousOn (fun x => j x (v x)) U := by
    intro x hx
    have h := (smooth x).continuousAt_tangentMap (x₀ := ⟨g x,v x⟩) (by simp)
    have c := E.toLinearMap.continuous_of_finiteDimensional.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,B)).continuous.snd
    exact (c.continuousAt.comp h).comp_continuousWithinAt (f := fun x => (⟨g x,v x⟩ : TangentBundle N.model N)) (x := x) (hv x hx)
  let F := fun x => LinearMap.range (j x)
  have hf := (NormalBundles.tangentFamily (M := N) g cg j hij cj).1
  have hex (x : X) : ∃ M, Complement.OrthogonalOnto M (F x) := by
    obtain ⟨_,_,hx,_,h⟩ := Complement.localProjection F hf x
    exact ⟨_,h ⟨x,hx⟩⟩
  choose M hM using hex
  have cm : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,L,hL⟩ := Complement.localProjection F hf x
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun y => Complement.unique (hL y) (hM y.val)
  let P := fun x => (E.symm.toLinearMap.comp
    ((M x).mulVecLin.comp E.toLinearMap)).toContinuousLinearMap
  refine ⟨P,continuous_clm_apply.mpr (fun v =>
    E.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (cm.matrix_mulVec (continuous_const (y := E v)))),?_,?_⟩
  · intro x v
    have hm : (M x).mulVecLin (E v) ∈ F x := by
      rw [← (hM x).2.1]
      exact ⟨_,rfl⟩
    obtain ⟨w,hw⟩ := hm
    rw [← ran x]
    exact ⟨w,E.eq_symm_apply.mpr hw⟩
  · intro x v hv
    have h : E v ∈ F x := by
      rw [← ran x] at hv
      obtain ⟨w,rfl⟩ := hv
      exact ⟨w,rfl⟩
    rw [← (hM x).2.1] at h
    obtain ⟨w,hw⟩ := h
    change E.symm ((M x).mulVecLin (E v)) = v
    rw [← hw,(hM x).1,hw,E.symm_apply_apply]

end Transport
end IndexGeometry.TOP08.SurgeryTraceTangents

namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec
open scoped Classical
set_option maxHeartbeats 1800000
namespace Transport
variable {B X : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace X]

def Projection.pull {Z : Type} [TopologicalSpace Z] {D : X → Submodule ℝ B}
    (P : Projection D) (g : Z → X) (cg : Continuous g) : Projection (D ∘ g) where
  op := P.op ∘ g
  cont := P.cont.comp cg
  mem z := P.mem (g z)
  fix z := P.fix (g z)

structure Motion (D : X × unitInterval → Submodule ℝ B) where
  move : (X × unitInterval × unitInterval) → B →L[ℝ] B
  cont : Continuous move
  bij : ∀ x s t, BijOn (move (x,s,t)) (D (x,s)) (D (x,t))
  fixed : ∀ x s t, (s = t ∨ ∀ u, D (x,u) = D (x,s)) →
    ∀ v ∈ D (x,s), move (x,s,t) v = v

theorem motion [CompactSpace X] {D : X × unitInterval → Submodule ℝ B} (P : Projection D) :
    Nonempty (Motion D) := by
  let line (s t u : unitInterval) : unitInterval := ⟨(1-u.val)*s.val + u.val*t.val, by
    have hs := s.property
    have ht := t.property
    have hu := u.property
    constructor <;> nlinarith [hs.1,hs.2,ht.1,ht.2,hu.1,hu.2]⟩
  have h0 (s t) : line s t 0 = s := Subtype.ext (by simp [line])
  have h1 (s t) : line s t 1 = t := Subtype.ext (by simp [line])
  let g := fun a : (X × unitInterval × unitInterval) × unitInterval =>
    (a.1.1,line a.1.2.1 a.1.2.2 a.2)
  have cg : Continuous g := by unfold g line; fun_prop
  obtain ⟨T,cT,bT,fT⟩ := along (P.pull g cg)
  refine ⟨T,cT,fun x s t => ?_,?_⟩
  · simpa only [Function.comp_apply,g,h0,h1] using bT (x,s,t)
  · intro x s t he v hv
    apply fT
    · intro u
      change D (x,line s t u) = D (x,line s t 0)
      rw [h0]
      rcases he with rfl|he
      · rw [show line s s u = s from Subtype.ext (by dsimp [line]; ring)]
      · exact he _
    · change v ∈ D (x,line s t 0)
      rwa [h0]

omit [FiniteDimensional ℝ B] in
lemma after {T T' : Submodule ℝ B} {K : Type} [AddCommGroup K] [Module ℝ K]
    {F : K →ₗ[ℝ] B} (hi : Function.Injective F) (hr : (T : Set B) = Set.range F)
    {S : B →L[ℝ] B} (h : BijOn S T T') :
    Function.Injective (S.toLinearMap.comp F) ∧
    (T' : Set B) = Set.range (S.toLinearMap.comp F) := by
  have hm (v : K) : F v ∈ T := by change F v ∈ (T : Set B); rw [hr]; exact mem_range_self v
  refine ⟨fun v w he => hi (h.2.1 (hm v) (hm w) he),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩ := h.2.2 hv
    rw [hr] at hw
    obtain ⟨a,rfl⟩ := hw
    exact ⟨a,he⟩
  · rintro ⟨a,rfl⟩
    exact h.1 (hm a)
end Transport
end IndexGeometry.TOP08.SurgeryTraceTangents
namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec
open scoped Classical
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n p r m : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    {G : Germs A} (P : Presentation A G)
    {W : Set (SpaceVec R m)} (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (SpaceVec R m)) (U : Set R.rep.M)

abbrev oldPlane (a : Points R) := D (e (cylinder A a))
abbrev diskPlane (a : Handle p r) := D (e (Surgery.block A a))

theorem disk_projection (reg : Regular R A P e D) :
    Nonempty (Transport.Projection (diskPlane R A e D)) :=
  Transport.project_image (N := P.W) (rightBase R A P)
    (P.body.continuous.comp (IndexGeometry.TOP08.Rounding.trace_legs A).2.continuous)
    (realizer R A P e) (fun h => (regular_right R A P e D reg h).1)
    (fun h => (regular_right R A P e D reg h).2.1) _
    (fun h => (regular_right R A P e D reg h).2.2)

/-- Move the parameter over the old boundary into the middle slice
without changing its tangent plane. -/
theorem old_motion (reg : Regular R A P e D) (ho : IsOpen U) (hc : bd R.rep.M ⊆ U)
    (fixed : ∀ x ∈ U, ∀ s, oldPlane R A e D (x,s) = oldPlane R A e D (x,0)) :
    Nonempty (Transport.Motion (oldPlane R A e D)) := by
  let := R.rep.compact
  have hb : IsClosed (bd R.rep.M) := R.rep.M.model.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨φ,h0,h1,hφ⟩ := exists_continuous_zero_one_of_isClosed hb ho.isClosed_compl
    (disjoint_compl_right.mono_left hc)
  let t (a : Points R) : unitInterval :=
    ⟨(1 - φ a.1)/2 + φ a.1*a.2.val, by
      obtain ⟨h,k⟩ := hφ a.1
      obtain ⟨l,q⟩ := a.2.property
      constructor <;> nlinarith⟩
  let g (a : Points R) := leftBase R A P (a.1,t a)
  have cg : Continuous g := P.body.continuous.comp
    ((IndexGeometry.TOP08.Rounding.trace_legs A).1.continuous.comp
      (continuous_fst.prodMk (show Continuous t by unfold t; fun_prop)))
  have hh (a : Points R) := reg (g a) (by
    rintro ⟨x,s,hx,hs,he⟩
    have eq := (IndexGeometry.TOP08.Rounding.trace_legs A).1.injective (P.body.injective he)
    have hb' : a.1 ∈ bd R.rep.M := (congrArg Prod.fst eq : x = a.1) ▸ hx
    have et : s.val = (1 - φ a.1)/2 + φ a.1*a.2.val :=
      congrArg (fun w : Points R => w.2.val) eq
    rw [show φ a.1 = 0 from h0 hb'] at et
    rcases hs with rfl|rfl <;> norm_num at et)
  suffices h : Nonempty (Transport.Projection (oldPlane R A e D)) from h.elim Transport.motion
  refine Transport.project_image (N := P.W) g cg (realizer R A P e)
    (fun x => (hh x).1) (fun x => (hh x).2.1) (oldPlane R A e D) ?_
  intro a
  refine (hh a).2.2.trans ?_
  simp only [g,leftBase,Homeomorph.symm_apply_apply]
  by_cases ha : a.1 ∈ U
  · exact (fixed _ ha _).trans (fixed _ ha _).symm
  · have et : t a = a.2 := Subtype.ext (by
      change (1 - φ a.1)/2 + φ a.1*a.2.val = a.2.val
      rw [show φ a.1 = 1 from h1 ha]
      ring)
    rw [et]

variable (M : Transport.Motion (oldPlane R A e D))
abbrev Start (m : ℕ) (x : R.rep.M) := productD (M := R.rep.M) m R.rep.b.emb x

def FromBottom (a : Points R) :=
  (M.move (a.1,0,a.2)).toLinearMap.comp (Start R m a.1)

variable (base : ∀ x, (oldPlane R A e D (x,0) : Set _) = range (Start R m x))
include base in
theorem cylinder_data (a : Points R) :
    Function.Injective (FromBottom R A e D M a) ∧
      (oldPlane R A e D a : Set _) = range (FromBottom R A e D M a) :=
  Transport.after (productD_injective R.rep.b.regular m a.1) (base a.1) (M.bij a.1 0 a.2)

theorem cylinder_cont (t : ℝ) :
    Continuous fun b : Vectors R => FromBottom R A e D M b.val.1 (t,b.val.2.2) := by
  have cv := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord R.rep.b.ambient)).continuous.snd.comp
    (R.rep.b.regular.1.continuous_tangentMap (by simp))).comp
      (show Continuous fun a : Vectors R => a.val.2 from continuous_subtype_val.snd)
  have cp := (NormalBundles.join (d := R.rep.b.ambient) (e := m)).continuous_of_finiteDimensional
  have cm : Continuous fun a : Vectors R => M.move (a.val.1.1,0,a.val.1.2) :=
    M.cont.comp (continuous_subtype_val.fst.fst.prodMk
      (continuous_const.prodMk continuous_subtype_val.fst.snd))
  apply (cm.clm_apply ((continuous_const (y := t)).prodMk
    (cp.comp (cv.prodMk (continuous_const (y := (0 : Coord m))))))).congr
  rintro ⟨⟨⟨x,s⟩,⟨y,v⟩⟩,h⟩
  change y = x at h
  subst y
  rfl

include base in
theorem cylinder_prod
    (fixed : ∀ x ∈ U, ∀ s, oldPlane R A e D (x,s) = oldPlane R A e D (x,0))
    (a : Points R) (ha : a.1 ∈ U ∨ a.2 = 0) (w) :
    FromBottom R A e D M a w = Start R m a.1 w := by
  refine M.fixed _ _ _ (ha.elim (fun h => .inr (fixed _ h)) (fun h => .inl h.symm)) _ ?_
  change Start R m a.1 w ∈ (oldPlane R A e D (a.1,0) : Set _)
  rw [base]
  exact mem_range_self w

def wallInput (u : Foot p r) : Directions p r ≃ₗ[ℝ] ℝ × GEO12.Tangent R.rep.M (A.a u) :=
  (wallEquiv u).symm.trans ((LinearEquiv.refl ℝ _).prodCongr (attachEquiv A u))

def wallStart (m : ℕ) (u : Foot p r) :=
  (Start R m (A.a u)).comp (wallInput R A u).toLinearMap

theorem wallStart_cont (m : ℕ) (v : Directions p r) :
    Continuous fun u => wallStart R A m u v := by
  have cw := polar_cont (fun u : Foot p r => u.1) continuous_fst
    (fun _ => 1) continuous_const (fun _ => one_ne_zero) (fun _ => v.1) continuous_const
  let w := fun u : Foot p r => ((wallEquiv u).symm v).2
  have cj : Continuous fun u : Foot p r => (⟨footBase u,w u⟩ : FootTangent p r) := by
    have h : Continuous (equivTangentBundleProd 𝓘(ℝ,DiskSpace p) (S p)
        𝓘(ℝ,DiskSpace (r+1)) (DiskSpace (r+1))).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous
    exact h.comp (cw.snd.prodMk
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,DiskSpace (r+1))).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_const (y := v.2)))))
  have ct := attach_cont A id w cj
  have cp := (NormalBundles.join (d := R.rep.b.ambient) (e := m)).continuous_of_finiteDimensional
  have c := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord R.rep.b.ambient)).continuous.snd.comp
    (R.rep.b.regular.1.continuous_tangentMap (by simp))
  exact cw.fst.prodMk (cp.comp ((c.comp ct).prodMk (continuous_const (y := (0 : Coord m)))))

end IndexGeometry.TOP08.SurgeryTraceTangents

namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal
open scoped Classical
variable {p r : ℕ}

theorem diskCompact (r : ℕ) : CompactSpace (D r) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.closedBall,dist_zero_right] using!
    isCompact_closedBall (0 : DiskSpace (r+1)) 1

def shrink (t : unitInterval) (x : D p) : D p :=
  ⟨t.val • x.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right t.property.1 x.property).trans t.property.2⟩

lemma shrink_zero (x : D p) : shrink 0 x = center p := Subtype.ext (by simp [shrink,Surgery.center])
lemma shrink_one (x : D p) : shrink 1 x = x := Subtype.ext (by simp [shrink])

def cone (a : unitInterval × Foot p r) : Handle p r :=
  (shrink a.1 (edge a.2.1),a.2.2)

lemma cone_surj : Function.Surjective (@cone p r) := by
  rintro ⟨x,y⟩
  by_cases hx : 0 < ‖x.val‖
  · obtain ⟨b,hb⟩ := IndexGeometry.TOP08.Rounding.disk_angular x hx
    refine ⟨(⟨‖x.val‖,hx.le,x.property⟩,b,y),Prod.ext (Subtype.ext ?_) rfl⟩
    change ‖x.val‖ • b.val = x.val
    simpa using hb.symm
  obtain ⟨b,hb⟩ := (NormedSpace.sphere_nonempty
    (x := (0 : DiskSpace (p+1))) (r := 1)).mpr zero_le_one
  exact ⟨(0,⟨b,hb⟩,y),Prod.ext ((shrink_zero _).trans
    (Subtype.ext (norm_le_zero_iff.mp (not_lt.mp hx)).symm)) rfl⟩

theorem extend_cone {Z : Type} [TopologicalSpace Z] {z : Z} {f : C(Foot p r,Z)}
    (h : ContinuousMap.Homotopy (ContinuousMap.const _ z) f) :
    ∃ F : C(Handle p r,Z), ∀ u, F (wall u) = f u := by
  let _ := diskCompact r
  have c : Continuous (@cone p r) := by unfold cone shrink edge; fun_prop
  have q := c.isClosedMap.isQuotientMap c cone_surj
  have agree : ∀ a b : unitInterval × Foot p r, cone a = cone b → h a = h b := by
    rintro ⟨t,x,y⟩ ⟨s,u,v⟩ e
    have ey : y = v := congrArg Prod.snd e
    subst v
    have ex : t.val • x.val = s.val • u.val :=
      congrArg (fun w : Handle p r => w.1.val) e
    have et : t = s := Subtype.ext (by
      have ee := congrArg norm ex
      simpa only [norm_smul,Real.norm_of_nonneg t.property.1,Real.norm_of_nonneg s.property.1,
        mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp u.property,mul_one] using ee)
    subst s
    by_cases ht : t.val = 0
    · rw [show t = 0 from Subtype.ext ht]
      exact (h.map_zero_left (x,y)).trans (h.map_zero_left (u,y)).symm
    rw [show x = u from Subtype.ext (smul_right_injective _ ht ex)]
  choose g hg using (cone_surj (p := p) (r := r))
  have eq : (h ∘ g) ∘ cone = h := funext fun a => agree _ _ (hg _)
  refine ⟨⟨h ∘ g,q.continuous_iff.mpr (by rw [eq]; exact h.continuous)⟩,fun u => ?_⟩
  have hw : cone (1,u) = wall u := Prod.ext (shrink_one _) rfl
  exact (agree (g (wall u)) (1,u) ((hg _).trans hw.symm)).trans (h.map_one_left _)

/-- Extend a boundary map by contracting the second disk, traversing the
attaching cylinder, then contracting the first disk. -/
theorem extend_handle {Z : Type} [TopologicalSpace Z]
    (f : Foot p r → Z) (cf : Continuous f)
    (band : S p × unitInterval → Z) (cb : Continuous band)
    (core : D p → Z) (ck : Continuous core)
    (e0 : ∀ x, band (x,0) = f (x,center r))
    (e1 : ∀ x, band (x,1) = core (edge x)) :
    ∃ F : C(Handle p r,Z), ∀ u, F (wall u) = f u := by
  let g : C(Foot p r,Z) := ⟨fun u => f (u.1,center r),
    cf.comp (continuous_fst.prodMk continuous_const)⟩
  let k : C(Foot p r,Z) := ⟨fun u => core (edge u.1),by unfold edge; fun_prop⟩
  let h₁ : ContinuousMap.Homotopy (ContinuousMap.const _ (core (center p))) k :=
    { toFun := fun a => core (shrink a.1 (edge a.2.1))
      continuous_toFun := by unfold shrink edge; fun_prop
      map_zero_left := fun _ => congrArg _ (shrink_zero _)
      map_one_left := fun _ => congrArg _ (shrink_one _) }
  let h₂ : ContinuousMap.Homotopy g k :=
    { toFun := fun a => band (a.2.1,a.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun u => e0 u.1
      map_one_left := fun u => e1 u.1 }
  let h₃ : ContinuousMap.Homotopy g (⟨f,cf⟩ : C(Foot p r,Z)) :=
    { toFun := fun a => f (a.2.1,shrink a.1 a.2.2)
      continuous_toFun := by unfold shrink; fun_prop
      map_zero_left := fun u => congrArg (fun y => f (u.1,y)) (shrink_zero _)
      map_one_left := fun u => congrArg (fun y => f (u.1,y)) (shrink_one _) }
  exact extend_cone ((h₁.trans h₂.symm).trans h₃)

end IndexGeometry.TOP08.SurgeryTraceTangents

namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal
variable {p r : ℕ}

def segment (a b : D p) (s : unitInterval) : D p :=
  ⟨(1-s.val) • a.val + s.val • b.val,by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
      Real.norm_of_nonneg s.property.1]
    exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr s.property.2) a.property)
      (mul_le_of_le_one_right s.property.1 b.property)).trans (by simp)⟩

lemma segment_self (a : D p) (s : unitInterval) : segment a a s = a := by
  apply Subtype.ext
  simp [segment,← add_smul]

section Frames
variable {B K : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev Frames (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : Handle p r → Submodule ℝ B) :=
  {a : Handle p r × (K →L[ℝ] B) // Function.Injective a.2 ∧ (T a.1 : Set B) = range a.2}

set_option maxHeartbeats 1000000 in
theorem adjustBase {T : Handle p r → Submodule ℝ B} (P : Transport.Projection T)
    (F : C(Handle p r, Frames K T)) (h : ∀ u, (F (wall u)).val.1 = wall u) :
    ∃ J : ∀ a, K ≃ₗ[ℝ] T a, (∀ v, Continuous fun a => (J a v).val) ∧
      ∀ u v, (J (wall u) v).val = (F (wall u)).val.2 v := by
  let _ := diskCompact p
  let _ := diskCompact r
  let f := fun a => (F a).val.1
  have cf : Continuous f := (continuous_subtype_val.comp F.continuous).fst
  let g := fun a : Handle p r × unitInterval =>
    (segment (f a.1).1 a.1.1 a.2,segment (f a.1).2 a.1.2 a.2)
  have cg : Continuous g := by unfold g segment; fun_prop
  obtain ⟨S,cS,bS,hS⟩ := Transport.along (P.pull g cg)
  have h0 (a) : g (a,0) = f a :=
    Prod.ext (Subtype.ext (by simp [g,segment])) (Subtype.ext (by simp [g,segment]))
  have h1 (a) : g (a,1) = a :=
    Prod.ext (Subtype.ext (by simp [g,segment])) (Subtype.ext (by simp [g,segment]))
  have bs (a) : BijOn (S a) (T (f a)) (T a) := by
    simpa only [Function.comp_apply,h0,h1] using bS a
  let L (a) := (S a).toLinearMap.comp (F a).val.2.toLinearMap
  have hl (a) : Function.Injective (L a) ∧ (T a : Set B) = range (L a) :=
    Transport.after (F := (F a).val.2.toLinearMap) (F a).property.1 (F a).property.2 (bs a)
  refine ⟨fun a => ontoPlane (L a) (hl a).1 _ (hl a).2,?_,?_⟩
  · intro v
    exact cS.clm_apply ((continuous_subtype_val.comp F.continuous).snd.clm_apply
      (continuous_const (y := v)))
  · intro u v
    have hh (s) : g (wall u,s) = wall u := by
      simp only [g,f,h,segment_self]
    apply hS
    · intro s
      simp only [Function.comp_apply,hh]
    · change (F (wall u)).val.2 v ∈ (T (g (wall u,0)) : Set B)
      rw [h0,show f (wall u) = (F (wall u)).val.1 from rfl,(F (wall u)).property.2]
      exact mem_range_self v
end Frames
end IndexGeometry.TOP08.SurgeryTraceTangents
namespace IndexGeometry.TOP08.SurgeryTraceTangents
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec
open scoped Classical
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n p r m : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    {G : Germs A} (P : Presentation A G)
    {W : Set (SpaceVec R m)} (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (SpaceVec R m)) (U : Set R.rep.M)
abbrev axis (x : S p) : Foot p r := (x,Surgery.center r)

structure CoreFrames where
  disk : Surgery.D p → Directions p r →L[ℝ] SpaceVec R m
  cDisk : Continuous disk
  iDisk : ∀ x, Function.Injective (disk x)
  rDisk : ∀ x, (diskPlane R A e D (x,Surgery.center r) : Set _) = range (disk x)
  band : S p × unitInterval → Directions p r →L[ℝ] SpaceVec R m
  cBand : Continuous band
  iBand : ∀ a, Function.Injective (band a)
  rBand : ∀ a, (oldPlane R A e D (A.a (axis a.1),a.2) : Set _) = range (band a)
  bottom : ∀ x v, band (x,0) v = wallStart R A m (axis x) v
  top : ∀ x v, band (x,1) v = disk (edge x) v

theorem wall_eq (u : Foot p r) :
    oldPlane R A e D (A.a u,1) = diskPlane R A e D (wall u) := by
  have he : cylinder A (A.a u,1) = Surgery.block A (wall u) := Quot.sound ⟨u,rfl,rfl⟩
  exact congrArg (D ∘ e) he

theorem extend_frames (M : Transport.Motion (oldPlane R A e D))
    (base : ∀ x, (oldPlane R A e D (x,0) : Set _) = range (Start R m x))
    (Q : Transport.Projection (diskPlane R A e D)) (C : CoreFrames R A e D) :
    ∃ J : ∀ a, Directions p r ≃ₗ[ℝ] diskPlane R A e D a, (∀ v, Continuous fun a => (J a v).val) ∧
      ∀ u t v, (J (wall u) (wallVector u t v)).val =
        FromBottom R A e D M (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v) := by
  let Z := Frames (Directions p r) (diskPlane R A e D)
  let f : Foot p r → Z := fun u =>
    ⟨(wall u,(M.move (A.a u,0,1)).comp (wallStart R A m u).toContinuousLinearMap), by
      have hs : Function.Injective (wallStart R A m u) :=
        (productD_injective R.rep.b.regular m _).comp (wallInput R A u).injective
      have hr : (oldPlane R A e D (A.a u,0) : Set _) = range (wallStart R A m u) := by
        rw [base]
        exact ((wallInput R A u).surjective.range_comp (Start R m (A.a u))).symm
      have h := M.bij (A.a u) 0 1
      rw [wall_eq] at h
      exact Transport.after hs hr h⟩
  let b : S p × unitInterval → Z := fun a =>
    ⟨(wall (axis a.1),(M.move (A.a (axis a.1),a.2,1)).comp (C.band a)), by
      have h := M.bij (A.a (axis a.1)) a.2 1
      rw [wall_eq] at h
      exact Transport.after (F := (C.band a).toLinearMap) (C.iBand a) (C.rBand a) h⟩
  let k : Surgery.D p → Z := fun x =>
    ⟨((x,Surgery.center r),C.disk x),C.iDisk x,C.rDisk x⟩
  have ca := A.embedding.continuous
  have cm := M.cont
  have cf : Continuous f := by
    have hw : Continuous fun u => (wallStart R A m u).toContinuousLinearMap :=
      continuous_clm_apply.mpr (wallStart_cont R A m)
    apply Continuous.subtype_mk
    exact (show Continuous (@wall p r) by unfold wall edge; fun_prop).prodMk
      ((cm.comp (ca.prodMk continuous_const)).clm_comp hw)
  have cb : Continuous b := by
    have ca' : Continuous fun a : S p × unitInterval => A.a (axis a.1) :=
      ca.comp (continuous_fst.prodMk continuous_const)
    apply Continuous.subtype_mk
    exact (show Continuous fun a : S p × unitInterval => wall (axis (r := r) a.1) by
      unfold wall axis edge; fun_prop).prodMk
      ((cm.comp (ca'.prodMk (continuous_snd.prodMk continuous_const))).clm_comp C.cBand)
  have ck : Continuous k :=
    ((continuous_id.prodMk continuous_const).prodMk C.cDisk).subtype_mk _
  have low (x) : b (x,0) = f (axis x) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact ContinuousLinearMap.ext fun v => congrArg (M.move (A.a (axis x),0,1)) (C.bottom x v)
  have high (x) : b (x,1) = k (edge x) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply ContinuousLinearMap.ext
    intro v
    have hv : C.band (x,1) v ∈ (oldPlane R A e D (A.a (axis x),1) : Set _) := by
      rw [C.rBand (x,1)]
      exact mem_range_self _
    exact (M.fixed _ _ _ (.inl rfl) _ hv).trans (C.top x v)
  obtain ⟨F,hF⟩ := extend_handle f cf b cb k ck low high
  obtain ⟨J,cJ,hJ⟩ := adjustBase Q F (fun u => by rw [hF])
  refine ⟨J,cJ,fun u t v => ?_⟩
  rw [hJ,hF,← wallEquiv_apply]
  change M.move (A.a u,0,1) (Start R m (A.a u) (wallInput R A u (wallEquiv u (t,v)))) = _
  rw [wallInput,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl


def coreProblem : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r),
  ∀ (G : Germs A) (P : Presentation A G)
    (m : ℕ) (W : Set (SpaceVec R m)) (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (SpaceVec R m)), Regular R A P e D →
  ∀ δ : ℝ, 0 < δ →
  (∀ (x : R.rep.M) (s : unitInterval), s.val < δ →
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m))) →
  (∀ (x : R.rep.M) (s : unitInterval), s.val < δ →
    (oldPlane R A e D (x,s) : Set _) = range (Start R m x)) →
    Nonempty (CoreFrames R A e D)

theorem comparisons_of_core (h : coreProblem) : SurgeryTraceTangentsSpec.comparisons := by
  intro X n p r Y z R A hn G P H m W e D f reg U δ ho hc ha hδ hp
  obtain ⟨C⟩ := h R A G P m W e D reg δ hδ (fun x s hx => (hp x s (.inr hx)).1)
    (fun x s hx => (hp x s (.inr hx)).2)
  have base : ∀ x, (oldPlane R A e D (x,0) : Set _) = range (Start R m x) :=
    fun x => (hp x 0 (.inr hδ)).2
  have fixed : ∀ x ∈ U, ∀ s, oldPlane R A e D (x,s) = oldPlane R A e D (x,0) :=
    fun x hx s => SetLike.coe_injective ((hp x s (.inl hx)).2.trans (base x).symm)
  obtain ⟨M⟩ := old_motion R A P e D U reg ho hc fixed
  obtain ⟨Q⟩ := disk_projection R A P e D reg
  obtain ⟨J,cj,hj⟩ := extend_frames R A e D M base Q C
  let L a := ontoPlane _ (cylinder_data R A e D M base a).1 _ (cylinder_data R A e D M base a).2
  exact assemble R A m W e D U L J (cylinder_cont R A e D M) cj
    (fun u t v => (hj u t v).symm)
    (fun x s hx t v => cylinder_prod R A e D U M base fixed (x,s) hx (t,v))

end IndexGeometry.TOP08.SurgeryTraceTangents
noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter Topology
namespace IndexGeometry.TOP08.SurgeryTraceTangents.Tube
open Surgery Surgery.Normal
open IndexGeometry.TOP08.Rounding
set_option maxHeartbeats 1200000
variable {M : GEO12.Manifold} {p r : ℕ} (A : Datum M p r)

def zone (p r : ℕ) : Set (Directions p r) :=
  {x | ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 1}

abbrev Z (p r : ℕ) := ↥(zone p r)
def inner (h : Handle p r) : Z p r :=
  ⟨(h.1.val,h.2.val),h.1.property.trans (by norm_num),h.2.property⟩
def outer (u : Foot p r) (s : unitInterval) : Z p r :=
  ⟨((2-s.val) • u.1.val,u.2.val),by
    have := s.property
    rw [TraceCharts.scaled _ (by linarith [s.property.2] : 0 < 2-s.val)]
    linarith [s.property.1],u.2.property⟩

lemma outer_one (u : Foot p r) : outer u 1 = inner (wall u) :=
  Subtype.ext (Prod.ext (by norm_num [outer,inner,wall,edge]) rfl)

lemma outer_norm (u : Foot p r) (s : unitInterval) :
    ‖(outer u s).val.1‖ = 2-s.val :=
  TraceCharts.scaled u.1 (by linarith [s.property.2])

lemma outer_inj {u v : Foot p r} {s t : unitInterval} (h : outer u s = outer v t) :
    u = v ∧ s = t := by
  obtain ⟨ha,hb⟩ := TraceCharts.scaled_inj (v := u.1) (w := v.1)
    (show 0 < 2-s.val by linarith [s.property.2]) (show 0 < 2-t.val by linarith [t.property.2])
    (congrArg (fun z : Z p r => z.val.1) h)
  exact ⟨Prod.ext hb (Subtype.ext (congrArg (fun z : Z p r => z.val.2) h)),
    Subtype.ext (by linarith)⟩

lemma outer_exists (z : Z p r) (h : 1 ≤ ‖z.val.1‖) :
    ∃ u s, outer u s = z := by
  have hn : z.val.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let x : S p := ⟨‖z.val.1‖⁻¹ • z.val.1,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])⟩
  refine ⟨(x,⟨z.val.2,z.property.2⟩),
    ⟨2-‖z.val.1‖,sub_nonneg.mpr z.property.1,by linarith⟩,Subtype.ext (Prod.ext ?_ rfl)⟩
  change (2-(2-‖z.val.1‖)) • (‖z.val.1‖⁻¹ • z.val.1) = _
  rw [sub_sub_cancel,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

def leg (z : Z p r) : Trace A :=
  if h : ‖z.val.1‖ ≤ 1 then Surgery.block A (⟨z.val.1,h⟩,⟨z.val.2,z.property.2⟩)
  else
    let w := outer_exists z (le_of_not_ge h)
    cylinder A (A.a w.choose,w.choose_spec.choose)

lemma leg_inner (h : Handle p r) : leg A (inner h) = Surgery.block A h := by
  rw [leg,dite_eq_left (show ‖(inner h).val.1‖ ≤ 1 from h.1.property)]
  rfl

lemma leg_outer (u : Foot p r) (s : unitInterval) :
    leg A (outer u s) = cylinder A (A.a u,s) := by
  by_cases h : ‖(outer u s).val.1‖ ≤ 1
  · rw [outer_norm] at h
    have he : s = 1 := Subtype.ext (le_antisymm s.property.2 (by change (1:ℝ) ≤ s.val; linarith))
    rw [he,outer_one,leg_inner]
    exact (Quot.sound ⟨u,rfl,rfl⟩).symm
  · rw [leg,dite_eq_right h]
    have w := outer_exists (outer u s) (le_of_not_ge h)
    exact congrArg (cylinder A) (Prod.ext (congrArg A.a (outer_inj w.choose_spec.choose_spec).1)
      (outer_inj w.choose_spec.choose_spec).2)

lemma cases_zone (z : Z p r) : (∃ h, inner h = z) ∨ ∃ u s, outer u s = z := by
  rcases le_total ‖z.val.1‖ 1 with h|h
  · exact .inl ⟨(⟨_,h⟩,⟨_,z.property.2⟩),rfl⟩
  exact .inr (outer_exists z h)

lemma leg_cont : Continuous (leg A) := by
  let _ := diskCompact p
  let _ := diskCompact r
  let j : Handle p r ⊕ (Foot p r × unitInterval) → Z p r :=
    Sum.elim inner (fun z => outer z.1 z.2)
  have cj : Continuous j := by
    apply continuous_sum_dom.mpr
    exact ⟨show Continuous (@inner p r) by unfold inner; fun_prop,
      show Continuous (fun z : Foot p r × unitInterval => outer z.1 z.2) by unfold outer; fun_prop⟩
  have hj : Function.Surjective j := by
    intro z
    rcases cases_zone z with ⟨h,rfl⟩|⟨u,s,rfl⟩
    · exact ⟨.inl h,rfl⟩
    · exact ⟨.inr (u,s),rfl⟩
  apply (cj.isClosedMap.isQuotientMap cj hj).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  exact ⟨(trace_legs A).2.continuous.congr (fun h => (leg_inner A h).symm),
    ((trace_legs A).1.continuous.comp ((A.embedding.continuous.comp continuous_fst).prodMk
      continuous_snd)).congr fun a => (leg_outer A a.1 a.2).symm⟩

lemma leg_block {z : Z p r} {h : Handle p r} (e : leg A z = Surgery.block A h) :
    z = inner h := by
  rcases cases_zone z with ⟨w,rfl⟩|⟨u,s,rfl⟩
  · rw [leg_inner] at e
    exact congrArg inner ((trace_legs A).2.injective e)
  rw [leg_outer] at e
  obtain ⟨v,hv,rfl⟩ := (leg_intersection A _ _).mp e
  rw [show s = 1 from congrArg Prod.snd hv,outer_one,
    show u = v from A.embedding.injective (congrArg Prod.fst hv)]
  rfl

lemma leg_old {z : Z p r} {a : M × unitInterval} (e : leg A z = cylinder A a) :
    ∃ u, a.1 = A.a u ∧ z = outer u a.2 := by
  rcases cases_zone z with ⟨w,rfl⟩|⟨u,s,rfl⟩
  · rw [leg_inner] at e
    obtain ⟨v,rfl,rfl⟩ := (leg_intersection A _ _).mp e.symm
    exact ⟨v,rfl,(outer_one v).symm⟩
  rw [leg_outer] at e
  rw [← (trace_legs A).1.injective e]
  exact ⟨u,rfl,rfl⟩

lemma leg_inj : Function.Injective (leg A) := by
  intro a b h
  rcases cases_zone b with ⟨w,rfl⟩|⟨u,s,rfl⟩
  · rw [leg_inner] at h
    exact leg_block A h
  rw [leg_outer] at h
  obtain ⟨v,hv,he⟩ := leg_old A h
  rw [A.embedding.injective hv]
  exact he


open JointTopology.Surgery.TraceCharts JointTopology.Surgery.Radial
open JointTopology.HandleData (ambient charts matchesAt)
variable {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)} {x : s}

lemma two_sub {v : s → ℝ} (h : Good x v) : Good x (fun y => 2 - v y) := by
  obtain ⟨U,o,hx,a,ha,he⟩ := h
  exact ⟨U,o,hx,fun t => 2 - a t,contDiffOn_const.sub ha,he.mono fun _ e => congrArg (2 - ·) e⟩

lemma forward {G : Germs A} {f : s → Z p r} (h0 : (f x).val.2 = 0)
    (h : ambient Subtype.val s f x) : tracePlots A G s (leg A ∘ f) x := by
  let v := fun y => (f y).val.1
  let w := fun y => (f y).val.2
  obtain ⟨hv,hw⟩ : Good x v ∧ Good x w := goodPair.mp h
  by_cases hl : ‖v x‖ < 1
  · let b : s → Handle p r := fun y =>
      (if hy : ‖v y‖ ≤ 1 then ⟨v y,hy⟩ else center p,⟨w y,(f y).property.2⟩)
    have he : ∀ᶠ y in 𝓝 x, inner (b y) = f y := by
      filter_upwards [(goodContinuous hv).norm.eventually (gt_mem_nhds hl)] with y hy
      exact Subtype.ext (Prod.ext (by simp [b,inner,dite_eq_left (le_of_lt hy),v]) rfl)
    refine .inr (.inl ⟨b,?_,?_,?_⟩)
    · change ‖(inner (b x)).val.1‖ < 1
      rw [he.self_of_nhds]
      exact hl
    · exact (ambientCongr id (f := fun y => (f y).val) (g := fun y => (inner (b y)).val)
        (he.mono fun _ h => congrArg Subtype.val h.symm)).mp h
    · exact he.mono fun y hy => (congrArg (leg A) hy.symm).trans (leg_inner A _)
  have hn : v x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let z : s → Foot p r := fun y =>
    (if hy : v y ≠ 0 then ⟨normalizeV (v y),mem_sphere_zero_iff_norm.mpr (normalizeV_norm hy)⟩
      else ⟨normalizeV (v x),mem_sphere_zero_iff_norm.mpr (normalizeV_norm hn)⟩,
      ⟨w y,(f y).property.2⟩)
  have hne := (goodContinuous hv).eventually (eventually_ne_nhds hn)
  have hz : Good x (fun y => (z y).1.val) :=
    (ambientCongr id (f := fun y => normalizeV (v y))
      (g := fun y => (z y).1.val) (hne.mono fun y hy => by simp [z,hy])).mp (hv.normalized hn)
  have eq (y) (hy : v y ≠ 0) : v y = ‖v y‖ • (z y).1.val := by
    simp [z,hy,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  have eo (y) (hy : 1 ≤ ‖v y‖) : ∃ t : unitInterval, t.val = 2-‖v y‖ ∧
      leg A (f y) = cylinder A (A.a (z y),t) := by
    let t : unitInterval := ⟨2-‖v y‖,sub_nonneg.mpr (f y).property.1,by linarith⟩
    have et : f y = outer (z y) t := by
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      change v y = (2-(2-‖v y‖)) • _
      rw [sub_sub_cancel]
      exact eq _ (norm_ne_zero_iff.mp (by linarith))
    exact ⟨t,rfl,(congrArg (leg A) et).trans (leg_outer A _ _)⟩
  by_cases hh : ‖v x‖ = 1
  · refine .inr (.inr (.inl ⟨z,fun y => 1-‖v y‖,?_,sub_eq_zero.mpr hh.symm,
      goodPair.mpr ⟨hz,goodPair.mpr ⟨hw,(hv.norm hn).oneSub⟩⟩,?_⟩))
    · change ‖(f x).val.2‖ < 1
      simp [h0]
    filter_upwards [hne] with y hy
    rcases le_total 1 ‖v y‖ with h|h
    · obtain ⟨t,ht,he⟩ := eo y h
      exact .inl ⟨t,by linarith,he⟩
    · refine .inr ⟨⟨v y,h⟩,?_,leg_inner A (⟨v y,h⟩,(z y).2)⟩
      rw [sub_sub_cancel]
      exact eq y hy
  have hgt : 1 < ‖v x‖ := lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hh)
  let t : s → unitInterval := fun y =>
    if hy : 1 ≤ ‖v y‖ then (eo y hy).choose else 0
  have he : ∀ᶠ y in 𝓝 x, (t y).val = 2-‖v y‖ ∧
      leg A (f y) = cylinder A (A.a (z y),t y) := by
    filter_upwards [(goodContinuous hv).norm.eventually (lt_mem_nhds hgt)] with y hy
    dsimp only [t]
    rw [dite_eq_left (le_of_lt hy)]
    exact (eo y hy.le).choose_spec
  refine .inl ⟨fun y => (A.a (z y),t y),?_,fun h =>
    (Surgery.Rounding.CenterSigns.insideA (A := A) _ h).elim,⟨?_,?_⟩,he.mono fun _ h => h.2⟩
  · intro ht
    have e := he.self_of_nhds.1
    rw [show t x = 1 from ht] at e
    change (1:ℝ) = _ at e
    linarith
  · exact (attaching_plots A _ d s z x rfl).mp (goodPair.mpr ⟨hz,hw⟩)
  · exact (ambientCongr id (f := fun y => 2-‖v y‖) (g := fun y => (t y).val)
      (he.mono fun _ h => h.1.symm)).mp (two_sub (hv.norm hn))


lemma backward {G : Germs A} {f : s → Z p r} (h0 : (f x).val.2 = 0)
    (h : tracePlots A G s (leg A ∘ f) x) : ambient Subtype.val s f x := by
  rcases Surgery.Rounding.CenterSigns.casesPlot h with
    ⟨g,_,_,hg,e⟩|⟨g,_,hg,e⟩|⟨z,u,_,hu,hg,e⟩|⟨z,hz⟩|⟨a,ha,he⟩
  · obtain ⟨v,hv,_⟩ := leg_old A e.eq_of_nhds
    let _ : Nonempty (Foot p r) := ⟨v⟩
    let a := fun y => Function.invFun A.a (g y).1
    have h : ∀ᶠ y in 𝓝 x, A.a (a y) = (g y).1 ∧ f y = outer (a y) (g y).2 := by
      filter_upwards [e] with y hy
      obtain ⟨w,hw,hw'⟩ := leg_old A hy
      have ha : a y = w := by
        unfold a
        rw [hw,Function.leftInverse_invFun A.embedding.injective]
      exact ha.symm ▸ ⟨hw.symm,hw'⟩
    have ha := (attaching_plots A _ d s a x rfl).mpr
      ((JointTopology.DGlue.chartsCongr _ (f := fun y => (g y).1) (g := A.a ∘ a)
        (h.mono fun _ hy => hy.1.symm)).mp hg.1)
    obtain ⟨hx,hy⟩ := goodPair.mp ha
    have ht : Good x (fun y => (g y).2.val) := hg.2
    exact (ambientCongr id (f := fun y => (outer (a y) (g y).2).val)
      (g := fun y => (f y).val) (h.mono fun _ h => congrArg Subtype.val h.2.symm)).mp
      (goodPair.mpr ⟨(two_sub ht).smul hx,hy⟩)
  · exact (ambientCongr id (f := fun y => (inner (g y)).val)
      (g := fun y => (f y).val) (e.mono fun _ h => congrArg Subtype.val (leg_block A h).symm)).mp hg
  · obtain ⟨ha,hd⟩ := goodPair.mp hg
    obtain ⟨hb,hc⟩ := goodPair.mp hd
    refine (ambientCongr id (f := fun y => ((1-u y) • (z y).1.val,(z y).2.val))
      (g := fun y => (f y).val) ?_).mp (goodPair.mpr ⟨hc.oneSub.smul ha,hb⟩)
    filter_upwards [e] with y hy
    rcases hy with ⟨t,ht,he⟩|⟨b,hb,he⟩
    · rw [show f y = outer (z y) t from leg_inj A (he.trans (leg_outer A _ _).symm)]
      change (_,_) = ((2-t.val) • (z y).1.val,(z y).2.val)
      rw [ht,show 2-(1+u y) = 1-u y by ring]
    · rw [leg_block A he]
      exact Prod.ext hb.symm rfl
  · rw [leg_block A hz] at h0
    exact (ne_zero_of_mem_unit_sphere z.2 h0).elim
  · obtain ⟨w,hw,_⟩ := leg_old A he
    exact (Surgery.Rounding.CenterSigns.insideA (A := A) w (hw ▸ ha)).elim

variable {A} {G : Germs A} (P : Presentation A G)
def body := P.body ∘ leg A

lemma match_body (z : Z p r) (hz : z.val.2 = 0) :
    matchesAt (ambient Subtype.val) (charts P.W.presentation) (body P) z := by
  rintro d s f x rfl
  exact Iff.trans ⟨forward A hz,backward A hz⟩ (P.traceAtlas _ d s (leg A ∘ f) x rfl)


open IndexGeometry.GEO12.Atlas IndexGeometry.GEO12.Support.AtlasComparison

def smoothLeg (v : Directions p r) : P.W :=
  if h : v ∈ zone p r then body P ⟨v,h⟩ else body P (inner (Surgery.center p,Surgery.center r))

lemma smoothLeg_val (z : Z p r) : smoothLeg P z.val = body P z :=
  dite_eq_left z.property

lemma zone_mem (z : Z p r) (h0 : z.val.2 = 0) (h : ‖z.val.1‖ < 2) :
    zone p r ∈ 𝓝 z.val := by
  have h2 : ‖z.val.2‖ < 1 := by simp [h0]
  filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds h),
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h2)] with v hv hw
  exact ⟨hv.le,hw.le⟩

lemma body_regular (z : Z p r) (hz : z.val.2 = 0) (h : ‖z.val.1‖ < 2) :
    ContMDiffAt 𝓘(ℝ,Directions p r) P.W.model ∞ (smoothLeg P) z.val ∧
    Function.Bijective (mfderiv 𝓘(ℝ,Directions p r) P.W.model (smoothLeg P) z.val) := by
  have cj : Continuous (body P) := P.body.continuous.comp (leg_cont A)
  have ij : Function.Injective (body P) := P.body.injective.comp (leg_inj A)
  let c := chart P.W (body P z)
  have hc := P.W.compatible (chart_mem_atlas _ (body P z))
  have hm := mem_chart_source (SmoothManifolds.ModelData.ModelSpace P.W.dim P.W.kind) (body P z)
  obtain ⟨F,hF,eF⟩ := chartExtension continuous_subtype_val Subtype.val_injective
    (match_body P z hz) c hc hm
  obtain ⟨L,hL,eL⟩ := inverseChartExtension cj ij (match_body P z hz) c hc hm
  have hn := zone_mem z hz h
  have cm : ContinuousAt (smoothLeg P) z.val := by
    apply ContinuousWithinAt.continuousAt _ hn
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ z.property]
    exact (cj.congr (fun y => (smoothLeg_val P y).symm)).continuousAt
  have trans {q : Directions p r → Prop} (hq : ∀ᶠ w : Z p r in 𝓝 z, q w.val) :
      ∀ᶠ v in 𝓝 z.val, q v := by
    rw [nhds_subtype_eq_comap,eventually_comap] at hq
    filter_upwards [hq,hn] with v hv h
    exact hv (⟨v,h⟩ : Z p r) rfl
  have eq : extChartAt P.W.model (smoothLeg P z.val) ∘ smoothLeg P =ᶠ[𝓝 z.val] F := by
    apply trans
    filter_upwards [eF] with w hw
    rw [Function.comp_apply,smoothLeg_val,smoothLeg_val,extValue]
    exact hw.symm
  have hd : ContMDiffAt 𝓘(ℝ,Directions p r) P.W.model ∞ (smoothLeg P) z.val := by
    refine contMDiffAt_iff.mpr ⟨cm,?_⟩
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ,extChartAt_model_space_eq_id]
    exact hF.congr_of_eventuallyEq eq
  have left : L ∘ F =ᶠ[𝓝 z.val] id := by
    apply trans
    filter_upwards [eF,eL] with w h1 h2
    exact (congrArg L h1).trans h2
  have dl : DifferentiableAt ℝ L (F z.val) := by
    rw [eF.self_of_nhds]
    exact hL.differentiableAt (by simp)
  have di := left.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dl (hF.differentiableAt (by simp)),fderiv_id] at di
  have hi : Function.Injective (fderiv ℝ F z.val).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ L (F z.val))
      (fun v => DFunLike.congr_fun di v)
  have hb : Function.Bijective (fderiv ℝ F z.val).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Directions,DiskSpace,JointTopology.HandleData.V,Module.finrank_prod,
        SmoothManifolds.ModelData.Euclidean,P.traceDim,A.dim]; omega)).mp hi⟩
  refine ⟨hd,?_⟩
  have md := hd.mdifferentiableAt (by simp)
  simp only [mfderiv,ite_eq_left md,writtenInExtChartAt,modelWithCornersSelf_coe,
    range_id,fderivWithin_univ,extChartAt_model_space_eq_id]
  rw [← eq.fderiv_eq (𝕜 := ℝ)] at hb
  exact hb

end IndexGeometry.TOP08.SurgeryTraceTangents.Tube

namespace IndexGeometry.TOP08.SurgeryTraceTangents.Tube
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec
open scoped Classical
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n p r m : ℕ} {Y : Set X} {z : H Y n}
    (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    {G : Germs A} (P : Presentation A G)
    {W : Set (SpaceVec R m)} (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (SpaceVec R m)) (U : Set R.rep.M)

def scene := realizer R A P e ∘ smoothLeg P
def frame (w : Z p r) := fderiv ℝ (scene R A P e) w.val

lemma scene_val (w : Z p r) : scene R A P e w.val = (e (leg A w)).val := by
  simp only [scene,realizer,Function.comp_apply,smoothLeg_val,body,Homeomorph.symm_apply_apply]

lemma scene_data (reg : Regular R A P e D) (w : Z p r)
    (h0 : w.val.2 = 0) (h : ‖w.val.1‖ < 2) :
    ContDiffAt ℝ ∞ (scene R A P e) w.val ∧ Function.Injective (frame R A P e w) ∧
    (D (e (leg A w)) : Set _) = range (frame R A P e w) := by
  have hr := reg (smoothLeg P w.val) (by
    rintro ⟨x,s,hx,_,he⟩
    rw [smoothLeg_val] at he
    obtain ⟨u,hu,_⟩ := leg_old A (P.body.injective he.symm)
    exact Surgery.Rounding.CenterSigns.insideA (A := A) u (hu ▸ hx))
  obtain ⟨hd,hb⟩ := body_regular P w h0 h
  have he := mfderiv_comp w.val (hr.1.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have val (u : Directions p r) : frame R A P e w u = df R A P e (smoothLeg P w.val)
      (mfderiv 𝓘(ℝ,Directions p r) P.W.model (smoothLeg P) w.val u) := DFunLike.congr_fun he u
  refine ⟨(hr.1.comp w.val hd).contDiffAt,?_,?_⟩
  · intro u v heq
    exact hb.1 (hr.2.1 ((val u).symm.trans (heq.trans (val v))))
  · have hright := hr.2.2
    have eq : P.body.symm (smoothLeg P w.val) = leg A w := by
      simp only [smoothLeg_val,body,Function.comp_apply,Homeomorph.symm_apply_apply]
    rw [eq] at hright
    rw [← hright]
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨t,rfl⟩ := hb.2 u
      exact ⟨t,val t⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,(val u).symm⟩

lemma frame_cont {T : Type} [TopologicalSpace T] (reg : Regular R A P e D)
    (g : T → Z p r) (cg : Continuous g) (h0 : ∀ t, (g t).val.2 = 0)
    (h : ∀ t, ‖(g t).val.1‖ < 2) :
    Continuous fun t => frame R A P e (g t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((scene_data R A P e D reg (g t) (h0 t) (h t)).1.continuousAt_fderiv
    (by simp)).comp (f := fun y => (g y).val) (continuous_subtype_val.comp cg).continuousAt

lemma radius_pos (s : unitInterval) : 0 < 2-s.val := by linarith [s.property.2]

def rescale (x : S p) (s : unitInterval) (r : ℕ) :
    Directions p r ≃ₗ[ℝ] Directions p r :=
  ((polarEquiv x one_ne_zero).symm.trans (polarEquiv x (radius_pos s).ne')).prodCongr
    (LinearEquiv.refl ℝ _)

lemma rescale_one (x : S p) (v : Directions p r) : rescale x 1 r v = v := by
  have e : polarEquiv x (radius_pos 1).ne' = polarEquiv x one_ne_zero := by
    unfold polarEquiv
    ext a
    all_goals norm_num [polarMap]
  rw [rescale,e,LinearEquiv.prodCongr_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

lemma rescale_cont (r : ℕ) :
    Continuous fun a : S p × unitInterval => (rescale a.1 a.2 r).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply continuous_clm_apply.mpr
  intro v
  have h := polar_cont (fun a : S p × unitInterval => a.1) continuous_fst _ continuous_const
    (fun _ => one_ne_zero) _ (continuous_const (y := v.1))
  have : Fact (Module.finrank ℝ (DiskSpace (p+1)) = p+1) :=
    ⟨by simp [DiskSpace,JointTopology.HandleData.V]⟩
  have cs : ContMDiff 𝓘(ℝ,DiskSpace p) 𝓘(ℝ,DiskSpace (p+1)) ∞
        (fun z : S p => z.val) := contMDiff_coe_sphere
  have cv := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,DiskSpace (p+1))).continuous.snd.comp
      (cs.continuous_tangentMap (by simp))).comp h.snd
  have cr : Continuous fun a : S p × unitInterval => 2-a.2.val :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  exact ((cr.smul cv).sub (h.fst.smul (continuous_subtype_val.comp continuous_fst))).prodMk
    (continuous_const (y := v.2))


variable {δ : ℝ}
def Bottom : Prop :=
  ∀ (x : R.rep.M) (s : unitInterval), s.val < δ →
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m))

lemma scene_bottom (bt : Bottom R A e (δ := δ)) (x : S p) (s : unitInterval) (hs : s.val < δ)
    (y : DiskSpace (r+1)) (hy : ‖y‖ ≤ 1) :
    scene R A P e ((2-s.val) • x.val,y) =
      (s.val, Fin.append (R.rep.b.emb (Surgery.extend (M := R.rep.M) A.a (x,y))) (0 : Coord m)) := by
  have h := (scene_val R A P e (outer (x,⟨y,hy⟩) s)).trans
    ((congrArg (fun a => (e a).val) (leg_outer A _ _)).trans (bt _ s hs))
  rw [Surgery.extend,dite_eq_left (show ‖(x,y).2‖ ≤ 1 from hy)]
  exact h

lemma band_spatial (reg : Regular R A P e D) (bt : Bottom R A e (δ := δ))
    (x : S p) (s : unitInterval) (hs : s.val < δ) (hp : 0 < s.val)
    (v : DiskSpace p × DiskSpace (r+1)) :
    frame R A P e (outer (axis x) s) ((2-s.val) • sphereD x v.1,v.2) =
      Start R m (A.a (axis x)) (0,attachEquiv A (axis x) v) := by
  let a : S p × DiskSpace (r+1) := (x,0)
  have hcut : cut p r ∈ 𝓝 a :=
    (continuous_snd.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖a.2‖ < 1 by simp [a]))).mono fun _ h => le_of_lt h
  have he : Surgery.extend (M := R.rep.M) A.a a = A.a (axis x) := by
    simp [Surgery.extend,a,axis,Surgery.center]
  have hScene := (scene_data R A P e D reg (outer (axis x) s) rfl
    (by rw [outer_norm]; linarith)).1
  have : Fact (Module.finrank ℝ (DiskSpace (p+1)) = p+1) :=
    ⟨by simp [DiskSpace,JointTopology.HandleData.V]⟩
  have cs : ContMDiff 𝓘(ℝ,DiskSpace p) 𝓘(ℝ,DiskSpace (p+1)) ∞
        (fun z : S p => z.val) := contMDiff_coe_sphere
  let k : S p × DiskSpace (r+1) → Directions p r :=
    fun z => ((2-s.val) • z.1.val,z.2)
  have dk := (((cs x).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
    (hasMFDerivAt_fst (I := 𝓘(ℝ,DiskSpace p)) (I' := 𝓘(ℝ,DiskSpace (r+1))) a)).const_smul
      (2-s.val)
  have dy := hasMFDerivAt_snd (I := 𝓘(ℝ,DiskSpace p)) (I' := 𝓘(ℝ,DiskSpace (r+1))) a
  have hk : HasMFDerivAt (model p r) 𝓘(ℝ,Directions p r) k a
      ((2-s.val) • ((mfderiv 𝓘(ℝ,DiskSpace p) 𝓘(ℝ,DiskSpace (p+1))
        (fun z : S p => z.val) x).comp (ContinuousLinearMap.fst ℝ _ _)) |>.prod
        (ContinuousLinearMap.snd ℝ _ _)) :=
    ⟨dk.1.prodMk_nhds dy.1,dk.2.prodMk dy.2⟩
  have hdk := ((hScene.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp a hk)
  let pad := (NormalBundles.join (d := R.rep.b.ambient) (e := m)).comp
    (LinearMap.inl ℝ _ (Coord m))
  have da := ((A.smooth.contMDiffAt hcut).mdifferentiableAt (by simp)).hasMFDerivAt
  have db := ((R.rep.b.regular.1.mdifferentiable (by simp)) _).hasMFDerivAt.comp a da
  have dp := pad.toContinuousLinearMap.hasMFDerivAt.comp a db
  have dt := hasMFDerivAt_const (I := model p r) (I' := 𝓘(ℝ,ℝ)) s.val a
  let g := fun z => (s.val,pad (R.rep.b.emb (Surgery.extend (M := R.rep.M) A.a z)))
  have dg := dt.prodMk dp
  have eq : scene R A P e ∘ k =ᶠ[𝓝 a] g :=
    (show ∀ᶠ z in 𝓝 a, z ∈ cut p r from hcut).mono fun z hz =>
      scene_bottom R A P e bt z.1 s hs z.2 hz
  have ee := (hdk.congr_of_eventuallyEq_abuse eq.symm).mfderiv
  have ed : mfderiv (model p r) 𝓘(ℝ,SpaceVec R m) g a =
      (0 : TangentSpace (model p r) a →L[ℝ] ℝ).prod
      (pad.toContinuousLinearMap.comp ((mfderiv R.rep.M.model 𝓘(ℝ,Coord R.rep.b.ambient)
        R.rep.b.emb (Surgery.extend (M := R.rep.M) A.a a)).comp
        (mfderiv (model p r) R.rep.M.model (Surgery.extend (M := R.rep.M) A.a) a))) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dg.1,dg.2⟩
  have hv := DFunLike.congr_fun (ee.symm.trans ed) v
  change _ = Start R m (A.a (axis x)) (0,mfderivWithin (model p r) R.rep.M.model
    (Surgery.extend (M := R.rep.M) A.a) (cut p r) a v)
  rw [mfderivWithin_of_mem_nhds hcut,← he]
  exact hv

lemma band_time (reg : Regular R A P e D) (bt : Bottom R A e (δ := δ))
    (x : S p) (s : unitInterval) (hs : s.val < δ) (hp : 0 < s.val) (hl : s.val < 1)
    (t : ℝ) :
    frame R A P e (outer (axis x) s) ((-t) • x.val,0) = (t,0) := by
  have hScene := (scene_data R A P e D reg (outer (axis x) s) rfl
    (by rw [outer_norm]; linarith)).1
  let k : ℝ → Directions p r := fun u => ((2-u) • x.val,0)
  let c := Fin.append (R.rep.b.emb (A.a (axis x))) (0 : Coord m)
  have eq : scene R A P e ∘ k =ᶠ[𝓝 s.val] fun u => (u,c) := by
    filter_upwards [lt_mem_nhds hp,gt_mem_nhds hl,gt_mem_nhds hs] with u h1 h2 h3
    let a : unitInterval := ⟨u,h1.le,h2.le⟩
    exact (scene_val R A P e (outer (axis x) a)).trans
      ((congrArg (fun b => (e b).val) (leg_outer A (axis x) a)).trans (bt _ a h3))
  have dk := ((((hasFDerivAt_const (𝕜 := ℝ) (2:ℝ) s.val).sub (hasFDerivAt_id s.val)).smul_const
    x.val).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : DiskSpace (r+1)) s.val))
  have dg := (hasFDerivAt_id (𝕜 := ℝ) s.val).prodMk (hasFDerivAt_const (𝕜 := ℝ) c s.val)
  have dh := (hScene.differentiableAt (by simp)).hasFDerivAt.comp (g := scene R A P e) (f := k)
    s.val dk
  have hh := DFunLike.congr_fun ((dh.congr_of_eventuallyEq eq.symm).unique dg) t
  simpa only [frame,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply,sub_apply,zero_apply,neg_apply,
    ContinuousLinearMap.id_apply,zero_sub] using hh


def band (a : S p × unitInterval) : Directions p r →L[ℝ] SpaceVec R m :=
  (frame R A P e (outer (axis a.1) a.2)).comp
    (rescale a.1 a.2 r).toContinuousLinearEquiv.toContinuousLinearMap

lemma band_start (reg : Regular R A P e D) (bt : Bottom R A e (δ := δ))
    (x : S p) (s : unitInterval) (hs : s.val < δ) (hp : 0 < s.val) (hl : s.val < 1)
    (v : Directions p r) : band R A P e (x,s) v = wallStart R A m (axis x) v := by
  obtain ⟨⟨t,w⟩,rfl⟩ := (wallEquiv (axis (r := r) x)).surjective v
  have rs : rescale x s r (wallEquiv (axis x) (t,w)) =
      ((2-s.val) • sphereD x w.1,w.2) + ((-t) • x.val,0) := by
    change (polarEquiv x (radius_pos s).ne'
      ((polarEquiv x one_ne_zero).symm (polarEquiv x one_ne_zero (t,w.1))),w.2) = _
    rw [LinearEquiv.symm_apply_apply]
    change ((2-s.val) • sphereD x w.1 - t • x.val,w.2) = _
    simp only [Prod.mk_add_mk,neg_smul,sub_eq_add_neg,add_zero]
  change frame R A P e (outer (axis x) s) (rescale x s r _) =
    Start R m (A.a (axis x)) (wallInput R A (axis x) _)
  rw [rs,map_add,band_spatial R A P e D reg bt x s hs hp,
    band_time R A P e D reg bt x s hs hp hl,wallInput,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  change Start R m (A.a (axis x)) (0,attachEquiv A (axis x) w) + (t,0) =
    Start R m (A.a (axis x)) (t,attachEquiv A (axis x) w)
  have ht : Start R m (A.a (axis x)) (t,0) = (t,0) := by
    refine Prod.ext rfl ?_
    change (NormalBundles.join (d := R.rep.b.ambient) (e := m))
      (NormalSpec.derivative R.rep.M R.rep.b.emb (A.a (axis x)) 0,0) = 0
    rw [map_zero]
    exact map_zero _
  rw [← ht,← map_add]
  simp

theorem build (reg : Regular R A P e D) (hδ : 0 < δ) (bt : Bottom R A e (δ := δ))
    (bD : ∀ (x : R.rep.M) (s : unitInterval), s.val < δ →
      (oldPlane R A e D (x,s) : Set _) = range (Start R m x)) :
    Nonempty (CoreFrames R A e D) := by
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hs,hl⟩ := lt_min_iff.mp ht'
  let a : unitInterval := ⟨t,ht.le,hl.le⟩
  let i := fun x : Surgery.D p => inner (x,Surgery.center r)
  have ci : Continuous i := by unfold i inner; fun_prop
  have hi (x) : ‖(i x).val.1‖ < 2 := lt_of_le_of_lt x.property (by norm_num)
  let g := fun b : S p × unitInterval => (b.1,max a b.2)
  have cg : Continuous g := by unfold g; fun_prop
  let j := fun b : S p × unitInterval => outer (axis (r:=r) b.1) (g b).2
  have cj : Continuous j := by unfold j outer axis; fun_prop
  have hj (b) : ‖(j b).val.1‖ < 2 := by
    unfold j
    rw [outer_norm]
    have h : 0 < (g b).2.val := lt_of_lt_of_le ht (show a.val ≤ (g b).2.val from
      (show a ≤ max a b.2 from le_max_left ..))
    linarith
  refine ⟨{ disk := fun x => frame R A P e (i x)
            cDisk := frame_cont R A P e D reg i ci (fun _ => rfl) hi
            iDisk := fun x => (scene_data R A P e D reg (i x) rfl (hi x)).2.1
            rDisk := ?_
            band := fun b => band R A P e (g b)
            cBand := (frame_cont R A P e D reg j cj (fun _ => rfl) hj).clm_comp
              ((rescale_cont (p:=p) r).comp cg)
            iBand := fun b => (scene_data R A P e D reg (j b) rfl (hj b)).2.1.comp
              (rescale b.1 (g b).2 r).injective
            rBand := ?_
            bottom := ?_
            top := ?_ }⟩
  · intro x
    have h := (scene_data R A P e D reg (i x) rfl (hi x)).2.2
    unfold i at h
    rw [leg_inner] at h
    exact h
  · intro b
    have eq : oldPlane R A e D (A.a (axis b.1),b.2) =
        oldPlane R A e D (A.a (axis b.1),(g b).2) := by
      change _ = oldPlane R A e D (_, max a b.2)
      rcases le_total a b.2 with h|h
      · rw [max_eq_right h]
      rw [max_eq_left h]
      exact SetLike.coe_injective ((bD _ b.2 (lt_of_le_of_lt (show b.2.val ≤ a.val from h) hs)).trans
        (bD _ a hs).symm)
    have h := (scene_data R A P e D reg (j b) rfl (hj b)).2.2
    unfold j at h
    rw [leg_outer] at h
    rw [eq]
    exact h.trans ((rescale b.1 (g b).2 r).surjective.range_comp (frame R A P e (j b))).symm
  · intro x v
    change band R A P e (x,max a 0) v = _
    rw [max_eq_left (show (0:unitInterval) ≤ a from bot_le)]
    exact band_start R A P e D reg bt x a hs ht hl v
  · intro x v
    change frame R A P e (outer (axis x) (max a 1)) (rescale x (max a 1) r v) = _
    rw [max_eq_right (show a ≤ (1:unitInterval) from le_top),rescale_one,outer_one]
    rfl

end IndexGeometry.TOP08.SurgeryTraceTangents.Tube

namespace IndexGeometry.TOP08.SurgeryTraceTangents

theorem exists_comparisons : SurgeryTraceTangentsSpec.comparisons := by
  apply comparisons_of_core
  intro X n p r Y z R A G P m W e D reg δ hδ bt bD
  exact Tube.build R A P e D reg hδ bt bD

end IndexGeometry.TOP08.SurgeryTraceTangents
