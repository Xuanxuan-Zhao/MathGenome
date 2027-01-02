import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingAngles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

noncomputable section
open scoped ContDiff Topology Real
open JointTopology.HandleData Set Filter
namespace IndexGeometry.TOP08.Angles
open Surgery

private def z (u : Plane) : ℂ := ⟨u.1,u.2⟩
-- Center the widest angle interval inside the principal branch (-π, π).
private def c : ℝ := 3 * π / 4
private def rot (u : Plane) := z u * Complex.exp (-(c : ℂ) * Complex.I)
private def turn (k : ℝ) (u : Plane) := ray ‖z u‖ (k * ((rot u).arg + c))

private lemma smoothZ : ContDiff ℝ ∞ z := by
  exact Complex.equivRealProdCLM.symm.contDiff

private lemma smoothRot : ContDiff ℝ ∞ rot :=
  smoothZ.mul contDiff_const

private lemma zray (r t : ℝ) : z (ray r t) =
    r * Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [z, ray, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma angle {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 (3 * π / 2)) :
    (rot (ray r t)).arg = t - c ∧ rot (ray r t) ∈ Complex.slitPlane := by
  have hb : -π < t - c ∧ t - c < π := by
    unfold c
    constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
  have he : rot (ray r t) = r * Complex.exp ((↑(t - c) : ℂ) * Complex.I) := by
    rw [rot, zray, mul_assoc, ← Complex.exp_add, Complex.ofReal_sub, sub_mul, neg_mul, sub_eq_add_neg]
  rw [he]
  have ha : (r * Complex.exp ((↑(t - c) : ℂ) * Complex.I)).arg = t - c := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hb.1,hb.2.le⟩
  exact ⟨ha, Complex.mem_slitPlane_iff_arg.mpr ⟨ha.trans_ne hb.2.ne,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)⟩⟩

private lemma turn_ray (k : ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 (3 * π / 2)) :
    turn k (ray r t) = ray r (k * t) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [turn, zray, Complex.ofReal_zero, zero_mul, norm_zero]
    simp [ray]
  rw [turn, (angle h ht).1, sub_add_cancel, zray, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private def patch := rot ⁻¹' Complex.slitPlane
private lemma patch_open : IsOpen patch :=
  Complex.isOpen_slitPlane.preimage smoothRot.continuous

private lemma turn_smooth (k : ℝ) {u : Plane} (hu : u ∈ patch) :
    ContDiffAt ℝ ∞ (turn k) u := by
  have hn : z u ≠ 0 := fun h => Complex.slitPlane_ne_zero hu (by rw [rot,h,zero_mul])
  have hl : ContDiffAt ℝ ∞ (fun v => Complex.log (rot v)) u :=
    ((Complex.contDiffAt_log hu).restrict_scalars ℝ).comp u smoothRot.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun v => (rot v).arg) u :=
    by simp_rw [← Complex.log_im]; exact Complex.imCLM.contDiff.contDiffAt.comp u hl
  have hr := smoothZ.contDiffAt.norm ℂ hn
  unfold turn ray
  fun_prop

-- At the vertex only the radius matters, even when the angle has no limit.
private lemma turn_zero (k : ℝ) : ContinuousAt (turn k) 0 := by
  have hz : z 0 = 0 := rfl
  have he : turn k 0 = 0 := by simp [turn, hz, ray]
  rw [ContinuousAt, he]
  have ht : Tendsto (fun v => z (turn k v)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [turn,zray,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hz ▸ smoothZ.continuous.continuousAt :
      Tendsto z (𝓝 0) (𝓝 0))
  exact (Complex.equivRealProdCLM.continuous.tendsto 0).comp ht

private def Polar (S : Set Plane) (b : ℝ) : Prop :=
  ∀ u, u ∈ S ↔ ∃ r t : ℝ, 0 ≤ r ∧ t ∈ Icc 0 b ∧ u = ray r t

private lemma reprZ (u : Plane) : u = ray ‖z u‖ (z u).arg := by
  rw [ray, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rfl

private lemma upperPolar : Polar {u | 0 ≤ u.2} π := by
  intro u
  constructor
  · intro h
    exact ⟨‖z u‖,(z u).arg,norm_nonneg _,⟨Complex.arg_nonneg_iff.mpr h, Complex.arg_le_pi _⟩,reprZ u⟩
  · rintro ⟨r,t,hr,ht,rfl⟩
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private lemma quarterPolar : Polar {u | 0 ≤ u.1 ∧ 0 ≤ u.2} (1/2 * π) := by
  intro u
  constructor
  · rintro ⟨hx,hy⟩
    rw [one_div, inv_mul_eq_div]
    exact ⟨_,_,norm_nonneg _,⟨Complex.arg_nonneg_iff.mpr hy,
      Complex.arg_le_pi_div_two_iff.mpr (.inl hx)⟩,reprZ u⟩
  · rintro ⟨r,t,hr,⟨hl,hu⟩,rfl⟩
    exact ⟨mul_nonneg hr (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith)),
      mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos]))⟩

private lemma widePolar : Polar {u | 0 ≤ u.2 ∨ u.1 ≤ 0} (3/2 * π) := by
  intro u
  constructor
  · intro h
    by_cases hy : 0 ≤ u.2
    · obtain ⟨r,t,hr,⟨hl,hu⟩,e⟩ := (upperPolar u).mp hy
      exact ⟨r,t,hr,⟨hl,by linarith [Real.pi_pos]⟩,e⟩
    have hx : u.1 ≤ 0 := Or.resolve_left h hy
    obtain ⟨r,t,hr,⟨hl,hu⟩,e⟩ := (quarterPolar (-u)).mp
      ⟨neg_nonneg.mpr hx, neg_nonneg.mpr (le_of_not_ge hy)⟩
    refine ⟨r,t + π,hr,⟨by linarith [Real.pi_pos], by linarith⟩,?_⟩
    rw [← neg_neg u,e]
    simp [ray,Real.sin_add_pi,Real.cos_add_pi]
  · rintro ⟨r,t,hr,⟨hl,hu⟩,rfl⟩
    rcases le_total t π with h|h
    · exact Or.inl (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hl h))
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hr
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)))

private lemma in_patch {S : Set Plane} {b : ℝ} (hs : Polar S b) (hb : b ≤ 3 * π / 2)
    (x : S) (hx : x.val ≠ 0) : x.val ∈ patch := by
  obtain ⟨r,t,hr,ht,e⟩ := (hs _).mp x.property
  have hp : 0 < r := hr.lt_of_ne (by
    intro h
    apply hx
    rw [e, ← h]
    simp [ray])
  rw [e]
  exact (angle hp ⟨ht.1,ht.2.trans hb⟩).2

private lemma regular {S T : Set Plane} {b : ℝ} (hs : Polar S b) (hb : b ≤ 3 * π / 2)
    (k : ℝ) (f : S → T) (hf : ∀ x, (f x).val = turn k x.val) :
    Continuous f ∧ ExtendsSmoothly f := by
  constructor
  · have hc : Continuous (fun x : S => turn k x.val) := by
      rw [continuous_iff_continuousAt]
      intro x
      have ht : ContinuousAt (turn k) x.val := by
        by_cases hx : x.val = 0
        · rw [hx]
          exact turn_zero k
        exact (turn_smooth k (in_patch hs hb x hx)).continuousAt
      exact ht.comp continuous_subtype_val.continuousAt
    have he : f = fun x => (⟨turn k x.val, by rw [← hf]; exact (f x).property⟩ : T) :=
      funext fun x => Subtype.ext (hf x)
    rw [he]
    exact hc.subtype_mk _
  · intro x hx
    exact ⟨patch,turn k,patch_open,in_patch hs hb x hx,
      fun _ h => (turn_smooth k h).contDiffWithinAt, Eventually.of_forall fun y => (hf y).symm⟩

private lemma rescale {T : Set Plane} {k : ℝ} (hs : Polar T (k * π))
    (hk : 0 < k) (hb : k * π ≤ 3 * π / 2) : Rescales T k := by
  have hp : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have fw {t : ℝ} (h : t ∈ Icc 0 π) : k * t ∈ Icc 0 (k * π) :=
    ⟨mul_nonneg hk.le h.1, mul_le_mul_of_nonneg_left h.2 hk.le⟩
  have bw {t : ℝ} (h : t ∈ Icc 0 (k * π)) : k⁻¹ * t ∈ Icc 0 π :=
    ⟨mul_nonneg (inv_nonneg.mpr hk.le) h.1, (inv_mul_le_iff₀ hk).mpr h.2⟩
  have up {t : ℝ} (h : t ∈ Icc 0 π) : t ∈ Icc 0 (3 * π / 2) := ⟨h.1,h.2.trans hp⟩
  have down {t : ℝ} (h : t ∈ Icc 0 (k * π)) : t ∈ Icc 0 (3 * π / 2) :=
    ⟨h.1,h.2.trans hb⟩
  let f : Upper → T := fun x => ⟨turn k x.val, by
    obtain ⟨r,t,hr,ht,e⟩ := (upperPolar _).mp x.property
    rw [e,turn_ray k hr (up ht)]
    exact (hs _).mpr ⟨r,_,hr,fw ht,rfl⟩⟩
  let g : T → Upper := fun x => ⟨turn k⁻¹ x.val, by
    obtain ⟨r,t,hr,ht,e⟩ := (hs _).mp x.property
    rw [e,turn_ray _ hr (down ht)]
    exact (upperPolar _).mpr ⟨r,_,hr,bw ht,rfl⟩⟩
  obtain ⟨cf,sf⟩ := regular upperPolar hp k f (fun _ => rfl)
  obtain ⟨cg,sg⟩ := regular hs hb k⁻¹ g (fun _ => rfl)
  have l : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    change turn k⁻¹ (turn k x.val) = x.val
    obtain ⟨r,t,hr,ht,e⟩ := (upperPolar _).mp x.property
    rw [e,turn_ray k hr (up ht),turn_ray _ hr (down (fw ht)),inv_mul_cancel_left₀ hk.ne']
  have j : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    change turn k (turn k⁻¹ x.val) = x.val
    obtain ⟨r,t,hr,ht,e⟩ := (hs _).mp x.property
    rw [e,turn_ray _ hr (down ht),turn_ray _ hr (up (bw ht)),mul_inv_cancel_left₀ hk.ne']
  refine ⟨⟨⟨f,g,l,j⟩,cf,cg⟩,?_,sf,sg⟩
  intro r t hr ht x e
  change turn k x.val = _
  rw [e,turn_ray k hr (up ht)]

theorem sectorEquiv : sectorEquivType :=
  ⟨fun x => (upperPolar _).mp x.property,
    rescale quarterPolar (by norm_num) (by linarith [Real.pi_pos]),
    rescale widePolar (by norm_num) (by linarith)⟩

end IndexGeometry.TOP08.Angles
