import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBirthPolynomial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds.ModelData MorseData Set Filter Topology Module
open scoped ContDiff
variable {k l : ℕ}

private def normal (a : ℝ) (z : Space k l) := base z - a*z.2.2

private theorem smoothNormal (a : ℝ) :
    ContDiff ℝ ∞ (normal (k:=k) (l:=l) a) := by
  unfold normal base quadraticModel squareSum
  fun_prop

private theorem line (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t*b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

private def dot {n : ℕ} (x v : Euclidean n) := ∑ i, x i * v i

private theorem dSq {n : ℕ} (x v : Euclidean n) :
    HasDerivAt (fun t : ℝ => squareSum (x + t • v)) (2 * dot x v) 0 := by
  unfold squareSum dot
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun i t => (x i + t*v i)^2)
  intro i _
  simpa [mul_assoc] using! (line (x i) (v i)).pow 2

private theorem dDot {n : ℕ} (x v w : Euclidean n) :
    HasDerivAt (fun t : ℝ => dot (x + t • v) w) (dot v w) 0 := by
  exact HasDerivAt.fun_sum (A := fun i t => (x i + t*v i)*w i)
    (fun i _ => (line (x i) (v i)).mul_const (w i))

private theorem first (a : ℝ) (z v : Space k l) :
    fderiv ℝ (normal a) z v =
      -(2 * dot z.1 v.1) + 2 * dot z.2.1 v.2.1 + (z.2.2^2-a)*v.2.2 := by
  have h := (((smoothNormal a).differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt v
  unfold HasLineDerivAt at h
  have u := line z.2.2 v.2.2
  have e := h.unique ((((dSq z.1 v.1).neg.add (dSq z.2.1 v.2.1)).add
    ((u.pow 3).div_const 3)).sub (u.const_mul a))
  rw [e]
  ring

private theorem second (a : ℝ) (z v w : Space k l) :
    fderiv ℝ (fderiv ℝ (normal a)) z v w =
      -(2 * dot v.1 w.1) + 2 * dot v.2.1 w.2.1 + 2*z.2.2*v.2.2*w.2.2 := by
  have h := ((((smoothNormal a).fderiv_right (m := 1) (by simp)).differentiable
    one_ne_zero) z).hasFDerivAt.hasLineDerivAt v
  unfold HasLineDerivAt at h
  have hw := h.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simp only [first, map_zero, add_zero] at hw
  have e := hw.unique ((((dDot z.1 v.1 w.1).const_mul 2).neg.add
    ((dDot z.2.1 v.2.1 w.2.1).const_mul 2)).add
    ((((line z.2.2 v.2.2).pow 2).sub_const a).mul_const w.2.2))
  rw [e]
  ring

private theorem dnn {n : ℕ} (x : Euclidean n) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dz {n : ℕ} {x : Euclidean n} (h : dot x x ≤ 0) : x = 0 := by
  funext i
  have hi : x i * x i ≤ dot x x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (hi.trans h) (mul_self_nonneg _))

@[simp] private theorem dot_zero {n : ℕ} (x : Euclidean n) : dot x 0 = 0 := by simp [dot]
@[simp] private theorem zero_dot {n : ℕ} (x : Euclidean n) : dot 0 x = 0 := by simp [dot]

private theorem crit (a : ℝ) (z : Space k l) :
    fderiv ℝ (normal a) z = 0 ↔ z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2^2 = a := by
  constructor
  · intro h
    have e (v : Space k l) := first a z v
    simp only [h, zero_apply] at e
    have ex := e (z.1,0,0)
    have ey := e (0,z.2.1,0)
    have eu := e (0,0,1)
    simp at ex ey eu
    exact ⟨dz (by linarith), dz (by linarith), by linarith⟩
  · rintro ⟨x,y,u⟩
    apply ContinuousLinearMap.ext
    intro v
    simp [first,x,y,u]

private theorem nonsing (a : ℝ) (z : Space k l) (hu : z.2.2 ≠ 0)
    (v : Space k l) (h : ∀ w, fderiv ℝ (fderiv ℝ (normal a)) z v w = 0) : v = 0 := by
  have x := h (v.1,0,0)
  have y := h (0,v.2.1,0)
  have u := h (0,0,1)
  simp [second,hu] at x y u
  exact Prod.ext (dz (by linarith)) (Prod.ext (dz (by linarith)) u)

private theorem greatest {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : Space k l → ℝ) (p : Space k l →ₗ[ℝ] E) (i : E →ₗ[ℝ] Space k l)
    (hi : Function.Injective i) (hn : ∀ v, i v ≠ 0 → Q (i v) < 0)
    (hp : ∀ v, p v = 0 → 0 ≤ Q v) :
    IsGreatest {d : ℕ | ∃ V : Submodule ℝ (Space k l), finrank ℝ V = d ∧
      ∀ v ∈ V, v ≠ 0 → Q v < 0} (finrank ℝ E) := by
  constructor
  · refine ⟨i.range, LinearMap.finrank_range_of_inj hi, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact hn v
  · rintro _ ⟨V,rfl,h⟩
    apply LinearMap.finrank_le_finrank_of_injective (f := p.comp V.subtype)
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    apply Subtype.ext
    exact by_contra fun ne => (hp v hv).not_gt (h v v.property ne)

private theorem positive (a : ℝ) (z : Space k l) (hu : 0 < z.2.2) :
    RegularHessian (normal a) z k := by
  refine ⟨nonsing a z hu.ne', ?_⟩
  let p := LinearMap.fst ℝ (Euclidean k) (Euclidean l × ℝ)
  let i := LinearMap.inl ℝ (Euclidean k) (Euclidean l × ℝ)
  have hd : finrank ℝ (Euclidean k) = k := by simp [Euclidean]
  conv_rhs => rw [← hd]
  apply greatest _ p i
  · exact fun _ _ e => congrArg Prod.fst e
  · intro v hv
    change (v, (0 : Euclidean l), (0 : ℝ)) ≠ (0 : Space k l) at hv
    have h : 0 < dot v v := lt_of_not_ge fun e => hv (by rw [dz e]; rfl)
    simp [i,second]
    linarith
  · intro v hv
    change v.1 = 0 at hv
    simp only [second,hv,dot_zero]
    nlinarith [dnn v.2.1, mul_nonneg hu.le (sq_nonneg v.2.2)]

private theorem negative (a : ℝ) (z : Space k l) (hu : z.2.2 < 0) :
    RegularHessian (normal a) z (k+1) := by
  refine ⟨nonsing a z hu.ne, ?_⟩
  let p : Space k l →ₗ[ℝ] Euclidean k × ℝ :=
    { toFun := fun v => (v.1,v.2.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let i : Euclidean k × ℝ →ₗ[ℝ] Space k l :=
    { toFun := fun v => (v.1,0,v.2)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hd : finrank ℝ (Euclidean k × ℝ) = k+1 := by simp [finrank_prod,Euclidean]
  rw [← hd]
  apply greatest _ p i
  · exact fun _ _ e => congrArg p e
  · intro v hv
    simp only [second,i,LinearMap.coe_mk,AddHom.coe_mk,dot_zero,mul_zero,add_zero]
    by_cases e : v.2 = 0
    · have h : 0 < dot v.1 v.1 := lt_of_not_ge fun d => hv (by
        change (v.1, (0 : Euclidean l), v.2) = (0 : Space k l)
        rw [dz d,e]; rfl)
      rw [e]
      linarith
    · nlinarith [dnn v.1, mul_neg_of_neg_of_pos hu (sq_pos_of_ne_zero e)]
  · intro v hv
    have x : v.1 = 0 := congrArg Prod.fst hv
    have u : v.2.2 = 0 := congrArg Prod.snd hv
    simp [second,x,u,dnn]

private theorem cutoff : ∃ (χ : Space k l → ℝ) (r : ℝ),
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
    0 < r ∧ ∀ z, ‖z‖ < r → χ z = 1 := by
  let e := toEuclidean (E := Space k l)
  let c : ContDiffBump (e 0) := ⟨1,2,by norm_num,by norm_num⟩
  have h := c.eventuallyEq_one.comp_tendsto (e.continuous.tendsto 0)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨c ∘ e,r,c.contDiff.comp e.contDiff,c.hasCompactSupport.comp_homeomorph
    e.toHomeomorph, fun _ => ⟨c.nonneg,c.le_one⟩,hr,?_⟩
  intro z hz
  exact hs (show z ∈ Metric.ball (0 : Space k l) r by simpa using hz)

variable {χ : Space k l → ℝ} {r ε s : ℝ}

private theorem bound (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z ∈ tsupport χ,
      ‖perturb χ s z‖ + ‖fderiv ℝ (perturb χ s) z‖ ≤ C := by
  have hp : ContDiff ℝ ∞ (Function.uncurry (perturb χ)) := by
    unfold Function.uncurry perturb
    fun_prop
  have hq : ContDiff ℝ 0 (fun p : ℝ × Space k l => fderiv ℝ (perturb χ p.1) p.2) := by
    apply ContDiff.fderiv (m := ∞) _ contDiff_snd (by simp)
    unfold Function.uncurry perturb
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (show IsCompact (tsupport χ) from hk)).exists_bound_of_continuousOn
      (hp.continuous.norm.add hq.continuous.norm).continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs z hz => ?_⟩
  exact (Real.le_norm_self _).trans ((hC (s,z) ⟨hs,hz⟩).trans (le_max_right _ _))

private theorem smoothBase : ContDiff ℝ ∞ (base (k:=k) (l:=l)) := by
  unfold base quadraticModel squareSum
  fun_prop

private theorem lower (hk : HasCompactSupport χ) (hr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ tsupport χ, r ≤ ‖z‖ → m ≤ ‖fderiv ℝ base z‖ := by
  have hK := (show IsCompact (tsupport χ) from hk).inter_right
    (show IsClosed {z : Space k l | r ≤ ‖z‖} from isClosed_le continuous_const continuous_norm)
  have hb : (base (k:=k) (l:=l)) = normal 0 := by ext; simp [normal]
  obtain ⟨m,hm,h⟩ := hK.exists_forall_le'
    (smoothBase.continuous_fderiv (by simp)).norm.continuousOn (a := 0) (by
      intro z hz
      rw [norm_pos_iff,hb]
      intro he
      obtain ⟨x,y,u⟩ := (crit 0 z).mp he
      have e : z = 0 := Prod.ext x (Prod.ext y (by simpa using u))
      have hle : r ≤ ‖z‖ := hz.2
      simp [e,hr.not_ge] at hle)
  exact ⟨m,hm,fun z hz hzr => h z ⟨hz,hzr⟩⟩

private theorem transition (hc : ContDiff ℝ ∞ χ) (he : 0 < ε)
    {m C : ℝ} (hsmall : ε*C < m) (z : Space k l)
    (hm : m ≤ ‖fderiv ℝ base z‖)
    (hC : ‖perturb χ s z‖ + ‖fderiv ℝ (perturb χ s) z‖ ≤ C) :
    fderiv ℝ (family χ ε s) z ≠ 0 := by
  have hp : ContDiff ℝ ∞ (perturb χ s) := by unfold perturb; fun_prop
  have h := ((smoothBase.differentiable (by simp) z).hasFDerivAt.add
    ((hp.differentiable (by simp) z).hasFDerivAt.const_smul ε)).fderiv
  intro hz
  rw [show fderiv ℝ (family χ ε s) z = _ from h, add_eq_zero_iff_eq_neg] at hz
  rw [hz,norm_neg,norm_smul,Real.norm_of_nonneg he.le] at hm
  exact hsmall.not_ge (hm.trans (mul_le_mul_of_nonneg_left
    (by linarith [norm_nonneg (perturb χ s z)]) he.le))

private theorem inside (hχ : ∀ z, ‖z‖ < r → χ z = 1) {z : Space k l} (hz : ‖z‖ < r) :
    family χ ε s =ᶠ[𝓝 z] normal (ε*s) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  rw [family, perturb, hχ w hw, normal]
  ring

private theorem outside {z : Space k l} (hz : z ∉ tsupport χ) (he : 0 < ε) :
    fderiv ℝ (family χ ε s) z ≠ 0 := by
  have h : family χ ε s =ᶠ[𝓝 z] normal (-ε) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    change χ w = 0 at hw
    rw [family,perturb,hw,normal]
    ring
  rw [h.fderiv_eq]
  intro e
  have u := ((crit _ z).mp e).2.2
  nlinarith [sq_nonneg z.2.2]

private theorem roots (he : 0 < ε) (z : Space k l) :
    fderiv ℝ (normal (ε*s)) z = 0 ↔
      0 ≤ s ∧ (z = axis (-Real.sqrt (ε*s)) ∨ z = axis (Real.sqrt (ε*s))) := by
  rw [crit]
  constructor
  · rintro ⟨x,y,u⟩
    have ha : 0 ≤ ε*s := u ▸ sq_nonneg z.2.2
    refine ⟨nonneg_of_mul_nonneg_right ha he, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (u.trans (Real.sq_sqrt ha).symm) with e|e
    · exact Or.inr (Prod.ext x (Prod.ext y e))
    · exact Or.inl (Prod.ext x (Prod.ext y e))
  · rintro ⟨hs,rfl|rfl⟩ <;> simp [axis,Real.sq_sqrt (mul_nonneg he.le hs)]

private theorem axisNorm (u : ℝ) : ‖axis (k:=k) (l:=l) u‖ = |u| := by
  simp [axis,Prod.norm_def]

private theorem supportFamily (χ : Space k l → ℝ) (ε s : ℝ) :
    tsupport (family χ ε s - family χ ε (-1)) ⊆ tsupport χ := by
  apply closure_mono
  intro z
  simp only [Function.mem_support,Pi.sub_apply]
  contrapose!
  intro hz
  simp [family,perturb,hz]

private theorem transfer {z : Space k l} {f g : Space k l → ℝ} {i : ℕ}
    (h : f =ᶠ[𝓝 z] g) (hg : RegularHessian g z i) : RegularHessian f z i := by
  unfold RegularHessian
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hg

theorem birth : birthType := by
  intro n k _ _
  obtain ⟨χ,r,hc,hk,hv,hr,hχ⟩ := cutoff (k:=k) (l:=n-k-1)
  obtain ⟨C,hC,hb⟩ := bound hc hk
  obtain ⟨m,hm,hl⟩ := lower hk hr
  refine ⟨χ,r,min (r^2) (m/C),C,hc,hk,hv,hr,by positivity,hC,hχ,
    fun s hs z hz _ => hb s hs z hz,?_⟩
  intro ε hε s hs
  have he := hε.1
  obtain ⟨her,hem⟩ := lt_min_iff.mp hε.2
  have ht : Real.sqrt (ε*s) < r :=
    (Real.sqrt_lt' hr).mpr ((mul_le_of_le_one_right he.le hs.2).trans_lt her)
  have hp : ‖axis (k:=k) (l:=n-k-1) (Real.sqrt (ε*s))‖ < r := by
    rwa [axisNorm,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn : ‖axis (k:=k) (l:=n-k-1) (-Real.sqrt (ε*s))‖ < r := by
    rwa [axisNorm,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨?_,supportFamily χ ε s,?_,ht,?_,?_⟩
  · have hb' := smoothBase (k:=k) (l:=n-k-1)
    unfold family perturb
    fun_prop
  · intro z
    by_cases hz : ‖z‖ < r
    · rw [(inside (ε:=ε) (s:=s) hχ hz).fderiv_eq]
      exact roots he z
    constructor
    · intro h
      by_cases hz' : z ∈ tsupport χ
      · exact (transition hc he ((lt_div_iff₀ hC).mp hem) z
          (hl z hz' (le_of_not_gt hz)) (hb s hs z hz') h).elim
      · exact (outside hz' he h).elim
    · rintro ⟨_,rfl|rfl⟩
      · exact (hz hn).elim
      · exact (hz hp).elim
  · rintro rfl
    have h := inside (ε:=ε) (s:=0) hχ (z:=0) (by simpa using hr)
    exact h.trans (Eventually.of_forall fun z => by simp [normal])
  · intro hs'
    have hpos := Real.sqrt_pos.2 (mul_pos he hs')
    exact ⟨transfer (inside hχ hn) (negative _ _ (neg_lt_zero.mpr hpos)),
      transfer (inside hχ hp) (positive _ _ hpos)⟩

end JointTopology.Birth
