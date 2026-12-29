import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussSlit

noncomputable section
open Complex Set Metric Topology Filter
namespace JointExpansions.AN14
namespace Slit
abbrev P := GaussParam
abbrev E := ℂ × ℂ
abbrev J := unitInterval
def ray (z : ℂ) (t : J) := (t.val : ℂ) * z

def R (p : P) := regularizedGaussSeries p.1 p.2.1 p.2.2

/-- A chain of analytic germs along the ray up to time u, starting with the disk series. -/
def Track (p : P) (z : ℂ) (u : J) (F : ℂ → ℂ) : Prop :=
  ∃ Y : J → ℂ → ℂ, Y 0 =ᶠ[𝓝 0] R p ∧ Y u =ᶠ[𝓝 (ray z u)] F ∧
    ∀ t ≤ u, AnalyticAt ℂ (Y t) (ray z t) ∧
      ∀ᶠ s in 𝓝 t, s ≤ u → Y s =ᶠ[𝓝 (ray z s)] Y t

@[simp] lemma ray_zero (z : ℂ) : ray z 0 = 0 := by simp [ray]
@[simp] lemma ray_one (z : ℂ) : ray z 1 = z := by simp [ray]
lemma cr (z : ℂ) : Continuous (ray z) := by unfold ray; fun_prop

variable {p : P} {z : ℂ} {u v : J} {F G : ℂ → ℂ}

lemma stable {x : ℂ} (hf : AnalyticAt ℂ F x) (hg : AnalyticAt ℂ G x) :
    ∀ᶠ y in 𝓝 x, (F =ᶠ[𝓝 x] G ↔ F =ᶠ[𝓝 y] G) := by
  by_cases h : F =ᶠ[𝓝 x] G
  · exact (eventually_eventually_nhds.mpr h).mono fun _ e => iff_of_true h e
  have hn := (hf.eventually_eq_or_eventually_ne hg).resolve_left h
  rw [eventually_nhdsWithin_iff] at hn
  filter_upwards [hn] with y hy
  refine iff_of_false h fun e => ?_
  by_cases he : y = x
  · subst y; exact h e
  exact hy he e.eq_of_nhds

lemma Track.unique (h : Track p z u F) (k : Track p z u G) :
    F =ᶠ[𝓝 (ray z u)] G := by
  obtain ⟨Y,a,b,c⟩ := h
  obtain ⟨Z,d,e,f⟩ := k
  let Q := fun t => Y t =ᶠ[𝓝 (ray z t)] Z t
  have loc : ∀ x ∈ Iic u, ∀ᶠ y in 𝓝[Iic u] x, Q x ↔ Q y := by
    intro x hx
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(c x hx).2,(f x hx).2, ((cr z).tendsto x).eventually
      (stable (c x hx).1 (f x hx).1)] with y hy hz he m
    exact he.trans ⟨fun l => (hy m).trans (l.trans (hz m).symm),
      fun l => (hy m).symm.trans (l.trans (hz m))⟩
  have h0 : Q 0 := by simpa [Q] using a.trans d.symm
  have hu : Q u := (isPreconnected_Iic.induction₂ (fun x y => Q x ↔ Q y) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show (0:J) ∈ Iic u from mem_Iic.mpr (show (0:J) ≤ u from bot_le)) (mem_Iic.mpr le_rfl)).mp h0
  exact b.symm.trans (hu.trans e)

lemma Track.extend (h : Track p z u F) (huv : u ≤ v)
    (matchG : F =ᶠ[𝓝 (ray z u)] G)
    (an : ∀ t ∈ Icc u v, AnalyticAt ℂ G (ray z t)) : Track p z v G := by
  obtain ⟨Y,a,b,c⟩ := h
  have e := b.trans matchG
  refine ⟨fun t => if t ≤ u then Y t else G, by simpa using a, ?_, ?_⟩
  · dsimp only
    split_ifs with l
    · obtain rfl := le_antisymm huv l
      exact e
    exact EventuallyEq.rfl
  intro t ht
  dsimp only
  rcases lt_trichotomy t u with l|rfl|l
  · rw [ite_eq_left l.le]
    refine ⟨(c t l.le).1,?_⟩
    filter_upwards [(c t l.le).2,gt_mem_nhds l] with s hs m _
    rw [ite_eq_left (le_of_lt m)]
    exact hs (le_of_lt m)
  · rw [ite_eq_left le_rfl]
    refine ⟨(c t le_rfl).1,?_⟩
    filter_upwards [(c t le_rfl).2, ((cr z).tendsto t).eventually
      (eventually_eventually_nhds.mpr e)] with s hs m _
    split_ifs with l
    · exact hs l
    exact EventuallyEq.symm m
  · rw [ite_eq_right l.not_ge]
    refine ⟨an t ⟨l.le,ht⟩,?_⟩
    filter_upwards [lt_mem_nhds l] with s hs _
    rw [ite_eq_right (not_le.mpr hs)]

lemma onDisk (a b c : ℂ) (n : ℕ) :
    iteratedDeriv n (regularizedGaussSeries a b c) 0 =
    (n.factorial : ℂ) * regGaussCoeff a b c n := by
  have h := (regularizedGaussHGFunSeries a b c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (radius_regularizedGaussHGFunSeries_ge_one a b c))
  change iteratedDeriv n (regularizedGaussHGFunSeries a b c).sum 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← h.factorial_smul, nsmul_eq_mul]
  congr 1
  exact coeff_regularizedGaussHGFunSeries

lemma anR (p : P) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : AnalyticAt ℂ (R p) w :=
  (regGauss_disk _ _ _ w (by simpa using hw)).2.1

def shift (p : P) : P := (p.1+1,p.2.1+1,p.2.2+1)

lemma derR (p : P) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    deriv (R p) w = p.1 * p.2.1 * R (shift p) w := by
  have h : DifferentiableOn ℂ (deriv (R p)) (ball 0 1) :=
    fun _ m => (anR p m).deriv.differentiableAt.differentiableWithinAt
  have k : DifferentiableOn ℂ (fun z => p.1 * p.2.1 * R (shift p) z) (ball 0 1) :=
    fun _ m => ((anR (shift p) m).differentiableAt.const_mul _).differentiableWithinAt
  rw [← taylorSeries_eq_on_ball h hw, ← taylorSeries_eq_on_ball k hw]
  apply tsum_congr
  intro n
  rw [← iteratedDeriv_succ',iteratedDeriv_const_mul _
    ((anR (shift p) (mem_ball_self zero_lt_one)).contDiffAt)]
  unfold R shift
  rw [onDisk,onDisk]
  simp only [regGaussCoeff,rising,ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one,
    Nat.cast_succ, add_comm (n:ℂ) 1, ← add_assoc, div_eq_mul_inv]
  have hn (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [mul_inv_rev]
  field_simp [hn]

def A (x : P × ℂ) : E →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : E →L[ℂ] ℂ) +
  (x.1.1*x.1.2.1 / (x.2*(1-x.2))) •
    ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
  (((x.1.1+x.1.2.1+1)*x.2-x.1.2.2) / (x.2*(1-x.2))) •
    ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ))

def O : Set ℂ := {w | w ≠ 0 ∧ w ≠ 1}

lemma den {w : ℂ} (m : w ∈ O) : w*(1-w) ≠ 0 :=
  mul_ne_zero m.1 (sub_ne_zero.mpr (Ne.symm m.2))

lemma diffA : DifferentiableOn ℂ A (univ ×ˢ O) := by
  intro x hx
  have d := den hx.2
  apply DifferentiableAt.differentiableWithinAt
  unfold A
  fun_prop (disch := assumption)

def B (x : P × ℂ) : E := (R x.1 x.2,deriv (R x.1) x.2)

lemma diffR (p : P) {w : ℂ} (m : w ∈ ball (0:ℂ) 1) :
    DifferentiableAt ℂ (fun x : P × ℂ => R x.1 x.2) (p,w) := by
  have d := regGauss_holomorphic (p.1,p.2.1,p.2.2,w) (by simpa using m)
  exact d.comp (p,w)
    (show DifferentiableAt ℂ (fun x : P × ℂ => (x.1.1,x.1.2.1,x.1.2.2,x.2)) (p,w) by fun_prop)

lemma diffB : DifferentiableOn ℂ B (univ ×ˢ ball 0 1) := by
  rintro ⟨p,w⟩ ⟨_,m⟩
  apply DifferentiableAt.differentiableWithinAt
  apply (diffR p m).prodMk
  have d := (diffR (shift p) m).comp (p,w)
    (show DifferentiableAt ℂ (fun x : P × ℂ => (shift x.1,x.2)) (p,w) by unfold shift; fun_prop)
  apply ((show DifferentiableAt ℂ (fun x : P × ℂ => x.1.1*x.1.2.1) (p,w) by fun_prop).mul d).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds m)] with x hx
  exact derR x.1 hx

lemma odeB (p : P) {w : ℂ} (m : w ∈ ball (0:ℂ) 1) (o : w ∈ O) :
    HasDerivAt (fun z => B (p,z)) (A (p,w) (B (p,w))) w := by
  have h := (regGauss_disk p.1 p.2.1 p.2.2 w (by simpa using m)).2.2
  change w*(1-w)*deriv (deriv (R p)) w + _ * deriv (R p) w - _ * R p w = 0 at h
  have eq : A (p,w) (B (p,w)) = (deriv (R p) w,deriv (deriv (R p)) w) := by
    ext <;> simp [A,B]
    have d := den o
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff d]
    linear_combination -h
  rw [eq]
  exact (anR p m).differentiableAt.hasDerivAt.prodMk (anR p m).deriv.differentiableAt.hasDerivAt

/-- One joint solution chart represents the endpoint germs for all parameters and all nearby rays.
The system is required only at ordinary points, so the initial chart can contain zero. -/
def Reach (z : ℂ) (u : J) : Prop :=
  ∃ (U : Set ℂ) (Y : P × ℂ → E), IsOpen U ∧ ray z u ∈ U ∧
    DifferentiableOn ℂ Y (univ ×ˢ U) ∧
    (∀ p : P, ∀ w ∈ U, w ∈ O → HasDerivAt (fun q => Y (p,q)) (A (p,w) (Y (p,w))) w) ∧
    ∀ᶠ w in 𝓝 z, ∀ p : P, Track p w u (fun q => (Y (p,q)).1)

lemma cr' (u : J) : Continuous fun w => ray w u := by unfold ray; fun_prop

lemma diskTrack (m : ray z u ∈ ball (0:ℂ) 1) (p : P) : Track p z u (R p) := by
  refine ⟨fun _ => R p,EventuallyEq.rfl,EventuallyEq.rfl,fun t ht =>
    ⟨anR p ?_,Eventually.of_forall fun _ _ => EventuallyEq.rfl⟩⟩
  simp only [mem_ball,dist_zero_right,ray,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg t.property.1,abs_of_nonneg u.property.1] at m ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (norm_nonneg z)) m

lemma start (m : ray z u ∈ ball (0:ℂ) 1) : Reach z u := by
  refine ⟨_,B,isOpen_ball,m,diffB,fun p _ => odeB p,?_⟩
  filter_upwards [((cr' u).tendsto z).eventually (isOpen_ball.eventually_mem m)] with w hw p
  exact diskTrack hw p

/-- Extend the chart across an ordinary disk. The tube lemma keeps the entire subsegment
in this disk when the final endpoint varies. -/
lemma advance (h : Reach z u) (l : u ≤ v) {c : ℂ} {r : ℝ} (sub : ball c r ⊆ O)
    (cov : ∀ t ∈ Icc u v, ray z t ∈ ball c r) : Reach z v := by
  obtain ⟨U,Y,op,m,dY,oY,tr⟩ := h
  have a := cov u (left_mem_Icc.mpr l)
  have db : DifferentiableOn ℂ (fun p : P => Y (p,ray z u)) univ :=
    dY.comp (differentiableOn_id.prodMk (differentiableOn_const _)) (fun _ h => ⟨h,m⟩)
  obtain ⟨Z,dZ,ini⟩ := Linear.disk isOpen_univ a (diffA.mono (prod_mono_right sub)) db
  refine ⟨_,Z,isOpen_ball,cov v (right_mem_Icc.mpr l),dZ.1,fun p w hw _ => dZ.2 p trivial w hw,?_⟩
  obtain ⟨s,hs,ss⟩ := Metric.isOpen_iff.mp (op.inter isOpen_ball) (ray z u) ⟨m,a⟩
  have eq (p : P) : EqOn (fun w => Y (p,w)) (fun w => Z (p,w)) (ball (ray z u) s) := by
    apply Linear.unique (A := fun w => A (p,w)) isOpen_ball (convex_ball _ _).isPreconnected
      _ (mem_ball_self hs) (fun w hw => oY p w (ss hw).1 (sub (ss hw).2))
      (fun w hw => dZ.2 p trivial w (ss hw).2) (ini p trivial).symm
    exact diffA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => ⟨trivial,sub (ss hw).2⟩)
  obtain ⟨D,T,oD,_,dz,tt,dt⟩ := generalized_tube_lemma (isCompact_singleton (x := z))
    (isCompact_Icc (a := u) (b := v)) (isOpen_ball.preimage
      (show Continuous (fun x : ℂ × J => ray x.1 x.2) by unfold ray; fun_prop))
    (show ({z} ×ˢ Icc u v) ⊆ (fun x : ℂ × J => ray x.1 x.2) ⁻¹' ball c r by
      rintro ⟨w,t⟩ ⟨(rfl : w = z),ht⟩
      exact cov t ht)
  filter_upwards [tr,oD.mem_nhds (dz (mem_singleton z)),
    ((cr' u).tendsto z).eventually (isOpen_ball.eventually_mem (mem_ball_self hs))] with w hw wd wm p
  apply (hw p).extend l
  · filter_upwards [isOpen_ball.mem_nhds wm] with q hq
    exact congrArg Prod.fst (eq p hq)
  intro t ht
  have df : DifferentiableOn ℂ (fun q => (Z (p,q)).1) (ball c r) :=
    (dZ.1.comp ((differentiableOn_const _).prodMk differentiableOn_id) (fun _ m => ⟨trivial,m⟩)).fst
  exact df.analyticOnNhd isOpen_ball _ (dt (show (w,t) ∈ D ×ˢ T from ⟨wd,tt ht⟩))

lemma radial (hz : z ∈ gaussDomain) (t : J) : ray z t ∈ gaussDomain := by
  simp only [gaussDomain,mem_ofPred_eq,mem_slitPlane_iff,sub_re,sub_im,one_re,one_im,
    ray,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at hz ⊢
  rcases hz with h|h
  · left
    rcases t.property.1.eq_or_lt with e|e
    · simp [← e]
    linarith [t.property.2,mul_pos e h]
  by_cases e : t.val = 0
  · simp [e]
  right
  simpa using mul_ne_zero e (show z.im ≠ 0 by simpa using h)

lemma allReach (hz : z ∈ gaussDomain) : Reach z 1 := by
  have cover (i : J) : ∃ D : Set ℂ, IsOpen D ∧ ray z i ∈ D ∧
      (D = ball 0 1 ∨ ∃ c r, D = ball c r ∧ D ⊆ O) := by
    by_cases e : ray z i = 0
    · exact ⟨_,isOpen_ball,by rw [e]; exact mem_ball_self zero_lt_one,Or.inl rfl⟩
    have m : ray z i ∈ O := ⟨e,fun h => slitPlane_ne_zero (radial hz i) (by rw [h,sub_self])⟩
    have op : IsOpen O := (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ)))).inter
      (isOpen_ne_fun continuous_id (continuous_const (y := (1:ℂ))))
    obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp op _ m
    exact ⟨_,isOpen_ball,mem_ball_self hr,Or.inr ⟨_,_,rfl,s⟩⟩
  choose D op m d using cover
  obtain ⟨t,h0,hm,⟨n,hn⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => ray z ⁻¹' D i) (fun i => (op i).preimage (cr z))
    (fun i _ => mem_iUnion.mpr ⟨i,m i⟩)
  have h : ∀ j, Reach z (t j) := by
    intro j
    induction j with
    | zero => apply start; rw [h0,ray_zero]; exact mem_ball_self zero_lt_one
    | succ j ih =>
      obtain ⟨i,hi⟩ := hc j
      have l := hm (Nat.le_succ j)
      rcases d i with e|⟨c,r,e,s⟩
      · rw [e] at hi
        exact start (hi (right_mem_Icc.mpr l))
      rw [e] at hi s
      exact advance ih l s (fun _ h => hi h)
  rw [← hn n le_rfl]
  exact h n

/-- Choose the value of a terminal germ. Track.unique makes the choice immaterial on the slit domain. -/
def value (x : P × ℂ) : ℂ :=
  (Classical.epsilon (Track x.1 x.2 1)) x.2

lemma eval {g : ℂ → ℂ} (h : Track p z 1 g) : value (p,z) = g z := by
  have he := (Classical.epsilon_spec (show ∃ f, Track p z 1 f from ⟨g,h⟩)).unique h
  rw [ray_one] at he
  exact he.eq_of_nhds

lemma diffValue (p : P) (hz : z ∈ gaussDomain) : DifferentiableAt ℂ value (p,z) := by
  obtain ⟨U,Y,op,m,dY,_,tr⟩ := allReach hz
  rw [ray_one] at m
  apply (dY.fst.differentiableAt ((isOpen_univ.prod op).mem_nhds
    (show (p,z) ∈ univ ×ˢ U from ⟨trivial,m⟩))).congr_of_eventuallyEq
  filter_upwards [((continuous_snd : Continuous (Prod.snd : P × ℂ → ℂ)).tendsto (p,z)).eventually tr]
    with x hx
  exact eval (hx x.1)

end Slit
open Slit

theorem regGauss_slit : Specs.regGauss_slit := by
  refine ⟨value,fun p _ _ hz => diffValue p hz,fun p _ => ⟨?_,?_⟩⟩
  · intro z hz
    exact eval (diskTrack (z := z) (u := 1) (by simpa using hz) p)
  intro g hg he z hz
  have op : IsOpen gaussDomain := isOpen_slitPlane.preimage
    (show Continuous (fun w : ℂ => 1-w) by fun_prop)
  symm
  apply Slit.eval
  exact ⟨fun _ => g,he,EventuallyEq.rfl,fun t _ =>
    ⟨hg.analyticOnNhd op _ (radial hz t),Eventually.of_forall fun _ _ => EventuallyEq.rfl⟩⟩

theorem gauss_slit : Specs.gauss_slit := by
  obtain ⟨f,hf,hs⟩ := regGauss_slit
  refine ⟨fun x => f x * Gamma x.1.2.2,?_,?_⟩
  · intro p hp z hz
    have d := differentiableAt_Gamma p.2.2 hp
    exact (hf p trivial z hz).mul (d.comp (p,z)
      (show DifferentiableAt ℂ (fun x : P × ℂ => x.1.2.2) (p,z) by fun_prop))
  intro p hp
  have hn := Gamma_ne_zero hp
  constructor
  · intro z hz
    dsimp only
    rw [(hs p trivial).1 z hz, ← gauss_div_gamma _ _ _ _ hp,div_mul_cancel₀ _ hn]
  intro g hg he z hz
  have h : (fun w => g w / Gamma p.2.2) =ᶠ[𝓝 0] R p := by
    filter_upwards [he] with w hw
    rw [hw]
    exact gauss_div_gamma _ _ _ _ hp
  exact (div_eq_iff hn).mp ((hs p trivial).2 _ (hg.div_const _) h hz)

end JointExpansions.AN14
