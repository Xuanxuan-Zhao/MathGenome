import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter Set JointExpansions.AN19 NormedSpace Metric
open scoped ContDiff Topology
namespace JointExpansions.AN16.PolarJets
open private dx dx_slice dx_rad ds radial pol polRad from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetJets
variable {n : ℕ}

private abbrev U (n : ℕ) := ({0}ᶜ : Set (E n))

private lemma op : IsOpen (U n) := isOpen_compl_singleton

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {h : E n × ℝ → F} {m : ℕ}

private abbrev Smooth (h : E n × ℝ → F) := ContDiffOn ℝ ∞ h (U n ×ˢ univ)

/- Vanishing to order m in the scale variable, uniformly on the unit sphere
by compactness. Differentiation in the first variable preserves this order. -/
private inductive Vanish : ℕ → (E n × ℝ → F) → Prop
  | base {h : E n × ℝ → F} : Smooth h → Vanish 0 h
  | step {m : ℕ} {h g : E n × ℝ → F} : Smooth h → (∀ x ∈ U n, h (x,0) = 0) →
    (∀ x ∈ U n, ∀ t : ℝ, HasDerivAt (fun s => h (x,s)) (g (x,t)) t) →
    Vanish m g → Vanish (m+1) h

private lemma Vanish.reg (H : Vanish m h) : Smooth h := by
  cases H with
  | base s => exact s
  | step s => exact s

private lemma Vanish.diff (H : Vanish m h) : Vanish m (dx h) := by
  have aux : ∀ {f : E n × ℝ → F}, Smooth f → Smooth (dx f) := fun {f} s =>
    ((ContinuousLinearMap.inl ℝ (E n) ℝ).precomp F (τ := RingHom.id ℝ)).contDiff.comp_contDiffOn
      (s.fderiv_of_isOpen (op.prod isOpen_univ) (by simp))
  induction H with
  | base s => exact .base (aux s)
  | @step m f g s z d _ ih =>
    refine .step (aux s) ?_ (dx_rad op s d) ih
    intro x hx
    have e : (fun y => f (y,0)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [op.mem_nhds hx] with y hy using z y hy
    rw [← (dx_slice op s hx 0).fderiv,e.fderiv_eq]
    exact (hasFDerivAt_const (0 : F) x).fderiv

private lemma unit_mem {x : E n} (hx : x ∈ sphere (0 : E n) 1) : x ∈ U n :=
  norm_ne_zero_iff.mp (by simp at hx; simp [hx])

private lemma Vanish.bound (H : Vanish m h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ sphere (0 : E n) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖h (x,t)‖ ≤ C * t^m := by
  induction H with
  | base s =>
    obtain ⟨C,H⟩ := ((isCompact_sphere (0 : E n) 1).prod (isCompact_Icc (a := (0 : ℝ))
      (b := 1))).exists_bound_of_continuousOn
        (s.continuousOn.mono fun p hp => ⟨unit_mem hp.1,trivial⟩)
    exact ⟨max C 0,le_max_right _ _,fun x hx t ht => by
      simpa using (H (x,t) ⟨hx,ht⟩).trans (le_max_left C 0)⟩
  | @step m f g _ z d _ ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨C,hC,fun x hx r hr => ?_⟩
    have D := d x (unit_mem hx)
    have e := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => f (x,t)) (C := C * r^m) (fun s _ => (D s).differentiableAt)
      (fun s hs => by
        rw [(D s).deriv]
        exact (H x hx s ⟨hs.1,hs.2.trans hr.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 m) hC))
      (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1)
    simpa [z x (unit_mem hx),Real.norm_eq_abs,abs_of_nonneg hr.1,pow_succ,mul_assoc] using e

private def dir (x : E n) (hx : x ≠ 0) : Direction n :=
  ⟨normalize x, by simp [hx]⟩

/- For a Taylor remainder f, the lift h initially equals f(r • x). Each
first-variable derivative introduces a factor r, tracked by k. Two spare
powers suffice to give derivative zero at the origin. -/
private lemma descend {f : E n → F} (s : ContDiffOn ℝ ∞ f (U n)) (z : f 0 = 0)
    (H : Vanish m h) (k j : ℕ) (hm : k+j+2 ≤ m)
    (rel : ∀ x ∈ U n, ∀ r : ℝ, 0 < r → h (x,r) = r^k • f (r • x)) :
    ContDiff ℝ j f := by
  induction j generalizing F k
  all_goals
    have D : HasFDerivAt f (0 : E n →L[ℝ] F) 0 := by
      obtain ⟨C,hC,B⟩ := H.bound
      rw [hasFDerivAt_iff_tendsto]
      simp only [sub_zero,z,zero_apply]
      apply squeeze_zero' (Eventually.of_forall fun x => by positivity)
        (g := fun x : E n => C * ‖x‖)
      · filter_upwards [ball_mem_nhds (0 : E n) one_pos] with x hx
        by_cases hz : x = 0
        · simp [hz]
        have hp := norm_pos_iff.mpr hz
        have hl : ‖x‖ ≤ 1 := by simpa using (mem_ball.mp hx).le
        have b := B _ (dir x hz).property ‖x‖ ⟨hp.le,hl⟩
        rw [rel _ (unit_mem (dir x hz).property) _ hp,show ‖x‖ • (dir x hz).val = x from
          norm_smul_normalize x,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hp k)] at b
        have a := b.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hp.le hl (show k+2 ≤ m by omega)) hC)
        rw [inv_mul_le_iff₀ hp]
        apply le_of_mul_le_mul_left _ (pow_pos hp k)
        convert a using 1
        ring
      · simpa [Pi.mul_def] using ((continuousAt_const (y := C)).mul
          (continuousAt_id (x := (0 : E n))).norm).tendsto
    have df : Differentiable ℝ f := fun x => by
      by_cases hx : x = 0
      · subst x; exact D.differentiableAt
      exact (s.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  case zero => exact contDiff_zero.mpr df.continuous
  case succ =>
    rename_i j ih _ _
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨df,by simp,ih (s.fderiv_of_isOpen op (by simp)) D.fderiv H.diff (k+1)
      (by omega) ?_⟩
    intro x hx r hr
    have e : (fun y => h (y,r)) =ᶠ[𝓝 x] fun y => r^k • f (r • y) := by
      filter_upwards [op.mem_nhds hx] with y hy using rel y hy r hr
    rw [← (dx_slice op H.reg hx r).fderiv,e.fderiv_eq]
    erw [(((df (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul
        (r^k)).fderiv]
    ext v
    simp [pow_succ,mul_smul]

private lemma poly {j : ℕ} {P : E n → ℂ} (hP : isHomogeneousPolynomial j P) :
    ContDiff ℝ ∞ P ∧ ∀ r : ℝ, ∀ x, P (r • x) = (r : ℂ)^j * P x := by
  obtain ⟨p,hp,e⟩ := hP
  rw [funext e]
  constructor
  · rw [p.as_sum]
    simp only [map_sum,MvPolynomial.eval_monomial,Finsupp.prod]
    apply ContDiff.sum
    intro d _
    apply contDiff_const.mul
    apply contDiff_prod
    intro i _
    exact (ofRealCLM.contDiff.comp (EuclideanSpace.proj i).contDiff).pow _
  intro r x
  rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have deg : d.degree = j := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [MvPolynomial.eval_monomial,Finsupp.prod,PiLp.smul_apply,smul_eq_mul,
    ofReal_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply,deg]
  ring

private lemma flatTaylor {f : E n × ℝ → ℂ} (sf : Smooth f) (q : ℕ → E n → ℂ)
    (sq : ∀ j, ContDiff ℝ ∞ (q j))
    (eq : ∀ j, ∀ x ∈ U n, iteratedDeriv j (fun t => f (x,t)) 0 = q j x)
    (l : ℕ) : Vanish l (fun p => f p - pol q l p) := by
  induction l generalizing f q with
  | zero => simpa [pol] using Vanish.base sf
  | succ l ih =>
    have D : ∀ x ∈ U n, ∀ t : ℝ, HasDerivAt (fun s => f (x,s)) (ds f (x,t)) t :=
      fun x hx t => radial (p := (x,t)) ((sf.contDiffAt
        ((op.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)).differentiableAt (by simp)).hasFDerivAt
    have S : Smooth (ds f) := (sf.fderiv_of_isOpen (op.prod isOpen_univ)
      (by simp)).clm_apply contDiffOn_const
    have E' : ∀ j, ∀ x ∈ U n, iteratedDeriv j (fun t => ds f (x,t)) 0 = q (j+1) x := by
      intro j x hx
      rw [← eq (j+1) x hx, iteratedDeriv_succ',show deriv (fun t => f (x,t)) =
        fun t => ds f (x,t) from funext fun t => (D x hx t).deriv]
    refine .step (sf.sub ?_) ?_ (fun x hx t => (D x hx t).sub (polRad q l x t))
      (ih S (fun j => q (j+1)) (fun j => sq _) E')
    · unfold pol
      apply ContDiffOn.sum
      intro j _
      exact (((sq j).comp contDiff_fst).div_const _).contDiffOn.mul
        ((ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.pow j)
    · intro x hx
      simpa [pol,Finset.sum_range_succ',sub_eq_zero] using eq 0 x hx

private def chart (c : Direction n) (x : E n) : perp c × ℝ :=
  (stereoToFun c.val (normalize x), ‖x‖)

private lemma chartReg (c : Direction n) {x : E n} (hx : x ≠ 0)
    (hc : normalize x ≠ c.val) : ContDiffAt ℝ ∞ (chart c) x := by
  have s : ContDiffAt ℝ ∞ (normalize : E n → E n) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have a : innerSL ℝ c.val (normalize x) ≠ 1 := fun e =>
    hc ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere c) (norm_normalize hx)).mp e).symm
  exact ((contDiffOn_stereoToFun.contDiffAt
    (isOpen_ne_fun (innerSL ℝ c.val).continuous continuous_const |>.mem_nhds a)).comp x s).prodMk
    (contDiffAt_norm ℝ hx)

variable {b : Direction n → ℝ → ℂ}

open scoped Classical in
private def liftB (b : Direction n → ℝ → ℂ) (p : E n × ℝ) :=
  if h : p.1 ≠ 0 then b (dir p.1 h) (‖p.1‖ * p.2) else 0

private lemma chartEq (c : Direction n) {x : E n} (hx : x ≠ 0)
    (hc : normalize x ≠ c.val) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ, liftB b (y,t) =
      hyperplaneChart b c ((chart c y).1, (chart c y).2 * t) := by
  have s : ContDiffAt ℝ ∞ (normalize : E n → E n) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  filter_upwards [op.mem_nhds hx,s.continuousAt.eventually_ne hc] with y hy hn
  intro t
  have eq : angularParam c (chart c y).1 = dir y hy :=
    stereo_left_inv (x := dir y hy) (norm_eq_of_mem_sphere c) hn
  unfold liftB hyperplaneChart
  rw [dite_eq_left (show y ≠ 0 from hy)]
  change b (dir y hy) _ = b (angularParam c (chart c y).1) (‖y‖ * t)
  rw [eq]

private lemma liftReg (hb : uniformSchwartzHyperplane b) : Smooth (liftB b) := by
  obtain ⟨t,V,cover,A⟩ := hb
  rintro ⟨x,r⟩ ⟨hx,-⟩
  obtain ⟨c,hc,hv⟩ := cover (dir x hx)
  obtain ⟨_,_,av,s,_⟩ := A c hc
  have ne : normalize x ≠ c.val := by
    intro e
    apply av
    exact (congrArg (fun w => w ∈ closure (V c)) (show dir x hx = c from Subtype.ext e)).mp (subset_closure hv)
  have a : angularParam c (chart c x).1 = dir x hx :=
    stereo_left_inv (x := dir x hx) (norm_eq_of_mem_sphere c) ne
  have u := chartReg c hx ne
  have d : ContDiffAt ℝ ∞ (fun p : E n × ℝ => chart c p.1) (x,r) :=
    u.comp (x,r) contDiffAt_fst
  have L := s (chart c x).1 (show angularParam c (chart c x).1 ∈ closure (V c) by
    rw [a]; exact subset_closure hv) ((chart c x).2 * r)
  apply ContDiffAt.contDiffWithinAt
  apply (L.comp (x,r) (d.fst.prodMk (d.snd.mul contDiffAt_snd))).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (x,r))).eventually (chartEq (b := b) c hx ne)]
    with p hp using hp p.2

private lemma ray {x : E n} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    liftB b (r • x,1) = liftB b (x,r) := by
  have hn := smul_ne_zero hr.ne' hx
  have e : dir (r • x) hn = dir x hx := Subtype.ext (normalize_smul_of_pos hr x)
  simp [liftB,hn,hx,e,norm_smul,abs_of_pos hr,mul_comm]

private lemma smoothExtension (hb : uniformSchwartzHyperplane b)
    (P : ℕ → E n → ℂ)
    (hp : ∀ j, isHomogeneousPolynomial j (P j) ∧ ∀ w : Direction n,
      iteratedDeriv j (b w) 0 = (-I)^j * P j w.val) :
    ∃ f : E n → ℂ, ContDiff ℝ ∞ f ∧ ∀ x ∈ U n, ∀ r : ℝ, 0 < r →
      f (r • x) = liftB b (x,r) := by
  classical
  let q := fun j (x : E n) => (-I)^j * P j x
  let f := fun x : E n => if x = 0 then q 0 0 else liftB b (x,1)
  have R : ∀ x ∈ U n, ∀ r : ℝ, 0 < r → f (r • x) = liftB b (x,r) := by
    intro x hx r hr
    exact (ite_eq_right (smul_ne_zero hr.ne' (show x ≠ 0 from hx))).trans (ray hx hr)
  refine ⟨f,contDiff_infty.mpr ?_,R⟩
  have L := liftReg hb
  have S : ContDiffOn ℝ ∞ f (U n) := (L.comp
    (show ContDiffOn ℝ ∞ (fun x : E n => (x,(1 : ℝ))) (U n) by fun_prop)
    (fun x hx => ⟨hx,trivial⟩)).congr fun x hx => ite_eq_right (show x ≠ 0 from hx)
  have sq : ∀ j, ContDiff ℝ ∞ (q j) := fun j => contDiff_const.mul (poly (hp j).1).1
  have eq : ∀ j, ∀ x ∈ U n, iteratedDeriv j (fun t => liftB b (x,t)) 0 = q j x := by
    intro j x hx
    have hl : ContDiff ℝ ∞ (fun t : ℝ => liftB b (x,t)) := contDiff_iff_contDiffAt.mpr fun t =>
      (L.contDiffAt ((op.prod isOpen_univ).mem_nhds
        (show (x,t) ∈ U n ×ˢ (univ : Set ℝ) from ⟨hx,trivial⟩))).comp t
          (contDiffAt_const.prodMk contDiffAt_id)
    have hn : x ≠ 0 := hx
    have sm : ContDiff ℝ ∞ (b (dir x hn)) := by
      have h := hl.comp (show ContDiff ℝ ∞ (fun t : ℝ => ‖x‖⁻¹ * t) by fun_prop)
      simpa [Function.comp_def,liftB,hn,← mul_assoc] using h
    have e := (poly (hp j).1).2 ‖x‖ (dir x hn).val
    rw [show ‖x‖ • (dir x hn).val = x from norm_smul_normalize x] at e
    simp only [liftB,dite_eq_left hn,iteratedDeriv_comp_const_smul (n := j) (sm.of_le (by simp)),
      mul_zero,(hp j).2,q,e,real_smul,ofReal_pow]
    ring
  intro j
  let T : E n → ℂ := fun x => ∑ i ∈ Finset.range (j+2), q i x / (i.factorial : ℂ)
  have st : ContDiff ℝ ∞ T := ContDiff.sum fun i _ => (sq i).div_const _
  have sc : ∀ x : E n, ∀ r : ℝ, T (r • x) = pol q (j+2) (x,r) := by
    intro x r
    apply Finset.sum_congr rfl
    intro i _
    change (-I)^i * P i (r • x) / _ = (-I)^i * P i x / _ * (r : ℂ)^i
    rw [(poly (hp i).1).2]
    ring
  have z : (fun x => f x - T x) 0 = 0 := by
    have a := sc 0 0
    simp [pol,Finset.sum_range_succ'] at a
    simp [f,a]
  have D := descend (S.sub st.contDiffOn) z (flatTaylor L q sq eq (j+2)) 0 j
    (by omega) (by intro x hx r hr; simp only [R x hx r hr,sc,pow_zero,one_smul])
  simpa only [sub_add_cancel] using D.add (st.of_le (by simp))

private lemma localBound {A B G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : A → B} {g : B → G} {x : A} {C D : ℝ} (j : ℕ)
    (sf : ContDiffAt ℝ ∞ f x) (sg : ContDiffAt ℝ ∞ g (f x))
    (hc : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ j.factorial * C * D^j := by
  obtain ⟨v,hv,b⟩ := sg.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨t,ht,ot,xt⟩ := _root_.mem_nhds_iff.mp hv
  obtain ⟨u,hu,a⟩ := sf.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨s,hs,os,xs⟩ := _root_.mem_nhds_iff.mp (inter_mem hu (sf.continuousAt (ot.mem_nhds xt)))
  have M : MapsTo f s t := fun y hy => (hs hy).2
  rw [← iteratedFDerivWithin_of_isOpen j os xs]
  apply norm_iteratedFDerivWithin_comp_le (b.mono ht)
    (a.mono (hs.trans inter_subset_left)) le_rfl ot.uniqueDiffOn os.uniqueDiffOn M xs
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ot xt]
    exact hc i hi
  · intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i os xs]
    exact hd i hi hij

private lemma finiteBound {ι : Type} (t : Finset ι) (p : ι → ℝ → Prop)
    (mon : ∀ i a b, a ≤ b → p i a → p i b)
    (H : ∀ i ∈ t, ∃ C, p i C) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ t, p i C := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨B,hB⟩ := H a (by simp)
    obtain ⟨C,hC,A⟩ := ih (fun i hi => H i (Finset.mem_insert_of_mem hi))
    refine ⟨max B C,hC.trans (le_max_right _ _),fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact mon _ _ _ (le_max_left _ _) hB
    exact mon _ _ _ (le_max_right _ _) (A i h)

private def dilate (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (r : ℝ) :=
  (ContinuousLinearMap.id ℝ A).prodMap (r • ContinuousLinearMap.id ℝ ℝ)

private lemma dilateNorm (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : ℝ} (hr : 1 ≤ r) : ‖dilate A r‖ ≤ r := by
  have hr' : 0 ≤ r := zero_le_one.trans hr
  apply ContinuousLinearMap.opNorm_le_bound _ hr'
  intro p
  change max ‖p.1‖ ‖r * p.2‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hr']
  exact max_le ((norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg _) hr))
    (mul_le_mul_of_nonneg_left (norm_snd_le p) hr')

/- At radius r ≥ 1, differentiate the rescaled function y ↦ f(r • y).
The dilation on the chart has norm at most r. Its cost r^j in the chain
rule cancels against the factor on the Cartesian derivative. -/
private lemma scaledBound {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → ℂ} {g : A → B × ℝ}
    {u : B × ℝ → ℂ} {x : A} {C D r : ℝ} (k j : ℕ)
    (hr : 1 ≤ r) (hD : 1 ≤ D) (sf : ContDiff ℝ ∞ f)
    (sg : ContDiffAt ℝ ∞ g x) (su : ContDiffAt ℝ ∞ u (dilate B r (g x)))
    (e : (fun y => f (r • y)) =ᶠ[𝓝 x] u ∘ (dilate B r ∘ g))
    (hc : ∀ i, i ≤ j → r^k * ‖iteratedFDeriv ℝ i u (dilate B r (g x))‖ ≤ C)
    (hd : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    r^k * ‖iteratedFDeriv ℝ j f (r • x)‖ ≤ j.factorial * C * D^j := by
  have hr' : 0 < r := by linarith
  have L := localBound (C := C / r^k) (D := r*D) j
    ((dilate B r).contDiff.contDiffAt.comp x sg) su
    (fun i hi => (le_div_iff₀' (pow_pos hr' k)).mpr (hc i hi))
    (fun i hi hij => by
      apply ((dilate B r).norm_iteratedFDeriv_comp_left sg (by simp)).trans
      apply le_trans _ (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hr hD) (by omega))
      exact mul_le_mul (dilateNorm B hr) (hd i hij) (norm_nonneg _) hr'.le)
  rw [← (e.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds,
    iteratedFDeriv_comp_const_smul r (sf.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hr' j)] at L
  apply le_of_mul_le_mul_left _ (pow_pos hr' j)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left L (pow_pos hr' k).le).trans
  exact le_of_eq (by rw [mul_pow]; field_simp)

private lemma patchBound {f : E n → ℂ} (sf : ContDiff ℝ ∞ f)
    (R : ∀ x ∈ U n, ∀ r : ℝ, 0 < r → f (r • x) = liftB b (x,r))
    (c : Direction n) (K : Set (Direction n)) (hk : IsCompact K) (av : c ∉ K)
    (hb : offsetSchwartzOn (angularParam c ⁻¹' K) (hyperplaneChart b c))
    (k j : ℕ) :
    ∃ C : ℝ, ∀ w ∈ K, ∀ r : ℝ, 1 ≤ r →
      r^k * ‖iteratedFDeriv ℝ j f (r • w.val)‖ ≤ C := by
  have ne : ∀ w ∈ K, normalize w.val ≠ c.val := by
    intro w hw
    rw [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere w)]
    exact fun e => av (Subtype.ext e ▸ hw)
  obtain ⟨D,hD,hd⟩ := finiteBound (Finset.range (j+1))
    (fun i D => ∀ w ∈ K, ‖iteratedFDeriv ℝ i (chart c) w.val‖ ≤ D)
    (fun _ _ _ h H w hw => (H w hw).trans h) (by
      intro i _
      apply hk.exists_bound_of_continuousOn (f := fun w => iteratedFDeriv ℝ i (chart c) w.val)
      intro w hw
      exact (((chartReg c (unit_mem w.property) (ne w hw)).continuousAt_iteratedFDeriv
        (k := i) (by simp)).comp continuousAt_subtype_val).continuousWithinAt)
  obtain ⟨C,_,hc⟩ := finiteBound (Finset.range (j+1))
    (fun i C => ∀ x ∈ angularParam c ⁻¹' K, ∀ r : ℝ,
      (1 + ‖r‖)^k * ‖iteratedFDeriv ℝ i (hyperplaneChart b c) (x,r)‖ ≤ C)
    (fun _ _ _ h H x hx r => (H x hx r).trans h) (fun i _ => hb.2 i k)
  refine ⟨j.factorial * C * D^j,fun w hw r hr => ?_⟩
  have hn : w.val ≠ 0 := unit_mem w.property
  have mem : (chart c w.val).1 ∈ angularParam c ⁻¹' K := by
    have a : angularParam c (chart c w.val).1 = dir w.val hn :=
      stereo_left_inv (x := dir w.val hn) (norm_eq_of_mem_sphere c) (ne w hw)
    rw [mem_preimage,a,show dir w.val hn = w from Subtype.ext
      (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere w))]
    exact hw
  have de : dilate (perp c) r (chart c w.val) = ((chart c w.val).1,r) :=
    Prod.ext rfl (show r * ‖w.val‖ = r by rw [norm_eq_of_mem_sphere w,mul_one])
  apply scaledBound (u := hyperplaneChart b c) k j hr hD sf (chartReg c hn (ne w hw))
  · rw [de]; exact hb.1 _ mem r
  · filter_upwards [op.mem_nhds hn,chartEq (b := b) c hn (ne w hw)] with y hy he
    rw [R y hy r (by linarith),he r,mul_comm]
    rfl
  · intro i hi
    rw [de]
    apply le_trans _ (hc i (Finset.mem_range.mpr (by omega)) _ mem r)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (by rw [Real.norm_eq_abs]; linarith [le_abs_self r]) k) (norm_nonneg _)
  · exact fun i hi => hd i (Finset.mem_range.mpr (by omega)) w hw

theorem extension : Expected.extension := by
  intro n b P hb hp
  obtain ⟨f,sf,R⟩ := smoothExtension hb P hp
  refine ⟨⟨f,sf,?_⟩,?_⟩
  · intro k j
    obtain ⟨t,V,cover,A⟩ := hb
    obtain ⟨C,_,H⟩ := finiteBound t
      (fun c C => ∀ w ∈ closure (V c), ∀ r : ℝ, 1 ≤ r →
        r^k * ‖iteratedFDeriv ℝ j f (r • w.val)‖ ≤ C)
      (fun _ _ _ h H w hw r hr => (H w hw r hr).trans h) (by
        intro c hc
        obtain ⟨_,hk,av,d⟩ := A c hc
        exact patchBound sf R c _ hk av d k j)
    obtain ⟨D,B⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
      (sf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    refine ⟨max C D,fun x => ?_⟩
    rcases le_total ‖x‖ 1 with h|h
    · apply le_trans _ (le_max_right _ _)
      apply le_trans _ (B x (by simpa using h))
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    obtain ⟨c,hc,hv⟩ := cover (dir x hx)
    have a := H c hc _ (subset_closure hv) ‖x‖ h
    rw [show ‖x‖ • (dir x hx).val = x from norm_smul_normalize x] at a
    exact a.trans (le_max_left _ _)
  · intro w r hr
    change f (r • w.val) = _
    have hn : w.val ≠ 0 := unit_mem w.property
    rw [R _ hn _ hr]
    have e : dir w.val hn = w := Subtype.ext
      (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere w))
    simp [liftB,hn,e,norm_eq_of_mem_sphere w]

end JointExpansions.AN16.PolarJets
