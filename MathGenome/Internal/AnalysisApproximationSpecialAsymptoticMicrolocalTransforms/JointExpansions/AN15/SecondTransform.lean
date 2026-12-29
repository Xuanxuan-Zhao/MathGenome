import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SecondTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.PeriodicPrimitive
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.NearIdentity
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

noncomputable section
open Set ContinuousLinearMap
namespace JointExpansions.AN15.Averaging.Second
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P B : ℝ} {f g : ℝ → E → E} {df dg : ℝ → E → E →L[ℝ] E}

omit [NormedSpace ℝ E] in
private lemma unc {F : Type} [NormedAddCommGroup F] {q : ℝ → E → F}
    (h : Joint univ q) : Continuous (Function.uncurry q) :=
  Continuous.comp (f := fun p : ℝ × E => ((⟨p.2,mem_univ _⟩ : (univ : Set E)),p.1))
    h ((continuous_snd.subtype_mk _).prodMk continuous_fst)

variable [FiniteDimensional ℝ E]

private def J (r : ℝ → E → E) (d : ℝ → E → E →L[ℝ] E) (p : ℝ × E) :=
  (toSpanSingleton ℝ (r p.1 p.2)).coprod (d p.1 p.2)

private structure Info (P M : ℝ) (u r : ℝ → E → E) (d : ℝ → E → E →L[ℝ] E) : Prop where
  corr : Corrector P u r
  reg : Regular P M u d
  deriv : ∀ p, HasFDerivAt (Function.uncurry u) (J r d p) p

private lemma build (hp : 0 < P) (h : Regular P B f df) (r : ℝ → E → E)
    (hr : ∀ t x, f t x - mean P f x = r t x) :
    Info P (4*P*B) (centered P f) r (centered P df) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨hf,hd,hs,hb,hdb⟩ := h
  have a := properties hp hf
  have b := lift hp isOpen_univ hf hd hs
  have ht (t : ℝ) (x : E) : HasDerivAt (fun s => centered P f s x) (r t x) t := by
    rw [← hr]
    exact ((a.2.2.2.1 x trivial).2 t).2
  have cr : Continuous (Function.uncurry r) := by
    have e : r = fun t x => f t x - mean P f x := funext fun t => funext fun x => (hr t x).symm
    rw [e]
    exact (unc hf.1).sub ((continuousOn_univ.mp a.1).comp continuous_snd)
  have c₁ : Continuous (Function.uncurry (fun t x => toSpanSingleton ℝ (r t x))) :=
    continuous_clm_apply.mpr fun y => cr.const_smul y
  have c₂ := unc b.2.1.2.2.1.1
  have dj (p : ℝ × E) : HasFDerivAt (Function.uncurry (centered P f))
      (J r (centered P df) p) p :=
    (hasStrictFDerivAt_uncurry_coprod (f := centered P f)
      (f₁ := fun t x => toSpanSingleton ℝ (r t x)) (f₂ := centered P df)
      (Filter.Eventually.of_forall fun v => (ht v.1 v.2).hasFDerivAt)
      (Filter.Eventually.of_forall fun v => b.2.2.2.2 _ _ trivial)
      c₁.continuousAt c₂.continuousAt).hasFDerivAt
  have cd : ContDiff ℝ 1 (Function.uncurry (centered P f)) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun p => (dj p).differentiableAt, ?_⟩
    rw [funext fun p => (dj p).fderiv]
    exact c₁.continuousLinearMapCoprod c₂
  exact ⟨⟨a.2.2.1,cd,fun x => ⟨(a.2.2.2.1 x trivial).1,fun t => ht t x⟩⟩,
    ⟨a.2.2.1,b.2.1.2.2.1.1,b.2.2.2.2,
    fun t x => ((a.2.2.2.2.1 x trivial B (fun s _ => hb s x)).2 t).2.2,
    fun t x => ((b.2.1.2.2.2.2.1 x trivial B (fun s _ => hdb s x)).2 t).2.2⟩,dj⟩

private lemma driftReg {M : ℝ} (hp : 0 < P) (hf : Twice P B f df)
    (hg : Regular P B g dg) (hu : Regular P M (centered P f) (centered P df)) :
    ∃ d, Regular P (B + (B*M+B*M)) (drift P f g df) d := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨⟨h,hd,hs,_,bd⟩,a,ha,sa,ba⟩ := hf
  obtain ⟨⟨cg,pg⟩,cdg,sg,bg,bdg⟩ := hg
  obtain ⟨⟨cu,pu⟩,cdu,su,bu,bdu⟩ := hu
  have pd := (lift hp isOpen_univ h hd hs).1.2
  have bn := (norm_nonneg _).trans (bg 0 0)
  have mn := (norm_nonneg _).trans (bu 0 0)
  let u := centered P f
  let du := centered P df
  refine ⟨fun t x => dg t x + ((df t x).comp (du t x) + (a t x).flip (u t x)),
    ⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Continuous.add cg (Continuous.clm_apply hd cu)
  · intro x hx t
    simp only [drift,show g (t+P) x = g t x from pg x hx t,
      show df (t+P) x = df t x from pd x hx t,
      show centered P f (t+P) x = centered P f t x from pu x hx t]
  · unfold Joint at *
    apply continuous_clm_apply.mpr
    intro y
    exact (cdg.clm_apply continuous_const).add
      ((hd.clm_apply (cdu.clm_apply continuous_const)).add
        ((ha.clm_apply continuous_const).clm_apply cu))
  · exact fun t x hx => (sg t x hx).add ((sa t x hx).clm_apply (su t x hx))
  · intro t x
    refine (norm_add_le _ _).trans (add_le_add (bg t x) ?_)
    exact ((le_opNorm (df t x) (u t x)).trans
      (mul_le_mul (bd t x) (bu t x) (norm_nonneg _) bn)).trans
        (le_add_of_nonneg_right (by positivity))
  · intro t x
    refine (norm_add_le _ _).trans (add_le_add (bdg t x)
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · exact (opNorm_comp_le _ _).trans (mul_le_mul (bd t x) (bdu t x) (norm_nonneg _) bn)
    · refine (le_opNorm _ _).trans ?_
      rw [opNorm_flip]
      exact mul_le_mul (ba t x) (bu t x) (norm_nonneg _) bn

private lemma inverse {M δ : ℝ} (h : Info P M f g df)
    (hs : |δ| * M < 1) :
    ∃ Y, Inverts δ f Y ∧ ∀ t x, ‖Y (t,x) - x‖ ≤ |δ| * M := by
  obtain ⟨Y,c,l,r,b,_⟩ := nearIdentity (Function.uncurry f) M M δ h.corr.2.1
    h.reg.2.2.2.1 (fun t x => by
      change ‖fderiv ℝ (f t) x‖ ≤ M
      rw [(h.reg.2.2.1 t x trivial).fderiv]
      exact h.reg.2.2.2.2 t x) hs
  exact ⟨Y,⟨c,l,r⟩,b⟩

omit [FiniteDimensional ℝ E] in
private lemma chain {M δ : ℝ} (h : Info P M f g df)
    {Y : ℝ × E → E} (hy : Inverts δ f Y)
    {x : ℝ → E} {w : E} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x w s t) :
    ∃ p, HasDerivWithinAt (fun a => Y (a,x a)) p s t ∧
      p + δ • (g t (Y (t,x t)) + df t (Y (t,x t)) p) = w := by
  have dy := (hy.1.differentiable one_ne_zero (t,x t)).hasFDerivAt
  refine ⟨_,dy.comp_hasDerivWithinAt t ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hx),?_⟩
  have du := (h.deriv (t,Y (t,x t))).comp (t,x t) (hasFDerivAt_fst.prodMk dy)
  have de := dy.add (du.const_smul δ)
  have eq : (fun p : ℝ × E => Y p + δ • f p.1 (Y p)) = Prod.snd :=
    funext fun p => hy.2.2 p.1 p.2
  change HasFDerivAt (fun p : ℝ × E => Y p + δ • f p.1 (Y p)) _ _ at de
  rw [eq] at de
  have a := DFunLike.congr_fun (de.unique hasFDerivAt_snd) ((1 : ℝ),w)
  simpa [J, Function.comp_def] using a

omit [FiniteDimensional ℝ E] in
private lemma lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ → E → F} {d : ℝ → E → E →L[ℝ] F}
    (hs : Spatial univ q d) (hb : ∀ t x, ‖d t x‖ ≤ B) (t : ℝ) (x y : E) :
    ‖q t x - q t y‖ ≤ B * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := d t) (fun z hz => (hs t z hz).hasFDerivWithinAt) (fun z _ => hb t z)
    (mem_univ y) (mem_univ x)

omit [FiniteDimensional ℝ E] in
private lemma taylor (hf : Twice P B f df) (t : ℝ) (x y : E) :
    ‖f t x - f t y - df t y (x-y)‖ ≤ B * ‖x-y‖ * ‖x-y‖ := by
  obtain ⟨h,a,_,ha,ba⟩ := hf
  have bn := (norm_nonneg (a t x)).trans (ba t x)
  apply (convex_closedBall y ‖x-y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (𝕜 := ℝ) (f' := df t) (fun z _ => (h.2.2.1 t z trivial).hasFDerivWithinAt)
    _ (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  intro z hz
  exact (lip ha ba t z y).trans (mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm] using hz) bn)

omit [FiniteDimensional ℝ E] in
private lemma absorb {p a : E} {D : E →L[ℝ] E} {δ ε M K R : ℝ}
    (he : 0 < ε) (hd : |δ| ≤ ε) (hs : ε*M ≤ 1/2)
    (hb : ‖D‖ ≤ M) (ha : ‖a‖ ≤ K)
    (hr : ‖p + δ • D p - ε^2 • a‖ ≤ R * ε^3) :
    ‖p - ε^2 • a‖ ≤ 2*(R+M*K)*ε^3 := by
  have hm := (norm_nonneg D).trans hb
  have hk := (norm_nonneg a).trans ha
  have hh : ‖δ • D p‖ ≤ (1/2)*‖p - ε^2 • a‖ + ε*M*(ε^2*K) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ε * (M * ‖p‖) := mul_le_mul hd ((le_opNorm D p).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _) he.le
      _ ≤ ε * M * (‖p - ε^2 • a‖ + ε^2*K) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_le_norm_sub_add p (ε^2 • a)).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul_of_nonneg_left ha (sq_nonneg ε)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) le_rfl
  have h := norm_sub_le (p + δ • D p - ε^2 • a) (δ • D p)
  rw [show p + δ • D p - ε^2 • a - δ • D p = p - ε^2 • a by abel] at h
  linarith only [h,hh,hr]

omit [FiniteDimensional ℝ E] in
private lemma first {ε M : ℝ} (he : 0 < ε) (hf : Twice P B f df)
    (hg : Regular P B g dg) (t : ℝ) (x y p : E)
    (hx : x-y = ε • centered P f t y) (hb : ‖x-y‖ ≤ ε*M)
    (D : E →L[ℝ] E)
    (eq : p + ε • (f t y + D p) = ε • f t x + ε^2 • g t x) :
    ‖p + ε • D p - ε^2 • drift P f g df t y‖ ≤ (B*M*M+B*M)*ε^3 := by
  have bn := (norm_nonneg (g t x)).trans (hg.2.2.2.1 t x)
  have mn := (norm_nonneg (x-y)).trans hb
  have e : p + ε • D p - ε^2 • drift P f g df t y =
      ε • (f t x - f t y - df t y (x-y)) + ε^2 • (g t x - g t y) := by
    unfold drift
    have ep : p + ε • D p = ε • f t x + ε^2 • g t x - ε • f t y := by
      rw [← eq,smul_add]
      abel
    rw [hx,map_smul,ep]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
    abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ ε * (B * (ε*M) * (ε*M)) + ε^2 * (B * (ε*M)) := by
      have a := taylor hf t x y
      have b := lip hg.2.2.1 hg.2.2.2.2 t x y
      gcongr
      · exact a.trans (by gcongr)
      · exact b.trans (by gcongr)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private lemma second {ε N R : ℝ} (he : 0 < ε) (h : Regular P B f df)
    (t : ℝ) (y z p q : E) (hb : ‖y-z‖ ≤ ε*N)
    (D : E →L[ℝ] E)
    (eq : q + ε^2 • (f t z - mean P f z + D q) = p)
    (hr : ‖p - ε^2 • f t y‖ ≤ R * ε^3) :
    ‖q + ε^2 • D q - ε^2 • mean P f z‖ ≤ (R+B*N)*ε^3 := by
  have bn := (norm_nonneg (f t z)).trans (h.2.2.2.1 t z)
  have e : q + ε^2 • D q - ε^2 • mean P f z =
      p - ε^2 • f t y + ε^2 • (f t y - f t z) := by
    rw [← eq]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ R * ε^3 + ε^2 * (B * (ε*N)) := add_le_add hr
      (mul_le_mul_of_nonneg_left ((lip h.2.2.1 h.2.2.2.2 t y z).trans
        (mul_le_mul_of_nonneg_left hb bn)) (sq_nonneg ε))
    _ = _ := by ring

theorem transform :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P B : ℝ} {f g : ℝ → E → E} {df dg : ℝ → E → E →L[ℝ] E},
    0 < P → Twice P B f df → Twice P B g dg → (∀ x, mean P f x = 0) →
    let u := centered P f
    let H := drift P f g df
    let v := centered P H
    Corrector P u f ∧ Corrector P v (fun t x => H t x - mean P H x) ∧
    (∃ K d, Regular P K H d) ∧
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ Y Z : ℝ × E → E, Inverts ε u Y ∧ Inverts (ε^2) v Z ∧
      (∀ t x, ‖Z (t,Y (t,x)) - x‖ ≤ C * ε) ∧
      ∀ (x : ℝ → E) (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt x (ε • f t (x t) + ε^2 • g t (x t)) s t →
        let y := fun a => Y (a,x a)
        let z := fun a => Z (a,y a)
        ∃ p q : E, HasDerivWithinAt y p s t ∧ HasDerivWithinAt z q s t ∧
          ‖p - ε^2 • H t (y t)‖ ≤ C * ε^3 ∧
          ‖q - ε^2 • mean P H (z t)‖ ≤ C * ε^3 := by
  intro E _ _ _ P B f g df dg hp hf hg hz
  let := FiniteDimensional.proper ℝ E
  let H := drift P f g df
  let M := 4*P*B
  let K := B + (B*M+B*M)
  let N := 4*P*K
  have u := build hp hf.1 f (fun t x => by rw [hz,sub_zero])
  obtain ⟨d,hd⟩ := driftReg hp hf hg.1 u.reg
  have hH : Regular P K H d := hd
  have v := build hp hH (fun t x => H t x - mean P H x) (fun _ _ => rfl)
  refine ⟨u.corr,v.corr,⟨K,d,hH⟩,?_⟩
  have bn := (norm_nonneg (f 0 0)).trans (hf.1.2.2.2.1 0 0)
  have mn : 0 ≤ M := by unfold M; positivity
  have kn : 0 ≤ K := by unfold K; positivity
  have nn : 0 ≤ N := by unfold N; positivity
  let R := 2*(B*M*M+B*M+M*K)
  let S := 2*(R+K*N+N*K)
  have rn : 0 ≤ R := by unfold R; positivity
  have sn : 0 ≤ S := by unfold S; positivity
  let C := 1+M+N+R+S
  refine ⟨C,by unfold C; positivity, min 1 ((1/2)/(1+M+N)),by positivity,?_⟩
  intro ε he hsmall
  obtain ⟨he1,hsmall'⟩ := lt_min_iff.mp hsmall
  have hs := (lt_div_iff₀ (by positivity : 0 < 1+M+N)).mp hsmall'
  have sm : ε*M ≤ 1/2 := by nlinarith
  have sv : ε*N ≤ 1/2 := by nlinarith
  have sq : |ε^2| ≤ ε := by rw [abs_of_nonneg (sq_nonneg ε)]; nlinarith
  have sv' := mul_le_mul_of_nonneg_right sq nn
  obtain ⟨Y,hy,by'⟩ := inverse (δ := ε) u (by rw [abs_of_pos he]; exact sm.trans_lt (by norm_num))
  obtain ⟨Z,hsz,bz⟩ := inverse (δ := ε^2) v (sv'.trans_lt (sv.trans_lt (by norm_num)))
  have yb (t : ℝ) (x : E) : ‖Y (t,x) - x‖ ≤ ε*M := by
    simpa only [abs_of_pos he] using by' t x
  have zb (t : ℝ) (x : E) : ‖Z (t,x) - x‖ ≤ ε*N := (bz t x).trans sv'
  refine ⟨Y,Z,hy,hsz,?_,?_⟩
  · intro t x
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (t,x)) _).trans
      ((add_le_add (zb _ _) (yb _ _)).trans ?_)
    rw [← mul_add,mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) he.le
  intro x s t hx
  let y := Y (t,x t)
  let z := Z (t,y)
  obtain ⟨p,dy,ey⟩ := chain u hy hx
  obtain ⟨q,dz,ez⟩ := chain v hsz dy
  refine ⟨p,q,dy,dz,?_⟩
  have xy : x t - y = ε • centered P f t y :=
    sub_eq_of_eq_add' (hy.2.2 t (x t)).symm
  have bxy : ‖x t - y‖ ≤ ε*M := by rw [norm_sub_rev]; exact yb _ _
  have byz : ‖y - z‖ ≤ ε*N := by rw [norm_sub_rev]; exact zb _ _
  have a : ‖p - ε^2 • H t y‖ ≤ R*ε^3 :=
    absorb he (abs_of_pos he).le sm (u.reg.2.2.2.2 t y) (hH.2.2.2.1 t y)
      (first he hf hg.1 t (x t) y p xy bxy _ ey)
  have bm : ‖mean P H z‖ ≤ K :=
    ((properties hp hH.1).2.2.2.2.1 z trivial K (fun l _ => hH.2.2.2.1 l z)).1
  have b : ‖q - ε^2 • mean P H z‖ ≤ S*ε^3 :=
    absorb he sq sv (v.reg.2.2.2.2 t z) bm
      (second he hH t y z p q byz _ ez a)
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (show R ≤ C by unfold C; linarith) (by positivity)),
    b.trans (mul_le_mul_of_nonneg_right (show S ≤ C by unfold C; linarith) (by positivity))⟩

end JointExpansions.AN15.Averaging.Second
