import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedPolar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCrossingNormalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFirstChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SChartRescale
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRadialBall

/-! Framed polar coordinates for TOP02-6-A1 (paper.tex 4901–4917, 4959–4975).
The two chart changes use the same local transition argument. In the
transverse factor we keep an entire path of smaller disk embeddings.
In the sphere factor we extend the chart change over the whole ball. -/

noncomputable section
namespace JointTopology.FramedPolar
open HandleData SurgeryData Crossing FirstChart ChartRescale Radial Set Filter Topology Metric
open scoped ContDiff
set_option maxHeartbeats 900000
variable {k q : ℕ}

/-- On a sphere of radius r this fractional linear map changes the height
coordinate and preserves the azimuth. Negating d gives the inverse. -/
def boost (r d c : ℝ) (p : Space k) : Space k :=
  ((c*r/(r+d*p.2)) • p.1,r*(p.2+d*r)/(r+d*p.2))

lemma boost_id {r : ℝ} (hr : 0 < r) (p : Space k) : boost r 0 1 p = p := by
  simp [boost,hr.ne',mul_div_cancel_left₀]

lemma boost_aux {r d c : ℝ} (p : Space k) (hr : 0 < r) (hp : Radial.sq p = r^2)
    (hc : 0 < c) (hd : c^2 + d^2 = 1) :
    0 < r+d*p.2 ∧ Radial.sq (boost r d c p) = Radial.sq p ∧ boost r (-d) c (boost r d c p) = p := by
  unfold Radial.sq at hp
  have h : 0 < r+d*p.2 := by
    have hs : (d*p.2)^2 < r^2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg ‖p.1‖,mul_nonneg (sq_nonneg d) (sq_nonneg ‖p.1‖),
        mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hr),congrArg (· * r^2) hd]
    nlinarith
  have hh : r+ -d*(r*(p.2+d*r)/(r+d*p.2)) = c^2*r^2/(r+d*p.2) := by
    rw [show c^2 = 1-d^2 by linarith]
    field_simp
    ring
  refine ⟨h,?_,?_⟩
  · unfold boost Radial.sq
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [hp,div_pow,div_pow,show ‖p.1‖^2 = r^2-p.2^2 by linarith]
    rw [mul_pow, show c^2 = 1-d^2 by linarith]
    field_simp
    ring
  · unfold boost
    dsimp
    rw [hh,smul_smul]
    apply Prod.ext
    · dsimp
      rw [show c*r/(c^2*r^2/(r+d*p.2))*(c*r/(r+d*p.2)) = 1 by field_simp,one_smul]
    · dsimp
      have hu : r*(p.2+d*r)/(r+d*p.2)+ -d*r = p.2*r*c^2/(r+d*p.2) := by
        rw [eq_div_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne',show c^2 = 1-d^2 by linarith];ring
      rw [hu,div_eq_iff (by positivity),← mul_div_assoc,← mul_div_assoc]; ring

/-- Collar time in squared radius. The scale parameter d = (1-t²)/(1+t²)
is interpolated from zero to its final value. The auxiliary radius len
agrees with the true radius wherever the time is nonzero and stays
positive at the center. -/
def cut (s : ℝ) := Real.smoothTransition (4*s-2)
def len (s : ℝ) := Real.sqrt (s + (1-Real.smoothTransition (4*s-1)))
def tilt (t s : ℝ) := cut s * ((1-t^2)/(1+t^2))
def factor (t s : ℝ) := Real.sqrt (1-tilt t s ^ 2)
def dil (t : ℝ) (p : Space k) := boost (len (Radial.sq p)) (tilt t (Radial.sq p)) (factor t (Radial.sq p)) p

lemma tilt_lt {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < 1-tilt t s ^ 2 := by
  have h : |(1-t^2)/(1+t^2)| < 1 := by
    rw [abs_div,abs_of_pos (show 0 < 1+t^2 by positivity),div_lt_one (by positivity),abs_lt]
    constructor <;> nlinarith
  have h' : |tilt t s| < 1 := by
    rw [tilt,abs_mul,cut,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h
  nlinarith [sq_abs (tilt t s),abs_nonneg (tilt t s)]

lemma cut_zero {s : ℝ} (hs : s ≤ 1/2) : cut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma len_pos {s : ℝ} (hs : 0 ≤ s) : 0 < s+(1-Real.smoothTransition (4*s-1)) := by
  by_cases h : s ≤ 1/4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; linarith
  · linarith [Real.smoothTransition.le_one (4*s-1)]

lemma sq_pos' (p : Space k) : 0 ≤ Radial.sq p := by unfold Radial.sq; positivity

lemma dil_aux {t : ℝ} (ht : 0 < t) (p : Space k) :
    0 < len (Radial.sq p)+tilt t (Radial.sq p)*p.2 ∧ Radial.sq (dil t p) = Radial.sq p ∧ dil t⁻¹ (dil t p) = p := by
  have hr : 0 < len (Radial.sq p) := Real.sqrt_pos.mpr (len_pos (sq_pos' p))
  have hi : tilt t⁻¹ (Radial.sq p) = -tilt t (Radial.sq p) := by
    unfold tilt
    field_simp
    ring
  have hf : factor t⁻¹ (Radial.sq p) = factor t (Radial.sq p) := by simp [factor,hi]
  by_cases h : cut (Radial.sq p) = 0
  · have h1 (a : ℝ) : dil a p = p := by
      simpa [dil,tilt,factor,h] using boost_id hr p
    rw [h1,h1]
    simpa [tilt,h] using hr
  have hs : 0 < Radial.sq p := lt_of_not_ge fun h' => h (cut_zero (by linarith))
  have hc := tilt_lt ht (Radial.sq p)
  have ha := boost_aux (d := tilt t (Radial.sq p)) p (Real.sqrt_pos.mpr hs)
    (Real.sq_sqrt hs.le).symm (Real.sqrt_pos.mpr hc) (by rw [Real.sq_sqrt hc.le];ring)
  have hl : len (Radial.sq p) = Real.sqrt (Radial.sq p) := by
    have hx : 1/2 < Radial.sq p := lt_of_not_ge fun a => h (cut_zero a)
    rw [len,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*Radial.sq p-1 by linarith)];simp
  have he : Radial.sq (dil t p) = Radial.sq p := by unfold dil; rw [hl];exact ha.2.1
  refine ⟨hl.symm ▸ ha.1,he,?_⟩
  rw [dil,he,hf,hi,dil,hl]
  exact ha.2.2

lemma smooth_dil {t : ℝ} (ht : 0 < t) (p : Space k) :
    ContDiffAt ℝ ∞ (Function.uncurry (@dil k)) (t,p) := by
  have hs : ContDiffAt ℝ ∞ (fun a : ℝ × Space k => Radial.sq a.2) (t,p) :=
    (contDiffAt_snd.fst.norm_sq ℝ).add (contDiffAt_snd.snd.pow 2)
  have hl : ContDiffAt ℝ ∞ (fun a : ℝ × Space k => len (Radial.sq a.2)) (t,p) :=
    (hs.add (contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp _
      ((contDiffAt_const.mul hs).sub contDiffAt_const)))).sqrt (len_pos (sq_pos' p)).ne'
  have hd : ContDiffAt ℝ ∞ (fun a : ℝ × Space k => tilt a.1 (Radial.sq a.2)) (t,p) :=
    (Real.smoothTransition.contDiffAt.comp _
      ((contDiffAt_const.mul hs).sub contDiffAt_const)).mul
        ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).div
          (contDiffAt_const.add (contDiffAt_fst.pow 2)) (show 1+t^2 ≠ 0 by positivity))
  have hc : ContDiffAt ℝ ∞ (fun a : ℝ × Space k => factor a.1 (Radial.sq a.2)) (t,p) :=
    (contDiffAt_const.sub (hd.pow 2)).sqrt (tilt_lt ht _).ne'
  have hb := hl.add (hd.mul contDiffAt_snd.snd)
  have hn := (dil_aux ht p).1.ne'
  exact (((hc.mul hl).div hb hn).smul contDiffAt_snd.fst).prodMk
    ((hl.mul (contDiffAt_snd.snd.add (hd.mul hl))).div hb hn)

lemma north_sq (x : V k) : Radial.sq (north x) = 1 := by
  simpa [Radial.sq,north,energy,add_comm] using poleEnergy x

lemma dil_north {t : ℝ} (ht : 0 < t) (x : V k) :
    dil t (north x) = north (t • x) := by
  have hc : cut 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hl : len 1 = 1 := by
    rw [len,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 4*1-1 by norm_num)];simp
  have hf : factor t 1 = 2*t/(1+t^2) := by
    rw [factor,Real.sqrt_eq_iff_eq_sq (tilt_lt ht _).le (by positivity),tilt,hc]
    field_simp
    ring
  rw [dil,north_sq,hf,hl,tilt,hc]
  have hd : 1+(1-t^2)/(1+t^2)*((1-‖x‖^2)/(1+‖x‖^2)) =
      2*(1+t^2*‖x‖^2)/((1+t^2)*(1+‖x‖^2)) := by field_simp;ring
  simp only [boost,north,poleChart,Prod.swap,one_mul,mul_one,hd,smul_smul,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow]
  apply Prod.ext
  · dsimp
    congr 1
    field_simp
  · dsimp
    field_simp
    ring

theorem scale : scaleType := by
  intro k _
  refine ⟨dil,fun t ht p => ⟨smooth_dil ht p,(dil_aux ht p).2.1,(dil_aux ht p).2.2,?_⟩,
    fun _ ht => dil_north ht,fun p => ?_⟩
  · intro hp
    have h : tilt t (Radial.sq p) = 0 := by rw [tilt,cut_zero (by linarith),zero_mul]
    simpa [len,dil,factor,h] using boost_id (Real.sqrt_pos.mpr (len_pos (sq_pos' p))) p
  · simpa [len,dil,factor,tilt] using boost_id (Real.sqrt_pos.mpr (len_pos (sq_pos' p))) p

open Real in
lemma edge_eq {a : ℝ} (ha : 0 < a) (hu : a < π) (θ : V k) (hθ : ‖θ‖ = 1) :
    north ((sin a / (1+cos a)) • θ) = meridian θ a := by
  have h := sin_pos_of_pos_of_lt_pi ha hu
  have hc : 0 < 1+cos a := by nlinarith [sin_sq_add_cos_sq a]
  have he : 1+(sin a/(1+cos a))^2 = 2/(1+cos a) := by
    field_simp
    nlinarith [sin_sq_add_cos_sq a]
  simp only [north,poleChart,Prod.swap,meridian,norm_smul,Real.norm_eq_abs,hθ,mul_one,
    abs_of_pos (div_pos h hc),he,smul_smul]
  apply Prod.ext
  · dsimp;congr 1;field_simp
  · dsimp;field_simp;nlinarith [sin_sq_add_cos_sq a]

lemma boundary [NeZero k] [NeZero q] {r : DRound.Rounding} {w : CancelData.Width}
    {z : V q} {R : Space k → ℝ} (g : Graph r w z R)
    (hi : ((0,1) : Space k) ∈ interior (CancelData.B r w z))
    (F G : Space k → Space k) (hG : ∀ p, Radial.sq p ≤ 1 → G (F p) = p)
    (he : ∀ p, Radial.sq p = 1 → F p = ray p (R p))
    (v : Space k) (hv : Radial.sq v ≤ 1) :
    Radial.sq v = 1 ↔ F v ∈ frontier (CancelData.B r w z) := by
  constructor
  · intro h
    rw [he v h]
    exact (((g.2 v h).2 _ (g.2 v h).1.le).2).mpr rfl
  intro hx
  let u := F v - ((0,1) : Space k)
  have hn : u ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hx
    exact hx.2 hi
  have h := unit_sq hn
  have hr : ray (Radial.unit u) (Radial.len u) = F v := by
    rw [← ray_add,decompose hn];exact sub_add_cancel _ _
  have hR := (((g.2 _ h).2 _ (Radial.len_pos hn).le).2).mp (hr.symm ▸ hx)
  rw [hR,← he _ h] at hr
  rw [← hG v hv,← hr,hG _ h.le]
  exact h

/-- Compose the extendible chart change, stereographic scaling and radial
filling in that order, keeping the transverse label fixed. -/
theorem composeFill (st : straightType) : fillType := by
  intro k q _ _ e he r w σ hw hσ
  obtain ⟨P,Q,b,hb,hP,hQ,hE⟩ := st e he
  obtain ⟨R,hR,⟨U,W,hUW⟩,hA⟩ := parametrization k q r w (hw.trans hσ)
  obtain ⟨A,hA⟩ := hA σ hw hσ
  refine ⟨R,A,b,hb,fun z hz => ⟨(hR z hz).1,(hA z hz).2,(hA z hz).1⟩,?_⟩
  intro a ha hab
  let t := fun z => Real.sin (A z) / (1 + Real.cos (A z)) / a
  refine ⟨fun z v => U z (dil (t z) (P v)),fun z x => Q (dil (t z)⁻¹ (W z x)),?_⟩
  intro z hz
  obtain ⟨hd,h0,hπ,_⟩ := hA z hz
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 0 < 1+Real.cos (A z) := by nlinarith [Real.sin_sq_add_cos_sq (A z)]
  have ht : 0 < t z := div_pos (div_pos hs hc) ha
  have dt : ContDiffAt ℝ ∞ t z :=
    (hd.sin.div (contDiffAt_const.add hd.cos) hc.ne').div contDiffAt_const ha.ne'
  obtain ⟨hu,hw',h1,h2,_,hf⟩ := hUW z hz
  refine ⟨?_,?_,ht,?_,?_⟩
  · intro v hv
    obtain ⟨hp,hq,dp,hv'⟩ := hP v hv
    obtain ⟨_,hsq,hin⟩ := dil_aux ht (P v)
    have hh := hsq.le.trans hp
    refine ⟨hu hh,?_,?_,?_⟩
    · dsimp
      rw [(h1 _ hh).1,hin,hq]
    · exact (h1 _ hh).2.comp (z,v) (contDiffAt_fst.prodMk ((smooth_dil ht (P v)).comp
        (z,v) ((dt.comp _ contDiffAt_fst).prodMk (dp.comp _ contDiffAt_snd))))
    · exact hv'.trans ((iff_of_eq (congrArg (· = 1) hsq.symm) : Radial.sq (P v) = 1 ↔ Radial.sq (dil (t z) (P v)) = 1).trans
        (boundary (hR z hz).1 (basic k q r w (hw.trans hσ) z hz).2.1
          (U z) (W z) (fun x hx => (h1 x hx).1) hf _ hh))
  · intro x hx
    obtain ⟨_,hsq,hin⟩ := dil_aux (inv_pos.mpr ht) (W z x)
    rw [inv_inv] at hin
    obtain ⟨hq,hp,dq⟩ := hQ _ (hsq.le.trans (hw' hx))
    refine ⟨hq,?_,?_⟩
    · dsimp
      rw [hp,hin,(h2 x hx).1]
    · have di : ContDiffAt ℝ ∞ (fun z => (t z)⁻¹) z := dt.inv ht.ne'
      have dm := (smooth_dil (inv_pos.mpr ht) (W z x)).comp (z,x)
        ((di.comp (z,x) contDiffAt_fst).prodMk (h2 _ hx).2)
      exact dq.comp (z,x) dm
  · intro x hx
    change U z (dil (t z) (P _)) = _
    rw [hE _ hx,dil_north ht,hf _ (north_sq _)]
  · intro θ hθ
    rw [smul_smul,div_mul_cancel₀ _ ha.ne']
    exact edge_eq h0 hπ θ hθ

open Surgery.CrossingProof
open scoped RealInnerProductSpace
lemma orient (v : Sphere (k+1)) (s : ℝ) (hs : s^2 = 1) :
    ∃ A : Axes k, A.split v.val = (s,0) := by
  obtain ⟨A,_⟩ := axesChart k (LinearIsometryEquiv.refl ℝ _)
  let w := A.split.symm (s,0)
  have hn : ‖v.val‖ = ‖w‖ := by
    have h := A.norm w
    simp only [w,ContinuousLinearEquiv.apply_symm_apply,hs,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at h
    rw [v.property]
    nlinarith [norm_nonneg w,show ‖w‖^2 = 1 from h]
  let L := (ℝ ∙ (v.val-w))ᗮ.reflection
  refine ⟨⟨L.toContinuousLinearEquiv.trans A.split,fun x => ?_⟩,?_⟩
  · exact (congrArg (· ^ 2) (L.norm_map x).symm).trans (A.norm (L x))
  · change A.split (L v.val) = _
    rw [show L v.val = w from Submodule.reflection_sub hn]
    exact A.split.apply_symm_apply _

lemma readChart {e : Coordinates k} (he : Chart e) :
    ContDiffAt ℝ ∞ (fun x => (e.symm x).val) 0 := by
  obtain ⟨g,⟨U,ho,h0,hg⟩,h⟩ := fromTests univ (mem_univ (0 : V k))
    (fun x => (e.symm x).val) (by
      intro n S p y hy _ hp
      have hc := (e.symm.continuousAt (show p y ∈ e.target by rw [hy];exact he.1)).comp hp.cont
      apply (he.2 (e.symm ∘ p) y hc (by simp only [Function.comp_apply,hy];exact e.map_target he.1)).mpr
      exact hp.replace ((hp.cont.eventually (e.open_target.eventually_mem
        (show p y ∈ e.target by rw [hy];exact he.1))).mono fun _ ha => (e.right_inv ha).symm))
  exact (hg.contDiffAt (ho.mem_nhds h0)).congr_of_eventuallyEq
    (h.mono fun x hx => (hx (mem_univ x)).symm)

/-- Read a local sphere parametrization f in the supplied chart, dividing
by the previous disk scale r. Its local left inverse g in split coordinates
gives injectivity of the derivative. -/
lemma transition [NeZero k] {e : Coordinates k} (he : Chart e) (A : Axes k)
    (f : V k → ℝ × V k) (g : ℝ × V k → V k)
    (hf : NearSmooth f) (hg : ContDiffAt ℝ ∞ g (f 0))
    (h0 : A.split (e.symm 0).val = f 0)
    (hn : ∀ᶠ x in 𝓝 (0 : V k), energy (f x) = 1 ∧ g (f x) = x)
    (r : ℝ) (hr : 0 < r) :
    ∃ J : V k → V k, J 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : V k), r • J x ∈ e.target ∧ A.split (e.symm (r • J x)).val = f x) ∧
      (∀ S ∈ 𝓝 (0 : V k), J '' S ∈ 𝓝 (0 : V k)) ∧
      (∀ R : ℝ, 0 < R → Deformation J R) ∧ ExtendsOverBall J := by
  obtain ⟨U,ho,hu,hf⟩ := hf
  let P := fun x => A.split.symm (f x)
  have hp : ContDiffOn ℝ ∞ P U := A.split.symm.contDiff.comp_contDiffOn hf
  let W := {x | ‖P x‖ = 1}
  have hw : ∀ᶠ x in 𝓝 (0 : V k), x ∈ W := by
    filter_upwards [hn] with x hx
    have h : ‖P x‖^2 = 1 := by
      rw [A.norm];simp only [P,ContinuousLinearEquiv.apply_symm_apply];exact hx.1
    exact show ‖P x‖ = 1 by nlinarith [norm_nonneg (P x)]
  let T : V k → Sphere (k+1) := fun x => if h : x ∈ W then ⟨P x,h⟩ else e.symm 0
  have ht (x) (hx : x ∈ W) : (T x).val = P x := by simp [T,hx]
  have ht0 : T 0 = e.symm 0 := Subtype.ext ((ht _ hw.self_of_nhds).trans
    (A.split.symm_apply_eq.mpr h0.symm))
  have hc : ContinuousAt T 0 := IsInducing.subtypeVal.continuousAt_iff.mpr
    ((hp.contDiffAt (ho.mem_nhds hu)).continuousAt.congr (hw.mono fun x hx => (ht x hx).symm))
  have hm : T 0 ∈ e.source := ht0.symm ▸ e.map_target he.1
  obtain ⟨D,⟨B,hB,hb,hd⟩,heq⟩ := fromTests W hw.self_of_nhds (e ∘ T) (by
    intro n S p y hy hpa hpg
    have hc' : ContinuousAt T (p y) := by rw [hy];exact hc
    apply (he.2 (T ∘ p) y (hc'.comp hpg.cont) (by simpa [hy] using hm)).mp
    exact (hpg.onMap ho (hy.symm ▸ hu) hp).replace
      (Eventually.of_forall fun a => (ht _ (hpa a)).symm))
  let J := fun x => r⁻¹ • D x
  have hj : ContDiffOn ℝ ∞ J B := (contDiffOn_const (c := r⁻¹)).smul hd
  have hJ (x) : r • J x = D x := smul_inv_smul₀ hr.ne' _
  have hj0 : J 0 = 0 := by
    simp [J,heq.self_of_nhds hw.self_of_nhds,ht0,e.right_inv he.1]
  have ha : ∀ᶠ x in 𝓝 (0 : V k), r • J x ∈ e.target ∧ A.split (e.symm (r • J x)).val = f x := by
    filter_upwards [heq,hw,hc.eventually (e.open_source.eventually_mem hm)] with x h w m
    rw [hJ,h w,Function.comp_apply,e.left_inv m,ht _ w]
    exact ⟨e.map_source m,A.split.apply_symm_apply _⟩
  let K := fun x : V k => g (A.split (e.symm (r • x)).val)
  have hk : ContDiffAt ℝ ∞ K (J 0) := by
    rw [hj0]
    have h1 := (show ContDiffAt ℝ ∞ (fun x => (e.symm x).val) (r • (0 : V k)) by
      rw [smul_zero];exact readChart he).comp (0 : V k) ((contDiffAt_const (c := r)).smul (contDiffAt_id (x := (0 : V k))))
    exact (show ContDiffAt ℝ ∞ g (A.split (e.symm (r • (0 : V k))).val) by
      rw [smul_zero,h0];exact hg).comp (0 : V k) (A.split.contDiff.contDiffAt.comp (0 : V k) h1)
  have hD := ((hj.contDiffAt (hB.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have hh : K ∘ J =ᶠ[𝓝 0] id := (ha.and hn).mono fun x hx => by
    simp only [Function.comp_apply,K,hx.1.2,hx.2.2,id]
  have eq := (((hk.differentiableAt (by simp)).hasFDerivAt).comp 0 hD).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : V k)).congr_of_eventuallyEq hh)
  have hi : Function.Injective (fderiv ℝ J 0) := by
    intro x y h
    exact (DFunLike.congr_fun eq x).symm.trans ((congrArg (fderiv ℝ K (J 0)) h).trans
      (DFunLike.congr_fun eq y))
  obtain ⟨L,hL⟩ := invertibleOfInjective _ hi
  have hopen (S : Set (V k)) (hs : S ∈ 𝓝 0) : J '' S ∈ 𝓝 0 := by
    obtain ⟨j,hj',eq',_⟩ := Surgery.Radial.smoothInverse hB hj hb hi
    have hz : j 0 = 0 := by rw [eq',hj0]
    have hm := j.map_source hj'
    rw [hz] at hm
    have hs' : S ∈ 𝓝 (j.symm 0) := by rwa [← hz,j.left_inv hj']
    filter_upwards [j.open_target.mem_nhds hm,(j.symm.continuousAt hm).preimage_mem_nhds hs'] with x hx hy
    exact ⟨j.symm x,hy,by rw [← eq',j.right_inv hx]⟩
  exact ⟨J,hj0,ha,hopen,chartRescale J L hj0 ((hB.eventually_mem hb).mono fun _ hx =>
    hj.contDiffAt (hB.mem_nhds hx)) (by rw [hL];exact hD)⟩

theorem straight : straightType := by
  intro k _ e he
  obtain ⟨A,hA⟩ := orient (e.symm 0) 1 (by norm_num)
  have h0 : A.split (e.symm 0).val = poleChart 0 := by simp [hA,poleChart]
  have hg : ContDiffAt ℝ ∞ (@proj (V k) _ _) (poleChart 0) := by
    exact ((contDiffAt_const.add contDiffAt_fst).inv
      (show 1+(poleChart (0 : V k)).1 ≠ 0 by norm_num [poleChart])).smul contDiffAt_snd
  obtain ⟨J,_,hj,hopen,_,G,F,hi,hg',hf,ht,hs,hd,h⟩ := transition he A poleChart proj
    ⟨univ,isOpen_univ,mem_univ _,poleSmooth.contDiffOn⟩ hg h0
    (Eventually.of_forall fun x => ⟨poleEnergy x,projPole x⟩) 1 one_pos
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (hopen _ (hj.and h))
  have swap (p : ℝ × V k) : Radial.sq p.swap = energy p := add_comm _ _
  have swap' (p : Space k) : energy p.swap = Radial.sq p := add_comm _ _
  have norm (p : ℝ × V k) : ‖A.split.symm p‖^2 = energy p := by
    rw [A.norm,ContinuousLinearEquiv.apply_symm_apply];rfl
  refine ⟨fun v => (G (A.split v)).swap, fun x => A.split.symm (F x.swap),b,hb,?_,?_,?_⟩
  · intro v hv
    have hp : energy (A.split v) ≤ 1 := by
      rw [← norm,ContinuousLinearEquiv.symm_apply_apply];nlinarith [norm_nonneg v]
    have hh : energy (G (A.split v)) ≤ 1 := hg' hp
    have eq : F (G (A.split v)) = A.split v := hi.2 hp
    refine ⟨by rw [swap];exact hh,by simp [eq],?_,?_⟩
    · have d := ((hd _ hp).self_of_nhds.1).comp v A.split.contDiff.contDiffAt
      exact d.snd.prodMk d.fst
    rw [swap]
    constructor
    · intro h'
      exact ht (show energy (A.split v) = 1 by rw [← norm,ContinuousLinearEquiv.symm_apply_apply,h'];norm_num)
    · intro h'
      have hu : energy (F (G (A.split v))) = 1 := hs h'
      rw [eq,← norm,ContinuousLinearEquiv.symm_apply_apply] at hu
      nlinarith [norm_nonneg v]
  · intro x hx
    have hp : energy x.swap ≤ 1 := (swap' x).le.trans hx
    have hh : energy (F x.swap) ≤ 1 := hf hp
    have eq : G (F x.swap) = x.swap := hi.1 hp
    refine ⟨?_,by simp [eq],?_⟩
    · nlinarith [norm (F x.swap)]
    · exact A.split.symm.contDiff.contDiffAt.comp x
        (((hd _ hp).self_of_nhds.2).comp x (contDiffAt_snd.prodMk contDiffAt_fst))
  · intro x hx
    obtain ⟨y,⟨⟨_,heq⟩,hfx⟩,rfl⟩ := hb' (show x ∈ closedBall (0 : V k) b by simpa)
    rw [one_smul] at heq
    dsimp only
    rw [heq,hfx];rfl

theorem fill : fillType := composeFill straight
open AttachTransport SmoothManifolds
universe u
variable {d : ℕ} {M : Closed.{u} d}

lemma chain {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {i j l : ℕ} {a b c : ModelKind} {R : Manifold i a X} {S : Manifold j b Y}
    {T : Manifold l c Z} {f : X → Y} {g : Y → Z}
    (hf : IsDiffeomorphism R S f) (hg : IsDiffeomorphism S T g) :
    IsDiffeomorphism R T (g ∘ f) := by
  obtain ⟨hf,F,hF,h1,h2⟩ := hf
  obtain ⟨hg,G,hG,h3,h4⟩ := hg
  exact ⟨manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 f g hf hg,
    F ∘ G,manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 G F hG hF,
    h3.comp h1,h4.comp h2⟩

lemma transTrace {N F D : Framing M (k+1) q} (h : SameTrace N F) (h' : SameTrace F D) :
    SameTrace N D := by
  intro P C T
  obtain ⟨Q,E,U,G,g,hG,hg,ho,ε,hε,he⟩ := h T
  obtain ⟨R,L,V,H,f,hH,hf,ho',δ,hδ,hd⟩ := h' U
  refine ⟨R,L,V,H ∘ G,f ∘ g,chain hG hH,chain hg hf,?_,min ε δ,lt_min hε hδ,?_⟩
  · rw [Function.comp_assoc,ho,← Function.comp_assoc,ho',Function.comp_assoc]
  · intro x s hs
    rw [Function.comp_apply,he x s (lt_min_iff.mp hs).1,hd x s (lt_min_iff.mp hs).2]

lemma byPath (A : unitInterval → Framing M (k+1) q) (ha : Isotopy A)
    (F : Framing M (k+1) q) (R : Change (k+1) q)
    (h : ∀ p, (A 1).a p = F.a (R.foot p)) : SameTrace (A 0) F := by
  intro P C T
  obtain ⟨Q,D,S,G,g,hg,hg',hout,_,hf⟩ := Surgery.traceAttachment A ha T F R h
  exact ⟨Q,D,S,G,g,hg,hg',hout,hf⟩

def turn (Q : V q ≃ₗᵢ[ℝ] V q) : Disk q ≃ₜ Disk q :=
  Q.toHomeomorph.subtype (fun z => show ‖z‖ ≤ 1 ↔ ‖Q z‖ ≤ 1 by rw [Q.norm_map])

lemma rotGerm {m} {s : Set (ModelData.Euclidean m)} {x : s}
    {p : s → V k × V q} (Q : V q ≃ₗᵢ[ℝ] V q) :
    Germ x p ↔ Germ x (fun y => ((p y).1,Q (p y).2)) := by
  constructor
  · intro h
    exact h.fst.pair (h.snd.map Q Q.toContinuousLinearEquiv.contDiff)
  · intro h
    exact (h.fst.pair (h.snd.map Q.symm Q.symm.toContinuousLinearEquiv.contDiff)).replace
      (Eventually.of_forall fun y => Prod.ext rfl (Q.symm_apply_apply _))

def rotate (k : ℕ) (Q : V q ≃ₗᵢ[ℝ] V q) : Change k q where
  block := (Homeomorph.refl _).prodCongr (turn Q)
  foot := (Homeomorph.refl _).prodCongr (turn Q)
  blockSmooth := fun _ _ _ p x _ => rotGerm (p := fun y => ((p y).1.val,(p y).2.val)) Q
  footSmooth := fun _ _ _ p x _ => rotGerm (p := fun y => ((p y).1.val,(p y).2.val)) Q
  onWall _ := rfl
  onFree p := by change ‖Q p.2.val‖ = 1 ↔ _; rw [Q.norm_map];rfl

lemma onLocal {m} {s : Set (ModelData.Euclidean m)} {x : s}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : s → E} (h : Germ x p) (f : E → F)
    (hf : ∀ᶠ y in 𝓝 (p x), ContDiffAt ℝ ∞ f y) : Germ x (f ∘ p) :=
  h.onMap isOpen_interior (mem_interior_iff_mem_nhds.mpr hf)
    (fun y hy => (show ContDiffAt ℝ ∞ f y from interior_subset hy).contDiffWithinAt)

lemma recoverGerm {m} {s : Set (ModelData.Euclidean m)} {x : s}
    {p : s → V q} (hc : ContinuousAt p x) (f : V q → V q)
    (hf : ∀ᶠ y in 𝓝 (p x), ContDiffAt ℝ ∞ f y)
    (hi : Function.Injective (fderiv ℝ f (p x))) (h : Germ x (f ∘ p)) : Germ x p := by
  let U := interior {y | ContDiffAt ℝ ∞ f y}
  have hu : p x ∈ U := mem_interior_iff_mem_nhds.mpr hf
  have hd : ContDiffOn ℝ ∞ f U :=
    fun y hy => (show ContDiffAt ℝ ∞ f y from interior_subset hy).contDiffWithinAt
  obtain ⟨j,hj,he,hg⟩ := Surgery.Radial.smoothInverse isOpen_interior hd hu hi
  rw [← he] at h
  exact (h.onMap j.open_target (j.map_source hj) hg).replace
    ((hc.eventually (j.open_source.eventually_mem hj)).mono fun y hy => j.left_inv hy)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- Run the chart deformation backwards on every smaller disk. First
shrink the framing and absorb the orthogonal endpoint by a marked
change of the entire handle. Then transport along the reversed path. -/
lemma restrictPath (N : Framing M (k+1) q) (J : V q → V q) (hJ : Deformation J 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ b →
      (∀ z : Disk q, ‖J (δ • z.val)‖ ≤ 1) ∧
      ∃ F : Framing M (k+1) q, SameTrace N F ∧
        ∀ p, F.a p = N.a (p.1,disk (J (δ • p.2.val))) := by
  obtain ⟨Q,r,H,_,hr,hu,hH,he,_⟩ := hJ
  refine ⟨r/2,by positivity,?_⟩
  intro δ hδ hd
  have hm (z : Disk q) : δ • z.val ∈ ball (0 : V q) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (mul_le_of_le_one_right hδ.le z.property).trans_lt (by linarith)
  let u (t : unitInterval) := 1-t.val
  have ht (t : unitInterval) : u t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  let m (t : unitInterval) (p : Wall (k+1) q) : Wall (k+1) q :=
    (p.1,disk (H (u t,δ • p.2.val)))
  have bound (t : unitInterval) (z : Disk q) : ‖H (u t,δ • z.val)‖ ≤ 1 := by
    simpa only [mem_ball,dist_zero_right] using
      (show dist (H (u t,δ • z.val)) 0 ≤ 1 from
        (mem_ball.mp ((hH _ (ht t)).2.2 _ (hm z)).1).le)
  have mv (t p) : (m t p).2.val = H (u t,δ • p.2.val) := by
    simp [m,disk,bound]
  have emb (t) : IsEmbedding (m t) := by
    have hc : Continuous (m t) := by
      refine continuous_fst.prodMk (IsInducing.subtypeVal.continuous_iff.mpr ?_)
      change Continuous (fun p => (m t p).2.val)
      simp_rw [mv]
      apply continuous_iff_continuousAt.mpr
      intro p
      have cc : ContinuousAt (fun z : Wall (k+1) q => (u t,δ • z.2.val)) p := by fun_prop
      have ct := ((hH _ (ht t)).2.2 _ (hm p.2)).2.1.self_of_nhds.continuousAt.comp (f := fun z : Wall (k+1) q => (u t,δ • z.2.val)) cc
      exact ct
    refine (hc.isClosedEmbedding ?_).isEmbedding
    intro p z h
    have eq := congrArg (fun y : Wall (k+1) q => y.2.val) h
    simp only [mv] at eq
    have heq := congrArg (fun y : Wall (k+1) q => y.1) h
    exact Prod.ext heq (Subtype.ext (smul_right_injective _ hδ.ne'
      ((hH _ (ht t)).2.1 (hm p.2) (hm z.2) eq)))
  have move {n} {s : Set (ModelData.Euclidean n)} {x : s}
      (T : s → unitInterval) (p : s → Wall (k+1) q)
      (hT : Germ x (fun y => (T y).val))
      (hp : Germ x (fun y => ((p y).1.val,(p y).2.val))) :
      Germ x (fun y => ((m (T y) (p y)).1.val,(m (T y) (p y)).2.val)) := by
    have h1 := hT.map (fun t => 1-t) (contDiff_const.sub contDiff_id)
    have h2 := hp.snd.map (fun z => δ • z) ((contDiff_const (c := δ)).smul contDiff_id)
    exact hp.fst.pair ((onLocal (h1.pair h2) H
      ((hH _ (ht (T x))).2.2 _ (hm (p x).2)).2.1).replace
        (Eventually.of_forall fun y => (mv _ _).symm))
  let A : unitInterval → Framing M (k+1) q := fun t =>
    { dim := N.dim
      a := N.a ∘ m t
      emb := N.emb.comp (emb t)
      smooth := by
        intro _ n s p x _
        refine Iff.trans ?_ (N.smooth _ n s (m t ∘ p) x rfl)
        constructor
        · intro hp
          exact move (fun _ => t) p ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,
            contDiffOn_const,EventuallyEq.rfl⟩ hp
        intro hg
        have h : Germ x (fun y => ((m t (p y)).1.val,(m t (p y)).2.val)) := hg
        have hc : ContinuousAt p x := (emb t).isInducing.continuousAt_iff.mpr
          (N.emb.isInducing.continuousAt_iff.mpr ((N.smooth _ n s (m t ∘ p) x rfl).mp hg).1)
        have hz : ContinuousAt (fun y => δ • (p y).2.val) x :=
          (continuousAt_const (y := δ)).smul (continuous_subtype_val.continuousAt.comp hc.snd)
        have aux := ((hH _ (ht t)).2.2 _ (hm (p x).2)).2
        have recov := recoverGerm hz (fun z => H (u t,z))
          (((continuousAt_const.prodMk continuousAt_id).eventually aux.1).mono
            fun a ha => ha.comp a (contDiffAt_const.prodMk contDiffAt_id))
          aux.2.1 (h.snd.replace (Eventually.of_forall fun y => mv _ _))
        exact h.fst.pair ((recov.map (fun z => δ⁻¹ • z)
          ((contDiff_const (c := δ⁻¹)).smul contDiff_id)).replace
            (Eventually.of_forall fun y => inv_smul_smul₀ hδ.ne' _)) }
  have ha : Isotopy A := by
    intro n s p x hp
    have h : Germ x (fun y => ((p y).1.val,(p y).2.1.val,(p y).2.2.val)) := hp
    exact (N.smooth _ n s (fun y => m (p y).1 (p y).2) x rfl).mp
      (move _ _ h.fst h.snd)
  have hu1 : u 1 = 0 := by simp [u]
  refine ⟨fun z => by rw [← (he _ (hm z)).1,← hu1];exact bound _ _,A 1,?_,?_⟩
  · obtain ⟨D,hD,h0,hE⟩ := Surgery.shrinkAttachment N δ hδ (by linarith)
    rw [← h0]
    refine transTrace (byPath D hD (A 0) (rotate _ Q.symm) ?_)
      (byPath A ha (A 1) (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun p => rfl))
    intro p
    obtain ⟨z,hz,hp⟩ := hE 1 p
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add] at hz
    rw [hp]
    apply congrArg N.a
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [mv,show u 0 = 1 by simp [u],(he _ (hm _)).2,hz]
    change δ • p.2.val = Q (δ • Q.symm p.2.val)
    rw [map_smul,Q.apply_symm_apply]
  · intro p
    change N.a (m 1 p) = _
    simp only [m,hu1,(he _ (hm _)).1]

theorem labels : labelsType.{u} := by
  intro d k q _ _ L M a B N e j r h hj hr patch
  obtain ⟨A,hA⟩ := orient (j.symm 0) (-1) (by norm_num)
  let f : V q → ℝ × V q := fun z => (-Real.sqrt (1-‖z‖^2),z)
  have hpos {z : V q} (hz : z ∈ ball (0 : V q) 1) : 0 < 1-‖z‖^2 := by
    rw [mem_ball,dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  have hf : NearSmooth f := by
    refine ⟨ball 0 1,isOpen_ball,mem_ball_self one_pos,?_⟩
    exact (((contDiffOn_const.sub (contDiffOn_id.norm_sq ℝ)).sqrt
      (fun _ hz => (hpos hz).ne')).neg).prodMk contDiffOn_id
  have hn : ∀ᶠ z in 𝓝 (0 : V q), energy (f z) = 1 ∧ (f z).2 = z := by
    filter_upwards [ball_mem_nhds (0 : V q) one_pos] with z hz
    refine ⟨?_,rfl⟩
    simp only [energy,f,neg_sq,Real.sq_sqrt (hpos hz).le]
    ring
  obtain ⟨J,h0,hJ,_,hd,_⟩ := transition hj A f Prod.snd hf contDiffAt_snd
    (by simp [hA,f]) hn r hr
  obtain ⟨s,hs,hS⟩ := nhds_basis_closedBall.mem_iff.mp hJ
  obtain ⟨b,hb,hb'⟩ := restrictPath N J (hd 1 one_pos)
  refine ⟨A,J,min b (min s (1/8)),hA,h0,lt_min hb (lt_min hs (by norm_num)),
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),?_⟩
  intro δ hδ hle
  obtain ⟨hu,F,htr,hF⟩ := hb' δ hδ (hle.trans (min_le_left _ _))
  refine ⟨F,htr,hF,?_⟩
  intro w z x hx y
  have hz : δ • z.val ∈ closedBall (0 : V q) s := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (mul_le_of_le_one_right hδ.le z.property).trans
      (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he := (hS hz).2
  rw [hF,(patch.2.2.2 x hx).2]
  have hv : (disk (J (δ • z.val))).val = J (δ • z.val) := by simp [disk,hu]
  rw [hv]
  exact and_congr_right fun _ => ⟨fun hy => by rw [hy];exact he,
    fun hy => Subtype.ext (A.split.injective (hy.trans he.symm))⟩


/- The closed coordinate disk covers precisely all meridians up to the
specified angle, including both directions in dimension one. -/
open Real in
theorem polarImage [NeZero k] {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (hu : A < π)
    (P : V k → Space k) (R : Space k → ℝ)
    (he : ∀ x, ‖x‖ ≤ a → P x =
      ray (north ((sin A / (1+cos A) / a) • x)) (R (north ((sin A / (1+cos A) / a) • x)))) :
    P '' closedBall 0 a =
      {p | ∃ θ : V k, ‖θ‖ = 1 ∧ ∃ s ∈ Icc 0 A, p = ray (meridian θ s) (R (meridian θ s))} := by
  let l := fun s => sin s / (1+cos s)
  have pos (s) (hs : s ∈ Icc 0 A) : 0 < 1+cos s := by
    have h := cos_lt_cos_of_nonneg_of_le_pi hs.1 le_rfl (hs.2.trans_lt hu)
    rw [cos_pi] at h
    linarith
  have nonneg (s) (hs : s ∈ Icc 0 A) : 0 ≤ l s :=
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans hu.le)) (pos _ hs).le
  have hc : ContinuousOn l (Icc 0 A) := continuous_sin.continuousOn.div
    (continuous_const.add continuous_cos).continuousOn fun _ h => (pos _ h).ne'
  have hp : 0 < l A := div_pos (sin_pos_of_pos_of_lt_pi hA hu) (pos _ ⟨hA.le,le_rfl⟩)
  have em (θ : V k) (hθ : ‖θ‖ = 1) (s) (hs : s ∈ Icc 0 A) :
      north (l s • θ) = meridian θ s := by
    rcases hs.1.eq_or_lt with h|h
    · subst s; simp [l,north,poleChart,meridian]
    exact edge_eq h (hs.2.trans_lt hu) θ hθ
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hx
    obtain ⟨θ,hθ,eq⟩ : ∃ θ : V k, ‖θ‖ = 1 ∧ ‖x‖ • θ = x := by
      by_cases hz : x = 0
      · obtain ⟨θ,hθ⟩ := exists_norm_eq (V k) (show (0:ℝ) ≤ 1 from zero_le_one)
        exact ⟨θ,hθ,by simp [hz]⟩
      have h := norm_pos_iff.mpr hz
      exact ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne'],
        smul_inv_smul₀ h.ne' _⟩
    obtain ⟨s,hs,eqs⟩ := intermediate_value_Icc hA.le hc
      (show l A / a * ‖x‖ ∈ Icc (l 0) (l A) from ⟨by rw [show l 0 = 0 by simp [l]]; exact mul_nonneg (div_pos hp ha).le (norm_nonneg _),
        (mul_le_mul_of_nonneg_left hx (div_pos hp ha).le).trans_eq (div_mul_cancel₀ _ ha.ne')⟩)
    refine ⟨θ,hθ,s,hs,?_⟩
    have hm := em θ hθ s hs
    rw [eqs,mul_smul,eq] at hm
    rw [he _ hx,← hm]
  · rintro ⟨θ,hθ,s,hs,rfl⟩
    have el (u) (h : u ∈ Icc 0 A) : l u ^ 2 = (1-cos u)/(1+cos u) := by
      have := pos u h
      unfold l
      field_simp
      nlinarith [sin_sq_add_cos_sq u]
    have hA' : A ∈ Icc 0 A := ⟨hA.le,le_rfl⟩
    have hle : l s ≤ l A := by
      have hh : l s ^ 2 ≤ l A ^ 2 := by
        rw [el _ hs,el _ hA',div_le_div_iff₀ (pos _ hs) (pos _ hA')]
        nlinarith [cos_le_cos_of_nonneg_of_le_pi hs.1 hu.le hs.2]
      nlinarith [nonneg s hs]
    let x := (l s / l A * a) • θ
    have hx : ‖x‖ ≤ a := by
      unfold x
      rw [norm_smul,hθ,mul_one,Real.norm_of_nonneg
        (mul_nonneg (div_nonneg (nonneg _ hs) hp.le) ha.le)]
      exact mul_le_of_le_one_left ha.le ((div_le_one hp).mpr hle)
    refine ⟨x,by simpa using hx,?_⟩
    have eq : (l A / a) • x = l s • θ := by
      unfold x
      rw [smul_smul,show l A / a * (l s / l A * a) = l s by field_simp]
    rw [he _ hx,← em _ hθ _ hs,← eq]

end JointTopology.FramedPolar
