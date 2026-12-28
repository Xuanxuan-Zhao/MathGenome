import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstRelative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Marking
open HandleData SurgeryData FirstChart FramedExpansion RimData Set Filter Topology
open CancelData (Point Width P Y H)

open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  (p : Prepared J N) (e : Width)

def ell (x : Point k q) := -x.2.1 - P x
def base (z : V q) := 3 - Real.sqrt (1 - ‖z‖^2)
def normal (r : DRound.Rounding) (e : Width) (t : ℝ) :=
  -((r e.val e.property).choose t + t)/2
def sheet (z : V q) (v : ℝ) := 3 - Real.sqrt (1 - ‖z‖^2 - v)

/-- Squared radial conversion factor from extended free coordinates to X.
The correction vanishes on the entire free tail, including the pole. -/
def factor (r : DRound.Rounding) (e : Width) (z : V q) (t : ℝ) :=
  let v := normal r e t
  base z * (1 + (sheet z v - base z + v) / max 1 (base z + t))

omit [NeZero q] in
lemma base_ge (z : V q) : 2 ≤ base z := by
  unfold base
  have h : Real.sqrt (1 - ‖z‖^2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith [sq_nonneg ‖z‖]⟩
  linarith

lemma normal_free (r : DRound.Rounding) {t : ℝ} (ht : t ≤ -e.val) :
    normal r e t = 0 := by
  unfold normal
  rw [((r e.val e.property).choose_spec.2.2.1 t).2.2.2 (by linarith [neg_le_abs t]),
    abs_of_neg (by linarith [e.property] : t < 0)]
  ring

omit [NeZero q] in
lemma factor_free (r : DRound.Rounding) (z : V q) {t : ℝ} (ht : t ≤ -e.val) :
    factor r e z t = base z := by
  simp [factor,normal_free e r ht,sheet,base]

lemma normal_eq {r : DRound.Rounding} {x : Point k q} (hx : H r e x = 0) :
    normal r e (ell x) = P x := by
  unfold H CancelData.M DRound.smoothMax at hx
  unfold normal ell
  change (-x.2.1 + P x + (r e.val e.property).choose (-x.2.1 - P x)) / 2 = 0 at hx
  generalize (r e.val e.property).choose (-x.2.1 - P x) = b at *
  linarith

lemma sheet_eq {x : Point k q} (hy : Y x ≤ 3) :
    sheet x.2.2 (P x) = Y x := by
  unfold sheet
  rw [show 1 - ‖x.2.2‖^2 - P x = (Y x - 3)^2 by unfold P; ring,
    Real.sqrt_sq_eq_abs,abs_of_nonpos (by linarith : Y x - 3 ≤ 0)]
  ring

structure Inner (x : Point k q) : Prop where
  label : ‖x.2.2‖ < p.ρ
  inner : Y x ≤ 3
  face : H p.r e x = 0
  cut : ell x ≤ p.σ

variable {p e} {x : Point k q}
lemma Inner.bounds (h : Inner p e x) (he : e.val ≤ p.w.val) :
    0 < factor p.r e x.2.2 (ell x) ∧
    factor p.r e x.2.2 (ell x) * (base x.2.2 + ell x) = base x.2.2 * ‖x.1‖^2 := by
  have hn := normal_eq e h.face
  have hs := sheet_eq h.inner
  have hb := base_ge x.2.2
  by_cases ht : ell x ≤ -e.val
  · rw [factor_free e p.r _ ht]
    rw [normal_free e p.r ht] at hn
    rw [← hn] at hs
    simp only [sheet,sub_zero] at hs
    have hd : base x.2.2 = Y x := hs
    exact ⟨by linarith,congrArg (base x.2.2 * ·) (by rw [hd]; unfold ell Y; linarith)⟩
  have hd : 1 < base x.2.2 + ell x := by linarith [p.cut,p.small]
  have hm : factor p.r e x.2.2 (ell x) * (base x.2.2 + ell x) = base x.2.2 * ‖x.1‖^2 := by
    simp only [factor,hn,hs,max_eq_right hd.le]
    field_simp [show 0 < base x.2.2 + ell x by linarith]
    unfold ell Y
    ring
  refine ⟨?_,hm⟩
  have hv : -(1/2:ℝ) < P x := by
    rw [← hn,normal]
    have ha := ((p.r e.val e.property).choose_spec.2.2.1 (ell x)).2.1
    rcases le_total 0 (ell x) with ht'|ht'
    · rw [abs_of_nonneg ht'] at ha
      linarith [h.cut,p.small,p.cut]
    rw [abs_of_nonpos ht'] at ha
    linarith [p.small,p.cut]
  have hy : 1 < Y x := by
    have h1 := sq_nonneg ‖x.2.2‖
    unfold P at hv
    nlinarith [sq_nonneg (Y x - 1)]
  have hx : 0 < ‖x.1‖^2 := by
    unfold ell at ht
    unfold Y at hy
    linarith [p.cut,p.small]
  exact pos_of_mul_pos_left (hm.symm ▸ mul_pos (by linarith : 0 < base x.2.2) hx :
    0 < factor p.r e x.2.2 (ell x) * (base x.2.2 + ell x)) (by linarith)

def tag (p : Prepared J N) (z : V q) :=
  p.axes.split.symm (-Real.sqrt (1 - ‖z‖^2),z)
def coord (p : Prepared J N) (e : Width) (x : Point k q) :=
  (tag p x.2.2,(Real.sqrt (factor p.r e x.2.2 (ell x)))⁻¹ • x.1)

lemma Inner.length (h : Inner p e x) (he : e.val ≤ p.w.val) :
    base x.2.2 * (‖(coord p e x).2‖^2 - 1) = ell x := by
  obtain ⟨hf,hm⟩ := h.bounds he
  simp only [coord,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt hf.le]
  field_simp
  linarith

lemma tag_split (p : Prepared J N) (z : V q) :
    p.axes.split (tag p z) = (-Real.sqrt (1 - ‖z‖^2),z) :=
  p.axes.split.apply_symm_apply _

lemma Inner.exists_axial (h : Inner p e x) (he : e.val ≤ p.w.val) :
    ∃ y, p.axial x y := by
  have ht := p.axes.norm (tag p x.2.2)
  rw [tag_split] at ht
  have hz0 : 0 < 1 - ‖x.2.2‖^2 := by nlinarith [h.label,p.rhoSmall,norm_nonneg x.2.2]
  simp only [neg_sq,Real.sq_sqrt hz0.le] at ht
  let y : Sphere (q+1) := ⟨tag p x.2.2,by nlinarith [norm_nonneg (tag p x.2.2)]⟩
  have hy : p.axes.split y.val = _ := tag_split p x.2.2
  have hd : p.D y.val = base x.2.2 := by
    let z : Disk q := ⟨p.ρ⁻¹ • x.2.2,by
      have hp := p.δ.property.1.trans p.margin
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
      exact h.label.le⟩
    have hz : p.ρ • z.val = x.2.2 := smul_inv_smul₀ (p.δ.property.1.trans p.margin).ne' _
    obtain ⟨v,_,_,hv,hD,_⟩ := p.central z 0 (by simp; exact (p.pos.trans p.gap).le)
    rw [hz] at hv hD
    rw [show y.val = v.1.val from p.axes.split.injective (hy.trans hv.symm)]
    exact hD
  have hb := base_ge x.2.2
  have hl := h.length he
  have hu : ‖(coord p e x).2‖ < p.b := by
    by_contra! hn
    have hm : p.b^2 ≤ ‖(coord p e x).2‖^2 := by nlinarith [p.hb]
    nlinarith [mul_nonneg (show 0 ≤ base x.2.2 - 1 by linarith)
      (show 0 ≤ ‖(coord p e x).2‖^2 - 1 by nlinarith [p.hb]),p.edgeRoom,h.cut]
  let v : Wide (q+1) k p.b := (y,⟨_,hu.le⟩)
  refine ⟨p.j v,v,rfl,hu,hy,hd,⟨_,inv_pos.mpr (Real.sqrt_pos.mpr (h.bounds he).1),rfl⟩,?_⟩
  change p.D y.val * (‖(coord p e x).2‖^2 - 1) = ell x
  rwa [hd]

def readCoord (p : Prepared J N) (e : Width) (v : V (q+1) × V k) : Point k q :=
  let z := (p.axes.split v.1).2
  let t := p.D v.1 * (‖v.2‖^2 - 1)
  let u := normal p.r e t
  (Real.sqrt (factor p.r e z t) • v.2,-t-u,z)

lemma Inner.coord_eq (h : Inner p e x) (he : e.val ≤ p.w.val)
    {v : Wide (q+1) k p.b}
    (hv : p.axes.split v.1.val = (-Real.sqrt (1-‖x.2.2‖^2),x.2.2))
    (hd : p.D v.1.val = base x.2.2)
    (ht : ∃ t : ℝ, 0 < t ∧ v.2.val = t • x.1)
    (hl : long p.D v.1 v.2.val = ell x) :
    coord p e x = (v.1.val,v.2.val) := by
  refine Prod.ext (p.axes.split.injective ((tag_split p _).trans hv.symm)) ?_
  unfold long at hl
  rw [hd] at hl
  have hm := mul_left_cancel₀ (show base x.2.2 ≠ 0 by linarith [base_ge x.2.2])
    ((h.length he).trans hl.symm)
  obtain ⟨t,ht,htv⟩ := ht
  have hn : ‖(coord p e x).2‖ = ‖v.2.val‖ := by
    nlinarith [norm_nonneg (coord p e x).2,norm_nonneg v.2.val]
  have hf := inv_pos.mpr (Real.sqrt_pos.mpr (h.bounds he).1)
  simp only [coord,htv,norm_smul,Real.norm_eq_abs,abs_of_pos hf,abs_of_pos ht] at hn ⊢
  by_cases hx : x.1 = 0
  · simp [hx]
  rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hn]

lemma Inner.recover (h : Inner p e x) (he : e.val ≤ p.w.val) :
    readCoord p e (coord p e x) = x := by
  obtain ⟨_,v,_,_,hv,hd,ht,hl⟩ := h.exists_axial he
  have hc := h.coord_eq he hv hd ht hl
  unfold readCoord
  rw [hc]
  simp only [hv,show p.D v.1.val * (‖v.2.val‖^2 - 1) = ell x from hl,normal_eq e h.face]
  rw [← show (coord p e x).2 = v.2.val from congrArg Prod.snd hc]
  exact Prod.ext (smul_inv_smul₀ (Real.sqrt_pos.mpr (h.bounds he).1).ne' x.1) (Prod.ext (by simp [ell]) rfl)

def safe (r : DRound.Rounding) (e : Width) : Set (V q × ℝ) :=
  {w | 0 < 1 - ‖w.1‖^2 ∧ 0 < factor r e w.1 w.2}

lemma normal_nonpos (r : DRound.Rounding) (e : Width) (t : ℝ) :
    normal r e t ≤ 0 := by
  unfold normal
  linarith [((r e.val e.property).choose_spec.2.2.1 t).1,neg_le_abs t]

lemma smoothNormal (r : DRound.Rounding) (e : Width) :
    ContDiff ℝ ∞ (normal r e) :=
  (( (r e.val e.property).choose_spec.1.add contDiff_id).neg).div_const _

omit [NeZero q] in
lemma safe_open (r : DRound.Rounding) (e : Width) :
    IsOpen (safe (q := q) r e) := by
  have hn := (smoothNormal r e).continuous
  have hc : Continuous (fun w : V q × ℝ => factor r e w.1 w.2) := by
    unfold factor sheet base
    fun_prop (disch := intro y; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  exact (isOpen_lt continuous_const (show Continuous (fun w : V q × ℝ => 1 - ‖w.1‖^2) by fun_prop)).inter (isOpen_lt continuous_const hc)

omit [NeZero q] in
lemma smoothFactor (r : DRound.Rounding) (he : e.val < 1) (w : V q × ℝ)
    (hw : w ∈ safe r e) : ContDiffAt ℝ ∞ (Function.uncurry (factor r e)) w := by
  have hz : ContDiffAt ℝ ∞ (fun w : V q × ℝ => 1 - ‖w.1‖^2) w :=
    contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)
  have hb : ContDiffAt ℝ ∞ (fun w : V q × ℝ => base w.1) w :=
    contDiffAt_const.sub (hz.sqrt hw.1.ne')
  by_cases ht : w.2 < -e.val
  · refine hb.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    exact factor_free e r y.1 (le_of_lt hy)
  have hn := (smoothNormal r e).contDiffAt.comp w contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun w : V q × ℝ => sheet w.1 (normal r e w.2)) w :=
    contDiffAt_const.sub ((hz.sub hn).sqrt (show 1 - ‖w.1‖^2 - normal r e w.2 ≠ 0 by
      linarith [hw.1,normal_nonpos r e w.2]))
  have hu : 1 < base w.1 + w.2 := by linarith [base_ge w.1]
  have hd := hb.add contDiffAt_snd
  refine (hb.mul (contDiffAt_const (c := (1:ℝ)) |>.add (((hs.sub hb).add hn).div hd
    (show base w.1 + w.2 ≠ 0 by linarith)))).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hu)] with y hy
  simp only [Function.uncurry,factor,max_eq_right (show 1 ≤ base y.1 + y.2 from le_of_lt hy),
    Function.comp_apply,Pi.div_apply]

lemma Inner.safe (h : Inner p e x) (he : e.val ≤ p.w.val) :
    (x.2.2,ell x) ∈ Marking.safe p.r e := by
  exact ⟨by nlinarith [h.label,p.rhoSmall,norm_nonneg x.2.2],(h.bounds he).1⟩

def forwardArgs (x : Point k q) := (x.2.2,ell x)
def reverseArgs (p : Prepared J N) (v : V (q+1) × V k) :=
  ((p.axes.split v.1).2,p.D v.1 * (‖v.2‖^2 - 1))

lemma smoothForward : ContDiff ℝ ∞ (@forwardArgs k q _ _) := by
  have hy : ContDiff ℝ ∞ (@Y k q _ _) := (contDiff_fst.norm_sq ℝ).add contDiff_snd.fst
  exact contDiff_snd.snd.prodMk (contDiff_snd.fst.neg.sub
    ((contDiff_const.sub ((hy.sub contDiff_const).pow 2)).sub (contDiff_snd.snd.norm_sq ℝ)))

lemma smoothReverse (p : Prepared J N) : ContDiff ℝ ∞ (reverseArgs p) :=
  (p.axes.split.contDiff.comp contDiff_fst).snd.prodMk
    ((p.smooth.comp contDiff_fst).mul ((contDiff_snd.norm_sq ℝ).sub contDiff_const))

lemma smoothCoord (he : e.val ≤ p.w.val) :
    ContDiffOn ℝ ∞ (coord p e) (forwardArgs ⁻¹' safe p.r e) := by
  intro y hy
  have hs : forwardArgs y ∈ safe p.r e := hy
  have hf := (smoothFactor p.r (by linarith [p.cut,p.small] : e.val < 1) _ hs).comp y
    smoothForward.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun x : Point k q => tag p x.2.2) y :=
    p.axes.split.symm.contDiff.contDiffAt.comp y
      (((contDiffAt_const.sub (contDiffAt_snd.snd.norm_sq ℝ)).sqrt hs.1.ne').neg.prodMk
        contDiffAt_snd.snd)
  exact (ht.prodMk (((hf.sqrt hs.2.ne').inv (Real.sqrt_pos.mpr hs.2).ne').smul
    contDiffAt_fst)).contDiffWithinAt

lemma smoothRead (he : e.val ≤ p.w.val) :
    ContDiffOn ℝ ∞ (readCoord p e) (reverseArgs p ⁻¹' safe p.r e) := by
  intro v hv
  have hs : reverseArgs p v ∈ safe p.r e := hv
  have ha := (smoothReverse p).contDiffAt (x := v)
  have hf := (smoothFactor p.r (by linarith [p.cut,p.small] : e.val < 1) _ hs).comp v ha
  have hn := (smoothNormal p.r e).contDiffAt.comp v ha.snd
  exact (((hf.sqrt hs.2.ne').smul contDiffAt_snd).prodMk
    ((ha.snd.neg.sub hn).prodMk ha.fst)).contDiffWithinAt

def patch (p : Prepared J N) (e : Width) := {x | Inner p e x}

lemma marked_lift (he : e.val ≤ p.w.val) (x : patch p e) :
    ∃ v : Wide (q+1) k p.b, coord p e x.val = (v.1.val,v.2.val) ∧ p.axial x.val (p.j v) ∧
    reverseArgs p (coord p e x.val) = forwardArgs x.val := by
  have h : Inner p e x.val := x.property
  obtain ⟨_,v,_,hu,hv,hd,ht,hl⟩ := h.exists_axial he
  have hc := h.coord_eq he hv hd ht hl
  refine ⟨v,hc,⟨v,rfl,hu,hv,hd,ht,hl⟩,?_⟩
  rw [hc]
  exact Prod.ext (by simp [reverseArgs,forwardArgs,hv]) hl

def lift (he : e.val ≤ p.w.val) (x : patch p e) := (marked_lift he x).choose
def mark (he : e.val ≤ p.w.val) (x : patch p e) := p.j (lift he x)

theorem mark_iff (he : e.val ≤ p.w.val) (x : patch p e) (y : M.X) :
    mark he x = y ↔ p.axial x.val y := by
  constructor
  · rintro rfl
    exact (marked_lift he x).choose_spec.2.1
  rintro ⟨v,rfl,_,hv,hd,ht,hl⟩
  have h : Inner p e x.val := x.property
  have hm : ((lift he x).1.val,(lift he x).2.val) = (v.1.val,v.2.val) :=
    (marked_lift he x).choose_spec.1.symm.trans (h.coord_eq he hv hd ht hl)
  exact congrArg p.j (Prod.ext (Subtype.ext (congrArg Prod.fst hm))
    (Subtype.ext (congrArg Prod.snd hm)))

theorem mark_test (he : e.val ≤ p.w.val) (x : patch p e) :
    matchesAt (ambient Subtype.val) (charts M.smooth) (mark he) x := by
  intro n s f z hz
  have hx : Inner p e (f z).val := (f z).property
  refine Iff.trans ?_ (p.full.2 (lift he (f z)) n s (lift he ∘ f) z rfl)
  change _ ↔ ambient (fun t => ((lift he t).1.val,(lift he t).2.val)) s f z
  have hc : (fun t => ((lift he t).1.val,(lift he t).2.val)) =
      coord p e ∘ Subtype.val :=
    funext fun t => (marked_lift he t).choose_spec.1.symm
  rw [hc]
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h ((safe_open p.r e).preimage smoothForward.continuous)
      (hx.safe he) (smoothCoord he)
  intro h
  have hm : reverseArgs p (coord p e (f z).val) ∈ safe p.r e := by
    rw [(marked_lift he (f z)).choose_spec.2.2]
    exact hx.safe he
  have hr := Surgery.Radial.ambient_comp h
    ((safe_open p.r e).preimage (smoothReverse p).continuous) hm (smoothRead he)
  have hi : readCoord p e ∘ coord p e ∘ (Subtype.val : patch p e → Point k q) =
      Subtype.val := funext fun t => Inner.recover t.property he
  rwa [hi] at hr

theorem mark_embedding (he : e.val ≤ p.w.val) : IsEmbedding (mark he) := by
  have hc : Continuous (fun x : patch p e => coord p e x.val) :=
    (smoothCoord he).continuousOn.comp_continuous continuous_subtype_val
      (fun t => Inner.safe t.property he)
  have hi : IsEmbedding (fun x : patch p e => coord p e x.val) := by
    let U := reverseArgs p ⁻¹' safe (q := q) p.r e
    let f : patch p e → U := fun t => ⟨coord p e t.val,by
      change reverseArgs p (coord p e t.val) ∈ safe p.r e
      rw [(marked_lift he t).choose_spec.2.2]
      exact Inner.safe t.property he⟩
    have hf : Continuous f := hc.subtype_mk _
    have hg : IsEmbedding f := by
      refine IsEmbedding.of_comp hf (smoothRead he).continuousOn.domRestrict ?_
      rw [show U.domRestrict (readCoord p e) ∘ f = Subtype.val from
        funext fun t => Inner.recover t.property he]
      exact IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.comp hg
  have hj : IsEmbedding (fun v : Wide (q+1) k p.b => (v.1.val,v.2.val)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have heq : (fun v : Wide (q+1) k p.b => (v.1.val,v.2.val)) ∘ lift he =
      (fun t : patch p e => coord p e t.val) :=
    funext fun t => (marked_lift he t).choose_spec.1.symm
  exact p.full.1.comp (IsEmbedding.of_comp (hj.continuous_iff.mpr (heq.symm ▸ hc))
    hj.continuous (heq.symm ▸ hi))

open FramedFilling
def plane (p : Prepared J N) (b : band p.T p.ρ) : Point k q :=
  ((flat p.T p.ρ b).1,0,(flat p.T p.ρ b).2)

lemma plane_long (b : band p.T p.ρ) :
    ell (plane p b) = Radial.longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) := by
  have hz := (p.old.2.2.2.choose_spec.1 b).2.2
  unfold Radial.longitude
  rw [hz]
  rfl

lemma plane_mark (he : e.val ≤ p.w.val) (b : band p.T p.ρ)
    (x : patch p e) (hx : x.val = plane p b) : mark he x = p.N.a b.val := by
  have h : Inner p e x.val := x.property
  have hl := h.cut
  rw [hx,plane_long] at hl
  obtain ⟨u,hu,hu'⟩ := (p.exterior b.val).1.mp hl
  have hb : (p.e.symm u,b.val.2) = b.val := Prod.ext hu'.symm rfl
  obtain ⟨v,hv,hw,ha,hd,⟨t,ht,ht',s,hs,hs'⟩,hl',_⟩ :=
    p.central b.val.2 u (hu.trans p.gap.le)
  rw [hb] at hv hs' hl'
  apply (mark_iff he x _).mpr
  rw [hx]
  refine ⟨v,hv,hw,ha,hd,⟨t/s,div_pos ht hs,?_⟩,hl'.trans (plane_long b).symm⟩
  change v.2.val = (t/s) • (edge p.T p.ρ b.val).1
  rw [hs',smul_smul,div_mul_cancel₀ _ hs.ne',ht']

/-- The complete inner boundary, with the open margin of labels. -/
def surface (p : Prepared J N) (e : Width) : Set (Point k q) :=
  {x | ‖x.2.2‖ < p.ρ ∧ Y x ≤ 3 ∧ H p.r e x = 0}

lemma plane_mem (he : e.val ≤ p.w.val) (b : band p.T p.ρ) :
    plane p b ∈ surface p e := by
  have hm : flat p.T p.ρ b ∈ range (flat p.T p.ρ) := mem_range_self _
  rw [p.old.2.2.1] at hm
  have hl : p.w.val < ell (plane p b) := (plane_long b).symm ▸ b.property.2
  refine ⟨hm.1,by simpa [Y,plane] using hm.2.1.le,?_⟩
  unfold H CancelData.M
  rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1
    ((he.trans hl.le).trans (le_abs_self _))]
  have h0 : (plane p b).2.1 = 0 := rfl
  unfold ell at hl
  rw [max_eq_left (by linarith [p.w.property]),h0,neg_zero]

lemma on_plane (he : e.val ≤ p.w.val) (x : surface p e) (hl : p.w.val < ell x.val) :
    ∃ b : band p.T p.ρ, x.val = plane p b := by
  have hx := x.property.2.2
  unfold H CancelData.M at hx
  rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1
    ((he.trans hl.le).trans (le_abs_self _))] at hx
  have hh : x.val.2.1 = 0 := by
    unfold ell at hl
    rw [max_eq_left (by linarith [p.w.property])] at hx
    linarith
  have hy : ‖x.val.1‖^2 < 3 := by
    have hu := x.property.2.1
    unfold Y at hu
    by_contra! hn
    have ht : Y x.val = 3 := by unfold Y; linarith
    unfold ell P at hl
    rw [ht] at hl
    nlinarith [p.w.property,x.property.1,p.rhoSmall,norm_nonneg x.val.2.2]
  have hm : horizontal x.val ∈ range (flat p.T p.ρ) := by
    rw [p.old.2.2.1]
    refine ⟨x.property.1,hy,?_⟩
    unfold ell P Y at hl
    rw [hh] at hl
    exact hl
  obtain ⟨b,hb⟩ := hm
  refine ⟨b,?_⟩
  unfold plane
  rw [hb]
  exact Prod.ext rfl (Prod.ext hh rfl)

def whole (he : e.val ≤ p.w.val) (x : surface p e) : M.X :=
  if h : ell x.val ≤ p.σ then
    mark he ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,h⟩
  else p.N.a (on_plane he x (by linarith [p.cut,p.w.property])).choose.val

lemma whole_mark (he : e.val ≤ p.w.val) (x : surface p e) (y : patch p e)
    (h : x.val = y.val) : whole he x = mark he y := by
  have hy : Inner p e y.val := y.property
  unfold whole
  rw [dite_eq_left (show ell x.val ≤ p.σ by rw [h]; exact hy.cut)]
  exact congrArg (mark he) (Subtype.ext h)

lemma whole_plane (he : e.val ≤ p.w.val) (x : surface p e) (b : band p.T p.ρ)
    (hx : x.val = plane p b) : whole he x = p.N.a b.val := by
  unfold whole
  split
  · exact plane_mark he b _ hx
  next h =>
    have hl : p.w.val < ell x.val := by linarith [p.cut,p.w.property]
    have heq := (on_plane he x hl).choose_spec.symm.trans hx
    have hb := p.old.2.1.injective (show flat p.T p.ρ (on_plane he x hl).choose =
        flat p.T p.ρ b from congrArg horizontal heq)
    exact congrArg (fun t : band p.T p.ρ => p.N.a t.val) hb

lemma separate (he : e.val ≤ p.w.val) (x : patch p e) (b : band p.T p.ρ)
    (hb : p.σ < ell (plane p b)) : mark he x ≠ p.N.a b.val := by
  intro hm
  obtain ⟨v,hv,_,_,_,_,hl⟩ := (mark_iff he x _).mp hm
  rw [plane_long] at hb
  have h := (p.exterior b.val).2 hb |>.2 v hv
  exact (not_lt_of_ge (Inner.cut x.property)) (h.trans_eq hl)

lemma classify (he : e.val ≤ p.w.val) (x : surface p e) :
    (∃ y : patch p e, x.val = y.val ∧ whole he x = mark he y) ∨
    ∃ b : band p.T p.ρ, p.σ < ell (plane p b) ∧ x.val = plane p b ∧
      whole he x = p.N.a b.val := by
  rcases le_or_gt (ell x.val) p.σ with h|h
  · exact .inl ⟨⟨x.val,x.property.1,x.property.2.1,x.property.2.2,h⟩,rfl,whole_mark he x _ rfl⟩
  obtain ⟨b,hb⟩ := on_plane he x (by linarith [p.cut,p.w.property])
  exact .inr ⟨b,hb ▸ h,hb,whole_plane he x b hb⟩

theorem whole_injective (he : e.val ≤ p.w.val) : Function.Injective (whole he) := by
  intro x y h
  rcases classify he x with ⟨u,hx,h1⟩|⟨b,hb,hx,h1⟩ <;>
    rcases classify he y with ⟨v,hy,h2⟩|⟨c,hc,hy,h2⟩ <;> rw [h1,h2] at h
  · obtain rfl := (mark_embedding he).injective h
    exact Subtype.ext (hx.trans hy.symm)
  · exact (separate he u c hc h).elim
  · exact (separate he v b hb h.symm).elim
  obtain rfl : b = c := Subtype.ext (p.N.emb.injective h)
  exact Subtype.ext (hx.trans hy.symm)

lemma local_mark (he : e.val ≤ p.w.val) (x : surface p e) (hx : ell x.val < p.σ) :
    ∃ g : surface p e → patch p e, ContinuousAt g x ∧
      ∀ᶠ y in 𝓝 x, y.val = (g y).val ∧ whole he y = mark he (g y) := by
  let v : patch p e := ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,hx.le⟩
  let g : surface p e → patch p e := fun t =>
    if h : ell t.val ≤ p.σ then ⟨t.val,t.property.1,t.property.2.1,t.property.2.2,h⟩ else v
  have hg : ∀ᶠ y in 𝓝 x, y.val = (g y).val := by
    filter_upwards [(smoothForward.continuous.snd.comp continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
    simp [g,show ell y.val ≤ p.σ from le_of_lt hy]
  refine ⟨g,IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_subtype_val.congr hg),?_⟩
  exact hg.mono fun y hy => ⟨hy,whole_mark he y _ hy⟩

lemma local_plane (he : e.val ≤ p.w.val) (x : surface p e) (hx : p.w.val < ell x.val) :
    ∃ g : surface p e → band p.T p.ρ, ContinuousAt g x ∧
      ∀ᶠ y in 𝓝 x, y.val = plane p (g y) ∧ whole he y = p.N.a (g y).val := by
  let g : surface p e → band p.T p.ρ := fun t =>
    if h : p.w.val < ell t.val then (on_plane he t h).choose else (on_plane he x hx).choose
  have hg : ∀ᶠ y in 𝓝 x, y.val = plane p (g y) := by
    filter_upwards [(smoothForward.continuous.snd.comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    have hy' : p.w.val < ell y.val := hy
    unfold g
    rw [dite_eq_left hy']
    exact (on_plane he y hy').choose_spec
  refine ⟨g,p.old.2.1.isInducing.continuousAt_iff.mpr ?_,
    hg.mono fun y hy => ⟨hy,whole_plane he y _ hy⟩⟩
  have hc : ContinuousAt (fun t : surface p e => horizontal t.val) x := by
    unfold horizontal
    fun_prop
  exact hc.congr (hg.mono fun y hy => congrArg horizontal hy)

theorem whole_continuous (he : e.val ≤ p.w.val) : Continuous (whole he) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : ell x.val < p.σ
  · obtain ⟨g,hg,hm⟩ := local_mark he x h
    exact ((mark_embedding he).continuous.continuousAt.comp hg).congr
      (hm.mono fun y hy => hy.2.symm)
  obtain ⟨g,hg,hm⟩ := local_plane he x (by linarith [p.cut,p.w.property])
  exact ((p.N.emb.continuous.comp continuous_subtype_val).continuousAt.comp hg).congr
    (hm.mono fun y hy => hy.2.symm)

def markedSet (p : Prepared J N) (e : Width) : Set (Point k q) :=
  {x | ‖x.2.2‖ ≤ p.δ.val ∧ Y x ≤ 3 ∧ H p.r e x = 0}

def includeMarked (p : Prepared J N) (e : Width) (x : markedSet p e) : surface p e :=
  ⟨x.val,x.property.1.trans_lt p.margin,x.property.2⟩

def boundaryMap (he : e.val ≤ p.w.val) := whole he ∘ includeMarked p e

lemma compact_marked (p : Prepared J N) (e : Width) : IsCompact (markedSet p e) := by
  have hc : Continuous (@H k q _ _ p.r e) :=
    (p.r e.val e.property).choose_spec.2.2.2.1.continuous.comp
      (show Continuous (fun x : Point k q => (-x.2.1,P x)) by unfold P Y; fun_prop)
  have hy : Continuous (@Y k q _ _) := by unfold Y; fun_prop
  have hs : IsClosed (markedSet p e) :=
    (isClosed_le continuous_snd.snd.norm continuous_const).inter
      ((isClosed_le hy continuous_const).inter (isClosed_eq hc continuous_const))
  refine (isCompact_closedBall (0 : Point k q) 3).of_isClosed_subset hs ?_
  intro x hx
  have hm : max (-x.2.1) (P x) ≤ H p.r e x :=
    ((p.r e.val e.property).choose_spec.2.2.2.2 _ _).1
  have hh := (le_max_left _ _).trans (hm.trans_eq hx.2.2)
  have hu := hx.2.1
  unfold Y at hu
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (by nlinarith [norm_nonneg x.1])
    (max_le (abs_le.mpr ⟨by linarith,by linarith [sq_nonneg ‖x.1‖]⟩)
      (by linarith [hx.1,p.δ.property.2]))

theorem boundary_embedding (he : e.val ≤ p.w.val) : IsEmbedding (boundaryMap he) := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let : CompactSpace (markedSet p e) := isCompact_iff_compactSpace.mp (compact_marked p e)
  have hc : Continuous (includeMarked p e) := continuous_subtype_val.subtype_mk _
  exact (((whole_continuous he).comp hc).isClosedEmbedding
    ((whole_injective he).comp fun _ _ h => Subtype.ext (congrArg (fun t : surface p e => t.val) h))).isEmbedding

open SmoothManifolds ModelData
section Tests
variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {z : s}

private lemma ambientEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Type*} {i : X → E} {j : Y → E} {f : s → X} {g : s → Y}
    (h : i ∘ f =ᶠ[𝓝 z] j ∘ g) : ambient i s f z ↔ ambient j s g z := by
  constructor
  · rintro ⟨U,o,m,F,d,a⟩
    exact ⟨U,o,m,F,d,a.trans h⟩
  rintro ⟨U,o,m,F,d,a⟩
  exact ⟨U,o,m,F,d,a.trans h.symm⟩

private lemma chartEq {f g : s → M.X} (h : f =ᶠ[𝓝 z] g) :
    charts M.smooth s f z ↔ charts M.smooth s g z := by
  unfold charts
  refine and_congr ⟨fun a => a.congr h,fun a => a.congr h.symm⟩ ?_
  rw [h.eq_of_nhds]
  exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun _ =>
    ambientEq (h.fun_comp _)

lemma plane_test (b : s → band p.T p.ρ) :
    ambient (plane p) s b z ↔ charts M.smooth s (fun t => p.N.a (b t).val) z := by
  obtain ⟨i,hi,hi'⟩ := p.old.2.2.2
  have hf : ambient (plane p) s b z ↔ ambient (flat p.T p.ρ) s b z := by
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
        (show ContDiff ℝ ∞ (@horizontal k q) by unfold horizontal; fun_prop).contDiffOn
    intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ (fun y : V k × V q => (y.1,(0:ℝ),y.2)) by fun_prop).contDiffOn
  exact hf.trans ((hi'.2 (b z) n s b z rfl).trans
    ((J.keepSmooth _ n s (i ∘ b) z rfl).trans
      (chartEq (Eventually.of_forall fun t => (hi (b t)).1))))

theorem boundary_test (he : e.val ≤ p.w.val) (x : markedSet p e) :
    matchesAt (ambient Subtype.val) (charts M.smooth) (boundaryMap he) x := by
  intro n s f z _
  suffices ContinuousAt f z →
      (ambient Subtype.val s f z ↔ charts M.smooth s (boundaryMap he ∘ f) z) by
    constructor
    · intro h
      obtain ⟨U,o,m,F,d,a⟩ := h
      have hc := ((d.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr a
      exact (this (IsInducing.subtypeVal.continuousAt_iff.mpr hc)).mp ⟨U,o,m,F,d,a⟩
    intro h
    exact (this ((boundary_embedding he).isInducing.continuousAt_iff.mpr h.1)).mpr h
  intro hc
  let g := includeMarked p e ∘ f
  have hg : ContinuousAt g z := (continuous_subtype_val.subtype_mk
    (fun y : markedSet p e => (includeMarked p e y).property)).continuousAt.comp hc
  by_cases h : ell (g z).val < p.σ
  · obtain ⟨b,_,hb⟩ := local_mark he (g z) h
    have hu := hg.eventually hb
    exact (ambientEq (j := Subtype.val) (g := b ∘ g) (hu.mono fun _ ha => ha.1)).trans
      ((mark_test he _ n s (b ∘ g) z rfl).trans
        (chartEq (hu.mono fun _ ha => ha.2.symm)))
  obtain ⟨b,_,hb⟩ := local_plane he (g z) (by linarith [p.cut,p.w.property])
  have hu := hg.eventually hb
  exact (ambientEq (j := plane p) (g := b ∘ g) (hu.mono fun _ ha => ha.1)).trans
    ((plane_test (z := z) (b ∘ g)).trans (chartEq (hu.mono fun _ ha => ha.2.symm)))
end Tests

lemma boundary_axis (he : e.val ≤ p.w.val) (x : markedSet p e) (hx : ell x.val ≤ p.σ)
    (y : M.X) (hy : p.axial x.val y) : boundaryMap he x = y := by
  let t : patch p e := ⟨x.val,x.property.1.trans_lt p.margin,x.property.2.1,x.property.2.2,hx⟩
  exact (whole_mark he (includeMarked p e x) t rfl).trans ((mark_iff he t y).mpr hy)

lemma boundary_disk (he : e.val ≤ p.w.val) (b : band p.T p.ρ)
    (hz : ‖(flat p.T p.ρ b).2‖ ≤ p.δ.val) :
    ∃ x : markedSet p e, x.val = plane p b ∧ boundaryMap he x = p.N.a b.val := by
  let x : markedSet p e := ⟨plane p b,hz,(plane_mem he b).2⟩
  exact ⟨x,rfl,whole_plane he (includeMarked p e x) b rfl⟩


section Actual
variable {A : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}

/-- The part of the marking on the original free face, with the original
disk coordinates, before any change of presentation. -/
lemma free_end (he : e.val ≤ p.w.val) (x : markedSet p e) (hx : ell x.val ≤ 0) :
    ∃ v : Wall (q+1) k, coord p e x.val = (v.1.val,v.2.val) ∧
      D.outgoing.map (boundaryMap he x) = S.glue.block (free v) := by
  have hs : ell x.val ≤ p.σ := by linarith [p.cut,p.w.property]
  let t : patch p e := ⟨x.val,x.property.1.trans_lt p.margin,x.property.2.1,x.property.2.2,hs⟩
  have h : Inner p e x.val := t.property
  have hl := h.length he
  have hu : ‖(coord p e x.val).2‖ ≤ 1 := by
    by_contra! hn
    have hh := mul_pos (show 0 < base x.val.2.2 by linarith [base_ge x.val.2.2])
      (show 0 < ‖(coord p e x.val).2‖^2 - 1 by nlinarith)
    linarith
  have hc : coord p e x.val = ((lift he t).1.val,(lift he t).2.val) :=
    (marked_lift he t).choose_spec.1
  rw [hc] at hu
  let v : Wall (q+1) k := ((lift he t).1,⟨(lift he t).2.val,hu⟩)
  refine ⟨v,hc,?_⟩
  have hm : boundaryMap he x = p.j (includeWall p.hb v) :=
    whole_mark he (includeMarked p e x) t rfl
  rw [hm,p.extendsFree,S.newEnd]

lemma old_end (he : e.val ≤ p.w.val) (B : PlaneChart p)
    (hdisk : ∀ b : band p.T p.ρ, ∃ y : B.U, y.val = flat p.T p.ρ b ∧
      ∃ t : complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val)
    (x : markedSet p e) (hx : p.w.val < ell x.val) :
    ∃ y : B.U, y.val = horizontal x.val ∧
      D.outgoing.map (boundaryMap he x) = S.glue.old (C.outgoing.map (B.put y)) := by
  obtain ⟨b,hb⟩ := on_plane he (includeMarked p e x) hx
  obtain ⟨y,hy,t,ht,hk⟩ := hdisk b
  refine ⟨y,hy.trans (congrArg horizontal hb.symm),?_⟩
  have hm : boundaryMap he x = p.N.a b.val := whole_plane he _ b hb
  rw [hm,ht,← hk,S.oldEnd]

/-- Both presentation markings follow from extending a single embedded
boundary map over the collar and the handle. -/
theorem extension_markings (he : e.val ≤ p.w.val) {B : PlaneChart p} {w : B.WidthChoice}
    (G : UnionSpace w.transition) (put : G.Z → D.W.X)
    (ext : ∀ (x : w.main) (y : markedSet p e), x.val = y.val →
      put (G.chart x) = D.outgoing.map (boundaryMap he y)) :
    (∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r e x.val = 0 →
      -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
        put (G.chart x) = D.outgoing.map y) ∧
    (∀ b : band p.T p.ρ, ‖(flat p.T p.ρ b).2‖ ≤ p.δ.val →
      ∀ x : w.main, x.val = plane p b → put (G.chart x) = D.outgoing.map (p.N.a b.val)) := by
  constructor
  · intro x hz hy hh hl y ha
    let t : markedSet p e := ⟨x.val,hz,hy,hh⟩
    exact (ext x t rfl).trans (congrArg D.outgoing.map (boundary_axis he t hl y ha))
  intro b hz x hx
  obtain ⟨t,ht,hm⟩ := boundary_disk he b hz
  exact (ext x t (hx.trans ht.symm)).trans (congrArg D.outgoing.map hm)

end Actual
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Marking

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds FirstChart
open RimCoordinates Domain
open CancelData (Point Width H P)
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  {p : Prepared J N} {B : PlaneChart p} {w : B.WidthChoice}
  {e : Width} {r R : ℝ}

def tube (p : Prepared J N) (e : Width) (r : ℝ) : Set (Point k q) :=
  normals ⁻¹' rounded p.r e r

lemma square_open (r : ℝ) : IsOpen (square r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

lemma square_mono (h : r ≤ R) : square r ⊆ square R :=
  fun _ hx => ⟨hx.1.trans_le h,hx.2.trans_le h⟩

structure Room (w : B.WidthChoice) (r : ℝ) : Prop where
  small : r < 1/4
  inside : ∀ x : Point k q, normals x ∈ square r → x ∈ w.main
  shallow : r < w.ε/2

lemma room (w : B.WidthChoice) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Room w r := by
  obtain ⟨b,hb,_,hε,hm⟩ := margin w
  obtain ⟨r,hr,ht⟩ := exists_between (lt_min hb (lt_min hR (show (0:ℝ) < 1/4 by norm_num)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨r,hr,h₃,h₄,fun x hx => hm ⟨bounded (square_mono h₄.le hx),?_⟩,h₁.trans hε⟩
  have ha : |-x.2.1| < r := hx.1
  have hc : |P x| < r := hx.2
  exact max_le ((le_abs_self _).trans (ha.trans h₁).le) (by linarith [neg_le_abs (P x),p.w.property])

variable (G : UnionSpace w.transition) (h : Room w r)
include h in
lemma in_main (x : tube p e r) : x.val ∈ w.main := h.inside _ x.property.1

def modelTube (h : Room w r) (x : tube p e r) : region G e :=
  ⟨G.chart ⟨x.val,in_main h x⟩,(region_chart G e _).mpr x.property.2⟩

lemma modelTube_open (h : Room w r) : IsOpenEmbedding (modelTube (e := e) G h) := by
  let f : tube p e r → w.main := fun x => ⟨x.val,in_main h x⟩
  have hf : IsEmbedding f := .of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal
  have he : IsEmbedding (modelTube (e := e) G h) :=
    .of_comp ((G.chartOpen.continuous.comp hf.continuous).subtype_mk _)
      continuous_subtype_val (G.chartOpen.isEmbedding.comp hf)
  let U := {x : w.main | normals x.val ∈ square r}
  have ho : IsOpen U := (square_open r).preimage
    (Cut.norm_smooth.continuous.comp continuous_subtype_val)
  have eq : range (modelTube (e := e) G h) = Subtype.val ⁻¹' (G.chart '' U) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨f x,x.property.1,rfl⟩
    rintro ⟨x,hx,hxy⟩
    have hy := (region_chart G e x).mp (hxy.symm ▸ y.property)
    exact ⟨⟨x.val,hx,hy⟩,Subtype.ext hxy⟩
  exact ⟨he,eq ▸ (G.chartOpen.isOpenMap _ ho).preimage continuous_subtype_val⟩

lemma modelTube_test (h : Room w r) (x : tube p e r) :
    matchesAt (ambient Subtype.val) (fun s f z => plots G s (Subtype.val ∘ f) z)
      (modelTube G h) x := by
  intro n s f z _
  let g := Subtype.val ∘ modelTube G h ∘ f
  have hm : g z ∈ (modelRead G).source := by rw [model_source]; exact ⟨_,rfl⟩
  have eq : (fun y => (modelRead G (g y)).val) = Subtype.val ∘ f :=
    funext fun y => congrArg Subtype.val (model_chart G ⟨(f y).val,in_main h (f y)⟩)
  change Good z (Subtype.val ∘ f) ↔ plots G s g z
  constructor
  · intro hg
    have hc : ContinuousAt g z := by
      obtain ⟨U,o,m,F,d,a⟩ := hg
      have ht := ((d.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr a
      exact G.chartOpen.continuous.continuousAt.comp (IsInducing.subtypeVal.continuousAt_iff.mpr ht)
    rw [← eq] at hg
    exact ⟨hc,fun _ => hg,fun ho => (overlap_test G hc hm ho).mp hg⟩
  intro hg
  rw [← eq]
  exact hg.2.1 hm

abbrev Param (k q : ℕ) (ρ : DRound.Rounding) (e : Width) (r : ℝ) :=
  Rim k (q+1) × rounded ρ e r

def coords {ρ : DRound.Rounding} (z : Param k q ρ e r) : Cut.Input k q :=
  (z.1.1.val,z.1.2.val,z.2.val)

omit [NeZero k] [NeZero q] in
lemma valid_coords (hr : r < 1/4) {ρ : DRound.Rounding} (z : Param k q ρ e r) :
    Cut.valid (coords z) :=
  ⟨z.1.1.property,z.1.2.property,square_mono hr.le z.2.property.1⟩


def encode (hr : r < 1/4) (x : tube p e r) : Param k q p.r e r :=
  let v := (cutoff p.r).get p.axes x.val
  let hv := ((cutoff p.r).get_facts p.axes (square_mono hr.le x.property.1)).1
  ((⟨v.1,hv.1⟩,⟨v.2.1,hv.2.1⟩),⟨v.2.2,x.property⟩)

def decode (p : Prepared J N) (hr : r < 1/4) (z : Param k q p.r e r) : tube p e r :=
  ⟨(cutoff p.r).put p.axes (coords z),show normals _ ∈ rounded p.r e r by
    rw [((cutoff p.r).put_facts p.axes (valid_coords hr z)).2.2.1]
    exact z.2.property⟩

def tubeEquiv (p : Prepared J N) (e : Width) (hr : r < 1/4) :
    tube p e r ≃ₜ Param k q p.r e r where
  toFun := encode hr
  invFun := decode p hr
  left_inv x := Subtype.ext ((cutoff p.r).get_facts p.axes (square_mono hr.le x.property.1)).2.1
  right_inv z := by
    have h := ((cutoff p.r).put_facts p.axes (valid_coords hr z)).2.2.2
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg (fun v => v.2.1) h))) (Subtype.ext (congrArg (fun v => v.2.2) h))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    have hg : ContinuousAt ((cutoff p.r).get p.axes ∘ Subtype.val) x :=
      ((cutoff p.r).get_facts p.axes (square_mono hr.le x.property.1)).2.2.continuousAt.comp
        continuousAt_subtype_val
    exact ((IsInducing.subtypeVal.continuousAt_iff.mpr hg.fst).prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr hg.snd.fst)).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr hg.snd.snd)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro z
    have hc : Continuous (coords (k := k) (q := q) (ρ := p.r) (e := e) (r := r)) := by
      unfold coords
      fun_prop
    exact IsInducing.subtypeVal.continuousAt_iff.mpr (((cutoff p.r).put_facts p.axes (valid_coords hr z)).1.continuousAt.comp hc.continuousAt)

def unitVec {n : ℕ} (v : V n) := ‖v‖⁻¹ • v

def normalize (v : Cut.Input k q) : Cut.Input k q :=
  (unitVec v.1,unitVec v.2.1,v.2.2)

lemma unitVec_norm {n : ℕ} {v : V n} (hv : v ≠ 0) : ‖unitVec v‖ = 1 := by
  simp [unitVec,norm_smul,norm_ne_zero_iff.mpr hv]

lemma unitVec_smooth {n : ℕ} {v : V n} (hv : v ≠ 0) : ContDiffAt ℝ ∞ unitVec v :=
  ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

lemma tube_test (hr : r < 1/4) (x : tube p e r) :
    matchesAt (ambient Subtype.val) (seamPlots k (q+1) _) (encode hr) x := by
  intro n s f z _
  change ambient Subtype.val s f z ↔ ambient ((cutoff p.r).get p.axes ∘ Subtype.val) s f z
  constructor
  · intro hg
    exact Surgery.Radial.ambient_comp hg ((square_open (1/4)).preimage Cut.norm_smooth.continuous)
      (square_mono hr.le (f z).property.1) (fun _ hy =>
        ((cutoff p.r).get_facts p.axes hy).2.2.contDiffWithinAt)
  intro hg
  let U : Set (Cut.Input k q) := {v | v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ∈ square (1/4)}
  have ho : IsOpen U := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd.fst continuous_const).inter
      ((square_open _).preimage continuous_snd.snd))
  have hs : ContDiffOn ℝ ∞ ((cutoff p.r).put p.axes ∘ normalize (k := k)) U := by
    intro v hv
    have hn : Cut.valid (normalize v) :=
      ⟨unitVec_norm hv.1,unitVec_norm hv.2.1,hv.2.2⟩
    exact (((cutoff p.r).put_facts p.axes hn).1.comp v
      (((unitVec_smooth hv.1).comp v contDiffAt_fst).prodMk
        (((unitVec_smooth hv.2.1).comp v contDiffAt_snd.fst).prodMk
          contDiffAt_snd.snd))).contDiffWithinAt
  have hn (t : tube p e r) := (cutoff p.r).get_facts p.axes (square_mono hr.le t.property.1)
  have hm : (cutoff p.r).get p.axes (f z).val ∈ U :=
    ⟨norm_ne_zero_iff.mp (by rw [(hn (f z)).1.1]; norm_num),
     norm_ne_zero_iff.mp (by rw [(hn (f z)).1.2.1]; norm_num),(hn (f z)).1.2.2⟩
  have he : ((cutoff p.r).put p.axes ∘ normalize) ∘ (cutoff p.r).get p.axes ∘ (Subtype.val : tube p e r → _) =
      Subtype.val := by
    funext t
    have ht := (hn t).1
    have eq : normalize ((cutoff p.r).get p.axes t.val) = (cutoff p.r).get p.axes t.val := by
      simp [normalize,unitVec,ht.1,ht.2.1]
    exact (congrArg ((cutoff p.r).put p.axes) eq).trans (hn t).2.1
  have h₁ := Surgery.Radial.ambient_comp hg ho hm hs
  rwa [he] at h₁

lemma rounded_mono {ρ : DRound.Rounding} (h : r ≤ R) : rounded ρ e r ⊆ rounded ρ e R :=
  fun _ hx => ⟨square_mono h hx.1,hx.2⟩

def enlarge {ρ : DRound.Rounding} (h : r ≤ R) :
    Param k q ρ e r → Param k q ρ e R :=
  Prod.map id (Set.inclusion (rounded_mono h))

omit [NeZero k] [NeZero q] in
lemma enlarge_open {ρ : DRound.Rounding} (h : r ≤ R) :
    IsOpenEmbedding (enlarge (k := k) (q := q) (ρ := ρ) (e := e) h) := by
  apply IsOpenEmbedding.id.prodMap
  apply IsOpenEmbedding.inclusion
  have eq : (Subtype.val : rounded ρ e R → Plane) ⁻¹' rounded ρ e r =
      Subtype.val ⁻¹' square r := by
    ext x
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,x.property.2⟩⟩
  rw [eq]
  exact (square_open r).preimage continuous_subtype_val

section Actual
variable {A : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {c : ℝ}

def actualTube (T : Transport S.glue.rounding p.r e c)
    (hr : r < 1/4) (hR : r ≤ S.glue.rounding.radius) : tube p e r → D.W.X :=
  T.chart ∘ enlarge hR ∘ encode hr

lemma actual_product (T : Transport S.glue.rounding p.r e c)
    (hr : r < 1/4) (hR : r ≤ S.glue.rounding.radius) :
    openProduct (ambient Subtype.val) (charts D.W.smooth) (actualTube (p := p) T hr hR) := by
  refine ⟨T.chart_product.1.comp ((enlarge_open hR).comp (tubeEquiv p e hr).isOpenEmbedding),?_⟩
  intro x n s f z hz
  exact (tube_test hr x n s f z hz).trans
    (T.chart_product.2 _ n s (enlarge hR ∘ encode hr ∘ f) z rfl)


variable (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  (c₀ : Collared C)

theorem common_width :
    ∃ (e : Width) (r : ℝ) (b : ℝ) (h : Room w r) (hr : r ≤ S.glue.rounding.radius),
      e.val ≤ p.w.val ∧ 4*e.val < r ∧
      ∃ (T : Transport S.glue.rounding p.r e b) (E : D.W.X ≃ₜ D.W.X)
        (f : angle S.glue.rounding.radius ≃ₜ rounded p.r e S.glue.rounding.radius),
      (∀ z x, E (raw S.glue.rounding (z,x)) = T.chart (z,f x)) ∧
      openProduct (ambient Subtype.val) (charts D.W.smooth)
        (actualTube (p := p) T h.small hr) ∧
      let J := transportPush S.glue.toPushout E
      (∀ x, J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old) ∧
      ∀ x ∈ Deep.outside c₀, matchesAt (charts C.W.smooth) (charts D.W.smooth) J.old x := by
  obtain ⟨b,s,hs,hsb,hb,ht⟩ := deep_push S c₀ p.r
  obtain ⟨r,hr,hrb,h⟩ := room w s hs
  let e : Width := ⟨min p.w.val (r/8),lt_min p.w.property (by linarith)⟩
  have he : e.val ≤ r/8 := min_le_right _ _
  obtain ⟨T,f,E,_,hf,_,hj⟩ := ht e (by linarith)
  have hu := (hrb.trans (hsb.trans hb)).le
  exact ⟨e,r,b,h,hu,min_le_left _ _,by linarith,T,E,f,hf,actual_product T h.small hu,hj⟩

lemma lower_range (z : G.Z) :
    z ∈ range (inward G c₀.right) ↔ height G z ≤ 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [inward,height_old]
    exact mul_nonpos_of_nonpos_of_nonneg (scale_neg c₀.right).le t.2.property.1
  intro hz
  have ho : z ∈ range G.old := by
    rcases G.cover z with h|⟨x,rfl⟩
    · exact h
    rw [height_chart] at hz
    let y : w.overlap := ⟨x,hz.trans_lt w.pos⟩
    exact ⟨w.transition y,(G.meet _ _).mpr ⟨y,rfl,rfl⟩⟩
  obtain ⟨x,rfl⟩ := ho
  rw [height_old] at hz
  have hn := scale_neg c₀.right (w := w)
  let t : Ico (0:ℝ) c₀.right.width := ⟨x.2.val / scale c₀.right w,
    div_nonneg_of_nonpos hz hn.le,(div_lt_iff_of_neg hn).mpr (by
      rw [mul_comm,scale_width]; exact x.2.property.1)⟩
  exact ⟨(x.1,t),congrArg G.old (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hn.ne)))⟩

def handlePoint (p : Prepared S.endMap N) (v : Handle k (q+1)) :=
  block p.axes (v.1.val,v.2.val)

lemma handle_mem (v : Handle k (q+1)) :
    0 ≤ (handlePoint S p v).2.1 ∧ 0 ≤ P (handlePoint S p v) := by
  rw [← show handlePoint S p v ∈ {x : Point k q | 0 ≤ x.2.1 ∧ 0 ≤ P x} ↔
    0 ≤ (handlePoint S p v).2.1 ∧ 0 ≤ P (handlePoint S p v) from Iff.rfl,
    ← (handleChart p.axes).2.2]
  exact ⟨v,rfl⟩

def handleIn (G : UnionSpace w.transition) (v : Handle k (q+1)) : G.Z :=
  G.chart ⟨handlePoint S p v,w.patchMain ⟨(handle_mem S p v).1,
    .inl ((neg_nonpos.mpr p.w.property.le).trans (handle_mem S p v).2)⟩⟩

lemma region_cover (h : Room w r) (he : 2*e.val < r) :
    region G e = range (inward G c₀.right) ∪ range (handleIn S p G) ∪
      range (Subtype.val ∘ modelTube (e := e) G h) := by
  obtain ⟨_,_,_,hf⟩ := (roundChart (k := k) (q := q) p.r e).2
  ext z
  rw [mem_union,mem_union,lower_range]
  constructor
  · rintro (hz|⟨x,hx,rfl⟩)
    · exact .inl (.inl hz)
    by_cases hn : normals x.val ∈ square r
    · exact .inr ⟨⟨x.val,hn,hx⟩,rfl⟩
    left
    rcases ((hf x.val).2.2 (fun ht => hn (square_mono he.le ht))).mp hx with ht|ht
    · left; rwa [height_chart]
    right
    obtain ⟨v,hv⟩ := (show x.val ∈ range (fun v : Handle k (q+1) =>
      block p.axes (v.1.val,v.2.val)) by rw [(handleChart p.axes).2.2]; exact ht)
    exact ⟨v,congrArg G.chart (Subtype.ext hv)⟩
  rintro ((hz|⟨v,rfl⟩)|⟨x,rfl⟩)
  · exact .inl hz
  · apply (region_chart G e _).mpr
    exact (hf _).2.1 (.inr (handle_mem S p v))
  exact (modelTube G h x).property


lemma handle_meet (hfoot : ∀ v : Wall k (q+1), let x := block p.axes (v.1.val,v.2.val)
    ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v)
    (t : CollarDom c₀.right) (v : Handle k (q+1)) :
    inward G c₀.right t = handleIn S p G v ↔
      ∃ z : Wall k (q+1), a.a z = t.1 ∧ t.2.val = 0 ∧ wall z = v := by
  let x : w.main := ⟨handlePoint S p v,w.patchMain ⟨(handle_mem S p v).1,
    .inl ((neg_nonpos.mpr p.w.property.le).trans (handle_mem S p v).2)⟩⟩
  have hb : x.val.2.1 = 0 ↔ ‖v.1.val‖ = 1 :=
    (blockFacts p.axes (v.1.val,v.2.val) v.2.property).2.2.2.2.1
  change G.old (t.1,inside c₀.right w t.2) = G.chart x ↔ _
  rw [G.meet]
  constructor
  · rintro ⟨u,hu,hx⟩
    have he : x.val.2.1 = scale c₀.right w * t.2.val := by
      rw [← hx]
      exact congrArg (fun z : w.Strip => z.2.val) hu
    have hl : 0 ≤ x.val.2.1 := (handle_mem S p v).1
    have hz := le_antisymm (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (scale_neg c₀.right).le t.2.property.1)) hl
    let z : Wall k (q+1) := (⟨v.1.val,hb.mp hz⟩,v.2)
    obtain ⟨y,hy,ha⟩ := hfoot z
    have ey : y = (w.pair u).1 := Subtype.ext (hy.trans (congrArg (fun t : w.main => horizontal t.val) hx.symm))
    refine ⟨z,ha.symm.trans ((congrArg B.put ey).trans (congrArg Prod.fst hu)),?_,rfl⟩
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (scale_neg c₀.right).ne
  rintro ⟨z,ha,ht,rfl⟩
  have hz := hb.mpr z.1.property
  let u : w.overlap := ⟨x,hz.trans_lt w.pos⟩
  obtain ⟨y,hy,hy'⟩ := hfoot z
  have ey : y = (w.pair u).1 := Subtype.ext hy
  refine ⟨u,Prod.ext ((congrArg B.put ey.symm).trans (hy'.trans ha)) (Subtype.ext ?_),rfl⟩
  change x.val.2.1 = scale c₀.right w * t.2.val
  rw [hz,ht,mul_zero]


lemma deep_disjoint (h : Room w r) (x : tube p e r) (t : CollarDom c₀.right)
    (ht : c₀.right.width/2 < t.2.val) :
    inward G c₀.right t ≠ (modelTube G h x).val := by
  intro he
  have hh := congrArg (height G) he
  rw [inward,height_old,modelTube,height_chart] at hh
  change scale c₀.right w * t.2.val = x.val.2.1 at hh
  have hx : |-x.val.2.1| < r := x.property.1.1
  linarith [le_abs_self (-x.val.2.1),h.shallow,
    mul_lt_mul_of_neg_left ht (scale_neg c₀.right (w := w)),scale_width c₀.right (w := w)]

theorem joint_test (T : Transport S.glue.rounding p.r e c)
    (h : Room w r) (hR : r ≤ S.glue.rounding.radius)
    {n : ℕ} (s : Set (ModelData.Euclidean n)) (f : s → tube p e r) (z : s) :
    plots G s (Subtype.val ∘ modelTube G h ∘ f) z ↔
      charts D.W.smooth s (actualTube (p := p) T h.small hR ∘ f) z :=
  (modelTube_test G h _ n s f z rfl).symm.trans
    ((actual_product T h.small hR).2 _ n s f z rfl)

end Actual
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds FirstChart
open RimCoordinates Domain
open CancelData (Point Width H P)
universe u v u₁
set_option maxHeartbeats 800000

/-- Extend an embedding supported on a compact subset of an open chart.
Surjectivity on the chart is not required. -/
lemma insert_chart {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {i : X → Y} (hi : IsOpenEmbedding i)
    {f : X → X} (cf : Continuous f) (inj : Function.Injective f)
    {K : Set X} (hc : IsCompact K) (fix : ∀ x ∉ K, f x = x) :
    ∃ g : Y → Y, IsClosedEmbedding g ∧ (∀ x, g (i x) = i (f x)) ∧
      ∀ y ∉ range i, g y = y := by
  classical
  let g := fun y => if h : y ∈ range i then i (f h.choose) else y
  have onChart (x : X) : g (i x) = i (f x) := by
    have hx : i x ∈ range i := mem_range_self _
    simp only [g,dite_eq_left hx,hi.injective hx.choose_spec]
  have off (y : Y) (hy : y ∉ range i) : g y = y := dite_eq_right hy
  have idle (y : Y) (hy : y ∉ i '' K) : g y = y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [onChart,fix x fun hx => hy ⟨x,hx,rfl⟩]
    exact off y h
  have hk := hc.image hi.continuous
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [ContinuousAt,← hi.map_nhds_eq,tendsto_map'_iff,show g ∘ i = i ∘ f from funext onChart,
        onChart]
      exact (hi.continuous.comp cf).continuousAt
    have hn : y ∉ i '' K := fun e => h (image_subset_range _ _ e)
    exact continuousAt_id.congr ((hk.isClosed.isOpen_compl.eventually_mem hn).mono
      fun z hz => (idle z hz).symm)
  refine ⟨g,.of_continuous_injective_isClosedMap cg ?_ ?_,onChart,off⟩
  · intro y z he
    by_cases hy : y ∈ range i
    · obtain ⟨x,rfl⟩ := hy
      rw [onChart] at he
      by_cases hz : z ∈ range i
      · obtain ⟨w,rfl⟩ := hz
        rw [onChart] at he
        exact congrArg i (inj (hi.injective he))
      exact (hz ⟨_,he.trans (off z hz)⟩).elim
    rw [off y hy] at he
    by_cases hz : z ∈ range i
    · obtain ⟨w,rfl⟩ := hz
      rw [onChart] at he
      exact (hy ⟨_,he.symm⟩).elim
    exact he.trans (off _ hz)
  intro U hU
  have eq : g '' U = (U ∩ {y | g y = y}) ∪ g '' (i '' K ∩ U) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_cases h : y ∈ i '' K
      · exact .inr ⟨_,⟨h,hy⟩,rfl⟩
      rw [idle _ h]
      exact .inl ⟨hy,idle _ h⟩
    rintro (⟨hy,he⟩|⟨y,hy,rfl⟩)
    · exact ⟨_,hy,he⟩
    exact ⟨_,hy.2,rfl⟩
  rw [eq]
  exact (hU.inter (isClosed_eq cg continuous_id)).union
    (((hk.inter_right hU).image cg).isClosed)

lemma same_quotient {X : Type u} {Y : Type v} {Z : Type u₁}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (eq : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  choose s hs using hf.surjective
  let l := g ∘ s
  have h (x : X) : l (f x) = g x := (eq _ _).mp (hs _)
  have hl : IsQuotientMap l := hf.of_comp_iff.mp (by rw [show l ∘ f = g from funext h]; exact hg)
  have hi : Function.Injective l := fun x y he =>
    (hs x).symm.trans (((eq _ _).mpr he).trans (hs y))
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hl,hi⟩).homeomorph l,h⟩

lemma closed_cover {X : Type u} {Y : Type v} {Z : Type u₁}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Z} {g : Y → Z} (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) :
    IsQuotientMap ((range f ∪ range g).codRestrict (Sum.elim f g)
      (by rintro (x|y); exact .inl (mem_range_self x); exact .inr (mem_range_self y))) := by
  apply IsClosedMap.isQuotientMap
  · exact (hf.isClosedMap.sumElim hg.isClosedMap).codRestrict _
  · exact (hf.continuous.sumElim hg.continuous).subtype_mk _
  rintro ⟨z,⟨x,rfl⟩|⟨y,rfl⟩⟩
  · exact ⟨.inl x,rfl⟩
  exact ⟨.inr y,rfl⟩

attribute [local instance] Surgery.Radial.ballCompact Surgery.Radial.sphereCompact
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {C : Cobordism A L} {D : Cobordism A M}
  (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  (c₀ : Collared C) {e : Width} {r : ℝ}

lemma height_continuous : Continuous (height G) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases G.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [ContinuousAt,← G.oldOpen.map_nhds_eq,tendsto_map'_iff]
    simp only [Function.comp_def,height_old]
    exact continuous_snd.subtype_val.continuousAt
  rw [ContinuousAt,← G.chartOpen.map_nhds_eq,tendsto_map'_iff]
  simp only [Function.comp_def,height_chart]
  exact continuous_subtype_val.snd.fst.continuousAt

lemma lower_closed : IsClosedEmbedding (inward G c₀.right) := by
  have hn := scale_neg c₀.right (w := w)
  have hi : IsEmbedding (inside c₀.right w) := by
    have hm : IsEmbedding (fun t : ℝ => scale c₀.right w * t) :=
      (Homeomorph.mulLeft₀ (scale c₀.right w) hn.ne).isEmbedding
    exact .of_comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hm.comp IsEmbedding.subtypeVal)
  refine ⟨G.oldOpen.isEmbedding.comp (IsEmbedding.id.prodMap hi),?_⟩
  rw [show range (inward G c₀.right) = {z | height G z ≤ 0} from Set.ext (lower_range S p G c₀)]
  exact isClosed_le (height_continuous S p G) continuous_const

lemma handle_closed : IsClosedEmbedding (handleIn S p G) := by
  let i : Handle k (q+1) → V k × V (q+1) := fun v => (v.1.val,v.2.val)
  have hc : Continuous (handlePoint S p) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (blockFacts p.axes (i v) v.2.property).1.continuousAt.comp
      (show Continuous i by unfold i; fun_prop).continuousAt
  have hf : Continuous (handleIn S p G) := G.chartOpen.continuous.comp (hc.subtype_mk _)
  apply hf.isClosedEmbedding
  intro x y h
  have he : handlePoint S p x = handlePoint S p y := congrArg Subtype.val (G.chartOpen.injective h)
  have hi : i x = i y := (blockFacts p.axes (i x) x.2.property).2.2.2.1.symm.trans
    ((congrArg (back p.axes) he).trans (blockFacts p.axes (i y) y.2.property).2.2.2.1)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (Subtype.ext (congrArg Prod.snd hi))

variable (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))

omit [NeZero k] [NeZero q] in
lemma block_open : IsOpen (collarBlock c₀ J) := by
  have := C.compact
  have := D.W.smooth.topologicalManifold.hausdorff
  have he : (collarBlock c₀ J)ᶜ = J.old '' (range c₀.right.j)ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := J.quotientMap.surjective y
      cases x with
      | inl x => exact ⟨x,fun h => hy (.inl ⟨x,h,rfl⟩),rfl⟩
      | inr v => exact (hy (.inr ⟨v,rfl⟩)).elim
    rintro ⟨x,hx,rfl⟩ h
    exact hx ((collarBlock_old c₀ J x).mp h)
  rw [← isClosed_compl_iff,he]
  exact (c₀.right.product.1.isOpen_range.isClosed_compl.isCompact.image J.oldEmb.continuous).isClosed

def oldPiece (t : CollarDom c₀.right) : collarBlock c₀ J :=
  ⟨J.old (c₀.right.j t),.inl ⟨_,mem_range_self _,rfl⟩⟩

def newPiece (v : Handle k (q+1)) : collarBlock c₀ J :=
  ⟨J.block v,.inr (mem_range_self _)⟩

omit [NeZero k] [NeZero q] in
lemma piece_quotient : IsQuotientMap (Sum.elim (oldPiece c₀ J) (newPiece c₀ J)) := by
  have := C.compact
  have := D.W.smooth.topologicalManifold.hausdorff
  have ho : IsClosedEmbedding (oldPiece c₀ J) := by
    have hi := J.oldEmb.comp c₀.right.product.1.isEmbedding
    refine ⟨.of_comp (hi.continuous.subtype_mk _) continuous_subtype_val hi,?_⟩
    have eq : range (oldPiece c₀ J) = Subtype.val ⁻¹' range J.old := by
      ext z
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨_,rfl⟩
      rintro ⟨x,hx⟩
      obtain ⟨t,rfl⟩ := (collarBlock_old c₀ J x).mp (hx.symm ▸ z.property)
      exact ⟨t,Subtype.ext hx⟩
    rw [eq]
    exact (isCompact_range J.oldEmb.continuous).isClosed.preimage continuous_subtype_val
  have hn : IsClosedEmbedding (newPiece c₀ J) :=
    (J.blockEmb.continuous.subtype_mk _).isClosedEmbedding fun _ _ h =>
      J.blockEmb.injective (congrArg Subtype.val h)
  apply (ho.isClosedMap.sumElim hn.isClosedMap).isQuotientMap (ho.continuous.sumElim hn.continuous)
  rintro ⟨z,⟨_,⟨t,rfl⟩,rfl⟩|⟨v,rfl⟩⟩
  · exact ⟨.inl t,rfl⟩
  exact ⟨.inr v,rfl⟩

omit [NeZero k] [NeZero q] in
lemma piece_meet (t : CollarDom c₀.right) (v : Handle k (q+1)) :
    oldPiece c₀ J t = newPiece c₀ J v ↔
      ∃ z : Wall k (q+1), a.a z = t.1 ∧ t.2.val = 0 ∧ wall z = v := by
  rw [Subtype.ext_iff]
  change J.old _ = J.block _ ↔ _
  rw [J.meet]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have ht := c₀.right.product.1.injective ((c₀.right.base (a.a z)).trans hz)
    exact ⟨z,congrArg Prod.fst ht,(congrArg (fun t : CollarDom c₀.right => t.2.val) ht).symm,rfl⟩
  rintro ⟨z,hz,ht,rfl⟩
  exact ⟨z,(c₀.right.base (a.a z)).symm.trans
    (congrArg c₀.right.j (Prod.ext hz (Subtype.ext ht.symm))),rfl⟩

def bare := range (inward G c₀.right) ∪ range (handleIn S p G)

lemma bare_equiv (hfoot : ∀ v : Wall k (q+1), let x := block p.axes (v.1.val,v.2.val)
    ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) :
    ∃ F : bare S p G c₀ ≃ₜ collarBlock c₀ J,
      (∀ t ht, (F ⟨inward G c₀.right t,ht⟩).val = J.old (c₀.right.j t)) ∧
      ∀ v hv, (F ⟨handleIn S p G v,hv⟩).val = J.block v := by
  have hl := lower_closed S p G c₀
  have hn := handle_closed S p G
  have h := closed_cover hl hn
  obtain ⟨F,hF⟩ := same_quotient h (piece_quotient c₀ J) (by
    have cross (t : CollarDom c₀.right) (v : Handle k (q+1)) :=
      (handle_meet S p G c₀ hfoot t v).trans (piece_meet c₀ J t v).symm
    rintro (t|v) (s|y)
    · rw [Subtype.ext_iff,Subtype.ext_iff]
      exact hl.injective.eq_iff.trans (J.oldEmb.injective.comp
        c₀.right.product.1.injective).eq_iff.symm
    · rw [Subtype.ext_iff]
      exact cross t y
    · rw [Subtype.ext_iff,eq_comm]
      exact (cross s v).trans eq_comm
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact hn.injective.eq_iff.trans J.blockEmb.injective.eq_iff.symm)
  exact ⟨F,fun t _ => congrArg Subtype.val (hF (.inl t)),fun v _ =>
    congrArg Subtype.val (hF (.inr v))⟩

lemma bare_chart (x : w.main) :
    G.chart x ∈ bare S p G c₀ ↔ 0 ≤ (normals x.val).1 ∨ 0 ≤ (normals x.val).2 := by
  rw [bare,mem_union,lower_range,height_chart]
  change _ ↔ 0 ≤ -x.val.2.1 ∨ 0 ≤ P x.val
  rw [neg_nonneg]
  by_cases hh : x.val.2.1 ≤ 0
  · exact iff_of_true (.inl hh) (.inl hh)
  rw [or_iff_right hh,or_iff_right hh]
  constructor
  · rintro ⟨v,hv⟩
    have he : handlePoint S p v = x.val := congrArg Subtype.val (G.chartOpen.injective hv)
    rw [← he]
    exact (handle_mem S p v).2
  intro hp
  obtain ⟨v,hv⟩ := (show x.val ∈ range (fun v : Handle k (q+1) =>
    block p.axes (v.1.val,v.2.val)) by
      rw [(handleChart p.axes).2.2]
      exact ⟨le_of_not_ge hh,hp⟩)
  exact ⟨v,congrArg G.chart (Subtype.ext hv)⟩

lemma angle_sub (ρ : DRound.Rounding) (e : Width) (r : ℝ) : angle r ⊆ rounded ρ e r := by
  intro x hx
  exact ⟨hx.1,(le_max_iff.mpr hx.2).trans ((ρ e.val e.property).choose_spec.2.2.2.2 _ _).1⟩

omit [NeZero k] [NeZero q] in
lemma squeeze (ρ : DRound.Rounding) (he : 4*e.val < r) (hr : r ≤ S.glue.rounding.radius) :
    ∃ f : Param k q ρ e r → Param k q ρ e r,
      Continuous f ∧ Function.Injective f ∧
      (∀ z, z ∈ range f ↔ (0 ≤ z.2.val.1 ∨ 0 ≤ z.2.val.2)) ∧
      ∃ K : Set (Param k q ρ e r), IsCompact K ∧ ∀ z ∉ K, f z = z := by
  obtain ⟨m,hm⟩ := sharp ρ e (le_refl (4*e.val)) he
  let j := Set.inclusion (angle_sub ρ e r)
  let E := (Homeomorph.refl (Rim k (q+1))).prodCongr m
  let f := (Prod.map id j) ∘ E.symm
  have hj : IsEmbedding j := IsEmbedding.inclusion _
  refine ⟨f,(continuous_id.prodMap hj.continuous).comp E.symm.continuous,
    (IsEmbedding.id.prodMap hj).injective.comp E.symm.injective,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact (E.symm x).2.property.2
    intro hz
    let x : Rim k (q+1) × angle r := (z.1,⟨z.2.val,z.2.property.1,hz⟩)
    exact ⟨E x,by rw [show f (E x) = Prod.map id j (E.symm (E x)) from rfl,
      E.symm_apply_apply]; rfl⟩
  let K := {x : Rim k (q+1) × angle r | ‖x.2.val‖ ≤ 4*e.val}
  have hc : IsCompact K := by
    have hs : angle r ⊆ angle S.glue.rounding.radius :=
      fun _ hx => ⟨square_mono hr hx.1,hx.2⟩
    let i := Prod.map (id : Rim k (q+1) → _) (Set.inclusion hs)
    have hi : IsEmbedding i := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
    rw [hi.isCompact_iff]
    have heq : i '' K = {x : Rim k (q+1) × angle S.glue.rounding.radius | ‖x.2.val‖ ≤ 4*e.val} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact hy
      intro hx
      have ht : ‖x.2.val‖ < r := lt_of_le_of_lt hx he
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at ht
      exact ⟨(x.1,⟨x.2.val,ht,x.2.property.2⟩),hx,rfl⟩
    rw [heq]
    exact compact_square S.glue.rounding (he.trans_le hr)
  refine ⟨E '' K,hc.image E.continuous,fun z hz => ?_⟩
  obtain ⟨x,rfl⟩ := E.surjective z
  have hn : x.2.val ∉ square (4*e.val) := by
    intro h
    apply hz
    refine ⟨x,?_,rfl⟩
    change ‖x.2.val‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le h.1.le h.2.le
  change Prod.map id j (E.symm (E x)) = _
  rw [E.symm_apply_apply]
  exact Prod.ext rfl (Subtype.ext (hm _ hn).symm)

lemma remove_rounding (h : Room w r) (he : 4*e.val < r)
    (hr : r ≤ S.glue.rounding.radius) :
    ∃ F : region G e ≃ₜ bare S p G c₀,
      ∀ z : region G e, z ∉ range (modelTube G h) → (F z).val = z.val := by
  obtain ⟨f,cf,hf,im,K,hK,fix⟩ := squeeze S p.r he hr
  let E := tubeEquiv p e h.small
  let i := modelTube G h ∘ E.symm
  have hi : IsOpenEmbedding i := (modelTube_open G h).comp E.symm.isOpenEmbedding
  obtain ⟨g,hg,onChart,off⟩ := insert_chart hi cf hf hK fix
  have ir : range i = range (modelTube (e := e) G h) := E.symm.surjective.range_comp _
  rw [ir] at off
  have bare_iff (x : Param k q p.r e r) : (i x).val ∈ bare S p G c₀ ↔ x ∈ range f := by
    change G.chart ⟨(decode p h.small x).val,_⟩ ∈ bare S p G c₀ ↔ _
    rw [bare_chart,im]
    change (0 ≤ (normals ((cutoff p.r).put p.axes (coords x))).1 ∨
      0 ≤ (normals ((cutoff p.r).put p.axes (coords x))).2) ↔ _
    rw [((cutoff p.r).put_facts p.axes (valid_coords h.small x)).2.2.1]
    rfl
  have cover : region G e = bare S p G c₀ ∪ range (Subtype.val ∘ modelTube (e := e) G h) :=
    region_cover S p G c₀ h (by linarith [e.property])
  have rg : range (Subtype.val ∘ g) = bare S p G c₀ := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      by_cases hy : y ∈ range i
      · obtain ⟨x,rfl⟩ := hy
        rw [Function.comp_apply,onChart]
        exact (bare_iff _).mpr (mem_range_self _)
      rw [ir] at hy
      rw [Function.comp_apply,off y hy]
      have hm := (Set.ext_iff.mp cover y.val).mp y.property
      exact hm.resolve_right (by rintro ⟨t,ht⟩; exact hy ⟨t,Subtype.ext ht⟩)
    intro hz
    let y : region G e := ⟨z,by rw [cover]; exact .inl hz⟩
    by_cases hy : y ∈ range i
    · obtain ⟨x,hx⟩ := hy
      have he' : (i x).val = z := congrArg Subtype.val hx
      obtain ⟨a,rfl⟩ := (bare_iff x).mp (he' ▸ hz)
      exact ⟨i a,by rw [Function.comp_apply,onChart,he']⟩
    rw [ir] at hy
    exact ⟨y,congrArg Subtype.val (off y hy)⟩
  let H := (IsEmbedding.subtypeVal.comp hg.isEmbedding).toHomeomorph
  exact ⟨H.trans (Homeomorph.setCongr rg),fun z hz => congrArg Subtype.val (off z hz)⟩

theorem topological_comparison (hfoot : ∀ v : Wall k (q+1),
    let x := block p.axes (v.1.val,v.2.val)
    ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v)
    (h : Room w r) (he : 4*e.val < r) (hr : r ≤ S.glue.rounding.radius) :
    ∃ F : region G e ≃ₜ collarBlock c₀ J,
      (∀ t : CollarDom c₀.right, ∀ ht, c₀.right.width/2 < t.2.val →
        (F ⟨inward G c₀.right t,ht⟩).val = J.old (c₀.right.j t)) ∧
      ∀ v : Handle k (q+1), ∀ hv, (⟨handleIn S p G v,hv⟩ : region G e) ∉
        range (modelTube G h) → (F ⟨handleIn S p G v,hv⟩).val = J.block v := by
  obtain ⟨H,hoff⟩ := remove_rounding S p G c₀ h he hr
  obtain ⟨L,hl,hn⟩ := bare_equiv S p G c₀ J hfoot
  refine ⟨H.trans L,?_,?_⟩
  · intro t ht hd
    let z : region G e := ⟨inward G c₀.right t,ht⟩
    have hz : z ∉ range (modelTube G h) := by
      rintro ⟨x,hx⟩
      exact deep_disjoint S p G c₀ h x t hd (congrArg Subtype.val hx.symm)
    have eq : H z = ⟨inward G c₀.right t,.inl (mem_range_self _)⟩ := Subtype.ext (hoff z hz)
    exact (congrArg (fun y => (L y).val) eq).trans (hl _ _)
  intro v hv hz
  have eq : H ⟨handleIn S p G v,hv⟩ = ⟨handleIn S p G v,.inr (mem_range_self _)⟩ :=
    Subtype.ext (hoff _ hz)
  exact (congrArg (fun y => (L y).val) eq).trans (hn _ _)

lemma strip_test {n} (s : Set (ModelData.Euclidean n)) (f : s → w.Strip) (z : s) :
    stripPlots s f z ↔ plots G s (G.old ∘ f) z := by
  have ho : (G.old ∘ f) z ∈ (oldRead G).source := by rw [old_source]; exact ⟨_,rfl⟩
  have he : oldRead G ∘ (G.old ∘ f) = f := funext fun _ => old_strip G _
  constructor
  · intro h
    have hc : ContinuousAt f z := by
      have h₁ : ContinuousAt (Prod.fst ∘ f) z := h.1.1
      obtain ⟨U,o,m,F,d,a⟩ := h.2
      have ht := ((d.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr a
      exact h₁.prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr ht)
    have hg := G.oldOpen.continuous.continuousAt.comp hc
    have hh : stripPlots s (oldRead G ∘ (G.old ∘ f)) z := he.symm ▸ h
    exact ⟨hg,fun hm => (overlap_test G hg hm ho).mpr hh,fun _ => hh⟩
  intro h
  simpa only [he] using h.2.2 ho

lemma lower_test {n} (s : Set (ModelData.Euclidean n)) (f : s → CollarDom c₀.right) (z : s) :
    plots G s (inward G c₀.right ∘ f) z ↔ charts C.W.smooth s (c₀.right.j ∘ f) z := by
  let b := fun x => ((f x).1,inside c₀.right w (f x).2)
  refine (strip_test S p G s b z).symm.trans (Iff.trans ?_
    (c₀.right.product.2 _ n s f z rfl))
  let t := fun x => (f x).2.val
  let a := scale c₀.right w
  have ha : a ≠ 0 := (scale_neg c₀.right).ne
  change (_ ∧ Good z (fun x => a * t x)) ↔ (_ ∧ Good z t)
  refine and_congr Iff.rfl ⟨fun h => ?_,fun h =>
    goodMap h (fun x => a*x) (contDiff_const.mul contDiff_id)⟩
  simpa only [Function.comp_def,inv_mul_cancel_left₀ ha] using
    (goodMap h (fun x => a⁻¹*x) (contDiff_const.mul contDiff_id))

lemma deep_test {F : G.Z → D.W.X} (hF : IsOpenEmbedding ((region G e).domRestrict F))
    (hs : ∀ x ∈ Deep.outside c₀, matchesAt (charts C.W.smooth) (charts D.W.smooth) J.old x)
    (ho : ∀ t : CollarDom c₀.right, c₀.right.width/2 < t.2.val →
      J.old (c₀.right.j t) = F (inward G c₀.right t))
    (x : region G e) (hx : height G x.val < -(w.ε/2)) :
    matchesAt (fun s f z => plots G s (Subtype.val ∘ f) z) (charts D.W.smooth)
      ((region G e).domRestrict F) x := by
  intro n s f z hz
  let g := Subtype.val ∘ f
  by_cases hc : ContinuousAt f z
  · have hg : ContinuousAt g z := continuous_subtype_val.continuousAt.comp hc
    have hu : ∀ᶠ y in 𝓝 z, height G (g y) < -(w.ε/2) :=
      ((height_continuous S p G).continuousAt.comp hg).eventually
        (gt_mem_nhds (by change height G (f z).val < _; rw [hz]; exact hx))
    have lift (y : s) (hy : height G (g y) < -(w.ε/2)) :
        ∃ t : CollarDom c₀.right, inward G c₀.right t = g y ∧ c₀.right.width/2 < t.2.val := by
      obtain ⟨t,ht⟩ := (lower_range S p G c₀ (g y)).mpr (by linarith [w.pos])
      refine ⟨t,ht,?_⟩
      rw [← ht,inward,height_old] at hy
      change scale c₀.right w * t.2.val < _ at hy
      by_contra! hn
      linarith [mul_le_mul_of_nonpos_left hn (scale_neg c₀.right (w := w)).le,
        scale_width c₀.right (w := w)]
    obtain ⟨t₀,_,_⟩ := lift z hu.self_of_nhds
    classical
    let b := fun y => if h : height G (g y) < -(w.ε/2) then (lift y h).choose else t₀
    have eq : ∀ᶠ y in 𝓝 z, inward G c₀.right (b y) = g y ∧ c₀.right.width/2 < (b y).2.val := by
      filter_upwards [hu] with y hy
      simp only [b,dite_eq_left hy]
      exact (lift y hy).choose_spec
    have he : g =ᶠ[𝓝 z] inward G c₀.right ∘ b := eq.mono fun _ h => h.1.symm
    have hd := (Deep.depth c₀ _).mpr eq.self_of_nhds.2
    have hh : J.old ∘ c₀.right.j ∘ b =ᶠ[𝓝 z] F ∘ g := eq.mono fun y h =>
      (ho _ h.2).trans (congrArg F h.1)
    have h₁ : plots G s g z ↔ plots G s (inward G c₀.right ∘ b) z := by
      unfold plots stripPlots HandleData.pair
      rw [continuousAt_congr he,he.eq_of_nhds]
      refine and_congr_right fun _ => and_congr (imp_congr_right fun _ =>
        goodCongr (he.fun_comp (fun a => (modelRead G a).val))) (imp_congr_right fun _ => ?_)
      exact and_congr (DGlue.chartsCongr _ (he.fun_comp (Prod.fst ∘ oldRead G)))
        (goodCongr (he.fun_comp (fun a => (oldRead G a).2.val)))
    exact h₁.trans ((lower_test S p G c₀ s b z).trans
      ((hs _ hd n s (c₀.right.j ∘ b) z rfl).trans (DGlue.chartsCongr _ hh)))
  exact iff_of_false (fun h => hc (IsInducing.subtypeVal.continuousAt_iff.mpr h.1))
    (fun h => hc (hF.isEmbedding.isInducing.continuousAt_iff.mpr h.1))

lemma relative_of_equiv
    (fix : ∀ x, J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old)
    (hs : ∀ x ∈ Deep.outside c₀, matchesAt (charts C.W.smooth) (charts D.W.smooth) J.old x)
    (F : region G e ≃ₜ collarBlock c₀ J)
    (hF : ∀ t : CollarDom c₀.right, ∀ ht, c₀.right.width/2 < t.2.val →
      (F ⟨inward G c₀.right t,ht⟩).val = J.old (c₀.right.j t)) :
    ∃ R : Relative S p G c₀ e, R.push = J ∧ ∀ x, R.put x.val = (F x).val := by
  classical
  have hn : Nonempty D.W.X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty w.Strip)
    exact ⟨J.old (C.outgoing.map x.1)⟩
  let put := fun x => if hx : x ∈ region G e then (F ⟨x,hx⟩).val else Classical.choice hn
  have he (x : region G e) : put x.val = (F x).val := by simp only [put,dite_eq_left x.property]
  have emb : IsOpenEmbedding ((region G e).domRestrict put) := by
    rw [show (region G e).domRestrict put = Subtype.val ∘ F from funext he]
    exact (block_open c₀ J).isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding
  have hi : put '' region G e = collarBlock c₀ J := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (he ⟨x,hx⟩).symm ▸ (F ⟨x,hx⟩).property
    intro hy
    obtain ⟨x,hx⟩ := F.surjective ⟨y,hy⟩
    exact ⟨_,x.property,(he x).trans (congrArg Subtype.val hx)⟩
  have ho : ∀ t : CollarDom c₀.right, c₀.right.width/2 < t.2.val →
      J.old (c₀.right.j t) = put (inward G c₀.right t) := by
    intro t ht
    have hx : inward G c₀.right t ∈ region G e :=
      .inl ((lower_range S p G c₀ _).mp (mem_range_self _))
    exact ((he ⟨_,hx⟩).trans (hF t hx ht)).symm
  exact ⟨⟨J,fix,hs,put,emb,hi,ho,deep_test S p G c₀ J emb hs ho⟩,rfl,he⟩

theorem relative_exists (hfoot : ∀ v : Wall k (q+1),
    let x := block p.axes (v.1.val,v.2.val)
    ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) :
    ∃ e : Width, e.val ≤ p.w.val ∧ ∃ R : Relative S p G c₀ e,
      ∃ (r : ℝ) (h : Room w r), 4*e.val < r ∧
      ∀ v : Handle k (q+1), ∀ hv, (⟨handleIn S p G v,hv⟩ : region G e) ∉
        range (modelTube G h) → R.put (handleIn S p G v) = R.push.block v := by
  obtain ⟨e,r,b,h,hr,he,hs,T,E,f,hf,_,fix,sm⟩ := common_width S p (w := w) c₀
  let P₀ := transportPush S.glue.toPushout E
  obtain ⟨F,hF,hv⟩ := topological_comparison S p G c₀ P₀ hfoot h hs hr
  obtain ⟨R,hJ,hR⟩ := relative_of_equiv S p G c₀ P₀ fix sm F hF
  refine ⟨e,he,R,r,h,hs,fun v hz hn => ?_⟩
  rw [hJ]
  exact (hR ⟨_,hz⟩).trans (hv v hz hn)

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Interior
open Set Filter Topology HandleData SurgeryData SmoothManifolds FirstChart
open Domain
open CancelData (Point Width H P)
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  {e : Width} {r : ℝ} {U : Set (Wall k (q+1))}

abbrev Triple (k q : ℕ) := V k × V (q+1) × ℝ
def reflect (v : Triple k q) : Triple k q := (v.1,v.2.1,-v.2.2)
def param (z : Band U r) : Triple k q := (z.1.val.1.val,z.1.val.2.val,z.2.val)
def send (p : Prepared S.endMap N) (z : Band U r) : Point k q :=
  side p.axes (reflect (param z))

def window (w : B.WidthChoice) (U : Set (Wall k (q+1))) (r : ℝ) :=
  {z : Band U r | |z.2.val| < 1 ∧ send p z ∈ w.main}

omit [NeZero k] [NeZero q] in
lemma param_emb : IsEmbedding (param (U := U) (r := r)) := by
  let i : Wall k (q+1) → V k × V (q+1) := fun v => (v.1.val,v.2.val)
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact (Homeomorph.prodAssoc _ _ _).isEmbedding.comp
    ((hi.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal)

lemma positive (p : Prepared S.endMap N) (z : Band U r) (hz : |z.2.val| < 1) :
    0 < 3 + (p.axes.split z.1.val.2.val).1 - -z.2.val := by
  linarith [(abs_lt.mp hz).1,firstBound p.axes z.1.val.2.val,z.1.val.2.property]

lemma center (p : Prepared S.endMap N) (z : Band U r) (hz : z.2.val = 0) :
    send p z = block p.axes (z.1.val.1.val,z.1.val.2.val) :=
  (sideFacts p.axes _ z.1.val.1.property _ _ (positive p z (by simp [hz]))).2.2.2.2.2.2
    (neg_eq_zero.mpr hz)

lemma read_send (p : Prepared S.endMap N) (z : Band U r) (hz : |z.2.val| < 1) :
    reflect (recover p.axes (send p z)) = param z ∧
    P (send p z) = 1 - ‖z.1.val.2.val‖^2 ∧ (send p z).1 ≠ 0 := by
  have h := positive p z hz
  obtain ⟨_,_,he,_,hp,_⟩ := sideFacts p.axes _ z.1.val.1.property _ _ h
  change reflect (recover p.axes (side p.axes (z.1.val.1.val,z.1.val.2.val,-z.2.val))) = _ ∧ _
  rw [he]
  refine ⟨Prod.ext rfl (Prod.ext rfl (neg_neg _)),hp,?_⟩
  exact smul_ne_zero (Real.sqrt_pos.mpr h).ne'
    (norm_ne_zero_iff.mp (by change ‖z.1.val.1.val‖ ≠ 0; rw [z.1.val.1.property]; norm_num))

lemma send_cont (p : Prepared S.endMap N) (z : Band U r) (hz : |z.2.val| < 1) :
    ContinuousAt (send p) z := by
  exact (sideFacts p.axes _ z.1.val.1.property _ _ (positive p z hz)).1.continuousAt.comp (f := reflect ∘ (param (U := U) (r := r))) (x := z)
    (show Continuous (reflect ∘ (param (U := U) (r := r))) by unfold reflect param; fun_prop).continuousAt

lemma window_open : IsOpen (window w U r) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((isOpen_lt continuous_snd.subtype_val.abs continuous_const).mem_nhds hz.1)
    ((send_cont p z hz.1) (w.mainOpen.mem_nhds hz.2))

lemma send_open (hu : IsOpen U) (hi : U ⊆ {v | ‖v.2.val‖ < 1}) :
    IsOpenEmbedding ((window w U r).domRestrict (send p)) := by
  have hj := param_emb (U := U) (r := r)
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.mpr
    fun z => (send_cont p z.val z.property.1).comp continuousAt_subtype_val) ?_ ?_
  · intro x y h
    apply Subtype.ext
    apply hj.injective
    exact (read_send p _ x.property.1).1.symm.trans
      ((congrArg (reflect ∘ recover p.axes) h).trans (read_send p _ y.property.1).1)
  intro O hV
  obtain ⟨T,hT,hTV⟩ := (hj.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff.mp hV
  let i : Wall k (q+1) → V k × V (q+1) := fun v => (v.1.val,v.2.val)
  have he : IsEmbedding i := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  obtain ⟨W,hW,hWU⟩ := he.isInducing.isOpen_iff.mp hu
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  let x := send p z.val
  change _ ∈ 𝓝 x
  have hr := read_send p z.val z.property.1
  let b : Point k q → Triple k q := reflect ∘ recover p.axes
  have hb : b x = param z.val := hr.1
  have cb : ContinuousAt b x := by
    have cr := (sideFacts p.axes _ z.val.1.val.1.property _ _
      (positive p z.val z.property.1)).2.1.continuousAt
    exact (show Continuous (reflect (k := k) (q := q)) by unfold reflect; fun_prop).continuousAt.comp cr
  have ht : b x ∈ T := by rw [hb]; exact show z ∈ (param ∘ Subtype.val) ⁻¹' T by rwa [hTV]
  have hw : ((b x).1,(b x).2.1) ∈ W := by
    rw [hb]
    change z.val.1.val ∈ i ⁻¹' W
    rw [hWU]; exact z.val.1.property
  have hn : ‖(b x).2.1‖ < 1 := by rw [hb]; exact hi z.val.1.property
  have hI : (b x).2.2 ∈ Ioo (-r) r := by rw [hb]; exact z.val.2.property
  have ha : |(b x).2.2| < 1 := by rw [hb]; exact z.property.1
  filter_upwards [cb.eventually (hT.eventually_mem ht),
    (cb.fst.prodMk cb.snd.fst).eventually (hW.eventually_mem hw),
    cb.snd.fst.norm.eventually (gt_mem_nhds hn),cb.snd.snd.eventually (isOpen_Ioo.eventually_mem hI),
    cb.snd.snd.abs.eventually (gt_mem_nhds ha),w.mainOpen.eventually_mem z.property.2,
    continuous_fst.continuousAt.eventually (eventually_ne_nhds hr.2.2)] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨hn',hy⟩ := inverseSide p.axes y h₇
  let v : Wall k (q+1) := (⟨(b y).1,hn'⟩,⟨(b y).2.1,h₃.le⟩)
  have hv : v ∈ U := by rw [← hWU]; exact h₂
  let t : Band U r := (⟨v,hv⟩,⟨(b y).2.2,h₄⟩)
  have ht' : send p t = y := by
    have eq : reflect (param t) = recover p.axes y :=
      Prod.ext rfl (Prod.ext rfl (neg_neg _))
    rw [send,eq,hy]
  exact ⟨⟨t,h₅,ht'.symm ▸ h₆⟩,by rw [← hTV]; exact h₁,ht'⟩

lemma model_mem (z : window w U r) :
    G.chart ⟨send p z.val,z.property.2⟩ ∈ region G e := by
  apply (region_chart G e _).mpr
  have hn := z.val.1.val.2.property
  have hp : 0 ≤ P (send p z.val) := by
    rw [(read_send p z.val z.property.1).2.1]
    nlinarith [norm_nonneg z.val.1.val.2.val]
  exact hp.trans ((le_max_right _ _).trans ((p.r e.val e.property).choose_spec.2.2.2.2 _ _).1)

def model (e : Width) (z : window w U r) : region G e :=
  ⟨G.chart ⟨send p z.val,z.property.2⟩,model_mem G z⟩

lemma model_open (e : Width) (hu : IsOpen U) (hi : U ⊆ {v | ‖v.2.val‖ < 1}) :
    IsOpenEmbedding (model (U := U) (r := r) G e) := by
  let i := fun z : window w U r => (⟨send p z.val,z.property.2⟩ : w.main)
  have he : IsOpenEmbedding i := IsOpenEmbedding.of_comp i w.mainOpen.isOpenEmbedding_subtypeVal
    (send_open hu hi)
  have hj := G.chartOpen.comp he
  have ho : IsEmbedding (model (U := U) (r := r) G e) :=
    .of_comp (hj.continuous.subtype_mk _) continuous_subtype_val hj.isEmbedding
  refine ⟨ho,?_⟩
  have eq : range (model (U := U) (r := r) G e) = Subtype.val ⁻¹' range (G.chart ∘ i) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x,rfl⟩
    rintro ⟨x,hx⟩; exact ⟨x,Subtype.ext hx⟩
  rw [eq]
  exact hj.isOpen_range.preimage continuous_subtype_val

lemma send_test {n} (s : Set (ModelData.Euclidean n)) (f : s → window w U r) (z : s) :
    bandPlots U r s (Subtype.val ∘ f) z ↔ Good z (send p ∘ Subtype.val ∘ f) := by
  let i : window w U r → Triple k q := param ∘ Subtype.val
  let j : window w U r → Point k q := send p ∘ Subtype.val
  let a := fun y : Triple k q => 3 + (p.axes.split y.2.1).1 - -y.2.2
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_const.add (p.axes.split.contDiff.comp contDiff_snd.fst).fst).sub contDiff_snd.snd.neg
  change ambient i s f z ↔ ambient j s f z
  constructor
  · intro h
    have hs : ContDiffOn ℝ ∞ (side p.axes ∘ reflect (k := k)) {y | 0 < a y} := by
      intro y hy
      exact (((ha.contDiffAt.sqrt (show 0 < a y from hy).ne').smul contDiffAt_fst).prodMk
        (contDiffAt_snd.snd.neg.prodMk
          (p.axes.split.contDiff.comp contDiff_snd.fst).snd.contDiffAt)).contDiffWithinAt
    exact Surgery.Radial.ambient_comp h (isOpen_lt continuous_const ha.continuous)
      (positive p (f z).val (f z).property.1) hs
  intro h
  have hs : ContDiffOn ℝ ∞ (reflect ∘ recover (k := k) p.axes) {y | y.1 ≠ 0} := by
    intro y hy
    exact ((((contDiffAt_fst.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul
      contDiffAt_fst).prodMk ((smoothTrans p.axes).contDiffAt.prodMk
        contDiffAt_snd.fst.neg)).contDiffWithinAt
  have eq : (reflect ∘ recover p.axes) ∘ j = i :=
    funext fun t => (read_send p t.val t.property.1).1
  have hg := Surgery.Radial.ambient_comp h (isOpen_ne_fun continuous_fst continuous_const)
    (read_send p (f z).val (f z).property.1).2.2 hs
  rwa [eq] at hg

lemma model_product (e : Width) (hu : IsOpen U) (hi : U ⊆ {v | ‖v.2.val‖ < 1}) :
    openProduct (fun s f z => bandPlots U r s (Subtype.val ∘ f) z)
      (fun s f z => plots G s (Subtype.val ∘ f) z) (model G e) := by
  refine ⟨model_open G e hu hi,?_⟩
  intro x n s f z _
  let g := Subtype.val ∘ model G e ∘ f
  have hm : g z ∈ (modelRead G).source := by rw [model_source]; exact ⟨_,rfl⟩
  have eq : (fun y => (modelRead G (g y)).val) = send p ∘ Subtype.val ∘ f :=
    funext fun y => congrArg Subtype.val (model_chart G ⟨send p (f y).val,(f y).property.2⟩)
  refine (send_test s f z).trans ?_
  change Good z _ ↔ plots G s g z
  constructor
  · intro hg
    have hc : ContinuousAt g z := by
      obtain ⟨V,o,m,F,d,a⟩ := hg
      have ht := ((d.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr a
      exact G.chartOpen.continuous.continuousAt.comp (IsInducing.subtypeVal.continuousAt_iff.mpr ht)
    rw [← eq] at hg
    exact ⟨hc,fun _ => hg,fun ho => (overlap_test G hc hm ho).mp hg⟩
  intro hg
  rw [← eq]
  exact hg.2.1 hm

lemma at_zero (t : Band U r) (ht : t.2.val = 0) : t ∈ window w U r := by
  refine ⟨by simp [ht],?_⟩
  rw [center p t ht]
  have hv := handle_mem S p (wall t.1.val)
  exact w.patchMain ⟨hv.1,.inl ((neg_nonpos.mpr p.w.property.le).trans hv.2)⟩

lemma zero_eq (x : window w U r) (ht : x.val.2.val = 0) :
    (model G e x).val = handleIn S p G (wall x.val.1.val) :=
  congrArg G.chart (Subtype.ext (center p x.val ht))

/-- Local comparison on the interior of the attaching face. The two sides
use the same signed parameter, positive toward the original cobordism. -/
theorem signed_comparison (e : Width) (v : Wall k (q+1))
    (hv : S.glue.old (C.outgoing.map (a.a v)) ∉ S.glue.rounding.zone) :
    ∃ (U : Set (Wall k (q+1))) (r : ℝ), IsOpen U ∧ v ∈ U ∧ 0 < r ∧
      U ⊆ {t | ‖t.2.val‖ < 1} ∧
      ∃ j : window w U r → D.W.X,
        IsOpenEmbedding (model (U := U) (r := r) G e) ∧ IsOpenEmbedding j ∧
        (∀ x : window w U r, x.val.2.val = 0 →
          (model G e x).val = handleIn S p G (wall x.val.1.val) ∧
          j x = S.glue.old (C.outgoing.map (a.a x.val.1.val))) ∧
        ∀ {n} (s : Set (ModelData.Euclidean n)) (f : s → window w U r) (z : s),
          plots G s (Subtype.val ∘ model G e ∘ f) z ↔ charts D.W.smooth s (j ∘ f) z := by
  obtain ⟨U,r,hu,hv',hr,hi,j,l,b,hj,_,_,h₀,hj'⟩ := S.glue.glue v hv
  refine ⟨U,r,hu,hv',hr,hi,j ∘ Subtype.val,model_open G e hu hi,
    hj.1.comp window_open.isOpenEmbedding_subtypeVal,?_,?_⟩
  · intro x ht
    let y : U × Ico (0:ℝ) r := (x.val.1,⟨0,le_rfl,hr⟩)
    refine ⟨zero_eq G x ht,?_⟩
    exact (hj' y x.val.2 ht.symm).1.trans (congrArg S.glue.old (h₀ y rfl).1)
  intro n s f z
  exact ((model_product G e hu hi).2 _ n s f z rfl).symm.trans
    (hj.2 _ n s (Subtype.val ∘ f) z rfl)

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Interior

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds FirstChart
open Domain Marking
open CancelData (Point Width H P)
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c₀ : Collared C}
attribute [local instance] Surgery.Radial.ballCompact

def cap (G : UnionSpace w.transition) (e : Width) : Set (region G e) :=
  {z | -(w.ε/2) ≤ height G z.val}

namespace Relative
variable (R : Relative S p G c₀ e)
lemma beyond (z : region G e) :
    R.put z.val ∈ R.push.old '' Deep.outside c₀ ↔ height G z.val < -(w.ε/2) := by
  have hn := scale_neg c₀.right (w := w)
  have he := scale_width c₀.right (w := w)
  constructor
  · rintro ⟨x,hx,h⟩
    have hi : R.push.old x ∈ collarBlock c₀ R.push := by
      rw [h,← R.image]
      exact ⟨_,z.property,rfl⟩
    obtain ⟨t,rfl⟩ := (collarBlock_old c₀ R.push x).mp hi
    have ht := (Deep.depth c₀ t).mp hx
    have hu : inward G c₀.right t ∈ region G e :=
      .inl ((lower_range S p G c₀ _).mp (mem_range_self _))
    have eq : (⟨_,hu⟩ : region G e) = z :=
      R.emb.injective ((R.overlap t ht).symm.trans h)
    have ht' : z.val = inward G c₀.right t := congrArg Subtype.val eq.symm
    rw [ht',inward,height_old]
    change scale c₀.right w * t.2.val < _
    linarith [mul_lt_mul_of_neg_left ht hn]
  intro hz
  obtain ⟨t,ht⟩ := (lower_range S p G c₀ z.val).mpr (by linarith [w.pos])
  rw [← ht,inward,height_old] at hz
  change scale c₀.right w * t.2.val < _ at hz
  have hd : c₀.right.width/2 < t.2.val := by
    by_contra! h
    linarith [mul_le_mul_of_nonpos_left h hn.le]
  exact ⟨_,(Deep.depth c₀ t).mpr hd,(R.overlap t hd).trans (congrArg R.put ht)⟩

lemma cap_image :
    (region G e).domRestrict R.put '' cap G e =
      R.push.old '' (Deep.outside c₀)ᶜ ∪ range R.push.block := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hy : R.put z.val ∈ collarBlock c₀ R.push := by
      rw [← R.image]; exact ⟨_,z.property,rfl⟩
    rcases hy with ⟨x,_,hx⟩|h
    · exact .inl ⟨x,fun hn => (not_lt.mpr hz) ((R.beyond z).mp ⟨x,hn,hx⟩),hx⟩
    exact .inr h
  intro h
  have hy : y ∈ collarBlock c₀ R.push ∧ y ∉ R.push.old '' Deep.outside c₀ := by
    rcases h with ⟨x,hx,rfl⟩|⟨v,rfl⟩
    · exact ⟨(collarBlock_old c₀ R.push x).mpr ((Deep.covers c₀ x).resolve_left hx),
        fun h => hx (R.push.oldEmb.injective.mem_set_image.mp h)⟩
    refine ⟨.inr (mem_range_self _),?_⟩
    rintro ⟨x,hx,he⟩
    obtain ⟨v,hv,_⟩ := (R.push.meet _ _).mp he
    change C.outgoing.map (a.a v) = x at hv
    exact Deep.not_outgoing c₀ (a.a v) (hv.symm ▸ hx)
  obtain ⟨z,hz,rfl⟩ := R.image.symm ▸ hy.1
  exact ⟨⟨z,hz⟩,le_of_not_gt (mt (R.beyond ⟨z,hz⟩).mpr hy.2),rfl⟩

include R in
lemma compact_cap : IsCompact (cap G e) := by
  have := C.compact
  rw [R.emb.isEmbedding.isCompact_iff,R.cap_image]
  exact ((Deep.opened c₀).isClosed_compl.isCompact.image R.push.oldEmb.continuous).union
    (isCompact_range R.push.blockEmb.continuous)

/-- Corrections may change the parametrization in the compact cap. Agreement
on the deep side suffices to preserve the precise image and overlap. -/
theorem correct (he : e.val ≤ p.w.val) (F : D.W.X ≃ₜ D.W.X)
    (fixed : ∀ y ∈ R.push.old '' Deep.outside c₀, F y = y)
    (test : ∀ z ∈ cap G e,
      matchesAt (fun s f x => plots G s (Subtype.val ∘ f) x) (charts D.W.smooth)
        ((region G e).domRestrict (F ∘ R.put)) z)
    (marked : ∀ (x : w.main) (y : markedSet p e), x.val = y.val →
      F (R.put (G.chart x)) = D.outgoing.map (boundaryMap he y)) :
    Nonempty (Presentation G c₀ e) := by
  have hf (t : CollarDom c₀.right) (ht : c₀.right.width/2 < t.2.val) :
      R.push.old (c₀.right.j t) = (F ∘ R.put) (inward G c₀.right t) := by
    rw [Function.comp_apply,← R.overlap t ht,fixed _ ⟨_,(Deep.depth c₀ t).mpr ht,rfl⟩]
  have hi : (F ∘ R.put) '' region G e = collarBlock c₀ R.push := by
    rw [Set.image_comp,R.image]
    ext y
    by_cases hy : y ∈ collarBlock c₀ R.push
    · refine iff_of_true ⟨F.symm y,?_,F.apply_symm_apply y⟩ hy
      rcases collarBlock_cover c₀ R.push (F.symm y) with h|h
      · rwa [← fixed _ h,F.apply_symm_apply]
      exact h
    have h := fixed _ ((collarBlock_cover c₀ R.push y).resolve_right hy)
    exact iff_of_false (by rintro ⟨x,hx,hxy⟩; exact hy (F.injective (hxy.trans h.symm) ▸ hx)) hy
  have em : IsOpenEmbedding ((region G e).domRestrict (F ∘ R.put)) :=
    F.isOpenEmbedding.comp R.emb
  obtain ⟨ha,hd⟩ := extension_markings he G (F ∘ R.put) marked
  refine ⟨⟨R.push,R.fixed,R.smooth,F ∘ R.put,⟨em,?_⟩,hi,hf,ha,fun b _ => hd b⟩⟩
  intro z
  rcases le_or_gt (-(w.ε/2)) (height G z.val) with h|h
  · exact test z h
  exact deep_test S p G c₀ R.push em R.smooth hf z h

end Relative
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
universe u

/-- The relative comparison keeps the supplied collar. Only the attaching
patch equation is needed for this stage of the comparison. -/
theorem relativeBase : relativeBaseType.{u} := by
  intro d k q _ _ A L M C D a N S p c₀ _ B hfoot _ w G
  obtain ⟨e,he,R,_⟩ := relative_exists S p G c₀ hfoot
  exact ⟨e,he,⟨R⟩⟩

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
