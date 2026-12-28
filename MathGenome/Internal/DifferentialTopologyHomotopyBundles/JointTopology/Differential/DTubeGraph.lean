import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeGraph
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.BallTube
open HandleData Set Filter Topology
open scoped ContDiff
namespace GraphChange
open private RoundCompare.rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

/-- Lower the graph by a nonnegative amount, returning to the identity
above it. There is no smallness requirement on the displacement. -/
def lower (δ a b s : ℝ) : ℝ :=
  s + (Real.smoothTransition ((s-a)/δ) - 1) * b

variable {δ : ℝ}

lemma positive (hd : 0 < δ) (a b : ℝ) (hb : 0 ≤ b) (s : ℝ) :
    0 < deriv (lower δ a b) s := by
  let h := fun t : ℝ => Real.smoothTransition ((t-a)/δ)
  have hs : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hm : Monotone h := fun _ _ hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub hxy (le_refl a)) hd.le)
  have he := (hasDerivAt_id' s).add ((((hs.differentiable (by simp) s).hasDerivAt).sub_const
    1).mul_const b)
  change 0 < deriv (fun t => t + (h t - 1) * b) s
  rw [show deriv (fun t => t + (h t - 1) * b) s = _ from he.deriv]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hm.deriv_nonneg hb)

lemma high (a b s : ℝ) (hd : 0 < δ) (h : a + δ ≤ s) : lower δ a b s = s := by
  simp [lower,Real.smoothTransition.one_of_one_le
    (show 1 ≤ (s-a)/δ by rw [le_div_iff₀ hd]; linarith)]

lemma base (a b : ℝ) : lower δ a b a = a - b := by
  simp [lower, Real.smoothTransition.zero_of_nonpos, sub_eq_add_neg]

lemma onto (hd : 0 < δ) (a b : ℝ) (hb : 0 ≤ b) :
    Function.Surjective (lower δ a b) := by
  intro y
  let t := max y (a+δ)
  have hc : Continuous (lower δ a b) := by
    unfold lower
    have := Real.smoothTransition.continuous
    fun_prop
  have hle : lower δ a b y ≤ y := add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.smoothTransition.le_one _)) hb)
  have hy : y ≤ t := le_max_left _ _
  obtain ⟨s,_,he⟩ := intermediate_value_Icc hy hc.continuousOn
    (show y ∈ Icc (lower δ a b y) (lower δ a b t) from
      ⟨hle,by rw [high _ _ _ hd (le_max_right _ _)]; exact hy⟩)
  exact ⟨s,he⟩

def liftLine (δ a b : ℝ) := Function.invFun (lower δ a b)

lemma smoothLift (hd : 0 < δ) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hn : ∀ w, 0 ≤ b w) :
    ContDiff ℝ ∞ (fun p : Plane => liftLine δ (a p.1) (b p.1) p.2) := by
  let H := fun q : Plane × ℝ => lower δ (a q.1.1) (b q.1.1) q.2 - q.1.2
  have hs : ContDiff ℝ ∞ H := by
    unfold H lower
    have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    fun_prop
  have hr (p : Plane) := Function.rightInverse_invFun (onto hd (a p.1) _ (hn p.1)) p.2
  refine contDiff_iff_contDiffAt.mpr fun p => RoundCompare.rootSmooth (L := H)
    isOpen_univ (mem_univ _) (sub_eq_zero.mpr (hr p)) hs.contDiffAt ?_ ?_
  · let y := liftLine δ (a p.1) (b p.1) p.2
    have h := positive hd (a p.1) _ (hn p.1) y
    have h' := differentiableAt_of_deriv_ne_zero h.ne'
    exact (((h'.hasDerivAt.sub_const p.2).deriv).symm ▸ h :
      0 < deriv (fun t => lower δ (a p.1) (b p.1) t - p.2) y)
  · exact Eventually.of_forall fun q t _ ht =>
      (strictMono_of_deriv_pos (positive hd (a q.1) _ (hn q.1))).injective
        ((hr q).trans (sub_eq_zero.mp ht).symm)


def dropBy (a b : ℝ) := (a-b+1)^2/4

lemma drop_nn (a b : ℝ) : 0 ≤ dropBy a b := by unfold dropBy; positivity

def move (δ a b s : ℝ) :=
  liftLine δ b (dropBy b a) (lower δ a (dropBy a b) s)

variable (hd : 0 < δ)
include hd

lemma equation (a b s : ℝ) :
    lower δ b (dropBy b a) (move δ a b s) = lower δ a (dropBy a b) s :=
  Function.rightInverse_invFun (onto hd b _ (drop_nn b a)) _

lemma increasing (a b : ℝ) : StrictMono (move δ a b) := by
  intro x y h
  apply (strictMono_of_deriv_pos (positive hd b _ (drop_nn b a))).lt_iff_lt.mp
  rw [equation hd,equation hd]
  exact strictMono_of_deriv_pos (positive hd a _ (drop_nn a b)) h

lemma inverse (a b s : ℝ) : move δ b a (move δ a b s) = s := by
  apply (strictMono_of_deriv_pos (positive hd a _ (drop_nn a b))).injective
  rw [equation hd,equation hd]

lemma onGraph (a b : ℝ) : move δ a b a = b := by
  apply (strictMono_of_deriv_pos (positive hd b _ (drop_nn b a))).injective
  rw [equation hd,base,base]
  unfold dropBy
  ring

lemma above (a b s : ℝ) : b ≤ move δ a b s ↔ a ≤ s := by
  simpa only [onGraph hd] using (show move δ a b a ≤ move δ a b s ↔ a ≤ s from
    (increasing hd a b).le_iff_le)

lemma fixed (a b s : ℝ) (h : a = b ∨ (a + δ ≤ s ∧ b + δ ≤ s)) :
    move δ a b s = s := by
  apply (strictMono_of_deriv_pos (positive hd b _ (drop_nn b a))).injective
  rw [equation hd]
  rcases h with rfl|⟨h₁,h₂⟩
  · rfl
  rw [high _ _ _ hd h₁,high _ _ _ hd h₂]

theorem smoothMove {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : Plane => move δ (a p.1) (b p.1) p.2) := by
  have h := smoothLift hd hb (b := fun w => dropBy (b w) (a w))
    (by unfold dropBy; fun_prop) (fun w => drop_nn _ _)
  apply h.comp (f := fun p : Plane =>
    (p.1,lower δ (a p.1) (dropBy (a p.1) (b p.1)) p.2))
  have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold lower dropBy
  fun_prop

omit hd
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {A : Pushout W Y a}

lemma outer (R : Rounding A) :
    ∃ t, R.support < t ∧ t < R.radius ∧
      ∀ p ∈ square R.radius, p ∉ square t →
        (R.graph (p.1-p.2) ≤ p.1+p.2 ↔ 0 ≤ p.1 ∨ 0 ≤ p.2) := by
  let I := Icc (-R.support) R.support
  let K : Set Plane := (I ×ˢ I) ∩ {p | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let j : K → angle R.radius := fun x => ⟨x.val,
    ⟨(abs_le.mpr x.property.1.1).trans_lt R.small,
     (abs_le.mpr x.property.1.2).trans_lt R.small⟩,x.property.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let F : K → Plane := fun x => (R.change (j x)).val
  have hf : Continuous F := continuous_subtype_val.comp (R.change.continuous.comp hj)
  let g : K → ℝ := fun x => max |(F x).1| |(F x).2|
  have hg : Continuous g := hf.fst.abs.max hf.snd.abs
  have hi : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr R.pos.le,R.pos.le⟩
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set K).Nonempty from ⟨⟨(0,0),⟨hi,hi⟩,Or.inl le_rfl⟩,mem_univ _⟩)
    hg.continuousOn
  have inside (y : R.domain) : y.val ∈ square R.radius := by
    exact ((Set.ext_iff.mp R.shape y.val).mp y.property).1
  have gx : g x < R.radius := max_lt (inside (R.change (j x))).1 (inside (R.change (j x))).2
  obtain ⟨t,ht,tr⟩ := exists_between (max_lt R.small gx)
  obtain ⟨st,gt⟩ := max_lt_iff.mp ht
  refine ⟨t,st,tr,fun p hp hn => ?_⟩
  have ns : p ∉ square R.support := fun h => hn ⟨h.1.trans st,h.2.trans st⟩
  have eq : p ∈ R.domain ↔ R.graph (p.1-p.2) ≤ p.1+p.2 := by
    rw [R.shape]
    exact and_iff_right hp
  rw [← eq]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := R.change.surjective ⟨p,h⟩
    have ey : (R.change y).val = p := congrArg Subtype.val hy
    by_cases hys : y.val ∈ square R.support
    · let z : K := ⟨y.val,⟨abs_le.mp hys.1.le,abs_le.mp hys.2.le⟩,y.property.2⟩
      have hz : g z < t := lt_of_le_of_lt (hm (mem_univ z)) gt
      apply False.elim
      apply hn
      rw [← ey]
      exact max_lt_iff.mp hz
    rw [← ey,R.fixed y hys]
    exact y.property.2
  · intro h
    let y : angle R.radius := ⟨p,hp,h⟩
    exact (show (R.change y).val = p from R.fixed y ns) ▸ (R.change y).property

def xy (w s : ℝ) : Plane := ((s+w)/2,(s-w)/2)
@[simp] lemma diff_xy (w s : ℝ) : (xy w s).1 - (xy w s).2 = w := by simp [xy]; ring
@[simp] lemma sum_xy (w s : ℝ) : (xy w s).1 + (xy w s).2 = s := by simp [xy]; ring
@[simp] lemma xy_eta (p : Plane) : xy (p.1-p.2) (p.1+p.2) = p := by
  ext <;> simp [xy]

lemma diamond (w s r : ℝ) : xy w s ∈ square r ↔ |w|-2*r < s ∧ s < 2*r-|w| := by
  simp only [xy,square,mem_ofPred_eq,abs_lt]
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]
    constructor <;> intro H <;> (repeat' apply And.intro) <;> linarith
  · rw [abs_of_nonpos h]
    constructor <;> intro H <;> (repeat' apply And.intro) <;> linarith

lemma sides (w s : ℝ) : (0 ≤ (xy w s).1 ∨ 0 ≤ (xy w s).2) ↔ -|w| ≤ s := by
  simp only [xy]
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]
    exact ⟨fun H => by rcases H with H|H <;> linarith, fun H => Or.inl (by linarith)⟩
  · rw [abs_of_nonpos h]
    exact ⟨fun H => by rcases H with H|H <;> linarith, fun H => Or.inr (by linarith)⟩

variable {t r : ℝ} {f g : ℝ → ℝ}

def Exterior (f : ℝ → ℝ) (t r : ℝ) : Prop :=
  ∀ w s : ℝ, |w|-2*r < s → s < 2*r-|w| →
    ¬ (|w|-2*t < s ∧ s < 2*t-|w|) → (f w ≤ s ↔ -|w| ≤ s)

lemma tail (H : Exterior f t r) {w : ℝ} (hw : t ≤ |w|) (hr : |w| < r) :
    f w = -|w| := by
  have h := abs_nonneg w
  apply le_antisymm
  · exact (H w (-|w|) (by linarith) (by linarith) (by intro h'; linarith)).mpr le_rfl
  by_contra! he
  let s := max (f w) (-r)
  have hs : s < -|w| := max_lt he (by linarith)
  have hl : -r ≤ s := le_max_right _ _
  exact (not_le.mpr hs) ((H w s (by linarith) (by linarith)
    (by intro h'; linarith)).mp (le_max_left _ _))

def Bounded (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ w : ℝ, |w| ≤ t → |w|-2*t ≤ f w ∧ f w ≤ 2*t-|w|

lemma bounds (H : Exterior f t r) (tr : t < r) : Bounded f t := by
  intro w hw
  rcases hw.eq_or_lt with he|he
  · have eq := tail H he.ge (hw.trans_lt tr)
    constructor <;> linarith [abs_nonneg w]
  have h := abs_nonneg w
  constructor
  · by_contra! hf
    have := (H w (|w|-2*t) (by linarith) (by linarith)
      (by intro h'; linarith)).mp hf.le
    linarith
  exact (H w (2*t-|w|) (by linarith) (by linarith) (by intro h'; linarith)).mpr (by linarith)

def splice (r : ℝ) (f g : ℝ → ℝ) (w : ℝ) := if |w| < r then f w else g w

lemma splice_data (H : Exterior f t r) (tr : t < r) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (gt : ∀ w, t ≤ |w| → g w = -|w|) :
    ContDiff ℝ ∞ (splice r f g) ∧ Bounded (splice r f g) t ∧
    (∀ w, t ≤ |w| → splice r f g w = g w) ∧
    ∀ p ∈ square r, (f (p.1-p.2) ≤ p.1+p.2 ↔ splice r f g (p.1-p.2) ≤ p.1+p.2) := by
  have eq (w : ℝ) (hw : t ≤ |w|) : splice r f g w = g w := by
    unfold splice
    split
    · exact (tail H hw ‹_›).trans (gt w hw).symm
    · rfl
  refine ⟨contDiff_iff_contDiffAt.mpr fun w => ?_, fun w hw => ?_,eq,fun p hp => ?_⟩
  · by_cases h : |w| < r
    · apply hf.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact ite_eq_left hz
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds (tr.trans_le (not_lt.mp h)))] with z hz
    exact eq z (le_of_lt hz)
  · rw [splice,ite_eq_left (hw.trans_lt tr)]
    exact bounds H tr w hw
  · let w := p.1-p.2
    let s := p.1+p.2
    change f w ≤ s ↔ splice r f g w ≤ s
    unfold splice
    split
    · rfl
    rename_i h
    have hw : r ≤ |w| := not_lt.mp h
    rw [gt w (tr.le.trans hw)]
    have hp' : xy w s ∈ square r := by simpa [w,s]
    obtain ⟨hl,hu⟩ := (diamond w s r).mp hp'
    let z := min s (|w|-2*t)
    have hz : |w|-2*r < z := lt_min hl (by linarith)
    have zs : z ≤ s := min_le_left _ _
    have zt : z ≤ |w|-2*t := min_le_right _ _
    have fz := (H w z hz (by linarith) (by intro hh; linarith)).mpr (by linarith)
    exact iff_of_true (fz.trans zs) (by linarith)

def act (δ : ℝ) (f g : ℝ → ℝ) (p : Plane) : Plane :=
  xy (p.1-p.2) (move δ (f (p.1-p.2)) (g (p.1-p.2)) (p.1+p.2))

lemma act_smooth (hd : 0 < δ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (act δ f g) := by
  have h := (smoothMove hd hf hg).comp
    (f := fun p : Plane => (p.1-p.2,p.1+p.2)) (by fun_prop)
  change ContDiff ℝ ∞ (fun p : Plane =>
    move δ (f (p.1-p.2)) (g (p.1-p.2)) (p.1+p.2)) at h
  unfold act xy
  exact ((h.add (contDiff_fst.sub contDiff_snd)).div_const 2).prodMk
    ((h.sub (contDiff_fst.sub contDiff_snd)).div_const 2)

lemma undo (hd : 0 < δ) (f g : ℝ → ℝ) (p : Plane) :
    act δ g f (act δ f g p) = p := by simp only [act,diff_xy,sum_xy,inverse hd,xy_eta]

def region (r : ℝ) (f : ℝ → ℝ) : Set Plane :=
  {p | p ∈ square r ∧ f (p.1-p.2) ≤ p.1+p.2}

lemma acts (hd : 0 < δ) (hr : t+δ < r) (hf : Bounded f t) (hg : Bounded g t)
    (he : ∀ w, t ≤ |w| → f w = g w) (p : Plane) (hp : p ∈ region r f) :
    act δ f g p ∈ region r g ∧ (p ∉ square (t+δ) → act δ f g p = p) := by
  let w := p.1-p.2
  let s := p.1+p.2
  have h : f w ≤ s := hp.2
  have lower := (above hd (f w) (g w) s).mpr h
  have keep (e : move δ (f w) (g w) s = s) : act δ f g p = p := by
    change xy w (move δ (f w) (g w) s) = p
    rw [e]
    exact xy_eta p
  refine ⟨⟨?_,by simp only [act,diff_xy,sum_xy]; exact lower⟩,?_⟩
  · by_cases hh : move δ (f w) (g w) s = s
    · rw [keep hh]
      exact hp.1
    have hw : |w| < t := lt_of_not_ge fun ht =>
      hh (fixed hd _ _ _ (Or.inl (he w ht)))
    obtain ⟨_,fu⟩ := hf w hw.le
    obtain ⟨gl,gu⟩ := hg w hw.le
    apply (diamond w _ r).mpr
    refine ⟨by linarith,?_⟩
    have hs : s < 2*r-|w| := (diamond w s r |>.mp
      (by simp only [w,s,xy_eta]; exact hp.1)).2
    have hu := (increasing hd (f w) (g w)) hs
    rwa [fixed hd (f w) (g w) (2*r-|w|) (Or.inr ⟨by linarith,by linarith⟩)] at hu
  · intro hn
    apply keep
    apply fixed hd
    rcases le_total t |w| with hw|hw
    · exact Or.inl (he w hw)
    obtain ⟨fl,fu⟩ := hf w hw
    obtain ⟨_,gu⟩ := hg w hw
    have hs : 2*(t+δ)-|w| ≤ s := by
      by_contra! h'
      apply hn
      have := (diamond w s (t+δ)).mpr ⟨by linarith,h'⟩
      simpa only [w,s,xy_eta] using this
    exact Or.inr ⟨by linarith, by linarith⟩

lemma assemble (hd : 0 < δ) (hr : t+δ < r) (hf : Bounded f t) (hg : Bounded g t)
    (he : ∀ w, t ≤ |w| → f w = g w)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) :
    ∃ F : region r f ≃ₜ region r g,
      (∀ x, (F x).val.1 - (F x).val.2 = x.val.1 - x.val.2) ∧
      (∀ x, x.val ∉ square (t+δ) → (F x).val = x.val) ∧
      smoothRestriction F ∧ smoothRestriction F.symm := by
  have h := acts hd hr hf hg he
  have h' := acts hd hr hg hf (fun w hw => (he w hw).symm)
  have u := act_smooth hd sf sg
  have v := act_smooth hd sg sf
  let F : region r f ≃ₜ region r g := {
    toFun := fun p => ⟨act δ f g p.val,(h p.val p.property).1⟩
    invFun := fun p => ⟨act δ g f p.val,(h' p.val p.property).1⟩
    left_inv := fun p => Subtype.ext (undo hd f g p.val)
    right_inv := fun p => Subtype.ext (undo hd g f p.val)
    continuous_toFun := (u.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (v.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨F,fun x => diff_xy _ _,fun x => (h x.val x.property).2,
    fun _ => ⟨_,u,Eventually.of_forall fun _ => rfl⟩,
    fun _ => ⟨_,v,Eventually.of_forall fun _ => rfl⟩⟩

end GraphChange
open GraphChange

/-- A smooth change of the transverse plane compares an arbitrary rounding
with every sufficiently narrow standard concave rounding. -/
theorem compareGraph : compareGraphType := by
  intro n k q W Y a A R
  obtain ⟨t,st,tr,H⟩ := outer R
  have ht := R.pos.trans st
  have hx : Exterior R.graph t R.radius := by
    intro w s hl hu hn
    have h := H (xy w s) ((diamond _ _ _).mpr ⟨hl,hu⟩)
      (fun h => hn ((diamond _ _ _).mp h))
    rwa [diff_xy,sum_xy,sides] at h
  obtain ⟨δ,hd,hδ⟩ := exists_between (sub_pos.mpr tr)
  refine ⟨t/2,by linarith,fun e _ et P => ?_⟩
  let g := fun w => -P.f w
  have sg : ContDiff ℝ ∞ g := P.smooth.neg
  have gt (w : ℝ) (hw : t ≤ |w|) : g w = -|w| :=
    congrArg Neg.neg (P.tail w (by linarith))
  have bg : Bounded g t := by
    intro w hw
    unfold g
    obtain ⟨hl,hu⟩ := P.bounds w
    constructor
    · rcases le_total e |w| with h|h
      · rw [P.tail w h]
        linarith
      linarith
    linarith
  obtain ⟨sf,bf,eq,mem⟩ := splice_data hx tr R.smooth sg gt
  have dom : R.domain = region R.radius (splice R.radius R.graph g) := by
    rw [R.shape]
    ext p
    exact and_congr_right (mem p)
  refine ⟨t+δ,by linarith,by linarith,?_⟩
  rw [dom]
  exact assemble hd (by linarith : t+δ < R.radius) bf bg eq sf sg

end JointTopology.BallTube
