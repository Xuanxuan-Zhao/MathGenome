import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeCapEnd
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace JointTopology.BallTube.Meridian
open HandleData Set Filter Topology
open scoped ContDiff
open private rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

variable {d : ℕ} {φ : ℝ → ℝ} {e a : ℝ}

/-- Axial variable in which the cap has disk slices. -/
def axis (p : V d × ℝ) : ℝ := 2*p.2 + ‖p.1‖^2 - 1/2

def slice (φ : ℝ → ℝ) (y : ℝ) := 1/4 - φ (y-1/4)

lemma cap_iff (p : V d × ℝ) :
    φ ((p.2-1/4)-(1/2-p.2-‖p.1‖^2)) -
      ((p.2-1/4)+(1/2-p.2-‖p.1‖^2)) ≤ 0 ↔ ‖p.1‖^2 ≤ slice φ (axis p) := by
  unfold slice axis
  rw [show p.2-1/4-(1/2-p.2-‖p.1‖^2) = 2*p.2+‖p.1‖^2-1/2-1/4 by ring]
  constructor <;> intro h <;> linarith

/-- a is the squared tube radius. -/
structure Shape (φ : ℝ → ℝ) (e a : ℝ) : Prop where
  pos : 0 < e
  rad : 0 < a
  gap : a < 1/4-e
  smooth : ContDiff ℝ ∞ φ
  bounds : ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
    (e ≤ |w| → φ w = |w|)

def profile (φ ψ : ℝ → ℝ) (a y : ℝ) :=
  slice φ y + (a-y+ψ (a-y))/2

def full (φ ψ : ℝ → ℝ) (a y : ℝ) :=
  profile φ ψ a y + (-1-y-a+ψ (1+y+a))/2

variable {ψ : ℝ → ℝ} {δ : ℝ}

structure Smoothing (ψ : ℝ → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  bounds : ∀ w, |w| ≤ ψ w ∧ ψ w ≤ |w| + δ ∧ |deriv ψ w| ≤ 1 ∧
    (δ ≤ |w| → ψ w = |w|)

lemma smoothing_exists (hd : 0 < δ) : ∃ ψ, Smoothing ψ δ := by
  obtain ⟨ψ,hs,_,hb,_⟩ := DRound.exists_rounding δ hd
  exact ⟨ψ,hs,hb⟩

namespace Shape
variable (h : Shape φ e a)
include h

lemma low {y : ℝ} (hy : y ≤ 1/4-e) : slice φ y = y := by
  unfold slice
  rw [(h.bounds _).2.2.2 (le_trans (by linarith) (neg_le_abs _)),
    abs_of_nonpos (by linarith [h.pos])]
  ring

lemma high {y : ℝ} (hy : 1/4+e ≤ y) : slice φ y = 1/2-y := by
  unfold slice
  rw [(h.bounds _).2.2.2 (le_trans (by linarith) (le_abs_self _)),
    abs_of_nonneg (by linarith [h.pos])]
  ring

lemma sharp (x : V d) (t : ℝ) :
    (t ≤ 1/4 ∧ ‖x‖^2 ≤ a ∨ ‖x‖^2 ≤ slice φ (axis (x,t))) ↔
    ‖x‖^2 ≤ slice φ (axis (x,t)) + max 0 (a-axis (x,t)) := by
  by_cases hy : axis (x,t) ≤ a
  · rw [h.low (hy.trans h.gap.le), max_eq_right (sub_nonneg.mpr hy)]
    unfold axis at *
    dsimp at *
    constructor
    · rintro (⟨_,_⟩|_) <;> linarith
    · intro hx
      by_cases ht : t ≤ 1/4
      · left; exact ⟨ht, by linarith⟩
      · right; linarith
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hy)), add_zero]
  apply or_iff_right
  · rintro ⟨ht,hx⟩
    apply hy
    unfold axis
    linarith

/-- The rounded profile is exact away from the cap seam. -/
theorem round (p : Smoothing ψ δ) (hd : 0 < δ) (hg : a+δ < 1/4-e) :
    let F := profile φ ψ a
    ContDiff ℝ ∞ F ∧
      (∀ y, F y = slice φ y + max 0 (a-y) ∨ |a-y| < δ) ∧
      (∀ y, y ≤ a-δ → F y = a) ∧
      (∀ y, 1/4+e ≤ y → F y = 1/2-y) ∧
      (∀ y, y ≤ 1/4+e → min a (1/4-2*e) ≤ F y) ∧
      ∀ y, deriv F y ≤ 1 := by
  obtain ⟨hs,hb⟩ := p
  have exactAway (y : ℝ) (hy : δ ≤ |a-y|) : (profile φ ψ a) y = slice φ y + max 0 (a-y) := by
    unfold profile
    rw [(hb _).2.2.2 hy]
    rcases le_total 0 (a-y) with hy|hy
    · rw [abs_of_nonneg hy,max_eq_right hy]; ring
    · rw [abs_of_nonpos hy,max_eq_left hy]; ring
  refine ⟨?_,fun y => or_iff_not_imp_right.mpr (fun hn => exactAway y (le_of_not_gt hn)),
    ?_,?_,?_,?_⟩
  · have := h.smooth
    unfold profile slice
    fun_prop
  · intro y hy
    rw [exactAway y ((show δ ≤ a-y by linarith).trans (le_abs_self _)),
      h.low (by linarith),max_eq_right (by linarith)]
    ring
  · intro y hy
    rw [exactAway y ((show δ ≤ -(a-y) by linarith [h.pos]).trans (neg_le_abs _)),
      h.high hy,max_eq_left (by linarith [h.pos]),add_zero]
  · intro y hy
    have hu := (hb (a-y)).1
    unfold profile
    by_cases hl : y ≤ 1/4-e
    · apply le_trans (min_le_left _ _); rw [h.low hl]; linarith [le_abs_self (a-y)]
    · apply le_trans (min_le_right _ _); unfold slice
      have hv := (h.bounds (y-1/4)).2.1
      have hw : |y-1/4| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [neg_le_abs (a-y)]
  · intro y
    have dp := (h.smooth.differentiable (by simp) (y-1/4)).hasDerivAt.comp y
      ((hasDerivAt_id' y).sub_const (1/4))
    have dq := (hs.differentiable (by simp) (a-y)).hasDerivAt.comp y
      ((hasDerivAt_id' y).const_sub a)
    have D := (dp.const_sub (1/4)).add ((((hasDerivAt_id' y).const_sub a).add dq).div_const 2)
    rw [show deriv (profile φ ψ a) y = _ from D.deriv]
    linarith [(abs_le.mp (h.bounds (y-1/4)).2.2.1).1,(abs_le.mp (hb (a-y)).2.2.1).1]
end Shape

/-- After a horizontal dilation, the squared radius decreases to zero,
even on the broad flat part of the cap. -/
theorem decreasing {F : ℝ → ℝ} {m k : ℝ}
    (hs : ContDiff ℝ ∞ F) (hk : 0 < k) (hm : 1 < k*m)
    (hi : ∀ y, 1/4+e ≤ y → F y = 1/2-y)
    (lo : ∀ y, y ≤ 1/4+e → m ≤ F y)
    (slope : ∀ y, deriv F y ≤ 1) :
    ∀ y ≤ 1/2, deriv (fun t => Real.exp (-k*t)*F t) y < 0 := by
  intro y hy
  have D := (((hasDerivAt_id' y).const_mul (-k)).exp.mul
    (hs.differentiable (by simp) y).hasDerivAt).deriv
  rw [show deriv (fun t => Real.exp (-k*t)*F t) y = _ from D]
  simp only [mul_one]
  have h : deriv F y < k * F y := by
    by_cases hl : y ≤ 1/4+e
    · exact (slope y).trans_lt (hm.trans_le (mul_le_mul_of_nonneg_left (lo y hl) hk.le))
    have heq : F =ᶠ[𝓝 y] (fun t => 1/2-t) :=
      (lt_mem_nhds (lt_of_not_ge hl)).mono fun t ht => hi t (le_of_lt ht)
    rw [heq.deriv_eq, ((hasDerivAt_id' y).const_sub (1/2)).deriv, hi y (le_of_not_ge hl)]
    exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (mul_nonneg hk.le (sub_nonneg.mpr hy))
  linarith only [mul_lt_mul_of_pos_left h (Real.exp_pos (-k*y))]

theorem graph {G : ℝ → ℝ} (hs : ContDiff ℝ ∞ G)
    (hd : ∀ y ≤ 1/2, deriv G y < 0) (ht : G (1/2) = 0)
    (hu : ∀ y, 1/2 < y → G y < 0)
    (hb : ∀ q : ℝ, ∃ y ≤ 1/2, q ≤ G y) :
    ∃ B : V d → ℝ, ContDiff ℝ ∞ B ∧
      ∀ z, G (B z) = ‖z‖^2 ∧ ∀ y, ‖z‖^2 ≤ G y ↔ y ≤ B z := by
  have mono : StrictAntiOn G (Iic (1/2)) :=
    strictAntiOn_of_deriv_neg (convex_Iic _) hs.continuous.continuousOn
      (fun y hy => hd y (show y ∈ Iic (1/2:ℝ) from interior_subset hy))
  have ex (z : V d) : ∃ y, y ≤ 1/2 ∧ G y = ‖z‖^2 := by
    obtain ⟨x,hx,hg⟩ := hb (‖z‖^2)
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx hs.continuous.continuousOn
      (show ‖z‖^2 ∈ Icc (G (1/2)) (G x) from ⟨ht ▸ sq_nonneg _,hg⟩)
    exact ⟨y,hy.2,he⟩
  choose B hB eq using ex
  have bound (z : V d) (y : ℝ) (hy : ‖z‖^2 ≤ G y) : y ≤ 1/2 :=
    le_of_not_gt fun h => (hu y h).not_ge ((sq_nonneg _).trans hy)
  refine ⟨B,contDiff_iff_contDiffAt.mpr ?_,fun z => ⟨eq z,fun y => ?_⟩⟩
  · intro z
    let L := fun p : V d × ℝ => ‖p.1‖^2 - G p.2
    refine rootSmooth (L := L) isOpen_univ (mem_univ _) (sub_eq_zero.mpr (eq z).symm)
      (((contDiff_fst.norm_sq ℝ).sub (hs.comp contDiff_snd)).contDiffAt) ?_ ?_
    · change 0 < deriv (fun y => ‖z‖^2 - G y) (B z)
      rw [((hs.differentiable (by simp) (B z)).hasDerivAt.const_sub (‖z‖^2)).deriv]
      exact neg_pos.mpr (hd _ (hB z))
    · filter_upwards with w
      intro y _ hy
      have he : ‖w‖^2 = G y := sub_eq_zero.mp hy
      exact mono.injOn (hB w) (bound w y he.le) ((eq w).trans he)
  · constructor
    · intro hy
      exact (mono.le_iff_ge (hB z) (bound z y hy)).mp ((eq z).le.trans hy)
    · intro hy
      exact (eq z).ge.trans (mono.antitoneOn (hy.trans (hB z)) (hB z) hy)

lemma full_eq (hd : 0 < δ) (p : Smoothing ψ δ) (a : ℝ) {y : ℝ} (hy : δ ≤ 1+y+a) :
    full φ ψ a y = profile φ ψ a y := by
  unfold full
  rw [(p.bounds _).2.2.2 (hy.trans (le_abs_self _)),abs_of_nonneg (hd.le.trans hy)]
  ring

lemma full_ge (p : Smoothing ψ δ) (a y : ℝ) :
    profile φ ψ a y ≤ full φ ψ a y := by
  unfold full
  linarith [(p.bounds (1+y+a)).1,le_abs_self (1+y+a)]

lemma full_slope (p : Smoothing ψ δ) (a : ℝ) (hs : ContDiff ℝ ∞ (profile φ ψ a))
    (sl : ∀ y, deriv (profile φ ψ a) y ≤ 1) (y : ℝ) : deriv (full φ ψ a) y ≤ 1 := by
  have D := (p.smooth.differentiable (by simp) (1+y+a)).hasDerivAt.comp y
    (((hasDerivAt_id' y).const_add 1).add_const a)
  have H := (hs.differentiable (by simp) y).hasDerivAt.add
    (((((hasDerivAt_id' y).const_sub (-1)).sub_const a).add D).div_const 2)
  rw [show deriv (full φ ψ a) y = _ from H.deriv]
  linarith [sl y,(abs_le.mp (p.bounds (1+y+a)).2.2.1).2]

theorem Shape.graphModel (h : Shape φ e a) (he : e < 1/16)
    (p : Smoothing ψ δ) (hd : 0 < δ) (ha : δ < a) (hg : a+δ < 1/4-e) :
    ∃ (k : ℝ) (B : V d → ℝ), 0 < k ∧ ContDiff ℝ ∞ B ∧
      ∀ z y, (‖Real.exp (k*y/2) • z‖^2 ≤ full φ ψ a y ↔ y ≤ B z) ∧
        (y = B z ↔ ‖Real.exp (k*y/2) • z‖^2 = full φ ψ a y) := by
  obtain ⟨hs,_,hbase,hi,lo,sl⟩ := h.round p hd hg
  let F := full φ ψ a
  have fs : ContDiff ℝ ∞ F := by
    have := p.smooth
    unfold F full
    fun_prop
  have upper (y : ℝ) (hy : 1/4+e ≤ y) : F y = 1/2-y :=
    (full_eq hd p a (by linarith [h.pos])).trans (hi y hy)
  have lower (y : ℝ) (hy : y ≤ 1/4+e) := (lo y hy).trans (full_ge p a y)
  let m := min a (1/4-2*e)
  have hm : 0 < m := lt_min h.rad (by linarith)
  let k := 2/m
  have hk : 0 < k := by unfold k; positivity
  have hkm : 1 < k*m := by rw [show k*m = 2 from div_mul_cancel₀ _ hm.ne']; norm_num
  let G := fun y => Real.exp (-k*y)*F y
  have gs : ContDiff ℝ ∞ G := by unfold G; fun_prop
  have gt : G (1/2) = 0 := by
    unfold G
    rw [upper _ (by linarith),sub_self,mul_zero]
  have gu (y : ℝ) (hy : 1/2 < y) : G y < 0 := by
    unfold G
    rw [upper _ (by linarith)]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  have gb (q : ℝ) : ∃ y ≤ 1/2, q ≤ G y := by
    let t := max 0 (q/a)
    have ht : 0 ≤ t := le_max_left _ _
    have hy : -(t/k) ≤ 0 := neg_nonpos.mpr (div_nonneg ht hk.le)
    refine ⟨-(t/k),by linarith,?_⟩
    unfold G
    apply le_trans _ (mul_le_mul_of_nonneg_left (full_ge (φ := φ) p a _) (Real.exp_pos _).le)
    rw [hbase _ (by linarith),neg_mul_neg,mul_div_cancel₀ _ hk.ne']
    exact (div_le_iff₀ h.rad).mp ((le_max_right _ _).trans
      (show t ≤ Real.exp t by linarith [Real.add_one_le_exp t]))
  obtain ⟨B,hB,eq⟩ := graph (d := d) gs (decreasing fs hk hkm upper lower (full_slope p a hs sl)) gt gu gb
  refine ⟨k,B,hk,hB,?_⟩
  intro z y
  have fac : ‖Real.exp (k*y/2) • z‖^2 = Real.exp (k*y)*‖z‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
      sq (Real.exp _),← Real.exp_add,show k*y/2+k*y/2 = k*y by ring]
  rw [fac,← (eq z).2 y]
  have eg : G y = (Real.exp (k*y))⁻¹ * full φ ψ a y := by
    unfold G F
    rw [neg_mul,Real.exp_neg]
  constructor
  · rw [eg,le_inv_mul_iff₀ (Real.exp_pos _)]
  · rw [← eq_inv_mul_iff_mul_eq₀ (Real.exp_pos _).ne',← eg]
    constructor
    · rintro rfl
      exact (eq z).1.symm
    · intro hh
      have mono : StrictAntiOn G (Iic (1/2)) :=
        strictAntiOn_of_deriv_neg (convex_Iic _) gs.continuous.continuousOn
          (fun t ht => decreasing fs hk hkm upper lower (full_slope p a hs sl) t
            (show t ∈ Iic (1/2:ℝ) from interior_subset ht))
      have bound (x : ℝ) (hx : G x = ‖z‖^2) : x ∈ Iic (1/2:ℝ) :=
        le_of_not_gt fun h' => (gu x h').not_ge (hx.ge.trans' (sq_nonneg _))
      exact mono.injOn (bound y hh.symm) (bound _ (eq z).1) (hh.symm.trans (eq z).1.symm)


def meridian (k : ℝ) (x : V d) (s : ℝ) : V d × ℝ :=
  (Real.exp (k*s/2) • x, s-1-‖x‖^2)

/-- The inlet is s = 0 and the smoothed outer boundary is s = len x. -/
theorem Shape.height (h : Shape φ e a) (he : e < 1/16)
    (p : Smoothing ψ δ) (hd : 0 < δ) (ha : δ < a) (hg : a+δ < 1/4-e) :
    ∃ (k : ℝ) (len : V d → ℝ), 0 < k ∧ ContDiff ℝ ∞ len ∧
      (∀ x, 0 ≤ len x) ∧ (∀ x, a+δ ≤ ‖x‖^2 → len x = 0) ∧
      ∀ x s, let q := meridian k x s
             (‖q.1‖^2 ≤ full φ ψ a q.2 ↔ s ≤ len x) ∧
             (‖q.1‖^2 = full φ ψ a q.2 ↔ s = len x) := by
  obtain ⟨k,B,hk,hB,hgph⟩ := h.graphModel (d := d) he p hd ha hg
  let Z := fun x : V d => Real.exp (k*(1+‖x‖^2)/2) • x
  let len := fun x => B (Z x) + 1 + ‖x‖^2
  have comp (x : V d) (s : ℝ) :
      (‖Real.exp (k*s/2) • x‖^2 ≤ full φ ψ a (s-1-‖x‖^2) ↔ s ≤ len x) ∧
      (‖Real.exp (k*s/2) • x‖^2 = full φ ψ a (s-1-‖x‖^2) ↔ s = len x) := by
    have hh := hgph (Z x) (s-1-‖x‖^2)
    unfold Z at *
    rw [smul_smul,← Real.exp_add,show k*(s-1-‖x‖^2)/2 + k*(1+‖x‖^2)/2 = k*s/2 by ring] at hh
    unfold len Z
    rw [hh.1,← hh.2]
    constructor <;> constructor <;> intro hx <;> linarith
  have bottom (x : V d) := (h.round p hd hg).2.2.1 (0-1-‖x‖^2)
    (by linarith [sq_nonneg ‖x‖])
  refine ⟨k,len,hk,?_,?_,?_,comp⟩
  · have hn : ContDiff ℝ ∞ (fun x : V d => ‖x‖^2) := contDiff_id.norm_sq ℝ
    have hz : ContDiff ℝ ∞ Z :=
      ((((contDiff_const.mul (contDiff_const.add hn)).div_const 2).exp).smul contDiff_id)
    exact ((hB.comp hz).add contDiff_const).add hn
  · intro x
    apply (comp x 0).1.mp
    unfold full
    rw [bottom,mul_zero,zero_div,Real.exp_zero,one_smul]
    have hneg := (neg_le_abs _).trans (p.bounds (1+((0:ℝ)-1-‖x‖^2)+a)).1
    exact le_trans (le_of_eq (by ring)) (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right hneg _) (by norm_num : (0:ℝ) ≤ 2)) _)
  · intro x hx
    symm
    apply (comp x 0).2.mp
    unfold full
    rw [bottom,mul_zero,zero_div,Real.exp_zero,one_smul,
      (p.bounds _).2.2.2 (le_trans (by linarith) (neg_le_abs _)),abs_of_nonpos (by linarith)]
    ring

theorem coordinates {k : ℝ} (hk : 0 < k) :
    ∃ I : V d × ℝ → V d × ℝ, ContDiff ℝ ∞ I ∧
      ContDiff ℝ ∞ (Function.uncurry (meridian (d := d) k)) ∧
      Function.LeftInverse I (Function.uncurry (meridian k)) ∧
      Function.RightInverse I (Function.uncurry (meridian k)) := by
  let L := fun p : (V d × ℝ) × ℝ =>
    p.2 - 1 - Real.exp (-k*p.2) * ‖p.1.1‖^2 - p.1.2
  have hs : ContDiff ℝ ∞ L := by
    have hn : ContDiff ℝ ∞ (fun p : (V d × ℝ) × ℝ => ‖p.1.1‖^2) :=
      (contDiff_fst.comp contDiff_fst).norm_sq ℝ
    unfold L
    fun_prop
  have hd (p : V d × ℝ) (s : ℝ) : 0 < deriv (fun t => L (p,t)) s := by
    have D := (((hasDerivAt_id' s).sub_const 1).sub
      ((((hasDerivAt_id' s).const_mul (-k)).exp).mul_const (‖p.1‖^2))).sub_const p.2
    rw [show deriv (fun t => L (p,t)) s = _ from D.deriv]
    linarith only [mul_nonneg (mul_nonneg (Real.exp_pos (-k*s)).le hk.le) (sq_nonneg ‖p.1‖)]
  have mono (p : V d × ℝ) := strictMono_of_deriv_pos (hd p)
  have ex (p : V d × ℝ) : ∃ s, L (p,s) = 0 := by
    let b := max 0 (p.2+1+‖p.1‖^2)
    have hb : 0 ≤ b := le_max_left _ _
    have hb' : p.2+1+‖p.1‖^2 ≤ b := le_max_right _ _
    have le : p.2+1 ≤ b := by linarith [sq_nonneg ‖p.1‖]
    have lo : L (p,p.2+1) ≤ 0 := by
      unfold L
      dsimp
      linarith [mul_nonneg (Real.exp_pos (-k*(p.2+1))).le (sq_nonneg ‖p.1‖)]
    have hi : 0 ≤ L (p,b) := by
      have hh : Real.exp (-k*b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb)
      unfold L
      dsimp
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖p.1‖)]
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc le
      (hs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show (0:ℝ) ∈ Icc (L (p,p.2+1)) (L (p,b)) from ⟨lo,hi⟩)
    exact ⟨t,ht⟩
  choose S eq using ex
  have ss : ContDiff ℝ ∞ S := by
    refine contDiff_iff_contDiffAt.mpr fun p =>
      rootSmooth (L := L) isOpen_univ (mem_univ _) (eq p) hs.contDiffAt (hd p _) ?_
    filter_upwards with q
    intro t _ ht
    exact (mono q).injective ((eq q).trans ht.symm)
  let I := fun p : V d × ℝ => (Real.exp (-k*S p/2) • p.1,S p)
  have ns (c : ℝ) (x : V d) : ‖Real.exp (c/2) • x‖^2 = Real.exp c * ‖x‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,sq (Real.exp _),
      ← Real.exp_add,show c/2+c/2=c by ring]
  refine ⟨I,?_,?_,?_,?_⟩
  · unfold I
    fun_prop
  · have hn : ContDiff ℝ ∞ (fun p : V d × ℝ => ‖p.1‖^2) := contDiff_fst.norm_sq ℝ
    unfold Function.uncurry meridian
    fun_prop
  · rintro ⟨x,s⟩
    have hh : S (meridian k x s) = s := by
      apply (mono (meridian k x s)).injective
      dsimp only
      rw [eq]
      unfold L meridian
      dsimp
      rw [ns,← mul_assoc,← Real.exp_add,show -k*s+k*s=0 by ring,Real.exp_zero]
      ring
    change I (meridian k x s) = _
    unfold I
    rw [hh]
    simp only [meridian,smul_smul,← Real.exp_add,show -k*s/2+k*s/2=0 by ring,
      Real.exp_zero,one_smul]
  · intro p
    have hh := eq p
    unfold L at hh
    dsimp at hh
    apply Prod.ext
    · change Real.exp (k*S p/2) • Real.exp (-k*S p/2) • p.1 = p.1
      rw [smul_smul,← Real.exp_add,show k*S p/2 + -k*S p/2=0 by ring,Real.exp_zero,one_smul]
    · change S p - 1 - ‖Real.exp (-k*S p/2) • p.1‖^2 = p.2
      rw [ns]
      exact sub_eq_zero.mp hh

lemma root_seam (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e) (y q : ℝ) (hy : y ≤ 0) :
    q ≤ full φ ψ a y ↔ -ψ ((a-q)-(-1-y-q)) ≤ (-1-y-q)+(a-q) := by
  unfold full
  rw [(h.round p hd hg).2.2.1 y (by linarith),
    show a-q-(-1-y-q) = 1+y+a by ring]
  constructor <;> intro hu <;> linarith

lemma cap_seam (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (y q : ℝ) (hy : 0 ≤ y) (ht : y ≤ 1/4-e) :
    q ≤ full φ ψ a y ↔ -ψ ((a-q)-(y-q)) ≤ (y-q)+(a-q) := by
  rw [full_eq hd p a (by linarith)]
  unfold profile
  rw [h.low ht, show a-q-(y-q) = a-y by ring]
  constructor <;> intro hu <;> linarith

lemma inlet_side {k : ℝ} (hk : 0 < k) (x : V d) (s : ℝ) :
    let q := meridian k x s
    (-1-q.2-‖q.1‖^2 ≥ 0 ↔ s ≤ 0) ∧ (-1-q.2-‖q.1‖^2 = 0 ↔ s = 0) := by
  dsimp only [meridian]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,sq (Real.exp _),
    ← Real.exp_add,show k*s/2+k*s/2=k*s by ring]
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have hv := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le hs.le)) (sq_nonneg ‖x‖)
    constructor <;> constructor <;> intro <;> linarith
  · subst s
    simp
  · have hv := mul_le_mul_of_nonneg_right
      (Real.one_le_exp_iff.mpr (mul_nonneg hk.le hs.le)) (sq_nonneg ‖x‖)
    constructor <;> constructor <;> intro <;> linarith

open Corners
open private slide move low diff_move sum_move inv_move cont_move small control
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

def rimGraph (ψ : ℝ → ℝ) (w : ℝ) := -ψ (-w)

/-- Retain the signed boundary coordinate when rounding the two attachment rims. -/
theorem seamChange (p : Smoothing ψ δ) (hd : 0 < δ) {r : ℝ} (hr : 4*δ < r) :
    ∃ H : angle r ≃ₜ rounded (rimGraph ψ) r, ∀ x,
      (x.val ∉ square (4*δ) → (H x).val = x.val) ∧
      (H x).val.1 - (H x).val.2 = x.val.1 - x.val.2 ∧
      (H x).val.1+(H x).val.2 = slide (-|x.val.1-x.val.2|+2*δ) (-|x.val.1-x.val.2|)
        (rimGraph ψ (x.val.1-x.val.2)) (x.val.1+x.val.2) ∧
      (x.val.1+x.val.2 = -|x.val.1-x.val.2| ↔
        (H x).val.1+(H x).val.2 = rimGraph ψ (x.val.1-x.val.2)) := by
  let A := fun w : ℝ => -|w|
  let B := rimGraph ψ
  let C := fun w => A w + 2*δ
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by
    have := p.smooth.continuous
    unfold B rimGraph
    fun_prop
  have cc : Continuous C := ca.add continuous_const
  have ha (w : ℝ) : A w < C w := by unfold C; linarith
  have hb (w : ℝ) : B w < C w := by
    have hw := (p.bounds (-w)).1
    rw [abs_neg] at hw
    unfold C A B rimGraph
    linarith
  have sm : small (4*δ) C A B := by
    intro w
    obtain ⟨_,hu,_,he⟩ := p.bounds (-w)
    rw [abs_neg] at hu he
    rcases le_or_gt δ |w| with hw|hw
    · left; exact congrArg Neg.neg (he hw).symm
    · right
      unfold C A B rimGraph
      exact ⟨by linarith,by linarith,by linarith,by linarith [abs_nonneg w]⟩
  have rev : small (4*δ) C B A := by
    intro w
    rcases sm w with e|⟨i,j,k,l⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨i,k,j,l⟩
  have old (x : Plane) : x ∈ angle r ↔ x ∈ rounded A r := by
    change (_ ∧ _) ↔ (_ ∧ -|x.1-x.2| ≤ x.1+x.2)
    apply and_congr_right
    intro _
    rw [neg_le,le_abs]
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  let T : Plane ≃ₜ Plane :=
    ⟨⟨move C A B,move C B A,inv_move ha hb,inv_move hb ha⟩,
      cont_move cc ca cb ha,cont_move cc cb ca hb⟩
  have eq : angle r = T ⁻¹' rounded B r := by
    ext x
    rw [old]
    change _ ↔ move C A B x ∈ rounded B r
    refine ⟨fun hx => (control hr ha hb sm x hx).1,fun hx => ?_⟩
    have hy := (control hr hb ha rev _ hx).1
    rwa [inv_move ha hb] at hy
  refine ⟨T.sets eq,fun x => ⟨fun hx =>
    ((control hr ha hb sm _ ((old _).mp x.property)).2 hx).1,diff_move C A B x.val,sum_move C A B x.val,?_⟩⟩
  change x.val.1+x.val.2 = A (x.val.1-x.val.2) ↔
    (move C A B x.val).1+(move C A B x.val).2 = B (x.val.1-x.val.2)
  rw [sum_move]
  have on {a b c : ℝ} (h : a < c) : slide c a b a = b := by
    rw [low _ _ h.le,div_mul_cancel₀ _ (sub_pos.mpr h).ne',sub_sub_cancel]
  constructor
  · intro hx
    rw [hx,on (ha _)]
  · intro hx
    have hy := sum_move C B A (move C A B x.val)
    rw [inv_move ha hb,diff_move,sum_move C A B x.val,hx,on (hb _)] at hy
    exact hy

/-- Increasing collar absorption in coordinates. Both maps extend smoothly
to the ambient vector space. -/
theorem compression {len : V d → ℝ} (hs : ContDiff ℝ ∞ len)
    (hn : ∀ x, 0 ≤ len x) {w : ℝ} (hw : 0 < w) :
    ∃ U D : V d × ℝ → ℝ, ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ D ∧
      (∀ x s, D (x,U (x,s)) = s ∧ U (x,D (x,s)) = s) ∧
      (∀ x, StrictMono fun s => U (x,s)) ∧
      (∀ x, U (x,0) = len x) ∧
      ∀ x s, s ≤ -w/2 ∨ len x = 0 → U (x,s) = s := by
  let c := Absorption.cutoff w hw
  let U := fun p : V d × ℝ => p.2 + len p.1 * c.r p.2
  have hu : ContDiff ℝ ∞ U := contDiff_snd.add ((hs.comp contDiff_fst).mul
    (c.sm.comp contDiff_snd))
  have inc (x : V d) : StrictMono fun s => U (x,s) :=
    fun _ _ h => add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (c.mono h.le) (hn x))
  have ex (p : V d × ℝ) : ∃ t, U (p.1,t) = p.2 := by
    let a := min p.2 (-w/2)
    let b := max p.2 0
    have ha : a ≤ p.2 := min_le_left _ _
    have hb : p.2 ≤ b := le_max_left _ _
    have l : U (p.1,a) ≤ p.2 := by
      simp only [U,c.lo a (min_le_right _ _),mul_zero,add_zero]
      exact ha
    have r : p.2 ≤ U (p.1,b) := by
      have hh : 0 ≤ b := le_max_right _ _
      simp only [U,c.hi b (by linarith),mul_one]
      exact hb.trans (le_add_of_nonneg_right (hn _))
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (ha.trans hb)
      (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show p.2 ∈ Icc (U (p.1,a)) (U (p.1,b)) from ⟨l,r⟩)
    exact ⟨t,ht⟩
  choose D eq using ex
  refine ⟨U,D,hu,?_,fun x s => ⟨(inc x).injective (eq (x,U (x,s))),eq (x,s)⟩,inc,?_,?_⟩
  · let L := fun p : (V d × ℝ) × ℝ => U (p.1.1,p.2) - p.1.2
    have hl : ContDiff ℝ ∞ L :=
      (hu.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
        (contDiff_snd.comp contDiff_fst)
    refine contDiff_iff_contDiffAt.mpr fun p =>
      rootSmooth (L := L) isOpen_univ (mem_univ _) (sub_eq_zero.mpr (eq p)) hl.contDiffAt ?_ ?_
    · have H := ((hasDerivAt_id' (D p)).add
        ((c.sm.differentiable (by simp) (D p)).hasDerivAt.const_mul (len p.1))).sub_const p.2
      rw [show deriv (fun t => L (p,t)) (D p) = _ from H.deriv]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hn _) c.mono.deriv_nonneg)
    · filter_upwards with q
      intro t _ ht
      exact (inc q.1).injective ((eq q).trans (sub_eq_zero.mp ht).symm)
  · intro x
    simp only [U,c.hi 0 (by linarith),mul_one,zero_add]
  · intro x s hx
    rcases hx with h|h
    · simp [U,c.lo s h]
    · simp [U,h]

/-- The entire rounded local model in a single half-space chart. The
chart has an ambient smooth inverse, including at the two rims. -/
theorem Shape.localModel (h : Shape φ e a) (he : e < 1/16)
    (p : Smoothing ψ δ) (hd : 0 < δ) (ha : δ < a) (hg : a+δ < 1/4-e)
    {w : ℝ} (hw : 0 < w) :
    ∃ (k : ℝ) (F : V d × ℝ ≃ₜ V d × ℝ), 0 < k ∧
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ x t, t ≤ -w/2 ∨ a+δ ≤ ‖x‖^2 → F (x,t) = meridian k x t) ∧
      ∀ z, (‖(F z).1‖^2 ≤ full φ ψ a (F z).2 ↔ z.2 ≤ 0) ∧
        (‖(F z).1‖^2 = full φ ψ a (F z).2 ↔ z.2 = 0) := by
  obtain ⟨k,len,hk,hs,hn,hz,hb⟩ := h.height (d := d) he p hd ha hg
  obtain ⟨U,D,hu,hd',hi,hm,ho,hf⟩ := compression hs hn hw
  obtain ⟨I,his,hms,hl,hr⟩ := coordinates (d := d) hk
  let f := fun z : V d × ℝ => meridian k z.1 (U z)
  let g := fun q : V d × ℝ => ((I q).1,D (I q))
  have sf : ContDiff ℝ ∞ f := hms.comp (contDiff_fst.prodMk hu)
  have sg : ContDiff ℝ ∞ g := (contDiff_fst.comp his).prodMk (hd'.comp his)
  have left : Function.LeftInverse g f := by
    rintro ⟨x,t⟩
    have hh : I (f (x,t)) = (x,U (x,t)) := hl (x,U (x,t))
    unfold g
    rw [hh]
    exact Prod.ext rfl (hi x t).1
  have right : Function.RightInverse g f := by
    intro q
    change meridian k (I q).1 (U ((I q).1,D (I q))) = q
    rw [(hi (I q).1 (I q).2).2]
    exact hr q
  refine ⟨k,⟨⟨f,g,left,right⟩,sf.continuous,sg.continuous⟩,hk,sf,sg,?_,?_⟩
  · intro x t ht
    change meridian k x (U (x,t)) = _
    rw [hf x t (ht.imp_right (hz x))]
  · rintro ⟨x,t⟩
    exact ⟨(hb x (U (x,t))).1.trans (by rw [← ho x]; exact (hm x).le_iff_le),
      (hb x (U (x,t))).2.trans (by rw [← ho x]; exact (hm x).injective.eq_iff)⟩

/-- The sharp horizontal slices use the same axial coordinate as the rounded ones. -/
def sharpRadius (φ : ℝ → ℝ) (a y : ℝ) := full φ abs a y

lemma sharp_formula (y : ℝ) : sharpRadius φ a y =
    slice φ y + max 0 (a-y) + max 0 (-1-y-a) := by
  unfold sharpRadius full profile
  have aux (t : ℝ) : (t + |t|)/2 = max 0 t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_nonpos h,max_eq_left h]; ring
  rw [show |1+y+a| = |-1-y-a| by rw [show -1-y-a = -(1+y+a) by ring,abs_neg],
    aux,aux]

lemma Shape.sharp_union (h : Shape φ e a) (y q : ℝ) (hq : 0 ≤ q) :
    q ≤ sharpRadius φ a y ↔
      y ≤ -1-q ∨ (-1-q ≤ y ∧ y ≤ q ∧ q ≤ a) ∨ q ≤ slice φ y := by
  rw [sharp_formula]
  by_cases hy : y ≤ a
  · rw [h.low (hy.trans h.gap.le), max_eq_right (by linarith)]
    rcases le_total 0 (-1-y-a) with hr|hr
    · rw [max_eq_right hr]
      constructor
      · intro hx; left; linarith
      · rintro (hx|⟨_,_,_⟩|hx) <;> linarith
    · rw [max_eq_left hr]
      constructor
      · intro hx
        rcases le_total y (-1-q) with hl|hl
        · exact Or.inl hl
        rcases le_total y q with hu|hu
        · exact Or.inr (Or.inl ⟨hl,hu,by linarith⟩)
        exact Or.inr (Or.inr hu)
      · rintro (hx|⟨_,_,_⟩|hx) <;> linarith
  rw [max_eq_left (by linarith : a-y ≤ 0),max_eq_left (by linarith [h.rad] : -1-y-a ≤ 0),
    add_zero,add_zero]
  refine ⟨fun hx => Or.inr (Or.inr hx),?_⟩
  rintro (hx|⟨_,_,_⟩|hx) <;> linarith [h.rad]

lemma Shape.diff (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e) (y : ℝ) :
    sharpRadius φ a y ≤ full φ ψ a y ∧
    (sharpRadius φ a y = full φ ψ a y ∨
      (a ≤ sharpRadius φ a y ∧ sharpRadius φ a y ≤ a+δ ∧
        (|a-y| < δ ∨ |1+y+a| < δ))) := by
  constructor
  · unfold sharpRadius full profile
    linarith [(p.bounds (a-y)).1,(p.bounds (1+y+a)).1]
  by_cases h₁ : |a-y| < δ
  · right
    rw [sharp_formula,h.low (by linarith [(abs_lt.mp h₁).1]),
      max_eq_left (by linarith [(abs_lt.mp h₁).2] : -1-y-a ≤ 0)]
    refine ⟨?_,?_,Or.inl h₁⟩
    · linarith [le_max_right (0:ℝ) (a-y)]
    · rcases le_total 0 (a-y) with ht|ht
      · rw [max_eq_right ht]; linarith
      · rw [max_eq_left ht]; linarith [(abs_lt.mp h₁).1]
  by_cases h₂ : |1+y+a| < δ
  · right
    rw [sharp_formula,h.low (by linarith [(abs_lt.mp h₂).2]),
      max_eq_right (by linarith [(abs_lt.mp h₂).2] : 0 ≤ a-y)]
    refine ⟨?_,?_,Or.inr h₂⟩
    · linarith [le_max_left (0:ℝ) (-1-y-a)]
    · apply le_trans (le_of_eq (show y+(a-y)+max 0 (-1-y-a) = a + max 0 (-1-y-a) by ring))
      exact add_le_add le_rfl (max_le hd.le (by linarith [(abs_lt.mp h₂).1]))
  left
  unfold sharpRadius full profile
  rw [(p.bounds _).2.2.2 (le_of_not_gt h₁),(p.bounds _).2.2.2 (le_of_not_gt h₂)]

/-- A continuous family of increasing changes of squared radius. -/
def bend (c b q : ℝ) := min q c + b * max (q-c) 0

namespace bend
variable {c b q : ℝ}

lemma below (b : ℝ) (h : q ≤ c) : bend c b q = q := by
  rw [bend,min_eq_left h,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]

lemma above (b : ℝ) (h : c ≤ q) : bend c b q = c + b * (q-c) := by
  rw [bend,min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

lemma one (c q : ℝ) : bend c 1 q = q := by
  rcases le_total q c with h|h
  · exact below _ h
  · rw [above _ h]; ring

lemma undo (hb : 0 < b) (c q : ℝ) : bend c b⁻¹ (bend c b q) = q := by
  rcases le_total q c with h|h
  · rw [below _ h,below _ h]
  · rw [above _ h,above _ (le_add_of_nonneg_right (mul_nonneg hb.le (sub_nonneg.mpr h))),
      add_sub_cancel_left,inv_mul_cancel_left₀ hb.ne',add_sub_cancel]

lemma increasing (hb : 0 < b) (c : ℝ) : StrictMono (bend c b) := by
  intro x y h
  by_cases hy : y ≤ c
  · rwa [below _ (h.le.trans hy),below _ hy]
  rw [above _ (le_of_not_ge hy)]
  by_cases hx : x ≤ c
  · rw [below _ hx]
    exact hx.trans_lt (lt_add_of_pos_right _ (mul_pos hb (sub_pos.mpr (lt_of_not_ge hy))))
  rw [above _ (le_of_not_ge hx)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hb) _

end bend

def radialMap (l : ℝ) (f : ℝ → ℝ → ℝ) (z : V d × ℝ) :=
  ((Real.sqrt (max l (f z.2 (‖z.1‖^2))) / Real.sqrt (max l (‖z.1‖^2))) • z.1,z.2)

lemma radialMap.cont {l : ℝ} {f : ℝ → ℝ → ℝ} (hl : 0 < l)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (radialMap (d := d) l f) := by
  have hn : Continuous (fun z : V d × ℝ => ‖z.1‖^2) := by fun_prop
  have hc : Continuous (fun z : V d × ℝ => f z.2 (‖z.1‖^2)) :=
    hf.comp (continuous_snd.prodMk hn)
  exact (((continuous_const.max hc).sqrt.div (continuous_const.max hn).sqrt
    (fun _ => (Real.sqrt_pos.mpr (lt_max_of_lt_left hl)).ne')).smul continuous_fst).prodMk
    continuous_snd

lemma radialMap.fixed {l : ℝ} {f : ℝ → ℝ → ℝ} (hl : 0 < l)
    (z : V d × ℝ) (he : f z.2 (‖z.1‖^2) = ‖z.1‖^2) : radialMap l f z = z := by
  unfold radialMap
  rw [he,div_self (Real.sqrt_pos.mpr (lt_max_of_lt_left hl)).ne',one_smul]

lemma radialMap.norm {l : ℝ} {f : ℝ → ℝ → ℝ} (hl : 0 < l)
    (hm : ∀ y, StrictMono (f y)) (hi : ∀ y q, q ≤ l → f y q = q) (z : V d × ℝ) :
    ‖(radialMap l f z).1‖^2 = f z.2 (‖z.1‖^2) := by
  rcases le_total (‖z.1‖^2) l with h|h
  · rw [radialMap.fixed hl z (hi _ _ h),hi _ _ h]
  have ht := (hi z.2 l le_rfl).ge.trans ((hm _).monotone h)
  simp only [radialMap,max_eq_right ht,max_eq_right h,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,div_pow,Real.sq_sqrt (hl.le.trans ht),Real.sq_sqrt (hl.le.trans h)]
  exact div_mul_cancel₀ _ (hl.trans_le h).ne'

lemma radialMap.left {l : ℝ} {f g : ℝ → ℝ → ℝ} (hl : 0 < l)
    (hm : ∀ y, StrictMono (f y)) (hi : ∀ y q, q ≤ l → f y q = q)
    (inv : ∀ y q, g y (f y q) = q) :
    Function.LeftInverse (radialMap (d := d) l g) (radialMap l f) := by
  intro z
  have he := radialMap.norm hl hm hi z
  unfold radialMap at *
  dsimp only at *
  rw [he,inv,smul_smul,div_mul_div_comm,mul_comm,div_self,one_smul]
  exact mul_ne_zero (Real.sqrt_pos.mpr (lt_max_of_lt_left hl)).ne'
    (Real.sqrt_pos.mpr (lt_max_of_lt_left hl)).ne'

def factor (A B δ : ℝ) := (B - (A-δ))/δ

def adjust (φ ψ : ℝ → ℝ) (a δ y : ℝ) :=
  bend (sharpRadius φ a y - δ) (factor (sharpRadius φ a y) (full φ ψ a y) δ)

lemma factor_self {A : ℝ} (hd : 0 < δ) : factor A A δ = 1 := by
  unfold factor
  rw [sub_sub_cancel,div_self hd.ne']

lemma adjust_edge (hd : 0 < δ) (y : ℝ) :
    adjust φ ψ a δ y (sharpRadius φ a y) = full φ ψ a y := by
  unfold adjust factor
  rw [bend.above _ (sub_le_self _ hd.le),sub_sub_cancel,div_mul_cancel₀ _ hd.ne']
  ring

theorem Shape.roundingMap (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e) :
    ∃ T : V d × ℝ ≃ₜ V d × ℝ,
      (∀ z, T z = radialMap (a-δ) (adjust φ ψ a δ) z) ∧
      (∀ z, ‖(T z).1‖^2 = adjust φ ψ a δ z.2 (‖z.1‖^2)) ∧
      ∀ z, (‖(T z).1‖^2 ≤ full φ ψ a z.2 ↔ ‖z.1‖^2 ≤ sharpRadius φ a z.2) ∧
        (‖(T z).1‖^2 = full φ ψ a z.2 ↔ ‖z.1‖^2 = sharpRadius φ a z.2) := by
  let A := sharpRadius φ a
  let B := full φ ψ a
  let b := fun y => factor (A y) (B y) δ
  have ca : Continuous A := by
    have := h.smooth.continuous
    unfold A sharpRadius full profile slice
    fun_prop
  have cb : Continuous B := by
    have := h.smooth.continuous
    have := p.smooth.continuous
    unfold B full profile slice
    fun_prop
  have hc : Continuous b := by unfold b factor; fun_prop
  have hp (y : ℝ) : 0 < b y := by
    have H : A y ≤ B y := (h.diff p hd ha hg y).1
    exact div_pos (by linarith : 0 < B y - (A y - δ)) hd
  let f := adjust φ ψ a δ
  let g := fun y => bend (A y-δ) (b y)⁻¹
  have cf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : Plane => bend (A p.1-δ) (b p.1) p.2)
    unfold bend
    fun_prop
  have cg : Continuous (Function.uncurry g) := by
    have cbi : Continuous (fun y => (b y)⁻¹) := hc.inv₀ fun y => (hp y).ne'
    unfold Function.uncurry g bend
    fun_prop (disch := intro z; exact (hp _).ne')
  have mf (y : ℝ) : StrictMono (f y) := bend.increasing (hp y) (A y-δ)
  have mg (y : ℝ) : StrictMono (g y) := bend.increasing (inv_pos.mpr (hp y)) (A y-δ)
  have hf (y q : ℝ) (hq : q ≤ a-δ) : f y q = q := by
    rcases (h.diff p hd ha hg y).2 with he|he
    · unfold f adjust
      rw [he,factor_self hd,bend.one]
    exact bend.below _ (hq.trans (sub_le_sub_right he.1 _))
  have gf (y q : ℝ) : g y (f y q) = q := bend.undo (hp y) _ _
  have fg (y q : ℝ) : f y (g y q) = q := (mg y).injective (gf y _)
  have gg (y q : ℝ) (hq : q ≤ a-δ) : g y q = q :=
    (mf y).injective ((fg y q).trans (hf y q hq).symm)
  have hl := sub_pos.mpr ha
  let T : V d × ℝ ≃ₜ V d × ℝ :=
    ⟨⟨_,_,radialMap.left hl mf hf gf,radialMap.left hl mg gg fg⟩,
      radialMap.cont hl cf,radialMap.cont hl cg⟩
  have hn (z : V d × ℝ) : ‖(T z).1‖^2 = f z.2 (‖z.1‖^2) := radialMap.norm hl mf hf z
  refine ⟨T,fun _ => rfl,hn,fun z => ?_⟩
  have he : f z.2 (A z.2) = B z.2 := adjust_edge hd _
  rw [hn,← show f z.2 (A z.2) = full φ ψ a z.2 from he]
  exact ⟨(mf _).le_iff_le,(mf _).injective.eq_iff⟩

/-- The affine formula commutes with conversion between squared radius q
and the sum coordinate t-2q in a rim chart. -/
lemma slide_bend (A B t q : ℝ) (hd : 0 < δ) :
    slide (t-2*A+2*δ) (t-2*A) (t-2*B) (t-2*q) =
      t-2*bend (A-δ) (factor A B δ) q := by
  rcases le_total q (A-δ) with h|h
  · rw [bend.below _ h]
    unfold slide
    rw [max_eq_left (by linarith),max_eq_right (by linarith),mul_zero,sub_zero]
  rw [bend.above _ h,low _ _ (by linarith)]
  unfold factor
  rw [show t-2*A+2*δ-(t-2*A) = 2*δ by ring]
  field_simp
  ring

def pole (top : Bool) (y : ℝ) := if top then y else -1-y

def rimPoint (top : Bool) (a y q : ℝ) : Plane := (pole top y-q,a-q)

lemma Shape.nearPole (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e)
    (top : Bool) {y : ℝ} (hy : 0 ≤ pole top y) (ht : pole top y ≤ 1/4-e) :
    let t := pole top y
    t+a-2*sharpRadius φ a y = -|t-a| ∧
    t+a-2*full φ ψ a y = rimGraph ψ (t-a) := by
  cases top
  · change 0 ≤ -1-y at hy
    change -1-y+a-2*sharpRadius φ a y = -|-1-y-a| ∧
      -1-y+a-2*full φ ψ a y = rimGraph ψ (-1-y-a)
    have he := (h.round p hd hg).2.2.1 y (by linarith)
    rw [sharp_formula,h.low (by linarith [h.gap,h.rad]),
      max_eq_right (by linarith : 0 ≤ a-y)]
    unfold full rimGraph
    rw [he,show -(-1-y-a) = 1+y+a by ring]
    constructor
    · rcases le_total 0 (-1-y-a) with hx|hx
      · rw [max_eq_right hx,abs_of_nonneg hx]; ring
      · rw [max_eq_left hx,abs_of_nonpos hx]; ring
    · ring
  · change 0 ≤ y at hy
    change y ≤ 1/4-e at ht
    change y+a-2*sharpRadius φ a y = -|y-a| ∧
      y+a-2*full φ ψ a y = rimGraph ψ (y-a)
    rw [sharp_formula,full_eq hd p a (by linarith)]
    unfold profile rimGraph
    rw [h.low ht,show -(y-a) = a-y by ring,max_eq_left (by linarith : -1-y-a ≤ 0)]
    constructor
    · rcases le_total 0 (a-y) with hx|hx
      · rw [max_eq_right hx,abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hx,abs_of_nonneg (by linarith)]; ring
    · ring

lemma Shape.rim_agree (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e)
    (top : Bool) {y : ℝ} (hy : 0 ≤ pole top y) (ht : pole top y ≤ 1/4-e)
    (q : ℝ) (z : Plane)
    (hw : z.1-z.2 = (rimPoint top a y q).1 - (rimPoint top a y q).2)
    (hs : let x := rimPoint top a y q
          z.1+z.2 = slide (-|x.1-x.2|+2*δ) (-|x.1-x.2|) (rimGraph ψ (x.1-x.2)) (x.1+x.2)) :
    z = rimPoint top a y (adjust φ ψ a δ y q) := by
  obtain ⟨hx,hz⟩ := h.nearPole p hd ha hg top hy ht
  dsimp only [rimPoint] at hw hs
  rw [show pole top y-q-(a-q) = pole top y-a by ring,
    show pole top y-q+(a-q) = pole top y+a-2*q by ring,← hx,← hz,slide_bend _ _ _ _ hd] at hs
  unfold rimPoint adjust
  apply Prod.ext <;> dsimp <;> linarith

abbrev change (φ ψ : ℝ → ℝ) (a δ : ℝ) :=
  radialMap (d := d) (a-δ) (adjust φ ψ a δ)

lemma Shape.moved (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e) {x : V d × ℝ}
    (hx : ‖x.1‖^2 ≤ sharpRadius φ a x.2)
    (hm : change φ ψ a δ x ≠ x) :
    |a-‖x.1‖^2| < δ ∧ (|a-x.2| < δ ∨ |1+x.2+a| < δ) := by
  by_cases he : sharpRadius φ a x.2 = full φ ψ a x.2
  · apply False.elim
    apply hm
    apply radialMap.fixed (sub_pos.mpr ha)
    unfold adjust
    rw [he,factor_self hd,bend.one]
  obtain ⟨hl,hu,hy⟩ := (h.diff p hd ha hg x.2).2.resolve_left he
  have gt : sharpRadius φ a x.2-δ < ‖x.1‖^2 := by
    by_contra! hf
    exact hm (radialMap.fixed (sub_pos.mpr ha) x (bend.below _ hf))
  have lt : sharpRadius φ a x.2 < a+δ := by
    rw [sharp_formula]
    rcases hy with hy|hy
    · obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      rw [h.low (by linarith),max_eq_left (by linarith : -1-x.2-a ≤ 0)]
      rcases le_total 0 (a-x.2) with ht|ht
      · rw [max_eq_right ht]; linarith
      · rw [max_eq_left ht]; linarith
    · obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      rw [h.low (by linarith),max_eq_right (by linarith : 0 ≤ a-x.2)]
      rcases le_total 0 (-1-x.2-a) with ht|ht
      · rw [max_eq_right ht]; linarith
      · rw [max_eq_left ht]; linarith
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,hy⟩

lemma Shape.fixed_inlet (h : Shape φ e a) (p : Smoothing ψ δ) (hd : 0 < δ)
    (ha : δ < a) (hg : a+δ < 1/4-e) {k : ℝ} (hk : 0 < k)
    (x : V d) (s : ℝ) (hs : s ≤ 0) (hf : s ≤ -2*δ ∨ a+δ ≤ ‖x‖^2) :
    change φ ψ a δ (meridian k x s) = meridian k x s := by
  by_contra hm
  let z := meridian k x s
  have hl : 0 ≤ -1-z.2-‖z.1‖^2 := (inlet_side hk x s).1.mpr hs
  have hx : ‖z.1‖^2 ≤ sharpRadius φ a z.2 :=
    (h.sharp_union z.2 _ (sq_nonneg _)).mpr (Or.inl (by linarith))
  obtain ⟨hq,hy⟩ := h.moved p hd ha hg hx hm
  have hz : z.2 = s-1-‖x‖^2 := rfl
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hq
  rcases hy with hy|hy
  · linarith [(abs_lt.mp hy).2,sq_nonneg ‖x‖]
  have hnorm : ‖z.1‖^2 ≤ ‖x‖^2 := by
    change ‖Real.exp (k*s/2) • x‖^2 ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hk.le hs) (by norm_num)))) _
  rcases hf with hf|hf <;> linarith [(abs_lt.mp hy).1]

def unrounded (φ : ℝ → ℝ) (a : ℝ) (d : ℕ) : Set (V d × ℝ) :=
  {z | ‖z.1‖^2 ≤ sharpRadius φ a z.2}

structure Model (φ ψ : ℝ → ℝ) (a δ w : ℝ) (d : ℕ) where
  k : ℝ
  pos : 0 < k
  chart : V d × ℝ ≃ₜ V d × ℝ
  smooth : ContDiff ℝ ∞ chart
  inverse : ContDiff ℝ ∞ chart.symm
  fixed : ∀ x t, t ≤ -w/2 ∨ a+δ ≤ ‖x‖^2 → chart (x,t) = meridian k x t
  shape : ∀ z, (‖(chart z).1‖^2 ≤ full φ ψ a (chart z).2 ↔ z.2 ≤ 0) ∧
        (‖(chart z).1‖^2 = full φ ψ a (chart z).2 ↔ z.2 = 0)
  compress : V d × ℝ ≃ₜ V d × ℝ
  eq : ∀ z, compress z = chart.symm (change φ ψ a δ z)
  side : ∀ z, ((compress z).2 ≤ 0 ↔ z ∈ unrounded φ a d) ∧
    ((compress z).2 = 0 ↔ ‖z.1‖^2 = sharpRadius φ a z.2)
  untouched : ∀ x t, t ≤ 0 → t ≤ -w/2 ∨ a+δ ≤ ‖x‖^2 →
    compress (meridian k x t) = (x,t)

theorem Shape.model (h : Shape φ e a) (he : e < 1/16)
    (p : Smoothing ψ δ) (hd : 0 < δ) (ha : δ < a) (hg : a+δ < 1/4-e)
    {w : ℝ} (hw : 4*δ < w) : Nonempty (Model φ ψ a δ w d) := by
  obtain ⟨k,F,hk,hF,hI,hfix,hside⟩ := h.localModel (d := d) he p hd ha hg
    (show 0 < w by linarith)
  obtain ⟨T,hT,_,ht⟩ := h.roundingMap (d := d) p hd ha hg
  refine ⟨k,hk,F,hF,hI,hfix,hside,T.trans F.symm,fun z => congrArg F.symm (hT z),?_,?_⟩
  · intro z
    have H := hside (F.symm (T z))
    rw [F.apply_symm_apply,show (T z).2 = z.2 by rw [hT]; rfl] at H
    exact ⟨H.1.symm.trans (ht z).1,H.2.symm.trans (ht z).2⟩
  · intro x t ht hf
    change F.symm (T _) = _
    rw [show T (meridian k x t) = change φ ψ a δ (meridian k x t) from hT _,h.fixed_inlet p hd ha hg hk x t ht (hf.imp_left (by intro; linarith)),
      ← hfix x t hf,F.symm_apply_apply]

universe u
/-- An embedded full-dimensional disk gives an open chart on its interior.
The target may be presented with any of the allowed model kinds. -/
theorem disk_open (hd : 0 < d) {L : Closed.{u} d} {f : Disk d → L.X}
    (hf : IsEmbedding f) : IsOpen (f '' {x | ‖x.val‖ < 1}) := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ n =>
    let E := V (n+1)
    let B : Set E := {x | ‖x‖ < 1}
    let i : B → Disk (n+1) := fun x => ⟨x.val,le_of_lt x.property⟩
    have bo : IsOpen B := isOpen_lt continuous_norm continuous_const
    have ci : Continuous i := continuous_subtype_val.subtype_mk _
    let e : SmoothManifolds.ModelData.Euclidean (n+1) ≃L[ℝ] V (n+1) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,_,hc⟩ := L.smooth.smoothStructure.property.1.1 (f x)
    let U := Subtype.val '' ((f ∘ i) ⁻¹' c.source)
    have ho : IsOpen U := bo.isOpenEmbedding_subtypeVal.isOpenMap _
      (c.open_source.preimage (hf.continuous.comp ci))
    let j : U → B := fun y => ⟨y.val, by obtain ⟨v,_,hv⟩ := y.property; rw [← hv]; exact v.property⟩
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    have hj (y : U) : f (i (j y)) ∈ c.source := by
      obtain ⟨v,hv,hy⟩ := y.property
      rwa [show j y = v from Subtype.ext hy.symm]
    let g : U → V (n+1) := fun y => e (c (f (i (j y)))).val
    have cg : Continuous g := e.continuous.comp (continuous_subtype_val.comp
      (c.continuousOn.comp_continuous (hf.continuous.comp (ci.comp cj)) hj))
    have ig : Function.Injective g := by
      intro y z he
      have hy := hf.injective (c.injOn (hj y) (hj z) (Subtype.ext (e.injective he)))
      exact Subtype.ext (congrArg (fun w : Disk (n+1) => w.val) hy)
    have hg := (P202.InvarianceDomain.isOpenMap_injection n U ho g cg ig).isOpen_range
    have ht : ContinuousAt (fun y => e (c y).val) (f x) :=
      e.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp (c.continuousAt hc))
    have hm : e (c (f x)).val ∈ range g :=
      ⟨⟨x.val,⟨⟨x.val,hx⟩,hc,rfl⟩⟩,rfl⟩
    filter_upwards [ht.preimage_mem_nhds (hg.mem_nhds hm),c.open_source.mem_nhds hc] with y hy hyc
    obtain ⟨v,hv⟩ := hy
    exact ⟨i (j v),(j v).property,c.injOn (hj v) hyc (Subtype.ext (e.injective hv))⟩


variable {w : ℝ}

/-- Local coordinates for the open part of the outgoing collar. -/
def window (w : ℝ) (d : ℕ) : Set (V d × ℝ) :=
  {z | ‖z.1‖ < 1 ∧ -w < z.2 ∧ z.2 ≤ 0}

variable {A L : Closed.{u} d} {C : Cobordism A L}

def baseChart (c : Collared C) (f : Disk d → L.X) (z : window c.right.width d) :=
  c.right.j (f ⟨z.val.1,z.property.1.le⟩,
    ⟨-z.val.2,neg_nonneg.mpr z.property.2.2,neg_lt.mp z.property.2.1⟩)

set_option maxHeartbeats 600000 in
theorem baseChart_open (hd : 0 < d) (c : Collared C) {f : Disk d → L.X} (hf : IsEmbedding f) :
    IsOpenEmbedding (baseChart c f) := by
  let W := window c.right.width d
  let i : W → Disk d × Ico (0:ℝ) c.right.width := fun z =>
    (⟨z.val.1,z.property.1.le⟩,⟨-z.val.2,neg_nonneg.mpr z.property.2.2,neg_lt.mp z.property.2.1⟩)
  let j := fun z : Disk d × Ico (0:ℝ) c.right.width => (z.1.val,-z.2.val)
  have ci : Continuous i := by unfold i; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have eq : j ∘ i = Subtype.val := by ext z <;> simp [i,j]
  have hi : IsEmbedding i := IsEmbedding.of_comp ci cj (eq.symm ▸ IsEmbedding.subtypeVal)
  let g := Prod.map f (id : Ico (0:ℝ) c.right.width → _)
  have ho : IsOpenEmbedding (g ∘ i) := by
    refine ⟨(hf.prodMap IsEmbedding.id).comp hi,?_⟩
    have hr : range (g ∘ i) = (f '' {x | ‖x.val‖ < 1}) ×ˢ univ := by
      ext p
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨⟨(i x).1,x.property.1,rfl⟩,mem_univ _⟩
      · rcases p with ⟨y,t⟩
        rintro ⟨⟨x,hx,rfl⟩,_⟩
        refine ⟨⟨(x.val,-t.val),hx,neg_lt_neg t.property.2,neg_nonpos.mpr t.property.1⟩,?_⟩
        exact Prod.ext rfl (Subtype.ext (neg_neg _))
    rw [hr]
    exact (disk_open hd (L := L) hf).prod isOpen_univ
  exact c.right.product.1.comp ho

lemma baseChart_disjoint (c : Collared C) (f : Disk d → L.X) :
    Disjoint (range C.incoming.map) (range (baseChart c f)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  let t : Ico (0:ℝ) c.right.width :=
    ⟨-y.val.2,neg_nonneg.mpr y.property.2.2,neg_lt.mp y.property.2.1⟩
  let b := f ⟨y.val.1,y.property.1.le⟩
  change c.right.j (b,t) = C.incoming.map x at hy
  have ht := (c.right.inward (b,t)).mp (hy.symm ▸ (C.incoming.incl x).property)
  have he : t = ⟨0,le_rfl,c.right.pos⟩ := Subtype.ext ht
  rw [he,c.right.base] at hy
  exact disjoint_left.mp C.separate (mem_range_self x) ⟨b,Subtype.ext hy⟩

namespace Model
variable (M : Model φ ψ a δ w d)

/-- The old portion in meridian coordinates covers the negative side. -/
theorem inlet (z : V d × ℝ) :
    z.2 ≤ -1-‖z.1‖^2 ↔ ∃ x t, t ≤ 0 ∧ meridian M.k x t = z := by
  obtain ⟨I,_,_,hl,hr⟩ := coordinates (d := d) M.pos
  constructor
  · intro hz
    have he : meridian M.k (I z).1 (I z).2 = z := hr z
    refine ⟨_,_,(inlet_side M.pos (I z).1 (I z).2).1.mp ?_,he⟩
    rw [he]
    linarith
  · rintro ⟨x,t,ht,rfl⟩
    have := (inlet_side M.pos x t).1.mpr ht
    linarith

lemma outside (hw : 0 < w) (ha : a+δ < 1)
    {x : V d} {t : ℝ} (ht : t ≤ 0) (hx : (x,t) ∉ window w d) :
    M.compress (meridian M.k x t) = (x,t) := by
  apply M.untouched x t ht
  by_cases h : ‖x‖ < 1
  · left
    have hh : ¬ -w < t := fun hh => hx ⟨h,hh,ht⟩
    linarith
  · right
    nlinarith

lemma old_mem (hw : 0 < w) (ha : a+δ < 1) (h : Shape φ e a)
    (x : V d) (t : ℝ) (hz : (x,t) ∈ window w d) :
    M.compress (meridian M.k x t) ∈ window w d := by
  let z := meridian M.k x t
  have hz' : z.2 ≤ -1-‖z.1‖^2 := (M.inlet z).mpr ⟨x,t,hz.2.2,rfl⟩
  have ht := (M.side z).1.mpr ((h.sharp_union z.2 _ (sq_nonneg _)).mpr (Or.inl hz'))
  by_contra hn
  have eq : meridian M.k (M.compress z).1 (M.compress z).2 = z :=
    M.compress.injective (M.outside hw ha ht hn)
  obtain ⟨I,_,_,hl,_⟩ := coordinates (d := d) M.pos
  have he : M.compress z = (x,t) := hl.injective eq
  exact hn (he.symm ▸ hz)

lemma extra_mem (hw : 0 < w) (ha : a+δ < 1)
    {z : V d × ℝ} (hz : z ∈ unrounded φ a d)
    (hy : -1-‖z.1‖^2 ≤ z.2) (hb : ‖z.1‖^2 < 1) :
    M.compress z ∈ window w d := by
  have ht := (M.side z).1.mpr hz
  by_contra hn
  have eq : meridian M.k (M.compress z).1 (M.compress z).2 = z :=
    M.compress.injective (M.outside hw ha ht hn)
  have h0 := (inlet_side M.pos (M.compress z).1 (M.compress z).2)
  dsimp only at h0
  rw [eq] at h0
  have he := h0.1.mpr ht
  have ht0 := h0.2.mp (by linarith)
  have hx := congrArg Prod.fst eq
  simp [meridian,ht0] at hx
  apply hn
  exact ⟨by rw [hx]; nlinarith [norm_nonneg z.1],by linarith,ht⟩
end Model

open Function in
theorem implant {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Y : Type} [TopologicalSpace Y] {j : Y → X} (hj : IsOpenEmbedding j)
    (g : Y → Y) (hg : Continuous g) (hi : Injective g)
    {K : Set Y} (hk : IsCompact K) (hf : ∀ y, y ∉ K → g y = y) :
    ∃ G : X → X, IsEmbedding G ∧ (∀ y, G (j y) = j (g y)) ∧
      (∀ x, x ∉ range j → G x = x) ∧
      ∀ x, x ∉ range j → G =ᶠ[𝓝 x] id := by
  let G := extend j (j ∘ g) id
  have eq (y : Y) : G (j y) = j (g y) := hj.injective.extend_apply _ _ _
  have out (x : X) (hx : x ∉ range j) : G x = x := extend_apply' _ _ _ hx
  have ev (x : X) (hx : x ∉ range j) : G =ᶠ[𝓝 x] id := by
    have h0 : x ∈ (j '' K)ᶜ := fun h => hx (image_subset_range _ _ h)
    filter_upwards [(hk.image hj.continuous).isClosed.isOpen_compl.mem_nhds h0] with z hz
    by_cases h : z ∈ range j
    · obtain ⟨y,rfl⟩ := h
      rw [eq,hf y (fun hy => hz ⟨y,hy,rfl⟩)]
      rfl
    exact out z h
  have cont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      apply hj.continuousAt_iff.mp
      rw [show G ∘ j = j ∘ g from funext eq]
      exact (hj.continuous.comp hg).continuousAt
    exact continuousAt_id.congr (ev x hx).symm
  have inj : Injective G := by
    intro x y he
    by_cases hx : x ∈ range j
    · obtain ⟨z,rfl⟩ := hx
      rw [eq] at he
      by_cases hy : y ∈ range j
      · obtain ⟨t,rfl⟩ := hy
        rw [eq] at he
        exact congrArg j (hi (hj.injective he))
      rw [out _ hy] at he
      exact False.elim (hy ⟨_,he⟩)
    rw [out _ hx] at he
    by_cases hy : y ∈ range j
    · obtain ⟨t,rfl⟩ := hy
      rw [eq] at he
      exact False.elim (hx ⟨_,he.symm⟩)
    exact he.trans (out _ hy)
  exact ⟨G,(cont.isClosedEmbedding inj).isEmbedding,eq,out,ev⟩

theorem Model.insert {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (M : Model φ ψ a δ w d) (h : Shape φ e a) (hw : 0 < w) (ha : a+δ < 1)
    {j : window w d → X} (hj : IsOpenEmbedding j) :
    ∃ G : X → X, IsEmbedding G ∧
      (∀ z, G (j z) = j ⟨M.compress (meridian M.k z.val.1 z.val.2),
        M.old_mem hw ha h _ _ z.property⟩) ∧
      (∀ x, x ∉ range j → G x = x) ∧
      ∀ x, x ∉ range j → G =ᶠ[𝓝 x] id := by
  let g := fun z : window w d => (⟨M.compress (meridian M.k z.val.1 z.val.2),
    M.old_mem hw ha h _ _ z.property⟩ : window w d)
  obtain ⟨I,_,hs,hl,_⟩ := coordinates (d := d) M.pos
  have hg : Continuous g :=
    (M.compress.continuous.comp (hs.continuous.comp continuous_subtype_val)).subtype_mk _
  have hi : Function.Injective g := by
    intro x y he
    have eq : (g x).val = (g y).val := congrArg Subtype.val he
    exact Subtype.ext (hl.injective (M.compress.injective eq))
  let S := Metric.closedBall (0 : V d) (Real.sqrt (max 0 (a+δ))) ×ˢ Icc (-w/2) 0
  have sub : S ⊆ window w d := by
    intro z hz
    obtain ⟨hx,hy⟩ := hz
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    have hr : Real.sqrt (max 0 (a+δ)) < 1 := by
      rw [Real.sqrt_lt (le_max_left _ _) zero_le_one]
      simpa using max_lt zero_lt_one ha
    exact ⟨hx.trans_lt hr,by linarith [hy.1],hy.2⟩
  have hk : IsCompact (Subtype.val ⁻¹' S : Set (window w d)) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact sub)]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  apply implant hj g hg hi hk
  intro z hz
  apply Subtype.ext
  apply M.untouched _ _ z.property.2.2
  by_cases ht : z.val.2 ≤ -w/2
  · exact Or.inl ht
  right
  by_contra! hn
  apply hz
  exact ⟨Metric.mem_closedBall.mpr (by
    rw [dist_zero_right,Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    exact hn.le.trans (le_max_right _ _)),(le_of_not_ge ht),z.property.2.2⟩

/-- Realize the compressed old summand inside the original cobordism. -/
structure Placement (c : Collared C) (f : Disk d → L.X)
    (M : Model φ ψ a δ c.right.width d) where
  base : IsOpenEmbedding (baseChart c f)
  old : C.W.X → C.W.X
  emb : IsEmbedding old
  local_eq : ∀ (z z' : window c.right.width d),
    M.compress (meridian M.k z.val.1 z.val.2) = z'.val →
    old (baseChart c f z) = baseChart c f z'
  off : ∀ x, x ∉ range (baseChart c f) → old =ᶠ[𝓝 x] id

theorem Model.place (hd : 0 < d) (c : Collared C) {f : Disk d → L.X} (hf : IsEmbedding f)
    (M : Model φ ψ a δ c.right.width d) (h : Shape φ e a) (ha : a+δ < 1) :
    Nonempty (Placement c f M) := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have := C.compact
  have hj := baseChart_open hd c hf
  obtain ⟨G,hG,eq,_,ev⟩ := M.insert h c.right.pos ha hj
  refine ⟨hj,G,hG,?_,ev⟩
  intro z z' he
  rw [eq]
  exact congrArg (baseChart c f) (Subtype.ext he)

namespace Placement
variable {c : Collared C} {f : Disk d → L.X} {M : Model φ ψ a δ c.right.width d}
    (P : Placement c f M)

lemma incoming (x : A.X) : P.old (C.incoming.map x) = C.incoming.map x :=
  (P.off _ (disjoint_left.mp (baseChart_disjoint c f) (mem_range_self x))).eq_of_nhds

lemma initial :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
      P.old (c.left.j (x,s)) = c.left.j (x,s) := by
  have := A.closed.1
  let U := interior {x | P.old x = x}
  let z : Ico (0:ℝ) c.left.width := ⟨0,le_rfl,c.left.pos⟩
  have sub : (univ : Set A.X) ×ˢ {z} ⊆ c.left.j ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    change c.left.j (x,⟨0,le_rfl,c.left.pos⟩) ∈ U
    rw [c.left.base]
    exact mem_interior_iff_mem_nhds.mpr
      (P.off _ (disjoint_left.mp (baseChart_disjoint c f) (mem_range_self x)))
  obtain ⟨B,V,_,hV,hB,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_interior.preimage c.left.product.1.continuous) sub
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
  have ht : (0:ℝ) ∈ T := hz (mem_singleton z)
  obtain ⟨b,hb,hbt⟩ : ∃ b, 0 < b ∧ Ico 0 b ⊆ T :=
    exists_Ico_subset_of_mem_nhds (hT.mem_nhds ht) ⟨c.left.width,c.left.pos⟩
  exact ⟨b,hb,fun x s hs => (show c.left.j (x,s) ∈ {y | P.old y = y} from interior_subset (h (a := (x,s)) ⟨hB (mem_univ _),hbt ⟨s.property.1,hs⟩⟩))⟩

end Placement


def tube (a : ℝ) (d : ℕ) : Set (V d × ℝ) :=
  {z | -1-‖z.1‖^2 ≤ z.2 ∧ z.2 ≤ ‖z.1‖^2 ∧ ‖z.1‖^2 ≤ a}

def dome (φ : ℝ → ℝ) (d : ℕ) : Set (V d × ℝ) :=
  {z | ‖z.1‖^2 ≤ slice φ z.2}

def extra (φ : ℝ → ℝ) (a : ℝ) (d : ℕ) : Set (V d × ℝ) := tube a d ∪ dome φ d

lemma Shape.dome_le (h : Shape φ e a) {z : V d × ℝ} (hz : z ∈ dome φ d) :
    ‖z.1‖^2 ≤ z.2 ∧ ‖z.1‖^2 ≤ 1/4 := by
  change ‖z.1‖^2 ≤ 1/4-φ (z.2-1/4) at hz
  have hv := (h.bounds (z.2-1/4)).1
  constructor <;> linarith [neg_le_abs (z.2-1/4),abs_nonneg (z.2-1/4)]

lemma Shape.extra_le (h : Shape φ e a) {z : V d × ℝ} (hz : z ∈ extra φ a d) :
    -1-‖z.1‖^2 ≤ z.2 ∧ ‖z.1‖^2 < 1 := by
  rcases hz with hz|hz
  · exact ⟨hz.1,by linarith [hz.2.2,h.gap,h.pos]⟩
  obtain ⟨h₁,h₂⟩ := h.dome_le hz
  constructor <;> linarith [sq_nonneg ‖z.1‖]

lemma Shape.inside (h : Shape φ e a) (z : V d × ℝ) :
    z ∈ unrounded φ a d ↔ z.2 ≤ -1-‖z.1‖^2 ∨ z ∈ extra φ a d :=
  h.sharp_union _ _ (sq_nonneg _)

namespace Placement
variable {c : Collared C} {f : Disk d → L.X} {M : Model φ ψ a δ c.right.width d}
    (P : Placement c f M) (h : Shape φ e a) (ha : a+δ < 1)

def addCoord (M : Model φ ψ a δ c.right.width d) (h : Shape φ e a) (ha : a+δ < 1)
    (z : extra φ a d) : window c.right.width d :=
  ⟨M.compress z.val,M.extra_mem c.right.pos ha ((h.inside _).mpr (Or.inr z.property))
    (h.extra_le z.property).1 (h.extra_le z.property).2⟩

def added (c : Collared C) (f : Disk d → L.X) (M : Model φ ψ a δ c.right.width d)
    (h : Shape φ e a) (ha : a+δ < 1) : extra φ a d → C.W.X :=
  baseChart c f ∘ addCoord (c := c) M h ha

include P

lemma added_emb : IsEmbedding (added c f M h ha) := by
  apply P.base.isEmbedding.comp
  have hc := M.compress.continuous.comp (continuous_subtype_val (p := fun z => z ∈ extra φ a d))
  exact IsEmbedding.of_comp (hc.subtype_mk _) continuous_subtype_val
    (M.compress.isEmbedding.comp IsEmbedding.subtypeVal)

lemma cover (x : C.W.X) : x ∈ range P.old ∨ x ∈ range (added c f M h ha) := by
  by_cases hx : x ∈ range (baseChart c f)
  · obtain ⟨z,rfl⟩ := hx
    let y := M.compress.symm z.val
    have he : M.compress y = z.val := M.compress.apply_symm_apply _
    have hy := (M.side y).1.mp (by rw [he]; exact z.property.2.2)
    rcases (h.inside _).mp hy with ho|hn
    · obtain ⟨v,t,ht,hv⟩ := (M.inlet y).mp ho
      have hw : (v,t) ∈ window c.right.width d := by
        by_contra hh
        have heq := M.outside c.right.pos ha ht hh
        rw [hv,he] at heq
        exact hh (heq ▸ z.property)
      exact Or.inl ⟨baseChart c f ⟨_,hw⟩,P.local_eq _ z (by dsimp; rw [hv,he])⟩
    exact Or.inr ⟨⟨y,hn⟩,congrArg (baseChart c f) (Subtype.ext he)⟩
  exact Or.inl ⟨x,(P.off x hx).eq_of_nhds⟩

lemma meet (x : C.W.X) (z : extra φ a d) :
    P.old x = added c f M h ha z ↔
      z.val.2 = -1-‖z.val.1‖^2 ∧
        ∃ v : Disk d, v.val = z.val.1 ∧ x = C.outgoing.map (f v) := by
  constructor
  · intro hx
    have hx' : x ∈ range (baseChart c f) := by
      by_contra hn
      exact hn ⟨_,hx.symm.trans (P.off x hn).eq_of_nhds⟩
    obtain ⟨u,rfl⟩ := hx'
    let y := meridian M.k u.val.1 u.val.2
    let t : window c.right.width d :=
      ⟨M.compress y,M.old_mem c.right.pos ha h _ _ u.property⟩
    have ht : t = addCoord (c := c) M h ha z :=
      P.base.injective ((P.local_eq u t rfl).symm.trans hx)
    have hy : y = z.val := M.compress.injective (congrArg Subtype.val ht)
    have hs : z.val.2 ≤ -1-‖z.val.1‖^2 := (M.inlet _).mpr ⟨_,_,u.property.2.2,hy⟩
    have he := hs.antisymm (h.extra_le z.property).1
    have hu : u.val.2 = 0 := (inlet_side M.pos u.val.1 u.val.2).2.mp (by
      change -1-y.2-‖y.1‖^2 = 0
      rw [hy]; linarith)
    have hval : u.val.1 = z.val.1 := by
      have hh := congrArg Prod.fst hy
      simpa [y,meridian,hu] using hh
    refine ⟨he,⟨u.val.1,u.property.1.le⟩,hval,?_⟩
    unfold baseChart
    convert c.right.base (f ⟨u.val.1,u.property.1.le⟩) using 2
    exact Prod.ext rfl (Subtype.ext (by dsimp; linarith))
  · rintro ⟨he,v,hv,rfl⟩
    have hlt : ‖v.val‖ < 1 := by
      rw [hv]
      nlinarith [(h.extra_le z.property).2,norm_nonneg z.val.1]
    let u : window c.right.width d := ⟨(v.val,0),hlt,neg_lt_zero.mpr c.right.pos,le_rfl⟩
    have heq : baseChart c f u = C.outgoing.map (f v) := by
      unfold baseChart
      convert c.right.base (f v) using 2
      exact Prod.ext rfl (Subtype.ext (neg_zero))
    rw [← heq]
    apply P.local_eq
    change M.compress (meridian M.k v.val 0) = M.compress z.val
    apply congrArg M.compress
    simp [meridian,hv,Prod.ext_iff,he]
end Placement

namespace Block
variable (i : Sphere 1) {r : ℝ}

def sign (x : V 1) := i.val 0 * x 0

lemma norm (x : V 1) : |sign i x| = ‖x‖ := by
  have n (y : V 1) : ‖y‖ = |y 0| := by simp [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs]
  rw [sign,abs_mul,← n i.val,i.property,one_mul,n]

lemma unit : sign i i.val = 1 := by
  have h := norm i i.val
  rwa [sign,abs_of_nonneg (mul_self_nonneg _),i.property] at h

lemma flip (j : Sphere 1) (hj : j ≠ i) : sign i j.val = -1 := by
  have h := (norm i j.val).trans j.property
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
  · have hn := unit i
    have hu : i.val 0 ≠ 0 := by
      intro hz
      simp [sign,hz] at hn
    apply False.elim
    apply hj
    apply Subtype.ext
    apply PiLp.ext
    intro k
    rw [Subsingleton.elim k 0]
    exact mul_left_cancel₀ hu (h.trans hn.symm)
  exact h

def tubeMap (r : ℝ) (p : Handle 1 d) : V d × ℝ :=
  let x := r • p.2.val
  (x, (‖x‖^2+1/2)*sign i p.1.val-1/2)

lemma top (r : ℝ) (x : Disk d) :
    tubeMap i r (wall (i,x)) = (r • x.val,‖r • x.val‖^2) := by
  simp [tubeMap,wall,unit]

lemma bottom {j : Sphere 1} (hj : j ≠ i) (r : ℝ) (x : Disk d) :
    tubeMap i r (wall (j,x)) = (r • x.val,-1-‖r • x.val‖^2) := by
  simp only [tubeMap,wall,flip i j hj]
  congr 1
  ring

lemma scale (hr : 0 < r) (x : Disk d) : ‖r • x.val‖^2 ≤ r^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hr.le x.property) _

lemma unscale (hr : 0 < r) (x : V d) (hx : ‖x‖^2 ≤ r^2) :
    ∃ z : Disk d, r • z.val = x := by
  have hv : ‖r⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    nlinarith
  exact ⟨⟨_,hv⟩,smul_inv_smul₀ hr.ne' _⟩

lemma tube_mem (hr : 0 < r) (p : Handle 1 d) : tubeMap i r p ∈ tube (r^2) d := by
  obtain ⟨l,u⟩ := abs_le.mp ((norm i p.1.val).le.trans p.1.property)
  have hn : 0 < ‖r • p.2.val‖^2+1/2 := by positivity
  refine ⟨?_,?_,scale hr p.2⟩ <;> dsimp [tubeMap] <;>
    linarith [mul_le_mul_of_nonneg_left l hn.le,mul_le_mul_of_nonneg_left u hn.le]

lemma onto (hr : 0 < r) (z : V d × ℝ) (hz : z ∈ tube (r^2) d) :
    ∃ p : Handle 1 d, tubeMap i r p = z := by
  obtain ⟨x,hx⟩ := unscale hr z.1 hz.2.2
  let t := (z.2+1/2)/(‖z.1‖^2+1/2)
  have hn : 0 < ‖z.1‖^2+1/2 := by positivity
  have ht : ‖t • i.val‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,i.property,mul_one,abs_le]
    exact ⟨(le_div_iff₀ hn).mpr (by linarith [hz.1]),(div_le_iff₀ hn).mpr (by linarith [hz.2.1])⟩
  have hu : sign i (t • i.val) = t := by
    change i.val 0 * (t * i.val 0) = t
    rw [mul_left_comm,show i.val 0*i.val 0=1 from unit i,mul_one]
  refine ⟨(⟨_,ht⟩,x),?_⟩
  simp only [tubeMap,hx,hu,t,mul_div_cancel₀ _ hn.ne',add_sub_cancel_right,Prod.mk.eta]

lemma emb (hr : 0 < r) : IsEmbedding (tubeMap (d := d) i r) := by
  let f := fun p : V d × ℝ => (((p.2+1/2)/(‖p.1‖^2+1/2)) • i.val,r⁻¹ • p.1)
  have hf : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  have he : f ∘ tubeMap (d := d) i r = (fun p => (p.1.val,p.2.val)) := by
    funext p
    simp only [Function.comp,f,tubeMap,sub_add_cancel,
      mul_div_cancel_left₀ _ (by positivity : ‖r • p.2.val‖^2+1/2 ≠ 0),inv_smul_smul₀ hr.ne']
    refine Prod.ext ?_ rfl
    apply PiLp.ext
    intro j
    rw [Subsingleton.elim j 0]
    change i.val 0 * p.1.val 0 * i.val 0 = p.1.val 0
    rw [mul_right_comm,show i.val 0*i.val 0=1 from unit i,one_mul]
  apply IsEmbedding.of_comp _ hf
  · rw [he]
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  · unfold tubeMap sign
    fun_prop

end Block

/-- A rotation of the disk coordinate and a shear put the marked cap into
the axial chart. -/
def capChart (φ : ℝ → ℝ) (R : V d ≃ₗᵢ[ℝ] V d) :
    dome φ d ≃ₜ {p : V d × ℝ // φ ((p.2-1/4)-(1/2-p.2-‖p.1‖^2)) -
      ((p.2-1/4)+(1/2-p.2-‖p.1‖^2)) ≤ 0} := by
  let F := fun z : V d × ℝ => (R z.1,(z.2-‖z.1‖^2+1/2)/2)
  let G := fun p : V d × ℝ => (R.symm p.1,axis p)
  have ha (z : V d × ℝ) : axis (F z) = z.2 := by
    simp only [axis,F,R.norm_map]
    ring
  have l : Function.LeftInverse G F := by
    intro z
    exact Prod.ext (R.symm_apply_apply _) (ha z)
  have r : Function.RightInverse G F := by
    intro p
    apply Prod.ext
    · exact R.apply_symm_apply _
    simp only [G,F,axis,R.symm.norm_map]
    ring
  let H : V d × ℝ ≃ₜ V d × ℝ :=
    ⟨⟨F,G,l,r⟩,by unfold F; fun_prop,by unfold G axis; fun_prop⟩
  apply H.sets
  ext z
  change ‖z.1‖^2 ≤ slice φ z.2 ↔ _ - _ ≤ (0:ℝ)
  rw [cap_iff,show H z = F z from rfl,ha]
  simp [F]

lemma capChart_flat (φ : ℝ → ℝ) (R : V d ≃ₗᵢ[ℝ] V d)
    (z : dome φ d) (hz : z.val.2 = ‖z.val.1‖^2) :
    (capChart φ R z).val = (R z.val.1,1/4) := by
  change (R z.val.1,(z.val.2-‖z.val.1‖^2+1/2)/2) = _
  rw [hz,sub_self,zero_add]
  norm_num

open SurgeryData

/-- The coordinate of the root end of a one-handle. -/
def opposite (i : Sphere 1) : Sphere 1 := ⟨-i.val,by rw [norm_neg,i.property]⟩

lemma opposite_ne (i : Sphere 1) : opposite i ≠ i := by
  have hh : Block.sign i (opposite i).val = -1 := by
    change i.val 0 * -i.val 0 = -1
    rw [mul_neg,show i.val 0*i.val 0=1 from Block.unit i]
  intro he
  rw [he,Block.unit] at hh
  norm_num at hh

lemma eq_opposite {i j : Sphere 1} (hj : j ≠ i) : j = opposite i := by
  have e := (Block.flip i j hj).trans (Block.flip i _ (opposite_ne i)).symm
  have hu : i.val 0 ≠ 0 := by
    have h := Block.unit i
    intro hz
    simp [Block.sign,hz] at h
  apply Subtype.ext
  apply PiLp.ext
  intro k
  rw [Subsingleton.elim k 0]
  exact mul_left_cancel₀ hu e

private theorem twoPieces {X Y : Type u} {B : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace B] [CompactSpace X] [CompactSpace B]
    [CompactSpace Y] [T2Space Y] [T2Space X]
    (l : X → Y) (r : B → Y) (el : IsEmbedding l) (er : IsEmbedding r)
    (dis : ∀ x z, l x ≠ r z) (cov : ∀ y, y ∈ range l ∨ y ∈ range r)
    (L : X → X) (R : B → X) (eL : IsEmbedding L) (eR : IsEmbedding R)
    (sep : ∀ x z, L x ≠ R z) :
    ∃ F : Y → X, IsEmbedding F ∧ (∀ x, F (l x) = L x) ∧ ∀ z, F (r z) = R z := by
  have inj {T : Type u} {f : X → T} {g : B → T}
      (hf : Function.Injective f) (hg : Function.Injective g)
      (hd : ∀ x z, f x ≠ g z) : Function.Injective (Sum.elim f g) := by
    rintro (x|x) (z|z) he
    · exact congrArg Sum.inl (hf he)
    · exact (hd _ _ he).elim
    · exact (hd _ _ he.symm).elim
    · exact congrArg Sum.inr (hg he)
  have hs : Function.Surjective (Sum.elim l r) := by
    intro y
    rcases cov y with ⟨x,hx⟩|⟨z,hz⟩
    · exact ⟨Sum.inl x,hx⟩
    · exact ⟨Sum.inr z,hz⟩
  let e := Equiv.ofBijective (Sum.elim l r) ⟨inj el.injective er.injective dis,hs⟩
  have ce : Continuous e := continuous_sum_dom.mpr ⟨el.continuous,er.continuous⟩
  let H := ce.homeoOfEquivCompactToT2
  have cc : Continuous (Sum.elim L R) := continuous_sum_dom.mpr ⟨eL.continuous,eR.continuous⟩
  have ec := (cc.isClosedEmbedding (inj eL.injective eR.injective sep)).isEmbedding
  refine ⟨Sum.elim L R ∘ H.symm,ec.comp H.symm.isEmbedding,?_,?_⟩
  · intro x
    exact congrArg (Sum.elim L R) (H.symm_apply_apply (Sum.inl x))
  · intro z
    exact congrArg (Sum.elim L R) (H.symm_apply_apply (Sum.inr z))

variable {N : Closed.{u} d} {D : Cobordism A N} {z : Framing L 0 (d+1)}

private lemma compactDisk (d : ℕ) : CompactSpace (Disk d) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall] using! isCompact_closedBall (0 : V d) 1

lemma zeroSplit (Z : Step C.outgoing D.outgoing z) (j : dome φ d → D.W.X)
    (hj : IsEmbedding j) (hr : range j = range Z.glue.block) :
    CompactSpace (dome φ d) ∧ (∀ x y, Z.glue.old x ≠ j y) ∧
      ∀ x, x ∈ range Z.glue.old ∨ x ∈ range j := by
  have := compactDisk 0
  have := compactDisk (d+1)
  refine ⟨?_,?_,?_⟩
  · rw [← isCompact_univ_iff, hj.isCompact_iff,image_univ,hr]
    exact isCompact_range Z.glue.blockEmb.continuous
  · intro x y eq
    obtain ⟨t,ht⟩ := (show j y ∈ range Z.glue.block by rw [← hr]; exact mem_range_self y)
    obtain ⟨v,_,_⟩ := (Z.glue.meet x t).mp (eq.trans ht.symm)
    have h := v.1.property
    rw [Subsingleton.elim v.1.val 0,norm_zero] at h
    exact zero_ne_one h
  · intro x
    rw [hr]
    obtain ⟨t,ht⟩ := Z.glue.quotientMap.surjective x
    cases t with
    | inl v => exact Or.inl ⟨v,ht⟩
    | inr v => exact Or.inr ⟨v,ht⟩


namespace Placement
variable {r : ℝ} {c : Collared C} {f : Disk d → L.X}
    {M : Model φ ψ (r^2) δ c.right.width d} (P : Placement c f M)

def fromCap (a : ℝ) (z : dome φ d) : extra φ a d := ⟨z.val,Or.inr z.property⟩

def fromTube (φ : ℝ → ℝ) (i : Sphere 1) (hr : 0 < r) (t : Handle 1 d) : extra φ (r^2) d :=
  ⟨Block.tubeMap i r t,Or.inl (Block.tube_mem i hr t)⟩

set_option maxHeartbeats 800000 in
theorem pushout (Z : Step C.outgoing D.outgoing z) (j : dome φ d → D.W.X)
    (hj : IsEmbedding j) (he : range j = range Z.glue.block)
    (h : Shape φ e (r^2)) (ha : r^2+δ < 1)
    (a : Framing N 1 d) (i : Sphere 1) (hr : 0 < r)
    (cap : ∀ x : Disk d, ∃ p : dome φ d, p.val = (r • x.val,‖r • x.val‖^2) ∧
      D.outgoing.map (a.a (i,x)) = j p)
    (root : ∀ x : Disk d, ∃ y : Disk d, y.val = r • x.val ∧
      D.outgoing.map (a.a (opposite i,x)) = Z.glue.old (C.outgoing.map (f y))) :
    ∃ B : Pushout D.W C.W (D.outgoing.map ∘ a.a),
      (∀ x, B.old (Z.glue.old x) = P.old x) ∧
      (∀ y, B.old (j y) = added c f M h ha (fromCap _ y)) ∧
      ∀ t, B.block t = added c f M h ha (fromTube φ i hr t) := by
  have := C.compact
  have := D.compact
  have := C.W.smooth.topologicalManifold.hausdorff
  have := D.W.smooth.topologicalManifold.hausdorff
  have := compactDisk 1
  have := compactDisk d
  obtain ⟨hb,dis,cov⟩ := zeroSplit Z j hj he
  let J := added c f M h ha
  have ej : IsEmbedding J := P.added_emb h ha
  have ec : IsEmbedding (fromCap (φ := φ) (d := d) (r^2)) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have sep (x : C.W.X) (p : dome φ d) : P.old x ≠ J (fromCap _ p) := by
    intro heq
    have hx : p.val.2 = -1-‖p.val.1‖^2 := ((P.meet h ha x _).mp heq).1
    linarith [(h.dome_le p.property).1,sq_nonneg ‖p.val.1‖]
  obtain ⟨F,hF,hl,hj'⟩ := twoPieces _ _ Z.glue.oldEmb hj dis cov _ _ P.emb (ej.comp ec) sep
  let G := J ∘ fromTube (d := d) φ i hr
  have eg : IsEmbedding G := ej.comp (IsEmbedding.of_comp
    ((Block.emb i hr).continuous.subtype_mk _) continuous_subtype_val (Block.emb i hr))
  have wallEq (v : Wall 1 d) : F (D.outgoing.map (a.a v)) = G (wall v) := by
    rcases v with ⟨l,x⟩
    by_cases hi : l = i
    · subst l
      obtain ⟨p,hp,ep⟩ := cap x
      rw [ep,hj']
      exact congrArg J (Subtype.ext (hp.trans (Block.top i r x).symm))
    rw [eq_opposite hi]
    obtain ⟨y,hy,ey⟩ := root x
    rw [ey,hl]
    apply (P.meet h ha _ _).mpr
    have eq : (fromTube φ i hr (wall (opposite i,x))).val =
        (r • x.val,-1-‖r • x.val‖^2) := Block.bottom i (opposite_ne i) r x
    rw [eq]
    exact ⟨rfl,y,hy,rfl⟩
  have joint (x : D.W.X) (t : Handle 1 d) : F x = G t ↔
      ∃ v, (D.outgoing.map ∘ a.a) v = x ∧ wall v = t := by
    constructor
    · intro hxt
      have ht := Block.tube_mem i hr t
      obtain ⟨v,hv⟩ := Block.unscale hr _ ht.2.2
      have wh : ∃ w : Sphere 1, wall (w,v) = t := by
        rcases cov x with ⟨u,rfl⟩|⟨p,rfl⟩
        · rw [hl] at hxt
          have eq : (Block.tubeMap i r t).2 = -1-‖(Block.tubeMap i r t).1‖^2 :=
            ((P.meet h ha u _).mp hxt).1
          refine ⟨opposite i,(Block.emb i hr).injective ?_⟩
          rw [Block.bottom i (opposite_ne i),hv,← eq]
        · rw [hj'] at hxt
          have hh : p.val = Block.tubeMap i r t :=
            congrArg (fun z : extra φ (r^2) d => z.val) (ej.injective hxt)
          have hh' := (h.dome_le p.property).1
          rw [hh] at hh'
          have eq := ht.2.1.antisymm hh'
          refine ⟨i,(Block.emb i hr).injective ?_⟩
          rw [Block.top,hv,← eq]
      obtain ⟨l,heq⟩ := wh
      refine ⟨(l,v),hF.injective ?_,heq⟩
      exact (wallEq _).trans ((congrArg G heq).trans hxt.symm)
    · rintro ⟨v,rfl,rfl⟩
      exact wallEq v
  have onto : Function.Surjective (Sum.elim F G) := by
    intro x
    rcases P.cover h ha x with ⟨y,rfl⟩|⟨p,rfl⟩
    · exact ⟨Sum.inl (Z.glue.old y),hl y⟩
    rcases p.property with ht|hc
    · obtain ⟨t,ht⟩ := Block.onto i hr p.val ht
      exact ⟨Sum.inr t,congrArg J (Subtype.ext ht)⟩
    · exact ⟨Sum.inl (j ⟨p.val,hc⟩),hj' _⟩
  have cont : Continuous (Sum.elim F G) := continuous_sum_dom.mpr ⟨hF.continuous,eg.continuous⟩
  exact ⟨⟨F,G,hF,eg,joint,cont.isClosedMap.isQuotientMap cont onto⟩,hl,hj',fun _ => rfl⟩

end Placement

/-- Postcomposition with a globally smooth function preserves the ambient plot. -/
lemma smooth_post {X : Type u} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i : X → E}
    {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {f : s → X} {x : s}
    (hf : ambient i s f x) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ambient (g ∘ i) s f x := by
  obtain ⟨V,ho,hx,l,hl,he⟩ := hf
  exact ⟨V,ho,hx,g ∘ l,hg.comp_contDiffOn hl,he.mono fun y hy => congrArg g hy⟩

theorem capChart_match (φ : ℝ → ℝ) (R : V d ≃ₗᵢ[ℝ] V d) (z : dome φ d) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (capChart φ R) z := by
  let F := fun z : V d × ℝ => (R z.1,(z.2-‖z.1‖^2+1/2)/2)
  let G := fun p : V d × ℝ => (R.symm p.1,axis p)
  have hn : ContDiff ℝ ∞ (fun p : V d × ℝ => ‖p.1‖^2) := contDiff_fst.norm_sq ℝ
  have hf : ContDiff ℝ ∞ F :=
    (R.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk
      (((contDiff_snd.sub hn).add contDiff_const).div_const _)
  have hg : ContDiff ℝ ∞ G :=
    (R.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk
      (((contDiff_const.mul contDiff_snd).add hn).sub contDiff_const)
  intro n s f x _
  constructor
  · intro h
    exact smooth_post h hf
  · intro h
    obtain ⟨V,ho,hx,l,hl,he⟩ := smooth_post h hg
    refine ⟨V,ho,hx,l,hl,?_⟩
    filter_upwards [he] with y hy
    exact hy.trans (congrArg Subtype.val ((capChart φ R).symm_apply_apply (f y)))

/-- A marked topological pushout with a common smooth ambient chart for both rims. -/
structure Assembly (c : Collared C) (Z : Step C.outgoing D.outgoing z)
    (a : Framing N 1 d) (φ : ℝ → ℝ) (e r : ℝ) (i : Sphere 1) where
  hr : 0 < r
  shape : Shape φ e (r^2)
  δ : ℝ
  pos : 0 < δ
  rad : 20*δ < r^2
  gap : r^2+20*δ < 1/4-e
  deep : 20*δ < c.right.width
  small : r^2+δ < 1
  ψ : ℝ → ℝ
  smooth : Smoothing ψ δ
  M : Model φ ψ (r^2) δ c.right.width d
  f : Disk d → L.X
  rootEmb : IsEmbedding f
  rootPlots : ∀ x, matchesAt (ambient Subtype.val) (charts L.smooth) f x
  j : dome φ d → D.W.X
  capEmb : IsEmbedding j
  capRange : range j = range Z.glue.block
  capPlots : ∀ x, matchesAt (ambient Subtype.val) (charts D.W.smooth) j x
  P : Placement c f M
  B : Pushout D.W C.W (D.outgoing.map ∘ a.a)
  old : ∀ x, B.old (Z.glue.old x) = P.old x
  cap : ∀ y, B.old (j y) = Placement.added c f M shape small (Placement.fromCap _ y)
  block : ∀ t, B.block t = Placement.added c f M shape small (Placement.fromTube φ i hr t)

set_option maxHeartbeats 800000 in
theorem assemble :
  ∀ {d : ℕ}, 0 < d → ∀ {A L M : Closed.{u} d} {C : Cobordism A L}
    (c : Collared C) {D : Cobordism A M} {z : Framing L 0 (d+1)}
    (Z : Step C.outgoing D.outgoing z),
    Z.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ {e u : ℝ} {φ : ℝ → ℝ},
    let H : ℝ := 1/2
    let b : ℝ := 1/4
    let K := {p : V d × ℝ // φ ((p.2-b)-(H-p.2-‖p.1‖^2)) -
      ((p.2-b)+(H-p.2-‖p.1‖^2)) ≤ 0}
    0 < e → b + 2*e < u → u + 2*e < H → ContDiff ℝ ∞ φ →
    (∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|)) →
    ∀ (J : K → D.W.X), IsEmbedding J → range J = range Z.glue.block →
    (∀ x, matchesAt (ambient Subtype.val) (charts D.W.smooth) J x) →
    ∀ (a : Framing M 1 d) (i : Sphere 1) (R : V d ≃ₗᵢ[ℝ] V d) (r : ℝ),
    0 < r → r ≤ 1 → r^2 < H-b-e →
    (∀ x : Disk d, ∃ p : K, p.val = (r • R x.val,b) ∧ D.outgoing.map (a.a (i,x)) = J p) →
    (∀ j : Sphere 1, j ≠ i → ∃ f : Disk d → L.X, IsEmbedding f ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts L.smooth) f x) ∧
      ∀ x : Disk d, ∃ y : Disk d, y.val = r • x.val ∧
        D.outgoing.map (a.a (j,x)) = Z.glue.old (C.outgoing.map (f y))) →
    ∃ T : Assembly c Z a φ e r i,
      T.B.old ∘ D.incoming.map = C.incoming.map ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        T.B.old (Z.glue.old (c.left.j (x,s))) = c.left.j (x,s) := by
  intro d hd A L N C c D z Z hZ e u φ H b K he hu hu' hs hb J hj heq hplots a i R r hr _ hgap cap root
  dsimp only [H,b] at hu hu' hgap
  have h : Shape φ e (r^2) := ⟨he,by positivity,by linarith,hs,hb⟩
  have hsmall : e < 1/16 := by linarith
  let δ := min (min (r^2) (1/4-e-r^2)) c.right.width / 40
  have hp : 0 < δ := div_pos (lt_min (lt_min h.rad (by linarith)) c.right.pos) (by norm_num)
  have hδ : 20*δ < min (min (r^2) (1/4-e-r^2)) c.right.width := by
    unfold δ at *
    linarith
  obtain ⟨hh,hw⟩ := lt_min_iff.mp hδ
  obtain ⟨ha,hg⟩ := lt_min_iff.mp hh
  have h1 : r^2+δ < 1 := by linarith
  obtain ⟨ψ,hψ⟩ := smoothing_exists hp
  obtain ⟨M⟩ := h.model (d := d) hsmall hψ hp (by linarith) (by linarith)
    (show 4*δ < c.right.width by linarith)
  obtain ⟨f,hf,hfs,root'⟩ := root (opposite i) (opposite_ne i)
  obtain ⟨P⟩ := M.place hd c hf h h1
  let j := J ∘ capChart φ R
  have hj' : IsEmbedding j := hj.comp (capChart φ R).isEmbedding
  have he' : range j = range Z.glue.block := by
    unfold j
    rw [Set.range_comp,(capChart φ R).surjective.range_eq,image_univ,heq]
  have hm (x : dome φ d) : matchesAt (ambient Subtype.val) (charts D.W.smooth) j x := by
    intro n s g y hy
    exact (capChart_match φ R x n s g y hy).trans
      (hplots _ n s (capChart φ R ∘ g) y (congrArg (capChart φ R) hy))
  have top (x : Disk d) : ∃ p : dome φ d, p.val = (r • x.val,‖r • x.val‖^2) ∧
      D.outgoing.map (a.a (i,x)) = j p := by
    have hx := Block.scale hr x
    let p : dome φ d := ⟨(r • x.val,‖r • x.val‖^2), (h.low (hx.trans h.gap.le)).ge⟩
    obtain ⟨q,hq,eq⟩ := cap x
    refine ⟨p,rfl,eq.trans (congrArg J (Subtype.ext ?_))⟩
    rw [capChart_flat φ R p rfl]
    exact hq.trans (Prod.ext (map_smul R r x.val).symm rfl)
  obtain ⟨B,ho,hc,hb'⟩ := P.pushout Z j hj' he' h h1 a i hr top root'
  let T : Assembly c Z a φ e r i :=
    ⟨hr,h,δ,hp,ha,by linarith,hw,h1,ψ,hψ,M,f,hf,hfs,j,hj',he',hm,P,B,ho,hc,hb'⟩
  obtain ⟨ε,hε,hi⟩ := P.initial
  refine ⟨T,?_,ε,hε,fun x s hxs => (ho _).trans (hi x s hxs)⟩
  rw [← hZ]
  exact funext fun x => (ho _).trans (P.incoming x)

universe v
variable {r : ℝ}

section Plots
open SmoothManifolds
variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma amb_pair {f : s → E} {g : s → F} :
    ambient id s (fun y => (f y,g y)) x ↔ ambient id s f x ∧ ambient id s g x := by
  constructor
  · intro h
    exact ⟨smooth_post h contDiff_fst,smooth_post h contDiff_snd⟩
  rintro ⟨⟨U,hu,hx,l,hl,he⟩,⟨V,hv,hy,m,hm,he'⟩⟩
  refine ⟨U ∩ V,hu.inter hv,⟨hx,hy⟩,fun y => (l y,m y),
    (hl.mono inter_subset_left).prodMk (hm.mono inter_subset_right),?_⟩
  filter_upwards [he,he'] with y h k
  exact Prod.ext h k

lemma amb_eq {f g : s → E} (h : f =ᶠ[𝓝 x] g) :
    ambient id s f x ↔ ambient id s g x := by
  constructor <;> rintro ⟨U,ho,hx,l,hl,he⟩
  · exact ⟨U,ho,hx,l,hl,he.trans h⟩
  · exact ⟨U,ho,hx,l,hl,he.trans h.symm⟩

lemma amb_cont {f : s → E} (h : ambient id s f x) : ContinuousAt f x := by
  obtain ⟨U,ho,hx,l,hl,he⟩ := h
  exact ((hl.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuous_subtype_val.continuousAt).congr he

lemma amb_inverse {f : s → E} {G : E → F} {I : F → E} (hg : ContDiff ℝ ∞ G)
    (hi : ContDiff ℝ ∞ I) (hl : ∀ y, I (G (f y)) = f y) :
    ambient id s f x ↔ ambient id s (G ∘ f) x := by
  refine ⟨fun h => smooth_post h hg,fun h => ?_⟩
  have hh := smooth_post h hi
  exact (amb_eq (f := I ∘ G ∘ f) (g := f) (Eventually.of_forall hl)).mp hh

lemma charts_eq {Y : Body.{u} d} {f g : s → Y.X} (h : f =ᶠ[𝓝 x] g) :
    charts Y.smooth s f x ↔ charts Y.smooth s g x := by
  have aux {f g : s → Y.X} (e : f =ᶠ[𝓝 x] g) (hf : charts Y.smooth s f x) :
      charts Y.smooth s g x := by
    refine ⟨hf.1.congr e,fun c hc hg => ?_⟩
    have he : (fun y => (c (f y)).val) =ᶠ[𝓝 x] (fun y => (c (g y)).val) :=
      e.mono fun y hy => congrArg (fun b => (c b).val) hy
    exact (amb_eq he).mp (hf.2 c hc (e.eq_of_nhds.symm ▸ hg))
  exact ⟨aux h,aux h.symm⟩

lemma inChart {m : ℕ} {X : Type v} [TopologicalSpace X] {W : Body.{u} d}
    {Y : Body.{u} m} {p : Plots X} {j : X → W.X} {G : W.X → Y.X}
    (hj : openProduct p (charts W.smooth) j) (hg : IsEmbedding G) (u : X)
    (test : matchesAt p (charts Y.smooth) (G ∘ j) u) :
    matchesAt (charts W.smooth) (charts Y.smooth) G (j u) := by
  classical
  intro k t f y he
  have aux (hc : ContinuousAt f y) :
      charts W.smooth t f y ↔ charts Y.smooth t (G ∘ f) y := by
    let : Nonempty X := ⟨u⟩
    let g := Function.invFun j ∘ f
    have eq : j ∘ g =ᶠ[𝓝 y] f := by
      filter_upwards [hc.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
        (show f y ∈ range j from ⟨u,he.symm⟩))] with a ha
      exact Function.invFun_eq ha
    have hy : g y = u := hj.1.injective (eq.eq_of_nhds.trans he)
    apply (charts_eq (Y := W) eq).symm.trans
    apply (hj.2 _ _ t g y hy).symm.trans
    apply (test _ t g y hy).trans
    exact charts_eq (Y := Y) (eq.mono fun a ha => congrArg G ha)
  exact ⟨fun h => (aux h.1).mp h,fun h => (aux (hg.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
end Plots

variable {A L N : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A N}
  {c : Collared C} {z : Framing L 0 (d+1)} {Z : Step C.outgoing D.outgoing z}
  {b : Framing N 1 d} {i : Sphere 1}

namespace Assembly
variable (T : Assembly c Z b φ e r i)

lemma baseProduct : openProduct (ambient Subtype.val) (charts C.W.smooth) (baseChart c T.f) := by
  refine ⟨T.P.base,?_⟩
  intro u n s g x _
  let l := fun y => (⟨(g y).val.1,(g y).property.1.le⟩ : Disk d)
  let t := fun y => (⟨-(g y).val.2,neg_nonneg.mpr (g y).property.2.2,
    neg_lt.mp (g y).property.2.1⟩ : Ico (0:ℝ) c.right.width)
  have hm := c.right.product.2 _ n s (fun y => (T.f (l y),t y)) x rfl
  apply Iff.trans _ hm
  apply Iff.trans (amb_pair (f := fun y => (g y).val.1) (g := fun y => (g y).val.2))
  exact and_congr (T.rootPlots _ n s l x rfl)
    (amb_inverse (G := fun a : ℝ => -a) (I := fun a => -a)
      contDiff_id.neg contDiff_id.neg (fun _ => neg_neg _))

def clearOfRims (a δ : ℝ) (z : V d × ℝ) :=
  ∀ t : Bool, rimPoint t a z.2 (‖z.1‖^2) ∉ square (4*δ)

lemma unchanged {z : V d × ℝ} (hz : clearOfRims (r^2) T.δ z) :
    ∀ᶠ y in 𝓝 z, y ∈ unrounded φ (r^2) d → T.M.compress y = T.M.chart.symm y := by
  let v := fun y : V d × ℝ => r^2 - ‖y.1‖^2
  let u := fun t (y : V d × ℝ) => pole t y.2 - ‖y.1‖^2
  have cv : Continuous v := by unfold v; fun_prop
  have cu (t : Bool) : Continuous (u t) := by cases t <;> simp [u,pole] <;> fun_prop
  have ev (t : Bool) : ∀ᶠ y in 𝓝 z, 2*T.δ < |u t y| ∨ 2*T.δ < |v y| := by
    have hu : 2*T.δ < |u t z| ∨ 2*T.δ < |v z| := by
      by_contra! hn
      exact hz t ⟨hn.1.trans_lt (by linarith [T.pos]),hn.2.trans_lt (by linarith [T.pos])⟩
    exact ((isOpen_lt continuous_const (cu t).abs).union
      (isOpen_lt continuous_const cv.abs)).mem_nhds hu
  filter_upwards [ev true,ev false] with y h₁ h₂ hy
  rw [T.M.eq]
  apply congrArg T.M.chart.symm
  by_contra hm
  obtain ⟨hq,he⟩ := T.shape.moved T.smooth T.pos (by linarith [T.pos,T.rad]) (by linarith [T.pos,T.gap]) hy hm
  have hv : ¬ 2*T.δ < |v y| := not_lt.mpr (hq.le.trans (by linarith [T.pos]))
  have gt := h₁.resolve_right hv
  have gl := h₂.resolve_right hv
  simp only [u,pole,ite_true,Bool.false_eq_true,ite_false] at gt gl
  obtain ⟨l,k⟩ := abs_lt.mp hq
  rcases he with h|h
  · exact gt.not_ge (abs_le.mpr ⟨by linarith [(abs_lt.mp h).2],by linarith [(abs_lt.mp h).1]⟩)
  exact gl.not_ge (abs_le.mpr ⟨by linarith [(abs_lt.mp h).2],by linarith [(abs_lt.mp h).1]⟩)

lemma test {X : Type} [TopologicalSpace X] {l : X → V d × ℝ}
    (hl : ∀ x, l x ∈ unrounded φ (r^2) d)
    (hl' : ∀ x, T.M.compress (l x) ∈ window c.right.width d)
    (G : X → C.W.X) (he : ∀ x, G x = baseChart c T.f ⟨_,hl' x⟩)
    (x : X) (hx : clearOfRims (r^2) T.δ (l x)) :
    matchesAt (ambient l) (charts C.W.smooth) G x := by
  intro n s f y hy
  let g := fun y => (⟨_,hl' (f y)⟩ : window c.right.width d)
  rw [show G ∘ f = baseChart c T.f ∘ g from funext fun z => he (f z)]
  apply Iff.trans _ (T.baseProduct.2 _ n s g y rfl)
  have aux (hc : ContinuousAt (l ∘ f) y) :
      ambient l s f y ↔ ambient Subtype.val s g y := by
    have eq : (T.M.chart.symm ∘ l ∘ f) =ᶠ[𝓝 y] (Subtype.val ∘ g) := by
      have h := T.unchanged hx
      rw [← hy] at h
      exact (hc.eventually h).mono fun z hz => (hz (hl (f z))).symm
    exact (amb_inverse (f := l ∘ f) T.M.inverse T.M.smooth
      (fun _ => T.M.chart.apply_symm_apply _)).trans (amb_eq eq)
  constructor
  · intro h
    exact (aux (amb_cont (f := l ∘ f) h)).mp h
  · intro h
    have hc := amb_cont (f := Subtype.val ∘ g) h
    exact (aux (T.M.compress.isInducing.continuousAt_iff.mpr hc)).mpr h

include T in
lemma rootProduct : openProduct (charts C.W.smooth) (charts D.W.smooth) Z.glue.old := by
  have := D.W.smooth.topologicalManifold.hausdorff
  obtain ⟨hc,dis,cov⟩ := zeroSplit Z T.j T.capEmb T.capRange
  have he : range Z.glue.old = (range T.j)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨z,hz⟩
      exact dis x z hz.symm
    · exact fun h => (cov y).resolve_right h
  refine ⟨⟨Z.glue.oldEmb,he.symm ▸ (isCompact_range T.capEmb.continuous).isClosed.isOpen_compl⟩,?_⟩
  intro x
  have empty (v : Sphere 0) : False := by
    have h := v.property
    rw [Subsingleton.elim v.val 0,norm_zero] at h
    exact zero_ne_one h
  exact Z.glue.original x (by rintro ⟨p,_,_⟩; exact empty p.1.1)
    (by rintro ⟨p,_⟩; exact empty p.1)

lemma domeProduct : openProduct (ambient Subtype.val) (charts D.W.smooth) T.j := by
  have := D.W.smooth.topologicalManifold.hausdorff
  have := C.compact
  obtain ⟨_,dis,cov⟩ := zeroSplit Z T.j T.capEmb T.capRange
  have he : range T.j = (range Z.glue.old)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨z,hz⟩
      exact dis z x hz
    · exact fun h => (cov y).resolve_left h
  refine ⟨⟨T.capEmb,?_⟩,T.capPlots⟩
  rw [he]
  exact (isCompact_range Z.glue.oldEmb.continuous).isClosed.isOpen_compl

lemma cap_original (x : dome φ d) (hx : clearOfRims (r^2) T.δ x.val) :
    matchesAt (charts D.W.smooth) (charts C.W.smooth) T.B.old (T.j x) := by
  apply inChart (W := D.W) (Y := C.W) T.domeProduct T.B.oldEmb
  let l := Placement.fromCap (d := d) (φ := φ) (r^2)
  exact T.test (l := Subtype.val) (fun z => (T.shape.inside _).mpr (Or.inr (l z).property))
    (fun z => (Placement.addCoord (c := c) T.M T.shape T.small (l z)).property)
    _ T.cap x hx

lemma root_original (x : C.W.X)
    (hx : ∀ u, baseChart c T.f u = x →
      clearOfRims (r^2) T.δ (meridian T.M.k u.val.1 u.val.2)) :
    matchesAt (charts D.W.smooth) (charts C.W.smooth) T.B.old (Z.glue.old x) := by
  apply inChart (W := D.W) (Y := C.W) T.rootProduct T.B.oldEmb
  rw [show T.B.old ∘ Z.glue.old = T.P.old from funext T.old]
  by_cases h : x ∈ range (baseChart c T.f)
  · obtain ⟨u,rfl⟩ := h
    apply inChart (W := C.W) (Y := C.W) T.baseProduct T.P.emb
    let l := fun z : window c.right.width d => meridian T.M.k z.val.1 z.val.2
    have hl (z : window c.right.width d) : l z ∈ unrounded φ (r^2) d :=
      (T.shape.inside _).mpr (Or.inl ((T.M.inlet _).mpr ⟨_,_,z.property.2.2,rfl⟩))
    have ht := T.test (l := l) hl (fun z => T.M.old_mem c.right.pos T.small T.shape _ _ z.property)
      (T.P.old ∘ baseChart c T.f) (fun z => T.P.local_eq z _ rfl) u (hx u rfl)
    obtain ⟨I,hi,hg,hg',_⟩ := coordinates (d := d) T.M.pos
    intro n s f y hy
    exact (amb_inverse (f := Subtype.val ∘ f) hg hi (fun _ => hg' _)).trans (ht n s f y hy)
  · intro n s f y hy
    have aux (hc : ContinuousAt f y) : charts C.W.smooth s f y ↔ charts C.W.smooth s (T.P.old ∘ f) y := by
      have ev := T.P.off x h
      rw [← hy] at ev
      exact (charts_eq (Y := C.W) (ev.comp_tendsto hc)).symm
    exact ⟨fun h => (aux h.1).mp h,fun h => (aux (T.P.emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

include T in
lemma blockMatch (p : Handle 1 d) :
    matchesAt (handlePlots 1 d) (ambient id) (Block.tubeMap i r) p := by
  let f := fun z : V d × ℝ => (((z.2+1/2)/(‖z.1‖^2+1/2)) • i.val,r⁻¹ • z.1)
  let g := fun z : V 1 × V d =>
    (r • z.2,(‖r • z.2‖^2+1/2)*Block.sign i z.1-1/2)
  have hf : ContDiff ℝ ∞ f := by
    have hn : ContDiff ℝ ∞ (fun p : V d × ℝ => ‖p.1‖^2) := contDiff_fst.norm_sq ℝ
    unfold f
    fun_prop (disch := intro; positivity)
  have hg : ContDiff ℝ ∞ g := by
    have hq : ContDiff ℝ ∞ (fun z : V 1 × V d => r • z.2) := by fun_prop
    have hn := hq.norm_sq ℝ
    have he : ContDiff ℝ ∞ (fun x : V 1 => x 0) :=
      (EuclideanSpace.proj 0 : V 1 →L[ℝ] ℝ).contDiff
    unfold g Block.sign
    exact hq.prodMk ((((hn.add contDiff_const).mul (contDiff_const.mul
      (he.comp contDiff_fst))).sub contDiff_const))
  have he (p : Handle 1 d) : f (Block.tubeMap i r p) = (p.1.val,p.2.val) := by
    simp only [f,Block.tubeMap,sub_add_cancel,
      mul_div_cancel_left₀ _ (by positivity : ‖r • p.2.val‖^2+1/2 ≠ 0),inv_smul_smul₀ T.hr.ne']
    refine Prod.ext ?_ rfl
    apply PiLp.ext
    intro j
    rw [Subsingleton.elim j 0]
    change i.val 0 * p.1.val 0 * i.val 0 = p.1.val 0
    rw [mul_right_comm,show i.val 0*i.val 0=1 from Block.unit i,one_mul]
  intro n s u y hy
  exact (amb_inverse (f := fun z => ((u z).1.val,(u z).2.val)) hg hf
    (fun z => he (u z)))

lemma block_added (p : Handle 1 d)
    (hp : clearOfRims (r^2) T.δ (Block.tubeMap i r p)) :
    matchesAt (handlePlots 1 d) (charts C.W.smooth) T.B.block p := by
  let l := Placement.fromTube (d := d) φ i T.hr
  have ht := T.test (l := Block.tubeMap i r) (fun z => (T.shape.inside _).mpr (Or.inr (l z).property))
    (fun z => (Placement.addCoord (c := c) T.M T.shape T.small (l z)).property)
    _ T.block p hp
  intro n s u y hy
  exact (T.blockMatch p n s u y hy).trans (ht n s u y hy)

/-- Containment sufficient for the two smoothness tests away from a rounding. -/
structure CoversRims (R : Rounding T.B) : Prop where
  inlet : ∀ u : window c.right.width d, ¬clearOfRims (r^2) T.δ (meridian T.M.k u.val.1 u.val.2) →
    T.P.old (baseChart c T.f u) ∈ R.zone
  cap : ∀ p : dome φ d, ¬clearOfRims (r^2) T.δ p.val → T.B.old (T.j p) ∈ R.zone
  block : ∀ p, ¬clearOfRims (r^2) T.δ (Block.tubeMap i r p) → T.B.block p ∈ R.zone

lemma original {R : Rounding T.B} (H : T.CoversRims R)
    (x : D.W.X) (hx : T.B.old x ∉ R.zone) :
    matchesAt (charts D.W.smooth) (charts C.W.smooth) T.B.old x := by
  rcases (zeroSplit Z T.j T.capEmb T.capRange).2.2 x with ⟨x,rfl⟩|⟨x,rfl⟩
  · apply T.root_original
    rintro u rfl
    rw [T.old] at hx
    exact Classical.byContradiction fun h => hx (H.inlet u h)
  · exact T.cap_original x (Classical.byContradiction fun h => hx (H.cap x h))

lemma added {R : Rounding T.B} (H : T.CoversRims R)
    (p : Handle 1 d) (hp : T.B.block p ∉ R.zone) :
    matchesAt (handlePlots 1 d) (charts C.W.smooth) T.B.block p :=
  T.block_added p (Classical.byContradiction fun h => hp (H.block p h))

/-- The meridian coordinates of a point of the rim chart. -/
def polar (a : ℝ) (t : Bool) (v : Sphere d) (p : Plane) : V d × ℝ :=
  (Real.sqrt (a-p.2) • v.val,pole t (a+(p.1-p.2)))

lemma polar_norm {a : ℝ} (t : Bool) (v : Sphere d) {p : Plane} (hp : p.2 < a) :
    ‖(polar a t v p).1‖^2 = a-p.2 := by
  simp only [polar,norm_smul,Real.norm_eq_abs,v.property,mul_one,sq_abs,Real.sq_sqrt (sub_nonneg.mpr hp.le)]

lemma polar_read {a : ℝ} (t : Bool) (v : Sphere d) {p : Plane} (hp : p.2 < a) :
    rimPoint t a (polar a t v p).2 (‖(polar a t v p).1‖^2) = p := by
  rw [polar_norm t v hp]
  cases t <;> apply Prod.ext <;> simp [rimPoint,polar,pole]

lemma polar_exists {a : ℝ} (t : Bool) (z : V d × ℝ) (hz : 0 < ‖z.1‖^2) :
    ∃ v : Sphere d, polar a t v (rimPoint t a z.2 (‖z.1‖^2)) = z := by
  have hn : ‖z.1‖ ≠ 0 := by intro he; rw [he] at hz; norm_num at hz
  let v : Sphere d := ⟨‖z.1‖⁻¹ • z.1,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))),inv_mul_cancel₀ hn]⟩
  refine ⟨v,Prod.ext ?_ ?_⟩
  · simp only [v,polar,rimPoint,sub_sub_cancel,Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ hn]
  · cases t <;> simp [polar,rimPoint,pole]

lemma pole_bounds (t : Bool) {p : Plane} (hp : p ∈ square (8*T.δ)) (v : Sphere d) :
    let y := (polar (r^2) t v p).2
    0 ≤ pole t y ∧ pole t y ≤ 1/4-e := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hp.1
  obtain ⟨hv,hw⟩ := abs_lt.mp hp.2
  cases t <;> simp only [polar,pole,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith [T.rad,T.gap,T.pos]

lemma radial_polar {t : Bool} (v : Sphere d) {p p' : Plane}
    (hp : p ∈ square (8*T.δ)) (_hp' : p' ∈ square (8*T.δ))
    (hw : p'.1-p'.2 = p.1-p.2)
    (hs : p'.1+p'.2 = slide (-|p.1-p.2|+2*T.δ) (-|p.1-p.2|)
      (rimGraph T.ψ (p.1-p.2)) (p.1+p.2)) :
    change φ T.ψ (r^2) T.δ (polar (r^2) t v p) = polar (r^2) t v p' := by
  let z := polar (r^2) t v p
  have hp0 : p.2 < r^2 := by linarith [T.rad,T.pos,(abs_lt.mp hp.2).2]
  have he : rimPoint t (r^2) z.2 (‖z.1‖^2) = p := polar_read t v hp0
  obtain ⟨hl,hu⟩ := T.pole_bounds t hp v
  have hr := T.shape.rim_agree T.smooth T.pos (by linarith [T.pos,T.rad])
    (by linarith [T.pos,T.gap]) t hl hu (‖z.1‖^2) p' (by rw [he]; exact hw)
    (by dsimp only; rw [he]; exact hs)
  obtain ⟨S,eq,hn,_⟩ := T.shape.roundingMap (d := d) T.smooth T.pos
    (by linarith [T.pos,T.rad]) (by linarith [T.pos,T.gap])
  have hnorm : ‖(change φ T.ψ (r^2) T.δ z).1‖^2 = r^2-p'.2 := by
    change ‖(radialMap _ _ z).1‖^2 = _
    rw [← eq,hn]
    exact (sub_sub_cancel (r^2) _).symm.trans
      (congrArg (fun x : Plane => r^2-x.2) hr.symm)
  let m := Real.sqrt (max (r^2-T.δ) (adjust φ T.ψ (r^2) T.δ z.2 (‖z.1‖^2))) /
    Real.sqrt (max (r^2-T.δ) (‖z.1‖^2))
  have hm : 0 ≤ m := by unfold m; positivity
  have hq : m * Real.sqrt (r^2-p.2) = Real.sqrt (r^2-p'.2) := by
    rw [← hnorm,Real.sqrt_sq (norm_nonneg _)]
    change _ = ‖m • Real.sqrt (r^2-p.2) • v.val‖
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,
      abs_of_nonneg (Real.sqrt_nonneg _),v.property,mul_one]
  refine Prod.ext ?_ ?_
  · change m • Real.sqrt (r^2-p.2) • v.val = Real.sqrt (r^2-p'.2) • v.val
    rw [smul_smul,hq]
  · change pole t (r^2+(p.1-p.2)) = pole t (r^2+(p'.1-p'.2))
    rw [hw]

lemma polar_level (t : Bool) (v : Sphere d) {p : Plane} (hp : p ∈ square (8*T.δ)) :
    let z := polar (r^2) t v p
    (‖z.1‖^2 ≤ full φ T.ψ (r^2) z.2 ↔ rimGraph T.ψ (p.1-p.2) ≤ p.1+p.2) ∧
    (‖z.1‖^2 = full φ T.ψ (r^2) z.2 ↔ rimGraph T.ψ (p.1-p.2) = p.1+p.2) := by
  intro z
  have hp0 : p.2 < r^2 := by linarith [T.rad,T.pos,(abs_lt.mp hp.2).2]
  obtain ⟨hl,hu⟩ := T.pole_bounds t hp v
  have he : rimPoint t (r^2) z.2 (‖z.1‖^2) = p := polar_read t v hp0
  have hy : pole t z.2-(r^2) = p.1-p.2 := by
    rw [← he]
    simp [rimPoint]
  have hh := (T.shape.nearPole T.smooth T.pos (by linarith [T.pos,T.rad])
    (by linarith [T.pos,T.gap]) t hl hu).2
  change pole t z.2+r^2-2*full φ T.ψ (r^2) z.2 = rimGraph T.ψ (pole t z.2-r^2) at hh
  rw [hy] at hh
  have e₁ : pole t z.2-‖z.1‖^2 = p.1 := congrArg Prod.fst he
  have e₂ : r^2-‖z.1‖^2 = p.2 := congrArg Prod.snd he
  constructor <;> constructor <;> intro <;> linarith

abbrev roundedPlane := rounded (rimGraph T.ψ) (8*T.δ)

lemma chart_window (t : Bool) (v : Sphere d) (p : T.roundedPlane) :
    T.M.chart.symm (polar (r^2) t v p.val) ∈ window c.right.width d := by
  let z := polar (r^2) t v p.val
  let l := T.M.chart.symm z
  have eq : T.M.chart l = z := T.M.chart.apply_symm_apply _
  have hp := p.property.1
  have hm := (T.M.shape l).1
  rw [eq] at hm
  have ht : l.2 ≤ 0 := hm.mp ((T.polar_level t v hp).1.mpr p.property.2)
  by_contra hn
  change l ∉ window c.right.width d at hn
  have hf : l.2 ≤ -c.right.width/2 ∨ r^2+T.δ ≤ ‖l.1‖^2 := by
    by_cases hv : ‖l.1‖ < 1
    · have ha : ¬ -c.right.width < l.2 := fun ha => hn ⟨hv,ha,ht⟩
      left; linarith [c.right.pos]
    right; nlinarith [T.small]
  have he : meridian T.M.k l.1 l.2 = z := (T.M.fixed _ _ hf).symm.trans eq
  have hy : l.2-1-‖l.1‖^2 = z.2 := congrArg Prod.snd he
  have hq : ‖z.1‖^2 ≤ ‖l.1‖^2 := by
    rw [← he]
    change ‖Real.exp (T.M.k*l.2/2) • l.1‖^2 ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos T.M.pos.le ht) (by norm_num)))) _
  have hp0 : p.val.2 < r^2 := by linarith [T.rad,T.pos,(abs_lt.mp hp.2).2]
  have hv : pole t z.2 - ‖z.1‖^2 = p.val.1 := congrArg Prod.fst (polar_read t v hp0)
  have hn' : ‖z.1‖^2 = r^2-p.val.2 := polar_norm t v hp0
  have h₁ := (abs_lt.mp hp.1).2
  have h₂ := (abs_lt.mp hp.2).1
  have h₃ := (abs_lt.mp hp.1).1
  cases t
  · change -1-z.2-‖z.1‖^2 = _ at hv
    apply hn
    exact ⟨by nlinarith [T.gap,T.shape.pos,T.pos,norm_nonneg l.1],by linarith [T.deep,T.pos],ht⟩
  · change z.2-‖z.1‖^2 = _ at hv
    linarith [T.rad,T.gap,T.shape.pos,sq_nonneg ‖l.1‖,sq_nonneg ‖z.1‖]

def tag (i j : Sphere 1) : Bool := by
  classical
  exact decide (j = i)

def point (p : Rim 1 d × T.roundedPlane) : V d × ℝ :=
  polar (r^2) (tag i p.1.1) p.1.2 p.2.val

def chartCoord (p : Rim 1 d × T.roundedPlane) : window c.right.width d :=
  ⟨T.M.chart.symm (T.point p),T.chart_window _ _ _⟩

def chart (p : Rim 1 d × T.roundedPlane) := baseChart c T.f (T.chartCoord p)

structure Seam where
  map : angle (8*T.δ) ≃ₜ T.roundedPlane
  fixed : ∀ x, x.val ∉ square (4*T.δ) → (map x).val = x.val
  diff : ∀ x, (map x).val.1 - (map x).val.2 = x.val.1 - x.val.2
  edge : ∀ x, x.val.1+x.val.2 = -|x.val.1-x.val.2| ↔
    (map x).val.1+(map x).val.2 = rimGraph T.ψ (x.val.1-x.val.2)
  radial : ∀ (t : Bool) (v : Sphere d) (x : angle (8*T.δ)),
    change φ T.ψ (r^2) T.δ (polar (r^2) t v x.val) = polar (r^2) t v (map x).val

lemma seam : Nonempty T.Seam := by
  obtain ⟨H,h⟩ := seamChange T.smooth T.pos (show 4*T.δ < 8*T.δ by linarith [T.pos])
  exact ⟨H,fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2.2,
    fun t v x => T.radial_polar v x.property.1 (H x).property.1 (h x).2.1 (h x).2.2.1⟩

namespace Seam
variable {T : Assembly c Z b φ e r i} (S : T.Seam)

def zone : Set C.W.X :=
  T.chart '' {p | (S.map.symm p.2).val ∈ square (4*T.δ)}

lemma chart_eq (v : Rim 1 d) (p : angle (8*T.δ)) (u : window c.right.width d)
    (he : T.M.compress (polar (r^2) (tag i v.1) v.2 p.val) = u.val) :
    T.chart (v,S.map p) = baseChart c T.f u := by
  apply congrArg (baseChart c T.f)
  apply Subtype.ext
  rw [T.M.eq,S.radial] at he
  exact he

include S in
lemma in_zone {z : V d × ℝ} (hz : z ∈ unrounded φ (r^2) d)
    (u : window c.right.width d) (he : T.M.compress z = u.val)
    (h : ¬clearOfRims (r^2) T.δ z) : baseChart c T.f u ∈ S.zone := by
  obtain ⟨t,ht⟩ := not_forall.mp h
  let p := rimPoint t (r^2) z.2 (‖z.1‖^2)
  have hp : p ∈ square (4*T.δ) := Classical.byContradiction ht
  have hp' : p ∈ square (8*T.δ) :=
    ⟨hp.1.trans (by linarith [T.pos]),hp.2.trans (by linarith [T.pos])⟩
  have he₁ : p.1 = pole t z.2-‖z.1‖^2 := rfl
  have he₂ : p.2 = r^2-‖z.1‖^2 := rfl
  have hpos : 0 < ‖z.1‖^2 := by linarith [(abs_lt.mp hp.2).2,T.pos,T.rad]
  have ang : 0 ≤ p.1 ∨ 0 ≤ p.2 := by
    rcases (T.shape.inside _).mp hz with hy|hy|hy
    · cases t
      · left; change 0 ≤ -1-z.2-‖z.1‖^2; linarith
      · change p.1 = z.2-‖z.1‖^2 at he₁
        linarith [(abs_lt.mp hp.1).1,T.pos,T.rad,T.gap,T.shape.pos]
    · exact Or.inr (sub_nonneg.mpr hy.2.2)
    obtain ⟨hl,_⟩ := T.shape.dome_le hy
    cases t
    · change p.1 = -1-z.2-‖z.1‖^2 at he₁
      linarith [(abs_lt.mp hp.1).1,T.pos,T.rad,T.gap,T.shape.pos]
    · exact Or.inl (sub_nonneg.mpr hl)
  obtain ⟨v,hv⟩ := polar_exists (a := r^2) t z hpos
  obtain ⟨j,hj⟩ : ∃ j : Sphere 1, tag i j = t := by
    cases t
    · exact ⟨opposite i,by simp [tag,opposite_ne]⟩
    · exact ⟨i,by simp [tag]⟩
  let q : angle (8*T.δ) := ⟨p,hp',ang⟩
  refine ⟨((j,v),S.map q),?_,S.chart_eq _ _ u ?_⟩
  · change (S.map.symm (S.map q)).val ∈ square (4*T.δ)
    rw [S.map.symm_apply_apply]
    exact hp
  · change T.M.compress (polar (r^2) (tag i j) v p) = _
    rw [hj]
    exact (congrArg T.M.compress hv).trans he

lemma covers {R : Rounding T.B} (h : S.zone ⊆ R.zone) : T.CoversRims R where
  inlet u hn := by
    let z := meridian T.M.k u.val.1 u.val.2
    let v : window c.right.width d :=
      ⟨T.M.compress z,T.M.old_mem c.right.pos T.small T.shape _ _ u.property⟩
    rw [T.P.local_eq u v rfl]
    exact h (S.in_zone ((T.shape.inside z).mpr
      (Or.inl ((T.M.inlet z).mpr ⟨_,_,u.property.2.2,rfl⟩))) v rfl hn)
  cap p hn := by
    rw [T.cap]
    let q := Placement.fromCap (r^2) p
    exact h (S.in_zone ((T.shape.inside _).mpr (Or.inr q.property))
      (Placement.addCoord (c := c) T.M T.shape T.small q) rfl hn)
  block p hn := by
    rw [T.block]
    let q := Placement.fromTube φ i T.hr p
    exact h (S.in_zone ((T.shape.inside _).mpr (Or.inr q.property))
      (Placement.addCoord (c := c) T.M T.shape T.small q) rfl hn)
end Seam
end Assembly

section
open SmoothManifolds
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : X → E} {B : Y → F}

def SmoothNear (f : E → F) (x : E) :=
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U

lemma SmoothNear.cont {f : E → F} {x : E} (h : SmoothNear f x) : ContinuousAt f x := by
  obtain ⟨U,ho,hx,hf⟩ := h
  exact (hf.contDiffAt (ho.mem_nhds hx)).continuousAt

lemma SmoothNear.post {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s} {l : s → E}
    {f : E → F} (h : SmoothNear f (l x)) (hl : ambient id s l x) :
    ambient id s (f ∘ l) x := by
  obtain ⟨U,ho,hx,hf⟩ := h
  obtain ⟨V,hv,hy,g,hg,he⟩ := hl
  refine ⟨V ∩ g ⁻¹' U,hg.continuousOn.isOpen_inter_preimage hv ho,
    ⟨hy,show g x.val ∈ U from he.eq_of_nhds.symm ▸ hx⟩,f ∘ g,
    hf.comp (hg.mono inter_subset_left) (fun _ hp => hp.2),?_⟩
  exact he.mono fun y hy => congrArg f hy

lemma product_of_coordinates (ha : IsEmbedding A) (hb : IsEmbedding B) {f : X → Y}
    (hi : Function.Injective f)
    (loc : ∀ x, ∃ (g : E → F) (k : F → E),
      SmoothNear g (A x) ∧ SmoothNear k (B (f x)) ∧
      (∀ᶠ z in 𝓝 x, g (A z) = B (f z)) ∧
      (∀ᶠ y in 𝓝 (f x), ∃ z, f z = y ∧ k (B y) = A z)) :
    openProduct (ambient A) (ambient B) f := by
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => hb.isInducing.continuousAt_iff.mpr ?_
    obtain ⟨g,_,hg,_,he,_⟩ := loc x
    exact (hg.cont.comp ha.continuous.continuousAt).congr he
  have left (x : X) (k : F → E)
      (he : ∀ᶠ y in 𝓝 (f x), ∃ z, f z = y ∧ k (B y) = A z) : k (B (f x)) = A x := by
    obtain ⟨z,hz,hk⟩ := he.self_of_nhds
    exact hk.trans (congrArg A (hi hz))
  constructor
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap cf hi
    intro U hu
    obtain ⟨V,hv,rfl⟩ := ha.isInducing.isOpen_iff.mp hu
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,k,_,hk,_,he⟩ := loc x
    have hc := hk.cont.comp hb.continuous.continuousAt
    have hm : k (B (f x)) ∈ V := by rw [left x k he]; exact hx
    filter_upwards [he,hc.preimage_mem_nhds (hv.mem_nhds hm)] with y hy hy'
    obtain ⟨z,hz,hg⟩ := hy
    exact ⟨z,show A z ∈ V from hg ▸ (show k (B y) ∈ V from hy'),hz⟩
  · intro x n s l t ht
    subst x
    obtain ⟨g,k,hg,hk,he,he'⟩ := loc (l t)
    constructor
    · intro h
      have cl : ContinuousAt l t := ha.isInducing.continuousAt_iff.mpr (amb_cont (f := A ∘ l) h)
      exact (amb_eq (f := g ∘ A ∘ l) (g := B ∘ f ∘ l) (cl.eventually he)).mp
        (SmoothNear.post (l := A ∘ l) hg h)
    · intro h
      have cl : ContinuousAt (f ∘ l) t := hb.isInducing.continuousAt_iff.mpr
        (amb_cont (f := B ∘ f ∘ l) h)
      have eq : k ∘ B ∘ f ∘ l =ᶠ[𝓝 t] A ∘ l := by
        filter_upwards [cl.eventually he'] with y hy
        obtain ⟨z,hz,hg⟩ := hy
        exact hg.trans (congrArg A (hi hz))
      exact (amb_eq eq).mp (SmoothNear.post (l := B ∘ f ∘ l) hk h)
end

variable {A L N : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A N}
  {c : Collared C} {z : Framing L 0 (d+1)} {Z : Step C.outgoing D.outgoing z}
  {b : Framing N 1 d} {i : Sphere 1}

namespace Assembly
variable (T : Assembly c Z b φ e r i)

lemma tag_inj (i : Sphere 1) : Function.Injective (tag i) := by
  intro x y he
  by_cases hx : x = i <;> by_cases hy : y = i
  · exact hx.trans hy.symm
  · simp [tag,hx,hy] at he
  · simp [tag,hx,hy] at he
  · exact (eq_opposite hx).trans (eq_opposite hy).symm

lemma single_open (x : Sphere 1) : IsOpen ({x} : Set (Sphere 1)) := by
  have eq : ({x} : Set (Sphere 1)) = ({opposite x} : Set (Sphere 1))ᶜ := by
    ext y
    change y = x ↔ y ≠ opposite x
    exact ⟨fun h => h.symm ▸ (opposite_ne x).symm, fun h =>
      Classical.byContradiction fun hn => h (eq_opposite hn)⟩
  rw [eq]
  exact isClosed_singleton.isOpen_compl

def raw (a : ℝ) (t : Bool) (x : V 1 × V d × Plane) :=
  (Real.sqrt (a-x.2.2.2) • x.2.1,pole t (a+(x.2.2.1-x.2.2.2)))

def readBack (a : ℝ) (i j : Sphere 1) (x : V d × ℝ) :=
  (j.val, (Real.sqrt (‖x.1‖^2))⁻¹ • x.1, rimPoint (tag i j) a x.2 (‖x.1‖^2))

lemma raw_smooth {x : V 1 × V d × Plane} (hx : x.2.2.2 < a) (t : Bool) :
    SmoothNear (raw (d := d) a t) x := by
  let U := {x : V 1 × V d × Plane | x.2.2.2 < a}
  have hs : ContDiffOn ℝ ∞ (fun z : V 1 × V d × Plane => Real.sqrt (a-z.2.2.2)) U :=
    ContDiffOn.sqrt (by fun_prop) (fun z hz => (sub_pos.mpr hz).ne')
  refine ⟨U,isOpen_lt (by fun_prop) continuous_const,hx,?_⟩
  unfold raw
  exact (hs.smul (by fun_prop)).prodMk (by cases t <;> simp [pole] <;> fun_prop)

lemma read_smooth {x : V d × ℝ} (hx : 0 < ‖x.1‖^2) (a : ℝ) (i j : Sphere 1) :
    SmoothNear (readBack (d := d) a i j) x := by
  let U := {x : V d × ℝ | 0 < ‖x.1‖^2}
  have hn : ContDiff ℝ ∞ (fun z : V d × ℝ => ‖z.1‖^2) := contDiff_fst.norm_sq ℝ
  have hs : ContDiffOn ℝ ∞ (fun z : V d × ℝ => Real.sqrt (‖z.1‖^2)) U :=
    hn.contDiffOn.sqrt (fun z hz => (show 0 < ‖z.1‖^2 from hz).ne')
  have hi := hs.inv (fun z hz => (Real.sqrt_pos.mpr (show 0 < ‖z.1‖^2 from hz)).ne')
  refine ⟨U,isOpen_lt continuous_const hn.continuous,hx,?_⟩
  unfold readBack
  refine contDiffOn_const.prodMk ((hi.smul contDiffOn_fst).prodMk ?_)
  unfold rimPoint pole
  split <;> fun_prop

lemma recover (j : Sphere 1) (v : Sphere d) {p : Plane} (hp : p.2 < a) :
    readBack a i j (polar a (tag i j) v p) = (j.val,v.val,p) := by
  unfold readBack
  rw [polar_read _ _ hp,polar_norm _ _ hp]
  simp only [polar,inv_smul_smul₀ (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne']

abbrev rimVal {d : ℕ} {U : Set Plane} (p : Rim 1 d × U) :=
  (p.1.1.val,p.1.2.val,p.2.val)

lemma rimValEmb {U : Set Plane} : IsEmbedding (rimVal (d := d) (U := U)) := by
  let h := Homeomorph.prodAssoc (Sphere 1) (Sphere d) U
  exact (IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.prodMap
    IsEmbedding.subtypeVal)).comp h.isEmbedding

lemma small_v {p : Plane} (hp : p ∈ square (8*T.δ)) : p.2 < r^2 := by
  linarith [(abs_lt.mp hp.2).2,T.pos,T.rad]

lemma read_point (p : Rim 1 d × T.roundedPlane) :
    readBack (r^2) i p.1.1 (T.point p) = rimVal p :=
  recover _ _ (T.small_v p.2.property.1)

lemma chart_inj : Function.Injective T.chartCoord := by
  intro x y he
  have hxy : T.point x = T.point y := T.M.chart.symm.injective
    (congrArg (fun z : window c.right.width d => z.val) he)
  have hl : 0 ≤ pole (tag i x.1.1) (T.point x).2 :=
    (T.pole_bounds _ x.2.property.1 x.1.2).1
  have hr : 0 ≤ pole (tag i y.1.1) (T.point y).2 :=
    (T.pole_bounds _ y.2.property.1 y.1.2).1
  rw [hxy] at hl
  have hj : x.1.1 = y.1.1 := by
    apply tag_inj i
    generalize tag i x.1.1 = t at *
    generalize tag i y.1.1 = u at *
    cases t <;> cases u <;> simp [pole] at * <;> linarith
  apply rimValEmb.injective
  rw [← T.read_point x,← T.read_point y,hj,hxy]

lemma chart_product : openProduct (seamPlots 1 d T.roundedPlane) (charts C.W.smooth) T.chart := by
  have h : openProduct (ambient rimVal) (ambient Subtype.val) T.chartCoord := by
    apply product_of_coordinates rimValEmb IsEmbedding.subtypeVal T.chart_inj
    intro x
    let j := x.1.1
    let t := tag i j
    refine ⟨T.M.chart.symm ∘ raw (r^2) t,
      readBack (r^2) i j ∘ T.M.chart,?_,?_,?_,?_⟩
    · obtain ⟨U,ho,hx,hf⟩ := raw_smooth (x := rimVal x) (T.small_v x.2.property.1) t
      exact ⟨U,ho,hx,T.M.inverse.comp_contDiffOn hf⟩
    · have hn : 0 < ‖(T.point x).1‖^2 := by
        unfold point
        rw [polar_norm _ _ (T.small_v x.2.property.1)]
        exact sub_pos.mpr (T.small_v x.2.property.1)
      obtain ⟨U,ho,hx,hf⟩ := read_smooth hn (r^2) i j
      refine ⟨T.M.chart ⁻¹' U,ho.preimage T.M.chart.continuous,?_,
        hf.comp T.M.smooth.contDiffOn (fun _ hy => hy)⟩
      change T.M.chart (T.M.chart.symm (T.point x)) ∈ U
      rwa [T.M.chart.apply_symm_apply]
    · have ho : IsOpen {y : Rim 1 d × T.roundedPlane | y.1.1 = j} :=
        (single_open j).preimage continuous_fst.fst
      filter_upwards [ho.mem_nhds (show x ∈ {y : Rim 1 d × T.roundedPlane | y.1.1 = j} from rfl)]
        with y hy
      change y.1.1 = j at hy
      change T.M.chart.symm (polar (r^2) (tag i j) y.1.2 y.2.val) =
        T.M.chart.symm (polar (r^2) (tag i y.1.1) y.1.2 y.2.val)
      rw [hy]
    · let V := fun y : window c.right.width d => T.M.chart y.val
      let P := fun y => rimPoint t (r^2) (V y).2 (‖(V y).1‖^2)
      have cv : Continuous V := T.M.chart.continuous.comp continuous_subtype_val
      have cp : Continuous P := by unfold P rimPoint pole; split <;> fun_prop
      have hv : V (T.chartCoord x) = T.point x := T.M.chart.apply_symm_apply _
      have hx : P (T.chartCoord x) = x.2.val := by
        unfold P
        rw [hv]
        exact polar_read _ _ (T.small_v x.2.property.1)
      have ho : IsOpen (square (8*T.δ)) :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      filter_upwards [(ho.preimage cp).mem_nhds (show P (T.chartCoord x) ∈ square (8*T.δ)
        by rw [hx]; exact x.2.property.1)] with y hy
      change P y ∈ square (8*T.δ) at hy
      have hn : 0 < ‖(V y).1‖^2 := by
        have hh : r^2-‖(V y).1‖^2 < r^2 := T.small_v hy
        linarith
      obtain ⟨v,hv⟩ := polar_exists (a := r^2) t (V y) hn
      change polar (r^2) t v (P y) = V y at hv
      have hr : P y ∈ T.roundedPlane := by
        refine ⟨hy,(T.polar_level t v hy).1.mp ?_⟩
        rw [hv]
        exact (T.M.shape y.val).1.mpr y.property.2.2
      let q : Rim 1 d × T.roundedPlane := ((j,v),⟨P y,hr⟩)
      have eq : T.point q = V y := hv
      refine ⟨q,Subtype.ext ?_,?_⟩
      · change T.M.chart.symm (T.point q) = y.val
        rw [eq]
        exact T.M.chart.symm_apply_apply _
      · change readBack (r^2) i j (V y) = rimVal q
        rw [← eq]
        exact T.read_point q
  exact ⟨T.baseProduct.1.comp h.1,fun x n s f y hy =>
    (h.2 x n s f y hy).trans (T.baseProduct.2 _ n s (T.chartCoord ∘ f) y rfl)⟩

lemma chart_end (p : Rim 1 d × T.roundedPlane) :
    T.chart p ∈ range C.outgoing.map ↔ rimGraph T.ψ (p.2.val.1-p.2.val.2) = p.2.val.1+p.2.val.2 := by
  let u := T.chartCoord p
  have ht : baseChart c T.f u ∈ range C.outgoing.map ↔ u.val.2 = 0 := by
    let x := T.f ⟨u.val.1,u.property.1.le⟩
    let s : Ico (0:ℝ) c.right.width := ⟨-u.val.2,neg_nonneg.mpr u.property.2.2,
      neg_lt.mp u.property.2.1⟩
    change c.right.j (x,s) ∈ range C.outgoing.map ↔ _
    constructor
    · rintro ⟨y,he⟩
      have hh := c.right.product.1.injective ((c.right.base y).trans he)
      have he' : 0 = -u.val.2 := congrArg (fun t => t.2.val) hh
      linarith
    · intro he
      have hh : s = ⟨0,le_rfl,c.right.pos⟩ := Subtype.ext (by change -u.val.2 = 0; linarith)
      rw [hh,c.right.base]
      exact mem_range_self _
  have hh := (T.M.shape u.val).2
  rw [show T.M.chart u.val = T.point p from T.M.chart.apply_symm_apply _] at hh
  exact ht.trans (hh.symm.trans (T.polar_level _ _ p.2.property.1).2)

lemma side_unique {t u : Bool} {y : ℝ} (ht : 0 ≤ pole t y) (hu : 0 ≤ pole u y) : t = u := by
  cases t <;> cases u <;> simp [pole] at * <;> linarith

def locPoint {U : Set Plane} (i : Sphere 1) (a : ℝ) (p : Rim 1 d × U) :=
  polar a (tag i p.1.1) p.1.2 p.2.val

lemma loc_inj {U : Set Plane} (hu : U ⊆ square (8*T.δ)) :
    Function.Injective (locPoint (U := U) (d := d) i (r^2)) := by
  intro x y he
  have hl : 0 ≤ pole (tag i x.1.1) (locPoint i (r^2) x).2 :=
    (T.pole_bounds _ (hu x.2.property) x.1.2).1
  have hr : 0 ≤ pole (tag i y.1.1) (locPoint i (r^2) y).2 :=
    (T.pole_bounds _ (hu y.2.property) y.1.2).1
  rw [he] at hl
  have hj := tag_inj i (side_unique hl hr)
  have h (p : Rim 1 d × U) :
      readBack (r^2) i p.1.1 (locPoint i (r^2) p) = rimVal p :=
    recover _ _ (T.small_v (hu p.2.property))
  apply rimValEmb.injective
  rw [← h x,← h y,hj,he]

abbrev rightPlane := quadrant (8*T.δ)

lemma tube_iff {v : Sphere d} {t : Bool} {p : Plane} (hp : p ∈ square (8*T.δ)) :
    polar (r^2) t v p ∈ tube (r^2) d ↔ p.1 ≤ 0 ∧ 0 ≤ p.2 := by
  let z := polar (r^2) t v p
  have he : rimPoint t (r^2) z.2 (‖z.1‖^2) = p := polar_read _ _ (T.small_v hp)
  have hl : 0 ≤ pole t z.2 := (T.pole_bounds t hp v).1
  have hu : pole t z.2-‖z.1‖^2 = p.1 := congrArg Prod.fst he
  have hv : r^2-‖z.1‖^2 = p.2 := congrArg Prod.snd he
  change (-1-‖z.1‖^2 ≤ z.2 ∧ z.2 ≤ ‖z.1‖^2 ∧ ‖z.1‖^2 ≤ r^2) ↔ _
  cases t <;> simp only [pole,ite_true,Bool.false_eq_true,ite_false] at hl hu <;>
    constructor
  all_goals first
    | rintro ⟨a,b,c⟩; constructor <;> linarith
    | rintro ⟨a,b⟩; exact ⟨by linarith,by linarith,by linarith⟩

def right (p : Rim 1 d × T.rightPlane) : Handle 1 d :=
  (Block.onto i T.hr (locPoint i (r^2) p) ((T.tube_iff p.2.property.1).mpr p.2.property.2)).choose

lemma right_eq (p : Rim 1 d × T.rightPlane) :
    Block.tubeMap i r (T.right p) = locPoint i (r^2) p :=
  (Block.onto i T.hr (locPoint i (r^2) p) ((T.tube_iff p.2.property.1).mpr p.2.property.2)).choose_spec

lemma right_free (p : Rim 1 d × T.rightPlane) :
    T.right p ∈ freeFace 1 d ↔ p.2.val.2 = 0 := by
  have hv : ‖(Block.tubeMap i r (T.right p)).1‖^2 = r^2-p.2.val.2 := by
    rw [T.right_eq]
    exact polar_norm _ _ (T.small_v p.2.property.1)
  change ‖r • (T.right p).2.val‖^2 = _ at hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos T.hr,mul_pow] at hv
  change ‖(T.right p).2.val‖ = 1 ↔ _
  constructor
  · intro he; rw [he] at hv; linarith
  · intro he
    have h1 : ‖(T.right p).2.val‖^2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 T.hr.ne') (by linarith)
    nlinarith [norm_nonneg (T.right p).2.val]

lemma right_wall (p : Rim 1 d × T.rightPlane) :
    T.right p ∈ range wall ↔ p.2.val.1 = 0 := by
  let z := Block.tubeMap i r (T.right p)
  let t := tag i p.1.1
  have he : z = polar (r^2) t p.1.2 p.2.val := T.right_eq p
  have h : pole t z.2-‖z.1‖^2 = p.2.val.1 := by
    rw [he]
    exact congrArg Prod.fst (polar_read _ _ (T.small_v p.2.property.1))
  have hl : 0 ≤ pole t z.2 := by rw [he]; exact (T.pole_bounds _ p.2.property.1 p.1.2).1
  constructor
  · rintro ⟨⟨j,x⟩,hx⟩
    have hh : z = Block.tubeMap i r (wall (j,x)) := congrArg (Block.tubeMap i r) hx.symm
    by_cases hj : j = i
    · subst j
      rw [Block.top] at hh
      rw [hh] at h hl
      cases ht : t <;> simp [pole,ht] at h hl <;> linarith [sq_nonneg ‖r • x.val‖]
    rw [Block.bottom i hj] at hh
    rw [hh] at h hl
    cases ht : t <;> simp [pole,ht] at h hl <;> linarith [sq_nonneg ‖r • x.val‖]
  · intro hx
    obtain ⟨x,hx'⟩ := Block.unscale T.hr z.1 (Block.tube_mem i T.hr (T.right p)).2.2
    cases ht : t
    · refine ⟨(opposite i,x),(Block.emb i T.hr).injective ?_⟩
      rw [Block.bottom i (opposite_ne i),hx']
      rw [ht] at h
      change -1-z.2-‖z.1‖^2 = _ at h
      exact Prod.ext rfl (show -1-‖z.1‖^2 = z.2 by linarith)
    · refine ⟨(i,x),(Block.emb i T.hr).injective ?_⟩
      rw [Block.top,hx']
      rw [ht] at h
      change z.2-‖z.1‖^2 = _ at h
      exact Prod.ext rfl (show ‖z.1‖^2 = z.2 by linarith)

lemma center (p : Rim 1 d × T.rightPlane) (hp : p.2.val = (0,0)) :
    T.right p = wall (rim p.1) := by
  apply (Block.emb i T.hr).injective
  rw [T.right_eq]
  have hh : ‖r • p.1.2.val‖^2 = r^2 := by
    rw [norm_smul,Real.norm_eq_abs,p.1.2.property,mul_one,sq_abs]
  let x : Disk d := ⟨p.1.2.val,p.1.2.property.le⟩
  change polar _ _ _ _ = Block.tubeMap i r (wall (p.1.1,x))
  by_cases h : p.1.1 = i
  · rw [h,Block.top]
    simp [polar,tag,pole,hp,Real.sqrt_sq T.hr.le,x,hh]
  · rw [Block.bottom i h]
    simp [polar,tag,pole,h,hp,Real.sqrt_sq T.hr.le,x,hh]

lemma blockChart (S : T.Seam) (p : Rim 1 d × T.rightPlane) :
    T.B.block (T.right p) = T.chart (p.1,S.map
      ⟨p.2.val,p.2.property.1,Or.inr p.2.property.2.2⟩) := by
  rw [T.block]
  symm
  apply S.chart_eq
  exact congrArg T.M.compress (T.right_eq p).symm
lemma rightProduct :
    openProduct (seamPlots 1 d T.rightPlane) (handlePlots 1 d) T.right := by
  have h : openProduct (ambient rimVal) (ambient (Block.tubeMap i r)) T.right := by
    apply product_of_coordinates rimValEmb (Block.emb i T.hr)
    · intro x y he
      apply T.loc_inj (U := T.rightPlane) (fun _ h => h.1)
      rw [← T.right_eq,← T.right_eq,he]
    intro x
    let j := x.1.1
    let t := tag i j
    refine ⟨raw (r^2) t,readBack (r^2) i j,
      raw_smooth (x := rimVal x) (T.small_v x.2.property.1) t,?_,?_,?_⟩
    · rw [T.right_eq]
      apply read_smooth
      unfold locPoint
      rw [polar_norm _ _ (T.small_v x.2.property.1)]
      exact sub_pos.mpr (T.small_v x.2.property.1)
    · have ho : IsOpen {y : Rim 1 d × T.rightPlane | y.1.1 = j} :=
        (single_open j).preimage continuous_fst.fst
      filter_upwards [ho.mem_nhds (show x ∈ {y : Rim 1 d × T.rightPlane | y.1.1 = j} from rfl)]
        with y hy
      change y.1.1 = j at hy
      rw [T.right_eq]
      change polar (r^2) (tag i j) y.1.2 y.2.val =
        polar (r^2) (tag i y.1.1) y.1.2 y.2.val
      rw [hy]
    · let V := Block.tubeMap (d := d) i r
      let P := fun y => rimPoint t (r^2) (V y).2 (‖(V y).1‖^2)
      have cv : Continuous V := (Block.emb i T.hr).continuous
      have cp : Continuous P := by unfold P rimPoint pole; split <;> fun_prop
      have hx : P (T.right x) = x.2.val := by
        unfold P V
        rw [T.right_eq]
        exact polar_read _ _ (T.small_v x.2.property.1)
      have ho : IsOpen (square (8*T.δ)) :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      filter_upwards [(ho.preimage cp).mem_nhds (show P (T.right x) ∈ square (8*T.δ)
        by rw [hx]; exact x.2.property.1)] with y hy
      change P y ∈ square (8*T.δ) at hy
      have hn : 0 < ‖(V y).1‖^2 := by
        have hh : r^2-‖(V y).1‖^2 < r^2 := T.small_v hy
        linarith
      obtain ⟨v,hv⟩ := polar_exists (a := r^2) t (V y) hn
      change polar (r^2) t v (P y) = V y at hv
      have hr : P y ∈ T.rightPlane :=
        ⟨hy,(T.tube_iff (t := t) (v := v) hy).mp (by rw [hv]; exact Block.tube_mem i T.hr y)⟩
      let q : Rim 1 d × T.rightPlane := ((j,v),⟨P y,hr⟩)
      refine ⟨q,(Block.emb i T.hr).injective ((T.right_eq q).trans hv),?_⟩
      change readBack (r^2) i j (V y) = rimVal q
      rw [← hv]
      exact recover _ _ (T.small_v hy)
  exact ⟨h.1,fun p n s f y he => (h.2 p n s f y he).trans
    (T.blockMatch _ n s (T.right ∘ f) y rfl).symm⟩


lemma base_end (u : window c.right.width d) :
    baseChart c T.f u ∈ range C.outgoing.map ↔ u.val.2 = 0 := by
    let x := T.f ⟨u.val.1,u.property.1.le⟩
    let s : Ico (0:ℝ) c.right.width := ⟨-u.val.2,neg_nonneg.mpr u.property.2.2,
      neg_lt.mp u.property.2.1⟩
    change c.right.j (x,s) ∈ range C.outgoing.map ↔ _
    constructor
    · rintro ⟨y,he⟩
      have hh := c.right.product.1.injective ((c.right.base y).trans he)
      have he' : 0 = -u.val.2 := congrArg (fun t => t.2.val) hh
      linarith
    · intro he
      have hh : s = ⟨0,le_rfl,c.right.pos⟩ := Subtype.ext (by change -u.val.2 = 0; linarith)
      rw [hh,c.right.base]
      exact mem_range_self _

include T in
lemma scaled_eq (x : Disk d) : ‖r • x.val‖^2 = r^2 ↔ ‖x.val‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos T.hr,mul_pow]
  constructor
  · intro h
    have h' := mul_left_cancel₀ (pow_ne_zero 2 T.hr.ne') (h.trans (mul_one _).symm)
    nlinarith [norm_nonneg x.val]
  · intro h
    rw [h,one_pow,mul_one]

lemma block_end (p : Handle 1 d) :
    T.B.block p ∈ range C.outgoing.map ↔ p ∈ freeFace 1 d := by
  rw [T.block,Placement.added,Function.comp_apply,T.base_end]
  let y := Block.tubeMap i r p
  apply ((T.M.side y).2).trans
  have h : y ∈ tube (r^2) d := Block.tube_mem i T.hr p
  have eq : sharpRadius φ (r^2) y.2 = r^2 := by
    rw [sharp_formula,T.shape.low (by linarith [h.2.1,h.2.2,T.shape.gap]),
      max_eq_right (by linarith [h.2.1,h.2.2]),max_eq_left (by linarith [h.1,h.2.2])]
    ring
  rw [eq]
  exact T.scaled_eq p.2

lemma away (x : D.W.X) (hx : x ∉ range (D.outgoing.map ∘ b.a))
    (hd : 0 < d) (hZ : Z.glue.old ∘ C.incoming.map = D.incoming.map) :
    T.B.old x ∈ range C.outgoing.map ↔ x ∈ range D.outgoing.map := by
  have hn (p : Handle 1 d) (h : T.B.old x = T.B.block p) : False := by
    obtain ⟨w,hw,_⟩ := (T.B.meet _ _).mp h
    exact hx ⟨w,hw⟩
  obtain ⟨ho,hj⟩ := capEnd hd Z hZ T.shape.smooth T.j T.capEmb T.capRange
  rcases (zeroSplit Z T.j T.capEmb T.capRange).2.2 x with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [T.old,ho]
    by_cases hv : v ∈ range (baseChart c T.f)
    · obtain ⟨u,rfl⟩ := hv
      let y := meridian T.M.k u.val.1 u.val.2
      let w : window c.right.width d :=
        ⟨T.M.compress y,T.M.old_mem c.right.pos T.small T.shape _ _ u.property⟩
      rw [T.P.local_eq u w rfl,T.base_end,T.base_end]
      apply ((T.M.side y).2).trans
      have hy : y.2 ≤ -1-‖y.1‖^2 := (T.M.inlet y).mpr ⟨_,_,u.property.2.2,rfl⟩
      have eq : -1-y.2-‖y.1‖^2 = 0 ↔ u.val.2 = 0 :=
        (inlet_side T.M.pos u.val.1 u.val.2).2
      rw [← eq,sharp_formula,T.shape.low (by linarith [T.shape.rad,T.shape.gap,sq_nonneg ‖y.1‖]),
        max_eq_right (by linarith [T.shape.rad,sq_nonneg ‖y.1‖])]
      rcases le_total 0 (-1-y.2-r^2) with h|h
      · rw [max_eq_right h]; constructor <;> intro <;> linarith
      rw [max_eq_left h]
      constructor
      · intro; linarith
      intro he
      obtain ⟨p,hp⟩ := Block.onto i T.hr y ⟨by linarith,by linarith [sq_nonneg ‖y.1‖],by linarith⟩
      apply False.elim (hn p ?_)
      rw [T.old,T.P.local_eq u w rfl,T.block]
      apply congrArg (baseChart c T.f)
      exact Subtype.ext (congrArg T.M.compress hp.symm)
    rw [(T.P.off v hv).eq_of_nhds]
    rfl
  have hh : T.j v ∈ range D.outgoing.map ↔ ‖v.val.1‖^2 = slice φ v.val.2 := hj v
  rw [T.cap,hh,Placement.added,Function.comp_apply,T.base_end]
  apply ((T.M.side v.val).2).trans
  have h := (T.shape.dome_le v.property).1
  rw [sharp_formula,max_eq_left (show -1-v.val.2-r^2 ≤ 0 by linarith [sq_nonneg ‖v.val.1‖,T.shape.rad]),
    add_zero]
  rcases le_total (r^2) v.val.2 with hy|hy
  · rw [max_eq_left (by linarith),add_zero]

  rw [max_eq_right (by linarith),T.shape.low (hy.trans T.shape.gap.le)]
  constructor
  · intro; linarith
  intro he
  obtain ⟨p,hp⟩ := Block.onto i T.hr v.val
    ⟨by linarith [sq_nonneg ‖v.val.1‖],he.ge,by linarith⟩
  apply False.elim (hn p ?_)
  rw [T.cap,T.block]
  exact congrArg (Placement.added c T.f T.M T.shape T.small) (Subtype.ext hp.symm)

lemma footData :
    framed D.W (D.outgoing.map ∘ b.a) := by
  obtain ⟨_,K,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let t : Ico (0:ℝ) K.width := ⟨0,le_rfl,K.pos⟩
  have he : D.outgoing.map = K.j ∘ (fun x => (x,t)) := funext fun x => (K.base x).symm
  refine ⟨b.dim,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact (D.outgoing.incl _).property
  · rw [he]
    exact (K.product.1.isEmbedding.comp
      (IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst
        IsEmbedding.id)).comp b.emb
  · intro z n s f x _
    rw [he]
    apply (b.smooth _ n s f x rfl).trans
    apply Iff.trans _ (K.product.2 _ n s (fun y => (b.a (f y),t)) x rfl)
    exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => (0:ℝ),
      contDiff_const.contDiffOn,EventuallyEq.rfl⟩,fun h => h.1⟩

lemma old_end (hd : 0 < d) (hZ : Z.glue.old ∘ C.incoming.map = D.incoming.map)
    (x : D.W.X) :
    T.B.old x ∈ range C.outgoing.map ↔ ∃ v : complement b, D.outgoing.map v.val = x := by
  obtain ⟨_,K,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  have hi : Function.Injective D.outgoing.map := by
    intro y z h
    exact congrArg Prod.fst (K.product.1.injective
      ((K.base y).trans (h.trans (K.base z).symm)))
  by_cases hx : x ∈ range (D.outgoing.map ∘ b.a)
  · obtain ⟨w,rfl⟩ := hx
    rw [(T.B.meet _ (wall w)).mpr ⟨w,rfl,rfl⟩,T.block_end]
    change ‖w.2.val‖ = 1 ↔ _
    constructor
    · intro h
      refine ⟨⟨b.a w,?_⟩,rfl⟩
      rintro ⟨p,hp,he⟩
      obtain rfl := b.emb.injective he
      exact (lt_irrefl _) (h ▸ (show ‖p.2.val‖ < 1 from hp))
    rintro ⟨v,hv⟩
    exact le_antisymm w.2.property (le_of_not_gt fun h =>
      v.property ⟨w,h,(hi hv).symm⟩)
  rw [T.away x hx hd hZ]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨⟨v,?_⟩,rfl⟩
    rintro ⟨p,_,rfl⟩
    exact hx ⟨p,rfl⟩
  exact fun ⟨v,h⟩ => ⟨v.val,h⟩

lemma composeProduct {X Y : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] {P : Plots X} {Q : Plots Y} {R : Plots W} {f : X → Y} {g : Y → W}
    (hf : openProduct P Q f) (hg : openProduct Q R g) : openProduct P R (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun _ n s l y h => (hf.2 _ n s l y h).trans (hg.2 _ n s (f ∘ l) y rfl)⟩

def inletMap (u : window c.right.width d) := meridian T.M.k u.val.1 u.val.2

def region : Set (V d × ℝ) := range T.inletMap ∪ dome φ d

lemma region_mem (p : T.region) : T.M.compress p.val ∈ window c.right.width d := by
  rcases p with ⟨p,⟨u,rfl⟩|hp⟩
  · exact T.M.old_mem c.right.pos T.small T.shape _ _ u.property
  exact (Placement.addCoord (c := c) T.M T.shape T.small ⟨p,Or.inr hp⟩).property

lemma exists_lift (p : T.region) :
    ∃ x, T.B.old x = baseChart c T.f ⟨_,T.region_mem p⟩ := by
  rcases p with ⟨p,⟨u,rfl⟩|hp⟩
  · exact ⟨_,(T.old _).trans (T.P.local_eq u _ rfl)⟩
  exact ⟨_,T.cap ⟨p,hp⟩⟩

def liftOld (p : T.region) := (T.exists_lift p).choose

lemma lift_eq (p : T.region) : T.B.old (T.liftOld p) = baseChart c T.f ⟨_,T.region_mem p⟩ :=
  (T.exists_lift p).choose_spec

lemma lift_root (u : window c.right.width d) :
    T.liftOld ⟨T.inletMap u,Or.inl ⟨u,rfl⟩⟩ = Z.glue.old (baseChart c T.f u) := by
  apply T.B.oldEmb.injective
  rw [T.lift_eq,T.old]
  exact (T.P.local_eq u _ rfl).symm

lemma lift_cap (p : dome φ d) : T.liftOld ⟨p.val,Or.inr p.property⟩ = T.j p := by
  apply T.B.oldEmb.injective
  rw [T.lift_eq,T.cap]
  rfl

lemma lift_emb : IsEmbedding T.liftOld := by
  let f : T.region → window c.right.width d := fun p => ⟨_,T.region_mem p⟩
  have hf : IsEmbedding f := IsEmbedding.of_comp
    ((T.M.compress.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (T.M.compress.isEmbedding.comp IsEmbedding.subtypeVal)
  have h : IsEmbedding (T.B.old ∘ T.liftOld) := by
    rw [show T.B.old ∘ T.liftOld = baseChart c T.f ∘ f from funext T.lift_eq]
    exact T.P.base.isEmbedding.comp hf
  exact IsEmbedding.of_comp (T.B.oldEmb.isInducing.continuous_iff.mpr h.continuous)
    T.B.oldEmb.continuous h

lemma lift_piece {X : Type} [TopologicalSpace X] {j : X → D.W.X}
    {l : X → T.region} (hj : openProduct (ambient (Subtype.val ∘ l)) (charts D.W.smooth) j)
    (he : ∀ x, T.liftOld (l x) = j x) (v : X) :
    matchesAt (ambient Subtype.val) (charts D.W.smooth) T.liftOld (l v) := by
  classical
  intro n s f y hy
  let : Nonempty X := ⟨v⟩
  let g := Function.invFun j ∘ T.liftOld ∘ f
  have aux (hc : ContinuousAt (T.liftOld ∘ f) y) :
      ambient Subtype.val s f y ↔ charts D.W.smooth s (T.liftOld ∘ f) y := by
    have eq : j ∘ g =ᶠ[𝓝 y] T.liftOld ∘ f := by
      filter_upwards [hc.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
        (show (T.liftOld ∘ f) y ∈ range j from ⟨v,by simp [hy,he]⟩))] with a ha
      exact Function.invFun_eq ha
    have ee : (Subtype.val ∘ l) ∘ g =ᶠ[𝓝 y] Subtype.val ∘ f :=
      eq.mono fun a ha => congrArg Subtype.val (T.lift_emb.injective ((he _).trans ha))
    exact (amb_eq ee).symm.trans ((hj.2 _ n s g y rfl).trans (charts_eq (Y := D.W) eq))
  refine ⟨fun h => (aux ?_).mp h,fun h => (aux h.1).mpr h⟩
  exact T.lift_emb.continuous.continuousAt.comp
    (IsInducing.subtypeVal.continuousAt_iff.mpr (amb_cont (f := Subtype.val ∘ f) h))

lemma lift_product : openProduct (ambient Subtype.val) (charts D.W.smooth) T.liftOld := by
  let j := Z.glue.old ∘ baseChart c T.f
  have hj : openProduct (ambient T.inletMap) (charts D.W.smooth) j := by
    obtain ⟨I,hi,hm,hl,_⟩ := coordinates (d := d) T.M.pos
    refine ⟨T.rootProduct.1.comp T.P.base,?_⟩
    intro p n s g y _
    exact (amb_inverse (f := Subtype.val ∘ g) hm hi (fun _ => hl _)).symm.trans
      ((T.baseProduct.2 _ n s g y rfl).trans (T.rootProduct.2 _ n s (baseChart c T.f ∘ g) y rfl))
  constructor
  · have eq : range T.liftOld = range j ∪ range T.j := by
      ext y
      constructor
      · rintro ⟨⟨x,⟨u,rfl⟩|hx⟩,rfl⟩
        · exact Or.inl ⟨u,(T.lift_root u).symm⟩
        exact Or.inr ⟨_,(T.lift_cap ⟨x,hx⟩).symm⟩
      rintro (⟨u,rfl⟩|⟨x,rfl⟩)
      · exact ⟨_,T.lift_root u⟩
      exact ⟨_,T.lift_cap x⟩
    exact ⟨T.lift_emb,eq.symm ▸ hj.1.isOpen_range.union T.domeProduct.1.isOpen_range⟩
  rintro ⟨x,⟨u,rfl⟩|hx⟩
  · exact T.lift_piece (l := fun u => ⟨_,Or.inl ⟨u,rfl⟩⟩) hj T.lift_root u
  exact T.lift_piece (l := fun p : dome φ d => ⟨_,Or.inr p.property⟩) T.domeProduct T.lift_cap ⟨x,hx⟩

def depth (t : Bool) (p : V d × ℝ) := pole t p.2 - ‖p.1‖^2

lemma depth_nonneg (t : Bool) (p : T.region) (h : -(1:ℝ)/2 < pole t p.val.2) :
    0 ≤ depth t p.val := by
  rcases p with ⟨p,⟨u,rfl⟩|hp⟩
  · have hh := (T.M.inlet (T.inletMap u)).mpr ⟨_,_,u.property.2.2,rfl⟩
    cases t <;> simp only [depth,pole,Bool.false_eq_true,ite_false,ite_true] at * <;>
      linarith [sq_nonneg ‖(T.inletMap u).1‖]
  have hh := (T.shape.dome_le hp).1
  cases t <;> simp only [depth,pole,Bool.false_eq_true,ite_false,ite_true] at * <;>
    linarith [sq_nonneg ‖p.1‖]

lemma in_region (t : Bool) (p : V d × ℝ) (h : pole t p.2 ≤ 1/4-e)
    (hl : 0 ≤ depth t p) (hu : depth t p < 8*T.δ) : p ∈ T.region := by
  cases t
  · change -1-p.2 ≤ _ at h
    change 0 ≤ -1-p.2-‖p.1‖^2 at hl
    change -1-p.2-‖p.1‖^2 < _ at hu
    obtain ⟨x,s,hs,he⟩ := (T.M.inlet p).mp (by linarith)
    have hy : s-1-‖x‖^2 = p.2 := congrArg Prod.snd he
    have hq : ‖p.1‖^2 ≤ ‖x‖^2 := by
      rw [← he]
      change ‖Real.exp (T.M.k*s/2) • x‖^2 ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos T.M.pos.le hs) (by norm_num)))) _
    exact Or.inl ⟨⟨(x,s),by change ‖x‖ < 1; nlinarith [T.shape.pos],
      by change -c.right.width < s; linarith [T.deep,T.pos],hs⟩,he⟩
  right
  change ‖p.1‖^2 ≤ slice φ p.2
  change p.2 ≤ 1/4-e at h
  rw [T.shape.low h]
  exact sub_nonneg.mp hl

set_option maxHeartbeats 200000 in
lemma lift_face (hd : 0 < d) (hZ : Z.glue.old ∘ C.incoming.map = D.incoming.map)
    (t : Bool) (p : T.region) (hl : 0 ≤ pole t p.val.2) (hu : pole t p.val.2 ≤ 1/4-e) :
    T.liftOld p ∈ JointTopology.boundary D.W.smooth ↔ depth t p.val = 0 := by
  obtain ⟨ho,hj⟩ := capEnd hd Z hZ T.shape.smooth T.j T.capEmb T.capRange
  have aux (x : D.W.X) (hx : ∀ a, D.incoming.map a ≠ x) :
      x ∈ JointTopology.boundary D.W.smooth ↔ x ∈ range D.outgoing.map := by
    constructor
    · intro h
      have hh : (⟨x,h⟩ : JointTopology.boundary D.W.smooth) ∈ range D.incoming.incl ∪ range D.outgoing.incl :=
        D.cover.symm ▸ mem_univ _
      rcases hh with ⟨a,ha⟩|⟨v,hv⟩
      · exact False.elim (hx a (congrArg Subtype.val ha))
      exact ⟨v,congrArg Subtype.val hv⟩
    rintro ⟨v,rfl⟩
    exact (D.outgoing.incl v).property
  rcases p with ⟨p,⟨u,rfl⟩|hp⟩
  · have ht : t = false := side_unique hl (show 0 ≤ pole false (T.inletMap u).2 by
      change 0 ≤ -1-_
      linarith [(T.M.inlet (T.inletMap u)).mpr ⟨_,_,u.property.2.2,rfl⟩,sq_nonneg ‖(T.inletMap u).1‖])
    subst t
    rw [T.lift_root,aux,ho,T.base_end]
    · exact (inlet_side T.M.pos u.val.1 u.val.2).2.symm
    intro a he
    rw [← hZ,Function.comp_apply] at he
    exact disjoint_left.mp (baseChart_disjoint c T.f) (mem_range_self a)
      ⟨u,(Z.glue.oldEmb.injective he).symm⟩
  have ht : t = true := side_unique hl (show 0 ≤ pole true p.2 from
    (sq_nonneg _).trans (T.shape.dome_le hp).1)
  subst t
  let v : dome φ d := ⟨p,hp⟩
  have hv : T.j v ∈ range D.outgoing.map ↔ ‖p.1‖^2 = slice φ p.2 := hj v
  change p.2 ≤ 1/4-e at hu
  have hn : ∀ a, D.incoming.map a ≠ T.j v := by
    intro a he
    rw [← hZ,Function.comp_apply] at he
    exact (zeroSplit Z T.j T.capEmb T.capRange).2.1 _ v he
  have he := T.lift_cap v
  change T.liftOld ⟨p,Or.inr hp⟩ = T.j v at he
  rw [he]
  refine (aux (T.j v) hn).trans (hv.trans ?_)
  rw [T.shape.low hu]
  change ‖p.1‖^2 = p.2 ↔ p.2-‖p.1‖^2 = 0
  constructor <;> intro <;> linarith

abbrev leftPlane := leftHalf (8*T.δ)

lemma loc_depth (p : Rim 1 d × T.leftPlane) :
    depth (tag i p.1.1) (locPoint i (r^2) p) = p.2.val.1 :=
  congrArg Prod.fst (polar_read _ _ (T.small_v p.2.property.1))

def leftCoord (p : Rim 1 d × T.leftPlane) : T.region :=
  ⟨locPoint i (r^2) p,T.in_region (tag i p.1.1) _ (T.pole_bounds (tag i p.1.1) p.2.property.1 p.1.2).2
    (by rw [T.loc_depth]; exact p.2.property.2)
    (by rw [T.loc_depth]; exact (abs_lt.mp p.2.property.1.1).2)⟩

lemma left_product :
    openProduct (seamPlots 1 d T.leftPlane) (ambient Subtype.val) T.leftCoord := by
  apply product_of_coordinates rimValEmb IsEmbedding.subtypeVal
  · exact fun x y h => T.loc_inj (U := T.leftPlane) (fun _ h => h.1) (congrArg Subtype.val h)
  intro x
  let j := x.1.1
  let t := tag i j
  refine ⟨raw (r^2) t,readBack (r^2) i j,
    raw_smooth (x := rimVal x) (T.small_v x.2.property.1) t,?_,?_,?_⟩
  · apply read_smooth
    change 0 < ‖(polar (r^2) t x.1.2 x.2.val).1‖^2
    rw [polar_norm _ _ (T.small_v x.2.property.1)]
    exact sub_pos.mpr (T.small_v x.2.property.1)
  · have ho : IsOpen {y : Rim 1 d × T.leftPlane | y.1.1 = j} :=
      (single_open j).preimage continuous_fst.fst
    filter_upwards [ho.mem_nhds (show x ∈ {y : Rim 1 d × T.leftPlane | y.1.1 = j} from rfl)]
      with y hy
    change y.1.1 = j at hy
    change polar (r^2) (tag i j) y.1.2 y.2.val =
      polar (r^2) (tag i y.1.1) y.1.2 y.2.val
    rw [hy]
  let P := fun y : T.region => rimPoint t (r^2) y.val.2 (‖y.val.1‖^2)
  have cp : Continuous P := by unfold P rimPoint pole; split <;> fun_prop
  have hx : P (T.leftCoord x) = x.2.val := polar_read t x.1.2 (T.small_v x.2.property.1)
  have ho : IsOpen (square (8*T.δ)) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  filter_upwards [(ho.preimage cp).mem_nhds (show P (T.leftCoord x) ∈ square (8*T.δ)
    by rw [hx]; exact x.2.property.1)] with y hy
  change P y ∈ square (8*T.δ) at hy
  have hn : 0 < ‖y.val.1‖^2 := by
    have hh : r^2-‖y.val.1‖^2 < r^2 := T.small_v hy
    linarith
  obtain ⟨v,hv⟩ := polar_exists (a := r^2) t y.val hn
  change polar (r^2) t v (P y) = y.val at hv
  have hr : P y ∈ T.leftPlane := by
    have hh := (T.pole_bounds t hy v).1
    rw [hv] at hh
    exact ⟨hy,T.depth_nonneg t y (by linarith)⟩
  let q : Rim 1 d × T.leftPlane := ((j,v),⟨P y,hr⟩)
  refine ⟨q,Subtype.ext hv,?_⟩
  rw [← hv]
  exact recover _ _ (T.small_v hy)

set_option maxHeartbeats 600000 in
def rounding (S : T.Seam) (hd : 0 < d) (hZ : Z.glue.old ∘ C.incoming.map = D.incoming.map) :
    Rounding T.B where
  radius := 8*T.δ
  support := 4*T.δ
  pos := by linarith [T.pos]
  small := by linarith [T.pos]
  graph := rimGraph T.ψ
  smooth := (T.smooth.smooth.comp contDiff_id.neg).neg
  domain := T.roundedPlane
  shape := rfl
  change := S.map
  fixed := S.fixed
  chart := T.chart
  product := T.chart_product
  left := T.liftOld ∘ T.leftCoord
  right := T.right
  leftProduct := composeProduct T.left_product T.lift_product
  rightProduct := T.rightProduct
  leftFace p := by
    change T.liftOld (T.leftCoord p) ∈ boundary D.W.smooth ↔ p.2.val.1 = 0
    have h := T.pole_bounds (tag i p.1.1) p.2.property.1 p.1.2
    exact (T.lift_face hd hZ (tag i p.1.1) (T.leftCoord p) h.1 h.2).trans (iff_of_eq (congrArg (· = (0:ℝ)) (T.loc_depth p)))
  rightWall := T.right_wall
  rightFree := T.right_free
  center := T.center
  oldChart p := (T.lift_eq (T.leftCoord p)).trans (S.chart_eq p.1 ⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩ ⟨_,T.region_mem (T.leftCoord p)⟩ rfl).symm
  blockChart := T.blockChart S

def patch (j : Sphere 1) : Set (Wall 1 d) :=
  {w | w.1 = j ∧ ‖r • w.2.val‖^2 < r^2 - 3*T.δ}

lemma patch_open (j : Sphere 1) : IsOpen (T.patch j) :=
  ((single_open j).preimage continuous_fst).inter
    (isOpen_lt (show Continuous (fun w : Wall 1 d => ‖r • w.2.val‖^2) by fun_prop) continuous_const)

lemma patch_interior (j : Sphere 1) (x : T.patch j) : ‖x.val.2.val‖ < 1 :=
  lt_of_le_of_ne x.val.2.property (fun h => by
    have hq := (T.scaled_eq x.val.2).mpr h
    linarith [x.property.2,T.pos])

def normal (t : Bool) (x : V d) (s : ℝ) := (x,pole t (‖x‖^2+s))

lemma normal_depth (t : Bool) (x : V d) (s : ℝ) : depth t (normal t x s) = s := by
  cases t <;> simp [depth,normal,pole]

lemma depth_normal (t : Bool) (p : V d × ℝ) : normal t p.1 (depth t p) = p := by
  cases t <;> apply Prod.ext <;> simp [depth,normal,pole]

abbrev stripVal {U : Set (Wall 1 d)} {I : Set ℝ} (x : U × I) :=
  (x.1.val.1.val,x.1.val.2.val,x.2.val)

lemma stripEmb {U : Set (Wall 1 d)} {I : Set ℝ} :
    IsEmbedding (stripVal (U := U) (I := I)) := by
  let h := Homeomorph.prodAssoc (Sphere 1) (Disk d) I
  exact ((IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.prodMap
    IsEmbedding.subtypeVal)).comp h.isEmbedding).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)

set_option maxHeartbeats 500000 in
lemma strip_product {Y : Type} [TopologicalSpace Y] {B : Y → V d × ℝ} (hb : IsEmbedding B)
    (j : Sphere 1) {I : Set ℝ} (σ : ℝ) (hσ : σ*σ = 1)
    (f : T.patch j × I → Y)
    (hf : ∀ x, B (f x) = normal (tag i j) (r • x.1.val.2.val) (σ*x.2.val))
    (hl : ∀ x, ∀ᶠ y in 𝓝 (f x), σ*depth (tag i j) (B y) ∈ I) :
    openProduct (ambient stripVal) (ambient B) f := by
  let t := tag i j
  let g := fun x : V 1 × V d × ℝ => normal t (r • x.2.1) (σ*x.2.2)
  let k := fun y : V d × ℝ => (j.val,r⁻¹ • y.1,σ*depth t y)
  have hg : ContDiff ℝ ∞ g := by
    have hn : ContDiff ℝ ∞ (fun x : V 1 × V d × ℝ => ‖r • x.2.1‖^2) :=
      (show ContDiff ℝ ∞ (fun x : V 1 × V d × ℝ => r • x.2.1) by fun_prop).norm_sq ℝ
    unfold g normal pole
    split <;> fun_prop
  have hk : ContDiff ℝ ∞ k := by
    have hn : ContDiff ℝ ∞ (fun z : V d × ℝ => ‖z.1‖^2) := contDiff_fst.norm_sq ℝ
    unfold k depth pole
    split <;> fun_prop
  have inv (x) : k (B (f x)) = stripVal x := by
    rw [hf]
    unfold k stripVal t
    rw [normal_depth,← mul_assoc,hσ,one_mul]
    exact Prod.ext (congrArg Subtype.val x.1.property.1.symm)
      (Prod.ext (inv_smul_smul₀ T.hr.ne' _) rfl)
  apply product_of_coordinates stripEmb hb
  · intro x y he
    apply stripEmb.injective
    rw [← inv x,← inv y,he]
  intro x
  refine ⟨g,k,⟨univ,isOpen_univ,mem_univ _,hg.contDiffOn⟩,
    ⟨univ,isOpen_univ,mem_univ _,hk.contDiffOn⟩,Eventually.of_forall (fun w => (hf w).symm),?_⟩
  have ho : IsOpen {y | ‖(B y).1‖^2 < r^2 - 3*T.δ} :=
    isOpen_lt (by have := hb.continuous; fun_prop) continuous_const
  have hx : ‖(B (f x)).1‖^2 < r^2-3*T.δ := by rw [hf]; exact x.1.property.2
  filter_upwards [hl x,ho.mem_nhds hx] with y hy h
  change ‖(B y).1‖^2 < r^2-3*T.δ at h
  have hs : ‖r⁻¹ • (B y).1‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr T.hr),inv_mul_le_iff₀ T.hr,mul_one]
    nlinarith [T.hr,T.pos]
  let v : Disk d := ⟨_,hs⟩
  have hv : r • v.val = (B y).1 := smul_inv_smul₀ T.hr.ne' _
  let u : T.patch j := ⟨(j,v),rfl,by change ‖r • v.val‖^2 < _; rw [hv]; exact h⟩
  refine ⟨(u,⟨_,hy⟩),hb.injective ?_,rfl⟩
  rw [hf]
  change normal t (r • v.val) (σ*(σ*depth t (B y))) = _
  rw [hv,← mul_assoc,hσ,one_mul,depth_normal]

abbrev half (j : Sphere 1) := T.patch j × Ico (0:ℝ) T.δ
abbrev whole (j : Sphere 1) := Band (T.patch j) T.δ

lemma pole_normal (t : Bool) (x : V d) (s : ℝ) :
    pole t (normal t x s).2 = ‖x‖^2+s := by
  cases t <;> simp [normal,pole]

def lower (j : Sphere 1) (p : T.half j) : T.region :=
  ⟨normal (tag i j) (r • p.1.val.2.val) p.2.val,T.in_region (tag i j) _
    (by rw [pole_normal]; linarith [p.1.property.2,p.2.property.2,T.gap,T.pos])
    (by rw [normal_depth]; exact p.2.property.1)
    (by rw [normal_depth]; linarith [p.2.property.2,T.pos])⟩

lemma lower_product (j : Sphere 1) :
    openProduct (ambient stripVal) (ambient Subtype.val) (T.lower j) := by
  apply T.strip_product IsEmbedding.subtypeVal j 1 (one_mul _)
  · intro x; rw [one_mul]; rfl
  intro x
  let t := tag i j
  have cf : Continuous (fun y : T.region => pole t y.val.2) := by
    unfold pole; split <;> fun_prop
  have cg : Continuous (fun y : T.region => depth t y.val) := by unfold depth; fun_prop
  have h₁ : -(1:ℝ)/2 < pole t (T.lower j x).val.2 := by
    unfold lower
    dsimp only
    rw [pole_normal]
    linarith [x.2.property.1,sq_nonneg ‖r • x.1.val.2.val‖]
  have h₂ : depth t (T.lower j x).val < T.δ :=
    (normal_depth _ _ _).trans_lt x.2.property.2
  filter_upwards [(isOpen_lt continuous_const cf).mem_nhds h₁,
    (isOpen_lt cg continuous_const).mem_nhds h₂] with y hy hz
  rw [one_mul]
  exact ⟨T.depth_nonneg t y hy,hz⟩

lemma normal_tube (t : Bool) (x : V d) (hx : ‖x‖^2 < r^2-3*T.δ)
    (s : ℝ) (hs : 0 ≤ s) (hu : s < T.δ) :
    normal t x (-s) ∈ tube (r^2) d := by
  cases t <;> simp only [normal,tube,mem_ofPred_eq,pole,ite_true,Bool.false_eq_true,ite_false] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith [T.gap,T.pos,T.shape.pos,T.rad,sq_nonneg ‖x‖]

def upper (j : Sphere 1) (p : T.half j) : Handle 1 d :=
  (Block.onto i T.hr _ (T.normal_tube (tag i j) _ p.1.property.2 _ p.2.property.1 p.2.property.2)).choose

lemma upper_eq (j : Sphere 1) (p : T.half j) :
    Block.tubeMap i r (T.upper j p) = normal (tag i j) (r • p.1.val.2.val) (-p.2.val) :=
  (Block.onto i T.hr _ (T.normal_tube (tag i j) _ p.1.property.2 _ p.2.property.1 p.2.property.2)).choose_spec

lemma upper_product (j : Sphere 1) :
    openProduct (ambient stripVal) (handlePlots 1 d) (T.upper j) := by
  have h : openProduct (ambient stripVal) (ambient (Block.tubeMap i r)) (T.upper j) := by
    apply T.strip_product (Block.emb i T.hr) j (-1) (by norm_num)
    · intro x; rw [neg_one_mul,T.upper_eq]
    intro x
    let t := tag i j
    let f := Block.tubeMap (d := d) i r
    have hf : Continuous f := (Block.emb i T.hr).continuous
    have cg : Continuous (fun y => -1 * depth t (f y)) := by
      unfold depth pole; split <;> fun_prop
    have hx : -1 * depth t (f (T.upper j x)) < T.δ := by
      unfold f t
      rw [T.upper_eq,normal_depth,neg_one_mul,neg_neg]
      exact x.2.property.2
    filter_upwards [(isOpen_lt cg continuous_const).mem_nhds hx] with y hy
    refine ⟨?_,hy⟩
    have ht : f y ∈ tube (r^2) d := Block.tube_mem i T.hr y
    change 0 ≤ -1 * depth t (f y)
    cases t <;> simp [depth,pole] <;> linarith [ht.1,ht.2.1]
  exact ⟨h.1,fun p n s f y he => (h.2 p n s f y he).trans
    (T.blockMatch _ n s (T.upper j ∘ f) y rfl).symm⟩

def across (j : Sphere 1) (p : T.whole j) :=
  normal (tag i j) (r • p.1.val.2.val) p.2.val

lemma across_mem (j : Sphere 1) (p : T.whole j) :
    T.M.compress (T.across j p) ∈ window c.right.width d ∧
    T.M.chart (T.M.compress (T.across j p)) = T.across j p := by
  have h : T.M.compress (T.across j p) ∈ window c.right.width d := by
    rcases le_total 0 p.2.val with h|h
    · exact T.region_mem (T.lower j (p.1,⟨p.2.val,h,p.2.property.2⟩))
    have ht := T.normal_tube (tag i j) _ p.1.property.2 (-p.2.val)
      (by linarith) (by linarith [p.2.property.1])
    rw [neg_neg] at ht
    exact (Placement.addCoord (c := c) T.M T.shape T.small ⟨_,Or.inl ht⟩).property
  refine ⟨h,?_⟩
  rw [T.M.eq,T.M.chart.apply_symm_apply]
  by_contra hm
  have hh := T.shape.moved T.smooth T.pos (by linarith [T.pos,T.rad])
    (by linarith [T.pos,T.gap]) ((T.M.side _).1.mp h.2.2) hm
  have he : (T.across j p).1 = r • p.1.val.2.val := rfl
  rw [he] at hh
  linarith [(abs_lt.mp hh.1).2,p.1.property.2,T.pos]

def acrossCoord (j : Sphere 1) (p : T.whole j) : window c.right.width d :=
  ⟨_,(T.across_mem j p).1⟩

lemma across_product (j : Sphere 1) :
    openProduct (bandPlots (T.patch j) T.δ) (ambient Subtype.val) (T.acrossCoord j) := by
  let B := T.M.chart ∘ (Subtype.val : window c.right.width d → V d × ℝ)
  have hb : IsEmbedding B := T.M.chart.isEmbedding.comp IsEmbedding.subtypeVal
  have h : openProduct (ambient stripVal) (ambient B) (T.acrossCoord j) := by
    apply T.strip_product hb j 1 (one_mul _)
    · intro x; rw [one_mul]; exact (T.across_mem j x).2
    intro x
    let t := tag i j
    have cb := hb.continuous
    have cg : Continuous (fun y => 1 * depth t (B y)) := by unfold depth pole; split <;> fun_prop
    apply (isOpen_Ioo.preimage cg).mem_nhds
    change (1:ℝ) * depth t (T.M.chart (T.M.compress (T.across j x))) ∈ Ioo (-T.δ) T.δ
    rw [one_mul,(T.across_mem j x).2,across,normal_depth]
    exact x.2.property
  refine ⟨h.1,?_⟩
  intro p n s f y hy
  exact (h.2 p n s f y hy).trans
    (amb_inverse (f := Subtype.val ∘ T.acrossCoord j ∘ f) T.M.smooth T.M.inverse
      (fun _ => T.M.chart.symm_apply_apply _)).symm

lemma at_wall (w : Wall 1 d) :
    Block.tubeMap i r (wall w) = normal (tag i w.1) (r • w.2.val) 0 := by
  rcases w with ⟨j,x⟩
  by_cases h : j = i
  · subst j; rw [Block.top]; simp [normal,tag,pole]
  rw [Block.bottom i h]; simp [normal,tag,h,pole]

lemma lower_glue (j : Sphere 1) (p : T.half j) (t : Ioo (-T.δ) T.δ) (ht : p.2.val = t.val) :
    baseChart c T.f (T.acrossCoord j (p.1,t)) = T.B.old (T.liftOld (T.lower j p)) := by
  rw [T.lift_eq]
  apply congrArg (baseChart c T.f)
  apply Subtype.ext
  apply congrArg T.M.compress
  exact congrArg (normal _ _) ht.symm

lemma upper_glue (j : Sphere 1) (p : T.half j) (s : Ioo (-T.δ) T.δ) (hs : s.val = -p.2.val) :
    baseChart c T.f (T.acrossCoord j (p.1,s)) = T.B.block (T.upper j p) := by
  rw [T.block]
  apply congrArg (baseChart c T.f)
  apply Subtype.ext
  apply congrArg T.M.compress
  change normal _ _ s.val = Block.tubeMap i r (T.upper j p)
  rw [T.upper_eq,hs]

lemma upper_zero (j : Sphere 1) (p : T.half j) (hp : p.2.val = 0) :
    T.upper j p = wall p.1.val := by
  apply (Block.emb i T.hr).injective
  rw [T.upper_eq,at_wall,hp,neg_zero,p.1.property.1]

lemma signed_patch {R : Rounding T.B} (H : T.CoversRims R) (w : Wall 1 d)
    (hw : T.B.old ((D.outgoing.map ∘ b.a) w) ∉ R.zone) :
    signedPatch T.B w := by
  have meet (u : Wall 1 d) :
      T.B.old ((D.outgoing.map ∘ b.a) u) = T.B.block (wall u) :=
    (T.B.meet _ _).mpr ⟨u,rfl,rfl⟩
  rw [meet] at hw
  have h : w ∈ T.patch w.1 := by
    refine ⟨rfl,?_⟩
    by_contra! hn
    apply hw (H.block _ ?_)
    intro he
    rw [at_wall] at he
    apply he (tag i w.1)
    constructor
    · change |depth _ (normal _ _ 0)| < _
      rw [normal_depth,abs_zero]
      linarith [T.pos]
    change |r^2-‖r • w.2.val‖^2| < _
    rw [abs_of_nonneg (sub_nonneg.mpr (Block.scale T.hr w.2))]
    linarith [T.pos]
  let j := w.1
  refine ⟨T.patch j,T.δ,T.patch_open j,h,T.pos,fun x hx => T.patch_interior j ⟨x,hx⟩,
    baseChart c T.f ∘ T.acrossCoord j,T.liftOld ∘ T.lower j,T.upper j,
    composeProduct (T.across_product j) T.baseProduct,
    composeProduct (T.lower_product j) T.lift_product,T.upper_product j,?_,?_⟩
  · intro p hp
    have he := T.upper_zero j p hp
    refine ⟨T.B.oldEmb.injective ?_,he⟩
    let o : Ioo (-T.δ) T.δ := ⟨0,neg_lt_zero.mpr T.pos,T.pos⟩
    exact (T.lower_glue j p o hp).symm.trans
      ((T.upper_glue j p o (by change 0 = -p.2.val; rw [hp,neg_zero])).trans
        ((congrArg T.B.block he).trans (meet _).symm))
  intro p t ht
  exact ⟨T.lower_glue j p t ht,fun s hs => T.upper_glue j p s (by rw [ht,hs])⟩

end Assembly
end JointTopology.BallTube.Meridian

namespace JointTopology.BallTube
universe u
open HandleData SurgeryData Set Topology Meridian

set_option maxHeartbeats 600000 in
theorem modelAttachment : modelAttachmentType.{u} := by
  intro d hd A L N C c D z Z hZ e u φ H b K he hu hu' hs hb J hj heq hplots a i R r hr hr' hgap cap root
  obtain ⟨T,hin,hg⟩ := assemble hd c Z hZ he hu hu' hs hb J hj heq hplots a i R r hr hr' hgap cap root
  obtain ⟨S⟩ := T.seam
  have h : T.CoversRims (T.rounding S hd hZ) :=
    S.covers (R := T.rounding S hd hZ) (by exact Set.Subset.rfl)
  let B : Attachment D.W C.W (D.outgoing.map ∘ a.a) :=
    { toPushout := T.B
      foot := Assembly.footData
      rounding := T.rounding S hd hZ
      original := fun x hx _ => T.original h x hx
      added := fun p hp _ => T.added h p hp
      glue := T.signed_patch h }
  exact ⟨B,hin,hg,T.old_end hd hZ,T.block_end,fun p => ⟨S.diff p,S.edge p⟩,T.chart_end⟩

end JointTopology.BallTube
