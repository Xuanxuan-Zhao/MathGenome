import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFirstChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData Set Filter Topology
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

/-- Difference and sum are the tangential and normal coordinates. -/
def point (d s : ℝ) : Plane := ((s+d)/2,(s-d)/2)

lemma square_iff (d s r : ℝ) : point d s ∈ square r ↔ |s| + |d| < 2*r := by
  simp only [square,mem_ofPred_eq,point,abs_lt]
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd,← lt_sub_iff_add_lt,abs_lt]
    constructor
    · rintro ⟨⟨h,i⟩,j,l⟩
      constructor <;> linarith
    · rintro ⟨h,i⟩
      constructor <;> constructor <;> linarith
  rw [abs_of_nonpos hd]
  all_goals
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor
    · rintro ⟨⟨h,i⟩,j,l⟩
      constructor <;> linarith
    · rintro ⟨h,i⟩
      constructor <;> constructor <;> linarith

lemma angle_iff (d s r : ℝ) :
    point d s ∈ angle r ↔ point d s ∈ square r ∧ -|d| ≤ s := by
  apply and_congr_right
  intro _
  simp only [point]
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
    constructor
    · rintro (e|e) <;> linarith
    · exact fun e => .inl (by linarith)
  rw [abs_of_nonpos h]
  constructor
  · rintro (e|e) <;> linarith
  · exact fun e => .inr (by linarith)

lemma domain_iff (d s : ℝ) :
    point d s ∈ R.domain ↔ point d s ∈ square R.radius ∧ R.graph d ≤ s := by
  rw [R.shape]
  simp only [mem_ofPred_eq,point]
  rw [show (s+d)/2 - (s-d)/2 = d by ring,show (s+d)/2 + (s-d)/2 = s by ring]

/-- The inverse of change need not have a stated support bound. Obtain
one from the image of the compact part where change may move points. -/
theorem support_bound :
    ∃ b : ℝ, R.support < b ∧ b < R.radius ∧
      ∀ x : Plane, x ∉ square b → (x ∈ R.domain ↔ x ∈ angle R.radius) := by
  let K : Set Plane := {x | |x.1| ≤ R.support ∧ |x.2| ≤ R.support ∧
    (0 ≤ x.1 ∨ 0 ≤ x.2)}
  have hc : IsCompact K := by
    have eq : K = (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
        {x | 0 ≤ x.1 ∨ 0 ≤ x.2} := by
      ext x
      simp only [K,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc,abs_le,and_assoc]
    rw [eq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_const continuous_snd))
  let i : K → angle R.radius := fun x => ⟨x.val,
    ⟨x.property.1.trans_lt R.small,x.property.2.1.trans_lt R.small⟩,x.property.2.2⟩
  let f : K → Plane := fun x => (R.change (i x)).val
  have cf : Continuous f := continuous_subtype_val.comp
    (R.change.continuous.comp (continuous_subtype_val.subtype_mk _))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let m : K → ℝ := fun x => max |(f x).1| |(f x).2|
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set K).Nonempty from
      ⟨⟨(0,0),by simp [K,R.pos.le]⟩,mem_univ _⟩)
    ((cf.fst.abs.max cf.snd.abs).continuousOn)
  have hm : m z < R.radius := by
    have h := (R.change (i z)).property
    have h := (Set.ext_iff.mp R.shape _).mp h
    exact max_lt h.1.1 h.1.2
  obtain ⟨b,hb,br⟩ := exists_between (max_lt R.small hm)
  obtain ⟨sb,mb⟩ := max_lt_iff.mp hb
  refine ⟨b,sb,br,fun x hx => ⟨fun h => ?_,fun h => ?_⟩⟩
  · let y := R.change.symm ⟨x,h⟩
    have e : (R.change y).val = x := congrArg Subtype.val (R.change.apply_symm_apply _)
    by_cases hy : y.val ∈ square R.support
    · let t : K := ⟨y.val,hy.1.le,hy.2.le,y.property.2⟩
      have ht : m t < b := lt_of_le_of_lt (hz (mem_univ t)) mb
      have hs : (R.change y).val ∈ square b := max_lt_iff.mp ht
      exact (hx (e ▸ hs)).elim
    rw [R.fixed y hy] at e
    exact e ▸ y.property
  · have e := R.fixed ⟨x,h⟩ (fun h' => hx ⟨h'.1.trans sb,h'.2.trans sb⟩)
    change (R.change ⟨x,h⟩).val = x at e
    exact e ▸ (R.change ⟨x,h⟩).property

/-- On every active fibre the graph stays in the smaller closed square.
Beyond the active fibres the graph inequality alone suffices. -/
theorem graph_control {b : ℝ} (hb : 0 < b) (br : b < R.radius)
    (hf : ∀ x : Plane, x ∉ square b → (x ∈ R.domain ↔ x ∈ angle R.radius)) :
    (∀ d, |d| < b → |R.graph d| + |d| ≤ 2*b) ∧
    (∀ d s, b ≤ |d| → point d s ∈ square R.radius →
      (R.graph d ≤ s ↔ -|d| ≤ s)) := by
  have test (d s : ℝ) (h : 2*b ≤ |s| + |d|) (h' : |s| + |d| < 2*R.radius) :
      R.graph d ≤ s ↔ -|d| ≤ s := by
    have hs := (square_iff _ _ _).mpr h'
    have e := hf (point d s) (mt (square_iff _ _ _).mp h.not_gt)
    rwa [domain_iff,angle_iff,and_iff_right hs,and_iff_right hs] at e
  constructor
  · intro d hd
    have ht : 0 < 2*b - |d| := by linarith
    have u := test d (2*b-|d|) (by rw [abs_of_pos ht]; linarith)
      (by rw [abs_of_pos ht]; linarith)
    have l := test d (-(2*b-|d|)) (by rw [abs_neg,abs_of_pos ht]; linarith)
      (by rw [abs_neg,abs_of_pos ht]; linarith)
    have hi := u.mpr (by linarith)
    have lo := lt_of_not_ge (mt l.mp (by linarith))
    rw [← le_sub_iff_add_le,abs_le]
    exact ⟨lo.le,hi⟩
  intro d s hd hs
  by_cases h : 2*b ≤ |s| + |d|
  · exact test d s h ((square_iff _ _ _).mp hs)
  have hn : |d| - 2*b < 0 := by linarith [abs_nonneg s]
  have t := test d (|d|-2*b) (by rw [abs_of_neg hn]; linarith)
    (by rw [abs_of_neg hn]; linarith)
  have he : |d| - 2*b ≤ s := by linarith [neg_le_abs s]
  exact iff_of_true ((t.mpr (by linarith)).trans he) (by linarith)

open private rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

variable {b r : ℝ}

structure Profile (b : ℝ) where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  bound : ∀ d, |d| < b → |g d| + |d| ≤ 2*b
  tail : ∀ d, b ≤ |d| → g d = -|d|

theorem profile :
    ∃ b : ℝ, R.support < b ∧ b < R.radius ∧ ∃ A : Profile b,
      ∀ d s, point d s ∈ square R.radius →
        (point d s ∈ R.domain ↔ A.g d ≤ s) := by
  obtain ⟨b,sb,br,hf⟩ := support_bound R
  have hb := R.pos.trans sb
  obtain ⟨hc,ht⟩ := graph_control R hb br hf
  let g := fun d : ℝ => if |d| < b then R.graph d else -|d|
  have eq (d : ℝ) (h : |d| < R.radius) : g d = R.graph d := by
    unfold g
    split
    · rfl
    next hd =>
      have t := ht d (-|d|) (le_of_not_gt hd) (by
        rw [square_iff,abs_neg,abs_abs]; linarith)
      refine le_antisymm ?_ (t.mpr le_rfl)
      by_contra! hn
      obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hn
        (show |d| - 2*R.radius < -|d| by linarith))
      obtain ⟨ls,rs⟩ := max_lt_iff.mp hs
      have he := ht d s (le_of_not_gt hd) (by
        rw [square_iff,abs_of_neg (show s < 0 by linarith [abs_nonneg d])]
        linarith)
      exact hs'.not_ge (he.mp ls.le)
  have tail (d : ℝ) (h : b ≤ |d|) : g d = -|d| := ite_eq_right h.not_gt
  have sm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro d
    by_cases h : |d| < R.radius
    · apply R.smooth.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with t ht'
      exact eq t ht'
    have hd : b < |d| := br.trans_le (le_of_not_gt h)
    have hn : d ≠ 0 := abs_pos.mp (hb.trans hd)
    have ha : ContDiffAt ℝ ∞ (fun x : ℝ => -|x|) d := by
      simp_rw [← Real.norm_eq_abs]
      exact (contDiffAt_id.norm ℝ hn).neg
    apply ha.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hd)] with t ht'
    exact tail t ht'.le
  refine ⟨b,sb,br,⟨g,sm,fun d h => ?_,tail⟩,?_⟩
  · rw [eq d (h.trans br)]
    exact hc d h
  intro d s hs
  change _ ↔ g d ≤ s
  rw [domain_iff,and_iff_right hs]
  rcases lt_or_ge |d| b with h|h
  · rw [eq d (h.trans br)]
  rw [tail d h]
  exact ht d s h hs

/-- The normal component of a smooth change which fixes the difference
coordinate. The inverse will follow from the strict derivative bound. -/
structure Slide (r : ℝ) where
  f : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry f)
  pos : ∀ d s, 0 < deriv (f d) s
  fixed : ∀ d s, 2*r ≤ |s| + |d| → f d s = s

namespace Slide
variable (F : Slide r)

lemma mono (d : ℝ) : StrictMono (F.f d) := strictMono_of_deriv_pos (F.pos d)

lemma diff (d s : ℝ) : DifferentiableAt ℝ (F.f d) s := by
  by_contra h
  exact (F.pos d s).ne' (deriv_zero_of_not_differentiableAt h)

lemma onto (d : ℝ) : Function.Surjective (F.f d) := by
  intro y
  let t := |2*r| + |y|
  have ht : 0 ≤ t := by unfold t; positivity
  have h : 2*r ≤ t + |d| := by unfold t; linarith [le_abs_self (2*r),abs_nonneg y,abs_nonneg d]
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -t ≤ t by linarith)
    (show ContinuousOn (F.f d) _ from fun x _ => (F.diff d x).continuousAt.continuousWithinAt)
    (show y ∈ _ by
      rw [F.fixed d t (by rwa [abs_of_nonneg ht]),F.fixed d (-t) (by rwa [abs_neg,abs_of_nonneg ht])]
      exact abs_le.mp (by unfold t; linarith [abs_nonneg (2*r)]))
  exact ⟨s,hs⟩

def inv (d s : ℝ) := (F.onto d s).choose

lemma right (d s : ℝ) : F.f d (F.inv d s) = s := (F.onto d s).choose_spec
lemma left (d s : ℝ) : F.inv d (F.f d s) = s := (F.mono d).injective (F.right _ _)

lemma inverse_smooth : ContDiff ℝ ∞ (Function.uncurry F.inv) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let L := fun p : Plane × ℝ => F.f p.1.1 p.2 - p.1.2
  apply rootSmooth (L := L) isOpen_univ (mem_univ _)
  · exact sub_eq_zero.mpr (F.right _ _)
  · exact ((F.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd).contDiffAt
  · change 0 < deriv (fun y => L (x,y)) (F.inv x.1 x.2)
    rw [show deriv (fun y => L (x,y)) _ = _ from
      ((F.diff x.1 (F.inv x.1 x.2)).hasDerivAt.sub_const x.2).deriv]
    exact F.pos _ _
  filter_upwards with p
  intro y _ h
  exact (F.mono p.1).injective ((F.right _ _).trans (sub_eq_zero.mp h).symm)

def thenSlide (G : Slide r) : Slide r where
  f d s := G.f d (F.f d s)
  smooth := G.smooth.comp (contDiff_fst.prodMk F.smooth)
  pos d s := by
    rw [show deriv (fun t => G.f d (F.f d t)) s = _ from
      ((G.diff d _).hasDerivAt.comp s (F.diff d s).hasDerivAt).deriv]
    exact mul_pos (G.pos _ _) (F.pos _ _)
  fixed d s h := by rw [F.fixed _ _ h,G.fixed _ _ h]

end Slide

namespace Profile
variable (A B : Profile b)

lemma smallStep (η : ContDiffBump (0:ℝ)) (he : η.rOut ≤ r-b)
    (keep : ℝ → ℝ → Prop)
    (away : ∀ d s, keep d s → A.g d = B.g d ∨ η.rOut ≤ |s-A.g d|)
    (small : ∀ d s, |B.g d - A.g d| * |deriv (η : ℝ → ℝ) s| < 1) :
    ∃ F : Slide r, (∀ d, F.f d (A.g d) = B.g d) ∧ ∀ d s, keep d s → F.f d s = s := by
  have sm : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  let f := fun d s : ℝ => s + (B.g d - A.g d) * η (s - A.g d)
  refine ⟨⟨f,?_,?_,?_⟩,?_,?_⟩
  · exact contDiff_snd.add (((B.smooth.sub A.smooth).comp contDiff_fst).mul
      (sm.comp (contDiff_snd.sub (A.smooth.comp contDiff_fst))))
  · intro d s
    have h := ((sm.differentiable (by simp) (s - A.g d)).hasDerivAt.comp s
      ((hasDerivAt_id' s).sub_const (A.g d)))
    have e := ((hasDerivAt_id' s).add (h.const_mul (B.g d - A.g d))).deriv
    rw [show deriv (f d) s = _ from e,mul_one]
    have hu := small d (s-A.g d)
    rw [← abs_mul] at hu
    linarith [(abs_lt.mp hu).1]
  · intro d s hs
    dsimp [f]
    rcases lt_or_ge |d| b with h|h
    · have hz : η (s-A.g d) = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero]
        linarith [η.rOut_pos,A.bound d h,abs_sub_abs_le_abs_sub s (A.g d)])
      rw [hz,mul_zero,add_zero]
    rw [A.tail d h,B.tail d h,sub_self,zero_mul,add_zero]
  · intro d
    change f d (A.g d) = _
    have hz : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
    simp only [f,sub_self,hz,mul_one]
    ring
  intro d s hs
  change f d s = _
  rcases away d s hs with h|h
  · simp [f,h]
  have hz : η (s-A.g d) = 0 := η.zero_of_le_dist (by rwa [Real.dist_eq,sub_zero])
  simp [f,hz]

def blend (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Profile b where
  g d := (1-t)*A.g d + t*B.g d
  smooth := (contDiff_const.mul A.smooth).add (contDiff_const.mul B.smooth)
  bound d h := by
    have ha := A.bound d h
    have hb := B.bound d h
    have hl := abs_add_le ((1-t)*A.g d) (t*B.g d)
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hl
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hb ht.1]
  tail d h := by rw [A.tail d h,B.tail d h]; ring

theorem transportNear (hb : 0 < b) {δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r-b)
    (keep : ℝ → ℝ → Prop)
    (away : ∀ d s, keep d s → A.g d = B.g d ∨
      ∀ t (ht : t ∈ Icc (0:ℝ) 1), δ ≤ |s - (A.blend B t ht).g d|) :
    ∃ F : Slide r, (∀ d, F.f d (A.g d) = B.g d) ∧ ∀ d s, keep d s → F.f d s = s := by
  let η : ContDiffBump (0:ℝ) := ⟨δ/2,δ,by linarith,by linarith⟩
  have sm : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  obtain ⟨M,hM⟩ := η.hasCompactSupport.deriv.exists_bound_of_continuous
    (sm.continuous_deriv (by simp))
  have hm := (norm_nonneg _).trans (hM 0)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*b*M)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have aux (i : ℕ) (hi : i ≤ N) : (i:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hi)⟩
  have go (i : ℕ) (hi : i ≤ N) :
      ∃ F : Slide r, (∀ d, F.f d (A.g d) = (A.blend B _ (aux i hi)).g d) ∧
        ∀ d s, keep d s → F.f d s = s := by
    induction i with
    | zero =>
      refine ⟨⟨fun _ s => s,contDiff_snd,fun _ s => ?_,fun _ _ _ => rfl⟩,?_,fun _ _ _ => rfl⟩
      · simp
      intro d
      simp [blend]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨F,hF,hfix⟩ := ih hi'
      let C := A.blend B _ (aux i hi')
      let D := A.blend B _ (aux (i+1) hi)
      have hsmall (d s : ℝ) : |D.g d - C.g d| * |deriv (η : ℝ → ℝ) s| < 1 := by
        have e : D.g d - C.g d = (B.g d - A.g d) / N := by
          simp only [D,C,blend,Nat.cast_add,Nat.cast_one]
          ring
        have h : |B.g d - A.g d| ≤ 4*b := by
          rcases lt_or_ge |d| b with hd|hd
          · exact (abs_sub _ _).trans (by linarith [A.bound d hd,B.bound d hd,abs_nonneg d])
          rw [A.tail d hd,B.tail d hd,sub_self,abs_zero]
          positivity
        have hs := hM s
        rw [Real.norm_eq_abs] at hs
        rw [e,abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_lt_one hn]
        exact (mul_le_mul h hs (abs_nonneg _) (by positivity)).trans_lt hN
      have hoff (d s : ℝ) (h : keep d s) : C.g d = D.g d ∨ η.rOut ≤ |s-C.g d| := by
        rcases away d s h with he|ht
        · left
          simp only [C,D,blend,he]
          ring
        exact .inr (ht _ (aux i hi'))
      obtain ⟨G,hG,hg⟩ := C.smallStep D η hr keep hoff hsmall
      refine ⟨F.thenSlide G,fun d => ?_,fun d s h => ?_⟩
      change G.f d (F.f d (A.g d)) = D.g d
      rw [hF]
      exact hG d
      change G.f d (F.f d s) = s
      rw [hfix d s h,hg d s h]
  obtain ⟨F,hF,hfix⟩ := go N le_rfl
  exact ⟨F,(fun d => by simpa [blend,div_self hn.ne'] using hF d),hfix⟩

theorem transport (hb : 0 < b) (br : b < r) :
    ∃ F : Slide r, ∀ d, F.f d (A.g d) = B.g d := by
  obtain ⟨F,hF,_⟩ := A.transportNear B hb (sub_pos.mpr br) (r := r) le_rfl
    (fun _ _ => False) (fun _ _ h => h.elim)
  exact ⟨F,hF⟩
end Profile

namespace Slide
variable (F : Slide r)

def action (x : Plane) : Plane := point (x.1-x.2) (F.f (x.1-x.2) (x.1+x.2))
def undo (x : Plane) : Plane := point (x.1-x.2) (F.inv (x.1-x.2) (x.1+x.2))

lemma coords (d s : ℝ) :
    (point d s).1 - (point d s).2 = d ∧ (point d s).1 + (point d s).2 = s := by
  unfold point
  constructor <;> dsimp <;> ring

lemma reconstruct (x : Plane) : point (x.1-x.2) (x.1+x.2) = x := by
  ext <;> simp [point]

lemma act_point (d s : ℝ) : F.action (point d s) = point d (F.f d s) := by
  rw [action,(coords d s).1,(coords d s).2]

lemma undo_point (d s : ℝ) : F.undo (point d s) = point d (F.inv d s) := by
  rw [undo,(coords d s).1,(coords d s).2]

lemma smooth_action : ContDiff ℝ ∞ F.action := by
  have h : ContDiff ℝ ∞ (fun x : Plane => F.f (x.1-x.2) (x.1+x.2)) :=
    F.smooth.comp ((contDiff_fst.sub contDiff_snd).prodMk (contDiff_fst.add contDiff_snd))
  unfold action point
  fun_prop

lemma smooth_undo : ContDiff ℝ ∞ F.undo := by
  have h : ContDiff ℝ ∞ (fun x : Plane => F.inv (x.1-x.2) (x.1+x.2)) :=
    F.inverse_smooth.comp ((contDiff_fst.sub contDiff_snd).prodMk (contDiff_fst.add contDiff_snd))
  unfold undo point
  fun_prop

def homeo : Plane ≃ₜ Plane where
  toFun := F.action
  invFun := F.undo
  left_inv x := by rw [action,undo_point,left,reconstruct]
  right_inv x := by rw [undo,act_point,right,reconstruct]
  continuous_toFun := F.smooth_action.continuous
  continuous_invFun := F.smooth_undo.continuous

lemma outside {x : Plane} (h : x ∉ square r) : F.action x = x := by
  rw [← reconstruct x,square_iff] at h
  rw [action,F.fixed _ _ (le_of_not_gt h),reconstruct]

lemma square {t : ℝ} (ht : r ≤ t) (x : Plane) :
    F.action x ∈ HandleData.square t ↔ x ∈ HandleData.square t := by
  have fix (y : Plane) (hy : y ∉ HandleData.square t) : F.action y = y :=
    F.outside fun h => hy ⟨h.1.trans_le ht,h.2.trans_le ht⟩
  constructor
  · intro h
    by_contra hx
    exact hx (fix x hx ▸ h)
  intro hx
  by_contra h
  have he : F.action x = x := F.homeo.injective (fix _ h)
  exact h (he.symm ▸ hx)
end Slide

open CancelData (Width)

def model (ρ : DRound.Rounding) (e : Width) (he : 2*e.val ≤ b) : Profile b where
  g d := -(ρ e.val e.property).choose d
  smooth := (ρ e.val e.property).choose_spec.1.neg
  bound d hd := by
    obtain ⟨hl,hu,_,ht⟩ := (ρ e.val e.property).choose_spec.2.2.1 d
    rw [abs_neg,abs_of_nonneg ((abs_nonneg d).trans hl)]
    rcases lt_or_ge |d| e.val with h|h
    · linarith [e.property]
    rw [ht h]
    linarith
  tail d hd := congrArg Neg.neg (((ρ e.val e.property).choose_spec.2.2.1 d).2.2.2
    (by linarith [e.property]))

/-- Transport from a smooth maximum to the actual graph, with support
strictly inside the product chart. This does not differentiate change. -/
theorem smooth_transport (ρ : DRound.Rounding) :
    ∃ b c : ℝ, R.support < b ∧ b < c ∧ c < R.radius ∧
    ∀ e : Width, 2*e.val ≤ b → ∃ F : Slide c,
      (∀ x : Plane, F.action x ∈ R.domain ↔ x ∈ square R.radius ∧
        0 ≤ CancelData.M ρ e x.1 x.2) ∧
      (∀ x : Plane, x ∈ square R.radius →
        (R.graph ((F.action x).1 - (F.action x).2) = (F.action x).1 + (F.action x).2 ↔
        CancelData.M ρ e x.1 x.2 = 0)) := by
  obtain ⟨b,sb,br,A,ha⟩ := profile R
  obtain ⟨c,bc,cr⟩ := exists_between br
  refine ⟨b,c,sb,bc,cr,fun e he => ?_⟩
  let B := model ρ e he
  obtain ⟨F,hF⟩ := B.transport A (R.pos.trans sb) bc
  have model_test (x : Plane) :
      (B.g (x.1-x.2) ≤ x.1+x.2 ↔ 0 ≤ CancelData.M ρ e x.1 x.2) ∧
      (B.g (x.1-x.2) = x.1+x.2 ↔ CancelData.M ρ e x.1 x.2 = 0) := by
    simp only [B,model,CancelData.M,DRound.smoothMax]
    constructor <;> constructor <;> intro <;> linarith
  have compare (d s : ℝ) (hs : point d s ∈ square R.radius) :
      R.graph d ≤ s ↔ A.g d ≤ s := by
    rw [← ha d s hs,domain_iff,and_iff_right hs]
  refine ⟨F,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ square R.radius
    · have hs := (F.square cr.le x).mpr hx
      rw [and_iff_right hx,Slide.action,ha _ _ hs,← hF,(F.mono _).le_iff_le,(model_test x).1]
    have hn := mt (F.square cr.le x).mp hx
    rw [R.shape,mem_ofPred_eq]
    exact iff_of_false (fun h => hn h.1) (fun h => hx h.1)
  have hs := (F.square cr.le x).mpr hx
  let d := x.1-x.2
  let s := F.f d (x.1+x.2)
  change point d s ∈ square R.radius at hs
  have eq : R.graph d = s ↔ A.g d = s := by
    have hnear : ∀ᶠ t in 𝓝 s, R.graph d ≤ t ↔ A.g d ≤ t := by
      rw [square_iff] at hs
      filter_upwards [(continuous_abs.add continuous_const).continuousAt.eventually
        (gt_mem_nhds hs)] with t ht
      exact compare d t ((square_iff _ _ _).mpr ht)
    have aux (g h : ℝ) (hg : g = s) (hh : ∀ᶠ t in 𝓝 s, g ≤ t ↔ h ≤ t) : h = s := by
      refine le_antisymm (hh.self_of_nhds.mp hg.le) (le_of_not_gt fun lt => ?_)
      obtain ⟨t,ht,ht',ht''⟩ := ((show ∀ᶠ t in 𝓝[<] s, t < s from self_mem_nhdsWithin).and
        (((eventually_gt_nhds lt).and hh).filter_mono nhdsWithin_le_nhds)).exists
      exact ht.not_ge (hg ▸ (ht''.mpr ht'.le))
    exact ⟨fun h => aux _ _ h hnear,fun h => aux _ _ h (hnear.mono fun _ ht => ht.symm)⟩
  rw [Slide.action,(Slide.coords _ _).1,(Slide.coords _ _).2]
  change R.graph d = s ↔ _
  rw [eq,← hF]
  exact (F.mono d).injective.eq_iff.trans (model_test x).2


open Surgery.TraceCharts.Prepared (smoothSubstitution)

def rounded (ρ : DRound.Rounding) (e : Width) (r : ℝ) : Set Plane :=
  {x | x ∈ square r ∧ 0 ≤ CancelData.M ρ e x.1 x.2}

structure Transport (ρ : DRound.Rounding) (e : Width) (c : ℝ) where
  F : Slide c
  domain : ∀ x : Plane, F.action x ∈ R.domain ↔ x ∈ rounded ρ e R.radius
  face : ∀ x : Plane, x ∈ square R.radius →
    (R.graph ((F.action x).1 - (F.action x).2) = (F.action x).1 + (F.action x).2 ↔
    CancelData.M ρ e x.1 x.2 = 0)

namespace Transport
variable {R} {ρ : DRound.Rounding} {e : Width} {c : ℝ} (T : Transport R ρ e c)

def plane : rounded ρ e R.radius ≃ₜ R.domain :=
  T.F.homeo.subtype (fun x => (T.domain x).symm)

def product : (Rim k q × rounded ρ e R.radius) ≃ₜ (Rim k q × R.domain) :=
  (Homeomorph.refl _).prodCongr T.plane

def chart : Rim k q × rounded ρ e R.radius → Y.X := R.chart ∘ T.product

lemma chart_range : range T.chart = range R.chart :=
  T.product.surjective.range_comp _

lemma chart_product :
    openProduct (seamPlots k q (rounded ρ e R.radius)) (charts Y.smooth) T.chart := by
  refine ⟨R.product.1.comp T.product.isOpenEmbedding,fun z m s f x hx => ?_⟩
  change _ ↔ charts Y.smooth s (R.chart ∘ (T.product ∘ f)) x
  refine Iff.trans ?_ (R.product.2 _ m s (T.product ∘ f) x (congrArg T.product hx))
  let i := fun p : Rim k q × rounded ρ e R.radius => (p.1.1.val,p.1.2.val,p.2.val)
  change ambient i s f x ↔
    ambient (fun p => ((i p).1,(i p).2.1,T.F.action (i p).2.2)) s f x
  constructor
  · intro h
    exact smoothSubstitution h (g := fun p => (p.1,p.2.1,T.F.action p.2.2))
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (T.F.smooth_action.comp contDiff_snd.snd)))
  intro h
  have hi := smoothSubstitution h (g := fun p => (p.1,p.2.1,T.F.undo p.2.2))
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (T.F.smooth_undo.comp contDiff_snd.snd)))
  have eq (x : Plane) : T.F.undo (T.F.action x) = x := T.F.homeo.left_inv x
  simpa only [Function.comp_def,eq,Prod.mk.eta] using hi

lemma chart_fixed (hsc : R.support ≤ c) (z : Rim k q) (x : rounded ρ e R.radius)
    (hx : x.val ∉ square c) (ha : x.val ∈ angle R.radius) :
    T.chart (z,x) = R.chart (z,R.change ⟨x.val,ha⟩) := by
  change R.chart (z,T.plane x) = _
  have h : T.plane x = R.change ⟨x.val,ha⟩ := by
    apply Subtype.ext
    exact (T.F.outside hx).trans (R.fixed ⟨x.val,ha⟩ (fun h => hx
      ⟨h.1.trans_le hsc,h.2.trans_le hsc⟩)).symm
  rw [h]

lemma old (hsc : R.support ≤ c) (z : Rim k q) (x : rounded ρ e R.radius)
    (hx : x.val ∉ square c) (hu : 0 ≤ x.val.1) :
    T.chart (z,x) = P.old (R.left (z,⟨x.val,x.property.1,hu⟩)) := by
  rw [R.oldChart]
  exact T.chart_fixed hsc z x hx ⟨x.property.1,.inl hu⟩

lemma block (hsc : R.support ≤ c) (z : Rim k q) (x : rounded ρ e R.radius)
    (hx : x.val ∉ square c) (hu : x.val.1 ≤ 0) (hv : 0 ≤ x.val.2) :
    T.chart (z,x) = P.block (R.right (z,⟨x.val,x.property.1,hu,hv⟩)) := by
  rw [R.blockChart]
  exact T.chart_fixed hsc z x hx ⟨x.property.1,.inr hv⟩

end Transport

theorem transports (ρ : DRound.Rounding) :
    ∃ b c : ℝ, R.support < b ∧ b < c ∧ c < R.radius ∧
      ∀ e : Width, 2*e.val ≤ b → Nonempty (Transport R ρ e c) := by
  obtain ⟨b,c,hb,hc,hr,h⟩ := smooth_transport R ρ
  refine ⟨b,c,hb,hc,hr,fun e he => ?_⟩
  obtain ⟨F,hd,hf⟩ := h e he
  exact ⟨F,hd,hf⟩


lemma profile_band (ρ : DRound.Rounding) (w e : Width) (hw : e.val ≤ w.val)
    (d : ℝ) (hd : |d| ≤ w.val) :
    let A := model ρ e (b := 2*w.val) (by linarith)
    d - 2*w.val ≤ A.g d ∧ A.g d ≤ -d := by
  let φ := (ρ e.val e.property).choose
  have h := (ρ e.val e.property).choose_spec
  have he : φ w.val = w.val := by
    rw [show φ w.val = |w.val| from (h.2.2.1 _).2.2.2 (hw.trans (le_abs_self _)),
      abs_of_pos w.property]
  have hl : dist (φ d) (φ w.val) ≤ (↑(1 : NNReal) : ℝ) * dist d w.val :=
    h.2.1.dist_le_mul _ _
  rw [he,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
    abs_of_nonpos (show d - w.val ≤ 0 by linarith [le_abs_self d])] at hl
  have hφ : |d| ≤ φ d := (h.2.2.1 d).1
  change d - 2*w.val ≤ -φ d ∧ -φ d ≤ -d
  constructor <;> linarith [(abs_le.mp hl).2,le_abs_self d]

/-- The width chosen in Prepared is independent of the step's chart.
Shrink it first, keeping the longitudinal coordinate and both tails of
the marked boundary. -/
theorem shrinkNear (ρ : DRound.Rounding) (w e : Width) (hw : e.val ≤ w.val)
    {δ : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w.val) :
    ∃ F : Slide (3*w.val), ∀ x : Plane,
      (0 ≤ CancelData.M ρ w x.1 x.2 ↔ 0 ≤ CancelData.M ρ e (F.action x).1 (F.action x).2) ∧
      (CancelData.M ρ w x.1 x.2 = 0 ↔ CancelData.M ρ e (F.action x).1 (F.action x).2 = 0) ∧
      (F.action x).1 - (F.action x).2 = x.1 - x.2 ∧
      ((w.val ≤ |x.1-x.2| ∨ δ ≤ x.1 ∨ δ ≤ -w.val - x.2) → F.action x = x) := by
  let A := model ρ w (b := 2*w.val) le_rfl
  let B := model ρ e (b := 2*w.val) (by linarith)
  let keep := fun d s : ℝ => w.val ≤ |d| ∨ δ ≤ (s+d)/2 ∨ δ ≤ -w.val - (s-d)/2
  have away (d s : ℝ) (h : keep d s) : A.g d = B.g d ∨
      ∀ t (ht : t ∈ Icc (0:ℝ) 1), δ ≤ |s - (A.blend B t ht).g d| := by
    rcases le_or_gt w.val |d| with hd|hd
    · left
      simp only [A,B,model,((ρ w.val w.property).choose_spec.2.2.1 d).2.2.2 hd,
        ((ρ e.val e.property).choose_spec.2.2.1 d).2.2.2 (hw.trans hd)]
    right
    intro t ht
    have ha : d - 2*w.val ≤ A.g d ∧ A.g d ≤ -d := profile_band ρ w w le_rfl d hd.le
    have hb : d - 2*w.val ≤ B.g d ∧ B.g d ≤ -d := profile_band ρ w e hw d hd.le
    have ht' := sub_nonneg.mpr ht.2
    have hu : (A.blend B t ht).g d ≤ -d := by
      simp only [Profile.blend]
      linarith [mul_le_mul_of_nonneg_left ha.2 ht',mul_le_mul_of_nonneg_left hb.2 ht.1]
    have hl : d - 2*w.val ≤ (A.blend B t ht).g d := by
      simp only [Profile.blend]
      linarith [mul_le_mul_of_nonneg_left ha.1 ht',mul_le_mul_of_nonneg_left hb.1 ht.1]
    rcases h with h|h|h
    · exact (hd.not_ge h).elim
    · exact le_trans (by linarith : δ ≤ s - (A.blend B t ht).g d) (le_abs_self _)
    exact le_trans (by linarith : δ ≤ -(s - (A.blend B t ht).g d)) (neg_le_abs _)
  obtain ⟨F,hF,hfix⟩ := A.transportNear B (r := 3*w.val) (by linarith [w.property])
    hδ (by linarith) keep away
  refine ⟨F,fun x => ?_⟩
  let d := x.1-x.2
  let s := x.1+x.2
  have h₁ : (0 ≤ CancelData.M ρ w x.1 x.2 ↔ A.g d ≤ s) ∧
      (CancelData.M ρ w x.1 x.2 = 0 ↔ A.g d = s) := by
    simp only [CancelData.M,DRound.smoothMax,A,model,d,s]
    constructor <;> constructor <;> intro <;> linarith
  have hd : (F.action x).1 - (F.action x).2 = d := (Slide.coords d _).1
  have hs : (F.action x).1 + (F.action x).2 = F.f d s := (Slide.coords d _).2
  have h₂ : (0 ≤ CancelData.M ρ e (F.action x).1 (F.action x).2 ↔ B.g d ≤ F.f d s) ∧
      (CancelData.M ρ e (F.action x).1 (F.action x).2 = 0 ↔ B.g d = F.f d s) := by
    simp only [CancelData.M,DRound.smoothMax,B,model,hd,hs]
    constructor <;> constructor <;> intro <;> linarith
  refine ⟨?_,?_,hd,fun ht => ?_⟩
  · rw [h₁.1,h₂.1,← hF,(F.mono d).le_iff_le]
  · rw [h₁.2,h₂.2,← hF,(F.mono d).injective.eq_iff]
  have hk : keep d s := by
    unfold keep d s
    rw [show (x.1+x.2+(x.1-x.2))/2 = x.1 by ring,
      show (x.1+x.2-(x.1-x.2))/2 = x.2 by ring]
    exact ht
  change point d (F.f d s) = x
  rw [hfix _ _ hk]
  exact Slide.reconstruct x

theorem shrink (ρ : DRound.Rounding) (w e : Width) (hw : e.val ≤ w.val) :
    ∃ F : Slide (3*w.val), ∀ x : Plane,
      (0 ≤ CancelData.M ρ w x.1 x.2 ↔ 0 ≤ CancelData.M ρ e (F.action x).1 (F.action x).2) ∧
      (CancelData.M ρ w x.1 x.2 = 0 ↔ CancelData.M ρ e (F.action x).1 (F.action x).2 = 0) ∧
      (F.action x).1 - (F.action x).2 = x.1 - x.2 ∧
      (CancelData.M ρ w x.1 x.2 = 0 → w.val ≤ |x.1-x.2| → F.action x = x) := by
  obtain ⟨F,h⟩ := shrinkNear ρ w e hw w.property le_rfl
  exact ⟨F,fun x => ⟨(h x).1,(h x).2.1,(h x).2.2.1,fun _ h' => (h x).2.2.2 (.inl h')⟩⟩
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.FaceTest
open HandleData SurgeryData SmoothManifolds InteriorInverse Set Topology Filter
universe u
local notation "E" => ModelData.Euclidean
variable {d k q : ℕ} {X : Type u} [TopologicalSpace X]

lemma interior_image (e : OpenPartialHomeomorph X (E (d+1))) {x : X}
    (hx : x ∈ e.source) {U : Set X} (hu : U ∈ 𝓝 x) {f : X → E (d+1)}
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    f x ∈ interior (f '' U) := by
  let D := e.target ∩ e.symm ⁻¹' interior U
  have hd : IsOpen D := e.isOpen_inter_preimage_symm isOpen_interior
  let g : D → E (d+1) := fun y => f (e.symm y.val)
  have hg : Continuous g := hf.comp_continuous
    (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property.1))
    (fun y => interior_subset y.property.2)
  have ig : Function.Injective g := by
    intro y z h
    exact Subtype.ext (e.symm.injOn y.property.1 z.property.1
      (hi (interior_subset y.property.2) (interior_subset z.property.2) h))
  let t : V (d+1) ≃ₜ E (d+1) :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : V (d+1) ≃L[ℝ] E (d+1)).toHomeomorph
  let j : (t ⁻¹' D) ≃ₜ D := t.subtype (fun _ => Iff.rfl)
  have ho := (P202.InvarianceDomain.isOpenMap_injection d _ (hd.preimage t.continuous)
    (t.symm ∘ g ∘ j) (t.symm.continuous.comp (hg.comp j.continuous))
    (t.symm.injective.comp (ig.comp j.injective))).isOpen_range
  have h : IsOpen (range g) := by
    have eq : t ⁻¹' range g = range (t.symm ∘ g ∘ j) := by
      ext y
      constructor
      · rintro ⟨z,hz⟩
        refine ⟨j.symm z,?_⟩
        simp only [Function.comp_apply,j.apply_symm_apply,hz,t.symm_apply_apply]
      rintro ⟨z,rfl⟩
      exact ⟨j z,(t.apply_symm_apply _).symm⟩
    exact t.isQuotientMap.isOpen_preimage.mp (eq.symm ▸ ho)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (h.mem_nhds ?_) ?_)
  · refine ⟨⟨e x,e.map_source hx,show e.symm (e x) ∈ interior U by
      rw [e.left_inv hx]; exact mem_interior_iff_mem_nhds.mpr hu⟩,?_⟩
    exact congrArg f (e.left_inv hx)
  rintro _ ⟨y,rfl⟩
  exact ⟨_,interior_subset y.property.2,rfl⟩

variable {Y : Body.{u} (d+1)} {S : Set X} {j : S → Y.X}

/-- An open embedding identifies the entire frontier with the intrinsic
boundary. Only the ambient space on the source side needs a full chart. -/
theorem face (hj : IsOpenEmbedding j) (z : S)
    (e : OpenPartialHomeomorph X (E (d+1))) (hz : z.val ∈ e.source) :
    j z ∈ boundary Y.smooth ↔ z.val ∈ frontier S := by
  rw [mem_frontier_iff_notMem_interior z.property]
  constructor
  · rintro ⟨c,hc,hx,hb⟩ h
    let g := Function.extend (@Subtype.val X (· ∈ S)) j (fun _ => j z)
    have eg (y : S) : g y.val = j y := Subtype.val_injective.extend_apply j _ y
    have cg : ContinuousOn g S := continuousOn_iff_continuous_domRestrict.mpr
      (show Continuous (S.domRestrict g) from hj.continuous.congr (fun y => (eg y).symm))
    have ig : InjOn g S := by
      intro x hx y hy eq
      exact congrArg Subtype.val (hj.injective
        ((eg ⟨x,hx⟩).symm.trans (eq.trans (eg ⟨y,hy⟩))))
    let U := S ∩ g ⁻¹' c.source
    have hu : U ∈ 𝓝 z.val := inter_mem (mem_interior_iff_mem_nhds.mp h)
      ((cg.continuousAt (mem_interior_iff_mem_nhds.mp h)).preimage_mem_nhds
        (c.open_source.mem_nhds (by rwa [eg])))
    let f := fun x => (c (g x)).val
    have cf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn
      (c.continuousOn.comp (cg.mono inter_subset_left) (fun _ h => h.2))
    have fi : InjOn f U := fun _ ha _ hb h =>
      ig ha.1 hb.1 (c.injOn ha.2 hb.2 (Subtype.ext h))
    have hsub : f '' U ⊆ ModelData.modelSet (d+1) Y.kind := by
      rintro _ ⟨x,_,rfl⟩
      exact (c (g x)).property
    apply (mem_modelFace_iff_not_mem_interior _).mp hb
    rw [← eg]
    exact interior_mono hsub (interior_image e hz hu cf fi)
  intro h
  by_contra hn
  obtain ⟨c,hc,hx⟩ := Y.smooth.smoothStructure.property.1.1 (j z)
  have ha : j z ∈ (ambientChart c).source :=
    ⟨hx,not_not.mp fun hh => hn ⟨c,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr hh⟩⟩
  let : Nonempty S := ⟨z⟩
  let J := hj.toOpenPartialHomeomorph j
  let a := J.trans (ambientChart c)
  have hza : z ∈ a.source := ⟨mem_univ _,ha⟩
  let U := (Subtype.val : S → X) ⁻¹' e.source
  have hu : U ∈ 𝓝 z := (e.open_source.preimage continuous_subtype_val).mem_nhds hz
  have cf : ContinuousOn (e ∘ (Subtype.val : S → X)) U :=
    e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have fi : InjOn (e ∘ (Subtype.val : S → X)) U :=
    fun _ h₁ _ h₂ he => Subtype.ext (e.injOn h₁ h₂ he)
  have hi := interior_image a hza hu cf fi
  apply h
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [e.open_source.mem_nhds hz,
    (e.continuousAt hz).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)] with y hy he
  obtain ⟨t,ht,eq⟩ := he
  exact (e.injOn ht hy eq) ▸ t.property

variable [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  {p : Prepared J N} {B : PlaneChart p} {w : B.WidthChoice}
  (G : UnionSpace w.transition)

lemma chart_exists (z : G.Z) :
    ∃ e : OpenPartialHomeomorph G.Z (E (d+1)), z ∈ e.source := by
  rcases G.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
  · obtain ⟨c,hc,hx⟩ := L.smooth.smoothStructure.property.1.1 x.1
    have ha : x.1 ∈ (ambientChart c).source :=
      ⟨hx,not_not.mp fun hn => L.closed.2.subset
        (show x.1 ∈ boundary L.smooth from
          ⟨c,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩)⟩
    let : Nonempty (Ioo (-w.ε) w.ε) := ⟨x.2⟩
    let t := (isOpen_Ioo (a := -w.ε) (b := w.ε)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    let f : (E d × ℝ) ≃L[ℝ] E (d+1) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    have hs : G.old x ∈ (oldRead G).source := G.oldOpen.toOpenPartialHomeomorph _ |>.map_source
      (show x ∈ univ from mem_univ _)
    have he : oldRead G (G.old x) = x :=
      (G.oldOpen.toOpenPartialHomeomorph _).left_inv (mem_univ _)
    refine ⟨((oldRead G).trans ((ambientChart c).prod t)).trans
      f.toHomeomorph.toOpenPartialHomeomorph,⟨hs,?_⟩,mem_univ _⟩
    change oldRead G (G.old x) ∈ ((ambientChart c).prod t).source
    rw [he]
    exact ⟨ha,mem_univ _⟩
  let f : CancelData.Point k q ≃L[ℝ] E (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [CancelData.Point,V,Module.finrank_prod]
      have := a.dim
      omega)
  have hs : G.chart x ∈ (modelRead G).source :=
    (G.chartOpen.toOpenPartialHomeomorph _).map_source (mem_univ _)
  exact ⟨((modelRead G).trans w.mainOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph).trans
    f.toHomeomorph.toOpenPartialHomeomorph,⟨hs,mem_univ _⟩,mem_univ _⟩

theorem first_face {put : G.Z → Y.X}
    (hj : IsOpenEmbedding ((Domain.first G).domRestrict put)) :
    ∀ z ∈ Domain.first G, put z ∈ boundary Y.smooth ↔ z ∈ frontier (Domain.first G) := by
  intro z hz
  obtain ⟨e,he⟩ := chart_exists G z
  exact face (Y := Y) hj ⟨z,hz⟩ e he

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.FaceTest

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Inner
open HandleData SurgeryData CancelData FirstChart Seam
open scoped ContDiff
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q]

/-- The branch of the normal coordinate chart facing the second handle.
Recover the radial variable while holding the Cartesian label fixed. -/
def rad (z : V q) (a : Plane) := 3 - Real.sqrt (1 - ‖z‖^2 - a.2) + a.1

def replace (x : Point k q) (a : Plane) : Point k q :=
  ((Real.sqrt (rad x.2.2 a) / ‖x.1‖) • x.1,-a.1,x.2.2)

omit [NeZero q] in
lemma positive {z : V q} {a : Plane} (hz : ‖z‖ < 1/3) (ha : a ∈ square (1/4)) :
    0 < 1 - ‖z‖^2 - a.2 ∧ 0 < rad z a := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha.2
  have h : 0 < 1 - ‖z‖^2 - a.2 := by nlinarith [norm_nonneg z]
  refine ⟨h,?_⟩
  unfold rad
  have ht : Real.sqrt (1 - ‖z‖^2 - a.2) < 2 := by
    nlinarith [Real.sq_sqrt h.le,sq_nonneg ‖z‖]
  linarith [(abs_lt.mp ha.1).1]

lemma original {x : Point k q} (hy : Y x ≤ 3) :
    rad x.2.2 (normals x) = ‖x.1‖^2 := by
  have h : 1 - ‖x.2.2‖^2 - P x = (3-Y x)^2 := by unfold P; ring
  simp only [rad,normals,h,Real.sqrt_sq (sub_nonneg.mpr hy)]
  unfold Y
  ring

def patch : Set (Point k q) :=
  {x | ‖x.2.2‖ < 1/3 ∧ Y x ≤ 3 ∧ normals x ∈ square (1/4)}

lemma nonzero {x : Point k q} (hx : x ∈ patch) : x.1 ≠ 0 := by
  have h := (positive hx.1 hx.2.2).2
  rw [original hx.2.1] at h
  intro he
  simp [he] at h

lemma self {x : Point k q} (hx : x ∈ patch) : replace x (normals x) = x := by
  rw [replace,original hx.2.1,Real.sqrt_sq (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (nonzero hx)),one_smul]
  simp [normals]

lemma read {x : Point k q} (hx : x ∈ patch) {a : Plane} (ha : a ∈ square (1/4)) :
    normals (replace x a) = a ∧ replace x a ∈ patch ∧
      ∃ t : ℝ, 0 < t ∧ (replace x a).1 = t • x.1 := by
  obtain ⟨h,h'⟩ := positive hx.1 ha
  have ht := norm_pos_iff.mpr (nonzero hx)
  have hr := div_pos (Real.sqrt_pos.mpr h') ht
  have hn : ‖(replace x a).1‖^2 = rad x.2.2 a := by
    simp only [replace,norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ ht.ne',
      Real.sq_sqrt h'.le]
  have hy : Y (replace x a) = 3 - Real.sqrt (1 - ‖x.2.2‖^2 - a.2) := by
    rw [Y,hn]
    simp [rad,replace]
  have he : normals (replace x a) = a := by
    refine Prod.ext (neg_neg _) ?_
    change P (replace x a) = _
    rw [P,hy]
    change 1 - _ - ‖x.2.2‖^2 = _
    nlinarith [Real.sq_sqrt h.le]
  exact ⟨he,⟨hx.1,by rw [hy]; exact sub_le_self _ (Real.sqrt_nonneg _),by rw [he]; exact ha⟩,
    _,hr,rfl⟩

lemma smooth_replace {x : Point k q} (hx : x ∈ patch) {a : Plane}
    (ha : a ∈ square (1/4)) :
    ContDiffAt ℝ ∞ (Function.uncurry (@replace k q)) (x,a) := by
  obtain ⟨h,h'⟩ := positive hx.1 ha
  have hu : ContDiffAt ℝ ∞ (fun y : Point k q × Plane => 1 - ‖y.1.2.2‖^2 - y.2.2) (x,a) :=
    (contDiffAt_const.sub (contDiffAt_fst.snd.snd.norm_sq ℝ)).sub contDiffAt_snd.snd
  have hr : ContDiffAt ℝ ∞ (fun y : Point k q × Plane => rad y.1.2.2 y.2) (x,a) :=
    (contDiffAt_const.sub (hu.sqrt h.ne')).add contDiffAt_snd.fst
  have hn := nonzero hx
  exact (((hr.sqrt h'.ne').div (contDiffAt_fst.fst.norm ℝ hn)
    (norm_ne_zero_iff.mpr hn)).smul contDiffAt_fst.fst).prodMk
      (contDiffAt_snd.fst.neg.prodMk contDiffAt_fst.snd.snd)

variable {L M₀ : Closed.{u} d} {a : Framing L k (q+1)} {N : Framing M₀ (k+1) q}
  {J : Replacement a M₀} {p : Prepared J N}

lemma axial {x : Point k q} (hx : x ∈ patch) {b : Plane} (hb : b ∈ square (1/4))
    (hd : b.1 - b.2 = -x.2.1 - P x) (y : M₀.X) :
    p.axial (replace x b) y ↔ p.axial x y := by
  obtain ⟨he,_,t,ht,het⟩ := read hx hb
  have eq : -(replace x b).2.1 - P (replace x b) = -x.2.1 - P x :=
    (congrArg (fun a : Plane => a.1-a.2) he).trans hd
  constructor
  · rintro ⟨v,hv,hr,hs,hl,⟨s,h,es⟩,hh⟩
    refine ⟨v,hv,hr,hs,hl,⟨s*t,mul_pos h ht,?_⟩,hh.trans eq⟩
    rw [es,het,smul_smul]
  rintro ⟨v,hv,hr,hs,hl,⟨s,h,es⟩,hh⟩
  refine ⟨v,hv,hr,hs,hl,⟨s/t,div_pos h ht,?_⟩,hh.trans eq.symm⟩
  rw [es,het,smul_smul,div_mul_cancel₀ _ ht.ne']


lemma undo {x : Point k q} (hx : x ∈ patch) {b : Plane} (hb : b ∈ square (1/4)) :
    replace (replace x b) (normals x) = x := by
  obtain ⟨_,_,t,ht,het⟩ := read hx hb
  have hn := norm_ne_zero_iff.mpr (nonzero hx)
  change ((Real.sqrt (rad x.2.2 (normals x)) / ‖(replace x b).1‖) • (replace x b).1,
    -(-x.2.1),x.2.2) = x
  rw [het,original hx.2.1,Real.sqrt_sq (norm_nonneg _),
    norm_smul,Real.norm_of_nonneg ht.le,smul_smul,
    show ‖x.1‖ / (t * ‖x.1‖) * t = 1 by field_simp,one_smul]
  rw [neg_neg]

theorem marked_shrink (p : Prepared J N) (e : Width) (he : e.val ≤ p.w.val) :
    ∃ F : Slide (3*p.w.val), ∀ x : Point k q, x ∈ patch →
      let b := F.action (normals x)
      let x' := replace x b
      x' ∈ patch ∧ normals x' = b ∧ replace x' (F.undo (normals x')) = x ∧
      (0 ≤ H p.r p.w x ↔ 0 ≤ H p.r e x') ∧
      (H p.r p.w x = 0 ↔ H p.r e x' = 0) ∧
      (∀ y, p.axial x' y ↔ p.axial x y) ∧
      (H p.r p.w x = 0 → p.w.val ≤ |-x.2.1 - P x| → x' = x) := by
  obtain ⟨F,hF⟩ := shrink p.r p.w e he
  refine ⟨F,fun x hx => ?_⟩
  let b := F.action (normals x)
  have hb : b ∈ square (1/4) :=
    (F.square (by linarith [p.cut,p.small,p.w.property] : 3*p.w.val ≤ 1/4) _).mpr hx.2.2
  obtain ⟨hn,hx',_⟩ := read hx hb
  obtain ⟨h₁,h₂,hd,hfix⟩ := hF (normals x)
  have eq : H p.r e (replace x b) = CancelData.M p.r e b.1 b.2 :=
    congrArg (fun t : Plane => CancelData.M p.r e t.1 t.2) hn
  refine ⟨hx',hn,?_,h₁.trans (by rw [eq]),h₂.trans (by rw [eq]),axial hx hb hd,?_⟩
  · rw [hn,show F.undo b = normals x from F.homeo.left_inv _]
    exact undo hx hb
  intro h ht
  rw [hfix h ht]
  exact self hx
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Inner

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.RimCoordinates
open HandleData FirstChart Set Filter Topology
open CancelData (Point P Y H Width)
open scoped ContDiff
open private rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

/-- Split a change in squared transverse radius between the label and
the axial coordinate. The derivative bound gives invertibility even
when the chosen width is not small relative to a prescribed cutoff. -/
structure Cut where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  low : ∀ t, t ≤ 1/8 → f t = 0
  high : ∀ t, 7/8 ≤ t → f t = 1
  slope : ∀ t, |deriv f t| ≤ 2

def cutoff (ρ : DRound.Rounding) : Cut := by
  let e : Width := ⟨1/8,by norm_num⟩
  let m := CancelData.M ρ e
  have h := (ρ e.val e.property).choose_spec
  have sm : ContDiff ℝ ∞ (Function.uncurry m) := h.2.2.2.1
  have far (x y : ℝ) (hxy : 1/8 ≤ |x-y|) : m x y = max x y :=
    (h.2.2.2.2 x y).2.2.1 hxy
  refine ⟨fun t => 2 * (m t (1/4) - m t (3/4) + 1/2),?_,?_,?_,?_⟩
  · exact contDiff_const.mul (((sm.comp (contDiff_id.prodMk contDiff_const)).sub
      (sm.comp (contDiff_id.prodMk contDiff_const))).add contDiff_const)
  · intro t ht
    rw [far _ _ (by linarith [neg_le_abs (t-1/4)]),far _ _ (by linarith [neg_le_abs (t-3/4)]),
      max_eq_right (by linarith),max_eq_right (by linarith)]
    norm_num
  · intro t ht
    rw [far _ _ (by linarith [le_abs_self (t-1/4)]),far _ _ (by linarith [le_abs_self (t-3/4)]),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  intro t
  have diff (y : ℝ) : DifferentiableAt ℝ (fun x => m x y) t :=
    ((show ContDiff ℝ ∞ (fun x => m x y) from
      sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t
  have bound (y : ℝ) : deriv (fun x => m x y) t ∈ Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb,hc⟩ := (h.2.2.2.2 t y).2.2.2
    exact ⟨ha,by change deriv (fun x => DRound.smoothMax _ x y) t ≤ 1; linarith⟩
  have hd := ((((diff (1/4)).hasDerivAt.sub (diff (3/4)).hasDerivAt).add_const
    (1/2)).const_mul 2).deriv
  erw [hd,abs_le]
  constructor <;> linarith [(bound (1/4)).1,(bound (1/4)).2,(bound (3/4)).1,(bound (3/4)).2]

namespace Cut
variable (C : Cut)

def dual : Cut where
  f t := 1 - C.f (1-t)
  smooth := contDiff_const.sub (C.smooth.comp (contDiff_const.sub contDiff_id))
  low t h := by rw [C.high _ (by linarith),sub_self]
  high t h := by rw [C.low _ (by linarith),sub_zero]
  slope t := by
    have hv := ((C.smooth.differentiable (by simp) (1-t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).const_sub 1
    erw [hv.deriv]
    simpa using C.slope (1-t)

def shift (v t : ℝ) := t - v * C.f t

lemma shift_smooth : ContDiff ℝ ∞ (Function.uncurry C.shift) :=
  contDiff_snd.sub (contDiff_fst.mul (C.smooth.comp contDiff_snd))

lemma shift_pos {v : ℝ} (hv : |v| < 1/4) (t : ℝ) : 0 < deriv (C.shift v) t := by
  have hd := (hasDerivAt_id' t).sub
    ((C.smooth.differentiable (by simp) t).hasDerivAt.const_mul v)
  change 0 < deriv (fun x => x - v*C.f x) t
  erw [hd.deriv]
  have h : |v * deriv C.f t| < 1 := by
    rw [abs_mul]
    nlinarith [C.slope t,abs_nonneg v]
  linarith [le_abs_self (v * deriv C.f t)]

lemma mono {v : ℝ} (hv : |v| < 1/4) : StrictMono (C.shift v) :=
  strictMono_of_deriv_pos (C.shift_pos hv)

@[simp] lemma shift_zero (v : ℝ) : C.shift v 0 = 0 := by
  simp [shift,C.low 0 (by norm_num)]

@[simp] lemma shift_one (v : ℝ) : C.shift v 1 = 1-v := by
  simp [shift,C.high 1 (by norm_num)]

lemma onto (v : ℝ) : Function.Surjective (C.shift v) := by
  intro y
  let a := min y 0
  let b := max (y+v) 1
  have ha : a ≤ 0 := min_le_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have hc : Continuous (C.shift v) := continuous_id.sub (continuous_const.mul C.smooth.continuous)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show a ≤ b by linarith) hc.continuousOn
    (show y ∈ _ by
      simp only [shift,C.low a (by linarith),C.high b (by linarith),mul_zero,sub_zero,mul_one]
      exact ⟨min_le_left _ _,le_sub_iff_add_le.mpr (le_max_left _ _)⟩)
  exact ⟨x,hx⟩

def root (v y : ℝ) := (C.onto v y).choose

@[simp] lemma shift_root (v y : ℝ) : C.shift v (C.root v y) = y :=
  (C.onto v y).choose_spec

lemma root_shift {v : ℝ} (hv : |v| < 1/4) (t : ℝ) :
    C.root v (C.shift v t) = t := (C.mono hv).injective (C.shift_root _ _)

lemma root_smooth {x : Plane} (hv : |x.1| < 1/4) :
    ContDiffAt ℝ ∞ (Function.uncurry C.root) x := by
  let L := fun p : Plane × ℝ => C.shift p.1.1 p.2 - p.1.2
  apply rootSmooth (L := L) isOpen_univ (mem_univ _)
  · exact sub_eq_zero.mpr (C.shift_root _ _)
  · exact ((C.shift_smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub
      contDiff_fst.snd).contDiffAt
  · have diff : DifferentiableAt ℝ (C.shift x.1) (Function.uncurry C.root x) := by
      by_contra h
      exact (C.shift_pos hv _).ne' (deriv_zero_of_not_differentiableAt h)
    rw [show deriv (fun y => L (x,y)) _ = _ from (diff.hasDerivAt.sub_const x.2).deriv]
    exact C.shift_pos hv _
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hv)] with p hp
  intro y _ h
  exact (C.mono hp).injective ((C.shift_root _ _).trans (sub_eq_zero.mp h).symm)

/-- Smooth even at the poles since the cutoff vanishes near zero. -/
def factor (v t : ℝ) := Real.sqrt (1 - v * (C.f t / t))

lemma factor_low {t : ℝ} (ht : t ≤ 1/8) (v : ℝ) : C.factor v t = 1 := by
  simp [factor,C.low t ht]

lemma radicand {v t : ℝ} (hv : |v| < 1/4) (ht : 0 ≤ t) :
    0 < 1 - v * (C.f t / t) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  have he : 0 < C.shift v t := by simpa using C.mono hv h
  rw [← mul_div_assoc,sub_pos,div_lt_one h]
  exact sub_pos.mp he

lemma factor_pos {v t : ℝ} (hv : |v| < 1/4) (ht : 0 ≤ t) : 0 < C.factor v t :=
  Real.sqrt_pos.mpr (C.radicand hv ht)

lemma factor_sq {v t : ℝ} (hv : |v| < 1/4) (ht : 0 ≤ t) :
    C.factor v t ^ 2 * t = C.shift v t := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  rw [factor,Real.sq_sqrt (C.radicand hv ht).le,sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ h.ne']
  rfl

lemma factor_smooth {x : Plane} (hv : |x.1| < 1/4) (ht : 0 ≤ x.2) :
    ContDiffAt ℝ ∞ (Function.uncurry C.factor) x := by
  by_cases h : x.2 < 1/8
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with p hp
    exact C.factor_low hp.le _
  have hn : x.2 ≠ 0 := by linarith
  exact (contDiffAt_const.sub (contDiffAt_fst.mul
    ((C.smooth.comp contDiff_snd).contDiffAt.div contDiffAt_snd hn))).sqrt (C.radicand hv ht).ne'

lemma complementary (v t : ℝ) :
    C.dual.shift v (1-t) = 1 - v - C.shift v t := by
  simp only [shift,dual,sub_sub_cancel]
  ring

variable {q : ℕ} (A : Axes q)

def label (y : V (q+1)) := ‖(A.split y).2‖^2

lemma label_smooth : ContDiff ℝ ∞ (label A) := A.split.contDiff.snd.norm_sq ℝ

def move (v : ℝ) (y : V (q+1)) : V (q+1) :=
  A.split.symm (C.dual.factor v (1-label A y) * (A.split y).1,
    C.factor v (label A y) • (A.split y).2)

def back (v : ℝ) (y : V (q+1)) : V (q+1) :=
  let t := C.root v (label A y)
  A.split.symm ((C.dual.factor v (1-t))⁻¹ * (A.split y).1,
    (C.factor v t)⁻¹ • (A.split y).2)

lemma label_move {v : ℝ} (hv : |v| < 1/4) (y : V (q+1)) :
    label A (C.move A v y) = C.shift v (label A y) := by
  unfold label move
  rw [A.split.apply_symm_apply]
  dsimp
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact C.factor_sq hv (sq_nonneg _)

lemma label_le {y : V (q+1)} (hy : ‖y‖ = 1) : label A y ≤ 1 := by
  unfold label
  nlinarith [A.norm y,sq_nonneg (A.split y).1]

lemma norm_move {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖ = 1) :
    ‖C.move A v y‖^2 = 1-v := by
  have ha : (A.split y).1^2 = 1-label A y := by unfold label; nlinarith [A.norm y]
  rw [A.norm]
  change _ + label A (C.move A v y) = _
  rw [C.label_move A hv]
  simp only [move,A.split.apply_symm_apply,mul_pow,ha,
    C.dual.factor_sq hv (sub_nonneg.mpr (label_le A hy)),C.complementary]
  ring

lemma back_move {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖ = 1) :
    C.back A v (C.move A v y) = y := by
  have hl := (C.factor_pos hv (show 0 ≤ label A y from sq_nonneg _)).ne'
  have hr := (C.dual.factor_pos hv (sub_nonneg.mpr (label_le A hy))).ne'
  simp only [back,C.label_move A hv,C.root_shift hv]
  simp only [move,A.split.apply_symm_apply,
    inv_mul_cancel_left₀ hr,inv_smul_smul₀ hl,Prod.mk.eta,A.split.symm_apply_apply]

lemma root_bounds {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖^2 = 1-v) :
    C.root v (label A y) ∈ Icc (0:ℝ) 1 := by
  constructor <;> rw [← (C.mono hv).le_iff_le,C.shift_root]
  · rw [C.shift_zero]; exact sq_nonneg _
  rw [C.shift_one,← hy,A.norm]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma label_back {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖^2 = 1-v) :
    label A (C.back A v y) = C.root v (label A y) := by
  let t := C.root v (label A y)
  have hp := C.factor_pos hv (C.root_bounds A hv hy).1
  have he : C.factor v t ^ 2 * t = label A y :=
    (C.factor_sq hv (C.root_bounds A hv hy).1).trans (C.shift_root _ _)
  simp only [label,back,A.split.apply_symm_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  change (C.factor v t ^ 2)⁻¹ * label A y = t
  rw [← he,inv_mul_cancel_left₀ (pow_ne_zero 2 hp.ne')]

lemma move_back {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖^2 = 1-v) :
    C.move A v (C.back A v y) = y := by
  obtain ⟨hl,hr⟩ := C.root_bounds A hv hy
  simp only [move,C.label_back A hv hy]
  simp only [back,A.split.apply_symm_apply,
    mul_inv_cancel_left₀ (C.dual.factor_pos hv (sub_nonneg.mpr hr)).ne',
    smul_inv_smul₀ (C.factor_pos hv hl).ne',Prod.mk.eta,A.split.symm_apply_apply]

lemma norm_back {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖^2 = 1-v) :
    ‖C.back A v y‖ = 1 := by
  let t := C.root v (label A y)
  have ht := C.root_bounds A hv hy
  have hp := C.dual.factor_pos hv (sub_nonneg.mpr ht.2)
  have he : C.dual.factor v (1-t) ^ 2 * (1-t) = (A.split y).1^2 := by
    rw [C.dual.factor_sq hv (sub_nonneg.mpr ht.2),C.complementary]
    rw [C.shift_root,← hy,A.norm]
    unfold label
    ring
  have eq : ‖C.back A v y‖^2 = 1 := by
    rw [A.norm]
    change _ + label A (C.back A v y) = _
    rw [C.label_back A hv hy]
    simp only [back,A.split.apply_symm_apply,mul_pow,inv_pow]
    change (C.dual.factor v (1-t) ^ 2)⁻¹ * (A.split y).1^2 + t = 1
    rw [← he,inv_mul_cancel_left₀ (pow_ne_zero 2 hp.ne'),sub_add_cancel]
  nlinarith [norm_nonneg (C.back A v y)]

lemma smooth_move {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖ = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (C.move A)) (v,y) := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × V (q+1) => label A p.2) (v,y) :=
    ((label_smooth A).comp contDiff_snd).contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × V (q+1) => A.split p.2) (v,y) :=
    (A.split.contDiff.comp contDiff_snd).contDiffAt
  have h₁ := C.dual.factor_smooth (x := (v,1-label A y)) hv (sub_nonneg.mpr (label_le A hy))
  have h₂ := C.factor_smooth (x := (v,label A y)) hv (sq_nonneg _)
  exact A.split.symm.contDiff.contDiffAt.comp (v,y)
    (((h₁.comp (g := Function.uncurry C.dual.factor) (v,y) (contDiffAt_fst.prodMk ((contDiffAt_const (c := (1:ℝ))).sub hs))).mul hu.fst).prodMk
      ((h₂.comp (g := Function.uncurry C.factor) (v,y) (contDiffAt_fst.prodMk hs)).smul hu.snd))

lemma smooth_back {v : ℝ} (hv : |v| < 1/4) {y : V (q+1)} (hy : ‖y‖^2 = 1-v) :
    ContDiffAt ℝ ∞ (Function.uncurry (C.back A)) (v,y) := by
  let t := C.root v (label A y)
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × V (q+1) => C.root p.1 (label A p.2)) (v,y) :=
    (C.root_smooth (x := (v,label A y)) hv).comp (g := Function.uncurry C.root) (v,y)
      (contDiffAt_fst.prodMk ((label_smooth A).comp contDiff_snd).contDiffAt)
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × V (q+1) => A.split p.2) (v,y) :=
    (A.split.contDiff.comp contDiff_snd).contDiffAt
  obtain ⟨hl,hr⟩ := C.root_bounds A hv hy
  have h₁ := C.dual.factor_smooth (x := (v,1-t)) hv (sub_nonneg.mpr hr)
  have h₂ := C.factor_smooth (x := (v,t)) hv hl
  have e₁ := (C.dual.factor_pos hv (sub_nonneg.mpr hr)).ne'
  have e₂ := (C.factor_pos hv hl).ne'
  exact A.split.symm.contDiff.contDiffAt.comp (v,y)
    ((((h₁.comp (g := Function.uncurry C.dual.factor) (v,y) (contDiffAt_fst.prodMk ((contDiffAt_const (c := (1:ℝ))).sub hs))).inv e₁).mul hu.fst).prodMk
      (((h₂.comp (g := Function.uncurry C.factor) (v,y) (contDiffAt_fst.prodMk hs)).inv e₂).smul hu.snd))

lemma move_zero (y : V (q+1)) : C.move A 0 y = y := by
  simp [move,factor]

lemma move_label {y : V (q+1)} (hy : label A y ≤ 1/8) (v : ℝ) :
    (A.split (C.move A v y)).2 = (A.split y).2 := by
  simp [move,C.factor_low hy]

lemma back_label {y : V (q+1)} (hy : label A y ≤ 1/8) {v : ℝ} (hv : |v| < 1/4) :
    (A.split (C.back A v y)).2 = (A.split y).2 := by
  have ht : C.root v (label A y) = label A y := by
    have h := C.root_shift hv (label A y)
    simpa only [shift,C.low _ hy,mul_zero,sub_zero] using h
  simp [back,ht,C.factor_low hy]

variable {k : ℕ} [NeZero k] [NeZero q]
abbrev Input (k q : ℕ) := V k × V (q+1) × Plane

def put (w : Input k q) : Point k q :=
  side A (w.1,C.move A w.2.2.2 w.2.1,-w.2.2.1)

def get (x : Point k q) : Input k q :=
  ((recover A x).1,C.back A (P x) (transverse A x),normals x)

def valid (w : Input k q) := ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ w.2.2 ∈ square (1/4)

omit [NeZero k] [NeZero q] in
lemma side_pos {w : Input k q} (hw : valid w) :
    0 < 3 + (A.split (C.move A w.2.2.2 w.2.1)).1 - -w.2.2.1 := by
  have h := C.norm_move A hw.2.2.2 hw.2.1
  have ht : ‖C.move A w.2.2.2 w.2.1‖ < 2 := by
    nlinarith [(abs_lt.mp hw.2.2.2).1]
  linarith [(abs_lt.mp hw.2.2.1).1,firstBound A (C.move A w.2.2.2 w.2.1)]

lemma put_facts {w : Input k q} (hw : valid w) :
    ContDiffAt ℝ ∞ (C.put A) w ∧ ContDiffAt ℝ ∞ (recover A) (C.put A w) ∧
    normals (C.put A w) = w.2.2 ∧ C.get A (C.put A w) = w := by
  obtain ⟨hs,hr,he,_,hp,ht,_⟩ :=
    sideFacts A _ hw.1 _ _ (C.side_pos A hw)
  have hn : normals (C.put A w) = w.2.2 := by
    refine Prod.ext (neg_neg _) ?_
    change P (C.put A w) = _
    exact hp.trans (by rw [C.norm_move A hw.2.2.2 hw.2.1,sub_sub_cancel])
  refine ⟨?_,hr,hn,?_⟩
  · have hm : ContDiffAt ℝ ∞ (fun x : Input k q => C.move A x.2.2.2 x.2.1) w :=
      (C.smooth_move A hw.2.2.2 hw.2.1).comp (g := Function.uncurry (C.move A)) w
        (contDiffAt_snd.snd.snd.prodMk contDiffAt_snd.fst)
    exact hs.comp (g := side A) w
      (contDiffAt_fst.prodMk (hm.prodMk contDiffAt_snd.snd.fst.neg))
  have h₁ : (recover A (C.put A w)).1 = w.1 := congrArg Prod.fst he
  have h₂ : transverse A (C.put A w) = C.move A w.2.2.2 w.2.1 :=
    congrArg (fun x => x.2.1) he
  rw [get,h₁,h₂,hn,show P (C.put A w) = w.2.2.2 from congrArg Prod.snd hn,
    C.back_move A hw.2.2.2 hw.2.1]

lemma nonzero {x : Point k q} (hx : normals x ∈ square (1/4)) : x.1 ≠ 0 := by
  have hy : -(1/4) < P x := by simpa [normals] using (abs_lt.mp hx.2).1
  have hh : -(1/4:ℝ) < -x.2.1 := (abs_lt.mp hx.1).1
  intro he
  simp only [P,Y,he,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add] at hy
  nlinarith [sq_nonneg ‖x.2.2‖]

lemma get_facts {x : Point k q} (hx : normals x ∈ square (1/4)) :
    valid (C.get A x) ∧ C.put A (C.get A x) = x ∧ ContDiffAt ℝ ∞ (C.get A) x := by
  obtain ⟨hn,he⟩ := inverseSide A x (nonzero hx)
  have hv : |P x| < 1/4 := hx.2
  have ht := transSq A x
  have hg : valid (C.get A x) := ⟨hn,C.norm_back A hv ht,hx⟩
  have eq : C.put A (C.get A x) = x := by
    simp only [put,get,normals,C.move_back A hv ht,neg_neg]
    exact he
  have hr := (C.put_facts A hg).2.1
  rw [eq] at hr
  have hb : ContDiffAt ℝ ∞ (fun y : Point k q => C.back A (P y) (transverse A y)) x :=
    (C.smooth_back A hv ht).comp (g := Function.uncurry (C.back A)) x
      (smoothP.contDiffAt.prodMk (smoothTrans A).contDiffAt)
  exact ⟨hg,eq,hr.fst.prodMk (hb.prodMk
    (contDiffAt_snd.fst.neg.prodMk smoothP.contDiffAt))⟩

lemma norm_smooth : ContDiff ℝ ∞ (@normals k q _ _) :=
  contDiff_snd.fst.neg.prodMk smoothP

def changePlane (f : Plane → Plane) (w : Input k q) : Input k q :=
  (w.1,w.2.1,f w.2.2)

def lift (f : Plane → Plane) (x : Point k q) : Point k q := by
  classical
  exact if normals x ∈ square (1/4) then C.put A (changePlane f (C.get A x)) else x

lemma lift_eq {f : Plane → Plane} {x : Point k q} (hx : normals x ∈ square (1/4)) :
    C.lift A f x = C.put A (changePlane f (C.get A x)) := by
  rw [lift,ite_eq_left hx]

lemma lift_fixed {f : Plane → Plane} {x : Point k q} (h : f (normals x) = normals x) :
    C.lift A f x = x := by
  unfold lift
  split
  · rename_i hx
    have e : changePlane f (C.get A x) = C.get A x := by simp [changePlane,get,h]
    rw [e]
    exact (C.get_facts A hx).2.1
  rfl

lemma change_valid {f : Plane → Plane} {x : Point k q}
    (hx : normals x ∈ square (1/4)) (hf : f (normals x) ∈ square (1/4)) :
    valid (changePlane f (C.get A x)) := by
  have h := (C.get_facts A hx).1
  exact ⟨h.1,h.2.1,hf⟩

lemma lift_normals {f : Plane → Plane} {x : Point k q}
    (hx : normals x ∈ square (1/4)) (hf : f (normals x) ∈ square (1/4)) :
    normals (C.lift A f x) = f (normals x) := by
  rw [C.lift_eq A hx]
  exact (C.put_facts A (C.change_valid A hx hf)).2.2.1

lemma lift_left {f g : Plane → Plane} (hf : MapsTo f (square (1/4)) (square (1/4)))
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (C.lift (k := k) A g) (C.lift A f) := by
  intro x
  by_cases hx : normals x ∈ square (1/4)
  · have hv := C.change_valid A hx (hf hx)
    have he : normals (C.lift A f x) ∈ square (1/4) := by
      rw [C.lift_normals A hx (hf hx)]
      exact hf hx
    rw [C.lift_eq A he,C.lift_eq A hx,(C.put_facts A hv).2.2.2]
    have eq : changePlane g (changePlane f (C.get A x)) = C.get A x := by
      simp only [changePlane,h _,Prod.mk.eta]
    rw [eq]
    exact (C.get_facts A hx).2.1
  unfold lift
  rw [ite_eq_right hx,ite_eq_right hx]

lemma lift_smooth {r : ℝ} (hr : r < 1/4) {f : Plane → Plane}
    (hs : ContDiff ℝ ∞ f) (hf : MapsTo f (square (1/4)) (square (1/4)))
    (ho : ∀ x, x ∉ square r → f x = x) :
    ContDiff ℝ ∞ (C.lift (k := k) A f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : normals x ∈ square (1/4)
  · have hg := (C.get_facts A hx).2.2
    have hc : ContDiff ℝ ∞ (changePlane (k := k) (q := q) f) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hs.comp contDiff_snd.snd))
    have hp := (C.put_facts A (C.change_valid A hx (hf hx))).1
    have sm : ContDiffAt ℝ ∞ (fun y => C.put A (changePlane f (C.get A y))) x :=
      hp.comp (g := C.put A) x (hc.contDiffAt.comp x hg)
    apply sm.congr_of_eventuallyEq
    have op : IsOpen (square (1/4)) :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [norm_smooth.continuous.continuousAt.eventually (op.eventually_mem hx)] with y hy
    exact C.lift_eq A hy
  apply contDiffAt_id.congr_of_eventuallyEq
  have hc : IsClosed {x : Plane | |x.1| ≤ r ∧ |x.2| ≤ r} :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)
  have hn : normals x ∈ {x : Plane | |x.1| ≤ r ∧ |x.2| ≤ r}ᶜ :=
    fun h => hx ⟨h.1.trans_lt hr,h.2.trans_lt hr⟩
  filter_upwards [norm_smooth.continuous.continuousAt.eventually
    (hc.isOpen_compl.eventually_mem hn)] with y hy
  exact C.lift_fixed A (ho _ fun h => hy ⟨h.1.le,h.2.le⟩)

open Seam
variable {r : ℝ} (F : Slide r) (hr : r < 1/4)

include hr in
lemma into : MapsTo F.action (square (1/4)) (square (1/4)) :=
  fun x hx => (F.square hr.le x).mpr hx

include hr in
lemma outof : MapsTo F.undo (square (1/4)) (square (1/4)) := by
  intro x hx
  apply (F.square hr.le _).mp
  rw [show F.action (F.undo x) = x from F.homeo.right_inv _]
  exact hx

lemma undo_fixed (x : Plane) (h : x ∉ square r) : F.undo x = x :=
  F.homeo.injective ((F.homeo.right_inv x).trans (F.outside h).symm)

def adjust (hr : r < 1/4) : Point k q ≃ₜ Point k q where
  toFun := C.lift A F.action
  invFun := C.lift A F.undo
  left_inv := C.lift_left A (into F hr) F.homeo.left_inv
  right_inv := C.lift_left A (outof F hr) F.homeo.right_inv
  continuous_toFun := (C.lift_smooth A hr F.smooth_action (into F hr)
    (fun _ h => F.outside h)).continuous
  continuous_invFun := (C.lift_smooth A hr F.smooth_undo (outof F hr)
    (undo_fixed F)).continuous

lemma adjust_normals (hr : r < 1/4) (x : Point k q) :
    normals (C.adjust A F hr x) = F.action (normals x) := by
  by_cases hx : normals x ∈ square (1/4)
  · exact C.lift_normals A hx (into F hr hx)
  have h := F.outside (x := normals x) fun h => hx ⟨h.1.trans hr,h.2.trans hr⟩
  exact (congrArg normals (C.lift_fixed A h)).trans h.symm

lemma adjust_label (hr : r < 1/4) {x : Point k q} (hz : ‖x.2.2‖ < 1/3) :
    (C.adjust A F hr x).2.2 = x.2.2 ∧
      ∃ t : ℝ, 0 < t ∧ (C.adjust A F hr x).1 = t • x.1 := by
  change (C.lift A F.action x).2.2 = _ ∧ ∃ t : ℝ, 0 < t ∧ (C.lift A F.action x).1 = t • x.1
  by_cases hx : normals x ∈ square (1/4)
  · rw [C.lift_eq A hx]
    let b := F.action (normals x)
    let y := transverse A x
    have hy : (A.split y).2 = x.2.2 := by simp [y,transverse]
    have hl : label A y ≤ 1/8 := by
      unfold label
      rw [hy]
      nlinarith [norm_nonneg x.2.2]
    have he := (C.back_label A hl (show |P x| < 1/4 from hx.2)).trans hy
    have h' : label A (C.back A (P x) y) ≤ 1/8 := by
      unfold label
      rw [he]
      nlinarith [norm_nonneg x.2.2]
    refine ⟨(C.move_label A h' b.2).trans he,?_⟩
    let w := changePlane F.action (C.get A x)
    have hv := C.change_valid A hx (into F hr hx)
    let R := Real.sqrt (3 + (A.split (C.move A w.2.2.2 w.2.1)).1 - -w.2.2.1)
    have hR : 0 < R := Real.sqrt_pos.mpr (C.side_pos A hv)
    have ht := norm_pos_iff.mpr (nonzero hx)
    exact ⟨R * ‖x.1‖⁻¹,mul_pos hR (inv_pos.mpr ht),smul_smul _ _ _⟩
  have h := F.outside (x := normals x) fun h => hx ⟨h.1.trans hr,h.2.trans hr⟩
  rw [C.lift_fixed A h]
  exact ⟨rfl,1,one_pos,(one_smul ℝ _).symm⟩

lemma adjust_inner (hr : r < 1/4) {x : Point k q} (hy : Y x ≤ 3) :
    Y (C.adjust A F hr x) ≤ 3 := by
  change Y (C.lift A F.action x) ≤ 3
  by_cases hx : normals x ∈ square (1/4)
  · let w := changePlane F.action (C.get A x)
    have hv : valid w := C.change_valid A hx (into F hr hx)
    have hm : (A.split w.2.1).1 ≤ 0 := by
      change (A.split (C.back A (P x) (transverse A x))).1 ≤ 0
      simp only [back,A.split.apply_symm_apply]
      have ht := C.root_bounds A (show |P x| < 1/4 from hx.2) (transSq A x)
      refine mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (C.dual.factor_pos hx.2 (sub_nonneg.mpr ht.2)).le) ?_
      simpa [transverse] using (sub_nonpos.mpr hy)
    rw [C.lift_eq A hx]
    change Y (C.put A w) ≤ 3
    have h := (sideFacts A _ hv.1 _ _ (C.side_pos A hv)).2.2.2.1
    refine h.trans_le (add_le_of_nonpos_right ?_)
    simp only [move,A.split.apply_symm_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (C.dual.factor_pos hv.2.2.2
      (sub_nonneg.mpr (label_le A hv.2.1))).le hm
  unfold lift
  rw [ite_eq_right hx]
  exact hy

end Cut

open SurgeryData Seam
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  {p : Prepared J N} {B : PlaneChart p} (w : B.WidthChoice)

def excess (p : Prepared J N) (x : Point k q) := max (-x.2.1) (-p.w.val - P x)

lemma excess_cont : Continuous (excess p) :=
  continuous_snd.fst.neg.max (continuous_const.sub smoothP.continuous)

lemma bounded {x : Point k q} (hx : normals x ∈ square (1/4)) :
    x ∈ Metric.closedBall (0 : Point k q) 6 := by
  have hh : |x.2.1| < 1/4 := by simpa only [normals,abs_neg] using hx.1
  have hp : -(1/4) < P x := (abs_lt.mp hx.2).1
  unfold P at hp
  have hy : Y x ≤ 6 := by nlinarith [sq_nonneg ‖x.2.2‖]
  have hz : ‖x.2.2‖ ≤ 6 := by nlinarith [sq_nonneg (Y x - 3)]
  unfold Y at hy
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (by nlinarith [(abs_lt.mp hh).1]) (max_le (by linarith) hz)

lemma margin :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ p.w.val ∧ δ < w.ε/2 ∧
      Metric.closedBall (0 : Point k q) 6 ∩ {x | excess p x ≤ δ} ⊆ w.main := by
  let E := Metric.closedBall (0 : Point k q) 6 ∩ w.mainᶜ
  have hc : IsCompact E := (isCompact_closedBall _ _).inter_right w.mainOpen.isClosed_compl
  have pos : ∀ x ∈ E, 0 < excess p x := by
    intro x hx
    by_contra! hn
    have h := max_le_iff.mp hn
    exact hx.2 (w.patchMain ⟨neg_nonpos.mp h.1,.inl (sub_nonpos.mp h.2)⟩)
  obtain ⟨b,hb,hmin⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ E, b ≤ excess p x := by
    rcases E.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h excess_cont.continuousOn
    exact ⟨_,pos _ hx,fun _ hy => hm hy⟩
  obtain ⟨δ,hδ,hu⟩ := exists_between (lt_min hb (lt_min p.w.property (half_pos w.pos)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  refine ⟨δ,hδ,(lt_min_iff.mp h₂).1.le,(lt_min_iff.mp h₂).2,?_⟩
  exact fun x hx => by
    by_contra hn
    exact h₁.not_ge ((hmin x ⟨hx.1,hn⟩).trans hx.2)

/-- A change of width supported inside the *given* open chart. In particular
the lower half of the given signed strip is available for later gluing. -/
structure Reduction (w : B.WidthChoice) (e : Width) where
  f : Point k q ≃ₜ Point k q
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ f.symm
  K : Set (Point k q)
  compact : IsCompact K
  withinMain : K ⊆ w.main
  off : ∀ x ∉ K, f x = x
  deep : ∀ x, x.2.1 ≤ -(w.ε/2) → f x = x
  tail : ∀ x, p.w.val ≤ |-x.2.1 - P x| → f x = x
  side : ∀ x, 0 ≤ H p.r p.w x ↔ 0 ≤ H p.r e (f x)
  face : ∀ x, H p.r p.w x = 0 ↔ H p.r e (f x) = 0
  longitude : ∀ x, -(f x).2.1 - P (f x) = -x.2.1 - P x
  inner : ∀ x, Y x ≤ 3 → Y (f x) ≤ 3
  label : ∀ x, ‖x.2.2‖ < 1/3 → (f x).2.2 = x.2.2 ∧ ∃ t : ℝ, 0 < t ∧ (f x).1 = t • x.1

theorem reduce (e : Width) (he : e.val ≤ p.w.val) : Nonempty (Reduction w e) := by
  obtain ⟨δ,hδ,hw,hε,hmain⟩ := margin w
  obtain ⟨F,hF⟩ := shrinkNear p.r p.w e he hδ hw
  let C := cutoff p.r
  have hr : 3*p.w.val < 1/4 := by linarith [p.cut,p.small,p.w.property]
  let f : Point k q ≃ₜ Point k q := C.adjust p.axes F hr
  have hn (x : Point k q) : normals (f x) = F.action (normals x) :=
    C.adjust_normals p.axes F hr x
  have eq (x : Point k q) : H p.r e (f x) = CancelData.M p.r e
      (F.action (normals x)).1 (F.action (normals x)).2 :=
    congrArg (fun a : Plane => CancelData.M p.r e a.1 a.2) (hn x)
  refine ⟨f,C.lift_smooth p.axes hr F.smooth_action (Cut.into F hr) (fun _ h => F.outside h),
    C.lift_smooth p.axes hr F.smooth_undo (Cut.outof F hr) (Cut.undo_fixed F),
    _,(isCompact_closedBall _ _).inter_right (isClosed_le excess_cont continuous_const),
    hmain,?_,?_,?_,?_,?_,?_,(fun _ => C.adjust_inner p.axes F hr),fun _ => C.adjust_label p.axes F hr⟩
  · intro x hx
    apply C.lift_fixed p.axes
    by_cases hs : normals x ∈ square (3*p.w.val)
    · have hb := bounded (x := x) ⟨hs.1.trans hr,hs.2.trans hr⟩
      have h : δ < excess p x := lt_of_not_ge fun h => hx ⟨hb,h⟩
      apply (hF (normals x)).2.2.2
      exact .inr ((lt_max_iff.mp h).imp (fun l => l.le) (fun l => l.le))
    exact F.outside hs
  · intro x hx
    exact C.lift_fixed p.axes ((hF (normals x)).2.2.2 (.inr (.inl
      (show δ ≤ -x.2.1 by linarith))))
  · intro x hx
    exact C.lift_fixed p.axes ((hF (normals x)).2.2.2 (.inl hx))
  · intro x
    exact (hF (normals x)).1.trans (by rw [eq])
  · intro x
    exact (hF (normals x)).2.1.trans (by rw [eq])
  intro x
  exact (congrArg (fun a : Plane => a.1-a.2) (hn x)).trans (hF (normals x)).2.2.1

namespace Reduction
variable {w} {e : Width} (R : Reduction w e)

lemma axial {x : Point k q} (hz : ‖x.2.2‖ < 1/3) (y : M.X) :
    p.axial (R.f x) y ↔ p.axial x y := by
  obtain ⟨he,t,ht,het⟩ := R.label x hz
  unfold Prepared.axial
  rw [R.longitude,he,het]
  constructor
  · rintro ⟨v,hv,hr,hs,hl,⟨s,h,es⟩,hh⟩
    exact ⟨v,hv,hr,hs,hl,⟨s*t,mul_pos h ht,es.trans (smul_smul _ _ _)⟩,hh⟩
  rintro ⟨v,hv,hr,hs,hl,⟨s,h,es⟩,hh⟩
  refine ⟨v,hv,hr,hs,hl,⟨s/t,div_pos h ht,?_⟩,hh⟩
  rw [es,smul_smul,div_mul_cancel₀ _ ht.ne']

end Reduction
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.RimCoordinates

namespace JointTopology.Cancellation.SignedChart
open Set Filter Topology
universe u
open HandleData SurgeryData SmoothManifolds
open CancelData (Point Width Radius P Q Y H firstRegion)
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
def splitHeight (k q : ℕ) : Point k q ≃ₜ (V k × V q) × ℝ where
  toFun x := (horizontal x,x.2.1)
  invFun y := (y.1.1,y.2,y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold horizontal; fun_prop
  continuous_invFun := by fun_prop

namespace PlaneChart
variable {p : Prepared J N} {B : PlaneChart p} {w : B.WidthChoice}
  (G : UnionSpace w.transition)
namespace Atlas
open InteriorInverse
open scoped ContDiff
local notation "E" => ModelData.Euclidean
variable {m : ℕ} {s : Set (E m)} {z : s}
  {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
lemma goodCongr {f g : s → F} (he : f =ᶠ[𝓝 z] g) : Good z f ↔ Good z g := by
  have step : ∀ {f g : s → F}, f =ᶠ[𝓝 z] g → Good z f → Good z g := by
    rintro f g h ⟨V,hV,hz,b,hb,e⟩
    exact ⟨V,hV,hz,b,hb,e.trans h⟩
  exact ⟨step he,step he.symm⟩

lemma goodMap {f : s → F} (hf : Good z f) (g : F → F') (hg : ContDiff ℝ ∞ g) :
    Good z (g ∘ f) := by
  obtain ⟨V,hV,hz,b,hb,e⟩ := hf
  exact ⟨V,hV,hz,g ∘ b,hg.comp_contDiffOn hb,e.fun_comp g⟩

lemma goodEquiv (e : F ≃L[ℝ] F') (f : s → F) :
    Good z (e ∘ f) ↔ Good z f := by
  refine ⟨fun h => ?_,fun h => goodMap h _ e.contDiff⟩
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (goodMap h _ e.symm.contDiff)

lemma goodPair (f : s → F × F') :
    Good z f ↔ Good z (Prod.fst ∘ f) ∧ Good z (Prod.snd ∘ f) := by
  constructor
  · intro h
    exact ⟨goodMap h _ contDiff_fst,goodMap h _ contDiff_snd⟩
  rintro ⟨⟨V,hV,hv,g,hg,eg⟩,⟨U,hU,hu,b,hb,eb⟩⟩
  refine ⟨V ∩ U,hV.inter hU,⟨hv,hu⟩,fun x => (g x,b x),
    (hg.mono inter_subset_left).prodMk (hb.mono inter_subset_right),?_⟩
  filter_upwards [eg,eb] with x hx hy
  exact Prod.ext hx hy

def splitLinear (k q : ℕ) : Point k q ≃L[ℝ] (V k × V q) × ℝ :=
  { splitHeight k q with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
lemma model_source : (modelRead G).source = range G.chart := by
  simp [modelRead]
lemma old_source : (oldRead G).source = range G.old := by
  simp [oldRead]

lemma model_chart (x : w.main) : modelRead G (G.chart x) = x :=
  G.chartOpen.toOpenPartialHomeomorph_left_inv _
lemma old_strip (x : w.Strip) : oldRead G (G.old x) = x :=
  G.oldOpen.toOpenPartialHomeomorph_left_inv _

lemma model_inv {x : G.Z} (hx : x ∈ (modelRead G).source) :
    G.chart (modelRead G x) = x := (modelRead G).left_inv hx
lemma old_inv {x : G.Z} (hx : x ∈ (oldRead G).source) :
    G.old (oldRead G x) = x := (oldRead G).left_inv hx

lemma overlap_test {f : s → G.Z} (hf : ContinuousAt f z)
    (hm : f z ∈ (modelRead G).source) (ho : f z ∈ (oldRead G).source) :
    Good z (fun y => (modelRead G (f y)).val) ↔
    stripPlots s (oldRead G ∘ f) z := by
  classical
  let a₀ : B.U := ⟨horizontal 0,B.room 0 zero_patch rfl⟩
  let g : s → B.U := fun y => if h : horizontal (modelRead G (f y)).val ∈ B.U
    then ⟨_,h⟩ else a₀
  have eq : ∀ᶠ y in 𝓝 z, (g y).val = horizontal (modelRead G (f y)).val ∧
      B.put (g y) = (oldRead G (f y)).1 ∧
      (modelRead G (f y)).val.2.1 = (oldRead G (f y)).2.val := by
    filter_upwards [hf.eventually ((modelRead G).open_source.eventually_mem hm),
      hf.eventually ((oldRead G).open_source.eventually_mem ho)] with y hy hy'
    obtain ⟨a,he,ha⟩ := (G.meet _ _).mp ((old_inv G hy').trans (model_inv G hy).symm)
    have hg : g y = (w.pair a).1 := by
      dsimp only [g]
      rw [← ha,dite_eq_left (show horizontal a.val.val ∈ B.U from (w.pair a).1.property)]
      rfl
    rw [hg,← he,← ha]
    exact ⟨rfl,rfl,rfl⟩
  rw [← goodEquiv (splitLinear k q),goodPair]
  apply and_congr
  · exact (goodCongr (eq.mono fun _ h => h.1.symm)).trans
      ((B.product.2 _ m s g z rfl).trans
        (DGlue.chartsCongr L.smooth (eq.mono fun _ h => h.2.1)))
  exact goodCongr (eq.mono fun _ h => h.2.2)

namespace RimCoordinates.Reduction
variable {e : Width} (R : Reduction w e)

lemma main_iff (x : Point k q) : R.f x ∈ w.main ↔ x ∈ w.main := by
  constructor
  · intro h
    by_contra hn
    exact hn (R.off _ (mt (fun hx => R.withinMain hx) hn) ▸ h)
  intro h
  by_contra hn
  have eq : R.f (R.f x) = R.f x := R.off _ fun hx => hn (R.withinMain hx)
  exact hn ((R.f.injective eq).symm ▸ h)

def localMap : w.main ≃ₜ w.main := R.f.subtype (fun x => (R.main_iff x).symm)


def extend (f : w.main ≃ₜ w.main) (x : G.Z) : G.Z := by
  classical
  exact if x ∈ range G.chart then G.chart (f (modelRead G x)) else x

lemma extend_chart (f : w.main ≃ₜ w.main) (x : w.main) :
    extend G f (G.chart x) = G.chart (f x) := by
  rw [extend,ite_eq_left (mem_range_self _),model_chart]

lemma extend_left (f : w.main ≃ₜ w.main) :
    Function.LeftInverse (extend G f.symm) (extend G f) := by
  intro x
  by_cases h : x ∈ range G.chart
  · obtain ⟨x,rfl⟩ := h
    rw [extend_chart,extend_chart,f.symm_apply_apply]
  unfold extend
  rw [ite_eq_right h,ite_eq_right h]

lemma outside_chart (f : w.main ≃ₜ w.main) {x : G.Z} (h : x ∉ range G.chart) :
    extend G f x = x := by rw [extend,ite_eq_right h]

lemma outside_germ (f : w.main ≃ₜ w.main) (hf : ∀ y : w.main, y.val ∉ R.K → f y = y)
    {x : G.Z} (hx : x ∉ range G.chart) : extend G f =ᶠ[𝓝 x] id := by
  have hc : IsCompact {y : w.main | y.val ∈ R.K} := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {y : w.main | y.val ∈ R.K} = R.K := by
      ext t
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨⟨t,R.withinMain h⟩,h,rfl⟩⟩
    rw [he]
    exact R.compact
  have hn : x ∉ G.chart '' {y : w.main | y.val ∈ R.K} :=
    fun h => hx (image_subset_range _ _ h)
  filter_upwards [(hc.image G.chartOpen.continuous).isClosed.isOpen_compl.eventually_mem hn]
    with y hy
  by_cases h : y ∈ range G.chart
  · obtain ⟨y,rfl⟩ := h
    rw [extend_chart,hf y (fun ht => hy ⟨y,ht,rfl⟩)]
    rfl
  exact outside_chart G f h

lemma extend_cont (f : w.main ≃ₜ w.main) (hf : ∀ y : w.main, y.val ∉ R.K → f y = y) :
    Continuous (extend G f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x ∈ range G.chart
  · obtain ⟨x,rfl⟩ := h
    rw [ContinuousAt,← G.chartOpen.map_nhds_eq,tendsto_map'_iff]
    simp only [Function.comp_def,extend_chart]
    exact (G.chartOpen.continuous.comp f.continuous).continuousAt
  exact continuousAt_id.congr (R.outside_germ G f hf h).symm

lemma local_off (y : w.main) (hy : y.val ∉ R.K) : R.localMap y = y :=
  Subtype.ext (R.off _ hy)

def globalMap : G.Z ≃ₜ G.Z where
  toFun := extend G R.localMap
  invFun := extend G R.localMap.symm
  left_inv := extend_left G R.localMap
  right_inv := extend_left G R.localMap.symm
  continuous_toFun := R.extend_cont G _ R.local_off
  continuous_invFun := R.extend_cont G _ fun y hy =>
    R.localMap.injective ((R.localMap.apply_symm_apply _).trans (R.local_off y hy).symm)

lemma global_chart (x : w.main) :
    R.globalMap G (G.chart x) = G.chart (R.localMap x) := extend_chart _ _ _

lemma global_outside {x : G.Z} (hx : x ∉ range G.chart) :
    R.globalMap G x = x := outside_chart _ _ hx

lemma test {f : s → G.Z} :
    plots G s f z ↔ plots G s (R.globalMap G ∘ f) z := by
  let g := R.globalMap G ∘ f
  have hc : ContinuousAt f z ↔ ContinuousAt g z :=
    (R.globalMap G).isInducing.continuousAt_iff
  by_cases hf : ContinuousAt f z
  · have hg := hc.mp hf
    by_cases hm : f z ∈ (modelRead G).source
    · have eq (x : G.Z) (hx : x ∈ (modelRead G).source) :
          R.globalMap G x ∈ (modelRead G).source ∧
          (modelRead G (R.globalMap G x)).val = R.f (modelRead G x).val := by
        rw [model_source] at hx ⊢
        obtain ⟨y,rfl⟩ := hx
        rw [R.global_chart,model_chart,model_chart]
        exact ⟨mem_range_self _,rfl⟩
      have hm' : g z ∈ (modelRead G).source := (eq _ hm).1
      have he : (fun y => (modelRead G (g y)).val) =ᶠ[𝓝 z]
          R.f ∘ (fun y => (modelRead G (f y)).val) := by
        filter_upwards [hf.eventually ((modelRead G).open_source.eventually_mem hm)] with y hy
        exact (eq _ hy).2
      have iff : Good z (fun y => (modelRead G (f y)).val) ↔
          Good z (fun y => (modelRead G (g y)).val) := by
        rw [goodCongr he]
        refine ⟨fun h => goodMap h _ R.smooth,fun h => ?_⟩
        simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using goodMap h _ R.inverse
      exact ⟨fun h => ⟨hg,fun _ => iff.mp (h.2.1 hm),
          fun ho => (overlap_test G hg hm' ho).mp (iff.mp (h.2.1 hm))⟩,
        fun h => ⟨hf,fun _ => iff.mpr (h.2.1 hm'),
          fun ho => (overlap_test G hf hm ho).mp (iff.mpr (h.2.1 hm'))⟩⟩
    have hn : f z ∉ range G.chart := by rwa [← model_source]
    have he : g =ᶠ[𝓝 z] f := hf.eventually (R.outside_germ G _ R.local_off hn)
    have hs : stripPlots s (oldRead G ∘ g) z ↔ stripPlots s (oldRead G ∘ f) z :=
      and_congr (DGlue.chartsCongr L.smooth (he.fun_comp (fun x => (oldRead G x).1)))
        (goodCongr (he.fun_comp (fun x => (oldRead G x).2.val)))
    change plots G s f z ↔ plots G s g z
    unfold plots
    rw [hs,he.eq_of_nhds,hc]
    simp only [hm,false_implies]
  exact iff_of_false (fun h => hf h.1) (fun h => hf (hc.mpr h.1))
end RimCoordinates.Reduction
end Atlas

namespace Domain
lemma height_old (x : w.Strip) : height G (G.old x) = x.2.val := by
  unfold height
  split
  · rename_i h
    rw [G.oldOpen.injective h.choose_spec]
  · rename_i h; exact (h ⟨x,rfl⟩).elim

lemma height_chart (y : w.main) : height G (G.chart y) = y.val.2.1 := by
  unfold height
  split
  · rename_i h
    obtain ⟨a,he,ha⟩ := (G.meet _ _).mp h.choose_spec
    rw [← he,← ha]
    rfl
  · rename_i h
    rw [G.chartOpen.injective ((G.cover _).resolve_left h).choose_spec]


lemma region_chart (e : Width) (x : w.main) :
    G.chart x ∈ region G e ↔ 0 ≤ H p.r e x.val := by
  unfold region
  rw [mem_union,G.chartOpen.injective.mem_set_image,mem_ofPred_eq,height_chart]
  apply or_iff_right_of_imp
  intro h
  exact (neg_nonneg.mpr h).trans ((le_max_left _ _).trans
    ((p.r e.val e.property).choose_spec.2.2.2.2 _ _).1)

end Domain
namespace Atlas.RimCoordinates.Reduction
open Domain
variable {e : Width} (R : Reduction w e)

lemma global_deep (x : G.Z) (hx : height G x ≤ -(w.ε/2)) :
    R.globalMap G x = x := by
  by_cases h : x ∈ range G.chart
  · obtain ⟨y,rfl⟩ := h
    rw [height_chart] at hx
    rw [R.global_chart]
    exact congrArg G.chart (Subtype.ext (R.deep _ hx))
  exact R.global_outside G h

lemma region_iff (x : G.Z) : R.globalMap G x ∈ region G e ↔ x ∈ first G := by
  by_cases h : x ∈ range G.chart
  · obtain ⟨y,rfl⟩ := h
    change _ ↔ G.chart y ∈ region G p.w
    rw [R.global_chart,region_chart,region_chart]
    exact (R.side _).symm
  rw [R.global_outside G h]
  unfold region first
  exact or_congr Iff.rfl (iff_of_false (fun he => h (image_subset_range _ _ he))
    (fun he => h (image_subset_range _ _ he)))

def restrict : first G ≃ₜ region G e :=
  (R.globalMap G).subtype (fun x => (R.region_iff G x).symm)
end Atlas.RimCoordinates.Reduction
end PlaneChart
end JointTopology.Cancellation.SignedChart

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas
open Set Filter Topology HandleData SurgeryData SmoothManifolds InteriorInverse Domain
open CancelData (Point Width Y P H)
open FramedFilling Radial
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q]
  {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} (c : Collared C)

namespace Comparison
lemma incoming_away (c : Collared C) (x : A.X) :
    C.incoming.map x ∉ range c.right.j := by
  rintro ⟨t,ht⟩
  have hh := (c.right.inward t).mp (ht.symm ▸ (C.incoming.incl x).property :
    c.right.j t ∈ boundary C.W.smooth)
  have he : C.outgoing.map t.1 = C.incoming.map x := by
    rw [← c.right.base]
    exact (congrArg c.right.j (show (t.1,⟨0,le_rfl,c.right.pos⟩) = t from Prod.ext rfl (Subtype.ext hh.symm))).trans ht
  exact Set.disjoint_left.mp C.separate ⟨x,rfl⟩ ⟨t.1,Subtype.ext he⟩

end Comparison

namespace Deep

lemma opened : IsOpen (outside c) := by
  let := L.closed.1
  have hc : IsCompact {t : Ico (0:ℝ) c.right.width | t.val ≤ c.right.width/2} := by
    rw [Subtype.isCompact_iff]
    have eq : Subtype.val '' {t : Ico (0:ℝ) c.right.width | t.val ≤ c.right.width/2} =
        Icc 0 (c.right.width/2) := by
      ext t
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property.1,hz⟩
      intro h
      exact ⟨⟨t,h.1,h.2.trans_lt (half_lt_self c.right.pos)⟩,h.2,rfl⟩
    rw [eq]
    exact isCompact_Icc
  have ht : IsCompact {t : CollarDom c.right | t.2.val ≤ c.right.width/2} := by
    rw [show {t : CollarDom c.right | t.2.val ≤ c.right.width/2} =
      (univ : Set L.X) ×ˢ {t : Ico (0:ℝ) c.right.width | t.val ≤ c.right.width/2} by
        ext t; exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩]
    exact isCompact_univ.prod hc
  let := C.W.smooth.topologicalManifold.hausdorff
  exact (ht.image c.right.product.1.continuous).isClosed.isOpen_compl

lemma covers (x : C.W.X) : x ∈ outside c ∨ x ∈ range c.right.j :=
  or_iff_not_imp_right.mpr fun h he => h (image_subset_range _ _ he)

lemma away (x : A.X) : C.incoming.map x ∈ outside c :=
  (covers c _).resolve_right (Comparison.incoming_away c x)

lemma not_outgoing (x : L.X) : C.outgoing.map x ∉ outside c := by
  intro h
  exact h ⟨(x,⟨0,le_rfl,c.right.pos⟩), (half_pos c.right.pos).le, c.right.base x⟩

lemma depth (t : CollarDom c.right) : c.right.j t ∈ outside c ↔ c.right.width/2 < t.2.val := by
  rw [outside,mem_compl_iff,c.right.product.1.injective.mem_set_image,mem_ofPred_eq,not_le]

lemma fixed (R : RimCoordinates.Reduction w e) (G : UnionSpace w.transition)
    (t : CollarDom c.right) (ht : c.right.j t ∈ outside c) :
    R.globalMap G (inward G c.right t) = inward G c.right t := by
  apply R.global_deep
  rw [inward,height_old]
  change scale c.right w * t.2.val ≤ _
  linarith [mul_lt_mul_of_neg_left ((depth c t).mp ht) (scale_neg c.right (w := w)),
    scale_width c.right (w := w)]

omit [NeZero k] [NeZero q] in
lemma outer (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (f : C.W.X → D.W.X) (hf : IsEmbedding f)
    (he : ∀ x, f =ᶠ[𝓝 (C.incoming.map x)] S.glue.old) :
    Disjoint (f '' outside c) (range D.outgoing.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy⟩
  have hb : x ∈ boundary C.W.smooth := by
    by_contra hn
    obtain ⟨j,hj,hx'⟩ := C.W.smooth.smoothStructure.property.1.1 x
    have ha : x ∈ (ambientChart j).source := ⟨hx',not_not.mp fun h =>
      hn ⟨j,hj,hx',(mem_modelFace_iff_not_mem_interior _).mpr h⟩⟩
    have hd : f x ∈ boundary D.W.smooth := hy ▸ (D.outgoing.incl y).property
    obtain ⟨b,hb,hy',ht⟩ := hd
    have hu := b.open_source.preimage hf.continuous
    have hcont : ContinuousOn (fun z => (b (f z)).val) (f ⁻¹' b.source) :=
      continuous_subtype_val.comp_continuousOn
        (b.continuousOn.comp hf.continuous.continuousOn (fun _ h => h))
    have hinj : InjOn (fun z => (b (f z)).val) (f ⁻¹' b.source) :=
      fun _ h₁ _ h₂ h => hf.injective (b.injOn h₁ h₂ (Subtype.ext h))
    exact (mem_modelFace_iff_not_mem_interior _).mp ht
      (interior_mono (show (fun z => (b (f z)).val) '' (f ⁻¹' b.source) ⊆
        ModelData.modelSet (d+1) D.W.kind by
        rintro _ ⟨z,_,rfl⟩; exact (b (f z)).property)
        (FaceTest.interior_image (ambientChart j) ha (hu.mem_nhds hy') hcont hinj))
  have hc : (⟨x,hb⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
    C.cover.symm ▸ mem_univ _
  rcases hc with ⟨z,hz⟩|⟨z,hz⟩
  · have hz' : C.incoming.map z = x := congrArg Subtype.val hz
    have eq : D.incoming.map z = D.outgoing.map y := by
      rw [← hS,Function.comp_apply,← (he z).eq_of_nhds,hz',hy]
    exact Set.disjoint_left.mp D.separate ⟨z,rfl⟩ ⟨y,Subtype.ext eq.symm⟩
  have hz' : C.outgoing.map z = x := congrArg Subtype.val hz
  exact not_outgoing c z (hz'.symm ▸ hx)

end Deep

omit [NeZero k] [NeZero q] in
lemma collarBlock_old (P₀ : Pushout C.W D.W (C.outgoing.map ∘ a.a)) (x : C.W.X) :
    P₀.old x ∈ collarBlock c P₀ ↔ x ∈ range c.right.j := by
  rw [collarBlock,mem_union,P₀.oldEmb.injective.mem_set_image]
  apply or_iff_left_of_imp
  rintro ⟨b,hb⟩
  obtain ⟨v,hv,_⟩ := (P₀.meet x b).mp hb.symm
  exact ⟨_,(c.right.base (a.a v)).trans hv⟩

omit [NeZero k] [NeZero q] in
lemma collarBlock_cover (P₀ : Pushout C.W D.W (C.outgoing.map ∘ a.a)) (y : D.W.X) :
    y ∈ P₀.old '' Deep.outside c ∨ y ∈ collarBlock c P₀ := by
  obtain ⟨x,rfl⟩ := P₀.quotientMap.surjective y
  cases x with
  | inl x =>
    rcases Deep.covers c x with h|h
    · exact .inl ⟨_,h,rfl⟩
    exact .inr ((collarBlock_old c P₀ x).mpr h)
  | inr y => exact .inr (.inr ⟨y,rfl⟩)

namespace Presentation
variable {c}

theorem transfer (T : Presentation G c e) (he : e.val ≤ p.w.val)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ K : Comparison G c, K.Marked := by
  obtain ⟨R⟩ := RimCoordinates.reduce w e he
  let f := T.put ∘ R.globalMap G
  have emb : IsOpenEmbedding ((first G).domRestrict f) :=
    T.product.1.comp (R.restrict G).isOpenEmbedding
  have image : f '' first G = collarBlock c T.push := by
    have hi : (R.globalMap G) '' first G = region G e := by
      ext y
      obtain ⟨x,rfl⟩ := (R.globalMap G).surjective y
      rw [(R.globalMap G).injective.mem_set_image,R.region_iff]
    rw [show f = T.put ∘ R.globalMap G from rfl,image_comp,hi,T.image]
  have test : ∀ {n} (s : Set (ModelData.Euclidean n)) (g : s → first G) (z : s),
      plots G s (Subtype.val ∘ g) z ↔ charts D.W.smooth s (fun y => f (g y).val) z := by
    intro n s g z
    exact (R.test G).trans (T.product.2 _ n s (R.restrict G ∘ g) z rfl)
  have ov (t : CollarDom c.right) (h : c.right.j t ∈ Deep.outside c) :
      T.push.old (c.right.j t) = f (inward G c.right t) := by
    rw [T.overlap t ((Deep.depth c t).mp h),show f = T.put ∘ R.globalMap G from rfl,Function.comp_apply,
      Deep.fixed c R G t h]
  have cover (y : D.W.X) : y ∈ T.push.old '' Deep.outside c ∨ y ∈ f '' first G := by
    rw [image]
    exact collarBlock_cover c T.push y
  have sep (x : C.W.X) (_ : x ∈ Deep.outside c) (hx : T.push.old x ∈ f '' first G) :
      x ∈ range c.right.j :=
    (collarBlock_old c T.push x).mp (image ▸ hx)
  let K : Comparison G c :=
    ⟨f,emb,test,FaceTest.first_face G (Y := D.W) emb,Deep.outside c,Deep.opened c,Deep.away c,
      T.push.old,T.push.oldEmb.injective.injOn,T.push.oldEmb.continuous.continuousOn,
      T.smooth,T.fixed,Deep.covers c,cover,ov,sep,Deep.outer c hS _ T.push.oldEmb T.fixed⟩
  refine ⟨K,?_,?_⟩
  · intro x hz hy hh hl y ha
    have hδ : ‖x.val.2.2‖ < 1/3 := hz.trans_lt (by linarith [p.δ.property.2])
    change T.put (R.globalMap G (G.chart x)) = _
    rw [R.global_chart]
    apply T.axis
    · change ‖(R.f x.val).2.2‖ ≤ _
      rw [(R.label x.val hδ).1]; exact hz
    · exact R.inner _ hy
    · exact (R.face _).mp hh
    · exact (R.longitude _).trans_le hl
    exact (R.axial hδ y).mpr ha
  intro b hl hz x hx
  have ht : p.w.val ≤ |-x.val.2.1 - P x.val| := by
    obtain ⟨i,hi,_⟩ := p.old.2.2.2
    have he' := (hi b).2.2
    have hy : -x.val.2.1 - P x.val = longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) := by
      rw [hx]
      simp only [FramedFilling.flat,longitude,he']
    rw [hy]
    exact le_trans (by linarith [p.cut,p.w.property]) (le_abs_self _)
  have eq : R.localMap x = x := Subtype.ext (R.tail _ ht)
  change T.put (R.globalMap G (G.chart x)) = _
  rw [R.global_chart,eq]
  exact T.disk b hl hz x hx

end Presentation
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds
open CancelData (Width)
open private changeGraph small oldGraph from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
attribute [local instance] Surgery.Radial.sphereCompact
universe u v

/-- Only used to change the topological presentation. All smooth tests
use Transport.chart_product on the smooth epigraph. -/
lemma sharp (ρ : DRound.Rounding) (e : Width) {s r : ℝ} (hs : 4*e.val ≤ s) (hr : s < r) :
    ∃ h : angle r ≃ₜ rounded ρ e r, ∀ p, p.val ∉ square s → (h p).val = p.val := by
  let φ := (ρ e.val e.property).choose
  let a := fun t : ℝ => -|t|
  let b := fun t : ℝ => -φ t
  let c := fun t => a t + s/2
  have ca : Continuous a := continuous_abs.neg
  have cb : Continuous b := (ρ e.val e.property).choose_spec.1.continuous.neg
  have cc : Continuous c := ca.add continuous_const
  have ha : ∀ t, a t < c t := fun t => by unfold c; linarith [e.property]
  have hφ (t : ℝ) : |t| ≤ φ t ∧ φ t ≤ |t| + e.val ∧
      |deriv φ t| ≤ 1 ∧ (e.val ≤ |t| → φ t = |t|) :=
    (ρ e.val e.property).choose_spec.2.2.1 t
  have hb : ∀ t, b t < c t := fun t => by unfold b c a; linarith [(hφ t).1,e.property]
  have ht : small s c a b := by
    intro t
    rcases le_or_gt e.val |t| with h|h
    · left; exact congrArg Neg.neg ((hφ t).2.2.2 h).symm
    right
    unfold c a b
    exact ⟨by linarith,by linarith [e.property],by linarith [(hφ t).2.1],by linarith [abs_nonneg t]⟩
  obtain ⟨_,f,hf⟩ := changeGraph hr cc ca cb ha hb ht
  have ea : angle r = Corners.rounded a r := oldGraph false r
  have eb : Corners.rounded b r = rounded ρ e r := by
    ext x
    change (x ∈ square r ∧ -φ (x.1-x.2) ≤ x.1+x.2) ↔
      (x ∈ square r ∧ 0 ≤ (x.1+x.2+φ (x.1-x.2))/2)
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  exact ⟨((Homeomorph.setCongr ea).trans f).trans (Homeomorph.setCongr eb),
    fun p h => hf (Homeomorph.setCongr ea p) h⟩

lemma extend_on_chart {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {i : X → Y} (hi : IsOpenEmbedding i)
    (f : X ≃ₜ X) {K : Set X} (hc : IsCompact K) (fix : ∀ x ∉ K, f x = x) :
    ∃ E : Y ≃ₜ Y, (∀ x, E (i x) = i (f x)) ∧
      ∀ y ∉ range i, (E : Y → Y) =ᶠ[𝓝 y] id := by
  classical
  let j := Equiv.ofInjective i hi.injective
  let f₀ : Equiv.Perm X := f.toEquiv
  let F := f₀.extendDomain j
  have he (x : X) : F (i x) = i (f x) := f₀.extendDomain_apply_image j x
  have hoff (y : Y) (h : y ∉ range i) : (F : Y → Y) =ᶠ[𝓝 y] id := by
    have hn : y ∉ i '' K := fun e => h (image_subset_range _ _ e)
    filter_upwards [(hc.image hi.continuous).isClosed.isOpen_compl.eventually_mem hn] with z hz
    by_cases h' : z ∈ range i
    · obtain ⟨x,rfl⟩ := h'
      exact (he x).trans (congrArg i (fix x fun hx => hz ⟨x,hx,rfl⟩))
    exact f₀.extendDomain_apply_not_subtype j h'
  have cf : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [ContinuousAt,← hi.map_nhds_eq,tendsto_map'_iff]
      simp only [Function.comp_def,he]
      exact (hi.continuous.comp f.continuous).continuousAt
    exact continuousAt_id.congr (hoff _ h).symm
  exact ⟨F.toHomeomorphOfContinuousClosed cf cf.isClosedMap,he,hoff⟩

variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

def raw (p : Rim k q × angle R.radius) := R.chart (p.1,R.change p.2)

lemma raw_open : IsOpenEmbedding (raw R) :=
  R.product.1.comp ((Homeomorph.refl (Rim k q)).prodCongr R.change).isOpenEmbedding

lemma raw_range : range (raw R) = range R.chart :=
  ((Homeomorph.refl (Rim k q)).prodCongr R.change).surjective.range_comp _

lemma compact_square {c : ℝ} (hr : c < R.radius) :
    IsCompact {p : Rim k q × angle R.radius | ‖p.2.val‖ ≤ c} := by
  have hc : IsCompact {x : angle R.radius | ‖x.val‖ ≤ c} := by
    rw [Subtype.isCompact_iff]
    have eq : Subtype.val '' {x : angle R.radius | ‖x.val‖ ≤ c} =
        Metric.closedBall (0 : Plane) c ∩ {x | 0 ≤ x.1 ∨ 0 ≤ x.2} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨by rw [Metric.mem_closedBall,dist_zero_right];exact hy,y.property.2⟩
      rintro ⟨hx,hy⟩
      rw [Metric.mem_closedBall,dist_zero_right] at hx
      have hn := hx.trans_lt hr
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hn
      exact ⟨⟨x,hn,hy⟩,hx,rfl⟩
    rw [eq]
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have h := (isCompact_univ (X := Rim k q)).prod hc
  rw [univ_prod] at h
  exact h

namespace Transport
variable {R} {ρ : DRound.Rounding} {e : Width} {c s : ℝ} (T : Transport R ρ e c)

lemma rechart [CompactSpace Y.X] (hsc : R.support ≤ c) (hcr : c < R.radius)
    (h : angle R.radius ≃ₜ rounded ρ e R.radius) (hs : s ≤ c)
    (hh : ∀ p, p.val ∉ square s → (h p).val = p.val) :
    ∃ E : Y.X ≃ₜ Y.X, (∀ z x, E (raw R (z,x)) = T.chart (z,h x)) ∧
      ∀ y ∉ range R.chart, (E : Y.X → Y.X) =ᶠ[𝓝 y] id := by
  let := Y.smooth.topologicalManifold.hausdorff
  let f := (Homeomorph.refl (Rim k q)).prodCongr ((h.trans T.plane).trans R.change.symm)
  have fix (p : Rim k q × angle R.radius) (hp : ¬ ‖p.2.val‖ ≤ c) : f p = p := by
    have hn : p.2.val ∉ square c := by
      intro ht
      apply hp
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le ht.1.le ht.2.le
    have eq := hh p.2 (fun ht => hn ⟨ht.1.trans_le hs,ht.2.trans_le hs⟩)
    refine Prod.ext rfl (R.change.injective ?_)
    change R.change (R.change.symm (T.plane (h p.2))) = R.change p.2
    rw [R.change.apply_symm_apply]
    apply Subtype.ext
    change T.F.action (h p.2).val = _
    rw [eq,T.F.outside hn,R.fixed p.2 (fun ht => hn ⟨ht.1.trans_le hsc,ht.2.trans_le hsc⟩)]
  obtain ⟨E,hE,hoff⟩ := extend_on_chart (raw_open R) f (compact_square R hcr) fix
  rw [raw_range] at hoff
  refine ⟨E,fun z x => ?_,hoff⟩
  rw [hE]
  change R.chart (z,R.change (R.change.symm (T.plane (h x)))) = R.chart (z,T.plane (h x))
  rw [R.change.apply_symm_apply]
end Transport

def transportPush (P : Pushout W Y a) (E : Y.X ≃ₜ Y.X) : Pushout W Y a where
  old := E ∘ P.old
  block := E ∘ P.block
  oldEmb := E.isEmbedding.comp P.oldEmb
  blockEmb := E.isEmbedding.comp P.blockEmb
  meet x p := E.injective.eq_iff.trans (P.meet x p)
  quotientMap := by
    rw [show Sum.elim (E ∘ P.old) (E ∘ P.block) =
      E ∘ Sum.elim P.old P.block by funext z; cases z <;> rfl]
    exact E.isQuotientMap.comp P.quotientMap

lemma old_range (x : W.X) : P.old x ∈ range R.chart ↔ x ∈ range R.left := by
  constructor
  · rw [← raw_range]
    rintro ⟨⟨z,b⟩,h⟩
    by_cases hu : 0 ≤ b.val.1
    · let t : Rim k q × leftHalf R.radius := (z,⟨b.val,b.property.1,hu⟩)
      exact ⟨t,P.oldEmb.injective ((R.oldChart t).trans h)⟩
    have hv := b.property.2.resolve_left hu
    let t : Rim k q × quadrant R.radius := (z,⟨b.val,b.property.1,le_of_not_ge hu,hv⟩)
    obtain ⟨u,_,he⟩ := (P.meet x (R.right t)).mp (h.symm.trans (R.blockChart t).symm)
    exact (hu ((R.rightWall t).mp ⟨u,he⟩).ge).elim
  rintro ⟨t,rfl⟩
  exact ⟨_,(R.oldChart t).symm⟩

def baseLeft (z : Rim k q) : Rim k q × leftHalf R.radius :=
  (z,⟨(0,0),by simp [square,R.pos.trans R.small],le_rfl⟩)

lemma left_center (z : Rim k q) : R.left (baseLeft R z) = a (rim z) := by
  let t : Rim k q × quadrant R.radius :=
    (z,⟨(0,0),by simp [square,R.pos.trans R.small],le_rfl,le_rfl⟩)
  apply P.oldEmb.injective
  rw [R.oldChart,(P.meet _ _).mpr (show ∃ v, a v = a (rim z) ∧ wall v = R.right t from
    ⟨_,rfl,(R.center t rfl).symm⟩),R.blockChart]
  rfl

namespace Transport
variable {R} {ρ : DRound.Rounding} {e : Width} {c s : ℝ} (T : Transport R ρ e c)

def fromLeft (x : leftHalf R.radius) : angle R.radius :=
  ⟨x.val,x.property.1,.inl x.property.2⟩

variable (h : angle R.radius ≃ₜ rounded ρ e R.radius)
  (E : Y.X ≃ₜ Y.X)

def fromOld (p : Rim k q × leftHalf R.radius) : Rim k q × rounded ρ e R.radius :=
  (p.1,h (fromLeft p.2))

lemma smooth_left
    (hh : ∀ p, p.val ∉ square s → (h p).val = p.val)
    (hE : ∀ z x, E (raw R (z,x)) = T.chart (z,h x))
    (p : Rim k q × leftHalf R.radius) (hp : s < ‖p.2.val‖) :
    matchesAt (charts W.smooth) (charts Y.smooth) (E ∘ P.old) (R.left p) := by
  intro m U f x hx
  have hem := E.isEmbedding.comp P.oldEmb
  by_cases hf : ContinuousAt f x
  · let : Nonempty (Rim k q × leftHalf R.radius) := ⟨p⟩
    let i := R.leftProduct.1.toOpenPartialHomeomorph R.left
    let g := i.symm ∘ f
    have hx' : f x ∈ i.target := by
      rw [hx]
      exact i.map_source (mem_univ p)
    have hg : ContinuousAt g x := (i.symm.continuousAt hx').comp hf
    have eq : R.left ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.eventually (i.open_target.eventually_mem hx')] with y hy
      exact i.right_inv hy
    have he : g x = p := R.leftProduct.1.injective (eq.eq_of_nhds.trans hx)
    have eq' : T.chart ∘ fromOld (R := R) h ∘ g =ᶠ[𝓝 x] (E ∘ P.old) ∘ f := by
      filter_upwards [eq] with y hy
      change _ = E (P.old (f y))
      rw [← hy,Function.comp_apply,Function.comp_apply,Function.comp_apply,R.oldChart]
      exact (hE _ _).symm
    have hnear : ∀ᶠ y in 𝓝 x, (h (fromLeft (R := R) (g y).2)).val = (g y).2.val := by
      have ht : s < ‖(g x).2.val‖ := he.symm ▸ hp
      filter_upwards [(continuous_subtype_val.continuousAt.comp hg.snd).norm.eventually (lt_mem_nhds ht)] with y hy
      apply hh
      intro hz
      have hz' : ‖(g y).2.val‖ < s := by
        rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]; exact hz
      exact hy.not_ge hz'.le
    refine (DGlue.chartsCongr W.smooth eq).symm.trans
      ((R.leftProduct.2 _ m U g x rfl).symm.trans (Iff.trans ?_
        ((T.chart_product.2 _ m U (fromOld (R := R) h ∘ g) x rfl).trans
          (DGlue.chartsCongr Y.smooth eq'))))
    apply goodCongr
    filter_upwards [hnear] with y hy
    exact Prod.ext rfl (Prod.ext rfl hy.symm)
  exact iff_of_false (fun h => hf h.1) (fun h => hf (hem.isInducing.continuousAt_iff.mpr h.1))
end Transport

section Cobordism
variable {d : ℕ} {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
    {a : Framing L k q} (S : Step C.outgoing D.outgoing a)
local notation "R₀" => S.glue.rounding

lemma incoming (x : A.X) : S.glue.old (C.incoming.map x) ∉ range S.glue.rounding.chart := by
  rw [old_range]
  rintro ⟨p,hp⟩
  have hb : S.glue.rounding.left p ∈ boundary C.W.smooth :=
    hp.symm ▸ (C.incoming.incl x).property
  have he := (S.glue.rounding.leftFace p).mp hb
  have hr := S.glue.rounding.pos.trans S.glue.rounding.small
  let J := Ioo (-S.glue.rounding.radius) S.glue.rounding.radius
  let z : J := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let t : J := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  let i : J → Rim k q × leftHalf S.glue.rounding.radius := fun u =>
    (p.1,⟨(0,u.val),⟨by simpa using hr,abs_lt.mpr u.property⟩,le_rfl⟩)
  let f : J → boundary C.W.smooth := fun u =>
    ⟨S.glue.rounding.left (i u),(S.glue.rounding.leftFace _).mpr rfl⟩
  have ci : Continuous i := by unfold i; fun_prop
  have cf : Continuous f := (S.glue.rounding.leftProduct.1.continuous.comp ci).subtype_mk _
  have hc := C.outgoing.components.preimage cf
  have h0 : z ∈ f ⁻¹' range C.outgoing.incl :=
    ⟨a.a (rim p.1),Subtype.ext (left_center R₀ p.1).symm⟩
  letI : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  have hall := hc.eq_univ ⟨_,h0⟩
  have ht : f t ∈ range C.outgoing.incl := (Set.ext_iff.mp hall t).mpr (mem_univ _)
  have hit : i t = p := Prod.ext rfl (Subtype.ext (Prod.ext he.symm rfl))
  have hi : f t = C.incoming.incl x :=
    Subtype.ext ((congrArg S.glue.rounding.left hit).trans hp)
  exact Set.disjoint_left.mp C.separate ⟨x,hi.symm⟩ ht

lemma small_left (c : Collared C) :
    ∃ s : ℝ, 0 < s ∧ ∀ p, S.glue.rounding.left p ∈ Deep.outside c → s < ‖p.2.val‖ := by
  let V := c.right.j '' {t | t.2.val < c.right.width/2}
  have hv : IsOpen V := c.right.product.1.isOpenMap _ (isOpen_lt
    continuous_snd.subtype_val continuous_const)
  let z : leftHalf S.glue.rounding.radius := ⟨(0,0),by simp [square,S.glue.rounding.pos.trans S.glue.rounding.small],le_rfl⟩
  have hz : z.val = 0 := rfl
  have hall : (univ : Set (Rim k q)) ×ˢ {z} ⊆ S.glue.rounding.left ⁻¹' V := by
    rintro ⟨u,t⟩ ⟨_,h⟩
    obtain rfl : t = z := h
    exact ⟨_,half_pos c.right.pos,(c.right.base (a.a (rim u))).trans (left_center R₀ u).symm⟩
  obtain ⟨U,T,_,ho,hu,ht,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hv.preimage S.glue.rounding.leftProduct.1.continuous) hall
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (ht (mem_singleton z)))
  refine ⟨ε/2,half_pos hε,fun p hp => ?_⟩
  by_contra! hn
  have hm : p.2 ∈ T := hs (by
    rw [Metric.mem_ball,Subtype.dist_eq,hz,dist_zero_right]
    linarith)
  obtain ⟨t,ht',he⟩ := h (show p ∈ U ×ˢ T from ⟨hu (mem_univ _),hm⟩)
  exact hp ⟨t,show t.2.val ≤ c.right.width/2 from le_of_lt ht',he⟩

theorem deep_push (c : Collared C) (ρ : DRound.Rounding) :
    ∃ r s : ℝ, 0 < s ∧ s < r ∧ r < S.glue.rounding.radius ∧
      ∀ e : Width, 4*e.val ≤ s →
      ∃ (T : Transport R₀ ρ e r) (h : angle S.glue.rounding.radius ≃ₜ rounded ρ e S.glue.rounding.radius)
        (E : D.W.X ≃ₜ D.W.X),
      (∀ p, p.val ∉ square s → (h p).val = p.val) ∧
      (∀ z x, E (raw R₀ (z,x)) = T.chart (z,h x)) ∧
      (∀ y ∉ range S.glue.rounding.chart, (E : D.W.X → D.W.X) =ᶠ[𝓝 y] id) ∧
      let J := transportPush S.glue.toPushout E
      (∀ x, J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old) ∧
      ∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) J.old x := by
  let := D.compact
  obtain ⟨b,r,hb,hbr,hr,hT⟩ := transports R₀ ρ
  obtain ⟨t,ht,hleft⟩ := small_left S c
  obtain ⟨s,hs,hu⟩ := exists_between (lt_min ht (S.glue.rounding.pos.trans hb))
  obtain ⟨st,sb⟩ := lt_min_iff.mp hu
  refine ⟨r,s,hs,sb.trans hbr,hr,fun e he => ?_⟩
  obtain ⟨T⟩ := hT e (by linarith [e.property])
  obtain ⟨h,hh⟩ := sharp ρ e he (sb.trans (hbr.trans hr))
  obtain ⟨E,hE,ho⟩ := T.rechart (hb.trans hbr).le hr h (sb.trans hbr).le hh
  have fixed (x : C.W.X) (hx : S.glue.old x ∉ range S.glue.rounding.chart) :
      E ∘ S.glue.old =ᶠ[𝓝 x] S.glue.old :=
    S.glue.oldEmb.continuous.continuousAt.eventually (ho _ hx)
  refine ⟨T,h,E,hh,hE,ho,fun x => fixed _ (incoming S x),?_⟩
  intro x hx
  by_cases hmem : S.glue.old x ∈ range S.glue.rounding.chart
  · obtain ⟨p,rfl⟩ := (old_range R₀ x).mp hmem
    exact T.smooth_left h E hh hE p (st.trans (hleft _ hx))
  have hzone : S.glue.old x ∉ S.glue.rounding.zone := fun h => hmem (image_subset_range _ _ h)
  have hfoot : x ∉ range (C.outgoing.map ∘ a.a) := by
    rintro ⟨v,rfl⟩
    exact Deep.not_outgoing c _ hx
  intro n U f z hz
  have hemb := E.isEmbedding.comp S.glue.oldEmb
  by_cases hc : ContinuousAt f z
  · have heq : (E ∘ S.glue.old) ∘ f =ᶠ[𝓝 z] S.glue.old ∘ f :=
      (show Tendsto f (𝓝 z) (𝓝 x) by rw [← hz]; exact hc).eventually (fixed x hmem)
    exact (S.glue.original x hzone hfoot n U f z hz).trans (DGlue.chartsCongr D.W.smooth heq.symm)
  exact iff_of_false (fun h => hc h.1) (fun h => hc (hemb.isInducing.continuousAt_iff.mpr h.1))

end Cobordism
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
