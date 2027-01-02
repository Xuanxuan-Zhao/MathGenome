import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreMeridian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped ContDiff
open Filter Topology
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec
namespace Meridian
set_option maxHeartbeats 800000

def cut (n x : ℝ) := Real.smoothTransition (20*x-n)
lemma cs (n x : ℝ) : ContDiffAt ℝ ∞ (cut n) x :=
  Real.smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
lemma cm (n : ℝ) : Monotone (cut n) :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)
lemma cz {n x : ℝ} (h : 20*x ≤ n) : cut n x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma co {n x : ℝ} (h : n+1 ≤ 20*x) : cut n x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cn (n x : ℝ) : 0 ≤ cut n x := Real.smoothTransition.nonneg _
lemma cl (n x : ℝ) : cut n x ≤ 1 := Real.smoothTransition.le_one _

/- The switches start at 11/20, 13/20, 15/20 and 17/20, each lasting 1/20.
First compress the inverted radius, then turn on axial motion, then interpolate
to the round radius. Finally adjust the axial component of the normal vector.
The central planar curve is (A,P) and its transverse field is (L,M). -/
def D (b x : ℝ) := b*(1-x^2)/(1+x^2)
def T (b x : ℝ) := 1-D b x
def Q (b x : ℝ) := 2*b*x/(1+x^2)
def G (b x : ℝ) := 1-(1-b)*cut 11 x
def I (b x : ℝ) := G b x/(4*x)
def P (b x : ℝ) := (1-cut 15 x)*I b x + cut 15 x*Q b x
def A (b x : ℝ) := cut 13 x*T b x
def L (b x : ℝ) := 1-cut 13 x-cut 17 x*D b x
def M (b x : ℝ) := cut 13 x*Q b x

variable {b x y : ℝ}

lemma gp (hb : 0 < b) (hu : b < 1/4) (x : ℝ) : 0 < G b x := by
  unfold G
  nlinarith [cl 11 x]
lemma tp (hb : 0 < b) (hu : b < 1/4) (x : ℝ) : 0 < T b x := by
  unfold T D
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb.le (sq_nonneg x)]
lemma qp (hb : 0 < b) (hx : 0 < x) : 0 < Q b x := by unfold Q; positivity

lemma td (b x : ℝ) : HasDerivAt (T b) (4*b*x/(1+x^2)^2) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert ((((h.const_sub 1).const_mul b).fun_div (h.const_add 1)
    (by dsimp; positivity)).const_sub 1) using 1
  <;> first | rfl | (dsimp; ring)

lemma qd (b x : ℝ) : HasDerivAt (Q b) (2*b*(1-x^2)/(1+x^2)^2) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert (((hasDerivAt_id' x).const_mul (2*b)).fun_div (h.const_add 1)
    (by dsimp; positivity)) using 1
  <;> first | rfl | (dsimp; ring)

lemma idneg (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) :
    DifferentiableAt ℝ (I b) x ∧ deriv (I b) x < 0 := by
  have h := (((cs 11 x).differentiableAt (by simp)).hasDerivAt.const_mul (1-b)).const_sub 1
  have hi := h.fun_div ((hasDerivAt_id' x).const_mul 4) (by dsimp; positivity)
  refine ⟨hi.differentiableAt, ?_⟩
  rw [show deriv (I b) x = _ from hi.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  change -( (1-b)*deriv (cut 11) x) * (4*x) - G b x * (4*1) < 0
  exact sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by linarith)
      ((cm 11).deriv_nonneg))) (by positivity)) (mul_pos (gp hb hu x) (by norm_num)))

lemma ad (b x : ℝ) : HasDerivAt (A b)
    (deriv (cut 13) x*T b x + cut 13 x*(4*b*x/(1+x^2)^2)) x :=
  ((cs 13 x).differentiableAt (by simp)).hasDerivAt.mul (td b x)

lemma am (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) (hxy : x < y) :
    A b x ≤ A b y ∧ (A b x = A b y → cut 13 y = 0) := by
  have ht : T b x < T b y := by
    have h := strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
      (f := T b) (fun z _ => (td b z).continuousAt.continuousWithinAt) (by
        intro z hz
        have hz' : 0 < z := interior_subset hz
        rw [(td b z).deriv]
        positivity)
    exact h hx (hx.trans hxy) hxy
  unfold A
  have h := mul_le_mul_of_nonneg_right (cm 13 hxy.le) (tp hb hu x).le
  refine ⟨h.trans (mul_le_mul_of_nonneg_left ht.le (cn _ _)), fun e => ?_⟩
  exact le_antisymm (le_of_not_gt fun hp => (h.trans_lt
    (mul_lt_mul_of_pos_left ht hp)).ne e) (cn _ _)

lemma early (h : 20*x ≤ 15) (b : ℝ) : P b x = I b x := by
  simp [P, cz h]

lemma idec (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) (hxy : x < y) :
    I b y < I b x := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ)) (f := I b) _ _ hx (hx.trans hxy) hxy
  · exact fun z hz => (idneg hb hu hz).1.continuousAt.continuousWithinAt
  · exact fun z hz => (idneg hb hu (show 0 < z from interior_subset hz)).2


lemma late (h : 16 ≤ 20*x) (b : ℝ) : P b x = Q b x := by
  simp [P, co (show (15:ℝ)+1 ≤ 20*x by linarith)]

lemma det (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) (hy : x ≤ 1) :
    0 < deriv (A b) x*M b x - deriv (P b) x*L b x := by
  rw [(ad b x).deriv]
  have h₁ := mul_nonneg (show 0 ≤ deriv (cut 13) x from (cm 13).deriv_nonneg) (tp hb hu x).le
  have h₂ : 0 < 4*b*x/(1+x^2)^2 := by positivity
  have h₃ := qp hb hx
  unfold M L
  by_cases h : cut 13 x < 1
  · have hx' : 20*x < 14 := lt_of_not_ge fun e =>
      h.ne (co (by linarith))
    have he : P b =ᶠ[𝓝 x] I b := by
      filter_upwards [gt_mem_nhds (show x < 15/20 by linarith)] with z hz
      exact early (by linarith) b
    rw [he.deriv_eq, cz (show 20*x ≤ 17 by linarith), zero_mul, sub_zero]
    exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos (idneg hb hu hx).2 (sub_pos.mpr h))
      (mul_nonneg (add_nonneg h₁ (mul_nonneg (cn _ _) h₂.le)) (mul_nonneg (cn _ _) h₃.le)))
  · rw [le_antisymm (cl 13 x) (le_of_not_gt h), one_mul, one_mul, sub_self, zero_sub]
    apply sub_pos.mpr
    apply lt_of_le_of_lt _ (mul_pos (add_pos_of_nonneg_of_pos h₁ h₂) h₃)
    by_cases e : 20*x ≤ 17
    · simp [cz e]
    have he : P b =ᶠ[𝓝 x] Q b := by
      filter_upwards [lt_mem_nhds (show 16/20 < x by linarith)] with z hz
      exact late (by linarith) b
    rw [he.deriv_eq, (qd b x).deriv]
    have hh : 0 ≤ 1-x^2 := by nlinarith
    have hn := cn 17 x
    unfold D
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))

lemma pp (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) : 0 < P b x := by
  have hi := gp hb hu x
  have hi' : 0 < I b x := by unfold I; positivity
  have hq := qp hb hx
  unfold P
  rcases (cl 15 x).eq_or_lt with e|e
  · simpa [e] using hq
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) hi') (mul_nonneg (cn _ _) hq.le)

lemma pb (hb : 0 < b) (hx : 13 ≤ 20*x) : P b x ≤ b := by
  have hp : 0 < x := by linarith
  have hi : I b x ≤ b := by
    unfold I G
    rw [co (show (11:ℝ)+1 ≤ 20*x by linarith), div_le_iff₀ (by positivity)]
    nlinarith
  have hq : Q b x ≤ b := by
    unfold Q
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hb.le (sq_nonneg (x-1))]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (cl 15 x)))
    (mul_le_mul_of_nonneg_left hq (cn 15 x))).trans_eq (by ring)

lemma az (h : 20*x ≤ 13) (b : ℝ) : A b x = 0 := by simp [A, cz h]
lemma ao (b : ℝ) : A b 1 = 1 := by
  norm_num [A,T,D,co (show (13:ℝ)+1 ≤ 20*1 by norm_num)]

lemma ph (hb : 0 < b) (hu : b < 1/4) (hx : 1/2 ≤ x) :
    P b x ≤ 1/2 ∧ (P b x = 1/2 ↔ x = 1/2) := by
  have hi : I b (1/2) = 1/2 := by
    norm_num [I,G,cz (show (20:ℝ)*(1/2) ≤ 11 by norm_num)]
  rcases hx.eq_or_lt with e|e
  · subst x
    rw [early (by norm_num) b, hi]
    simp
  have hl : P b x < 1/2 := by
    by_cases h : 13 ≤ 20*x
    · exact (pb hb h).trans_lt (by linarith)
    rw [early (by linarith) b]
    exact (idec hb hu (by norm_num) e).trans_eq hi
  exact ⟨hl.le, iff_of_false hl.ne e.ne'⟩

attribute [local fun_prop] cs
lemma smooth (b : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (A b) x ∧ ContDiffAt ℝ ∞ (P b) x ∧
    ContDiffAt ℝ ∞ (L b) x ∧ ContDiffAt ℝ ∞ (M b) x := by
  unfold A P L M T Q I G D
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := positivity)


variable {k : ℕ}
def raw (b : ℝ) (p : E k × ℝ) : ℝ × E k :=
  (A b ‖p.1‖ + p.2*L b ‖p.1‖, (-((P b ‖p.1‖ + p.2*M b ‖p.1‖)/‖p.1‖)) • p.1)

def bend (b : ℝ) (p : E k × ℝ) : ℝ × E k :=
  cut 6 ‖p.1‖ • raw b p

lemma agree (b : ℝ) {p : E k × ℝ} (h : 7 ≤ 20*‖p.1‖) : bend b p = raw b p := by
  simp [bend, co (show (6:ℝ)+1 ≤ 20*‖p.1‖ by linarith)]

lemma bs (b : ℝ) (p : E k × ℝ) : ContDiffAt ℝ ∞ (bend b) p := by
  by_cases h : p.1 = 0
  · apply (contDiffAt_const (c := (0 : ℝ × E k))).congr_of_eventuallyEq
    filter_upwards [(show ContinuousAt (fun q : E k × ℝ => ‖q.1‖) p from
      continuous_fst.norm.continuousAt).eventually (gt_mem_nhds
        (show ‖p.1‖ < 6/20 by simp [h]))] with q hq
    simp [bend, cz (show 20*‖q.1‖ ≤ 6 by change ‖q.1‖ < 6/20 at hq; linarith)]
  have hn : ContDiffAt ℝ ∞ (fun q : E k × ℝ => ‖q.1‖) p := contDiffAt_fst.norm ℝ h
  obtain ⟨ha,hp,hl,hm⟩ := smooth b (x := ‖p.1‖) (norm_pos_iff.mpr h)
  have ha1 := ha.comp p hn
  have hp1 := hp.comp p hn
  have hl1 := hl.comp p hn
  have hm1 := hm.comp p hn
  exact ((cs 6 _).comp p hn).smul ((ha1.add (contDiffAt_snd.mul hl1)).prodMk
    (((hp1.add (contDiffAt_snd.mul hm1)).div hn (norm_ne_zero_iff.mpr h)).neg.smul contDiffAt_fst))

lemma axisEq (b : ℝ) {u : E k} (hu : 1/2 ≤ ‖u‖) :
    bend b (u,0) = (A b ‖u‖, (-(P b ‖u‖/‖u‖)) • u) := by
  rw [agree b (by dsimp; linarith)]
  simp [raw]

lemma rad {z : ℝ} {u : E k} (hz : 0 < z) (hu : 0 < ‖u‖) :
    ‖(-(z/‖u‖)) • u‖ = z := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hu.ne']

lemma innerEq (b : ℝ) {u : E k} (hu : ‖u‖ = 1/2) :
    ∀ᶠ p in 𝓝 (u,(0:ℝ)), bend b p = (p.2, (-(4*‖p.1‖^2)⁻¹ : ℝ) • p.1) := by
  filter_upwards [(show Continuous (fun q : E k × ℝ => ‖q.1‖) from continuous_fst.norm).continuousAt.eventually
    (Ioo_mem_nhds (show 7/20 < ‖(u,(0:ℝ)).1‖ by dsimp; linarith)
      (show ‖(u,(0:ℝ)).1‖ < 11/20 by dsimp; linarith))] with p hp
  change 7/20 < ‖p.1‖ ∧ ‖p.1‖ < 11/20 at hp
  rw [agree b (by linarith)]
  simp [raw, A, L, M, early (show 20*‖p.1‖ ≤ 15 by linarith), I, G,
    cz (show 20*‖p.1‖ ≤ 11 by linarith), cz (show 20*‖p.1‖ ≤ 13 by linarith),
    cz (show 20*‖p.1‖ ≤ 17 by linarith)]
  congr 1
  ring

lemma outerEq (b : ℝ) :
    ∀ᶠ R : ℝ in 𝓝 1, ∀ u : E k, ‖u‖ = R → ∀ v : ℝ, |v| ≤ 1/2 →
      bend b (u,v) = (1-b*(1+v)*(1-‖u‖^2)/(1+‖u‖^2), -(2*b*(1+v)/(1+‖u‖^2)) • u) := by
  filter_upwards [lt_mem_nhds (show (18:ℝ)/20 < 1 by norm_num)] with R h u e v _
  subst R
  have hn : 0 < ‖u‖ := by linarith
  rw [agree b (by dsimp; linarith)]
  simp only [raw, A, L, M, late (show 16 ≤ 20*‖u‖ by linarith), Q, T, D,
    co (show (13:ℝ)+1 ≤ 20*‖u‖ by linarith), co (show (17:ℝ)+1 ≤ 20*‖u‖ by linarith)]
  apply Prod.ext
  · dsimp; ring
  · dsimp
    congr 2
    field_simp

lemma uniqueR (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) (hxy : x < y)
    (ha : A b x = A b y) : P b x ≠ P b y := by
  have hz := (am hb hu hx hxy).2 ha
  have hy : 20*y < 14 := by
    by_contra! h
    rw [co (show (13:ℝ)+1 ≤ 20*y by linarith)] at hz
    norm_num at hz
  rw [early (by linarith) b, early (x := y) (by linarith) b]
  exact (idec hb hu hx hxy).ne'

lemma inj (hb : 0 < b) (hu : b < 1/4) :
    Set.InjOn (fun u : E k => bend b (u,0)) {u | 1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
  intro u h v g e
  have hx : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) h.1
  have hy : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) g.1
  dsimp only at e
  rw [axisEq b h.1, axisEq b g.1, Prod.mk.injEq] at e
  have eq := congrArg norm e.2
  rw [rad (pp hb hu hx) hx, rad (pp hb hu hy) hy] at eq
  have hn : ‖u‖ = ‖v‖ := by
    rcases lt_trichotomy ‖u‖ ‖v‖ with h'|h'|h'
    · exact (uniqueR hb hu hx h' e.1 eq).elim
    · exact h'
    · exact (uniqueR hb hu hy h' e.1.symm eq.symm).elim
  have he := e.2
  rw [← hn] at he
  exact smul_right_injective _ (neg_ne_zero.mpr (div_pos (pp hb hu hx) hx).ne') he

lemma solve {a p l m r v : ℝ} (hd : 0 < a*m-p*l)
    (ht : a*r+v*l = 0) (hr : p*r+v*m = 0) : r = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*m-p*l)*r = 0 by linear_combination m*ht-l*hr)).resolve_left hd.ne'
  · apply (mul_eq_zero.mp (show (a*m-p*l)*v = 0 by linear_combination a*hr-p*ht)).resolve_left hd.ne'

lemma along {f g R V : ℝ → ℝ} {r v : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hR : HasDerivAt R r 0) (hV : HasDerivAt V v 0) (e : R 0 = x) (z : V 0 = 0) :
    HasDerivAt (fun t => f (R t) + V t*g (R t)) (deriv f x*r + v*g x) 0 := by
  have h := ((hf.differentiableAt (by simp)).hasDerivAt.comp_of_eq 0 hR e.symm).fun_add
    (hV.fun_mul ((hg.differentiableAt (by simp)).hasDerivAt.comp_of_eq 0 hR e.symm))
  simpa only [Function.comp_apply, e, z, zero_mul, add_zero] using h


/- Along a line in the kernel, differentiating the output norm gives zero
radial speed. Once the input radial speed also vanishes, differentiating
the vector component leaves only a nonzero scalar times the input velocity. -/
lemma radialKernel {U : ℝ → E k} {Z W : ℝ → ℝ} {w : E k} {a z r : ℝ}
    (hu : HasDerivAt U w 0) (hz : HasDerivAt Z z 0) (ha : HasDerivAt W a 0)
    (hr : HasDerivAt (fun t => ‖U t‖) r 0)
    (hp : 0 < Z 0) (hn : 0 < ‖U 0‖)
    (he : HasDerivAt (fun t => (W t, (-(Z t/‖U t‖)) • U t)) (0 : ℝ × E k) 0) :
    a = 0 ∧ z = 0 ∧ (r = 0 → w = 0) := by
  have hs := (hz.fun_div hr hn.ne').neg.smul hu
  have e := (ha.prodMk hs).unique he
  have es := congrArg Prod.snd e
  change (-(Z 0/‖U 0‖)) • w + (-((z*‖U 0‖ - Z 0*r)/‖U 0‖^2)) • U 0 = 0 at es
  have hs0 : HasDerivAt (fun t => (-(Z t/‖U t‖)) • U t) 0 0 := es ▸ hs
  have hne : (-(Z 0/‖U 0‖)) • U 0 ≠ 0 := norm_pos_iff.mp ((rad hp hn).symm ▸ hp)
  have hd : DifferentiableAt ℝ norm ((-(Z 0/‖U 0‖)) • U 0) :=
    (contDiffAt_norm ℝ (n := ∞) hne).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hs0
  rw [map_zero] at hh
  have hzero : HasDerivAt Z 0 0 := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [hz.continuousAt.eventually (lt_mem_nhds hp),
      hr.continuousAt.eventually (lt_mem_nhds hn)] with t ht ht'
    exact (rad ht ht').symm
  have ez := hz.unique hzero
  refine ⟨congrArg Prod.fst e, ez, fun er => ?_⟩
  simp only [er, ez, zero_mul, mul_zero, sub_zero, zero_div, neg_zero, zero_smul, add_zero] at es
  exact (smul_eq_zero.mp es).resolve_left (neg_ne_zero.mpr (div_pos hp hn).ne')

lemma rank (hb : 0 < b) (hu : b < 1/4) {u : E k} (hx : 1/2 ≤ ‖u‖) (hy : ‖u‖ ≤ 1) :
    Function.Injective (fderiv ℝ (bend b) (u,0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨w,v⟩ hw
  let U : ℝ → E k := fun t => u + t • w
  let V : ℝ → ℝ := fun t => t*v
  have eu : U 0 = u := by simp [U]
  have ev : V 0 = 0 := by simp [V]
  have hU : HasDerivAt U w 0 := by
    simpa [U] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u)
  have hV : HasDerivAt V v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const v
  have hn : 0 < ‖u‖ := by linarith
  have hR := (hU.differentiableAt.norm ℝ (by rw [eu]; exact norm_pos_iff.mp hn)).hasDerivAt
  obtain ⟨ha,hp,hl,hm⟩ := smooth b hn
  have er : ‖U 0‖ = ‖u‖ := by rw [eu]
  have ht := along ha hl hR hV er ev
  have hz := along hp hm hR hV er ev
  have hd := ((bs b (u,0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hU.prodMk hV) (by simp [eu, ev])
  rw [hw] at hd
  obtain ⟨et,ez,ew⟩ := radialKernel hU hz ht hR
    (by rw [ev, zero_mul, add_zero, er]; exact pp hb hu hn)
    (by rwa [er]) (by
      apply hd.congr_of_eventuallyEq
      filter_upwards [hR.continuousAt.eventually (lt_mem_nhds
        (show 7/20 < ‖U 0‖ by linarith))] with t h
      exact (agree b (p := (U t,V t)) (by change 7/20 < ‖U t‖ at h; dsimp; linarith)).symm)
  obtain ⟨e₁,e₂⟩ := solve (det hb hu hn hy) et ez
  exact Prod.ext (ew e₁) e₂


lemma mono (hb : 0 < b) (hu : b < 1/4) (hx : 0 < x) (hxy : x ≤ y) :
    A b x ≤ A b y := by
  rcases hxy.eq_or_lt with e|e
  · exact le_of_eq (congrArg _ e)
  exact (am hb hu hx e).1

lemma levels (hb : 0 < b) (hu : b < 1/4) {c d : ℝ}
    (hc : 0 < c) (hcd : c < d) (hd : d < 1-2*b) :
    ∃ r s : ℝ, 1/2 < r ∧ r < s ∧ s < 1 ∧ A b r = c ∧ A b s = d := by
  have iv := intermediate_value_Icc (show (1:ℝ)/2 ≤ 1 by norm_num)
    (f := A b) (fun z _ => (ad b z).continuousAt.continuousWithinAt)
  have h0 : A b (1/2) = 0 := az (by norm_num) b
  rw [h0, ao] at iv
  obtain ⟨r,hr,er⟩ := iv (show c ∈ Set.Icc (0:ℝ) 1 from ⟨hc.le, by linarith⟩)
  obtain ⟨s,hs,es⟩ := iv (show d ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
  refine ⟨r,s,hr.1.lt_of_ne ?_,?_,hs.2.lt_of_ne ?_,er,es⟩
  · intro e
    rw [← e,h0] at er
    exact hc.ne er
  · by_contra! h
    have := mono hb hu (show 0 < s by linarith [hs.1]) h
    linarith
  · intro e
    rw [e,ao] at es
    linarith

end Meridian
open Meridian

theorem meridian_exists : meridianStatement := by
  intro k _ b c d hb hu hc hcd hd
  obtain ⟨r,s,hr,hrs,hs,er,es⟩ := levels hb hu hc hcd hd
  refine ⟨bend b,r,s,hr,hrs,hs,bs b,fun _ h => innerEq b h,outerEq b,inj hb hu,?_⟩
  intro u hx hy
  have hn : 0 < ‖u‖ := by linarith
  have hp := pp hb hu hn
  refine ⟨rank hb hu hx hy,?_⟩
  rw [axisEq b hx]
  dsimp only
  rw [rad hp hn]
  have top := ao b
  refine ⟨mul_nonneg (cn _ _) (tp hb hu _).le, (mono hb hu hn hy).trans_eq top,
    ⟨?_,fun e => e.symm ▸ top⟩, hp, (ph hb hu hx).1, (ph hb hu hx).2,
    ?_, fun h => er ▸ mono hb hu (by linarith) h, fun h => (mono hb hu hn h).trans_eq es⟩
  · intro e
    by_contra ne
    have hz := (am hb hu hn (hy.lt_of_ne ne)).2 (e.trans top.symm)
    rw [co (show (13:ℝ)+1 ≤ 20*1 by norm_num)] at hz
    norm_num at hz
  · intro h
    apply pb hb
    by_contra! g
    rw [az g.le] at h
    exact lt_irrefl _ h

end IndexGeometry.TOP08.OpenCore

