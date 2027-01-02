import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Thom
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth

noncomputable section
open JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles Grass LineSpaces
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.RankOne
open ThomLevels OrientationSpec RankOneSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem signs : RankOneSpec.signs := by
  obtain ⟨E,he,a,hc,_,g,hg,ev,_⟩ := OrdinaryThom.lines.2
  obtain ⟨T,ht,h⟩ := hc.1
  obtain ⟨_,⟨cw⟩,_⟩ := LineClasses.classification
  let := cw
  let V := T.pullback (incl ℂ)
  have ea : E V h = res ℂ ℤ 2 a :=
    (hc.2.2 V h).2.2 T ht (incl ℂ)
      ⟨⟨fun _ => LinearEquiv.refl ℂ _,continuous_id,continuous_id⟩⟩
  obtain ⟨d,ed⟩ := (he V h).2.2.1
  refine ⟨T,ht,h,d,E V h,E V.dual d,(he V h).1,(he V.dual d).1,ed,g,hg,?_,?_⟩
  · rw [ea,ev]
  · rw [ed,ea,map_neg,LinearMap.neg_apply,ev,neg_neg]

lemma axis_eq (s : I) (hs : s ≠ 0) (ht : s ≠ 1) : axis s = chart s := by
  have h : (s : ℝ) ≠ 0 := fun e => hs (Subtype.ext e)
  have k : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr fun e => ht (Subtype.ext e.symm)
  unfold axis chart
  field_simp
  ring

theorem normalization : RankOneSpec.normalization := by
  intro A R c d hd M
  apply BasedMap.ext
  intro x
  have base : ∀ y : (sphereCW M).val, y = (sphereCW M).val.point →
      ((bottom A R c M).comp (bottomCell M)) y =
      ((d 0).comp (suspMap (suspMap (unit0 A R)))) y := by
    rintro _ rfl
    rw [BasedMap.point_eq,BasedMap.point_eq]
  change suspension (suspension S0) at x
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨t,y⟩
    by_cases ht : t = 0 ∨ t = 1
    · exact base _ (suspMk_eq_point (ht.imp_right Or.inl))
    induction y using Quot.ind with
    | _ q =>
      rcases q with ⟨u,z⟩
      by_cases hu : u = 0 ∨ u = 1 ∨ z = S0.point
      · exact base _ (suspMk_eq_point (Or.inr (Or.inr (suspMk_eq_point hu))))
      simp only [not_or] at ht hu
      have hz : z = Sum.inl PUnit.unit := by
        cases z with
        | inl a => rfl
        | inr b => exact (hu.2.2 rfl).elim
      subst z
      let w := suspMk _ t (suspMk S0 u (Sum.inl PUnit.unit))
      change c.h (incl ℂ (M.chart w)) = d 0 (suspMap (suspMap (unit0 A R)) w)
      rw [c.fiber _ _ (M.affine t u (bot_lt_iff_ne_bot.mpr ht.1)
        (lt_top_iff_ne_top.mpr ht.2) (bot_lt_iff_ne_bot.mpr hu.1)
        (lt_top_iff_ne_top.mpr hu.2.1)),axis_eq t ht.1 ht.2,axis_eq u hu.1 hu.2.1]
      unfold w
      rw [suspMap_mk,suspMap_mk,hd 0 t u ht.1 ht.2 hu.1 hu.2.1]
      let z : ℂ := ⟨chart t,chart u⟩
      change R.η 1 (OnePoint.some (fun _ => z)) =
        R.act (Equiv.refl _) (R.mul 1 0 (R.η 1 (OnePoint.some (fun _ => z))) (R.η 0 (OnePoint.some 0)))
      rw [R.id,R.add]
      congr 2
      funext j
      fin_cases j
      rfl

theorem orientation : RankOneSpec.orientation := by
  intro A R c d hd E i M
  refine ⟨_,rfl,_,rfl,?_⟩
  rw [normalization A R c d hd M]

open Projective Topology Frames
abbrev S := Stiefel ℂ 1 ⊤
abbrev V := ℕ → ℂ
abbrev col {s : WithTop ℕ} (a : Stiefel ℂ 1 s) := columns a 0

lemma col_ne {s : WithTop ℕ} (a : Stiefel ℂ 1 s) : col a ≠ 0 := by
  intro e
  have h := a.inj (e.trans (map_zero a.eval).symm)
  simpa using congrFun h 0

lemma span_col {s : WithTop ℕ} (a : Stiefel ℂ 1 s) :
    (spanMap a).space = Submodule.span ℂ {col a} := by
  ext v
  change v ∈ LinearMap.range a.eval ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x 0, ?_⟩
    unfold col columns
    rw [← map_smul]
    congr 1
    funext i
    fin_cases i
    simp
  · rintro ⟨c,rfl⟩
    exact ⟨c • Pi.single 0 1, map_smul _ _ _⟩

lemma plane_ext {s : WithTop ℕ} {a b : Plane ℂ 1 s} (e : a.space = b.space) : a = b := by
  cases a; cases b; congr

lemma eval_col {s : WithTop ℕ} (a : Stiefel ℂ 1 s) (x : Std ℂ 1) :
    a.eval x = x 0 • col a := by
  unfold col columns
  rw [← map_smul]
  congr 1
  funext i
  fin_cases i
  simp

lemma factor {a b : S} (h : spanMap a = spanMap b) :
    ∃ z : ℂ, star z * z = 1 ∧ col b = z • col a := by
  obtain ⟨g,rfl⟩ := Charts.same_span a b h
  let u : Std ℂ 1 := Pi.single 0 1
  exact ⟨g.val u 0, by simpa [pairing,u] using g.property u u, eval_col a (g.val u)⟩

lemma factor_unit {a b : S} {z : ℂ} (e : col b = z • col a) : star z * z = 1 := by
  have hz : z ≠ 0 := by rintro rfl; exact col_ne b (by rw [e,zero_smul])
  obtain ⟨w,hw,ew⟩ := factor (a := a) (b := b) (plane_ext (by
    rw [span_col,span_col,e,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hz)]))
  rwa [smul_left_injective ℂ (col_ne a) (e.symm.trans ew)]

local instance : Nonempty S := ⟨extend le_top (ThomRing.first ℂ 1)⟩

def Pos (v : V) (a : S) := ∃ r : ℝ, 0 < r ∧ col a = (r : ℂ) • v
def normFrame (v : V) := Classical.epsilon (Pos v)

lemma norm_eq {v : V} {a : S} (ha : Pos v a) : normFrame v = a := by
  have hb : Pos v (normFrame v) := Classical.epsilon_spec ⟨a,ha⟩
  obtain ⟨r,hr,er⟩ := ha
  obtain ⟨s,hs,es⟩ := hb
  have e : col (normFrame v) = ((s/r : ℝ) : ℂ) • col a := by
    rw [es,er,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hr.ne']
  have u := factor_unit e
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_eq_one] at u
  have h : s/r = 1 := by nlinarith [div_pos hs hr]
  rw [h,Complex.ofReal_one,one_smul] at e
  apply Charts.columns_injective
  funext i
  fin_cases i
  exact e

lemma norm_col (a : S) : normFrame (col a) = a := norm_eq ⟨1,one_pos,by simp⟩

def Bdd (n : ℕ) (v : V) := ∀ j, n ≤ j → v j = 0
lemma col_bdd {n : ℕ} (a : Frame ℂ 1 n) : Bdd n (col a) :=
  fun _ h => ThomRing.outside a _ h

lemma finite_col (a : S) : ∃ n, Bdd n (col a) := by
  obtain ⟨n,_,h,_⟩ := a.orth
  exact ⟨n,h _⟩

lemma finite_pos {v : V} (hv : v ≠ 0) {n : ℕ} (h : Bdd n v) :
    ∃ a : Frame ℂ 1 (n+1), Pos v (extend le_top a) := by
  have e : pad (n := n) (fun i => v i.val) = v := by
    funext j
    unfold pad
    split
    · rfl
    · exact (h j (by omega)).symm
  let x : NZ ℂ n := ⟨fun i => v i.val, by
    intro b
    apply hv
    rw [← e,b]
    ext
    simp [pad]⟩
  have hx : Pos v (extend le_top (frame (normalized x))) := by
    refine ⟨‖eucl x‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr (eucl_ne x)),?_⟩
    change columns (frame (normalized x)) 0 = _
    rw [column_frame]
    change pad (n := n) (((‖eucl x‖ : ℂ)⁻¹) • x.val) = _
    rw [pad_smul,Complex.ofReal_inv]
    exact congrArg (_ • ·) e
  exact ⟨_,hx⟩

lemma pos_exists {v : V} (hv : v ≠ 0) {n : ℕ} (h : Bdd n v) :
    Pos v (normFrame v) := by
  obtain ⟨a,hx⟩ := finite_pos hv h
  exact Classical.epsilon_spec ⟨_,hx⟩

lemma norm_cont {X : Type} [TopologicalSpace X] {f : X → V} (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (n : ℕ) (hb : ∀ x, Bdd n (f x)) :
    Continuous (fun x => normFrame (f x)) := by
  have e (x) : pad (n := n) (fun i => f x i.val) = f x := by
    funext j
    unfold pad
    split
    · rfl
    · exact (hb x j (by omega)).symm
  let g : X → NZ ℂ n := fun x => ⟨fun i => f x i.val, by
    intro b
    apply hn x
    rw [← e x,b]
    ext
    simp [pad]⟩
  have cg : Continuous g := (continuous_pi fun i : Fin (n+1) => (continuous_apply i.val).comp hf).subtype_mk _
  have ce : Continuous (extend (𝕜 := ℂ) (r := 1) (s := ↑(n+1 : ℕ)) le_top) :=
    continuous_iSup_rng (i := n+1) continuous_coinduced_rng
  apply (ce.comp (frame_cont.comp (normalized_continuous.comp cg))).congr
  intro x
  symm
  apply norm_eq
  refine ⟨‖eucl (g x)‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr (eucl_ne _)),?_⟩
  change columns (frame (normalized (g x))) 0 = _
  rw [column_frame]
  change pad (n := n) (((‖eucl (g x)‖ : ℂ)⁻¹) • (g x).val) = _
  rw [pad_smul,Complex.ofReal_inv]
  exact congrArg (_ • ·) (e x)

lemma stage_cont {Y : Type} [TopologicalSpace Y] {f : I × S → Y}
    (h : ∀ n, Continuous fun p : I × Frame ℂ 1 n => f (p.1,extend le_top p.2)) :
    Continuous f := by
  have ht (a : S) : Continuous (fun t : I => f (t,a)) := by
    obtain ⟨n,b,hb⟩ : ∃ n, ∃ b : Frame ℂ 1 n, extend le_top b = a := by
      obtain ⟨n,_,hz,hp⟩ := a.orth
      exact ⟨n,⟨a.eval,a.inj,n,le_rfl,hz,hp⟩,rfl⟩
    subst a
    exact (h n).comp (continuous_id.prodMk continuous_const)
  let g : S → C(I,Y) := fun a => ⟨_,ht a⟩
  have hg : Continuous g := by
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (h n).comp continuous_swap
  exact (hg.comp continuous_snd).eval continuous_fst

lemma col_cont (n : ℕ) : Continuous (col : Frame ℂ 1 n → V) :=
  (continuous_apply (0 : Fin 1)).comp (show Continuous (columns : Frame ℂ 1 n → _) from
    continuous_induced_dom)

def cons (z : ℂ) (v : V) : V
  | 0 => z
  | i+1 => v i

lemma cons_cont {X : Type} [TopologicalSpace X] {z : X → ℂ} {v : X → V}
    (hz : Continuous z) (hv : Continuous v) : Continuous fun x => cons (z x) (v x) := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact hz
  | succ i => exact (continuous_apply i).comp hv

lemma cons_bdd {n : ℕ} {v : V} (h : Bdd n v) (z : ℂ) : Bdd (n+1) (cons z v) := by
  rintro (_|j) hj
  · omega
  · exact h j (by omega)

lemma cons_ne {v : V} (h : v ≠ 0) (z : ℂ) : cons z v ≠ 0 :=
  fun e => h (funext fun i => congrFun e (i+1))

def mix (t : I) (v : V) := (t.val : ℂ) • v + (1 - (t.val : ℂ)) • cons 0 v

lemma mix_ne (t : I) {v : V} (hv : v ≠ 0) : mix t v ≠ 0 := by
  by_cases h : (t.val : ℂ) = 0
  · simpa [mix,h] using cons_ne hv 0
  intro e
  apply hv
  funext i
  induction i with
  | zero => simpa [mix,cons,h] using congrFun e 0
  | succ i ih =>
    change v i = 0 at ih
    simpa [mix,cons,ih,h] using congrFun e (i+1)

lemma mix_bdd {n : ℕ} {v : V} (hv : Bdd n v) (t : I) : Bdd (n+1) (mix t v) := by
  intro j hj
  simp [mix,hv j (by omega),cons_bdd hv 0 j hj]

lemma mix_cont (n : ℕ) :
    Continuous fun p : I × Frame ℂ 1 n => mix p.1 (col p.2) := by
  have h := (col_cont n).comp (continuous_snd (X := I))
  have t := Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_fst : Continuous (@Prod.fst I (Frame ℂ 1 n))))
  exact (t.smul h).add ((continuous_const.sub t).smul (cons_cont continuous_const h))

def rotate (t : I) (v : V) := cons t.val ((1 - (t.val : ℂ)) • v)

lemma rotate_ne (t : I) {v : V} (h : v ≠ 0) : rotate t v ≠ 0 := by
  intro e
  have ht : (t.val : ℂ) = 0 := congrFun e 0
  apply cons_ne h 0
  simpa [rotate,ht] using e

theorem sphere : RankOneSpec.sphere := by
  let shift : C(S,S) := ⟨fun a => normFrame (cons 0 (col a)), by
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    exact norm_cont (cons_cont continuous_const (col_cont n)) (fun a => cons_ne (col_ne a) 0)
      (n+1) (fun a => cons_bdd (col_bdd a) 0)⟩
  rw [RankOneSpec.sphere, contractible_iff_id_nullhomotopic]
  refine ⟨normFrame (cons 1 0),ContinuousMap.Homotopic.trans
    (ContinuousMap.Homotopic.symm (g := ContinuousMap.id S) (f := shift) ?_) ?_⟩
  · refine ⟨⟨⟨fun p => normFrame (mix p.1 (col p.2)),?_⟩,?_,?_⟩⟩
    · apply stage_cont
      exact fun n => norm_cont (mix_cont n) (fun p => mix_ne _ (col_ne _)) (n+1)
        (fun p => mix_bdd (col_bdd _) _)
    · intro a
      simp [mix,shift]
    · intro a
      simp [mix,norm_col]
  · refine ⟨⟨⟨fun p => normFrame (rotate p.1 (col p.2)),?_⟩,?_,?_⟩⟩
    · apply stage_cont
      intro n
      have t := Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        (continuous_fst : Continuous (@Prod.fst I (Frame ℂ 1 n))))
      apply norm_cont (cons_cont t ((continuous_const.sub t).smul ((col_cont n).comp continuous_snd)))
        (fun p => rotate_ne _ (col_ne _)) (n+1)
      intro p
      apply cons_bdd
      intro j hj
      simp [col_bdd p.2 j hj]
    · intro a
      simp [rotate,shift]
    · intro a
      simp [rotate]

abbrev spanQ : IsQuotientMap (spanMap : S → P) := (Charts.quotient ℂ 1 le_rfl).2
def ray (v : V) : P := spanMap (normFrame v)

lemma ray_space {v : V} (hne : v ≠ 0) {n : ℕ} (h : Bdd n v) :
    (ray v).space = Submodule.span ℂ {v} := by
  obtain ⟨r,hr,e⟩ := pos_exists hne h
  rw [ray,span_col,e,Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))]

lemma ray_cont {X : Type} [TopologicalSpace X] {f : X → V} (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (n : ℕ) (hb : ∀ x, Bdd n (f x)) :
    Continuous (fun x => ray (f x)) := spanQ.continuous.comp (norm_cont hf hn n hb)

lemma star_bdd {v : V} {n} (hv : Bdd n v) : Bdd n (star v) :=
  fun i hi => by simp [hv i hi]

lemma col_star_ne {s : WithTop ℕ} (a : Stiefel ℂ 1 s) : star (col a) ≠ 0 :=
  star_ne_zero.mpr (col_ne a)

abbrev Z := OnePoint ℂ

def param {n : ℕ} (a : Frame ℂ 1 n) (z : Z) : P :=
  OnePoint.rec (ray (cons 1 0)) (fun x => ray (cons x (star (col a)))) z

lemma param_space {n : ℕ} (a : Frame ℂ 1 n) (z : ℂ) :
    (param a (OnePoint.some z)).space = Submodule.span ℂ {cons z (star (col a))} :=
  ray_space (cons_ne (col_star_ne a) _) (cons_bdd (star_bdd (col_bdd a)) _)

lemma first_ne (v : V) : cons 1 v ≠ 0 := fun e => one_ne_zero (congrFun e 0 : (1 : ℂ) = 0)

lemma param_inf {n : ℕ} (a : Frame ℂ 1 n) :
    (param a ∞).space = Submodule.span ℂ {cons 1 (0 : V)} :=
  ray_space (first_ne _) (cons_bdd (n := 0) (fun _ _ => rfl) _)

def recip (z : Z) : ℂ := OnePoint.rec 0 (fun x => x⁻¹) z

open Filter Bornology
lemma param_cont (n : ℕ) : Continuous fun p : Frame ℂ 1 n × Z => param p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,z⟩
  induction z using OnePoint.rec with
  | coe z =>
    have h : Continuous (fun p : Frame ℂ 1 n × ℂ => ray (cons p.2 (star (col p.1)))) :=
      ray_cont (cons_cont continuous_snd ((col_cont n).comp continuous_fst).star)
        (fun p => cons_ne (col_star_ne _) _) (n+1)
        (fun p => cons_bdd (star_bdd (col_bdd _)) _)
    rw [ContinuousAt,nhds_prod_eq,OnePoint.nhds_coe_eq,← @Filter.map_id _ (𝓝 a),
      Filter.prod_map_map_eq,tendsto_map'_iff]
    rw [← nhds_prod_eq]
    exact h.continuousAt
  | infty =>
    have hr : ContinuousAt recip ∞ := by
      rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have h : Continuous (fun p : Frame ℂ 1 n × ℂ => ray (cons 1 (p.2 • star (col p.1)))) := by
      apply ray_cont (cons_cont continuous_const (continuous_snd.smul
        ((col_cont n).comp continuous_fst).star)) (fun _ => first_ne _) (n+1)
      intro p
      apply cons_bdd
      intro j hj
      simp [col_bdd p.1 j hj]
    have hc : ContinuousAt (fun p : Frame ℂ 1 n × Z => (p.1,recip p.2)) (a,∞) :=
      continuousAt_fst.prodMk_nhds (hr.comp continuousAt_snd)
    apply (h.continuousAt.comp hc).congr
    have hn : ∀ᶠ p : Frame ℂ 1 n × Z in 𝓝 (a,∞), p.2 ≠ OnePoint.some (0 : ℂ) :=
      (continuous_snd.continuousAt (x := (a,(∞ : Z)))).eventually
        (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty _).symm)
    filter_upwards [hn] with p hp
    rcases p with ⟨b,w⟩
    induction w using OnePoint.rec with
    | infty =>
      change ray (cons 1 ((0 : ℂ) • star (col b))) = ray (cons 1 0)
      rw [zero_smul]
    | coe x =>
      have hx : x ≠ 0 := fun h => hp (congrArg OnePoint.some h)
      apply plane_ext
      change (ray (cons 1 (x⁻¹ • star (col b)))).space = (param b (OnePoint.some x)).space
      rw [param_space,ray_space (first_ne _) (cons_bdd (n := n) (by
        intro j hj; simp [col_bdd b j hj]) _)]
      have he : cons 1 (x⁻¹ • star (col b)) = x⁻¹ • cons x (star (col b)) := by
        funext i
        cases i <;> simp [cons,hx]
      rw [he,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hx))]

variable {n m : ℕ}
lemma param_eq {a : Frame ℂ 1 n} {b : Frame ℂ 1 m} {x y : ℂ} :
    param a (OnePoint.some x) = param b (OnePoint.some y) ↔
    ∃ w : ℂ, star w * w = 1 ∧ col b = w • col a ∧ y = star w * x := by
  constructor
  · intro e
    have he := congrArg Plane.space e
    rw [param_space,param_space,Submodule.span_singleton_eq_span_singleton] at he
    obtain ⟨z,hz⟩ := he
    have hb : col b = star (z : ℂ) • col a := by
      funext i
      have h : z * star (col a i) = star (col b i) := congrFun hz (i+1)
      simpa [mul_comm] using congrArg star h.symm
    exact ⟨star (z : ℂ),factor_unit (a := extend le_top a) (b := extend le_top b) hb,hb,
      by rw [star_star]; exact (congrFun hz 0).symm⟩
  · rintro ⟨w,hw,hb,rfl⟩
    apply plane_ext
    rw [param_space,param_space,Submodule.span_singleton_eq_span_singleton]
    refine ⟨Units.mk0 (star w) (left_ne_zero_of_mul_eq_one hw),?_⟩
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change star w * star (col a i) = star (col b i)
      simp [hb]

lemma param_ne (a : Frame ℂ 1 n) (b : Frame ℂ 1 m) (x : ℂ) :
    param a (OnePoint.some x) ≠ param b ∞ := by
  intro e
  have he := congrArg Plane.space e.symm
  rw [param_space,param_inf,Submodule.span_singleton_eq_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  apply col_star_ne a
  funext i
  exact (congrFun hz (i+1)).symm.trans (mul_zero (z : ℂ))

variable (A : Utower)
def value (a : Frame ℂ 1 n) (z : Z) : A.level 1 :=
  OnePoint.rec (A.pt 1) (fun x => A.rep a (fun _ => x)) z

lemma rep_eq {a : Frame ℂ 1 n} {b : Frame ℂ 1 m} (x y : ℂ) :
    A.rep a (fun _ => x) = A.rep b (fun _ => y) ↔
    ∃ w : ℂ, star w * w = 1 ∧ col b = w • col a ∧ y = star w * x := by
  constructor
  · intro h
    have he := ThomRing.common A h
    have e : LinearMap.range a.eval = LinearMap.range b.eval :=
      congrArg (fun p => p.base.space) he
    have v : a.eval (fun _ => x) = b.eval (fun _ => y) :=
      congrArg (fun p => p.vector.val) he
    obtain ⟨w,hw,hb⟩ := factor (a := extend le_top a) (b := extend le_top b) (plane_ext e)
    change col b = w • col a at hb
    rw [eval_col,eval_col,hb,smul_smul] at v
    have eq : x = y*w := smul_left_injective ℂ (col_ne a) v
    exact ⟨w,hw,hb,by rw [eq,mul_comm y,← mul_assoc,hw,one_mul]⟩
  · rintro ⟨w,hw,hb,rfl⟩
    rw [← ThomRing.extend_rep A (Nat.le_add_right n m) a,
        ← ThomRing.extend_rep A (Nat.le_add_left m n) b]
    apply ThomRing.equalComplex
    · change (spanMap a).space = (spanMap b).space
      rw [span_col,span_col,hb,Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hw))]
    · change a.eval _ = b.eval _
      rw [eval_col,eval_col,hb,smul_smul,mul_comm (star w) x,mul_assoc,hw,mul_one]

lemma value_eq (a : Frame ℂ 1 n) (b : Frame ℂ 1 m) (x y : Z) :
    value A a x = value A b y ↔ param a x = param b y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Ne.symm (ThomRing.rep_ne A b _)) (Ne.symm (param_ne b a _))
  · exact iff_of_false (ThomRing.rep_ne A a _) (param_ne a b _)
  · exact (rep_eq A _ _).trans param_eq.symm

lemma param_cover (q : Plane ℂ 1 ↑n) :
    ∃ p : Frame ℂ 1 (n+1) × Z, param p.1 p.2 = extendPlane le_top q := by
  obtain ⟨a,rfl⟩ := Charts.span_surjective q
  let v : V := fun i => col a (i+1)
  have eq : col a = cons (col a 0) v := by funext i; cases i <;> rfl
  by_cases h : v = 0
  · let b := extend (WithTop.coe_le_coe.mpr (Nat.succ_pos n)) (ThomRing.first ℂ 1)
    refine ⟨(b,∞),plane_ext ?_⟩
    change (param b ∞).space = (spanMap a).space
    rw [param_inf,span_col,Submodule.span_singleton_eq_span_singleton]
    have hz : col a 0 ≠ 0 := by
      intro he
      apply col_ne a
      rw [eq,h,he]
      funext i
      cases i <;> rfl
    refine ⟨Units.mk0 _ hz,?_⟩
    conv => rhs; rw [eq,h]
    change col a 0 • cons 1 (0 : V) = _
    funext i
    cases i <;> simp [cons]
  have bv : Bdd n v := fun i hi => col_bdd a _ (by omega)
  obtain ⟨b,r,hr,eb⟩ := finite_pos (star_ne_zero.mpr h) (star_bdd bv)
  change col b = (r : ℂ) • star v at eb
  refine ⟨(b,OnePoint.some ((r : ℂ) * col a 0)),plane_ext ?_⟩
  change (param b _).space = (spanMap a).space
  rw [param_space,span_col,eq_comm,Submodule.span_singleton_eq_span_singleton]
  refine ⟨Units.mk0 _ (Complex.ofReal_ne_zero.mpr hr.ne'),?_⟩
  change (r : ℂ) • col a = _
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [cons,eb,v]

lemma param_surj (q : P) : ∃ n, ∃ p : Frame ℂ 1 n × Z, param p.1 p.2 = q := by
  obtain ⟨a,rfl⟩ := Charts.span_surjective q
  obtain ⟨n,_,hz,hp⟩ := a.orth
  let b : Frame ℂ 1 n := ⟨a.eval,a.inj,n,le_rfl,hz,hp⟩
  exact ⟨_,param_cover (spanMap b)⟩

lemma value_cover (x : OnePoint (Utotal 1 n)) :
    ∃ p : Frame ℂ 1 (n+1) × Z, value A p.1 p.2 = (A.U 1).inc n x := by
  induction x using OnePoint.rec with
  | infty =>
    exact ⟨(extend (WithTop.coe_le_coe.mpr (Nat.succ_pos n)) (ThomRing.first ℂ 1),∞),
      (A.basedInc 1 n).symm⟩
  | coe x =>
    obtain ⟨⟨a,v⟩,rfl⟩ := evaluationSurj (Models.standard ℂ 1 n) Charts.span_surjective x
    refine ⟨(extend (WithTop.coe_le_coe.mpr (Nat.le_succ n)) a,OnePoint.some (v 0)),?_⟩
    have hv : (fun _ : Fin 1 => v 0) = v := by funext i; fin_cases i; rfl
    change A.rep _ (fun _ => v 0) = A.rep a v
    rw [hv,ThomRing.extend_rep A (Nat.le_succ n)]

lemma value_surj (x : A.level 1) : ∃ n, ∃ p : Frame ℂ 1 n × Z, value A p.1 p.2 = x := by
  obtain ⟨n,y,rfl⟩ := (A.U 1).cover x
  exact ⟨_,value_cover A y⟩

lemma value_cont (n : ℕ) : Continuous fun p : Frame ℂ 1 n × Z => value A p.1 p.2 := by
  let : CompactSpace (Frame ℂ 1 n) := frameCompact
  let : T2Space (Frame ℂ 1 n) := frameHausdorff
  let : T2Space (OnePoint (Utotal 1 n)) := complexTotalHaus 1 n
  let : T2Space (Utotal 1 n) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal 1 n) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let f : ℂ → Std ℂ 1 := fun z _ => z
  have hp : IsProperMap f :=
    isProperMap_of_comp_of_t2 (continuous_pi fun _ => continuous_id) (continuous_apply 0) isProperMap_id
  have h := properFamily _ ((properEvaluation (Models.standard ℂ 1 n) inferInstance).comp
    (isProperMap_id.prodMap hp))
  apply (((A.U 1).emb n).continuous.comp h).congr
  rintro ⟨a,x⟩
  induction x using OnePoint.rec with
  | infty => exact A.basedInc 1 n
  | coe x => rfl

lemma compact_test {X Y D B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace D] [CompactSpace D] [TopologicalSpace B]
    {i : B → Y} (ci : Continuous i) {p : D → Y} (cp : Continuous p)
    (hp : ∀ b, ∃ d, p d = i b) {f : Y → X} (cf : Continuous (f ∘ p)) :
    Continuous (f ∘ i) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have e : (f ∘ i) ⁻¹' s = i ⁻¹' (p '' ((f ∘ p) ⁻¹' s)) := by
    ext b
    constructor
    · intro h
      obtain ⟨d,hd⟩ := hp b
      exact ⟨d,show f (p d) ∈ s by rw [hd]; exact h,hd⟩
    · rintro ⟨d,hd,ed⟩
      change f (i b) ∈ s
      rw [← ed]
      exact hd
  rw [e]
  exact (((hs.preimage cf).isCompact.image cp).isClosed).preimage ci

def toThom (q : P) : A.level 1 :=
  let p := (param_surj q).choose_spec.choose
  value A p.1 p.2

lemma toThom_param (a : Frame ℂ 1 n) (x : Z) :
    toThom A (param a x) = value A a x :=
  (value_eq A _ a _ x).mpr (param_surj (param a x)).choose_spec.choose_spec

lemma toThom_bij : Function.Bijective (toThom A) := by
  constructor
  · intro x y
    obtain ⟨n,⟨a,z⟩,rfl⟩ := param_surj x
    obtain ⟨m,⟨b,w⟩,rfl⟩ := param_surj y
    simp only [toThom_param]
    exact (value_eq A a b z w).mp
  · intro x
    obtain ⟨n,⟨a,z⟩,rfl⟩ := value_surj A x
    exact ⟨_,toThom_param A a z⟩

def homeo : P ≃ₜ A.level 1 where
  toEquiv := Equiv.ofBijective _ (toThom_bij A)
  continuous_toFun := by
    let : T2Space P := (Charts.planesT2 ℂ 1 le_rfl).2
    change Continuous (toThom A)
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    let : CompactSpace (Frame ℂ 1 (n+1)) := frameCompact
    exact compact_test (continuous_iSup_rng (i := n) continuous_coinduced_rng)
      (param_cont (n+1)) param_cover ((value_cont A _).congr fun p => (toThom_param A p.1 p.2).symm)
  continuous_invFun := by
    let : T2Space (A.U 1).space := (A.U 1).cw.hausdorff
    let e := Equiv.ofBijective _ (toThom_bij A)
    change Continuous e.symm
    apply continuous_iff_isClosed.mpr
    intro s hs
    apply ((A.U 1).finalTopology _).mpr
    intro n
    let : CompactSpace (Frame ℂ 1 (n+1)) := frameCompact
    have hc : Continuous (e.symm ∘ (A.U 1).inc n) := by
      apply compact_test ((A.U 1).emb n).continuous (value_cont A (n+1)) (value_cover A)
      apply (param_cont (n+1)).congr
      intro p
      exact (e.eq_symm_apply).mpr (toThom_param A p.1 p.2)
    exact hs.preimage hc

lemma homeo_param (a : Frame ℂ 1 n) (x : Z) :
    homeo A (param a x) = value A a x := toThom_param A a x

def chooseFrame (q : P) : S := (spanQ.surjective q).choose

lemma chosen (q : P) : spanMap (chooseFrame q) = q := (spanQ.surjective q).choose_spec

def dualFn (q : P) : P := ray (star (col (chooseFrame q)))

lemma dual_space (a : S) :
    (dualFn (spanMap a)).space = Submodule.span ℂ {star (col a)} := by
  obtain ⟨n,h⟩ := finite_col (chooseFrame (spanMap a))
  obtain ⟨z,hz,e⟩ := factor (a := a) (chosen (spanMap a)).symm
  rw [dualFn,ray_space (col_star_ne _) (star_bdd h),e,star_smul,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hz))]

lemma dual_mem (q : P) (v : V) : v ∈ q.space ↔ star v ∈ (dualFn q).space := by
  obtain ⟨a,rfl⟩ := spanQ.surjective q
  rw [dual_space,span_col,Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨star z, (star_smul _ _).symm⟩
  · rintro ⟨z,hz⟩
    exact ⟨star z,by simpa using congrArg star hz⟩

lemma dual_twice (q : P) : dualFn (dualFn q) = q := by
  apply plane_ext
  ext v
  simpa using ((dual_mem q v).trans (dual_mem (dualFn q) (star v))).symm

lemma dual_cont : Continuous dualFn := by
  apply spanQ.continuous_iff.mpr
  apply continuous_iSup_dom.mpr
  intro n
  apply continuous_coinduced_dom.mpr
  apply (ray_cont (col_cont n).star (fun a => col_star_ne a) n
    (fun a => star_bdd (col_bdd a))).congr
  intro a
  apply plane_ext
  exact (ray_space (col_star_ne a) (star_bdd (col_bdd a))).trans
    (dual_space (extend le_top a)).symm

def duality : P ≃ₜ P := ⟨⟨dualFn,dualFn,dual_twice,dual_twice⟩,dual_cont,dual_cont⟩

def slide (t : I) (q : P) : P := ray (mix t (col (chooseFrame q)))

lemma mix_smul (t : I) (z : ℂ) (v : V) : mix t (z • v) = z • mix t v := by
  funext j
  cases j <;> simp [mix,cons] <;> ring

lemma slide_space (t : I) (a : S) :
    (slide t (spanMap a)).space = Submodule.span ℂ {mix t (col a)} := by
  obtain ⟨n,h⟩ := finite_col (chooseFrame (spanMap a))
  obtain ⟨z,hz,e⟩ := factor (a := a) (chosen (spanMap a)).symm
  rw [slide,ray_space (mix_ne _ (col_ne _)) (mix_bdd h t),e,mix_smul,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hz))]

lemma slide_cont : Continuous fun p : I × P => slide p.1 p.2 := by
  apply spanQ.continuous_lift_prod_right
  apply stage_cont
  intro n
  apply (ray_cont (mix_cont n) (fun p => mix_ne _ (col_ne _)) (n+1)
    (fun p => mix_bdd (col_bdd _) _)).congr
  intro p
  apply plane_ext
  exact (ray_space (mix_ne _ (col_ne p.2)) (mix_bdd (col_bdd p.2) p.1)).trans
    (slide_space p.1 (extend le_top p.2)).symm

lemma slide_finish (q : P) : slide 1 q = q := by
  obtain ⟨a,rfl⟩ := spanQ.surjective q
  apply plane_ext
  rw [slide_space,span_col]
  simp [mix]

lemma slide_start (a : Frame ℂ 1 n) :
    slide 0 (dualFn (spanMap (extend le_top a))) = param a (OnePoint.some 0) := by
  let b := chooseFrame (dualFn (spanMap (extend le_top a)))
  have h : spanMap b = dualFn (spanMap (extend le_top a)) := chosen _
  have he := congrArg Plane.space h
  rw [span_col,dual_space,eq_comm,Submodule.span_singleton_eq_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  rw [← h]
  apply plane_ext
  rw [slide_space,param_space,eq_comm,Submodule.span_singleton_eq_span_singleton]
  refine ⟨z,?_⟩
  rw [show mix 0 (col b) = cons 0 (col b) by simp [mix]]
  rw [← hz]
  funext j
  cases j <;> simp [cons,extend,col,columns]
set_option maxHeartbeats 150000

lemma pad_two (x y : ℂ) : pad (n := 1) ![x,y] = cons x (cons y 0) := by
  funext j
  rcases j with _|(_|j)
  · rfl
  · rfl
  · simp [pad,cons]

lemma standard_col (a : Frame ℂ 1 1) (ha : ∀ v (j : Fin 1), a.eval v j.val = v j) :
    col a = cons 1 0 := by
  funext i
  cases i with
  | zero => simpa [col,columns,cons] using ha (Pi.single 0 1) 0
  | succ i => exact col_bdd a _ (Nat.succ_pos i)

lemma radial (a : Frame ℂ 1 1) (ha : col a = cons 1 0) (t : I) (ht : t ≠ 1) :
    slide t (spanMap (extend le_top a)) =
    param a (OnePoint.some (((t : ℝ) / (1 - t) : ℝ) : ℂ)) := by
  have he : 1 - (t.val : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun e => ht (Subtype.ext e.symm)))
  apply plane_ext
  rw [slide_space,param_space,eq_comm,Submodule.span_singleton_eq_span_singleton]
  refine ⟨Units.mk0 _ he,?_⟩
  change (1 - (t.val : ℂ)) • cons _ (star (col a)) = mix t (col a)
  rw [ha]
  funext i
  rcases i with _|(_|i)
  · simp [mix,cons,mul_div_cancel₀ _ he]
  · simp [mix,cons]
  · simp [mix,cons]

def pathMap : C(I × P,A.level 1) :=
  ⟨_,(homeo A).continuous.comp slide_cont⟩

def sectionMap : C(P,A.level 1) :=
  ⟨_,(pathMap A).continuous.comp ((continuous_const (y := (0 : I))).prodMk dual_cont)⟩

lemma sectionFormula (b : Frame ℂ 1 n) :
    sectionMap A (extendPlane le_top (spanMap b)) = A.rep b 0 :=
  (congrArg (homeo A) (slide_start b)).trans (homeo_param A b (OnePoint.some 0))

lemma startFormula (q : P) : pathMap A (0,q) = sectionMap A (duality q) :=
  congrArg (fun u => homeo A (slide 0 u)) (dual_twice q).symm

lemma finishFormula (q : P) : pathMap A (1,q) = homeo A q :=
  congrArg (homeo A) (slide_finish q)

lemma radiusFormula (a : Frame ℂ 1 1) (ea : col a = cons 1 0) (t : I) (ht : t ≠ 1) :
    pathMap A (t,spanMap (extend le_top a)) =
      A.rep a (fun _ => (((t : ℝ) / (1 - t) : ℝ) : ℂ)) :=
  (congrArg (homeo A) (radial a ea t ht)).trans (homeo_param A a
    (OnePoint.some (((t : ℝ) / (1 - t) : ℝ) : ℂ)))

theorem comparison : RankOneSpec.comparison := by
  intro B R
  obtain ⟨a,ha,hu⟩ := R.standard 1
  have ea := standard_col a ha
  let p : P := spanMap (extend le_top a)
  have ep : p.space = infinity := by
    change (spanMap a).space = _
    rw [span_col,ea,infinity,pad_two]
    rw [show cons 0 0 = 0 by funext j; cases j <;> rfl]
  refine ⟨⟨p,ep,duality,dual_mem,sectionMap B,fun _ b => sectionFormula B b,homeo B,?_,
    pathMap B,startFormula B,finishFormula B,?_,?_⟩⟩
  · have h : p = param a ∞ := plane_ext (by
      rw [param_inf]
      exact (span_col a).trans (congrArg (fun v : V => Submodule.span ℂ {v}) ea))
    rw [h,homeo_param]
    rfl
  · intro t ht
    exact (radiusFormula B a ea t ht).trans (hu _).symm
  · intro q z hq
    have e : q = param a (OnePoint.some z) := by
      apply plane_ext
      rw [hq,RankOneSpec.affine,pad_two,param_space,ea]
      have e : star (cons 1 0) = cons 1 0 := by
        funext i
        cases i <;> simp [cons]
      rw [e]
    rw [e,homeo_param,hu]
    rfl

set_option maxHeartbeats 600000
open CategoryTheory IndexGeometry.TOP05.Sequential

lemma strict_unique {X : BasedSpace.{0}} {E : Spectrum.{0}} {f g : suspensionSpectrum X ⟶ E}
    (h : ∀ x, f.level 0 x = g.level 0 x) : f = g := by
  apply SpectrumMap.ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    change suspension ((suspensionSpectrum X).stage n) at x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨t,y⟩
      exact (f.commute n t y).trans ((congrArg (fun z => E.structureMap n
        (suspMk (E.stage n) t z)) (ih y)).trans (g.commute n t y).symm)

lemma pull_realize {X Y : Spaces.Objects.{0}} (E : SequentialSpectrum.{0})
    (e : A.level 1 = E.obj.stage 2) (f : BasedMap X.val (A.level 1))
    (j : BasedMap Y.val X.val) (g : BasedMap Y.val (A.level 1))
    (h : ∀ x, f (j x) = g x) :
    localizeSpectrum.map (suspendMap (X := Y) (Y := X) j) ≫ realize A E e X f =
    realize A E e Y g := by
  unfold realize
  rw [← Functor.map_comp]
  apply congrArg localizeSpectrum.map
  apply ObjectProperty.hom_ext
  apply strict_unique
  intro y
  have cast_eq {B D : BasedSpace.{0}} (ed : B = D) {W : BasedSpace.{0}}
      (k : BasedMap W B) (w : W) :
      (show BasedMap W D from ed ▸ k) w = cast (congrArg (fun T : BasedSpace.{0} => ↥T) ed) (k w) := by
    subst D; rfl
  change (show BasedMap X.val (E.obj.stage 2) from e ▸ f) (j y) =
    (show BasedMap Y.val (E.obj.stage 2) from e ▸ g) y
  rw [cast_eq,cast_eq,h]

lemma cgP (q : P) : IsCGWH (based P q) := by
  let : T2Space P := (Charts.planesT2 ℂ 1 le_rfl).2
  refine ⟨?_,show WeakHausdorff.{0} P from weakHausdorff_of_t2⟩
  change UCompactlyGeneratedSpace.{0} P
  apply uCompactlyGeneratedSpace_of_isClosed
  intro s hs
  apply isClosed_iSup_iff.mpr
  intro n
  apply isClosed_coinduced.mpr
  let : CompactSpace (Frame ℂ 1 n) := frameCompact
  let : T2Space (Frame ℂ 1 n) := frameHausdorff
  apply isClosed_coinduced.mpr
  exact hs (CompHaus.of (Frame ℂ 1 n)) ⟨_,spanQ.continuous.comp
    (continuous_iSup_rng (i := n) continuous_coinduced_rng)⟩

lemma cgS : IsCGWH (compactify (Std ℂ 1)) := by
  change UCompactlyGeneratedSpace.{0} (OnePoint (Std ℂ 1)) ∧ WeakHausdorff.{0} (OnePoint (Std ℂ 1))
  exact ⟨inferInstance,weakHausdorff_of_t2⟩

lemma cp_cases (q : CP) : q.space = infinity ∨ ∃ z, q.space = RankOneSpec.affine z := by
  obtain ⟨v,rfl⟩ := line_quotient.surjective q
  rw [line_span]
  by_cases h : v.val 1 = 0
  · left
    have h0 : v.val 0 ≠ 0 := by
      intro e
      apply v.property
      funext i
      fin_cases i
      · exact e
      · exact h
    rw [infinity,pad_span_eq]
    refine ⟨Units.mk0 _ h0,?_⟩
    change v.val 0 • ![(1 : ℂ),0] = v.val
    funext i
    fin_cases i <;> simp [h]
  · right
    refine ⟨v.val 0 / v.val 1,?_⟩
    rw [RankOneSpec.affine,pad_span_eq]
    refine ⟨Units.mk0 _ h,?_⟩
    change v.val 1 • ![v.val 0 / v.val 1,1] = v.val
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ h]

lemma exists_affine (z : ℂ) : ∃ q : CP, q.space = RankOneSpec.affine z :=
  ⟨line ⟨![z,1],by intro h; simpa using congrFun h 1⟩,line_span _⟩

lemma exists_infinity : ∃ q : CP, q.space = infinity :=
  ⟨line ⟨![(1 : ℂ),0],by intro h; simpa using congrFun h 0⟩,line_span _⟩

theorem stableOrientation : RankOneSpec.stableOrientation := by
  refine ⟨ThomRing.result.2.2.2.1,?_⟩
  intro B R c d _ E i
  let j : BasedMap (compactify (Std ℂ 1)) (based P c.p) :=
    ⟨⟨fun x => c.h.symm (R.η 1 x),c.h.symm.continuous.comp (R.η 1).hom.continuous⟩, by
      change c.h.symm (R.η 1 (compactify (Std ℂ 1)).point) = c.p
      rw [BasedMap.point_eq]
      exact c.h.symm_apply_eq.mpr c.point.symm⟩
  have chart_eq (v : Std ℂ 1) : (j (OnePoint.some v) : P).space = RankOneSpec.affine (v 0) := by
    obtain ⟨q,hq⟩ := exists_affine (v 0)
    have eq : (j (OnePoint.some v) : P) = incl ℂ q := by
      apply c.h.symm_apply_eq.mpr
      have hv : (fun _ : Fin 1 => v 0) = v := by funext k; fin_cases k; rfl
      exact ((c.fiber (incl ℂ q) _ hq).trans (by rw [hv])).symm
    rw [eq]
    exact hq
  refine ⟨cgP c.p,cgS,j,chart_eq,?_,_,rfl,?_⟩
  · ext q
    constructor
    · rintro ⟨x,rfl⟩
      change OnePoint (Std ℂ 1) at x
      induction x using OnePoint.rec with
      | infty =>
        obtain ⟨r,hr⟩ := exists_infinity
        exact ⟨r,(plane_ext (a := incl ℂ r) (b := c.p) (hr.trans c.base.symm)).trans
          j.point_eq.symm⟩
      | coe v =>
        obtain ⟨r,hr⟩ := exists_affine (v 0)
        exact ⟨r,plane_ext (hr.trans (chart_eq v).symm)⟩
    · rintro ⟨r,rfl⟩
      rcases cp_cases r with h|⟨z,h⟩
      · exact ⟨_,j.point_eq.trans (plane_ext (c.base.trans h.symm))⟩
      · exact ⟨OnePoint.some (fun _ => z),plane_ext ((chart_eq _).trans h.symm)⟩
  · apply pull_realize
    exact fun y => c.h.apply_symm_apply (R.η 1 y)

end IndexGeometry.TOP05.RankOne
