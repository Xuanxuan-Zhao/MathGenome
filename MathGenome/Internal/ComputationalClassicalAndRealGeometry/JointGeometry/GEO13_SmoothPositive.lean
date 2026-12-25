import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SmoothPositive
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_03
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology

namespace JointGeometry.Nash.SmoothPositive

open OrderedRing (Term Formula Sign)

noncomputable section

open private embedded_open analyticMap_of_localExtension semialgebraic_univ
  graphSet graphSet_iff coordinates_split_left coordinates_split_right
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem eval_analytic {n : ℕ} (p : Term ℝ n) (x : Euclidean n) :
    AnalyticAt ℝ (fun y : Euclidean n => p.eval id (coordinates n y)) x := by
  induction p with
  | const => exact analyticAt_const
  | var i => exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).analyticAt x
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
  | neg p hp => exact hp.neg

private theorem sqrt_analytic {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ Real.sqrt r := by
  have h : AnalyticAt ℝ (fun x => Real.exp (Real.log x * (1 / 2))) r :=
    ((analyticAt_log hr).mul analyticAt_const).rexp
  apply h.congr
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ((Real.sqrt_eq_rpow x).trans (Real.rpow_def_of_pos hx _)).symm

private theorem smooth_continuous {n : ℕ} (e : Expression n) :
    Continuous (fun z : Euclidean n × ℝ => e.smooth z.1 z.2) := by
  induction e with
  | polynomial p =>
    exact (continuous_iff_continuousAt.mpr (fun x => (eval_analytic p x).continuousAt)).comp
      continuous_fst
  | combine upper a b ha hb =>
    exact ((ha.add hb).add (continuous_const.mul
      (Real.continuous_sqrt.comp (((ha.sub hb).pow 2).add (continuous_snd.pow 2))))).div_const 2

private theorem smooth_analytic {n : ℕ} (e : Expression n) :
    AnalyticOnNhd ℝ (fun z : Euclidean n × ℝ => e.smooth z.1 z.2) {z | 0 < z.2} := by
  intro z hz
  have ht : 0 < z.2 := hz
  induction e with
  | polynomial p =>
    exact (eval_analytic p z.1).comp ((ContinuousLinearMap.fst ℝ (Euclidean n) ℝ).analyticAt z)
  | combine upper a b ha hb =>
    have hs := (ContinuousLinearMap.snd ℝ (Euclidean n) ℝ).analyticAt z
    have hd := ((ha.sub hb).pow 2).add (hs.pow 2)
    have hp : 0 < (a.smooth z.1 z.2 - b.smooth z.1 z.2)^2 + z.2^2 := by positivity
    have hroot : AnalyticAt ℝ (fun w : Euclidean n × ℝ =>
        Real.sqrt ((a.smooth w.1 w.2 - b.smooth w.1 w.2)^2 + w.2^2)) z :=
      (sqrt_analytic hp).comp (f := fun w : Euclidean n × ℝ =>
        (a.smooth w.1 w.2 - b.smooth w.1 w.2)^2 + w.2^2) hd
    exact ((ha.add hb).add (analyticAt_const.mul hroot)).div_const

private theorem smooth_zero {n : ℕ} (e : Expression n) (x : Euclidean n) :
    e.smooth x 0 = e.hard x := by
  induction e with
  | polynomial => rfl
  | combine upper a b ha hb =>
    cases upper <;> simp only [Expression.smooth, ha, hb, Expression.hard, zero_pow
      (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs, Bool.false_eq_true,
      ite_false, ite_true]
    · rcases le_total (a.hard x) (b.hard x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    · rcases le_total (a.hard x) (b.hard x) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring

private theorem smooth_slice_analytic {n : ℕ} (e : Expression n) (x : Euclidean n)
    {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (fun s => e.smooth x s) t :=
  (smooth_analytic e (x, t) ht).comp (analyticAt_const.prod analyticAt_id)

private theorem combine_deriv {u v : ℝ → ℝ} {t du dv : ℝ} (ht : 0 < t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (s : ℝ) :
    let r := Real.sqrt ((u t - v t)^2 + t^2)
    let w := (1 + s * (u t - v t) / r) / 2
    HasDerivAt (fun z => (u z + v z + s * Real.sqrt ((u z - v z)^2 + z^2)) / 2)
      (w * du + (1 - w) * dv + s * t / r / 2) t := by
  dsimp only
  have hp : 0 < (u t - v t)^2 + t^2 := by positivity
  have hr : Real.sqrt ((u t - v t)^2 + t^2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have h := (((hu.sub hv).pow 2).add ((hasDerivAt_id t).pow 2)).sqrt hp.ne'
  convert ((hu.add hv).add (h.const_mul s)).div_const 2 using 1
  · rfl
  · change _ = (du + dv + s * ((2 * (u t - v t)^1 * (du - dv) +
      2 * t^1 * 1) / (2 * Real.sqrt ((u t - v t)^2 + t^2)))) / 2
    simp only [pow_one, mul_one]
    field_simp
    ring

private theorem combine_bound {u v : ℝ → ℝ} {t du dv A B : ℝ} (ht : 0 < t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hdu : |du| ≤ A) (hdv : |dv| ≤ B)
    {s : ℝ} (hs : |s| = 1) :
    |deriv (fun z => (u z + v z + s * Real.sqrt ((u z - v z)^2 + z^2)) / 2) t| ≤
      max A B + 1 / 2 := by
  let r := Real.sqrt ((u t - v t)^2 + t^2)
  let w := (1 + s * (u t - v t) / r) / 2
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hsr : r^2 = (u t - v t)^2 + t^2 := Real.sq_sqrt (by positivity)
  have abs_le_r (a : ℝ) (ha : a^2 ≤ r^2) : |a| ≤ r := by
    by_contra! h
    have hmul := mul_self_lt_mul_self hr.le h
    rw [← sq, ← sq, sq_abs] at hmul
    exact (not_lt_of_ge ha) hmul
  have ha : |u t - v t| ≤ r := abs_le_r _ (by rw [hsr]; nlinarith [sq_nonneg t])
  have hb : |t| ≤ r := abs_le_r _ (by rw [hsr]; nlinarith [sq_nonneg (u t - v t)])
  have hw : |s * (u t - v t) / r| ≤ 1 := by
    rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact ha
  have h0 : 0 ≤ w := by dsimp [w]; linarith [(abs_le.mp hw).1]
  have h1 : 0 ≤ 1 - w := by dsimp [w]; linarith [(abs_le.mp hw).2]
  have he : |s * t / r / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_div, abs_mul, hs, one_mul, abs_of_pos hr, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rwa [div_le_iff₀ hr, one_mul]
  rw [(combine_deriv ht hu hv s).deriv]
  change |w * du + (1 - w) * dv + s * t / r / 2| ≤ _
  calc
    _ ≤ |w * du + (1 - w) * dv| + |s * t / r / 2| := abs_add_le _ _
    _ ≤ (|w * du| + |(1 - w) * dv|) + 1 / 2 := add_le_add (abs_add_le _ _) he
    _ ≤ max A B + 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
      have hA := mul_le_mul_of_nonneg_left (hdu.trans (le_max_left A B)) h0
      have hB := mul_le_mul_of_nonneg_left (hdv.trans (le_max_right A B)) h1
      linarith

private theorem derivative_bound {n : ℕ} (e : Expression n) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x t, 0 < t → |deriv (fun s => e.smooth x s) t| ≤ b := by
  induction e with
  | polynomial p =>
    refine ⟨0, le_rfl, ?_⟩
    intro x t ht
    simp [Expression.smooth]
  | combine upper a b ha hb =>
    obtain ⟨A, hA, hda⟩ := ha
    obtain ⟨B, hB, hdb⟩ := hb
    refine ⟨max A B + 1 / 2, by positivity, ?_⟩
    intro x t ht
    exact combine_bound ht (smooth_slice_analytic a x ht).differentiableAt.hasDerivAt
      (smooth_slice_analytic b x ht).differentiableAt.hasDerivAt (hda x t ht) (hdb x t ht)
      (show |(if upper then 1 else -1 : ℝ)| = 1 by cases upper <;> norm_num)

theorem smoothApproximation : Specs.GEO13_SmoothPositive.SmoothApproximation := by
  intro n e
  have hc (x : Euclidean n) : Continuous (fun t => e.smooth x t) :=
    (smooth_continuous e).comp (continuous_const.prodMk continuous_id)
  obtain ⟨b, hb, hdb⟩ := derivative_bound e
  refine ⟨smooth_continuous e, smooth_analytic e, smooth_zero e, b, hb, hdb, ?_⟩
  have he (x : Euclidean n) (t : ℝ) (ht : 0 ≤ t) :
      |e.smooth x t - e.hard x| ≤ b * t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [smooth_zero]
    obtain ⟨r, hr, heq⟩ := exists_deriv_eq_slope (fun s => e.smooth x s) ht
      (hc x).continuousOn (fun y hy => (smooth_slice_analytic e x hy.1).differentiableAt.differentiableWithinAt)
    have h := hdb x r hr.1
    rwa [heq, sub_zero, abs_div, abs_of_pos ht, div_le_iff₀ ht, smooth_zero] at h
  refine ⟨he, ?_⟩
  intro c hbc x
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      ((hc x).sub (continuous_const.mul continuous_id)).continuousOn
    intro t ht
    rw [interior_Ici] at ht
    have h := ((smooth_slice_analytic e x ht).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id t).const_mul c)).deriv
    change deriv (fun s => e.smooth x s - c * s) t < 0
    change deriv (fun s => e.smooth x s - c * s) t = _ at h
    rw [h, mul_one]
    linarith [(abs_le.mp (hdb x t ht)).2]
  · apply tendsto_atBot.2
    intro y
    filter_upwards [eventually_ge_atTop (max 0 ((e.hard x - y) / (c - b)))] with t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have ht1 : e.hard x - y ≤ t * (c - b) :=
      (div_le_iff₀ (sub_pos.mpr hbc)).mp ((le_max_right _ _).trans ht)
    linarith [(abs_le.mp (he x t ht0)).2]

private def positiveFormula {n k : ℕ} (r : Fin n → Fin k) :
    Expression n → Formula ℝ k
  | .polynomial p => .atom .positive (p.rename r)
  | .combine true a b => .disj (positiveFormula r a) (positiveFormula r b)
  | .combine false a b => .conj (positiveFormula r a) (positiveFormula r b)

private theorem positiveFormula_correct {n k : ℕ} (e : Expression n)
    (r : Fin n → Fin k) (z : Fin k → ℝ) (x : Euclidean n)
    (hx : z ∘ r = coordinates n x) :
    (positiveFormula r e).realize (RingHom.id ℝ) z ↔ 0 < e.hard x := by
  induction e with
  | polynomial p =>
    change 0 < (p.rename r).eval (RingHom.id ℝ) z ↔ 0 < p.eval id (coordinates n x)
    rw [Term.eval_rename, hx]
    rfl
  | combine upper a b ha hb =>
    cases upper
    · change (_ ∧ _) ↔ 0 < min _ _
      exact (and_congr ha hb).trans lt_min_iff.symm
    · change (_ ∨ _) ↔ 0 < max _ _
      exact (or_congr ha hb).trans lt_max_iff.symm

private def diffTerm {k : ℕ} (a b : Term ℝ k) : Term ℝ k := .add a (.neg b)
private def squareTerm {k : ℕ} (a : Term ℝ k) : Term ℝ k := .mul a a

private def operationFormula {k : ℕ} (upper : Bool) (t z u v : Term ℝ k) : Formula ℝ k :=
  let s : Term ℝ k := .const (if upper then 1 else -1)
  let d := .mul s (diffTerm (diffTerm (.mul (.const 2) z) u) v)
  .conj (.neg (.atom .negative d))
    (.atom .zero (diffTerm (squareTerm d)
      (.add (squareTerm (diffTerm u v)) (squareTerm t))))

private theorem operationFormula_correct {k : ℕ} (upper : Bool)
    (t z u v : Term ℝ k) (w : Fin k → ℝ) :
    (operationFormula upper t z u v).realize (RingHom.id ℝ) w ↔
      (u.eval id w + v.eval id w + (if upper then 1 else -1) *
        Real.sqrt ((u.eval id w - v.eval id w)^2 + (t.eval id w)^2)) / 2 = z.eval id w := by
  let a := u.eval id w
  let b := v.eval id w
  let T := t.eval id w
  let Z := z.eval id w
  let s : ℝ := if upper then 1 else -1
  let d := s * (2 * Z - a - b)
  change (¬ d < 0) ∧ d*d - ((a-b)*(a-b) + T*T) = 0 ↔
    (a + b + s * Real.sqrt ((a-b)^2 + T^2)) / 2 = Z
  have hsq : 0 ≤ (a-b)^2 + T^2 := by positivity
  constructor
  · rintro ⟨hd, he⟩
    have hEq : d = Real.sqrt ((a-b)^2 + T^2) := by
      have hh : d^2 = (a-b)^2 + T^2 := by nlinarith
      rw [← hh, Real.sqrt_sq (le_of_not_gt hd)]
    cases upper <;> simp [d, s] at hEq ⊢ <;> linarith
  · intro he
    have hd : d = Real.sqrt ((a-b)^2 + T^2) := by
      cases upper <;> simp [d, s] at he ⊢ <;> linarith
    refine ⟨not_lt_of_ge (show 0 ≤ d by rw [hd]; positivity), ?_⟩
    rw [← sq, hd, Real.sq_sqrt hsq]
    ring

private def graphFormula {n : ℕ} : (e : Expression n) → {k : ℕ} →
    (Fin n → Fin k) → Term ℝ k → Term ℝ k → Formula ℝ k
  | .polynomial p, _, r, _, z => .atom .zero (diffTerm (p.rename r) z)
  | .combine upper a b, k, r, t, z =>
    let lift : Fin k → Fin (k + 2) := Fin.castSucc ∘ Fin.castSucc
    let u : Term ℝ (k + 2) := .var (Fin.last k).castSucc
    let v : Term ℝ (k + 2) := .var (Fin.last (k+1))
    .ex (.ex (.conj (graphFormula a (lift ∘ r) (t.rename lift) u)
      (.conj (graphFormula b (lift ∘ r) (t.rename lift) v)
        (operationFormula upper (t.rename lift) (z.rename lift) u v))))

private theorem graphFormula_correct {n : ℕ} (e : Expression n) {k : ℕ}
    (r : Fin n → Fin k) (t z : Term ℝ k) (w : Fin k → ℝ) (x : Euclidean n)
    (hx : w ∘ r = coordinates n x) :
    (graphFormula e r t z).realize (RingHom.id ℝ) w ↔
      e.smooth x (t.eval id w) = z.eval id w := by
  induction e generalizing k with
  | polynomial p =>
    change (p.rename r).eval (RingHom.id ℝ) w - z.eval id w = 0 ↔ _
    rw [Term.eval_rename, hx, sub_eq_zero]
    rfl
  | combine upper a b ha hb =>
    let lift : Fin k → Fin (k + 2) := Fin.castSucc ∘ Fin.castSucc
    let u : Term ℝ (k + 2) := .var (Fin.last k).castSucc
    let v : Term ℝ (k + 2) := .var (Fin.last (k+1))
    have evals (i j : ℝ) :
        let W := Fin.snoc (Fin.snoc w i) j;
        W ∘ lift ∘ r = coordinates n x ∧
        (t.rename lift).eval id W = t.eval id w ∧
        (z.rename lift).eval id W = z.eval id w ∧
        u.eval id W = i ∧ v.eval id W = j := by
      dsimp only
      simp only [Term.eval_rename, u, v, Term.eval, lift, Function.comp_def,
        Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hx, trivial, trivial, trivial, trivial⟩
    change (∃ i j : ℝ, let W := Fin.snoc (Fin.snoc w i) j;
      (graphFormula a (lift ∘ r) (t.rename lift) u).realize (RingHom.id ℝ) W ∧
      (graphFormula b (lift ∘ r) (t.rename lift) v).realize (RingHom.id ℝ) W ∧
      (operationFormula upper (t.rename lift) (z.rename lift) u v).realize (RingHom.id ℝ) W) ↔ _
    have h (i j : ℝ) :
        (let W := Fin.snoc (Fin.snoc w i) j;
          (graphFormula a (lift ∘ r) (t.rename lift) u).realize (RingHom.id ℝ) W ∧
          (graphFormula b (lift ∘ r) (t.rename lift) v).realize (RingHom.id ℝ) W ∧
          (operationFormula upper (t.rename lift) (z.rename lift) u v).realize (RingHom.id ℝ) W) ↔
        a.smooth x (t.eval id w) = i ∧ b.smooth x (t.eval id w) = j ∧
          (i + j + (if upper then 1 else -1) *
            Real.sqrt ((i-j)^2 + (t.eval id w)^2)) / 2 = z.eval id w := by
      obtain ⟨hr, ht, hz, hu, hv⟩ := evals i j
      dsimp only
      rw [ha _ _ _ _ hr, hb _ _ _ _ hr, operationFormula_correct, ht, hz, hu, hv]
    constructor
    · rintro ⟨i, j, hij⟩
      obtain ⟨rfl, rfl, he⟩ := (h i j).mp hij
      exact he
    · intro he
      exact ⟨_, _, (h _ _).mpr ⟨rfl, rfl, he⟩⟩

private theorem hard_positive {n : ℕ} (pieces : List (List (Term ℝ n))) (x : Euclidean n) :
    x ∈ strictOpen pieces ↔ 0 < (Expression.ofPieces pieces).hard x := by
  let basic : List (Term ℝ n) → Expression n
    | [] => .polynomial (.const 1)
    | p :: ps => ps.foldr (fun q e => .combine false (.polynomial q) e) (.polynomial p)
  have hmin (p : Term ℝ n) (ps : List (Term ℝ n)) :
      0 < (ps.foldr (fun q e => Expression.combine false (.polynomial q) e)
        (.polynomial p)).hard x ↔
      (∀ q ∈ ps, 0 < q.eval id (coordinates n x)) ∧ 0 < p.eval id (coordinates n x) := by
    induction ps with
    | nil => simp [Expression.hard]
    | cons q qs ih =>
      simp only [List.foldr_cons, Expression.hard, lt_min_iff, ih, List.forall_mem_cons]
      exact and_assoc.symm
  have hb (ps : List (Term ℝ n)) :
      0 < (basic ps).hard x ↔ ∀ q ∈ ps, 0 < q.eval id (coordinates n x) := by
    cases ps with
    | nil => simp [basic, Expression.hard, Term.eval]
    | cons p ps =>
      simpa only [basic, List.forall_mem_cons, and_comm] using hmin p ps
  have hmax (p : List (Term ℝ n)) (ps : List (List (Term ℝ n))) :
      0 < (ps.foldr (fun q e => Expression.combine true (basic q) e) (basic p)).hard x ↔
      (∃ q ∈ ps, ∀ r ∈ q, 0 < r.eval id (coordinates n x)) ∨
        (∀ q ∈ p, 0 < q.eval id (coordinates n x)) := by
    induction ps with
    | nil => simpa using hb p
    | cons q qs ih =>
      simp only [List.foldr_cons, Expression.hard, lt_max_iff, hb q, ih, List.exists_mem_cons_iff]
      exact or_assoc.symm
  cases pieces with
  | nil => simp [strictOpen, Expression.ofPieces, Expression.hard, Term.eval]
  | cons p ps =>
    change (∃ q ∈ p :: ps, ∀ r ∈ q, 0 < r.eval id (coordinates n x)) ↔
      0 < (ps.foldr (fun q e => Expression.combine true (basic q) e) (basic p)).hard x
    rw [hmax, List.exists_mem_cons_iff, or_comm]

private theorem semialgebraic_of_formula {n : ℕ} {S : Set (Euclidean n)} (φ : Formula ℝ n)
    (h : ∀ x, x ∈ S ↔ φ.realize (RingHom.id ℝ) (coordinates n x)) :
    IsSemialgebraic S := by
  refine ⟨GEO13_QE.eliminate φ, GEO13_QE.eliminate_isQF φ, fun z => ?_⟩
  rw [GEO13_QE.eliminate_realize]
  obtain ⟨x, rfl⟩ := (coordinates n).surjective z
  exact (show coordinates n x ∈ coordinates n '' S ↔ x ∈ S from
    ⟨fun ⟨y, hy, he⟩ => (coordinates n).injective he ▸ hy, mem_image_of_mem _⟩).trans (h x)

private theorem root_exists {n : ℕ} (e : Expression n) (x : Euclidean n) (c : ℝ)
    (hx : 0 < e.hard x)
    (hm : StrictAntiOn (fun t => e.smooth x t - c * t) (Ici 0))
    (hl : Tendsto (fun t => e.smooth x t - c * t) atTop atBot) :
    ∃! t : ℝ, 0 < t ∧ e.smooth x t = c * t := by
  let g := fun t => e.smooth x t - c*t
  have h0 : 0 < g 0 := by simpa [g, smooth_zero] using hx
  have hc : Continuous g := ((smooth_continuous e).comp
    (continuous_const.prodMk continuous_id)).sub (continuous_const.mul continuous_id)
  obtain ⟨r, hr, hgr⟩ := ((eventually_ge_atTop (0 : ℝ)).and (tendsto_atBot.mp hl 0)).exists
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hr hc.continuousOn
    (show (0 : ℝ) ∈ Icc (g r) (g 0) from ⟨hgr, h0.le⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by intro he; rw [← he] at hgt; exact h0.ne' hgt)
  refine ⟨t, ⟨htpos, sub_eq_zero.mp hgt⟩, ?_⟩
  intro s hs
  exact hm.injOn hs.1.le htpos.le ((sub_eq_zero.mpr hs.2 : g s = 0).trans hgt.symm)

private theorem root_graph {n : ℕ} {U : Set (Euclidean n)} (e : Expression n)
    (c : ℝ) (f : U → ℝ)
    (hU : ∀ x, x ∈ U ↔ 0 < e.hard x)
    (hf : ∀ (x : U) (t : ℝ), 0 < t ∧ e.smooth x.val t = c*t ↔ t = f x) :
    HasSemialgebraicGraph
      (N := (univ : Set (Euclidean 1))) (fun x => ⟨lineCoordinates (f x), mem_univ _⟩) := by
  let g : U → (univ : Set (Euclidean 1)) := fun x => ⟨lineCoordinates (f x), mem_univ _⟩
  apply (graphSet_iff g).mp
  let t : Term ℝ (n + 1) := .var (Fin.last n)
  apply semialgebraic_of_formula
    (.conj (positiveFormula Fin.castSucc e)
      (.conj (.atom .positive t) (graphFormula e Fin.castSucc t (.mul (.const c) t))))
  intro z
  let E := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := 1)
  let x := (E z).1
  let y := (coordinates (n + 1) z) (Fin.last n)
  have hx : coordinates (n + 1) z ∘ Fin.castSucc = coordinates n x := rfl
  have hy : lineCoordinates y = (E z).2 := by
    apply (coordinates 1).injective
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [coordinates_split_right]
    rfl
  change (∃ a : U, a.val = x ∧ lineCoordinates (f a) = (E z).2) ↔
    (positiveFormula Fin.castSucc e).realize (RingHom.id ℝ) (coordinates (n + 1) z) ∧
      (0 < y ∧ (graphFormula e Fin.castSucc t (.mul (.const c) t)).realize
        (RingHom.id ℝ) (coordinates (n + 1) z))
  rw [positiveFormula_correct e _ _ x hx, graphFormula_correct e _ _ _ _ x hx, ← hU x, ← hy]
  change (∃ a : U, a.val = x ∧ lineCoordinates (f a) = lineCoordinates y) ↔
    x ∈ U ∧ (0 < y ∧ e.smooth x y = c*y)
  constructor
  · rintro ⟨⟨a, ha⟩, rfl, he⟩
    exact ⟨ha, (hf ⟨x, ha⟩ y).mpr ((lineCoordinates.injective he).symm)⟩
  · rintro ⟨hxU, he⟩
    exact ⟨⟨x, hxU⟩, rfl, congrArg lineCoordinates ((hf ⟨x, hxU⟩ y).mp he).symm⟩

private theorem root_analytic {n : ℕ} {U : Set (Euclidean n)} (e : Expression n) (b c : ℝ)
    (hbc : b < c) (ho : IsOpen U) (f : U → ℝ)
    (hdb : ∀ x t, 0 < t → |deriv (fun s => e.smooth x s) t| ≤ b)
    (hf : ∀ (x : U) (t : ℝ), 0 < t ∧ e.smooth x.val t = c*t ↔ t = f x) :
    IsAnalyticMap
      (N := (univ : Set (Euclidean 1))) (fun x => ⟨lineCoordinates (f x), mem_univ _⟩) := by
  apply analyticMap_of_localExtension (embedded_open ho) (embedded_open isOpen_univ)
  intro x
  let D : Set (Euclidean n × ℝ) := {z | 0 < z.2}
  let F (z : Euclidean n × ℝ) := e.smooth z.1 z.2 - c*z.2
  have hD : IsOpen D := isOpen_Ioi.preimage continuous_snd
  have ht := (hf x (f x)).mpr rfl
  have hF : AnalyticOnNhd ℝ F D := by
    intro z hz
    exact (smooth_analytic e z hz).sub (analyticAt_const.mul
      ((ContinuousLinearMap.snd ℝ (Euclidean n) ℝ).analyticAt z))
  let d := deriv (fun t => e.smooth x.val t) (f x) - c
  have hd : d < 0 := by
    dsimp [d]
    linarith [(abs_le.mp (hdb x.val (f x) ht.1)).2]
  let B := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne)
  have hderiv : HasDerivAt (fun t => F (x.val, t)) d (f x) := by
    have h := (smooth_slice_analytic e x.val ht.1).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id (f x)).const_mul c)
    change HasDerivAt (fun t => F (x.val, t)) (_ - c * 1) (f x) at h
    rwa [mul_one] at h
  have hB : HasFDerivAt (fun t => F (x.val, t)) (B : ℝ →L[ℝ] ℝ) (f x) := by
    have hEq : (B : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ d := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [hEq]
    exact hderiv.hasFDerivAt
  obtain ⟨V, W, g, hV, hW, hxV, htW, hsub, hga, hg, hmap, hzeros⟩ :=
    JointGeometry.analyticImplicit hD ht.1 hF (sub_eq_zero.mpr ht.2) hB
  refine ⟨V, lineCoordinates ∘ g, hV, hxV, ?_, ?_⟩
  · intro y hy
    exact (lineCoordinates.toContinuousLinearMap.analyticAt (g y)).comp (hg y hy)
  · intro y hy
    apply congrArg lineCoordinates
    apply (hf y (g y.val)).mp
    have hmem : (y.val, g y.val) ∈ D := hsub ⟨hy, hmap hy⟩
    exact ⟨hmem, sub_eq_zero.mp ((hzeros _ hy _ (hmap hy)).mpr rfl)⟩

theorem positiveNash : Specs.GEO13_SmoothPositive.PositiveNash := by
  classical
  intro n pieces
  let U := strictOpen pieces
  let e := Expression.ofPieces pieces
  change (∀ x, x ∈ U ↔ 0 < e.hard x) ∧ _
  have hpos : ∀ x, x ∈ U ↔ 0 < e.hard x := hard_positive pieces
  obtain ⟨hc, _, hzero, b, hb, hdb, hbound, hanti⟩ := smoothApproximation e
  refine ⟨hpos, b, hb, hdb, ?_⟩
  intro c hbc
  have hroot (x : U) : ∃! t : ℝ, 0 < t ∧ e.smooth x.val t = c * t :=
    root_exists e x.val c ((hpos _).mp x.property) (hanti c hbc x.val).1 (hanti c hbc x.val).2
  choose f hf huniq using hroot
  have hiff (x : U) (t : ℝ) : 0 < t ∧ e.smooth x.val t = c * t ↔ t = f x :=
    ⟨huniq x t, fun ht => ht ▸ hf x⟩
  have hhard : Continuous e.hard := by
    simpa only [Function.comp_def, id_eq, hzero] using
      hc.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  have ho : IsOpen U := by
    convert isOpen_Ioi.preimage hhard using 1
    exact Set.ext hpos
  have hsem : IsSemialgebraic U := semialgebraic_of_formula (positiveFormula id e)
    (fun x => (hpos x).trans (positiveFormula_correct e id _ x rfl).symm)
  have hN : IsNashFunction f :=
    ⟨⟨embedded_open ho, hsem⟩, ⟨embedded_open isOpen_univ, semialgebraic_univ 1⟩,
      root_analytic e b c hbc ho f hdb hiff, root_graph e c f hpos hiff⟩
  have hbounds (x : U) : e.hard x.val / (c + b) ≤ f x ∧ f x ≤ e.hard x.val / (c - b) := by
    have h := hbound x.val _ (hf x).1.le
    rw [(hf x).2, abs_le] at h
    constructor
    · apply (div_le_iff₀ (by linarith : 0 < c + b)).mpr
      linarith [h.1]
    · apply (le_div_iff₀ (sub_pos.mpr hbc)).mpr
      linarith [h.2]
  refine ⟨f, hN, hiff, hbounds, ?_⟩
  intro z hz
  have houtside : z ∉ U := fun hzU => hz.2 (ho.interior_eq ▸ hzU)
  have hnonneg : 0 ≤ e.hard z :=
    closure_minimal (fun x hx => ((hpos x).mp hx).le)
      (isClosed_le continuous_const hhard) hz.1
  have h0 : e.hard z = 0 := le_antisymm (le_of_not_gt (fun h => houtside ((hpos z).mpr h))) hnonneg
  have hlim : Tendsto (fun x : U => e.hard x.val / (c - b))
      (comap (Subtype.val : U → Euclidean n) (𝓝 z)) (𝓝 0) := by
    simpa only [h0, zero_div, Function.comp_def] using
      ((hhard.div_const (c - b)).continuousAt (x := z)).tendsto.comp
        (tendsto_comap (f := (Subtype.val : U → Euclidean n)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun x => (hf x).1.le) (fun x => (hbounds x).2)

end

end JointGeometry.Nash.SmoothPositive
