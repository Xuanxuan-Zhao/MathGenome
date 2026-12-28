import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointTopology.Corners
open HandleData
open scoped ContDiff

/-- Rescale below c, fixing the upper ray. On the epigraph q ≥ a
this is translation by b-a cut off linearly between a and c. -/
private def slide (c a b q : ℝ) :=
  max q c - (c - b) / (c - a) * max (c - q) 0

private lemma high {c q : ℝ} (a b : ℝ) (h : c ≤ q) : slide c a b q = q := by
  simp [slide, max_eq_left h, max_eq_right (sub_nonpos.mpr h)]

private lemma low {c q : ℝ} (a b : ℝ) (h : q ≤ c) :
    slide c a b q = c - (c - b) / (c - a) * (c - q) := by
  rw [slide, max_eq_right h, max_eq_left (sub_nonneg.mpr h)]

private lemma below {c a b q : ℝ} (ha : a < c) (hb : b < c) (h : q ≤ c) :
    slide c a b q ≤ c := by
  rw [low a b h]
  exact sub_le_self _ (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))

private lemma undo {c a b : ℝ} (ha : a < c) (hb : b < c) (q : ℝ) :
    slide c b a (slide c a b q) = q := by
  rcases le_total c q with h|h
  · rw [high a b h, high b a h]
  rw [low b a (below ha hb h), low a b h, sub_sub_cancel]
  have H := sub_pos.mpr ha
  have K := sub_pos.mpr hb
  field_simp
  ring

private lemma above {c a b q : ℝ} (ha : a < c) (hb : b < c) (h : a ≤ q) :
    b ≤ slide c a b q := by
  rcases le_total c q with hq|hq
  · rw [high a b hq]
    exact hb.le.trans hq
  rw [low a b hq]
  have H := sub_pos.mpr ha
  have K := sub_pos.mpr hb
  have t := mul_le_mul_of_nonneg_left (sub_le_sub_left h c) (div_pos K H).le
  rw [div_mul_cancel₀ _ H.ne'] at t
  linarith

private def move (c a b : ℝ → ℝ) (p : Plane) : Plane :=
  let w := p.1 - p.2
  let y := slide (c w) (a w) (b w) (p.1 + p.2)
  ((y+w)/2,(y-w)/2)

variable {c a b : ℝ → ℝ}

private lemma diff_move (c a b : ℝ → ℝ) (p : Plane) :
    (move c a b p).1 - (move c a b p).2 = p.1 - p.2 := by
  unfold move
  dsimp
  ring

private lemma sum_move (c a b : ℝ → ℝ) (p : Plane) :
    (move c a b p).1 + (move c a b p).2 =
      slide (c (p.1-p.2)) (a (p.1-p.2)) (b (p.1-p.2)) (p.1+p.2) := by
  unfold move
  dsimp
  ring

private lemma inv_move (ha : ∀ w, a w < c w) (hb : ∀ w, b w < c w) (p : Plane) :
    move c b a (move c a b p) = p := by
  have h := diff_move c b a (move c a b p)
  have k := sum_move c b a (move c a b p)
  rw [diff_move c a b p] at h
  rw [diff_move, sum_move c a b p, undo (ha _) (hb _)] at k
  exact Prod.ext (by linarith) (by linarith)

private lemma cont_move (hc : Continuous c) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ w, a w < c w) : Continuous (move c a b) := by
  unfold move slide
  fun_prop (disch := intro x; exact (sub_pos.mpr (h _)).ne')

private def small (s : ℝ) (c a b : ℝ → ℝ) : Prop :=
  ∀ w, a w = b w ∨ (|w| < s/4 ∧ -(s/2) ≤ a w ∧ -(s/2) ≤ b w ∧ c w ≤ 3*s/4)

private lemma box {s : ℝ} {p : Plane} (hw : |p.1-p.2| < s/4)
    (hl : -(s/2) ≤ p.1+p.2) (hu : p.1+p.2 ≤ 3*s/4) : p ∈ square s := by
  obtain ⟨h,k⟩ := abs_lt.mp hw
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma control {s r : ℝ} (hs : s < r) (ha : ∀ w, a w < c w)
    (hb : ∀ w, b w < c w) (h : small s c a b) (p : Plane) (hp : p ∈ rounded a r) :
    move c a b p ∈ rounded b r ∧
      (p ∉ square s → move c a b p = p ∧ p ∈ rounded b r) := by
  obtain ⟨hr,hp⟩ := hp
  have D := diff_move c a b p
  have S := sum_move c a b p
  have G : b ((move c a b p).1 - (move c a b p).2) ≤
      (move c a b p).1 + (move c a b p).2 := by
    rw [D,S]
    exact above (ha _) (hb _) hp
  by_cases same : move c a b p = p
  · rw [same] at G ⊢
    exact ⟨⟨hr,G⟩,fun _ => ⟨rfl,hr,G⟩⟩
  have ne : slide (c (p.1-p.2)) (a (p.1-p.2)) (b (p.1-p.2)) (p.1+p.2) ≠ p.1+p.2 := by
    intro eq
    rw [eq] at S
    exact same (Prod.ext (by linarith) (by linarith))
  have lt : p.1+p.2 < c (p.1-p.2) := lt_of_not_ge fun t => ne (high _ _ t)
  rcases h (p.1-p.2) with eq|⟨hw,la,lb,uc⟩
  · exfalso
    apply ne
    rw [eq, low _ _ lt.le, div_self (sub_pos.mpr (hb _)).ne', one_mul, sub_sub_cancel]
  have src := box hw (la.trans hp) (lt.le.trans uc)
  have dst : move c a b p ∈ square s := by
    apply box
    · rwa [D]
    · rw [D] at G
      exact lb.trans G
    · rw [S]
      exact (below (ha _) (hb _) lt.le).trans uc
  exact ⟨⟨⟨dst.1.trans hs,dst.2.trans hs⟩,G⟩,fun f => (f src).elim⟩

private lemma changeGraph {s r : ℝ} (hs : s < r)
    (hc : Continuous c) (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ w, a w < c w) (hb : ∀ w, b w < c w) (h : small s c a b) :
    (∀ p, p ∉ square s → (p ∈ rounded a r ↔ p ∈ rounded b r)) ∧
    ∃ f : rounded a r ≃ₜ rounded b r, ∀ p, p.val ∉ square s → (f p).val = p.val := by
  have rev : small s c b a := by
    intro w
    rcases h w with e|⟨i,j,k,l⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨i,k,j,l⟩
  have f := control hs ha hb h
  have g := control hs hb ha rev
  refine ⟨fun p t => ⟨fun u => ((f p u).2 t).2, fun u => ((g p u).2 t).2⟩, ?_⟩
  let H : Plane ≃ₜ Plane :=
    ⟨⟨move c a b, move c b a, inv_move ha hb, inv_move hb ha⟩,
      cont_move hc ca cb ha, cont_move hc cb ca hb⟩
  have eq : rounded a r = H ⁻¹' rounded b r := by
    ext p
    change p ∈ rounded a r ↔ move c a b p ∈ rounded b r
    refine ⟨fun t => (f _ t).1, fun t => ?_⟩
    have z := (g _ t).1
    rwa [inv_move ha hb] at z
  exact ⟨H.sets eq, fun p t => ((f p.val p.property).2 t).1⟩

private def signedGraph (i : Bool) (f : ℝ → ℝ) : ℝ → ℝ :=
  if i then f else fun w => -f w

private lemma oldGraph (i : Bool) (r : ℝ) :
    original i r = rounded (signedGraph i abs) r := by
  ext p
  cases i
  · change (p ∈ square r ∧ (0 ≤ p.1 ∨ 0 ≤ p.2)) ↔
      (p ∈ square r ∧ -|p.1-p.2| ≤ p.1+p.2)
    apply and_congr_right
    intro _
    rw [neg_le, le_abs]
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  · change (p ∈ square r ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ↔
      (p ∈ square r ∧ |p.1-p.2| ≤ p.1+p.2)
    rw [abs_le]
    apply and_congr_right
    intro _
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private lemma inward {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (bd : ∀ w, |deriv φ w| ≤ 1) (u v du dv : ℝ) (hu : 0 < du) (hv : 0 < dv) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt
      (fun t : ℝ => (u + t * du) + (v + t * dv) -
        φ ((u + t * du) - (v + t * dv))) d 0 := by
  have U := ((hasDerivAt_id' (0 : ℝ)).mul_const du).const_add u
  have V := ((hasDerivAt_id' (0 : ℝ)).mul_const dv).const_add v
  have df := (hf.differentiable (by simp) ((u + 0 * du) - (v + 0 * dv))).hasDerivAt
  refine ⟨_, ?_, (U.add V).sub (df.comp 0 (U.sub V))⟩
  simp only [one_mul, zero_mul, add_zero]
  have h : |du-dv| < du+dv := abs_lt.mpr ⟨by linarith, by linarith⟩
  apply sub_pos.mpr
  apply lt_of_le_of_lt (le_abs_self _)
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (bd _)) h

theorem round_product : ProductRounding := by
  intro i r s hs hr
  obtain ⟨φ,hφ,_,h,_,_⟩ := DRound.exists_rounding (s/4) (by linarith)
  let a := signedGraph i abs
  let b := signedGraph i φ
  let c := fun w => a w + s/2
  have ca : Continuous a := by
    unfold a signedGraph
    split <;> fun_prop
  have sb : ContDiff ℝ ∞ b := by
    unfold b signedGraph
    split
    · exact hφ
    · exact hφ.neg
  have cc : Continuous c := ca.add continuous_const
  have ha : ∀ w, a w < c w := by
    intro w
    unfold c
    linarith
  have hb : ∀ w, b w < c w := by
    intro w
    obtain ⟨hl,hu,_,_⟩ := h w
    unfold c b a signedGraph
    split <;> linarith
  have H : small s c a b := by
    intro w
    obtain ⟨hl,hu,_,ht⟩ := h w
    rcases lt_or_ge |w| (s/4) with hw|hw
    · right
      refine ⟨hw,?_⟩
      unfold c a b signedGraph
      split <;> exact ⟨by linarith [abs_nonneg w], by linarith [abs_nonneg w],
        by linarith [abs_nonneg w]⟩
    · left
      unfold a b signedGraph
      split <;> simp [ht hw]
  obtain ⟨agree,f,fix⟩ := changeGraph hr cc ca sb.continuous ha hb H
  rw [oldGraph i r]
  refine ⟨b,sb,agree,⟨f,fix,fun Z _ =>
    ⟨(Homeomorph.refl Z).prodCongr f, fun _ _ => rfl⟩⟩,?_⟩
  intro hi
  subst i
  refine ⟨?_,inward hφ (fun w => (h w).2.2.1)⟩
  intro p hp
  exact ⟨hp.1,(h (p.1-p.2)).1.trans hp.2⟩

end JointTopology.Corners
