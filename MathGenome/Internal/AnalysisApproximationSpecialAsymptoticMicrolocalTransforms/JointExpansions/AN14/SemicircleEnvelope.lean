import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SemicircleEnvelope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Filter Set Real Topology
namespace AN14
variable {ι : Type} {a b : ℝ} {c r : ι → ℝ}

private lemma cap_le {d s : ℝ} (hs : 0 < s) (x : ℝ) : cap d s x ≤ s :=
  sqrt_le_iff.mpr ⟨hs.le, sub_le_self _ (sq_nonneg _)⟩

private lemma cap_out {d s x : ℝ} (hs : 0 < s)
    (hx : x ≤ d-s ∨ d+s ≤ x) : cap d s x = 0 := by
  apply sqrt_eq_zero_of_nonpos
  rcases hx with h|h
  · nlinarith [mul_nonneg (show 0 ≤ d-x-s by linarith) (show 0 ≤ d-x+s by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ x-d-s by linarith) (show 0 ≤ x-d+s by linarith)]

private def rise (d s x : ℝ) := 2 * cap d s (min x d) - cap d s x

private lemma rise_step (d s : ℝ) (hs : 0 < s) {x y : ℝ} (h : x ≤ y) :
    |cap d s y - cap d s x| ≤ rise d s y - rise d s x := by
  unfold rise
  have hd : cap d s d = s := by simp [cap, Real.sqrt_sq hs.le]
  by_cases hy : y ≤ d
  · rw [min_eq_left hy, min_eq_left (h.trans hy)]
    have hm : cap d s x ≤ cap d s y := sqrt_le_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*d-x-y by linarith)])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_right (le_of_not_ge hy), hd]
  rcases le_total x d with hx|hx
  · rw [min_eq_left hx]
    have hx' := cap_le (d := d) hs x
    have hy' := cap_le (d := d) hs y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_right hx, hd]
  have hm : cap d s y ≤ cap d s x := sqrt_le_sqrt (by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y-2*d by linarith)])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma rise_bounds (d s : ℝ) (hs : 0 < s) (x : ℝ) :
    rise d s x ∈ Icc 0 (2*s) := by
  unfold rise
  have h : 0 ≤ cap d s x := sqrt_nonneg _
  have h' := cap_le (d := d) hs (min x d)
  refine ⟨?_, by linarith⟩
  rcases le_total x d with hx|hx
  · rw [min_eq_left hx]; linarith
  rw [min_eq_right hx, show cap d s d = s by simp [cap, Real.sqrt_sq hs.le]]
  linarith [cap_le (d := d) hs x]

private def Heights (c r : ι → ℝ) (x : ℝ) :=
  insert (0 : ℝ) (range fun i => cap (c i) (r i) x)

private lemma control (hr : ∀ i, 0 < r i) (hs : Summable r)
    {h : ℝ → ℝ} (hh : ∀ x ∈ Icc a b, IsGreatest (Heights c r x) (h x)) :
    ContinuousOn h (Icc a b) ∧ GraphLengthLE h a b (b - a + π * ∑' i, r i) := by
  let P := fun x => ∑' i, rise (c i) (r i) x
  have sm (x : ℝ) : Summable (fun i => rise (c i) (r i) x) :=
    Summable.of_nonneg_of_le (fun i => (rise_bounds _ _ (hr i) x).1)
      (fun i => (rise_bounds _ _ (hr i) x).2) (hs.mul_left 2)
  have pc : Continuous P := by
    apply continuous_tsum (f := fun i x => rise (c i) (r i) x) _ (hs.mul_left 2)
    · intro i x
      rw [Real.norm_eq_abs, abs_of_nonneg (rise_bounds _ _ (hr i) x).1]
      exact (rise_bounds _ _ (hr i) x).2
    · intro i
      unfold rise cap
      fun_prop
  have step (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x ≤ y) :
      |h y - h x| ≤ P y - P x := by
    unfold P
    rw [← (sm y).tsum_sub (sm x)]
    have nn (i : ι) := (abs_nonneg _).trans (rise_step (c i) _ (hr i) xy)
    have z : 0 ≤ ∑' i, (rise (c i) (r i) y - rise (c i) (r i) x) := tsum_nonneg nn
    have l (i : ι) := (rise_step (c i) _ (hr i) xy).trans
      (((sm y).sub (sm x)).le_tsum i (fun j _ => nn j))
    apply abs_le.mpr
    constructor
    · rcases (hh x hx).1 with he|⟨i,he⟩
      · have hy0 : 0 ≤ h y := (hh y hy).2 (mem_insert _ _)
        linarith
      have hi : cap (c i) (r i) y ≤ h y := (hh y hy).2 (Or.inr ⟨i,rfl⟩)
      change cap (c i) (r i) x = h x at he
      linarith [(abs_le.mp (l i)).1]
    · rcases (hh y hy).1 with he|⟨i,he⟩
      · have hx0 : 0 ≤ h x := (hh x hx).2 (mem_insert _ _)
        linarith
      have hi : cap (c i) (r i) x ≤ h x := (hh x hx).2 (Or.inr ⟨i,rfl⟩)
      change cap (c i) (r i) y = h y at he
      linarith [(abs_le.mp (l i)).2]
  constructor
  · apply Metric.continuousOn_iff.mpr
    intro x hx ε he
    obtain ⟨δ, hd, hl⟩ := Metric.continuousOn_iff.mp (pc.continuousOn (s := Icc a b)) x hx ε he
    refine ⟨δ, hd, fun y hy d => lt_of_le_of_lt ?_ (hl y hy d)⟩
    rcases le_total x y with hxy|hyx
    · rw [Real.dist_eq, Real.dist_eq]
      exact (step x y hx hy hxy).trans (le_abs_self _)
    rw [dist_comm, dist_comm (P y), Real.dist_eq, Real.dist_eq]
    exact (step y x hy hx hyx).trans (le_abs_self _)
  intro n x mono ha hb
  have mem (k : ℕ) (hk : k ≤ n) : x k ∈ Icc a b :=
    ⟨ha.trans (mono (Nat.zero_le _)), (mono hk).trans hb⟩
  apply le_trans (b := ∑ k ∈ Finset.range n,
    ((x (k+1) + P (x (k+1))) - (x k + P (x k))))
  · apply Finset.sum_le_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hv := step _ _ (mem k hkn.le) (mem (k+1) hkn) (mono (Nat.le_succ k))
    have hd := sub_nonneg.mpr (mono (Nat.le_succ k))
    apply le_trans (b := x (k+1) - x k + |h (x (k+1)) - h (x k)|)
    · apply sqrt_le_iff.mpr
      exact ⟨add_nonneg hd (abs_nonneg _), by
        nlinarith [sq_abs (h (x (k+1)) - h (x k)), mul_nonneg hd (abs_nonneg (h (x (k+1)) - h (x k)))]⟩
    linarith
  rw [Finset.sum_range_sub (fun k => x k + P (x k))]
  have lo : 0 ≤ P (x 0) := tsum_nonneg fun i => (rise_bounds _ _ (hr i) _).1
  have up : P (x n) ≤ 2 * ∑' i, r i := by
    rw [← hs.tsum_mul_left]
    exact (sm _).tsum_le_tsum (fun i => (rise_bounds _ _ (hr i) _).2) (hs.mul_left 2)
  linarith [mul_le_mul_of_nonneg_right Real.two_le_pi (show 0 ≤ ∑' i, r i from tsum_nonneg (fun i => (hr i).le))]

private lemma localDisks (hb : ∀ i, c i + r i ≤ b) (hc : Tendsto c cofinite (𝓝 b))
    {t : ℝ} (ht : t < b) :
    ∃ J : Set ι, J.Finite ∧ ∀ i, i ∉ J → t < c i - r i := by
  have ev : ∀ᶠ i in cofinite, t < c i - r i := by
    filter_upwards [hc.eventually (lt_mem_nhds (show (t+b)/2 < b by linarith))] with i hi
    change (t+b)/2 < c i at hi
    linarith [hb i]
  exact ⟨_, eventually_cofinite.mp ev, fun i hi => not_not.mp hi⟩

private lemma existsHeight (hr : ∀ i, 0 < r i) (hb : ∀ i, c i + r i ≤ b)
    (hc : Tendsto c cofinite (𝓝 b)) (x : ℝ) : ∃ y, IsGreatest (Heights c r x) y := by
  have hf : (Heights c r x).Finite := by
    rcases lt_or_ge x b with hx|hx
    · obtain ⟨J,hJ,hout⟩ := localDisks hb hc hx
      apply ((hJ.image (fun i => cap (c i) (r i) x)).insert 0).subset
      rintro y (he|⟨i,rfl⟩)
      · exact Or.inl he
      by_cases hi : i ∈ J
      · exact Or.inr ⟨i,hi,rfl⟩
      exact Or.inl (cap_out (hr i) (.inl (hout i hi).le))
    apply (finite_singleton 0).subset
    rintro y (he|⟨i,rfl⟩)
    · exact he
    exact cap_out (hr i) (.inr ((hb i).trans hx))
  exact hf.isCompact.exists_isGreatest ⟨0, Or.inl rfl⟩

private def quad (c r : ι → ℝ) (i : ι) (x : ℝ) := r i ^ 2 - (x - c i)^2

private lemma cuts (c r : ι → ℝ) {J : Set ι} (hJ : J.Finite) :
    ∃ S : Set ℝ, S.Finite ∧
      (∀ i ∈ J, ∀ x, quad c r i x = 0 → x ∈ S) ∧
      (∀ i ∈ J, ∀ j ∈ J, ∀ x, quad c r i x = quad c r j x →
        x ∈ S ∨ quad c r i = quad c r j) := by
  let E : ι → Set ℝ := fun i => {c i - r i, c i + r i}
  let D := fun i j => {x | quad c r i x = quad c r j x ∧ quad c r i ≠ quad c r j}
  have fd (i j : ι) : (D i j).Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨hx,hn⟩ y ⟨hy,_⟩
    unfold quad at hx hy
    have e : (x-y)*(c i-c j) = 0 := by linarith
    rcases mul_eq_zero.mp e with h|h
    · exact sub_eq_zero.mp h
    exfalso
    apply hn
    funext z
    unfold quad
    rw [sub_eq_zero.mp h] at hx ⊢
    linarith
  refine ⟨(⋃ i ∈ J, E i) ∪ (⋃ i ∈ J, ⋃ j ∈ J, D i j),
    (hJ.biUnion (fun i _ => (finite_singleton _).insert _)).union
      (hJ.biUnion (fun i _ => hJ.biUnion (fun j _ => fd i j))), ?_, ?_⟩
  · intro i hi x hx
    apply Or.inl
    apply mem_biUnion hi
    unfold quad at hx
    have e : (x-(c i-r i))*(x-(c i+r i)) = 0 := by linarith
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro i hi j hj x hx
    by_cases h : quad c r i = quad c r j
    · exact .inr h
    exact .inl (.inr (mem_biUnion hi (mem_biUnion hj ⟨hx,h⟩)))

private lemma keepOrder {f g : ℝ → ℝ} {u v m : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hm : m ∈ Ioo u v)
    (hle : f m ≤ g m) (he : ∀ z ∈ Ioo u v, f z = g z → f = g) :
    ∀ x ∈ Icc u v, f x ≤ g x := by
  have sub : Ioo u v ⊆ {x | f x ≤ g x} := by
    intro x hx
    change f x ≤ g x
    by_contra! hn
    obtain ⟨z,hz,hzero⟩ := isPreconnected_Ioo.intermediate_value hm hx
      (hf.sub hg).continuousOn (show (0:ℝ) ∈ Icc (f m - g m) (f x - g x) from
        ⟨sub_nonpos.mpr hle, sub_nonneg.mpr hn.le⟩)
    exact hn.ne (congrFun (he z hz (sub_eq_zero.mp hzero)) x).symm
  have hcl := closure_minimal sub (isClosed_le hf hg)
  rw [closure_Ioo (hm.1.trans hm.2).ne] at hcl
  exact fun _ hx => hcl hx

private lemma height_le {x y z : ℝ} (hm : IsGreatest (Heights c r x) y)
    (hz : 0 ≤ z) (hi : ∀ i, cap (c i) (r i) x ≤ z) : y ≤ z := by
  rcases hm.1 with he|⟨i, he⟩
  · exact he ▸ hz
  rw [← he]
  exact hi i

private lemma pieces (hr : ∀ i, 0 < r i) (hb : ∀ i, c i + r i ≤ b)
    (hc : Tendsto c cofinite (𝓝 b)) {h : ℝ → ℝ}
    (hh : ∀ x, IsGreatest (Heights c r x) (h x)) : ArcPieces c r a b h := by
  intro t ht
  obtain ⟨J,hJ,hout⟩ := localDisks hb hc ht.2
  obtain ⟨S,hS,hzero,heq⟩ := cuts c r hJ
  refine ⟨S,hS,?_⟩
  intro u v _ huv hvt hd
  obtain ⟨m,hum,hmv⟩ := exists_between huv
  have hm : m ∈ Ioo u v := ⟨hum,hmv⟩
  have off (i : ι) (hi : i ∉ J) (x : ℝ) (hx : x ≤ v) : cap (c i) (r i) x = 0 :=
    cap_out (hr i) (.inl (hx.trans (hvt.trans (hout i hi).le)))
  have cont (i : ι) : Continuous (quad c r i) := by unfold quad; fun_prop
  have nz (i : ι) (hi : i ∈ J) (x : ℝ) (hx : x ∈ Ioo u v) :
      quad c r i x ≠ 0 := fun e => disjoint_left.mp hd hx (hzero i hi x e)
  have low (i : ι) (x : ℝ) : cap (c i) (r i) x ≤ h x := (hh x).2 (.inr ⟨i,rfl⟩)
  have hn (x : ℝ) : 0 ≤ h x := (hh x).2 (.inl rfl)
  rcases (hn m).eq_or_lt with he|hp
  · left
    intro x hx
    refine le_antisymm (height_le (hh x) le_rfl ?_) (hn x)
    intro i
    by_cases hi : i ∈ J
    · have neg : quad c r i m ≤ 0 := by
        by_contra! pos
        exact (not_lt_of_ge ((low i m).trans he.ge)) (Real.sqrt_pos.mpr pos)
      exact (sqrt_eq_zero_of_nonpos (keepOrder (cont i) (continuous_const (y := (0:ℝ)))
        hm neg (fun z hz e => (nz i hi z hz e).elim) x hx)).le
    exact (off i hi x hx.2).le
  right
  obtain ⟨i,hi⟩ : ∃ i, cap (c i) (r i) m = h m := by
    rcases (hh m).1 with e|e
    · exact (hp.ne' e).elim
    exact e
  have hj : i ∈ J := by
    by_contra hn'
    exact hp.ne ((off i hn' m hmv.le).symm.trans hi)
  have pos : 0 < quad c r i m := Real.sqrt_pos.mp (hi.symm ▸ hp : 0 < cap (c i) (r i) m)
  refine ⟨i, ?_⟩
  intro x hx
  have hq : 0 ≤ quad c r i x := keepOrder (continuous_const (y := (0:ℝ))) (cont i)
    hm pos.le (fun z hz e => (nz i hj z hz e.symm).elim) x hx
  constructor
  · have bound : |x - c i| ≤ |r i| := sq_le_sq.mp (sub_nonneg.mp hq)
    rw [abs_of_pos (hr i), abs_le] at bound
    exact ⟨by linarith, by linarith⟩
  refine le_antisymm (height_le (hh x) (sqrt_nonneg _) ?_) (low i x)
  intro j
  by_cases hj' : j ∈ J
  · have cmp : quad c r j m ≤ quad c r i m :=
      (Real.sqrt_le_sqrt_iff pos.le).mp ((low j m).trans hi.ge)
    apply Real.sqrt_le_sqrt
    exact keepOrder (cont j) (cont i) hm cmp
      (fun z hz e => (heq j hj' i hj z e).resolve_left (disjoint_left.mp hd hz)) x hx
  rw [off j hj' x hx.2]
  exact sqrt_nonneg _

theorem semicircleEnvelope : EnvelopeStatement := by
  intro ι a b c r _ hr ha hb hs hc
  choose h hh using existsHeight hr hb hc
  have hm : ∀ x ∈ Icc a b, IsGreatest (Heights c r x) (h x) := fun x _ => hh x
  obtain ⟨hcont,hlen⟩ := control hr hs hm
  refine ⟨h,hm,?_,?_,hcont,pieces hr hb hc hh,hlen⟩
  · exact le_antisymm (height_le (hh a) le_rfl (fun i => (cap_out (hr i) (.inl (ha i))).le))
      ((hh a).2 (.inl rfl))
  · exact le_antisymm (height_le (hh b) le_rfl (fun i => (cap_out (hr i) (.inr (hb i))).le))
      ((hh b).2 (.inl rfl))

end AN14
