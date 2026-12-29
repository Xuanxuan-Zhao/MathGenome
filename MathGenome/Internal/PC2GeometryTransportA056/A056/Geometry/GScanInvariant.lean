import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanInvariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
noncomputable section
namespace A056.GScan

variable {f : Frame} {a b c : E 2} {s : List (E 2)}
private def ordered (f : Frame) (s : List (E 2)) :=
  s.Pairwise (fun b a => X f a < X f b)

private def detOK (f : Frame) := ∀ a b c, turn (f a) (f b) (f c) = turn a b c

private lemma turnSlope (d : detOK f) (u : X f a < X f b) (v : X f b < X f c) :
    0 < turn a b c ↔ slope f a b < slope f b c := by
  rw [← d, slope, slope, div_lt_div_iff₀ (sub_pos.mpr u) (sub_pos.mpr v)]
  unfold X Y turn
  rw [sub_pos, mul_comm (f c 1 - f b 1)]

private def test (f : Frame) (m : ℝ) (p : E 2) := Y f p - m * X f p

private lemma line_eq (u : X f a < X f b) :
    test f (slope f a b) b = test f (slope f a b) a := by
  unfold test slope
  field_simp [sub_ne_zero.mpr u.ne']
  ring

private lemma popBound (d : detOK f) (u : X f a < X f b) (v : X f b < X f c)
    (h : turn a b c ≤ 0) (m r : ℝ) (ha : r ≤ test f m a) (hc : r ≤ test f m c) :
    r ≤ test f m b := by
  have hs := le_of_not_gt (mt (turnSlope d u v).mpr (not_lt.mpr h))
  by_cases hm : m ≤ slope f a b
  · have e := line_eq u
    unfold test at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr u.le)]
  · have e := line_eq v
    unfold test at *
    nlinarith [mul_nonneg (sub_nonneg.mpr (hs.trans (le_of_not_ge hm))) (sub_nonneg.mpr v.le)]

private lemma trimSub (c : E 2) (s : List (E 2)) : (trim c s).Sublist s := by
  induction s using trim.induct c with
  | case1 b a s h ih => rw [trim, ite_eq_left h]; exact ih.cons _
  | case2 b a s h => rw [trim, ite_eq_right h]
  | case3 s h => cases s with
    | nil => simp [trim]
    | cons b s => cases s with
      | nil => simp [trim]
      | cons a s => exact False.elim (h b a s rfl)


private def closedPop (f : Frame) (S : Set (E 2)) :=
  ∀ a b c, X f a < X f b → X f b < X f c → turn a b c ≤ 0 → a ∈ S → c ∈ S → b ∈ S

private lemma pushAux (d : detOK f) (c : E 2) (s : List (E 2))
    (o : ordered f (c :: s)) (r : rising f s) :
    rising f (push s c) ∧ ∀ S, closedPop f S → (∀ p ∈ push s c, p ∈ S) → ∀ p ∈ s, p ∈ S := by
  unfold push
  induction s using trim.induct c with
  | case1 b a s h ih =>
    rw [trim, ite_eq_left h]
    have hv := List.pairwise_cons.mp o
    have hu := List.pairwise_cons.mp hv.2
    have rt : rising f (a :: s) := by
      cases s with
      | nil => trivial
      | cons x xs => rw [rising] at r; exact r.2
    obtain ⟨ri, hi⟩ := ih (List.pairwise_cons.mpr ⟨fun p hp => hv.1 p (by simp [hp]), hu.2⟩) rt
    refine ⟨ri, fun S cl k => ?_⟩
    have t := hi S cl k
    refine List.forall_mem_cons.mpr ⟨?_, t⟩
    exact cl a b c (hu.1 a (by simp)) (hv.1 b (by simp)) h (t a (by simp)) (k c (by simp))
  | case2 b a s h =>
    rw [trim, ite_eq_right h, rising]
    have hv := List.pairwise_cons.mp o
    have hu := List.pairwise_cons.mp hv.2
    exact ⟨⟨(turnSlope d (hu.1 a (by simp)) (hv.1 b (by simp))).mp (lt_of_not_ge h), r⟩,
      fun _ _ k p hp => k p (.tail _ hp)⟩
  | case3 s h =>
    cases s with
    | nil => simp [trim, rising]
    | cons b s => cases s with
      | nil => simp [trim, rising]
      | cons a s => exact False.elim (h b a s rfl)

private lemma stackAux (d : detOK f) (ps : List (E 2))
    (o : ps.Pairwise (fun a b => X f a < X f b)) :
    let t := ps.foldl push []
    t.Sublist ps.reverse ∧ rising f t ∧
    ∀ S, Convex ℝ S → closedPop f S → (∀ p ∈ t, p ∈ S) →
      convexHull ℝ {p | p ∈ ps} ⊆ S := by
  induction ps using List.reverseRecOn with
  | nil => simp [rising]
  | append_singleton ps c ih =>
    obtain ⟨ho, _, hc⟩ := List.pairwise_append.mp o
    obtain ⟨sub, r, k⟩ := ih ho
    have ord : ordered f (c :: ps.foldl push []) := by
      apply List.pairwise_cons.mpr
      exact ⟨fun p hp => hc p (List.mem_reverse.mp (sub.subset hp)) c (by simp),
        (List.pairwise_reverse.mpr ho).sublist sub⟩
    obtain ⟨ri, hi⟩ := pushAux d c _ ord r
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    refine ⟨((trimSub c _).trans sub).cons_cons c, ri, fun S cv cl hs => convexHull_min ?_ cv⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact k S cv cl (hi S cl hs) (subset_convexHull ℝ _ h)
    · exact hs p (by simp [push, List.mem_singleton.mp h])


private lemma linX (f : Frame) : IsLinearMap ℝ (X f) := by
  constructor <;> intros <;> simp [X]

private lemma linTest (f : Frame) (m : ℝ) : IsLinearMap ℝ (test f m) := by
  constructor <;> intros <;> simp [test, X, Y] <;> ring

private def capped (f : Frame) (b : E 2) (M : ℝ) : List (E 2) → Prop
  | [] => True
  | a :: _ => slope f a b ≤ M

private lemma shift (m n : ℝ) (h : m ≤ n) (u : X f a ≤ X f b) :
    test f n b - test f n a ≤ test f m b - test f m a := by
  unfold test
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]

private lemma support (o : ordered f (b :: s)) (r : rising f (b :: s))
    (M : ℝ) (cap : capped f b M s) :
    (∀ q ∈ b :: s, test f M b ≤ test f M q) ∧
    ∀ p ∈ path (b :: s), ∃ m ≤ M, ∀ q ∈ b :: s, test f m p ≤ test f m q := by
  induction s generalizing b M with
  | nil =>
    simp only [path, Set.mem_singleton_iff, List.forall_mem_singleton]
    exact ⟨le_rfl, fun p hp => hp ▸ ⟨M, le_rfl, le_rfl⟩⟩
  | cons a s ih =>
    obtain ⟨hb, ot⟩ := List.pairwise_cons.mp o
    have u := hb a (by simp)
    have rt : rising f (a :: s) ∧ capped f a (slope f a b) s := by
      cases s with
      | nil => exact ⟨by trivial, by trivial⟩
      | cons c s => rw [rising] at r; exact ⟨r.2, r.1.le⟩
    obtain ⟨ha, hp⟩ := ih ot rt.1 _ rt.2
    have e := line_eq u
    change slope f a b ≤ M at cap
    constructor
    · refine List.forall_mem_cons.mpr ⟨le_rfl, fun q hq => ?_⟩
      have l := shift _ _ cap (hb q hq).le
      linarith [ha q hq]
    · intro p h
      rw [path] at h
      rcases h with h | h
      · have l : test f (slope f a b) p ≤ test f (slope f a b) a :=
          (convex_halfSpace_le (linTest f _) (test f (slope f a b) a)).segment_subset
            (show test f (slope f a b) a ≤ _ from le_rfl) e.le h
        exact ⟨_, cap, List.forall_mem_cons.mpr ⟨l.trans e.ge, fun q hq => l.trans (ha q hq)⟩⟩
      · obtain ⟨m, hm, k⟩ := hp p h
        refine ⟨m, hm.trans cap, List.forall_mem_cons.mpr ⟨?_, k⟩⟩
        linarith [shift _ _ hm u.le, k a (by simp)]


private lemma pathSubset {K : Set (E 2)} (cv : Convex ℝ K)
    (hs : ∀ p ∈ s, p ∈ K) : path s ⊆ K := by
  induction s with
  | nil => simp [path]
  | cons b s ih =>
    cases s with
    | nil => simpa [path] using hs
    | cons a s =>
      rw [path]
      exact Set.union_subset (cv.segment_subset (hs a (by simp)) (hs b (by simp)))
        (ih (fun p hp => hs p (.tail _ hp)))

private lemma cover (o : ordered f (b :: s)) (x : ℝ) (hi : x ≤ X f b)
    (lo : ∃ p ∈ b :: s, X f p ≤ x) : ∃ p ∈ path (b :: s), X f p = x := by
  induction s generalizing b with
  | nil =>
    simp only [List.mem_singleton, exists_eq_left] at lo
    exact ⟨b, by simp [path], le_antisymm lo hi⟩
  | cons a s ih =>
    rw [path]
    by_cases h : X f a ≤ x
    · have hx : x ∈ segment ℝ (X f a) (X f b) := by
        rw [segment_eq_Icc (h.trans hi)]
        exact ⟨h, hi⟩
      let L := (IsLinearMap.mk' _ (linX f)).toAffineMap
      change x ∈ segment ℝ (L a) (L b) at hx
      rw [← image_segment] at hx
      obtain ⟨p, hp, e⟩ := hx
      exact ⟨p, Or.inl hp, e⟩
    · obtain ⟨hb, ot⟩ := List.pairwise_cons.mp o
      obtain ⟨p, hp, l⟩ := lo
      have mem : p ∈ a :: s := by
        rcases List.mem_cons.mp hp with rfl | t
        · exact False.elim (h ((hb a (by simp)).le.trans l))
        · exact t
      obtain ⟨z, hz, e⟩ := ih ot (le_of_not_ge h) ⟨p, mem, l⟩
      exact ⟨z, Or.inr hz, e⟩

private lemma sameXY {p q : E 2} (hx : X f p = X f q) (hy : Y f p = Y f q) : p = q := by
  apply f.injective
  ext i
  fin_cases i
  · exact hx
  · exact hy

private lemma boundary (d : detOK f) (o : ordered f s) (r : rising f s)
    (K : Set (E 2)) (cv : Convex ℝ K) (hs : ∀ p ∈ s, p ∈ K)
    (liftS : ∀ S, Convex ℝ S → closedPop f S → (∀ p ∈ s, p ∈ S) → K ⊆ S) :
    path s = lowerBoundary f K ∧
    ∀ q ∈ K, ∃ p ∈ path s, X f p = X f q ∧ Y f p ≤ Y f q := by
  have reach : ∀ q ∈ K, ∃ p ∈ path s, X f p = X f q := by
    intro q hq
    have lo : ∃ p ∈ s, X f p ≤ X f q := by
      by_contra! h
      exact lt_irrefl _ (show X f q < X f q from
        liftS _ (convex_halfSpace_gt (linX f) (X f q))
          (fun _ _ _ u _ _ ha _ => lt_trans ha u) h hq)
    cases s with
    | nil => simp at lo
    | cons b s =>
      apply cover o _ _ lo
      apply liftS _ (convex_halfSpace_le (linX f) (X f b))
        (fun _ _ _ _ v _ _ hc => le_trans v.le hc) _ hq
      exact List.forall_mem_cons.mpr ⟨le_refl (X f b), fun p hp => ((List.pairwise_cons.mp o).1 p hp).le⟩
  have below : path s ⊆ lowerBoundary f K := by
    intro p hp
    refine ⟨pathSubset cv hs hp, fun q hq e => ?_⟩
    cases s with
    | nil => simp [path] at hp
    | cons b s =>
      have cap : ∃ M, capped f b M s := by
        cases s with
        | nil => exact ⟨0, trivial⟩
        | cons a s => exact ⟨slope f a b, le_rfl⟩
      obtain ⟨M, hM⟩ := cap
      obtain ⟨m, _, k⟩ := (support o r M hM).2 p hp
      have l : test f m p ≤ test f m q := liftS _
        (convex_halfSpace_ge (linTest f m) (test f m p))
        (fun _ _ _ u v h => popBound d u v h m _) k hq
      simpa [test, e] using l
  constructor
  · refine Set.Subset.antisymm below ?_
    intro q hq
    obtain ⟨p, hp, e⟩ := reach q hq.1
    have eq := sameXY e (le_antisymm ((below hp).2 q hq.1 e.symm) (hq.2 p (below hp).1 e))
    exact eq ▸ hp
  · intro q hq
    obtain ⟨p, hp, e⟩ := reach q hq
    exact ⟨p, hp, e, (below hp).2 q hq e.symm⟩


theorem chainInvariant_of_order (d : ∀ a b c, turn (f a) (f b) (f c) = turn a b c)
    {ps : List (E 2)} (o : ps.Pairwise (fun a b => X f a < X f b)) :
    chainInvariant f ps := by
  obtain ⟨sub, r, k⟩ := stackAux d ps o
  have ss := sub.reverse
  rw [List.reverse_reverse] at ss
  unfold chainInvariant scan
  simp only [List.reverse_reverse]
  exact ⟨ss, o.sublist ss, r, boundary d ((List.pairwise_reverse.mpr o).sublist sub) r _
    (convex_convexHull ℝ _) (fun _ h => subset_convexHull ℝ _ (List.mem_reverse.mp (sub.subset h))) k⟩

private def shear (t : ℝ) : Frame where
  toFun p := !₂[p 0 + t * p 1, p 1]
  invFun p := !₂[p 0 - t * p 1, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' c p := by ext i; fin_cases i <;> simp; ring

private lemma geometry (d : detOK f) : preservesGeometry f := by
  refine ⟨d, fun S => ?_⟩
  rw [image_extremePoints]
  exact congrArg (Set.extremePoints ℝ) (f.toLinearMap.image_convexHull S)

open Filter Topology

private lemma small (ps : List (E 2)) (o : ps.Pairwise strictLex) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ps.Pairwise (fun a b => X (shear t) a < X (shear t) b) := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    obtain ⟨h, ho⟩ := List.pairwise_cons.mp o
    simp only [List.pairwise_cons]
    apply Filter.eventually_and.mpr
    refine ⟨(eventually_all_finite ps.finite_toSet).mpr ?_, ih ho⟩
    intro b hb
    change ∀ᶠ t : ℝ in 𝓝[>] 0, a 0 + t * a 1 < b 0 + t * b 1
    rcases h b hb with h | ⟨e,h⟩
    · have lim (p : E 2) : Tendsto (fun t : ℝ => p 0 + t * p 1) (𝓝[>] 0) (𝓝 (p 0)) := by
        simpa using (tendsto_const_nhds (x := p 0) (f := 𝓝[>] (0 : ℝ))).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (p 1))
      exact (lim a).eventually_lt (lim b) h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [e]
      exact add_lt_add_right (mul_lt_mul_of_pos_left h ht) _


theorem scanInvariant : invariantSpec := by
  intro ps o δ hδ
  obtain ⟨t, ht, ltδ, ord⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and (small ps o))).exists
  let f := shear t
  let g := f.trans (LinearEquiv.neg ℝ)
  have df : detOK f := by
    intro a b c
    change (b 0 + t * b 1 - (a 0 + t * a 1)) * (c 1 - b 1) -
      (b 1 - a 1) * (c 0 + t * c 1 - (b 0 + t * b 1)) = turn a b c
    unfold turn
    ring
  have dg : detOK g := by
    intro a b c
    rw [← df a b c]
    change turn (-(f a)) (-(f b)) (-(f c)) = _
    simp [turn]
    ring
  have rev : ps.reverse.Pairwise (fun a b => X g a < X g b) := by
    apply List.pairwise_reverse.mpr
    exact ord.imp (fun {a b} h => show -X f b < -X f a from neg_lt_neg h)
  exact ⟨t, ht, ltδ, f, g, fun _ => ⟨rfl, rfl, rfl⟩, geometry df, geometry dg, ord,
    fun _ h => chainInvariant_of_order df (ord.sublist h.sublist),
    fun _ h => chainInvariant_of_order dg (rev.sublist h.sublist)⟩

end A056.GScan

