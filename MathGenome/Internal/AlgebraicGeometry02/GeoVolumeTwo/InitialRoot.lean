import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.InitialRoot
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ValuePoints

noncomputable section
namespace GeoVolumeTwo.InitialRoot
open Trop Toric Polynomial Filter
universe u
variable {K : Type u} [Field K] (v : RealVal K)

private def Dominant (p : K[X]) : Prop :=
  ∃ i, 0 < v (p.coeff i) ∧ ∀ j, j ≠ i → v (p.coeff j) < v (p.coeff i)

/- For a root strictly inside the unit circle, the dominant index shifts
by one. For a root outside, it stays fixed. In both cases the maximum
is multiplied by max 1 (v a). -/
private lemma mul_linear {p : K[X]} (hp : Dominant v p) {a : K} (ha : v a ≠ 1) :
    Dominant v (p * (X - C a)) := by
  obtain ⟨i, hi, h⟩ := hp
  have le (j) : v (p.coeff j) ≤ v (p.coeff i) := by
    by_cases e : j = i
    · subst j; exact le_rfl
    exact (h j e).le
  have sh (j) : v ((p * X).coeff j) ≤ v (p.coeff i) := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact le j
  rw [mul_sub]
  rcases ha.lt_or_gt with ha|ha
  · have small (j) : v ((p * C a).coeff j) < v (p.coeff i) := by
      rw [coeff_mul_C, map_mul]
      exact (mul_le_mul_of_nonneg_right (le j) zero_le).trans_lt (by simpa using mul_lt_mul_of_pos_left ha hi)
    refine ⟨i+1, ?_⟩
    have he : v ((p * X - p * C a).coeff (i+1)) = v (p.coeff i) := by
      rw [coeff_sub, coeff_mul_X, v.map_sub_eq_of_lt_left (small _)]
    rw [he]
    refine ⟨hi, fun j hj => ?_⟩
    rw [coeff_sub]
    apply v.map_sub_lt _ (small j)
    cases j with
    | zero => simpa using hi
    | succ j => rw [coeff_mul_X]; exact h j (fun e => hj (congrArg Nat.succ e))
  · have big : v (p.coeff i) < v (p.coeff i) * v a := by simpa using mul_lt_mul_of_pos_left ha hi
    refine ⟨i, ?_⟩
    have he : v ((p * X - p * C a).coeff i) = v (p.coeff i) * v a := by
      rw [coeff_sub, coeff_mul_C, v.map_sub_eq_of_lt_right, map_mul]
      rw [map_mul]
      exact (sh i).trans_lt big
    rw [he]
    refine ⟨hi.trans big, fun j hj => ?_⟩
    rw [coeff_sub, coeff_mul_C]
    apply v.map_sub_lt ((sh j).trans_lt big)
    rw [map_mul]
    exact mul_lt_mul_of_pos_right (h j hj) (zero_lt_one.trans ha)

private lemma dominant_of_no_root [IsAlgClosed K] (p : K[X]) (hp : p ≠ 0)
    (hn : ∀ a, p.eval a = 0 → v a ≠ 1) : Dominant v p := by
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hr : ∀ a ∈ p.roots, v a ≠ 1 := fun a h => hn a ((mem_roots hp).mp h)
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  generalize p.roots = s at hr ⊢
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    refine ⟨0, by simp [hc, pos_iff_ne_zero], fun j hj => ?_⟩
    simp [coeff_C, hj, hc, pos_iff_ne_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C a), ← mul_assoc]
    exact mul_linear v (ih (fun b hb => hr b (Multiset.mem_cons_of_mem hb)))
      (hr a (Multiset.mem_cons_self _ _))

variable {n : ℕ}

private def wt (w m : Exponents n) : ℤ := ∑ i, w i * m i

/- Keep previous nonzero pairings by avoiding finitely many integer
parameters when adding a coordinate that detects the new vector. -/
private lemma avoid (s : Finset (Exponents n)) :
    ∃ w, ∀ m ∈ s, m ≠ 0 → wt w m ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert m s _ ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases h : wt w m ≠ 0 ∨ m = 0
    · refine ⟨w, ?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨fun hn => h.resolve_right hn, hw⟩
    push Not at h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h.2
    let W (k : ℤ) (j : Fin n) := k * w j + if j = i then 1 else 0
    have form (k : ℤ) (a : Exponents n) : wt (W k) a = k * wt w a + a i := by
      simp [wt, W, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum, ite_mul]
    have ev : ∀ᶠ k in (cofinite : Filter ℤ), ∀ a ∈ s, a ≠ 0 → wt (W k) a ≠ 0 := by
      refine (eventually_all_finset _).2 fun a ha => ?_
      by_cases hz : a = 0
      · simp [hz]
      simp only [hz, ne_eq, not_false_eq_true, true_implies, form]
      apply eventually_cofinite.mpr
      apply Set.Subsingleton.finite
      intro x hx y hy
      simp only [Set.mem_ofPred_eq, not_not] at hx hy
      exact mul_right_cancel₀ (hw a ha hz) (add_right_cancel (hx.trans hy.symm))
    obtain ⟨k, hk⟩ := ev.exists
    refine ⟨W k, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨fun _ => by simpa [form, h.1] using hi, hk⟩

private lemma separate (s : Finset (Exponents n)) :
    ∃ w, Set.InjOn (wt w) (↑s : Set (Exponents n)) := by
  classical
  obtain ⟨w, hw⟩ := avoid ((s ×ˢ s).image fun p => p.1 - p.2)
  refine ⟨w, fun a ha b hb he => ?_⟩
  by_contra h
  apply hw (a - b) (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩)
    (sub_ne_zero.mpr h)
  simpa [wt, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr he

private lemma prod_powers (z : Kˣ) (w a : Exponents n) :
    (∏ i, (((z ^ w i) ^ a i : Kˣ) : K)) = ↑(z ^ wt w a) := by
  unfold wt
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, zpow_mul, Units.val_mul]

private lemma univariate [IsAlgClosed K] (p : K[X])
    (hb : ∀ i, v (p.coeff i) ≤ 1) {i j : ℕ} (hne : i ≠ j)
    (hi : v (p.coeff i) = 1) (hj : v (p.coeff j) = 1) :
    ∃ z : Kˣ, v z = 1 ∧ p.eval (z : K) = 0 := by
  by_contra hn
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨k, _, hk⟩ := dominant_of_no_root v p hp (by
    intro a ha he
    have h : a ≠ 0 := by intro e; simp [e] at he
    exact hn ⟨Units.mk0 a h, he, ha⟩)
  have eq (l) (hl : v (p.coeff l) = 1) : l = k := by
    by_contra h
    exact (hk l h).not_ge ((hb k).trans hl.ge)
  exact hne ((eq i hi).trans (eq j hj).symm)

/- Restrict to xᵢ = z ^ wᵢ with no collisions on the support, then
subtract the minimum exponent to obtain an ordinary polynomial. -/
private lemma specialize [IsAlgClosed K] (f : CoordLaurent K n)
    (hb : ∀ m, v (f.coeff m) ≤ 1) {a b : Exponents n} (hne : a ≠ b)
    (ha : v (f.coeff a) = 1) (hb' : v (f.coeff b) = 1) :
    ∃ x : Fin n → Kˣ, (∀ i, v (x i) = 1) ∧ Toric.eval K x f = 0 := by
  classical
  let s := f.coeff.support
  have mem (m) (h : v (f.coeff m) = 1) : m ∈ s := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    simp [he] at h
  have ma := mem a ha
  have mb := mem b hb'
  obtain ⟨w, hw⟩ := separate s
  obtain ⟨r, _, hr⟩ := s.exists_min_image (wt w) ⟨a, ma⟩
  let d (m) := (wt w m - wt w r).toNat
  have hd (m) (hm : m ∈ s) : (d m : ℤ) = wt w m - wt w r :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hr m hm))
  have inj : Set.InjOn d (↑s : Set (Exponents n)) := by
    intro i mi j mj e
    apply hw mi mj
    have ee := congrArg Int.ofNat e
    change (d i : ℤ) = (d j : ℤ) at ee
    rw [hd i mi, hd j mj] at ee
    omega
  let p : K[X] := ∑ m ∈ s, monomial (d m) (f.coeff m)
  have coeff (m) (hm : m ∈ s) : p.coeff (d m) = f.coeff m := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem m hm]
    · simp
    intro i hi h
    rw [coeff_monomial, ite_eq_right (fun e => h (inj hi hm e))]
  have bound (j) : v (p.coeff j) ≤ 1 := by
    by_cases h : ∃ m ∈ s, d m = j
    · obtain ⟨m,hm,rfl⟩ := h
      rw [coeff m hm]
      exact hb m
    push Not at h
    have hz : p.coeff j = 0 := by
      unfold p
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun m hm => by rw [coeff_monomial, ite_eq_right (h m hm)]
    simp [hz]
  obtain ⟨z,hz,hp⟩ := univariate v p bound (show d a ≠ d b from fun e => hne (inj ma mb e))
    (by rwa [coeff a ma]) (by rwa [coeff b mb])
  refine ⟨fun i => z ^ w i, fun i => ?_, ?_⟩
  · simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hz, one_zpow]
  change (∑ m ∈ s, algebraMap K K (f.coeff m) *
    ∏ i, (((z ^ w i) ^ m i : Kˣ) : K)) = 0
  calc
    _ = p.eval (z : K) * ↑(z ^ wt w r) := by
      unfold p
      rw [eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [prod_powers, eval_monomial, mul_assoc, show algebraMap K K (f.coeff m) = f.coeff m from rfl]
      have he : z ^ wt w m = z ^ d m * z ^ wt w r := by
        rw [← zpow_natCast, ← zpow_add, hd m hm, sub_add_cancel]
      rw [he, Units.val_mul, Units.val_pow_eq_pow_val]
    _ = 0 := by rw [hp, zero_mul]

theorem exists_unit_zero [IsAlgClosed K] (v : RealVal K) {n : ℕ} (f : integralLaurent v n)
    (h : (↑(reduce v f).coeff.support : Set (Exponents n)).Nontrivial) :
    ∃ x : Fin n → Kˣ, (∀ i, v (x i) = 1) ∧ Toric.eval K x (extend v f) = 0 := by
  have hb (m) : v ((extend v f).coeff m) ≤ 1 := by
    rw [extend, AddMonoidAlgebra.coeff_mapRingHom]
    exact (v.mem_valuationSubring_iff _).mp (f.coeff m).property
  have unit (m) (hm : m ∈ (reduce v f).coeff.support) : v ((extend v f).coeff m) = 1 := by
    refine (hb m).eq_of_not_lt ?_
    rw [extend, AddMonoidAlgebra.coeff_mapRingHom]
    intro hlt
    apply Finsupp.mem_support_iff.mp hm
    rw [reduce, AddMonoidAlgebra.coeff_mapRingHom, IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff]
    exact hlt
  obtain ⟨a,ha,b,hb',hne⟩ := h
  exact specialize v _ hb hne (unit a ha) (unit b hb')

end GeoVolumeTwo.InitialRoot
