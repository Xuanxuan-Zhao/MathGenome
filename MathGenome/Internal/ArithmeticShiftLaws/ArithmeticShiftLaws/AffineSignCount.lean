import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineSignCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace ArithmeticShiftLaws.AffineSignCount

noncomputable section

private theorem mem_traces {X A : Type} [Fintype A] {adm : X → Prop}
    {obs : X → A} {a : A} :
    a ∈ traces adm obs ↔ ∃ x, adm x ∧ obs x = a := by
  classical
  simp [traces]

@[local simp] private theorem positiveSign_eq_true (r : ℝ) :
    positiveSign r = true ↔ 0 < r := by
  classical
  simp [positiveSign]

@[local simp] private theorem positiveSign_eq_false (r : ℝ) :
    positiveSign r = false ↔ r ≤ 0 := by
  classical
  simp [positiveSign, not_lt]

private theorem regionBound_succ (m h : ℕ) :
    regionBound (m + 1) (h + 1) = regionBound m (h + 1) + regionBound m h := by
  unfold regionBound
  rw [Finset.sum_range_succ' (fun k => (m + 1).choose k),
    Finset.sum_range_succ' (fun k => m.choose k) (h + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.succ_eq_add_one]
  omega

private theorem regionBound_mono_forms (m h : ℕ) :
    regionBound m h ≤ regionBound (m + 1) h := by
  cases h with
  | zero => simp [regionBound]
  | succ h => rw [regionBound_succ]; omega

private theorem regionBound_pow (m h : ℕ) :
    regionBound m h ≤ (h + 1) * (m + 1) ^ h := by
  unfold regionBound
  calc
    _ ≤ ∑ _k ∈ range (h + 1), (m + 1) ^ h := by
      apply sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow m k).trans
        ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans
          (Nat.pow_le_pow_right (by omega) (by simpa using hk)))
    _ = _ := by simp

section Geometry

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A sign pattern seen on both sides of the new hyperplane is seen on it. -/
private theorem crosses_hyperplane {ι : Type} (f : ι → V →ᵃ[ℝ] ℝ)
    (q : V →ᵃ[ℝ] ℝ) (b : ι → Bool) {x y : V}
    (hxq : q x < 0) (hyq : 0 < q y)
    (hx : ∀ i, f i x ≠ 0) (hy : ∀ i, f i y ≠ 0)
    (hxb : ∀ i, positiveSign (f i x) = b i)
    (hyb : ∀ i, positiveSign (f i y) = b i) :
    ∃ z, q z = 0 ∧ (∀ i, f i z ≠ 0) ∧ (∀ i, positiveSign (f i z) = b i) := by
  let t : ℝ := -q x / (q y - q x)
  let z := AffineMap.lineMap x y t
  have hd : 0 < q y - q x := sub_pos.mpr (hxq.trans hyq)
  have ht : 0 < t := div_pos (neg_pos.mpr hxq) hd
  have ht' : 0 < 1 - t := by
    apply sub_pos.mpr
    exact (div_lt_one hd).mpr (by linarith)
  have heval (g : V →ᵃ[ℝ] ℝ) : g z = (1 - t) * g x + t * g y := by
    change g (AffineMap.lineMap x y t) = _
    rw [g.apply_lineMap, AffineMap.lineMap_apply_module]
    rfl
  have hzq : q z = 0 := by
    rw [heval]
    dsimp [t]
    field_simp [hd.ne']
    ring
  have hsign (i : ι) : f i z ≠ 0 ∧ positiveSign (f i z) = b i := by
    cases hbi : b i with
    | false =>
      have hx' : f i x < 0 :=
        lt_of_le_of_ne ((positiveSign_eq_false _).mp (by simpa [hbi] using hxb i)) (hx i)
      have hy' : f i y < 0 :=
        lt_of_le_of_ne ((positiveSign_eq_false _).mp (by simpa [hbi] using hyb i)) (hy i)
      have hz : f i z < 0 := by
        rw [heval]
        exact add_neg (mul_neg_of_pos_of_neg ht' hx') (mul_neg_of_pos_of_neg ht hy')
      exact ⟨hz.ne, (positiveSign_eq_false _).mpr hz.le⟩
    | true =>
      have hx' : 0 < f i x := (positiveSign_eq_true _).mp (by simpa [hbi] using hxb i)
      have hy' : 0 < f i y := (positiveSign_eq_true _).mp (by simpa [hbi] using hyb i)
      have hz : 0 < f i z := by
        rw [heval]
        exact add_pos (mul_pos ht' hx') (mul_pos ht hy')
      exact ⟨hz.ne', (positiveSign_eq_true _).mpr hz⟩
  exact ⟨z, hzq, fun i => (hsign i).1, fun i => (hsign i).2⟩

private theorem strictRegions_fin (m : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      (f : Fin m → V →ᵃ[ℝ] ℝ),
      (traces (fun x => ∀ i, f i x ≠ 0) (fun x i => positiveSign (f i x))).card ≤
        regionBound m (Module.finrank ℝ V) := by
  induction m with
  | zero =>
    intro V _ _ _ f
    have hu : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
    refine (card_le_card (subset_univ _)).trans ?_
    rw [hu]
    unfold regionBound
    exact single_le_sum (f := fun k => Nat.choose 0 k) (fun _ _ => Nat.zero_le _)
      (by simp : 0 ∈ range (Module.finrank ℝ V + 1))
  | succ m ih =>
    intro V _ _ _ f
    classical
    let q := f 0
    let g (i : Fin m) := f i.succ
    let nz (x : V) := ∀ i, g i x ≠ 0
    let obs (x : V) (i : Fin m) := positiveSign (g i x)
    let T (b : Bool) := traces (fun x => nz x ∧ q x ≠ 0 ∧ positiveSign (q x) = b) obs
    have htotal :
        (traces (fun x => ∀ i, f i x ≠ 0) (fun x i => positiveSign (f i x))).card ≤
          (T false).card + (T true).card := by
      let S (b : Bool) := (T b).image (fun (s : Fin m → Bool) => @Fin.cons m (fun _ => Bool) b s)
      refine (card_le_card (t := S false ∪ S true) ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_traces.mp hp
      have hmem : (fun i => positiveSign (f i x)) ∈ S (positiveSign (q x)) := by
        apply mem_image.mpr
        refine ⟨obs x, mem_traces.mpr ⟨x, ⟨fun i => hx i.succ, hx 0, rfl⟩, rfl⟩, ?_⟩
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      cases hb : positiveSign (q x) with
      | false => exact mem_union_left _ (hb ▸ hmem)
      | true => exact mem_union_right _ (hb ▸ hmem)
    have hsub (side : Bool) : T side ⊆ traces nz obs := by
      intro b hb
      obtain ⟨x, hx, he⟩ := mem_traces.mp hb
      exact mem_traces.mpr ⟨x, hx.1, he⟩
    have hprev : (T false ∪ T true).card ≤ regionBound m (Module.finrank ℝ V) :=
      (card_le_card (union_subset (hsub false) (hsub true))).trans (ih g)
    have hcross (b : Fin m → Bool) (hb : b ∈ T false ∩ T true) :
        ∃ z, q z = 0 ∧ nz z ∧ obs z = b := by
      obtain ⟨hx, hy⟩ := mem_inter.mp hb
      obtain ⟨x, ⟨hx, hxq, hxs⟩, hxb⟩ := mem_traces.mp hx
      obtain ⟨y, ⟨hy, _, hys⟩, hyb⟩ := mem_traces.mp hy
      have hxlt := lt_of_le_of_ne ((positiveSign_eq_false _).mp hxs) hxq
      have hygt := (positiveSign_eq_true _).mp hys
      obtain ⟨z, hzq, hz, hzb⟩ := crosses_hyperplane g q b hxlt hygt hx hy
        (congrFun hxb) (congrFun hyb)
      exact ⟨z, hzq, hz, funext hzb⟩
    rw [← card_union_add_card_inter] at htotal
    by_cases hlin : q.linear = 0
    · obtain ⟨c, hq⟩ := q.linear_eq_zero_iff_exists_const.mp hlin
      have hempty : T false ∩ T true = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hx, hy⟩ := mem_inter.mp hb
        obtain ⟨x, ⟨_, hxq, hxs⟩, _⟩ := mem_traces.mp hx
        obtain ⟨y, ⟨_, _, hys⟩, _⟩ := mem_traces.mp hy
        have hc := (positiveSign_eq_false _).mp hxs
        have hc' := (positiveSign_eq_true _).mp hys
        simp only [hq, AffineMap.const_apply] at hc hc'
        exact hc'.not_ge hc
      rw [hempty, card_empty, add_zero] at htotal
      exact htotal.trans (hprev.trans (regionBound_mono_forms _ _))
    · by_cases hne : (T false ∩ T true).Nonempty
      · obtain ⟨b, hb⟩ := hne
        obtain ⟨z, hz, _, _⟩ := hcross b hb
        let K := LinearMap.ker q.linear
        let embed : K →ᵃ[ℝ] V :=
          (AffineEquiv.vaddConst ℝ z).toAffineMap.comp K.subtype.toAffineMap
        have hsplit : (T false ∩ T true).card ≤ regionBound m (Module.finrank ℝ K) := by
          let r (i : Fin m) := (g i).comp embed
          refine (card_le_card (t := traces (fun v => ∀ i, r i v ≠ 0)
            (fun v i => positiveSign (r i v))) ?_).trans (ih r)
          intro a ha
          obtain ⟨w, hwq, hw, hwa⟩ := hcross a ha
          have hk : w - z ∈ K := by
            change q.linear (w -ᵥ z) = 0
            rw [q.linear_apply_vsub, vsub_eq_sub, hwq, hz, sub_zero]
          have he : embed ⟨w - z, hk⟩ = w := by
            change (w - z) + z = w
            exact sub_add_cancel _ _
          exact mem_traces.mpr ⟨⟨w - z, hk⟩,
            by simpa [r, AffineMap.comp_apply, he] using hw,
            by simpa [r, AffineMap.comp_apply, he] using hwa⟩
        have hdim : Module.finrank ℝ V = Module.finrank ℝ K + 1 := by
          have hr := q.linear.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hlin), finrank_top, Module.finrank_self] at hr
          simpa [K, Nat.add_comm] using hr.symm
        calc
          _ ≤ (T false ∪ T true).card + (T false ∩ T true).card := htotal
          _ ≤ regionBound m (Module.finrank ℝ V) + regionBound m (Module.finrank ℝ K) :=
            Nat.add_le_add hprev hsplit
          _ = regionBound (m + 1) (Module.finrank ℝ V) := by rw [hdim, regionBound_succ]
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, card_empty, add_zero] at htotal
        exact htotal.trans (hprev.trans (regionBound_mono_forms _ _))

end Geometry

theorem strictRegions : Specs.StrictRegions := by
  classical
  intro V ι _ _ _ _ f
  let e := Fintype.equivFin ι
  let g := fun j => f (e.symm j)
  refine (card_le_card_of_injOn (fun b j => b (e.symm j)) ?_ ?_).trans
    (strictRegions_fin (Fintype.card ι) g)
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_traces.mp hb
    exact mem_traces.mpr ⟨x, fun j => hx (e.symm j), rfl⟩
  · intro b _ c _ h
    funext i
    simpa using congrFun h (e i)

private theorem exists_small_positive {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < v i → ε < v i := by
  classical
  let R := insert 1 ((univ.image v).filter (fun r => 0 < r))
  have hR : R.Nonempty := ⟨1, mem_insert_self _ _⟩
  have hpos : 0 < R.min' hR := by
    have h := min'_mem R hR
    change R.min' hR ∈ insert 1 _ at h
    rcases mem_insert.mp h with e | h
    · rw [e]; exact zero_lt_one
    · exact (mem_filter.mp h).2
  refine ⟨R.min' hR / 2, by linarith, ?_⟩
  intro i hi
  have hm : v i ∈ R :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ i), hi⟩)
  have := min'_le R (v i) hm
  linarith

private theorem strictTests_binomial {V ι : Type} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ) :
    letI := Classical.decEq ι
    (traces (fun _ => True) (fun x i => positiveSign (f i x))).card ≤
      regionBound (Fintype.card ι) (Module.finrank ℝ V) := by
  classical
  let S := traces (fun _ => True) (fun x i => positiveSign (f i x))
  have hrep (b : S) : ∃ x, (fun i => positiveSign (f i x)) = b.val :=
    (mem_traces.mp b.property).imp (fun _ h => h.2)
  choose x hx using hrep
  obtain ⟨ε, hε, hsmall⟩ := exists_small_positive (fun a : S × ι => f a.2 (x a.1))
  let g (i : ι) := f i - AffineMap.const ℝ V ε
  have hshift (b : S) (i : ι) :
      g i (x b) ≠ 0 ∧ positiveSign (g i (x b)) = positiveSign (f i (x b)) := by
    change f i (x b) - ε ≠ 0 ∧ positiveSign (f i (x b) - ε) = positiveSign (f i (x b))
    by_cases hi : 0 < f i (x b)
    · have hp := sub_pos.mpr (hsmall (b, i) hi)
      rw [(positiveSign_eq_true _).mpr hi, (positiveSign_eq_true _).mpr hp]
      exact ⟨hp.ne', rfl⟩
    · have hn : f i (x b) - ε < 0 := sub_neg.mpr ((le_of_not_gt hi).trans_lt hε)
      rw [(positiveSign_eq_false _).mpr (le_of_not_gt hi),
        (positiveSign_eq_false _).mpr hn.le]
      exact ⟨hn.ne, rfl⟩
  refine (card_le_card (s := S) (t := traces (fun y => ∀ i, g i y ≠ 0)
    (fun y i => positiveSign (g i y))) ?_).trans (strictRegions g)
  intro b hb
  let s : S := ⟨b, hb⟩
  exact mem_traces.mpr ⟨x s, fun i => (hshift s i).1,
    (funext fun i => (hshift s i).2).trans (hx s)⟩

theorem strictTests : Specs.StrictTests := by
  classical
  intro V ι _ _ _ _ f
  exact (strictTests_binomial f).trans (regionBound_pow _ _)

private theorem card_traces_comp_le {X A B : Type} [Fintype A] [Fintype B]
    (adm : X → Prop) (obs : X → A) (decode : A → B) :
    (traces adm (fun x => decode (obs x))).card ≤ (traces (fun _ => True) obs).card := by
  classical
  refine (card_le_card (t := (traces (fun _ => True) obs).image decode) ?_).trans card_image_le
  intro b hb
  obtain ⟨x, _, rfl⟩ := mem_traces.mp hb
  exact mem_image_of_mem decode (mem_traces.mpr ⟨x, trivial, rfl⟩)

theorem threeWaySigns : Specs.ThreeWaySigns := by
  classical
  intro V ι _ _ _ _ f
  letI := Classical.decEq (Bool × ι)
  let g (i : Bool × ι) : V →ᵃ[ℝ] ℝ := if i.1 then f i.2 else -f i.2
  let decode (b : Bool × ι → Bool) (i : ι) := (b (false, i), b (true, i))
  have he (x : V) :
      (fun i => threeWaySign (f i x)) = decode (fun i => positiveSign (g i x)) := by
    funext i
    simp [threeWaySign, decode, g, AffineMap.coe_neg]
  rw [funext he]
  exact (card_traces_comp_le _ _ decode).trans
    (by simpa [Fintype.card_prod] using strictTests g)

theorem primeThresholds : Specs.PrimeThresholds := by
  classical
  intro d
  refine ⟨(d + 3) * 3 ^ (d + 2), ?_⟩
  intro l P hl hP a
  let V := (Fin d → ℝ) × ℝ × ℝ
  let u : V →ₗ[ℝ] (Fin d → ℝ) := LinearMap.fst _ _ _
  let cs : V →ₗ[ℝ] (ℝ × ℝ) := LinearMap.snd _ _ _
  let c : V →ₗ[ℝ] ℝ := (LinearMap.fst _ _ _).comp cs
  let s : V →ₗ[ℝ] ℝ := (LinearMap.snd _ _ _).comp cs
  let F (p : P) : V →ₗ[ℝ] ℝ :=
    (∑ j : Fin d, ((LinearMap.proj j).comp u).smulRight (a p j)) -
      c.smulRight (Real.log (p.val : ℝ))
  have hF (p : P) (x : V) :
      F p x = ∑ j : Fin d, x.1 j * a p j - x.2.1 * Real.log (p.val : ℝ) := by
    simp [F, u, c, cs, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_eq_mul]
    rfl
  letI := Classical.decEq (Bool × P)
  let g (i : Bool × P) : V →ᵃ[ℝ] ℝ :=
    ((if i.1 then F i.2 else -F i.2) - s).toAffineMap
  let decode (b : Bool × P → Bool) (p : P) := b (false, p) || b (true, p)
  have he (x : V) :
      (fun p : P => positiveSign
        (|∑ j : Fin d, x.1 j * a p j - x.2.1 * Real.log (p.val : ℝ)| - x.2.2)) =
        decode (fun i => positiveSign (g i x)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [decode, g, LinearMap.coe_toAffineMap, s, cs, ← hF, sub_pos, lt_abs, or_comm]
    rfl
  rw [funext he]
  have hd : Module.finrank ℝ V = d + 2 := by
    simp [V, Module.finrank_prod]
  have hm : P.card ≤ l := by
    calc
      P.card ≤ (Ico l (2 * l)).card :=
        card_le_card (fun p hp => mem_Ico.mpr (hP p hp).2)
      _ = l := by simp; omega
  calc
    _ ≤ (traces (fun _ => True) (fun x i => positiveSign (g i x))).card :=
      card_traces_comp_le _ _ decode
    _ ≤ (d + 2 + 1) * (2 * P.card + 1) ^ (d + 2) := by
      simpa [hd, Fintype.card_prod] using strictTests g
    _ ≤ (d + 3) * (3 * l) ^ (d + 2) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

end
end ArithmeticShiftLaws.AffineSignCount
