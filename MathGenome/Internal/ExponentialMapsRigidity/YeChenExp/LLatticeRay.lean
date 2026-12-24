import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLatticeRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace YeChenExp

open Module

private def planeDet (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.2 - y.1 * x.2

private lemma real_smul_fst (a : ℝ) (v : ℝ × ℝ) : (a • v).1 = a * v.1 := rfl

private lemma real_smul_snd (a : ℝ) (v : ℝ × ℝ) : (a • v).2 = a * v.2 := rfl

private lemma real_repr_two (b : Basis (Fin 2) ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    b.repr x 0 • b 0 + b.repr x 1 • b 1 = x := by
  simpa only [Fin.sum_univ_two] using b.sum_repr x

private lemma lattice_points_on_both_sides (L : Submodule ℤ (ℝ × ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin 2) ℤ L) :
    ∃ p q : L, 0 < p.val.1 ∧ 0 < q.val.1 ∧ 0 < p.val.2 ∧ q.val.2 < 0 := by
  let e := b.ofZLatticeBasis ℝ
  let B : ℝ := ∑ i, ‖e i‖
  let round (x : ℝ × ℝ) : L :=
    ⟨(ZSpan.floor e x).val, b.ofZLatticeBasis_span ℝ ▸ (ZSpan.floor e x).property⟩
  have err (x : ℝ × ℝ) :
      |x.1 - (round x).val.1| ≤ B ∧ |x.2 - (round x).val.2| ≤ B := by
    have h := ZSpan.norm_fract_le e x
    exact ⟨by simpa [Real.norm_eq_abs, ZSpan.fract, round, B] using
              (norm_fst_le (ZSpan.fract e x)).trans h,
           by simpa [Real.norm_eq_abs, ZSpan.fract, round, B] using
              (norm_snd_le (ZSpan.fract e x)).trans h⟩
  obtain ⟨hp₁, hp₂⟩ := err (B + 1, B + 1)
  obtain ⟨hq₁, hq₂⟩ := err (B + 1, -(B + 1))
  exact ⟨_, _, by linarith [(abs_le.mp hp₁).2], by linarith [(abs_le.mp hq₁).2],
    by linarith [(abs_le.mp hp₂).2], by linarith [(abs_le.mp hq₂).1]⟩

private def coordinateDet {L : Submodule ℤ (ℝ × ℝ)} (b : Basis (Fin 2) ℤ L)
    (p q : L) : ℤ :=
  b.repr p 0 * b.repr q 1 - b.repr q 0 * b.repr p 1

private lemma planeDet_eq_coordinateDet {L : Submodule ℤ (ℝ × ℝ)}
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin 2) ℤ L) (p q : L) :
    planeDet p.val q.val =
      (coordinateDet b p q : ℝ) * planeDet (b 0).val (b 1).val := by
  let e := b.ofZLatticeBasis ℝ
  have repr (x : L) :
      (b.repr x 0 : ℝ) • (b 0).val + (b.repr x 1 : ℝ) • (b 1).val = x.val := by
    simpa [e] using real_repr_two e x.val
  unfold coordinateDet
  push_cast
  conv_lhs => rw [← repr p, ← repr q]
  simp only [planeDet, Prod.fst_add, Prod.snd_add, real_smul_fst, real_smul_snd]
  ring

private lemma planeDet_neg {L : Submodule ℤ (ℝ × ℝ)} {p q : L}
    (hp₁ : 0 < p.val.1) (hq₁ : 0 < q.val.1) (hp₂ : 0 < p.val.2) (hq₂ : q.val.2 < 0) :
    planeDet p.val q.val < 0 :=
  sub_neg.mpr ((mul_neg_of_pos_of_neg hp₁ hq₂).trans (mul_pos hq₁ hp₂))

private lemma plane_repr {p q : ℝ × ℝ} (h : planeDet p q ≠ 0) (x : ℝ × ℝ) :
    (planeDet x q / planeDet p q) • p + (planeDet p x / planeDet p q) • q = x := by
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, real_smul_fst, real_smul_snd] <;>
    field_simp <;> unfold planeDet <;> ring

/-- A basis with positive first coordinates and opposite second coordinates exists
whenever the second coordinate is injective on the full lattice. -/
theorem latticeRayBasis (L : Submodule ℤ (ℝ × ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (hinj : Function.Injective (fun v : L => v.val.2)) :
    ∃ b : Basis (Fin 2) ℤ L,
      0 < (b 0).val.1 ∧ 0 < (b 1).val.1 ∧ 0 < (b 0).val.2 ∧ (b 1).val.2 < 0 := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin 2) := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, Module.finrank_prod]
    simp
  let b := (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard)
  let brackets (p q : L) : Prop :=
    0 < p.val.1 ∧ 0 < q.val.1 ∧ 0 < p.val.2 ∧ q.val.2 < 0
  -- Minimize the determinant in integer coordinates of the original basis.
  have hex : ∃ n : ℕ, ∃ p q : L, brackets p q ∧ (coordinateDet b p q).natAbs = n := by
    obtain ⟨p, q, hpq⟩ := lattice_points_on_both_sides L b
    exact ⟨_, p, q, hpq, rfl⟩
  obtain ⟨p, q, ⟨hp₁, hq₁, hp₂, hq₂⟩, hmin⟩ := Nat.find_spec hex
  have hd := planeDet_neg hp₁ hq₁ hp₂ hq₂
  have hdet_pos : 0 < |planeDet (b 0).val (b 1).val| := by
    apply abs_pos.mpr
    intro hz
    have := planeDet_eq_coordinateDet b p q
    rw [hz, mul_zero] at this
    exact hd.ne this
  have min_det (v w : L) (hvw : brackets v w) :
      |planeDet p.val q.val| ≤ |planeDet v.val w.val| := by
    have hm := Nat.find_min' hex ⟨v, w, hvw, rfl⟩
    rw [← hmin] at hm
    rw [planeDet_eq_coordinateDet b p q, planeDet_eq_coordinateDet b v w, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right ?_ hdet_pos.le
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (show ((coordinateDet b p q).natAbs : ℝ) ≤ (coordinateDet b v w).natAbs by
        exact_mod_cast hm)
  -- Subtract the integer parts of the coordinates in the minimizing pair.
  have generates (x : L) : ∃ m n : ℤ, x = m • p + n • q := by
    let a := planeDet x.val q.val / planeDet p.val q.val
    let c := planeDet p.val x.val / planeDet p.val q.val
    let r := x - (⌊a⌋ • p + ⌊c⌋ • q)
    let s := a - (⌊a⌋ : ℝ)
    let t := c - (⌊c⌋ : ℝ)
    have hr : r.val = s • p.val + t • q.val := by
      have hx : a • p.val + c • q.val = x.val := plane_repr hd.ne x.val
      change x.val - (⌊a⌋ • p.val + ⌊c⌋ • q.val) = _
      rw [← hx, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
      simp only [s, t, sub_smul]
      abel
    have hs : 0 ≤ s := Int.fract_nonneg a
    have ht : 0 ≤ t := Int.fract_nonneg c
    have hs' : s < 1 := Int.fract_lt_one a
    have ht' : t < 1 := Int.fract_lt_one c
    suffices hzero : r = 0 from ⟨_, _, sub_eq_zero.mp hzero⟩
    by_contra hzero
    have hrs : r.val.2 ≠ 0 := fun h => hzero (hinj (by simpa using h))
    have hr₁ : 0 < r.val.1 := by
      have hst : s ≠ 0 ∨ t ≠ 0 := by
        by_contra! hst
        exact hzero (Subtype.ext (by simpa [hst.1, hst.2] using hr))
      rw [hr]
      change 0 < s * p.val.1 + t * q.val.1
      rcases hst with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs h.symm) hp₁)
          (mul_nonneg ht hq₁.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hp₁.le)
          (mul_pos (lt_of_le_of_ne ht h.symm) hq₁)
    rcases lt_or_gt_of_ne hrs with hneg | hpos
    · have hm := min_det p r ⟨hp₁, hr₁, hp₂, hneg⟩
      have hd' : planeDet p.val r.val = t * planeDet p.val q.val := by
        simp only [hr, planeDet, Prod.fst_add, Prod.snd_add, real_smul_fst, real_smul_snd]
        ring
      rw [hd', abs_mul, abs_of_nonneg ht] at hm
      exact (not_lt_of_ge hm) (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right ht' (abs_pos.mpr hd.ne))
    · have hm := min_det r q ⟨hr₁, hq₁, hpos, hq₂⟩
      have hd' : planeDet r.val q.val = s * planeDet p.val q.val := by
        simp only [hr, planeDet, Prod.fst_add, Prod.snd_add, real_smul_fst, real_smul_snd]
        ring
      rw [hd', abs_mul, abs_of_nonneg hs] at hm
      exact (not_lt_of_ge hm) (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hs' (abs_pos.mpr hd.ne))
  let v : Fin 2 → L := ![p, q]
  have hliReal : LinearIndependent ℝ (L.subtype ∘ v) := by
    rw [linearIndependent_fin2]
    change q.val ≠ 0 ∧ ∀ m : ℝ, m • q.val ≠ p.val
    refine ⟨fun h => hq₂.ne (congrArg Prod.snd h), fun m h => hd.ne ?_⟩
    rw [← h]
    simp only [planeDet, real_smul_fst, real_smul_snd]
    ring
  have hli : LinearIndependent ℤ v := (hliReal.restrict_scalars' ℤ).of_comp L.subtype
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨m, n, rfl⟩ := generates x
    refine Submodule.add_mem _ (Submodule.smul_mem _ m ?_) (Submodule.smul_mem _ n ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  exact ⟨Basis.mk hli hsp, by simpa only [Basis.coe_mk] using
    (show brackets (v 0) (v 1) from ⟨hp₁, hq₁, hp₂, hq₂⟩)⟩

end YeChenExp
