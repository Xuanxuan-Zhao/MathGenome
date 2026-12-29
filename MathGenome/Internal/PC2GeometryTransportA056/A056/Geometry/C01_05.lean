import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHulls
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.FiniteConesFarkas

universe u
namespace A056.Geometry

private lemma oriented_relation {V : Type u} [AddCommGroup V] [Module ℝ V]
    {t : Finset V} (h : ¬ LinearIndepOn ℝ id (↑t : Set V)) :
    ∃ b : V → ℝ, (∑ y ∈ t, b y • y) = 0 ∧ ∃ i ∈ t, 0 < b i := by
  obtain ⟨b, hb, i, hi, hn⟩ := not_linearIndepOn_finset_iff.mp h
  simp only [id_eq] at hb
  rcases hn.lt_or_gt with hn | hn
  · exact ⟨fun y => -b y, by simp only [neg_smul, Finset.sum_neg_distrib, hb, neg_zero],
      i, hi, neg_pos.mpr hn⟩
  exact ⟨b, hb, i, hi, hn⟩

theorem conicHull_independent : C01_05Spec.conicHull_independent.{u} := by
  classical
  intro V _ _ _ S x hx _hne
  let P : ℕ → Prop := fun n => ∃ (t : Finset V) (w : V → ℝ), t.card = n ∧
    (↑t : Set V) ⊆ S ∧ (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y • y) = x
  have hex : ∃ n, P n := by
    obtain ⟨t, w, ht, hw, hs⟩ := (conicHull_description S x).mp hx
    exact ⟨t.card, t, w, rfl, ht, hw, hs⟩
  obtain ⟨t, w, hc, ht, hw, hs⟩ := Nat.find_spec hex
  have hind : LinearIndepOn ℝ id (↑t : Set V) := by
    by_contra h
    obtain ⟨b, hb, i, hi, hbi⟩ := oriented_relation h
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (t.filter fun y => 0 < b y)
      (fun y => w y / b y) ⟨i, Finset.mem_filter.mpr ⟨hi, hbi⟩⟩
    obtain ⟨hjt, hbj⟩ := Finset.mem_filter.mp hj
    let r := w j / b j
    have hr : 0 ≤ r := div_nonneg (hw j hjt) hbj.le
    let v := fun y => w y - r * b y
    have hv : ∀ y ∈ t, 0 ≤ v y := by
      intro y hy
      apply sub_nonneg.mpr
      rcases lt_or_ge 0 (b y) with hp | hn
      · exact (le_div_iff₀ hp).mp (hmin y (Finset.mem_filter.mpr ⟨hy, hp⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hr hn).trans (hw y hy)
    have hj0 : v j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hbj.ne').symm
    have hsum : (∑ y ∈ t, v y • y) = x := by
      simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hb,
        smul_zero, sub_zero, hs]
    have he : (∑ y ∈ t.erase j, v y • y) = x := by
      rw [← t.sum_erase_add (fun y => v y • y) hjt, hj0, zero_smul, add_zero] at hsum
      exact hsum
    have hsmall : P (t.erase j).card :=
      ⟨t.erase j, v, rfl, fun _ hy => ht (Finset.mem_of_mem_erase hy),
        fun y hy => hv y (Finset.mem_of_mem_erase hy), he⟩
    exact (Finset.card_erase_lt_of_mem hjt).not_ge (hc ▸ Nat.find_min' hex hsmall)
  refine ⟨t, w, ht, hw, hs, hind, ?_⟩
  rw [← finrank_span_finset_eq_card hind]
  exact Submodule.finrank_mono (Submodule.span_mono ht)

theorem isClosed_conicHull : C01_05Spec.isClosed_conicHull.{u} := by
  intro V _ _ _ S hS
  letI := hS.fintype
  have h := VariationalNotes.ConvexGeometry.finite_conicHull_isClosed (Subtype.val : S → V)
  have hr : Set.range (Subtype.val : S → V) = S := by ext; simp
  rw [hr] at h
  exact h

end A056.Geometry
