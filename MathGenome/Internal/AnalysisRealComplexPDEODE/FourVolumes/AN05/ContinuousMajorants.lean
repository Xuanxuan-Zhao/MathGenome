import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ContinuousMajorants
import Mathlib.Tactic.Linarith

open Filter Topology
namespace FourVolumes.AN05

private noncomputable def floorAt (a : WithBot ℝ) (r : ℝ) : ℝ :=
  max (a.unbotD r) r

private lemma lift_floorAt (a : WithBot ℝ) (r : ℝ) :
    (floorAt a r : WithBot ℝ) = max a (r : WithBot ℝ) := by
  cases a <;> simp [floorAt]

theorem continuousMajorants : Specs.continuousMajorants := by
  intro X _ _ _ b hb
  obtain ⟨A, hA⟩ := (hb.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  let M := floorAt A 0
  let t (j : ℕ) (y : X) := floorAt (b y) (-(j : ℝ))
  let p (j : ℕ) (x y : X) := t j y - (j : ℝ) * dist x y
  let g (j : ℕ) (x : X) := ⨆ y, p j x y
  have ht (j : ℕ) (y : X) : t j y ≤ M := by
    apply WithBot.coe_le_coe.mp
    simp only [t, M, lift_floorAt]
    exact max_le_max (hA (Set.mem_image_of_mem b (Set.mem_univ y)))
      (WithBot.coe_le_coe.mpr (neg_nonpos.mpr (Nat.cast_nonneg j)))
  have hp (j : ℕ) (x y : X) : p j x y ≤ t j y :=
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)
  have lower (j : ℕ) (x y : X) : p j x y ≤ g j x := by
    apply le_ciSup (f := p j x) _ y
    exact ⟨M, by rintro _ ⟨z, rfl⟩; exact (hp j x z).trans (ht j z)⟩
  have major (j : ℕ) (x : X) : b x ≤ (g j x : WithBot ℝ) := by
    have h : t j x ≤ g j x := by simpa [p] using lower j x x
    apply le_trans _ (WithBot.coe_le_coe.mpr h)
    simp only [t, lift_floorAt]
    exact le_max_left _ _
  have lip (j : ℕ) : LipschitzWith (j : NNReal) (g j) := by
    have bound (x z : X) : g j x ≤ g j z + (j : ℝ) * dist x z := by
      refine ciSup_le fun y => ?_
      have h := mul_le_mul_of_nonneg_left (dist_triangle z x y) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      rw [dist_comm z x, mul_add] at h
      have l := lower j z y
      unfold p at l ⊢
      linarith only [l, h]
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    rw [Real.dist_eq, NNReal.coe_natCast, abs_le]
    have rev := bound z x
    rw [dist_comm z x] at rev
    constructor <;> linarith only [bound x z, rev]
  refine ⟨g, fun _ _ => rfl, lip, fun j => (lip j).continuous, major, ?_, ?_⟩
  · intro i j hij x
    have h : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    refine ciSup_le fun y => le_trans ?_ (lower i x y)
    refine sub_le_sub ?_ (mul_le_mul_of_nonneg_right h dist_nonneg)
    apply WithBot.coe_le_coe.mp
    simp only [t, lift_floorAt]
    exact max_le_max le_rfl (WithBot.coe_le_coe.mpr (neg_le_neg h))
  · intro x
    apply tendsto_order.mpr
    refine ⟨fun _ ha => Eventually.of_forall fun j => ha.trans_le (major j x), ?_⟩
    intro a ha
    obtain ⟨c, hc, hca⟩ := exists_between ha
    cases c with
    | bot => exact (not_lt_bot hc).elim
    | coe c =>
      obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp (hb x _ hc)
      obtain ⟨N, hN⟩ := exists_nat_gt (max (-c) ((M - c) / δ))
      filter_upwards [eventually_ge_atTop N] with j hj
      have h := hN.le.trans (Nat.cast_le.mpr hj : (N : ℝ) ≤ j)
      obtain ⟨hfloor, hfar⟩ := max_le_iff.mp h
      refine lt_of_le_of_lt (WithBot.coe_le_coe.mpr ?_) hca
      refine ciSup_le fun y => ?_
      by_cases hy : dist y x < δ
      · apply (hp j x y).trans
        apply WithBot.coe_le_coe.mp
        simp only [t, lift_floorAt]
        exact max_le (near hy).le (WithBot.coe_le_coe.mpr (by linarith only [hfloor]))
      · have far := (div_le_iff₀ hδ).mp hfar
        have hd := mul_le_mul_of_nonneg_left (le_of_not_gt hy) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        unfold p
        rw [dist_comm x y]
        linarith only [ht j y, far, hd]

end FourVolumes.AN05
