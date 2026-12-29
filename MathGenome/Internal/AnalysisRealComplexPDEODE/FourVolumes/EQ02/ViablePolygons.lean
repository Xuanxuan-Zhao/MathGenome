import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ViablePolygons
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
open Metric Filter Set
open scoped Topology
namespace FourVolumes.EQ02
noncomputable section
variable {n : ℕ}
private abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {K F : Set (Space n)} {x : Space n} {M T ε a b : ℝ} {v : Space n → Space n}

private theorem uniformStep (hc : IsCompact F) (hne : F.Nonempty)
    (hv : ∀ z ∈ F, v z ∈ nagumoCone K z ∧ ‖v z‖ ≤ M)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ F, ∃ h : ℝ, d ≤ h ∧ h < ε ∧
      ∃ w : Space n, y + h • w ∈ K ∧ ‖w‖ ≤ M + 1 ∧
        ∃ z ∈ F, ‖w - v z‖ < ε ∧ dist y z ≤ ε := by
  classical
  have small (z : F) : ∃ h : ℝ, 0 < h ∧ h < ε ∧
      ∃ q ∈ K, dist (z.val + h • v z) q < ε / 2 * h := by
    obtain ⟨⟨hz, hl⟩, _⟩ := hv z z.property
    have hh := frequently_lt_of_liminf_lt (h := hl.trans_lt
      (show (0 : EReal) < ↑(ε / 2) by exact_mod_cast half_pos he))
    have ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < ε :=
      Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he))
    obtain ⟨h, hh', hp, hs⟩ := (hh.and_eventually ev).exists
    exact ⟨h, hp, hs, (infDist_lt_iff ⟨_, hz⟩).mp
      ((div_lt_iff₀ hp).mp (EReal.coe_lt_coe_iff.mp hh'))⟩
  choose h hp hs q hq hdist using small
  let U (z : F) := ball z.val (ε / 2 * h z)
  obtain ⟨s, cover⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (mul_pos (half_pos he) (hp _))⟩)
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (cover hy₀)
  obtain ⟨i, _, hi⟩ := s.exists_min_image h ⟨j, hj⟩
  refine ⟨h i, hp i, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (cover hy)
  have dy : dist y z.val < ε / 2 * h z := mem_ball.mp hyz
  let w := (h z)⁻¹ • (q z - y)
  have hw : h z • w = q z - y := smul_inv_smul₀ (hp z).ne' _
  have err : ‖w - v z‖ < ε := by
    apply lt_of_mul_lt_mul_left _ (hp z).le
    rw [← Real.norm_of_nonneg (hp z).le, ← norm_smul, smul_sub, hw,
      Real.norm_of_nonneg (hp z).le]
    rw [show q z - y - h z • v z = (q z - (z.val + h z • v z)) + (z.val - y) by abel]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm (q z), dist_comm z.val]
    linarith [hdist z]
  refine ⟨h z, hi z hz, hs z, w, by rw [hw, add_sub_cancel]; exact hq z,
    ?_, z, z.property, err, ?_⟩
  · linarith [norm_le_norm_sub_add w (v z), (hv z z.property).2]
  · nlinarith [mul_lt_mul_of_pos_left ((hs z).trans he') he]

private def Reach (K F : Set (Space n)) (v : Space n → Space n)
    (M ε a T : ℝ) (x : Space n) : Prop :=
  ∃ p : PolygonData (Space n) a T, p.path a = x ∧
    (∀ t ∈ Icc a T, infDist (p.path t) K ≤ (M + 1) * ε) ∧
    ∀ i : Fin p.n, ‖p.velocity i‖ ≤ M + 1 ∧
      ∃ z ∈ F, ‖p.velocity i - v z‖ < ε ∧
        ∀ t ∈ Icc (p.node i.castSucc) (p.node i.succ),
          dist (p.path t) z ≤ (M + 2) * ε

private theorem stop (hx : infDist x K ≤ (M + 1) * ε) :
    Reach K F v M ε T T x := by
  refine ⟨⟨0, fun _ => T, rfl, rfl, Fin.strictMono_iff_lt_succ.mpr (fun i => Fin.elim0 i),
    fun _ => x, Fin.elim0, fun i => Fin.elim0 i⟩, rfl, fun _ _ => hx, ?_⟩
  exact fun i => Fin.elim0 i

private theorem prepend {w z : Space n} (hab : a < b)
    (hs : ‖w‖ ≤ M + 1) (hz : z ∈ F) (herr : ‖w - v z‖ < ε)
    (hnear : ∀ t ∈ Icc a b, infDist (x + (t-a) • w) K ≤ (M + 1) * ε ∧
      dist (x + (t-a) • w) z ≤ (M + 2) * ε)
    (tail : Reach K F v M ε b T (x + (b-a) • w)) :
    Reach K F v M ε a T x := by
  obtain ⟨p, hp, hd, hv⟩ := tail
  let f (t : ℝ) := if t < b then x + (t-a) • w else p.path t
  have left (t : ℝ) (ht : t ≤ b) : f t = x + (t-a) • w := by
    rcases ht.eq_or_lt with rfl | h
    · simpa [f] using hp
    · exact ite_eq_left h
  have right (t : ℝ) (ht : b ≤ t) : f t = p.path t := ite_eq_right (not_lt.mpr ht)
  have start : f a = x := by simp [left a hab.le]
  have low (i : Fin (p.n+1)) : b ≤ p.node i :=
    p.first.ge.trans (p.increasing.monotone (Fin.zero_le i))
  let nodes : Fin (p.n+2) → ℝ := Fin.cons a p.node
  let vel : Fin (p.n+1) → Space n := Fin.cons w p.velocity
  have inc : StrictMono nodes := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [nodes, p.first] using hab
    | succ i =>
      simp only [nodes, ← Fin.succ_castSucc, Fin.cons_succ]
      exact p.increasing Fin.castSucc_lt_succ
  have edge : ∀ i : Fin (p.n+1), ∀ t ∈ Icc (nodes i.castSucc) (nodes i.succ),
      f t = f (nodes i.castSucc) + (t - nodes i.castSucc) • vel i := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [nodes, vel, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, p.first, start]
      exact fun t ht => left t ht.2
    | succ i =>
      simp only [nodes, vel, ← Fin.succ_castSucc, Fin.cons_succ]
      intro t ht
      rw [right t ((low _).trans ht.1), right _ (low _), p.edge i t ht]
  refine ⟨⟨p.n+1, nodes, Fin.cons_zero _ _, ?_, inc, f, vel, edge⟩, start, ?_, ?_⟩
  · change nodes (Fin.last p.n).succ = T
    simp [nodes, p.last]
  · change ∀ t ∈ Icc a T, infDist (f t) K ≤ _
    intro t ht
    rcases le_total t b with h | h
    · rw [left t h]
      exact (hnear t ⟨ht.1,h⟩).1
    · rw [right t h]
      exact hd t ⟨h,ht.2⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [nodes, vel, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, p.first]
      refine ⟨hs, z, hz, herr, fun t ht => ?_⟩
      rw [left t ht.2]
      exact (hnear t ht).2
    | succ i =>
      simp only [nodes, vel, ← Fin.succ_castSucc, Fin.cons_succ]
      obtain ⟨h, u, hu, he, hc⟩ := hv i
      refine ⟨h, u, hu, he, fun t ht => ?_⟩
      rw [right t ((low _).trans ht.1)]
      exact hc t ht

theorem viablePolygons : Specs.viablePolygons := by
  intro n K x ρ M T ε v hK hx hr hv hT htime he he'
  let F := K ∩ closedBall x ρ
  have hF : x ∈ F := ⟨hx, mem_closedBall_self hr.le⟩
  have hc : IsCompact F := (isCompact_closedBall x ρ).inter_left hK
  have hm : 0 ≤ M := (norm_nonneg _).trans (hv x hF).2
  have hm' : 0 < M + 1 := by linarith
  have hbound := (lt_div_iff₀ hm').mp htime
  obtain ⟨d, hd, step⟩ := uniformStep hc ⟨x,hF⟩ hv he he'
  -- Each nonterminal edge consumes at least d units of remaining time.
  have build (k : ℕ) (a : ℝ) (y : Space n) (ha : a < T)
      (hy : y ∈ K) (hxy : dist y x ≤ a * (M + 1))
      (fuel : T - a ≤ k * d) : Reach K F v M ε a T y := by
    induction k generalizing a y with
    | zero => simp only [Nat.cast_zero, zero_mul] at fuel; linarith
    | succ k ih =>
      have hyF : y ∈ F := ⟨hy, mem_closedBall.mpr
        (hxy.trans ((mul_lt_mul_of_pos_right ha hm').trans hbound).le)⟩
      obtain ⟨h, hh, hs, w, hw, speed, z, hz, err, near⟩ := step y hyF
      let b := min (a + h) T
      have hab : a < b := lt_min (by linarith) ha
      have displacement (t : ℝ) (ht : a ≤ t) :
          dist (y + (t-a) • w) y ≤ (t-a) * (M+1) := by
        rw [dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
        exact mul_le_mul_of_nonneg_left speed (sub_nonneg.mpr ht)
      have close (t : ℝ) (ht : t ∈ Icc a b) :
          infDist (y + (t-a) • w) K ≤ (M+1)*ε ∧
          dist (y + (t-a) • w) z ≤ (M+2)*ε := by
        have ht' : t ≤ a + h := ht.2.trans (min_le_left _ _)
        have D := (displacement t ht.1).trans
          (mul_le_mul_of_nonneg_right (show t-a ≤ ε by linarith) hm'.le)
        rw [mul_comm ε] at D
        refine ⟨(infDist_le_dist_of_mem hy).trans D, ?_⟩
        exact (dist_triangle _ y _).trans ((add_le_add D near).trans (by linarith))
      apply prepend hab speed hz err close
      rcases lt_or_ge (a+h) T with hl | hl
      · have hb : b = a+h := min_eq_left hl.le
        apply ih b _ (hb ▸ hl)
        · simpa [hb] using hw
        · apply (dist_triangle _ y _).trans
          linarith [displacement b hab.le]
        · rw [Nat.cast_succ] at fuel
          rw [hb]
          linarith
      · have hb : b = T := min_eq_right hl
        have hc' := (close b ⟨hab.le, le_rfl⟩).1
        rw [hb] at hc' ⊢
        exact stop hc'
  obtain ⟨k, hk⟩ := exists_nat_gt (T / d)
  exact build k 0 x hT hx (by simp) (by simpa using ((div_lt_iff₀ hd).mp hk).le)

end
end FourVolumes.EQ02
