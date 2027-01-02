import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Effros
import Mathlib.Tactic.Linarith

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_10a
namespace PC2D1.FND06.C05_01
open TopologicalSpace Set Metric Filter Topology
universe u v
variable {Y : Type u} {X : Type v} [MeasurableSpace X]

variable [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace Y]

private def Small (s : Set Y) (r : ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, dist a b < r

private theorem selectOpen (F : X → Closeds Y) (hF : Measurable F)
    (U : ℕ → Set Y) (ho : ∀ i, IsOpen (U i))
    (hb : ∀ y : Y, ∀ s ∈ 𝓝 y, ∃ i, y ∈ U i ∧ U i ⊆ s)
    (start : X → ℕ) (hs : Measurable start) (hh : ∀ x, F x ∈ Effros.hit (U (start x))) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, g x ∈ F x ∧ g x ∈ U (start x) := by
  classical
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S := {i : X → ℕ // Measurable i ∧ ∀ x, F x ∈ Effros.hit (U (i x))}
  have step (n : ℕ) (i : S) : ∃ j : S, ∀ x,
      closure (U (j.val x)) ⊆ U (i.val x) ∧ Small (closure (U (j.val x))) (r n) := by
    let P := fun x k => F x ∈ Effros.hit (U k) ∧
      (closure (U k) ⊆ U (i.val x) ∧ Small (closure (U k)) (r n))
    have ex (x) : ∃ k, P x k := by
      obtain ⟨y, hy, hyi⟩ := i.property.2 x
      obtain ⟨t, ht', hc, hsub⟩ := exists_mem_nhds_isClosed_subset ((ho _).mem_nhds hyi)
      obtain ⟨k, hyk, hk⟩ := hb y _ (inter_mem ht' (ball_mem_nhds y (half_pos (half_pos (hr n)))))
      refine ⟨k, ⟨y, hy, hyk⟩, (closure_minimal (hk.trans inter_subset_left) hc).trans hsub, ?_⟩
      have H := (closure_mono (hk.trans inter_subset_right)).trans closure_ball_subset_closedBall
      intro a ha b hb'
      have ha' := mem_closedBall.mp (H ha)
      have hb'' := mem_closedBall.mp (H hb')
      rw [dist_comm] at hb''
      exact (dist_triangle a y b).trans_lt (by linarith [hr n])
    have hm (k) : MeasurableSet {x | P x k} := by
      exact (hF (Effros.measurable_hit (ho k))).inter
        (i.property.1 (show MeasurableSet {l | closure (U k) ⊆ U l ∧
          Small (closure (U k)) (r n)} from (Set.to_countable _).measurableSet))
    exact ⟨⟨_, measurable_find ex hm, fun x => (Nat.find_spec (ex x)).1⟩,
      fun x => (Nat.find_spec (ex x)).2⟩
  choose nextIndex hn using step
  let I : ℕ → S := Nat.rec ⟨start, hs, hh⟩ nextIndex
  let V := fun n x => U ((I n).val x)
  have H (n x) : closure (V (n+1) x) ⊆ V n x ∧ Small (closure (V (n+1) x)) (r n) :=
    hn n (I n) x
  have lim (x) : ∃ y ∈ F x, ∀ n, y ∈ closure (V n x) := by
    have hits (n) : ∃ z ∈ F x, z ∈ V n x := (I n).property.2 x
    choose z hz hzv using hits
    have anti : Antitone (fun n => V n x) :=
      antitone_nat_of_succ_le fun n => subset_closure.trans (H n x).1
    have hz' (n m) (h : n ≤ m) : z m ∈ closure (V n x) :=
      subset_closure (anti h (hzv m))
    have hc : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨n, hn'⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      exact ⟨n+1, fun m hm k hk => ((H n x).2 _ (hz' _ m hm) _ (hz' _ k hk)).trans hn'⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, (F x).isClosed.mem_of_tendsto hy (Eventually.of_forall hz),
      fun n => isClosed_closure.mem_of_tendsto hy
        ((eventually_ge_atTop n).mono (hz' n))⟩
  choose g hg hgv using lim
  refine ⟨g, measurable_of_isOpen fun s hso => ?_, fun x => ⟨hg x, (H 0 x).1 (hgv x 1)⟩⟩
  have eq : g ⁻¹' s = ⋃ n, {x | closure (V n x) ⊆ s} := by
    ext x
    rw [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ε, he, hsub⟩ := Metric.isOpen_iff.mp hso _ hx
      obtain ⟨n, hn'⟩ := (ht.eventually (gt_mem_nhds he)).exists
      exact ⟨n+1, fun y hy => hsub (mem_ball.mpr
        (((H n x).2 y hy _ (hgv x (n+1))).trans hn'))⟩
    · rintro ⟨n, hn'⟩
      exact hn' (hgv x n)
  rw [eq]
  exact MeasurableSet.iUnion fun n => (I n).property.1
    (show MeasurableSet {k | closure (U k) ⊆ s} from (Set.to_countable _).measurableSet)

theorem choosing_conditional (closed_sets : C02_10a.Expected.closed_sets.{u}) :
    Expected.choosing.{u,v} := by
  classical
  intro Y t p ne
  refine ⟨(closed_sets Y).1, ?_⟩
  intro m b X mX F hF hne
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨U, hu⟩ := ((countable_countableBasis Y).insert (univ : Set Y)).exists_eq_range
    (insert_nonempty _ _)
  have ho (i) : IsOpen (U i) := by
    have hi : U i ∈ insert univ (countableBasis Y) := hu.symm ▸ mem_range_self i
    rcases hi with h | h
    · rw [h]
      exact isOpen_univ
    · exact isOpen_of_mem_countableBasis h
  have hb (y : Y) (s : Set Y) (hs : s ∈ 𝓝 y) : ∃ i, y ∈ U i ∧ U i ⊆ s := by
    obtain ⟨w, hw, hy, hsub⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hs
    have hw' : w ∈ range U := hu ▸ mem_insert_of_mem _ hw
    obtain ⟨i, rfl⟩ := hw'
    exact ⟨i, hy, hsub⟩
  have hall : univ ∈ range U := hu ▸ mem_insert _ _
  obtain ⟨k, hk⟩ := hall
  have sel (i : ℕ) : ∃ g : X → Y, Measurable g ∧ ∀ x, g x ∈ F x ∧
      (F x ∈ Effros.hit (U i) → g x ∈ U i) := by
    let start := fun x => if F x ∈ Effros.hit (U i) then i else k
    have hm : Measurable start :=
      Measurable.ite (hF (Effros.measurable_hit (ho i))) measurable_const measurable_const
    have hh (x) : F x ∈ Effros.hit (U (start x)) := by
      unfold start
      split
      · assumption
      · rw [hk]
        obtain ⟨y, hy⟩ := hne x
        exact ⟨y, hy, mem_univ _⟩
    obtain ⟨g, hg, hg'⟩ := selectOpen F hF U ho hb start hm hh
    refine ⟨g, hg, fun x => ⟨(hg' x).1, fun h => ?_⟩⟩
    simpa only [start, ite_eq_left h] using (hg' x).2
  choose f hf hf' using sel
  refine ⟨f, hf, fun n x => (hf' n x).1, fun x => Subset.antisymm
    (closure_minimal (range_subset_iff.mpr fun n => (hf' n x).1) (F x).isClosed) ?_⟩
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨i, hi, hsub⟩ := hb y _ (ball_mem_nhds y he)
  exact ⟨f i x, mem_range_self i, (dist_comm _ _).trans_lt
    (mem_ball.mp (hsub ((hf' i x).2 ⟨y, hy, hi⟩)))⟩

end PC2D1.FND06.C05_01

universe v8_closure_8dd61df26ee148de_u0 v8_closure_8dd61df26ee148de_u1
theorem _root_.«PC2D1».«FND06».«C05_01».«choosing» : _root_.«PC2D1».«FND06».«C05_01».«Expected».«choosing».{v8_closure_8dd61df26ee148de_u0, v8_closure_8dd61df26ee148de_u1} :=
  @_root_.«PC2D1».«FND06».«C05_01».«choosing_conditional».{v8_closure_8dd61df26ee148de_u0, v8_closure_8dd61df26ee148de_u1} (@_root_.«PC2D1».«FND06».«C02_10a».«closed_sets».{v8_closure_8dd61df26ee148de_u0})
