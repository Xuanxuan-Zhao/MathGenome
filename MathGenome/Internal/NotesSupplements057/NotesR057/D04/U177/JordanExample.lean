import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U177.JordanExample
import MathGenome.Internal.MultivariableAnalysis.D04.C06.JordanRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set Specs.D04.C06.DarbouxIntegral.Model
namespace NotesR057.D04.U177.JordanExample

private lemma pos (n : ℕ) : 0 < a n := by unfold a; positivity

private lemma step (n : ℕ) : 4 * a (n+1) = a n := by
  unfold a
  rw [pow_succ _ (n+1)]
  ring

private lemma bound (n : ℕ) : 4 * a n ≤ 1 := by
  have h : a n ≤ (1/4 : ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 n)
  norm_num at h
  linarith

private lemma sep {n m : ℕ} (h : n < m) : 4 * a m ≤ a n := by
  rw [← step n]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.succ_le_succ h)) (by norm_num)

private lemma small {x : ℝ} (hx : 0 < x) : ∃ n, a n < x := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx (show (1/4 : ℝ) < 1 by norm_num)
  exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ n)) hn⟩

private lemma sub : S ⊆ Icc (0 : ℝ) (1/2) := by
  intro x hx
  obtain ⟨n,hl,hu⟩ := mem_iUnion.mp hx
  exact ⟨(pos n).le.trans hl, by linarith [bound n]⟩

private lemma unitSub : S ⊆ Icc (0 : ℝ) 1 :=
  sub.trans (Icc_subset_Icc_right (by norm_num))

private lemma left (n : ℕ) : a n ∈ S :=
  mem_iUnion.mpr ⟨n, le_rfl, by linarith [pos n]⟩

private lemma gap (n : ℕ) : Ioo (2 * a n) (4 * a n) ⊆ T := by
  rintro x ⟨hl,hu⟩
  refine ⟨⟨by linarith [pos n], hu.le.trans (bound n)⟩, ?_⟩
  intro hx
  obtain ⟨m,hm,hm'⟩ := mem_iUnion.mp hx
  rcases lt_trichotomy n m with h|rfl|h
  · linarith [sep h, pos m]
  · linarith
  · linarith [sep h]

private lemma gapClosed (n : ℕ) : Icc (2 * a n) (4 * a n) ⊆ closure T := by
  rw [← closure_Ioo (by linarith [pos n] : 2 * a n ≠ 4 * a n)]
  exact closure_mono (gap n)

private lemma common : endpoints ⊆ closure S ∩ closure T := by
  rintro x (rfl | (⟨n,rfl⟩ | ⟨n,rfl⟩))
  · constructor
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := small hε
      exact ⟨a n, left n, by simpa [Real.dist_eq, abs_of_pos (pos n)] using hn⟩
    · apply subset_closure
      refine ⟨⟨le_rfl, zero_le_one⟩, fun h => ?_⟩
      obtain ⟨n,hn,_⟩ := mem_iUnion.mp h
      exact (pos n).not_ge hn
  · exact ⟨subset_closure (left n), gapClosed (n+1)
      ⟨by linarith [step n, pos (n+1)], (step n).ge⟩⟩
  · exact ⟨subset_closure (mem_iUnion.mpr ⟨n, by linarith [pos n], le_rfl⟩),
      gapClosed n ⟨le_rfl, by linarith [pos n]⟩⟩

private lemma front : frontier S = endpoints := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hc,hi⟩
    have hx := closure_minimal sub isClosed_Icc hc
    rcases hx.1.eq_or_lt with he|hp
    · exact Or.inl he.symm
    let n := Nat.find (small hp)
    have hl : a n < x := Nat.find_spec (small hp)
    have hu : x < 4 * a n ∨ x = 4 * a n := by
      cases hn : n with
      | zero => left; norm_num [a]; linarith [hx.2]
      | succ k =>
        rw [step]
        exact (le_of_not_gt (Nat.find_min (small hp) (show k < n by omega))).lt_or_eq
    rcases lt_trichotomy x (2 * a n) with h|h|h
    · exact (hi (interior_maximal (Ioo_subset_Icc_self.trans (subset_iUnion (fun i => Icc (a i) (2 * a i)) n))
        isOpen_Ioo ⟨hl,h⟩)).elim
    · exact Or.inr (Or.inr ⟨n,h.symm⟩)
    · rcases hu with hu|hu
      · obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hc _ isOpen_Ioo ⟨h,hu⟩
        exact ((gap n hy).2 hy').elim
      · cases hn : n with
        | zero => rw [hn] at hu; norm_num [a] at hu; linarith [hx.2]
        | succ k => rw [hn, step] at hu; exact Or.inr (Or.inl ⟨k,hu.symm⟩)
  · rw [frontier_eq_closure_inter_closure]
    exact common.trans (inter_subset_inter_right _ (closure_mono (show T ⊆ Sᶜ from fun _ h => h.2)))

private lemma zeroEnd : (0 : ℝ) ∈ endpoints := Or.inl rfl

private lemma frontT : frontier T = insert 1 endpoints := by
  apply Subset.antisymm
  · change frontier (Icc (0 : ℝ) 1 ∩ Sᶜ) ⊆ _
    apply (frontier_inter_subset _ _).trans
    rw [frontier_compl, front, frontier_Icc zero_le_one]
    rintro x (⟨h, _⟩ | ⟨_, hx⟩)
    · rcases h with rfl | h
      · exact Or.inr zeroEnd
      · exact Or.inl h
    · exact Or.inr hx
  · rw [frontier_eq_closure_inter_closure]
    rintro x (rfl | hx)
    · constructor
      · apply subset_closure
        exact ⟨⟨zero_le_one,le_rfl⟩, fun h => by linarith [(sub h).2]⟩
      · apply closure_mono (show Ioi (1 : ℝ) ⊆ Tᶜ from
          fun y hy h => (not_lt_of_ge h.1.2) hy)
        rw [closure_Ioi]
        exact mem_Ici.mpr le_rfl
    · exact ⟨(common hx).2, closure_mono (show S ⊆ Tᶜ from
        fun _ h ht => ht.2 h) (common hx).1⟩

private lemma rel : boundary S = endpoints := by
  apply Subset.antisymm
  · rw [← front, frontier_eq_closure_inter_closure]
    exact fun _ h => ⟨h.1.2, closure_mono (show T ⊆ Sᶜ from fun _ t => t.2) h.2⟩
  · exact fun _ h => ⟨⟨closure_minimal unitSub isClosed_Icc (common h).1,
      (common h).1⟩, (common h).2⟩

private lemma separated (U : Set ℝ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ U)
    (hs : ∀ n m, n < m → ∃ x ∈ Icc (f m) (f n), x ∉ U) : ¬ finiteIntervals U := by
  rintro ⟨k,I,hI,hU⟩
  have hc : ∀ n, ∃ i, f n ∈ I i := fun n => mem_iUnion.mp (hU ▸ hf n)
  choose g hg using hc
  apply not_injective_infinite_finite g
  have aux : ∀ n m, n < m → g n ≠ g m := by
    intro n m h e
    obtain ⟨x,hx,hx'⟩ := hs n m h
    apply hx'
    rw [hU]
    exact mem_iUnion.mpr ⟨g m, (hI _).out (hg m) (e ▸ hg n) hx⟩
  intro n m e
  exact le_antisymm (le_of_not_gt (fun h => aux _ _ h e.symm))
    (le_of_not_gt (fun h => aux _ _ h e))

private lemma middle (n : ℕ) : 3 * a n ∈ T :=
  gap n ⟨by linarith [pos n], by linarith [pos n]⟩

private def line : ℝ ≃ₜ E 1 where
  toFun := scalarPoint
  invFun := fun x => x 0
  left_inv := fun _ => rfl
  right_inv := fun x => PiLp.ext (fun i => by
    rw [Subsingleton.elim i 0]
    rfl)
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi (fun _ => continuous_id))
  continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

private lemma jordan {U : Set ℝ} (hu : U ⊆ Icc 0 1) (hc : (frontier U).Countable) :
    D04.NullCovers.ContentZero (frontier (line '' U)) ∧ D04.JordanRegions.Jordan (line '' U) := by
  have hb := (isCompact_Icc.image line.continuous).isBounded.subset (image_mono hu)
  have hz := D04.NullCovers.compact_null_contentZero _ (D04.JordanRegions.frontier_compact hb)
    (D04.NullCovers.countable_null (by decide) (by rw [← line.image_frontier]; exact hc.image _))
  exact ⟨hz, (D04.JordanRegions.jordan_iff_boundary (by decide) _ hb).mpr hz⟩

theorem jordanExample : statement := by
  have hc : endpoints.Countable :=
    ((countable_range a).union (countable_range _)).insert _
  obtain ⟨zs,js⟩ := jordan unitSub (by rw [front]; exact hc)
  obtain ⟨zt,jt⟩ := jordan (show T ⊆ Icc 0 1 from sdiff_subset)
    (by rw [frontT]; exact hc.insert _)
  refine ⟨disjoint_left.mpr (fun _ h t => t.2 h), ?_, rel, ?_, front, frontT,
    ?_, zs, zt, js, jt, separated S a left ?_, separated T (fun n => 3 * a n) middle ?_⟩
  · unfold T
    exact union_sdiff_cancel unitSub
  · have h : Icc (0 : ℝ) 1 \ T = S := by
      unfold T
      exact sdiff_sdiff_cancel_left unitSub
    rw [boundary, h, ← rel, boundary]
    change _ = Icc (0 : ℝ) 1 ∩ closure S ∩ closure T
    rw [inter_right_comm]
  · change D04.NullCovers.ContentZero (line '' endpoints)
    rw [← front, line.image_frontier]
    exact zs
  · intro n m h
    exact ⟨3 * a m, ⟨by linarith [pos m], by linarith [sep h, pos m]⟩, (middle m).2⟩
  · intro n m h
    exact ⟨a n, ⟨by linarith [sep h, pos m], by linarith [pos n]⟩, fun ht => ht.2 (left n)⟩

end NotesR057.D04.U177.JordanExample
