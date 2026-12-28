import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.GammaBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GammaSelection
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.Nat.Find
open Filter Metric
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
universe u
variable {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X)

private theorem blocks {P : ℕ → ℕ → Prop} (h : ∀ k n, ∃ j ≥ n, P k j) :
    ∃ N d : ℕ → ℕ, StrictMono N ∧ Tendsto d atTop atTop ∧
      (∀ k, P k (N k)) ∧ (∀ k, d (N k) = k) ∧ ∀ᶠ j in atTop, N (d j) ≤ j := by
  classical
  choose f hf hp using h
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun k j => f (k+1) (j+1))
  have hm : StrictMono N := strictMono_nat_of_lt_succ fun k => hf (k+1) (N k + 1)
  let Q : ℕ → ℕ → Prop := fun j k => N k ≤ j
  let dec (j : ℕ) : DecidablePred (Q j) := fun k => Nat.decLe (N k) j
  let d := fun (j : ℕ) => @Nat.findGreatest (Q j) (dec j) j
  have hd (k j : ℕ) (hkj : N k ≤ j) : k ≤ d j :=
    @Nat.le_findGreatest k (Q j) (dec j) j ((hm.id_le k).trans hkj) hkj
  have hn (k j : ℕ) (hkj : N k ≤ j) : N (d j) ≤ j :=
    @Nat.findGreatest_spec k (Q j) (dec j) j ((hm.id_le k).trans hkj) hkj
  refine ⟨N, d, hm, tendsto_atTop.2 (fun k => ?_), ?_, fun k => ?_, ?_⟩
  · exact (eventually_ge_atTop (N k)).mono (hd k)
  · rintro (_ | k)
    · exact hp 0 0
    · exact hp (k+1) (N k + 1)
  · exact le_antisymm (hm.le_iff_le.mp (hn k _ le_rfl)) (hd k _ le_rfl)
  · exact (eventually_ge_atTop (N 0)).mono (hn 0)

private theorem selectInBalls {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (ht : Tendsto r atTop (𝓝 0)) (b : ℕ → ℝ≥0∞)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      ∀ j, gammaBallInf F x (r (d j)) j < b (d j) → F j (s j) < b (d j) := by
  have aux (j : ℕ) : ∃ y ∈ ball x (r (d j)),
      gammaBallInf F x (r (d j)) j < b (d j) → F j y < b (d j) := by
    by_cases h : gammaBallInf F x (r (d j)) j < b (d j)
    · obtain ⟨y, hy⟩ := iInf_lt_iff.mp h
      obtain ⟨hm, hv⟩ := iInf_lt_iff.mp hy
      exact ⟨y, hm, fun _ => hv⟩
    · exact ⟨x, mem_ball_self (hr _), fun hh => (h hh).elim⟩
  choose s hs hv using aux
  refine ⟨s, Metric.tendsto_nhds.mpr ?_, hv⟩
  intro ε hε
  filter_upwards [(ht.comp hd).eventually (gt_mem_nhds hε)] with j hj
  exact (mem_ball.mp (hs j)).trans hj

theorem gammaLower_attained :
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      liminf (fun j => F j (s j)) atTop = gammaLower F x := by
  rcases eq_or_lt_of_le (show gammaLower F x ≤ ⊤ from le_top) with h | h
  · refine ⟨fun _ => x, tendsto_const_nhds, le_antisymm ?_
      (gammaLower_le_liminf F tendsto_const_nhds)⟩
    rw [h]
    exact le_top
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨b, _, hb, hu⟩ := exists_seq_strictAnti_tendsto' h
  have low (k : ℕ) : liminf (gammaBallInf F x (r k)) atTop < b k :=
    lt_of_le_of_lt (le_iSup₂_of_le (r k) (hr k) le_rfl : _ ≤ gammaLower F x) (hb k).1
  obtain ⟨N, d, hm, hd, hp, he, _⟩ := blocks
    (P := fun k j => gammaBallInf F x (r k) j < b k)
    (fun k => frequently_atTop.mp (frequently_lt_of_liminf_lt (h := low k)))
  obtain ⟨s, hs, hv⟩ := selectInBalls F x hr ht b hd
  refine ⟨s, hs, le_antisymm ?_ (gammaLower_le_liminf F hs)⟩
  refine hm.tendsto_atTop.liminf_le_liminf_comp.trans
    ((liminf_le_liminf ?_).trans hu.liminf_eq.le)
  apply Eventually.of_forall
  intro k
  have hk := hv (N k)
  rw [he k] at hk
  exact (hk (hp k)).le

theorem gammaUpper_attained :
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      limsup (fun j => F j (s j)) atTop = gammaUpper F x := by
  rcases eq_or_lt_of_le (show gammaUpper F x ≤ ⊤ from le_top) with h | h
  · refine ⟨fun _ => x, tendsto_const_nhds, le_antisymm ?_
      (gammaUpper_le_limsup F tendsto_const_nhds)⟩
    rw [h]
    exact le_top
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨b, _, hb, hu⟩ := exists_seq_strictAnti_tendsto' h
  have high (k : ℕ) : limsup (gammaBallInf F x (r k)) atTop < b k :=
    lt_of_le_of_lt (le_iSup₂_of_le (r k) (hr k) le_rfl : _ ≤ gammaUpper F x) (hb k).1
  obtain ⟨N, d, _, hd, hp, _, hn⟩ := blocks
    (P := fun k n => ∀ j ≥ n, gammaBallInf F x (r k) j < b k) (by
      intro k n
      obtain ⟨m, h⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (high k))
      exact ⟨max n m, le_max_left _ _, fun j hj => h j ((le_max_right _ _).trans hj)⟩)
  obtain ⟨s, hs, hv⟩ := selectInBalls F x hr ht b hd
  refine ⟨s, hs, le_antisymm ?_ (gammaUpper_le_limsup F hs)⟩
  refine (limsup_le_limsup ?_).trans (hu.comp hd).limsup_eq.le
  filter_upwards [hn] with j hj
  exact (hv j (hp (d j) j hj)).le

end FourVolumeAnalysis.AN17
