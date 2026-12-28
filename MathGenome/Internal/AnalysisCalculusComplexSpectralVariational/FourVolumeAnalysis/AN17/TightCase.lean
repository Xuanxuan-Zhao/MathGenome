import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ConcentrationFunction
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Metric Topology

namespace FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Tightness on the relabeled sequence when the integer-radius limits tend to full mass. -/
theorem tightCase {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ) (Q : ℕ → ℝ) (hm : 0 < m) (mass : ∀ j, (μ j).real Set.univ = m)
    (hQ : ∀ k : ℕ, 0 < k → Tendsto (fun j => concentration (μ j) (k : ℝ)) atTop (𝓝 (Q k)))
    (hlim : Tendsto Q atTop (𝓝 m)) : tight μ m := by
  have capture (b : ℝ) (hb : b < m) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∃ z : E d, b < (μ j).real (ball z r) := by
    obtain ⟨k, hk, hbk⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hlim.eventually (lt_mem_nhds hb))).exists
    refine ⟨k, Nat.cast_pos.mpr hk, ?_⟩
    filter_upwards [(hQ k hk).eventually (lt_mem_nhds hbk)] with j hj
    have bound : BddAbove (Set.range fun z : E d => (μ j).real (ball z (k : ℝ))) := by
      refine ⟨(μ j).real Set.univ, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact measureReal_mono (Set.subset_univ _)
    exact (lt_ciSup_iff bound).mp hj
  obtain ⟨r, hr, hlarge⟩ := capture (2 * m / 3) (by linarith)
  let y := fun j => Classical.epsilon fun z : E d => 2 * m / 3 < (μ j).real (ball z r)
  refine ⟨y, ?_⟩
  intro ε hε
  obtain ⟨s, hs, hnear⟩ := capture (m - min ε (m / 3))
    (sub_lt_self _ (lt_min hε (by linarith)))
  refine ⟨2 * s + r, by linarith, ?_⟩
  filter_upwards [hlarge, hnear] with j hj hz
  have hy : 2 * m / 3 < (μ j).real (ball (y j) r) := Classical.epsilon_spec hj
  obtain ⟨z, hz⟩ := hz
  have meet : (ball (y j) r ∩ ball z s).Nonempty := by
    by_contra h
    have hd : Disjoint (ball (y j) r) (ball z s) :=
      Set.disjoint_left.mpr fun x hx hx' => h ⟨x, hx, hx'⟩
    have hu : (μ j).real (ball (y j) r ∪ ball z s) ≤ (μ j).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    rw [measureReal_union (μ := μ j) hd isOpen_ball.measurableSet, mass j] at hu
    linarith [min_le_right ε (m / 3)]
  obtain ⟨w, hw, hw'⟩ := meet
  have incl : ball z s ⊆ ball (y j) (2 * s + r) := by
    intro x hx
    rw [mem_ball] at hw hw' hx ⊢
    linarith [dist_triangle x z w, dist_triangle x w (y j), dist_comm z w]
  exact lt_of_lt_of_le (lt_of_le_of_lt (sub_le_sub_left (min_le_left ε (m / 3)) m) hz)
    (measureReal_mono incl)

end FourVolumeAnalysis.AN17
