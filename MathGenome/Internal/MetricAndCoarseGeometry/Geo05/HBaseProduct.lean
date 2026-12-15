import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import Mathlib.Tactic.Linarith

/-! The fixed-basepoint and four-point inequalities of D01.01. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

section
variable (o : X)

local notation "m" => Metric.gromovProduct o

private theorem min_cross_products_le {κ : ℝ} (h : ProductInequality o κ) (a b c d : X) :
    min (m a c + m b d) (m a d + m b c) ≤ m a b + m c d + 2 * κ := by
  have comm (x y : X) : m x y = m y x := Metric.gromovProduct_comm o x y
  have step (x y z : X) : m x y ≤ m x z + κ ∨ m y z ≤ m x z + κ :=
    min_le_iff.mp (by linarith only [h.2 x y z])
  -- First arrange that the first pair has smaller product and one cross edge is small.
  have aligned (a b c d : X) (habcd : m a b ≤ m c d) (hac : m a c ≤ m a b + κ) :
      min (m a c + m b d) (m a d + m b c) ≤ m a b + m c d + 2 * κ := by
    by_cases hbd : m b d ≤ m c d + κ
    · exact (min_le_left _ _).trans (by linarith only [hac, hbd])
    · have had : m a d ≤ m a b + κ := by
        rcases step a d b with had | hdb
        · exact had
        · rw [comm d b] at hdb
          exact False.elim (hbd (by linarith only [hdb, habcd]))
      have hbc : m b c ≤ m c d + κ := by
        rcases step c b d with hcb | hbd'
        · rwa [comm c b] at hcb
        · exact False.elim (hbd hbd')
      exact (min_le_right _ _).trans (by linarith only [had, hbc])
  have ordered (a b c d : X) (habcd : m a b ≤ m c d) :
      min (m a c + m b d) (m a d + m b c) ≤ m a b + m c d + 2 * κ := by
    rcases step a c b with hac | hcb
    · exact aligned a b c d habcd hac
    · have h' := aligned b a c d (by simpa only [comm b a] using habcd)
        (by simpa only [comm c b, comm b a] using hcb)
      simpa only [comm b a, add_comm (m b c) (m a d), add_comm (m b d) (m a c),
        min_comm (m a d + m b c) (m a c + m b d)] using h'
  rcases le_total (m a b) (m c d) with habcd | hcdab
  · exact ordered a b c d habcd
  · simpa only [comm c a, comm d b, comm c b, comm d a, add_comm (m b c) (m a d),
      add_comm (m c d) (m a b)] using ordered c d a b hcdab

end

/-- A product inequality at one basepoint gives a four-point error of at most `4 * κ`. -/
theorem fourPoint_of_productInequality (o : X) {κ : ℝ} (h : ProductInequality o κ) :
    FourPoint X (4 * κ) := by
  refine ⟨by linarith only [h.1], fun a b c d => ?_⟩
  rcases min_le_iff.mp (min_cross_products_le o h a b c d) with h₁ | h₂
  · simp only [Metric.gromovProduct_eq] at h₁
    have hmax := le_max_left (dist a c + dist b d) (dist a d + dist b c)
    linarith only [h₁, hmax]
  · simp only [Metric.gromovProduct_eq] at h₂
    have hmax := le_max_right (dist a c + dist b d) (dist a d + dist b c)
    linarith only [h₂, hmax]

/-- The bound `16 * κ` in D01.01 follows from the sharper four-point bound. -/
theorem fourPoint_sixteen_of_productInequality (o : X) {κ : ℝ}
    (h : ProductInequality o κ) : FourPoint X (16 * κ) := by
  refine ⟨by linarith only [h.1], fun a b c d => ?_⟩
  linarith only [h.1, (fourPoint_of_productInequality o h).2 a b c d]

/-- A four-point bound yields the product inequality at every basepoint. -/
theorem productInequality_of_fourPoint {C : ℝ} (h : FourPoint X C) (o : X) :
    ProductInequality o (C / 2) := by
  refine ⟨by linarith only [h.1], fun x y z => ?_⟩
  have hquad := h.2 x z y o
  rw [dist_comm y o, dist_comm z o, dist_comm x o, dist_comm z y] at hquad
  have hxy := min_le_left (Metric.gromovProduct o x y) (Metric.gromovProduct o y z)
  have hyz := min_le_right (Metric.gromovProduct o x y) (Metric.gromovProduct o y z)
  simp only [Metric.gromovProduct_eq] at hxy hyz ⊢
  rcases le_total (dist x y + dist o z) (dist o x + dist y z) with hle | hle
  · rw [max_eq_right hle] at hquad
    linarith only [hquad, hyz]
  · rw [max_eq_left hle] at hquad
    linarith only [hquad, hxy]

end Geo05
