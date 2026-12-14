import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import Mathlib.Analysis.Normed.Module.Convex

namespace LocalUniformity.Atoms

noncomputable section

def intervalSample : AtomSpec.intervalSampleType := @LocalUniformity.IntervalSample
def sampleOn : AtomSpec.sampleOnType := @LocalUniformity.sampleOn

def isFixedObservable.{u, v} : AtomSpec.isFixedObservableType.{u, v} :=
  @AtomSpec.IsFixedObservable.{u, v}

def nilsequence.{u, v} : AtomSpec.nilsequenceType.{u, v} :=
  @AtomSpec.nilsequence.{u, v}

def conjugateObservable.{u, v} : AtomSpec.conjugateObservableType.{u, v} :=
  @AtomSpec.conjugateObservable.{u, v}

def normalizeObservable.{u, v} : AtomSpec.normalizeObservableType.{u, v} :=
  @AtomSpec.normalizeObservable.{u, v}

def atomSet.{u, v} : AtomSpec.atomSetType.{u, v} := @AtomSpec.atomSet.{u, v}
def atomConvexHull.{u, v} : AtomSpec.atomConvexHullType.{u, v} := @AtomSpec.atomConvexHull.{u, v}
def closedAtomHull.{u, v} : AtomSpec.closedAtomHullType.{u, v} := @AtomSpec.closedAtomHull.{u, v}
def localCorrelation.{u, v} : AtomSpec.localCorrelationType.{u, v} := @AtomSpec.localCorrelation.{u, v}
def localUniformity.{u, v} : AtomSpec.localUniformityType.{u, v} := @AtomSpec.localUniformity.{u, v}

theorem zeroAtom.{u, v} : AtomSpec.zeroAtomStatement.{u, v} := by
  intro N k M F I
  exact Or.inl rfl

theorem rotateAtom.{u, v} : AtomSpec.rotateAtomStatement.{u, v} := by
  intro N k M F I a c hc ha
  change a ∈ AtomSpec.atomSet F I at ha
  rcases ha with hzero | ⟨b, g, hb, rfl⟩
  · have h : a = 0 := hzero
    subst a
    left
    funext n
    simp
  · right
    refine ⟨c * b, g, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg b) hc).trans hb
    · funext n
      exact (mul_assoc _ _ _).symm

theorem conjugateFixedObservable.{u, v} : AtomSpec.conjugateObservableStatement.{u, v} := by
  intro N k d M B F hF
  rcases hF with ⟨hk, ⟨L, hL, hLip⟩, hUnit⟩
  refine ⟨hk, ⟨L, hL, ?_⟩, ?_⟩
  · intro x y
    change ‖star (F x) - star (F y)‖ ≤ L * B.quotientDistance x y
    rw [← star_sub]
    change ‖(starRingEnd ℂ) (F x - F y)‖ ≤ L * B.quotientDistance x y
    rw [Complex.norm_conj]
    exact hLip x y
  · intro x
    change ‖(starRingEnd ℂ) (F x)‖ ≤ 1
    rw [Complex.norm_conj]
    exact hUnit x

theorem normalizeFixedObservable.{u, v} : AtomSpec.normalizeObservableStatement.{u, v} := by
  intro N k d M B F C hk hLip hBound
  let A := max 1 C
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left 1 C)
  have hAnorm : ‖(A : ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_of_nonneg hA.le]
  obtain ⟨L, hL, hLip⟩ := hLip
  refine ⟨⟨hk, ⟨L / A, div_nonneg hL hA.le, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    change ‖F x / (A : ℂ) - F y / (A : ℂ)‖ ≤ L / A * B.quotientDistance x y
    rw [← sub_div, norm_div, hAnorm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hLip x y) hA.le
  · intro x
    change ‖F x / (A : ℂ)‖ ≤ 1
    rw [norm_div, hAnorm, div_le_one hA]
    exact (hBound x).trans (le_max_right 1 C)
  · intro x
    change (A : ℂ) * (F x / (A : ℂ)) = F x
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hA.ne')

theorem closedAtomHullUnitBound.{u, v} : AtomSpec.closedAtomHullUnitBoundStatement.{u, v} := by
  intro N k d M B F I hF
  let ball := Metric.closedBall (0 : IntervalSample I) 1
  have hAtoms : AtomSpec.atomSet F I ⊆ ball := by
    intro a ha
    change a ∈ Metric.closedBall (0 : IntervalSample I) 1
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro n
    rcases ha with hzero | ⟨c, g, hc, rfl⟩
    · have h : a = 0 := hzero
      subst a
      simp
    · change ‖c * AtomSpec.nilsequence F g n‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hF.2.2 _)
  have hHull : AtomSpec.closedAtomHull F I ⊆ ball :=
    closure_minimal (convexHull_min hAtoms (convex_closedBall _ _)) Metric.isClosed_closedBall
  intro a ha
  have hb : a ∈ Metric.closedBall (0 : IntervalSample I) 1 := hHull ha
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hb
  exact hb

end

end LocalUniformity.Atoms
