import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzleDef

noncomputable section

open Function Set
open scoped ENNReal

namespace YeChenExp

/-- The Green height at lag `i`, with the pole represented by infinity. -/
def lagHeight (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) : ℝ≥0∞ :=
  green (lagPiece c Γ x q m i) 0 (lagPoint c x q i)

/-- The conformal radius of the lag piece at its mark. -/
def lagRadius (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) : ℝ :=
  conformalRadius (lagPiece c Γ x q m i) (lagPoint c x q i)

/-- A centered Riemann map for a lag piece, together with its inverse. -/
def IsLagRiemannPair (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ)
    (χ φ : ℂ → ℂ) : Prop :=
  D12Complex.BiholomorphicPair unitDisk (lagPiece c Γ x q m i) χ φ ∧
    χ 0 = lagPoint c x q i

/-- The iterate from lag `j` to lag `i` in the two centered disk coordinates. -/
def lagTransition (c : ℂ) (j i : ℕ) (χj φi : ℂ → ℂ) (z : ℂ) : ℂ :=
  φi ((f c)^[j - i] (χj z))

/-- The target height of an iterate of the point with source coordinate `z`. -/
def movingLagHeight (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  green (lagPiece c Γ x q m i) 0 ((f c)^[j - i] (χj z))

private theorem green_lt_top_of_ne (U : Set ℂ) {p y : ℂ} (h : y ≠ p) :
    green U p y < ⊤ := by
  unfold green Specs.YeChenExp.Geometry.green
  by_cases hp : p ∈ U
  · simp only [ite_eq_right (not_not_intro hp), ite_eq_right h]
    split <;> simp
  · simp [hp]

private theorem iterate_exponential_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (hn : 0 < n) (z : ℂ) : (f c)^[n] z ≠ 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact mul_ne_zero hc (Complex.exp_ne_zero _)

private theorem iterate_lagPoint (c x : ℂ) {q j i : ℕ} (hij : i ≤ j) (hjq : j ≤ q) :
    (f c)^[j - i] (lagPoint c x q j) = lagPoint c x q i := by
  change (f c)^[j - i] ((f c)^[q - j] x) = (f c)^[q - i] x
  rw [← Function.iterate_add_apply, show j - i + (q - j) = q - i by omega]

theorem lagHeight_of_zero_not_mem (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ)
    (h : 0 ∉ lagPiece c Γ x q m i) : lagHeight c Γ x q m i = 0 := by
  simp [lagHeight, Specs.YeChenExp.Geometry.green, h]

theorem lagHeight_eq_top_iff (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ)
    (hadm : PuzzleAdmissible c Γ x q m) (hi : i ≤ q) :
    lagHeight c Γ x q m i = ⊤ ↔ lagPoint c x q i = 0 := by
  constructor
  · contrapose!
    intro hy
    exact (green_lt_top_of_ne _ hy).ne
  · intro hy
    have hm : lagPoint c x q i ∈ lagPiece c Γ x q m i :=
      mem_connectedComponentIn (hadm i hi)
    rw [hy] at hm
    simp [lagHeight, Specs.YeChenExp.Geometry.green, hy, hm]

theorem lagHeight_lt_top (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ)
    (hc : c ≠ 0) (hi : i < q) : lagHeight c Γ x q m i < ⊤ :=
  green_lt_top_of_ne _ (iterate_exponential_ne_zero hc (Nat.sub_pos_of_lt hi) x)

theorem lagTransition_mapsTo (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj φj χi φi : ℂ → ℂ) (hadm : PuzzleAdmissible c Γ x q m)
    (hij : i ≤ j) (hjq : j ≤ q)
    (hj : IsLagRiemannPair c Γ x q m j χj φj)
    (hi : IsLagRiemannPair c Γ x q m i χi φi) :
    MapsTo (lagTransition c j i χj φi) unitDisk unitDisk := by
  have hcont : Continuous ((f c)^[j - i]) :=
    (continuous_const.mul Complex.continuous_exp : Continuous (f c)).iterate _
  have hsubset : (f c)^[j - i] '' (puzzleBoundaryAt c Γ (m + j))ᶜ ⊆
      (puzzleBoundaryAt c Γ (m + i))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    change (f c)^[m + j] z ∉ Γ at hz
    change (f c)^[m + i] ((f c)^[j - i] z) ∉ Γ
    rwa [← Function.iterate_add_apply, show m + i + (j - i) = m + j by omega]
  have hmaps : MapsTo ((f c)^[j - i]) (lagPiece c Γ x q m j) (lagPiece c Γ x q m i) := by
    intro z hz
    have hmark : lagPoint c x q j ∈ (puzzleBoundaryAt c Γ (m + j))ᶜ := hadm j hjq
    have hw := hcont.continuousOn.mapsTo_connectedComponentIn hmark hz
    rw [iterate_lagPoint c x hij hjq] at hw
    exact connectedComponentIn_mono _ hsubset hw
  intro z hz
  exact hi.1.2.2.2.1 (hmaps (hj.1.2.2.1 hz))

theorem lagTransition_zero (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj φj χi φi : ℂ → ℂ) (hij : i ≤ j) (hjq : j ≤ q)
    (hj : IsLagRiemannPair c Γ x q m j χj φj)
    (hi : IsLagRiemannPair c Γ x q m i χi φi) :
    lagTransition c j i χj φi 0 = 0 := by
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  rw [lagTransition, hj.2, iterate_lagPoint c x hij hjq, ← hi.2]
  exact hi.1.2.2.2.2.1 hzero

theorem movingLagHeight_zero (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj φj : ℂ → ℂ) (hij : i < j) (hjq : j ≤ q)
    (hj : IsLagRiemannPair c Γ x q m j χj φj) :
    movingLagHeight c Γ x q m j i χj 0 = lagHeight c Γ x q m i := by
  rw [movingLagHeight, lagHeight, hj.2, iterate_lagPoint c x hij.le hjq]

theorem movingLagHeight_lt_top (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj : ℂ → ℂ) (z : ℂ) (hc : c ≠ 0) (hij : i < j) :
    movingLagHeight c Γ x q m j i χj z < ⊤ :=
  green_lt_top_of_ne _ (iterate_exponential_ne_zero hc (Nat.sub_pos_of_lt hij) (χj z))

end YeChenExp
