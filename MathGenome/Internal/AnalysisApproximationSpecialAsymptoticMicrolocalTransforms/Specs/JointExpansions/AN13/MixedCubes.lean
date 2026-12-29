import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid

noncomputable section
open MeasureTheory
open scoped Classical NNReal
namespace JointExpansions.AN13.Grid

variable {m d : ℕ}

def horizontal (x : Point (m+1)) : Point m :=
  WithLp.toLp 2 fun i => x i.castSucc

def graphStep (φ : Point m → ℝ) (x : Point (m+1)) : ℝ :=
  if φ (horizontal x) < x (Fin.last m) then 1 else 0

def Mixed (f : Point d → ℝ) (q : Cube d) : Prop :=
  0 < volume {x ∈ box q | f x = 0} ∧ 0 < volume {x ∈ box q | f x = 1}

def mixedGrid (f : Point d → ℝ) (j : ℕ) :=
  (fullGrid d j).filter (Mixed f)

def columnBound (m : ℕ) (L : ℝ≥0) : ℕ :=
  3 + ⌈(L : ℝ) * Real.sqrt m⌉₊

def Expected.mixedCount : Prop :=
  ∀ {m : ℕ} (_ : 1 ≤ m) (φ : Point m → ℝ) (L : ℝ≥0),
    Set.MapsTo φ (omega m) (Set.Icc 0 1) → LipschitzOnWith L φ (omega m) →
    ∀ j : ℕ, (mixedGrid (graphStep φ) j).card ≤ columnBound m L * 2^(j*m)

def Expected.mixedRefinement : Prop :=
  ∀ {m : ℕ} (_ : 1 ≤ m) (φ : Point m → ℝ) (L : ℝ≥0),
    Set.MapsTo φ (omega m) (Set.Icc 0 1) → LipschitzOnWith L φ (omega m) →
    ∀ J : ℕ, ∃ t : Tree (m+1),
      (∀ q ∈ splits t, Mixed (graphStep φ) q ∧ q.level < J) ∧
      (∀ q ∈ leaves t, q.level ≤ J ∧ (Mixed (graphStep φ) q → q.level = J)) ∧
      complexity t ≤ (1 + (2^(m+1)-1) * columnBound m L) * 2^(J*m) ∧
      (∑ q ∈ (leaves t).filter (Mixed (graphStep φ)), volume.real (box q)) ≤
        (columnBound m L : ℝ) / 2^J

end JointExpansions.AN13.Grid
