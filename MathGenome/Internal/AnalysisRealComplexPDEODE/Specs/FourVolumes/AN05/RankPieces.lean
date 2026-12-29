import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DimensionDrop
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.LocallyClosed

open Filter Topology Set Module
universe u
namespace FourVolumes.AN05

/-- Simultaneous tests in one ambient chart, with possibly different target sizes. -/
structure RankTests (n : ℕ) where
  t : ℕ
  m : Fin t → ℕ
  f : ∀ i, Cn n → Cn (m i)
  s : ℕ
  rows : Fin s → ℕ
  cols : Fin s → ℕ
  mat : ∀ i, Cn n → Matrix (Fin (rows i)) (Fin (cols i)) ℂ

variable {n : ℕ}

def RankTests.Holo (R : RankTests n) (U : Set (Cn n)) : Prop :=
  (∀ i, HolomorphicMapOn (R.f i) U) ∧
  ∀ i j k, HolomorphicOn (fun x => R.mat i x j k) U

/-- The parametrization has a holomorphic left inverse on an ambient open
neighborhood. Differential ranks are taken after restriction to the piece. -/
def RankPiece (R : RankTests n) (P : Set (Cn n)) : Prop :=
  IsLocallyClosed P ∧
  ∃ (d : ℕ) (V : Set (Cn d)) (g : Cn d → Cn n) (W : Set (Cn n)) (p : Cn n → Cn d),
    HolomorphicMapOn g V ∧ g '' V = P ∧ P ⊆ W ∧ HolomorphicMapOn p W ∧
    LeftInvOn p g V ∧
    (∀ i, ∃ r : ℕ, ∀ z ∈ V, finrank ℂ (fderiv ℂ (R.f i ∘ g) z).range = r) ∧
    (∀ i, ∃ r : ℕ, ∀ z ∈ V, (R.mat i (g z)).rank = r) ∧
    ∀ i (k : ℕ), k ≤ R.rows i → ∀ (a : Fin k → Fin (R.rows i)) (b : Fin k → Fin (R.cols i)),
      ∀ x ∈ P, ∀ y ∈ P,
        (((R.mat i x).submatrix a b).det = 0 ↔ ((R.mat i y).submatrix a b).det = 0)

/-- Local representatives can be chosen independently in the different charts.
An atlas can be restricted to charts representing the prescribed functions. -/
structure RankModel (X : Type u) [TopologicalSpace X] where
  n : ℕ
  D : Set X
  op : IsOpen D
  e : D → Cn n
  emb : IsEmbedding e
  U : Set (Cn n)
  analytic : IsAnalyticSubset U (range e)
  tests : RankTests n
  holo : tests.Holo U

namespace Expected

def rankPieces : Prop :=
  ∀ {n : ℕ} {U Z : Set (Cn n)} (R : RankTests n), IsAnalyticSubset U Z → R.Holo U →
    ∃ C : Set (Set (Cn n)), C.Countable ∧ ⋃₀ C = Z ∧ ∀ P ∈ C, RankPiece R P

def atlasRankPieces : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (A : Set (RankModel X)), (∀ x, ∃ M ∈ A, x ∈ M.D) →
    ∃ C : Set (Set X), C.Countable ∧ ⋃₀ C = univ ∧ ∀ P ∈ C,
      IsLocallyClosed P ∧ ∃ M ∈ A, P ⊆ M.D ∧ RankPiece M.tests (M.e '' (Subtype.val ⁻¹' P))

/-- Any analytic fiber, any branch and any finite family of other branches,
given by representatives. The patch can be found arbitrarily near the center. -/
def branchRankPatch : Prop :=
  ∀ {n d : ℕ} {a : Cn n} (F S : AnalyticSetGerm a) (Y Z : Set (Cn n)),
    RepresentsGerm F Y → RepresentsGerm S Z → GermBranch F S → GermDimension S d → 0 < d →
    ∀ B : Set (Set (Cn n)), B.Finite →
    (∀ T ∈ B, ∃ G, RepresentsGerm G T ∧ GermBranch F G ∧ G ≠ S) →
    ∀ C : Set (Set (Cn n)), C.Countable → Y ⊆ ⋃₀ C → (∀ P ∈ C, IsLocallyClosed P) →
    ∀ N ∈ 𝓝 a, ∃ P ∈ C, ∃ W : Set (Cn n), IsOpen W ∧ W ⊆ N ∧
      (W ∩ Z).Nonempty ∧ W ∩ Z ⊆ P ∩ Y ∧ Disjoint W (⋃₀ B) ∧
      ∀ x ∈ W ∩ Z, ReducedRegularAt Z x d

/-- Allows further restriction, for example to a patch where dt is nonzero. -/
def openRankPatch : Prop :=
  ∀ {n : ℕ} (Z : Set (Cn n)), IsLocallyClosed Z → Z.Nonempty →
    ∀ C : Set (Set (Cn n)), C.Countable → Z ⊆ ⋃₀ C → (∀ P ∈ C, IsLocallyClosed P) →
    ∃ P ∈ C, ∃ W : Set (Cn n), IsOpen W ∧ (W ∩ Z).Nonempty ∧ W ∩ Z ⊆ P

end Expected
end FourVolumes.AN05
