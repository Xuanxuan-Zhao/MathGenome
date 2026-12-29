import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.FiniteGeometricUnionIntegral

/-! R057-D04-173. Geometric hypotheses for the mixed overlap locus. -/
open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model

namespace NotesR057.D04.U173

/-- A single covering set for pieces of dimension d+1. Faces and intrinsic
boundaries can be supplied directly, including endpoints when d = 0. -/
inductive LowerPiece (d n : ℕ) : Set (E n) → Prop where
  | parameter {m : ℕ} (hm : m < d+1) (S : Set (E m)) (f : E m → E n)
      (hf : ∀ x ∈ S, ∃ (U : Set (E m)) (g : E m → E n),
        U ∈ nhds x ∧ ContDiffAt ℝ 1 g x ∧ EqOn g f (S ∩ U)) :
      LowerPiece d n (f '' S)
  | embedded {m : ℕ} (hm : m < d+1) (M : Set (E n))
      (hM : IsEmbeddedManifold 1 m M) : LowerPiece d n M
  | face {r : ℕ∞} {O : Set (E n)} (a : Cell r (d+1) O)
      (i : Fin (d+1)) (ε : Bool) :
      LowerPiece d n (cellExtension (cellFace a i ε) '' cube d)
  | boundary (M : Set (E n)) (hM : IsEmbeddedManifold 1 (d+1) M) :
      LowerPiece d n (intrinsicBoundary 1 (d+1) M)

/-- Covers may vary from pair to pair. Countable families include all
finite displays and permit the empty cover of a disjoint pair. -/
def mixed_overlap_seamsType : Prop :=
  ∀ {d n : ℕ} {ι : Type} [Fintype ι] (A : ι → Set (E n)),
    (∀ i, IsCompact (A i)) →
    (∀ i j, i ≠ j → ∃ T : Set (Set (E n)), T.Countable ∧
      (∀ B ∈ T, LowerPiece d n B) ∧ A i ∩ A j ⊆ ⋃₀ T) →
    ∃ s : AmbientSeams (d+1) n,
      s.carrier = ⋃ i, ⋃ j : {j : ι // j ≠ i}, A i ∩ A j.val

end NotesR057.D04.U173
