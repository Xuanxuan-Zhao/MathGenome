import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CActive
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CForward

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.CRecognize

open Base CHistoryDef CPuzzleDef

/-- Lemma 10.2. In a common affine terminal chart, either a short inverse
return or its forward iterate (when the lag is at most the known shift)
gives a near-identity inverse return and a period bound at the active lag. -/
def recognize_shorter_inverse_branch_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) (c : ℂ) (Γ : Set ℂ)
    (x : ι → ℂ) (q m I D d : ι → ℕ) (e : ι → ℝ)
    (τ : ι → ℂ ≃ᵃ[ℂ] ℂ) (h : ι → ℕ → ℂ → ℂ)
    (r rD : ℝ),
    let H := fun i => normalizedBranch (τ i) (h i)
    let A := fun i j => CWidthDef.affineForwardIterate c j (τ i) (τ i).symm
    let scaled := fun (i : ι) (g : ℂ → ℂ) (z : ℂ) =>
      g ((e i : ℂ) * z) / (e i : ℂ)
    PuzzleBoundary c Γ → 0 < r → 0 < rD →
    (∀ᶠ i in l,
      0 < e i ∧ PuzzleAdmissible c Γ (x i) (q i) (m i) ∧
      PuzzleActive c Γ (x i) (q i) (m i) (I i) ∧
      PuzzleActive c Γ (x i) (q i) (m i) (I i + D i) ∧
      0 < D i ∧ 1 ≤ d i ∧ d i < I i ∧
      IsAffineInverseHistory (Exp.f c) (τ i) (r * e i) (I i + D i) (h i) ∧
      (∀ j ≤ I i + D i, h i j 0 = lagPoint c (x i) (q i) j ∧
        MapsTo (h i j) (disk 0 (r * e i)) (lagPiece c Γ (x i) (q i) (m i) j)) ∧
      ∀ k ≤ I i, EqOn (h i (k + D i)) (h i k ∘ H i (D i)) (disk 0 (rD * e i))) →
    Limits.CompactConvergesOn l (fun _ => disk 0 rD) (disk 0 rD)
      (fun i => scaled i (H i (D i))) id →
    ((∃ s > 0, Limits.CompactConvergesOn l (fun _ => disk 0 s) (disk 0 s)
        (fun i => scaled i (H i (d i))) id) ∨
      ((∀ᶠ i in l, d i ≤ D i) ∧
        ∃ s > 0, Limits.CompactConvergesOn l (fun _ => disk 0 s) (disk 0 s)
          (fun i => scaled i (A i (d i))) id)) →
    ∃ s > 0,
      Limits.CompactConvergesOn l (fun _ => disk 0 s) (disk 0 s)
        (fun i => scaled i (H i (d i))) id ∧
      ∀ᶠ i in l,
        (∀ k ≤ I i - d i,
          EqOn (h i (k + d i)) (h i k ∘ H i (d i)) (disk 0 (s * e i))) ∧
        lagPiece c Γ (x i) (q i) (m i) (I i - d i) =
          centralPiece c Γ (m i + (I i - d i)) ∧
        leastPeriod c Γ (m i + I i) ≤ d i

end Specs.YeChenExp.CRecognize
