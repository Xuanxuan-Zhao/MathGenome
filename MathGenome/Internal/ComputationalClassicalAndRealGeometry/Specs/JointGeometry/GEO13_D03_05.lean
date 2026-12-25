import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_05_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_05_Margin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Weighted

namespace JointGeometry.GramRecovery

open Matrix EuclideanGeometry GramProjection GramMargin WeightedPSD

/-- Full matrix entries with the Euclidean norm, giving the tuple Frobenius norm. -/
abbrev FrobeniusSpace {B : Type} (n : B → ℕ) :=
  GramMargin.Coordinates (fun k => Fin (n k))

/-- Include a tuple of symmetric matrices in the full space of block entries. -/
noncomputable def fullEntries {B : Type} [Fintype B] {n : B → ℕ} (Q : Blocks ℝ n) :
    FrobeniusSpace n :=
  WithLp.toLp 2 (fun p => (Q p.1).val p.2.1 p.2.2)

/-- Read the entries used by the rational equations. -/
def upperEntries {B : Type} {n : B → ℕ} (q : FrobeniusSpace n) : Entry n → ℝ :=
  fun p => block q p.1 p.2.val.1 p.2.val.2

/-- The symmetric tuples satisfying the rational equations, as an affine subspace
of the full Euclidean space of block entries. -/
noncomputable def feasibleSpace {B E : Type} [Fintype B] {n : B → ℕ}
    (A : Matrix E (Entry n) ℚ) (b : E → ℚ) : AffineSubspace ℝ (FrobeniusSpace n) where
  carrier := {q | (∀ k, (block q k).IsHermitian) ∧ realMatrix A *ᵥ upperEntries q = realVector b}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    change (∀ k, (block x k).IsHermitian) ∧ _ at hx
    change (∀ k, (block y k).IsHermitian) ∧ _ at hy
    change (∀ k, (block z k).IsHermitian) ∧ _ at hz
    refine ⟨fun k => isHermitian_iff_isSymm.mpr ?_, ?_⟩
    · apply Matrix.IsSymm.ext
      intro j i
      change c * (block x k i j - block y k i j) + block z k i j =
        c * (block x k j i - block y k j i) + block z k j i
      rw [((hx.1 k).isSymm.apply i j), ((hy.1 k).isSymm.apply i j),
        ((hz.1 k).isSymm.apply i j)]
    · change realMatrix A *ᵥ (c • (upperEntries x - upperEntries y) + upperEntries z) =
        realVector b
      rw [mulVec_add, mulVec_smul, mulVec_sub, hx.2, hy.2, hz.2, sub_self, smul_zero, zero_add]

namespace Expected

def strictFeasibility : Prop :=
  ∀ {B E : Type} [Fintype B] {n : B → ℕ} (A : Matrix E (Entry n) ℚ) (b : E → ℚ)
    (qStar : FrobeniusSpace n) (hStar : qStar ∈ feasibleSpace A b) (η : ℝ),
    0 < η →
    (∀ k, ∃ h : (block qStar k).IsHermitian, ∀ i, η ≤ h.eigenvalues i) →
    ∀ Y : Blocks ℚ n,
      let y := fullEntries (realBlocks Y)
      ‖y - qStar‖ < η →
      let L := feasibleSpace A b
      letI : Nonempty L := ⟨⟨qStar, hStar⟩⟩
      let q : FrobeniusSpace n := orthogonalProjection L y
      q ∈ L ∧ (∃ Q : Blocks ℚ n, q = fullEntries (realBlocks Q)) ∧
        ∀ k, (block q k).PosDef

def exactVerification : Prop :=
  ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ), A.IsSymm →
    (rationalTest A = true ↔ (realMatrix A).PosSemidef) ∧
    ((realMatrix A).PosSemidef → ∃ c : Certificate ℚ d,
      elimination d A = some c ∧ Certificate.Valid c A ∧
        Certificate.Valid (c.ratCast ℝ) (realMatrix A))

end Expected
end JointGeometry.GramRecovery
