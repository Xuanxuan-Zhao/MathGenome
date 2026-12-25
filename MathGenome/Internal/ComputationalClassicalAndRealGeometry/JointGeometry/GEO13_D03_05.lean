import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_05_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_05_Margin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_Weighted

namespace JointGeometry.GramRecovery

open Matrix EuclideanGeometry GramProjection GramMargin WeightedPSD
open scoped BigOperators InnerProductSpace

private theorem mem_feasibleSpace {B E : Type} [Fintype B] {n : B → ℕ}
    {A : Matrix E (Entry n) ℚ} {b : E → ℚ} {q : FrobeniusSpace n} :
    q ∈ feasibleSpace A b ↔
      (∀ k, (block q k).IsHermitian) ∧ realMatrix A *ᵥ upperEntries q = realVector b :=
  Iff.rfl

private def symmetricBlocks {B : Type} [Fintype B] {n : B → ℕ}
    (q : FrobeniusSpace n) (hq : ∀ k, (block q k).IsHermitian) : Blocks ℝ n :=
  fun k => ⟨block q k, (hq k).isSymm⟩

private theorem projection_isFrobeniusProjection {B E : Type} [Fintype B] {n : B → ℕ}
    {A : Matrix E (Entry n) ℚ} {b : E → ℚ} [Nonempty (feasibleSpace A b)]
    (Y : Blocks ℝ n) :
    let y := fullEntries Y
    let q : FrobeniusSpace n := orthogonalProjection (feasibleSpace A b) y
    let hq : q ∈ feasibleSpace A b := orthogonalProjection_mem y
    IsFrobeniusProjection A b Y (symmetricBlocks q (mem_feasibleSpace.mp hq).1) := by
  dsimp only
  let L := feasibleSpace A b
  let y := fullEntries Y
  let q : FrobeniusSpace n := orthogonalProjection L y
  have hq : q ∈ L := orthogonalProjection_mem y
  refine ⟨(mem_feasibleSpace.mp hq).2, ?_⟩
  intro X hX
  have hx : fullEntries X ∈ L :=
    mem_feasibleSpace.mpr ⟨fun k => isHermitian_iff_isSymm.mpr (X k).property, hX⟩
  have hdir : fullEntries X - q ∈ L.direction :=
    L.vsub_mem_direction hx hq
  have horth : y - q ∈ L.directionᗮ :=
    vsub_orthogonalProjection_mem_direction_orthogonal L y
  have hinner : ⟪fullEntries X - q, y - q⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hdir horth
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type] at hinner
  exact hinner

/-- Rational rounding followed by Frobenius projection recovers a strictly
feasible rational tuple whenever the rounding error is below the margin. -/
theorem strictFeasibility : Expected.strictFeasibility := by
  intro B E _ n A b qStar hStar η hη heigen Y y hnear
  let L := feasibleSpace A b
  let : Nonempty L := ⟨⟨qStar, hStar⟩⟩
  let q : FrobeniusSpace n := orthogonalProjection L y
  have hq : q ∈ L := orthogonalProjection_mem y
  have hStar' := mem_feasibleSpace.mp hStar
  obtain ⟨Q, _, hUnique⟩ := rational_frobenius_projection A b
    ⟨symmetricBlocks qStar hStar'.1, hStar'.2⟩ Y
  have hrational : symmetricBlocks q (mem_feasibleSpace.mp hq).1 = realBlocks Q :=
    hUnique _ (projection_isFrobeniusProjection (A := A) (b := b) (realBlocks Y))
  have hMargin := projectionMargin L (fun _ hx => (mem_feasibleSpace.mp hx).1)
    qStar y hStar η hη heigen hnear
  exact ⟨hq, ⟨Q, congrArg fullEntries hrational⟩, fun k => (hMargin.2.2 k).1⟩

private theorem quadratic_eq_dotProduct {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadratic A x = x ⬝ᵥ (A *ᵥ x) := by
  simp only [quadratic, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The rational elimination test decides real positive semidefiniteness.
Its successful output gives weighted squares over both the rationals and the reals. -/
theorem exactVerification : Expected.exactVerification := by
  intro d A hA
  have hreal : (realMatrix A).IsHermitian :=
    isHermitian_iff_isSymm.mpr (hA.map (Rat.castHom ℝ))
  have hpsd : (realMatrix A).PosSemidef ↔ Nonnegative (realMatrix A) := by
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hreal]
    simp only [Nonnegative, star_trivial, quadratic_eq_dotProduct]
  have htest : rationalTest A = true ↔ (realMatrix A).PosSemidef :=
    (exactRational ℝ hA).trans hpsd.symm
  refine ⟨htest, fun h => ?_⟩
  have hr : (elimination d A).isSome = true := htest.mpr h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hr
  exact ⟨c, hc, certificateCorrect hA c hc, rationalCertificate ℝ hA hc⟩

end JointGeometry.GramRecovery
