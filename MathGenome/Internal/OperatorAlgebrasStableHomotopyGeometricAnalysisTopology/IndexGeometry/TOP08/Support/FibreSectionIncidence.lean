import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionPositiveFace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionIntervalFace

namespace IndexGeometry.TOP08.CellPages.SectionIncidence

universe u

/-- A unit common to all entries of each differential can be absorbed into
the coordinates. The inverse coordinates in dimension n accumulate the units
of all the preceding differentials, starting with 1 at the vertices. -/
private theorem normalizeSigns {D : ℕ → Type*} [∀ n, AddCommGroup (D n)]
    {ι : ℕ → Type*} [∀ n, DecidableEq (ι n)] {A : Type*} [AddCommGroup A]
    (a : ∀ n, D n ≃+ (ι n → A)) (d : ∀ n, D n →+ D (n+1))
    (m : ∀ n, ι n → ι (n+1) → ℤ)
    (h : ∀ n, ∃ ε : ℤˣ, ∀ i j z,
      a (n+1) (d n ((a n).symm (Pi.single i z))) j = ((ε : ℤ) * m n i j) • z) :
    ∃ e : ∀ n, D n ≃+ (ι n → A), ∀ n i j z,
      e (n+1) (d n ((e n).symm (Pi.single i z))) j = m n i j • z := by
  choose ε hε using h
  let σ : ℕ → ℤˣ := Nat.rec (motive := fun _ => ℤˣ) 1 (fun n s => ε n * s)
  refine ⟨fun n => (a n).trans (DistribMulAction.toAddEquiv _ (σ n)).symm, ?_⟩
  intro n i j z
  have step : σ (n+1) = ε n * σ n := rfl
  change (σ (n+1))⁻¹ • (a (n+1) (d n ((a n).symm (σ n • Pi.single i z))) j) = _
  rw [← Pi.single_smul', hε, inv_smul_eq_iff, step, mul_smul, mul_smul,
    smul_comm (m n i j) (σ n)]
  rfl

open JointTopology.CellComparison
open scoped Classical

/-- In the oriented disk bases, the section differential is the cellular
coboundary on the transported coefficient group. -/
theorem prove_matrix : matrix.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M tr
  obtain ⟨G⟩ := prove_coordinates O P L p q k l hp hq op oq ω B hB b T M tr
  refine normalizeSigns G.a (coFirst T.C b)
    (fun n i j => (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) ?_
  intro n
  cases n with
  | zero => exact prove_intervalFace O P L p q k l hp hq op oq ω B hB b T M tr G
  | succ n =>
    exact prove_positiveFace O P L p q k l hp hq op oq ω B hB b T M tr G (n+1)
      (Nat.succ_pos n)

end IndexGeometry.TOP08.CellPages.SectionIncidence
