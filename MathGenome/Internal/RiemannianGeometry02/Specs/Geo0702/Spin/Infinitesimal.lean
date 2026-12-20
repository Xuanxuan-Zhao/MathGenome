import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitaryAction

noncomputable section

namespace Geo0702.Spin.InfinitesimalSpec

open CliffordSpec SpinModuleSpec SpinCoverSpec UnitaryActionSpec
open Specs.Geo0702.Core.OrthogonalGroup
open SmoothManifolds.ModelData Set Matrix
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Coord (n : ℕ) := Euclidean (dim n)
abbrev FrameEquiv (n : ℕ) := SpinActionSpec.SO n ≃* MatrixGroup.SO n
abbrev FrameAtlas (n : ℕ) := CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)
abbrev CoverAtlas {n : ℕ} (hn : 2 ≤ n) (e : FrameEquiv n) (A : FrameAtlas n) :=
  SpinGroupAtlas n (frameCover hn e) A
abbrev Representation (n m : ℕ) := SpinGroup n →* unitary (Operator m)

def cOp (n m : ℕ) (v : V n) : Operator m :=
  Module.End.toContinuousLinearMap (Spinors m) (action n m v)

abbrev BType := (n m : ℕ) → Mat n →ₗ[ℝ] Operator m

/-- The image of the input axis a has coefficient A b a along the output axis b. -/
def bivector : BType := fun n m =>
  (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
    (LinearMap.proj a ∘ₗ (LinearMap.proj b : Mat n →ₗ[ℝ] Fin n → ℝ)).smulRight
      (cOp n m (axis n a) * cOp n m (axis n b))

def matrixEnd (n : ℕ) : Mat n ≃ₐ[ℝ] Module.End ℝ (V n) :=
  (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm

def identityCoords {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) : Coord n := (S.chart 1 1).val

def inIdentityChart {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (x : Coord n) : SpinGroup n :=
  (S.chart 1).symm ⟨x, mem_univ x⟩

/-- Differential of the cover at the identity, using the spin chart in the
domain and the matrix inclusion of the target group. -/
def coverDerivative {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) : Coord n →L[ℝ] Mat n :=
  fderiv ℝ (fun x => (frameCover hn e (inIdentityChart S x)).val) (identityCoords S)

/-- Differential of the unitary action at the identity in the same chart. -/
def actionDerivative {n m : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (ρ : Representation n m) : Coord n →L[ℝ] Operator m :=
  fderiv ℝ (fun x => (ρ (inIdentityChart S x) : Operator m)) (identityCoords S)

def ExtendsClifford {n m : ℕ} (ρ : Representation n m) : Prop :=
  ∃ π : Cl n →ₐ[ℝ] End m, (∀ v, π (ι n v) = action n m v) ∧
    ∀ s, ((ρ s : Operator m) : End m) = π (spinVal s)

def CoverTangent : Prop :=
  ∀ {n : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A),
    Function.Injective (coverDerivative S) ∧
    Set.range (coverDerivative S) = {K : Mat n | Kᵀ = -K}

def Differential : Prop :=
  ∀ {n m : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (ρ : Representation n m), IsFrameEquiv e →
    ExtendsClifford ρ → SmoothInCoverCharts S ρ →
    ∀ x, actionDerivative S ρ x = bivector n m (coverDerivative S x)

def PlaneDerivative : Prop :=
  ∀ {n m : ℕ} (ρ : Representation n m), ExtendsClifford ρ →
    ∀ (p : Plane n) (lift : ℝ → SpinGroup n),
      (∀ t, spinVal (lift t) = Real.cos (t / 2) • (1 : Cl n) +
        Real.sin (t / 2) • (ι n (axis n p.val.1) * ι n (axis n p.val.2))) →
      HasDerivAt (fun t => (ρ (lift t) : Operator m))
        ((1 / 2 : ℝ) • (cOp n m (axis n p.val.1) * cOp n m (axis n p.val.2))) 0

def SkewAdjoint : Prop :=
  ∀ {n m : ℕ}, 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ K : Mat n, Kᵀ = -K → star (bivector n m K) = -bivector n m K

def Equivariance : Prop :=
  ∀ {n m : ℕ} {hn : 2 ≤ n} {e : FrameEquiv n} {A : FrameAtlas n}
    (S : CoverAtlas hn e A) (ρ : Representation n m), IsFrameEquiv e →
    ExtendsClifford ρ → SmoothInCoverCharts S ρ →
    ∀ (s : SpinGroup n) (K : Mat n), Kᵀ = -K →
      bivector n m ((frameCover hn e s).val * K * (frameCover hn e s⁻¹).val) =
        (ρ s : Operator m) * bivector n m K * (ρ s⁻¹ : Operator m)

def Bracket : Prop :=
  ∀ {n m : ℕ}, 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ K L : Mat n, Kᵀ = -K → Lᵀ = -L →
      bivector n m (K * L - L * K) =
        bivector n m K * bivector n m L - bivector n m L * bivector n m K

def CliffordCompatibility : Prop :=
  ∀ {n m : ℕ}, 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ (K : Mat n), Kᵀ = -K → ∀ v : V n,
      bivector n m K * cOp n m v - cOp n m v * bivector n m K =
        cOp n m (matrixEnd n K v)

end Geo0702.Spin.InfinitesimalSpec
