import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ExteriorData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData

noncomputable section
namespace A056.ExteriorBoundsSpec

def comass_eq_norm : Prop :=
  ∀ {N : ℕ} {m : ℤ} (a : Covector N m), comass a = ‖a‖

def massNorm_eq_norm : Prop :=
  ∀ {N : ℕ} {m : ℤ} (ξ : ExteriorVector N m), massNorm ξ = ‖ξ‖

def comass_duality : Prop :=
  ∀ {N : ℕ} {m : ℤ} (a : Covector N m),
    comass a = sSup {t : ℝ | ∃ ξ : ExteriorVector N m, massNorm ξ ≤ 1 ∧ t = |ξ a|}

def unit_mass : Prop :=
  ∀ {N : ℕ} {m : ℤ} {ξ : ExteriorVector N m}, IsUnitSimple ξ → massNorm ξ = 1

def unit_frame : Prop :=
  ∀ {N k : ℕ} {ξ : ExteriorVector N k}, IsUnitSimple (m := k) ξ →
    ∃ (v : Fin k → E N) (s : ℝ), Orthonormal ℝ v ∧ |s| = 1 ∧ ξ = s • frameVector v

def orthonormal_unit : Prop :=
  ∀ {N k : ℕ} {v : Fin k → E N}, Orthonormal ℝ v →
    IsUnitSimple (m := k) (frameVector v)

def frame_isometry : Prop :=
  ∀ {N k : ℕ} {v : Fin k → E N}, Orthonormal ℝ v →
    ∃ i : E k →ₗᵢ[ℝ] E N, v = fun j => i (EuclideanSpace.basisFun (Fin k) ℝ j)

def image_length : Prop :=
  ∀ {N M k : ℕ} (A : E N →L[ℝ] E M) (i : E k →ₗᵢ[ℝ] E N) (s : ℝ), |s| = 1 →
    exteriorLength (m := k) (exteriorAction (m := k) A
      (s • frameVector (fun j => i (EuclideanSpace.basisFun (Fin k) ℝ j)))) =
      columnJacobian (A.comp i.toContinuousLinearMap)

def image_rank_loss : Prop :=
  ∀ {N M k : ℕ} (A : E N →L[ℝ] E M) (v : Fin k → E N),
    ¬ LinearIndependent ℝ (A ∘ v) → exteriorAction (m := k) A (frameVector v) = 0

def pullback_bound : Prop :=
  ∀ {N M : ℕ} {m : ℤ} (A : E N →L[ℝ] E M) (a : Covector M m),
    comass (m := m) (exteriorPullback A m a) ≤ ‖A‖ ^ m.toNat * comass a

def wedge_bound : Prop :=
  ∀ {N : ℕ} (m : ℤ) (l : E N →L[ℝ] ℝ) (b : Covector N (m-1)),
    comass (m := m) (wedgeOne m l b) ≤ ‖l‖ * comass (m := m-1) b

def contract_kernel : Prop :=
  ∀ {N k : ℕ} (l : E N →L[ℝ] ℝ) (v : Fin (k+1) → E N) (s : ℝ),
    Orthonormal ℝ v → |s| = 1 →
    ‖l.comp (Submodule.span ℝ (Set.range v)).subtypeL‖ = 1 →
    let η := contract (m := ↑(k+1)) l (s • frameVector v)
    IsUnitSimple (m := ↑(k+1 : ℕ) - 1) η ∧ massNorm (m := ↑(k+1 : ℕ) - 1) η = 1 ∧
    ∃ (w : Fin k → E N) (t : ℝ), Orthonormal ℝ w ∧ |t| = 1 ∧
      Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) ⊓ l.ker ∧
      ∀ b : Covector N (↑(k+1 : ℕ) - 1), η b = t * b (fun j => w (Fin.cast (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; rfl) j))

end A056.ExteriorBoundsSpec
