import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralOperations
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TangentialPush

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace A056.PolyhedralPush

variable {N q k : ℕ}

/-- Local finite closed polyhedral covers, expressed on compact sets.
Faces may be shared, and the affine expressions need only agree on the cell. -/
def PiecewiseAffine (f : E N → E q) : Prop :=
  ∀ K : Set (E N), IsCompact K → ∃ H : Set (E N × ℝ), H.Finite ∧
    ∀ x ∈ K, ∃ R ⊆ H, (∀ h ∈ R, ⟪h.1,x⟫ ≤ h.2) ∧
      ∃ (A : E N →L[ℝ] E q) (b : E q),
        EqOn f (fun y => b + A y) {y ∈ K | ∀ h ∈ R, ⟪h.1,y⟫ ≤ h.2}

def Adapted (f : E N → E q) (v : Fin (k+1) → E N) : Prop :=
  ∃ (A : E N →L[ℝ] E q) (b : E q),
    EqOn f (fun y => b + A y) (convexHull ℝ (range v))

namespace Spec

/-- Every chain admits a finite integral decomposition into adapted simplices. -/
def cut : Prop :=
  ∀ {N q k : ℕ} {f : E N → E q}, PiecewiseAffine f →
    ∀ {K : Set (E N)} {T : AmbientCurrent N k}, T ∈ polyhedralIn K k →
      T ∈ AddSubgroup.closure {S : AmbientCurrent N k | ∃ v : Fin (k+1) → E N,
        convexHull ℝ (range v) ⊆ K ∧ Adapted f v ∧ S = orderedSimplex v}

def simplex : Prop :=
  ∀ {N q k : ℕ} {f : E N → E q} {L : ℝ≥0}, LipschitzWith L f →
    ∀ v : Fin (k+1) → E N, Adapted f v →
      IsPushLimit (orderedSimplex v) f (orderedSimplex (f ∘ v)) ∧
      (∀ α : AmbientTest q k, orderedSimplex (f ∘ v) α =
        ∫ t in parameterSimplex k, α (f (simplexParam v t)) (simplexEdges (f ∘ v))
          ∂euclideanVolume k) ∧
      (¬ LinearIndependent ℝ (simplexEdges (f ∘ v)) → orderedSimplex (f ∘ v) = 0)

def push : Prop :=
  ∀ {N q : ℕ} {f : E N → E q} {L : ℝ≥0}, LipschitzWith L f → PiecewiseAffine f →
    ∃ P : ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain q m,
      (∀ (m : ℤ) (T : PolyhedralChain N m), IsPushLimit T.val f (P m T).val ∧
        polyhedralMass (P m T) ≤ ENNReal.ofReal (L : ℝ) ^ m.toNat * polyhedralMass T ∧
        currentSupport (P m T).val ⊆ f '' currentSupport T.val ∧
        ∀ B : PolyhedralChain N (m-1), B.val = currentBoundary T.val →
          (P (m-1) B).val = currentBoundary (P m T).val) ∧
      (∀ (k : ℕ) (v : Fin (k+1) → E N), Adapted f v →
        ∀ T : PolyhedralChain N k, T.val = orderedSimplex v →
          (P k T).val = orderedSimplex (f ∘ v)) ∧
      ∀ (m : ℤ) (T : PolyhedralChain N m) (S : AmbientCurrent q m), IsPushLimit T.val f S → (P m T).val = S

end Spec
end A056.PolyhedralPush
