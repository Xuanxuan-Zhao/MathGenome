import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSpinForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureTrace

noncomputable section
namespace IndexGeometry.GEO12.SignatureWordModel
open Spin LocalSpinForms
variable {n : ℕ}

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Total (n : ℕ) := ∀ q : ℕ, AlternatingMap ℝ (X n) ℂ (Fin q)
def e (i : Fin n) : X n := Pi.single i 1

def coeff (u : Total n) (J : Finset (Fin n)) :=
  u J.card (e ∘ J.orderEmbOfFin rfl)

def scale (n : ℕ) : ℂ := (Real.sqrt (Fintype.card (Word n)) : ℂ)⁻¹

def transform (u : Total n) : Mat n :=
  scale n • ∑ J : Finset (Fin n), coeff u J • word J

def pairing (u v : Total n) : ℂ :=
  ∑ q : Fin (n+1), (q.val.factorial : ℂ)⁻¹ *
    ∑ t : Fin q.val → Fin n, u q.val (e ∘ t) * star (v q.val (e ∘ t))

def matrixPair (T S : Mat n) : ℂ := ∑ i, ∑ j, T i j * star (S i j)

def Action (i : Fin n) (u v : Total n) : Prop :=
  v 0 = -(u 1).curryLeft (e i) ∧
  ∀ p (t : Fin (p+1) → X n), v (p+1) t =
    (∑ j : Fin (p+1), ((-1:ℂ)^j.val * (t j i : ℂ)) *
      u p (t ∘ j.succAbove)) - u (p+2) (Fin.cons (e i) t)

def Chirality (k : ℕ) (u v : Total n) : Prop :=
  ∀ p q (h : p+q=n) (σ : Equiv.Perm (Fin n)),
    v q (fun j => e (σ (Fin.cast h (Fin.natAdd p j)))) =
      Complex.I^(2*k) * SignatureTrace.phase p * (Equiv.Perm.sign σ : ℤ) *
        u p (fun i => e (σ (Fin.cast h (Fin.castAdd q i))))

def Infinitesimal (A : Rotation n) (u v : Total n) : Prop :=
  ∀ q (t : Fin q → X n), v q t =
    -∑ j, u q (Function.update t j (A.mulVec (t j)))

def complexify (A : Rotation n) : Characteristic.Mat n :=
  Matrix.of fun i j => (A i j : ℂ)

structure IsModel (k : ℕ) (L : Total n ≃ₗ[ℂ] Mat n) : Prop where
  formula : ∀ u, L u = transform u
  unitary : ∀ u v, matrixPair (L u) (L v) = pairing u v
  action : ∀ i u v, Action i u v ↔ L v = generator n i * L u
  chirality : ∀ u v, Chirality k u v ↔ L v = volumeMatrix n * L u
  infinitesimal : ∀ A : Rotation n, (∀ i j, A i j = -A j i) → ∀ u v,
    Infinitesimal A u v ↔ L v = lift (complexify A) * L u - L u * lift (complexify A)

def Spec : Prop := ∀ k : ℕ, ∃ L : Total (2*(2*k)) ≃ₗ[ℂ] Mat (2*(2*k)), IsModel k L
end IndexGeometry.GEO12.SignatureWordModel
