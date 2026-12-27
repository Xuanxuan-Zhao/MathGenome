import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_03
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic JointAnalysis.AN07
namespace JointAnalysis.AN11.LocalKernelSpec
open LocalSpec
universe u
variable {a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

def Represents (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E)
    {K : Compacts (Space a)} {L : Compacts (Space b)}
    (hK : (K : Set (Space a)) ⊆ X) (hL : (L : Set (Space b)) ⊆ Y)
    (T : Stage (productCompact K L) →L[ℂ] E) : Prop :=
  ∀ (x : Stage K) (y : Stage L) (φ : Stage (productCompact K L)),
    (∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2) →
    T φ = B (stageInclusion ℂ hK x) (stageInclusion ℂ hL y)

def existence : Prop :=
  ∀ {a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
    {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
    ∀ (Q : PeriodBox a) (R : PeriodBox b)
      (K : Compacts (Space a)) (L : Compacts (Space b))
      (hK : (K : Set (Space a)) ⊆ Q.region) (hL : (L : Set (Space b)) ⊆ R.region)
      (hQ : Q.region ≤ X) (hR : R.region ≤ Y),
    ∃ (T : Stage (productCompact K L) →L[ℂ] E)
      (H : Compacts (Space a)) (J : Compacts (Space b))
      (hH : (H : Set (Space a)) ⊆ Q.region) (hJ : (J : Set (Space b)) ⊆ R.region)
      (f : Lattice a → Stage H) (g : Lattice b → Stage J)
      (c : Lattice a × Lattice b → Stage (productCompact K L) →ₗ[ℂ] ℂ)
      (t : Lattice a × Lattice b → Stage (productCompact H J)),
      let s := fun φ (p : Lattice a × Lattice b) => c p φ •
        B (stageInclusion ℂ (hH.trans hQ) (f p.1)) (stageInclusion ℂ (hJ.trans hR) (g p.2))
      Represents B (hK.trans hQ) (hL.trans hR) T ∧
      (∀ p z, t p z = f p.1 (splitCoords a b z).1 * g p.2 (splitCoords a b z).2) ∧
      (∀ φ, Expands φ (fun p => c p φ • t p) ∧ HasSum (s φ) (T φ)) ∧
      ∀ q : Seminorm ℂ E, Continuous q → ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ,
        Summable (fun p => q (s φ p)) ∧ q (T φ) ≤ ∑' p, q (s φ p) ∧
        (∑' p, q (s φ p)) ≤ C * coordinateSupSeminorm ℂ (productCompact K L) m φ

def overlap : Prop :=
  ∀ {a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
    {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E]
    (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E)
    {K K' : Compacts (Space a)} {L L' : Compacts (Space b)}
    (hK : (K : Set (Space a)) ⊆ X) (hL : (L : Set (Space b)) ⊆ Y)
    (hK' : (K' : Set (Space a)) ⊆ X) (hL' : (L' : Set (Space b)) ⊆ Y)
    (T : Stage (productCompact K L) →L[ℂ] E) (T' : Stage (productCompact K' L') →L[ℂ] E),
    Represents B hK hL T → Represents B hK' hL' T' →
    ∀ (U : Opens (Space a)) (V : Opens (Space b)),
    (U : Set (Space a)) ⊆ K → (U : Set (Space a)) ⊆ K' →
    (V : Set (Space b)) ⊆ L → (V : Set (Space b)) ⊆ L' →
    ∀ (φ : Stage (productCompact K L)) (ψ : Stage (productCompact K' L')),
      (∀ z, φ z = ψ z) → tsupport φ ⊆ productOpen U V → T φ = T' ψ
end JointAnalysis.AN11.LocalKernelSpec
