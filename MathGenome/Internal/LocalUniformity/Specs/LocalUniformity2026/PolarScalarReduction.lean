import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarTaggedLayers

open scoped BigOperators

namespace LocalUniformity.PolarScalarReductionSpec

open PolarSpec InvPolySpec InvMultidegreeDataSpec InvSizeSpec InvPolarizeSpec

noncomputable section

universe u v w

/-- Vector cancellation with one model for all coordinate choices. -/
def VectorCancellationIn {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (kOut r n c D : ℕ) : Prop :=
  ∀ F : Fin n → Factor t r, (∀ i, (F i).Bounded A c) →
    (∀ i, (F i).kind ≠ .scalar) → productTensor F = 0 →
    CommonDegreeIn t kOut A D
      (fun (j : ∀ i, Fin (P.coordCount (F i).kind)) x => ∏ i, P.eval (F i) (j i) x)

def commonDegreeAffineStatement : Prop :=
  ∀ r t k C : ℕ, ∃ D : ℕ,
  ∀ {I : Type w} (A : ℝ) (f : I → (Fin 2 → ℝ) → ℂ) (a : AffineInput r),
    2 ≤ A → CommonDegreeIn t k A C f →
    (∀ i j, (rationalHeight (a.slope i j) : ℝ) ≤ Q A C) →
    CommonDegreeIn t k A D (fun j x => f j (a.eval x))

/-- The diagonal error from the chosen polarization at the ordinary index of
the proper-tag grid. -/
def DiagonalErrorIn {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) : Prop :=
  CommonDegreeIn t (t + 1) A C
    (fun j x => φ.eval x *
      conjugate (P.χ (QuotientGroup.mk (P.trajectory.eval (diagonal (t := t) x))) j))

def scalarInsertionStatement : Prop :=
  ∀ r t C c : ℕ, ∃ D : ℕ,
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
    (P : PolarizedTests φ η A C) (b : Bool) (f : Fin 2 → AffineForm r),
    2 ≤ A → DiagonalErrorIn P →
    (∀ i j, (rationalHeight ((f i).slope j) : ℝ) ≤ Q A c) →
    let s (x : Fin r → ℝ) := φ.eval (fun i => (f i).eval x)
    let Θ (x : Fin r → ℝ) := P.χ (QuotientGroup.mk
      (P.trajectory.eval (diagonal (t := t) (fun i => (f i).eval x))))
    let E (j : Fin P.m) (x : Fin r → ℝ) := withConj b (s x * conjugate (Θ x j))
    (P.m : ℝ) ≤ Q A C ∧ CommonDegreeIn t (t + 1) A D E ∧
      ∀ x, withConj b (s x) = ∑ j, E j x * withConj b (Θ x j)

def sumCommonDegreeStatement : Prop :=
  ∀ {I : Type w} [Fintype I] {t k r C countBound : ℕ} {A : ℝ},
    2 ≤ A → (Fintype.card I : ℝ) ≤ Q A countBound →
    ∀ {f : I → (Fin r → ℝ) → ℂ}, CommonDegreeIn t k A C f →
    CommonDegreeIn t k A (max countBound C + 1) (fun (_ : Unit) x => ∑ j, f j x)

/-- The exponent depends only on the structural parameters and the given exponents.
The resulting model is common to the full mixed family. -/
def scalarReductionStatement : Prop :=
  ∀ t r n C c D : ℕ, ∃ E : ℕ,
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
    (P : PolarizedTests φ η A C), 2 ≤ A →
    DiagonalErrorIn P → VectorCancellationIn P (t + 1) r n c D →
    CancellationIn P (t + 1) r n c E

end

end LocalUniformity.PolarScalarReductionSpec
