import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.FinitePrimeFiltration
import Mathlib.RingTheory.Length

namespace Specs.JointGeometry.GEO02.Filtration

open _root_.P103.Graded ModuleDefs GradedPieces

universe u v

/-- A prime filtration with homogeneous stages and shifted graded factors.
The last field compares the two quotient gradings by images of the original pieces. -/
structure GradedPrimeFiltration {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (G : NonnegativeGrading R) (U : ModuleGrading G M)
    extends CommutativeAlgebraNotes.PrimeFiltration R M where
  stage_homogeneous : ∀ i x, x ∈ stage i → ∀ j : ℤ,
    (DirectSum.decompose U.piece x j : M) ∈ stage i
  prime_homogeneous : ∀ i, (prime i).asIdeal.IsHomogeneous G.piece
  shift : Fin length → ℤ
  factor_graded : ∀ (i : Fin length) (j : ℤ) (z : R ⧸ (prime i).asIdeal),
    (∃ x : stage i.succ, (x : M) ∈ U.piece (j + shift i) ∧
      toPrimeFiltration.projection i x = z) ↔
    (∃ a ∈ G.piece j, Ideal.Quotient.mk (prime i).asIdeal a = z)

/-- The existence argument also works for a Noetherian nonnegatively graded ring. -/
def existsFiltrationType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (G : NonnegativeGrading R) (U : ModuleGrading G M),
    Nonempty (GradedPrimeFiltration G U)

/-- Length over the local ring of the localization at a prime. -/
noncomputable def localLength {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (q : PrimeSpectrum R) : ℕ∞ :=
  letI : Module (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl M) :=
    IsLocalizedModule.module q.asIdeal.primeCompl (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M)
  Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl M)

open scoped BigOperators Classical in
/-- At a prime of maximum support dimension the localized length is its number of factors. -/
def localLength_eq_countType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {M : Type v}
    [AddCommGroup M] [Module (Polynomial k n) M] [Module.Finite (Polynomial k n) M]
    (G : NonnegativeGrading (Polynomial k n)) (U : ModuleGrading G M)
    (F : GradedPrimeFiltration G U) (q : PrimeSpectrum (Polynomial k n)),
    q ∈ Module.support (Polynomial k n) M →
    ringKrullDim (Polynomial k n ⧸ q.asIdeal) = Module.supportDim (Polynomial k n) M →
    localLength (M := M) q = ∑ i : Fin F.length, (if F.prime i = q then 1 else 0 : ℕ∞)

end Specs.JointGeometry.GEO02.Filtration
