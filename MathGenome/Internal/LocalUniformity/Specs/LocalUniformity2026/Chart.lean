import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RationalOps
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Basic

open scoped BigOperators Manifold commutatorElement

namespace LocalUniformity.ChartSpec

open LieAlgebrasAndRepresentations.NilpotentBCH

universe u v

noncomputable section

def logCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : N.G) : Fin d → ℝ :=
  fun i => b.repr (N.log g) i

def fromCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x : Fin d → ℝ) : N.Algebra :=
  ∑ i, x i • b i

def RationalBasis {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (M : ℕ) : Prop :=
  ∀ i j l : Fin d, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) M

/-- Each filtration layer is spanned by a subset of this basis. -/
def RespectsFiltration {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (F : FilteredLieGroup N k) : Prop :=
  ∀ j, ∃ I : Set (Fin d), F.lieLayer j = (Submodule.span ℝ (b '' I) : Set N.Algebra)

def eval {ι : Type} (p : MvPolynomial ι ℚ) (x : ι → ℝ) : ℝ :=
  MvPolynomial.eval₂ (Rat.castHom ℝ) x p

/-- A simultaneous coefficient and denominator bound, with the real sup norm
on the input and output boxes and its induced derivative operator norm. -/
def BoundedMap {ι : Type} [Fintype ι] (d M D C : ℕ)
    (f : (ι → ℝ) → Fin d → ℝ) : Prop :=
  let H := RationalOpsSpec.iteratedBudget d M C
  ∃ p : Fin d → MvPolynomial ι ℚ,
    (∀ j, (p j).totalDegree ≤ D) ∧
    (∀ j a, RationalOpsSpec.height ((p j).coeff a) ≤ H) ∧
    (∃ q : ℕ, 0 < q ∧ q ≤ H ∧ ∀ j a, ∃ z : ℤ, (p j).coeff a = (z : ℚ) / q) ∧
    (∀ x j, f x j = eval (p j) x) ∧
    ∀ x, ‖x‖ ≤ (M : ℝ) →
      ‖f x‖ ≤ (H : ℝ) ∧ ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ),
        HasFDerivAt f L x ∧ ‖L‖ ≤ (H : ℝ)

/-- The logarithmic coordinate group law uses the shared BCH expression. -/
def multiplicationStatement : Prop :=
  ∀ s, ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra), N.lowerCentral (s + 1) = ⊥ →
    1 ≤ M → RationalBasis b M →
    let X := fun (x : Fin 2 × Fin d → ℝ) => fromCoords b (fun i => x (0, i))
    let Y := fun (x : Fin 2 × Fin d → ℝ) => fromCoords b (fun i => x (1, i))
    BoundedMap d M D C (fun x => logCoords b (N.exp (X x) * N.exp (Y x))) ∧
    ∀ x j, logCoords b (N.exp (X x) * N.exp (Y x)) j =
      b.repr (BchPolynomialSpec.lawValue s (X x) (Y x)) j

def inversionStatement : Prop :=
  ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra), 1 ≤ M →
    BoundedMap d M D C (fun x => logCoords b (N.exp (fromCoords b x))⁻¹)

def adjointStatement : Prop :=
  ∀ s, ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra), N.lowerCentral (s + 1) = ⊥ →
    1 ≤ M → RationalBasis b M →
    let X := fun (x : Fin 2 × Fin d → ℝ) => fromCoords b (fun i => x (0, i))
    let Y := fun (x : Fin 2 × Fin d → ℝ) => fromCoords b (fun i => x (1, i))
    BoundedMap d M D C (fun x j =>
      b.repr (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
        (fun g : N.G => N.exp (X x) * g * (N.exp (X x))⁻¹) (1 : N.G) (Y x)) j)

def evalGroupWord {G : Type v} [Group G] {ι : Type} (f : ι → G) : Word ι → G
  | .letter i => f i
  | .bracket a b => ⁅evalGroupWord f a, evalGroupWord f b⁆

def lieBracketStatement : Prop :=
  ∀ r, ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (w : Word (Fin r)),
    w.length ≤ r → 1 ≤ M → RationalBasis b M →
    BoundedMap d M D C (fun (x : Fin r × Fin d → ℝ) j =>
      b.repr (w.eval (k := ℝ) (fun a => fromCoords b (fun i => x (a, i)))) j)

def groupBracketStatement : Prop :=
  ∀ s r, ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (w : Word (Fin r)),
    N.lowerCentral (s + 1) = ⊥ → w.length ≤ r → 1 ≤ M → RationalBasis b M →
    BoundedMap d M D C (fun (x : Fin r × Fin d → ℝ) =>
      logCoords b (evalGroupWord (fun a => N.exp (fromCoords b (fun i => x (a, i)))) w))

def coordinateChangesStatement : Prop :=
  ∀ s k, ∃ D C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → RationalBasis b M → RespectsFiltration b F →
    let toLog := fun x => logCoords b (orderedExponential (fun i => b i) x)
    ∃ toOrdered : (Fin d → ℝ) → Fin d → ℝ,
      Function.LeftInverse toOrdered toLog ∧ Function.RightInverse toOrdered toLog ∧
      BoundedMap d M D C toLog ∧ BoundedMap d M D C toOrdered ∧ toLog 0 = 0 ∧ toOrdered 0 = 0

/-- A rational change of basis, restriction to a subalgebra, or passage to a
quotient may be expressed by a lift and a projection for the bracket. -/
def transportStatement : Prop :=
  ∀ (N N' : NilpotentLieGroup.{u,v}) (d e M : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (b' : Module.Basis (Fin e) ℝ N'.Algebra)
    (lift : N'.Algebra →ₗ[ℝ] N.Algebra) (project : N.Algebra →ₗ[ℝ] N'.Algebra),
    1 ≤ M → RationalBasis b M →
    (∀ i j, RationalEntryHeightAtMost (b.repr (lift (b' i)) j) M) →
    (∀ j i, RationalEntryHeightAtMost (b'.repr (project (b j)) i) M) →
    (∀ x y, project ⁅lift x, lift y⁆ = ⁅x, y⁆) →
    RationalBasis b' (RationalOpsSpec.iteratedBudget d M 11)

end

end LocalUniformity.ChartSpec
