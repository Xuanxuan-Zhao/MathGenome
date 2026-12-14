import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.NNReal.Defs

open scoped BigOperators

namespace LocalUniformity.CoefSpec

universe u v

noncomputable section

/-- A polynomial's inverse image under evaluation, for functions that are polynomial.
The values for other functions play no role. -/
def polynomialOf (f : ℝ → ℝ) : Polynomial ℝ :=
  Function.invFun (fun p : Polynomial ℝ => fun t : ℝ => p.eval t) f

/-- Maximum of one and the absolute coefficients after substitution by `H * t`. -/
def coefficientHeight {d : ℕ} (k : ℕ) (H : ℝ) (p : Fin d → Polynomial ℝ) : ℝ :=
  max 1 (↑(Finset.univ.sup (fun ji : Fin (k + 1) × Fin d =>
    Real.toNNReal |(p ji.2).coeff ji.1 * H ^ (ji.1 : ℕ)|)) : ℝ)

def logPolynomial {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin d) ℝ V) (P : N.Algebra →ₗ[ℝ] V)
    (f : ℝ → N.G) (l : Fin d) : Polynomial ℝ :=
  polynomialOf (fun t => b.repr (P (N.log (f t))) l)

def height {N : NilpotentLieGroup.{u,v}} {d : ℕ} (k : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H : ℝ) (f : ℝ → N.G) : ℝ :=
  coefficientHeight k H (logPolynomial b LinearMap.id f)

def heightType.{a,b} := type_of% @height.{a,b}

def productStatement : Prop :=
  ∀ k d : ℕ, ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}}
    (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (A H : ℝ),
    GridDSpec.ControlledModel X Λ b A → 0 < H →
    ∀ (a : ℕ) (ha : 0 < a), ∀ (f : Fin a → ℝ → N.G),
    (∀ i, X.IsAdapted (f i)) →
    height k b H (fun t => (List.ofFn fun i => f i t).prod) ≤
      (2 * A * a * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩) (fun i : Fin a =>
        height k b H (f i)))) ^ C

def inverseStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H : ℝ) (f : ℝ → N.G),
    0 < H → F.IsAdapted f → height k b H f⁻¹ = height k b H f

def dilationStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H s : ℝ) (f : ℝ → N.G),
    0 < H → F.IsAdapted f → height k b H (fun t => f (s * t)) ≤
      max 1 |s| ^ k * height k b H f

/-- Smoothness is measured in the fixed adapted basis, in the variable
`q * t / H - y` for the lifted window divided by `q`. -/
def liftedErrorStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} (F : FilteredLieGroup N k)
      (b : Module.Basis (Fin d) ℝ N.Algebra) (H B y M T q : ℝ) (E : ℝ → N.G),
      0 < H → 1 ≤ B → 0 ≤ M → |y| ≤ M → 0 < q → q ≤ 2 * T → F.IsAdapted E →
      (∃ c : Fin (k + 1) → Fin d → ℝ, (∀ j l, |c j l| ≤ B) ∧
        ∀ t l, b.repr (N.log (E t)) l =
          ∑ j : Fin (k + 1), (q * t / H - y) ^ (j : ℕ) * c j l) →
      height k b H E ≤ C * B * (1 + M + 2 * T) ^ k

/-- The two conclusions from the outer log grid, for a family of log-coordinate
polynomials in the ambient group or after projecting. -/
def GridCoefficientBounds {d : ℕ} (k b₀ m : ℕ) (p : Fin d → Polynomial ℝ) : Prop :=
  (∀ i ≤ k, ∀ l, ∃ z : ℤ,
    ((b₀ * k.factorial * m ^ i : ℕ) : ℝ) * (p l).coeff i = (z : ℝ)) ∧
  ∀ H M : ℝ, coefficientHeight k H p ≤ M →
    ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H →
    ∀ t l, (p l).eval t = (p l).eval 0

def ambientGridStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ),
    GridDSpec.ControlledModel X Λ b A →
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀ : ℝ) ≤ A ∧
      ∀ (m : ℕ) (f : ℝ → N.G), 0 < m →
        X.toFilteredLieGroup.OnGrid (m : ℝ) Λ f →
        GridCoefficientBounds k b₀ m (logPolynomial b LinearMap.id f) ∧
        (∀ H M : ℝ, height k b H f ≤ M →
          ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H → ∀ t, f t = f 0)

/-- Projecting the samples uses the actual image of the lattice. This applies
to any filtration quotient equipped with the corresponding bounded grids. -/
def quotientGridStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k e : ℕ}
    (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (I : LieIdeal ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I)) (A : ℝ),
    GridDSpec.QuotientLogGrids I b Λ A →
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀ : ℝ) ≤ A ∧
      ∀ (m : ℕ) (f : ℝ → N.G), 0 < m →
        F.OnGrid (m : ℝ) Λ f →
        GridCoefficientBounds k b₀ m (logPolynomial b I.mkQ f) ∧
        (∀ H M : ℝ, coefficientHeight k H (logPolynomial b I.mkQ f) ≤ M →
          ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H →
          ∀ t, I.mkQ (N.log (f t)) = I.mkQ (N.log (f 0)))


/-- An adapted basis gives quotient coordinates by retaining the coordinates
outside the filtration ideal. The ambient outer denominator works in all
these quotient coordinates. -/
def filtrationGridStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ),
    GridDSpec.ControlledModel X Λ b A →
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀ : ℝ) ≤ A ∧
      (∀ (m : ℕ) (f : ℝ → N.G), 0 < m →
        X.toFilteredLieGroup.OnGrid (m : ℝ) Λ f →
        GridCoefficientBounds k b₀ m (logPolynomial b LinearMap.id f)) ∧
      ∀ j : ℕ, ∃ (I : LieIdeal ℝ N.Algebra) (e : ℕ)
        (a : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I))
        (ι : Fin e ↪ Fin d),
        (I : Set N.Algebra) = X.toFilteredLieGroup.lieLayer j ∧
        (∀ x l, a.repr (I.mkQ x) l = b.repr x (ι l)) ∧
        ∀ (m : ℕ) (f : ℝ → N.G), 0 < m →
          X.toFilteredLieGroup.OnGrid (m : ℝ) Λ f →
          GridCoefficientBounds k b₀ m (logPolynomial a I.mkQ f) ∧
          (∀ H M : ℝ, coefficientHeight k H (logPolynomial a I.mkQ f) ≤ M →
            ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H →
            ∀ t, I.mkQ (N.log (f t)) = I.mkQ (N.log (f 0)))

end

end LocalUniformity.CoefSpec
