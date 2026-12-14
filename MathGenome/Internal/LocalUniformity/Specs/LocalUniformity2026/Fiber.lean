import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.State
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Nat.Prime.Int

open MeasureTheory

namespace LocalUniformity.FiberSpec

universe u v
noncomputable section
set_option linter.checkUnivs false

variable {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold G k}
  {T : StateSpec.TranslatedGrids} {B : AdaptedIntegralBasis X d}
  {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence} {Q : ℕ}

def fullWindow (T : StateSpec.TranslatedGrids) : ShortInterval := ⟨0, T.N⟩

def localWindow (T : StateSpec.TranslatedGrids) (p : ↑T.labels) : ShortInterval :=
  ⟨-(T.r p : ℝ) / (p.val : ℝ), (T.N : ℝ) / (p.val : ℝ)⟩

/-- Common lattice data, with a count of right-decoration tables certified by
logarithmic coefficient residues as in Appendix A.3. -/
structure Cover (A : StateSpec.Family T B F a Q) where
  star : Subgroup G.G
  plus : Subgroup G.G
  starLattice : IsLattice star
  star_le : star ≤ X.lattice
  le_plus : X.lattice ≤ plus
  normal : (star.subgroupOf plus).Normal
  period : ℕ
  period_pos : 0 < period
  samples : ∀ p (m : ℤ), FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m ∈ plus
  periodic : ∀ p, NormalSublatticeSpec.HasPeriod star period
    (fun m : ℤ => FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m)
  modulus : ℕ
  modulus_pos : 0 < modulus
  code : ↑T.labels → (Fin (k + 1) → Fin d → ZMod modulus)
  decode : (Fin (k + 1) → Fin d → ZMod modulus) → (ℤ → G.G ⧸ star)
  decode_code : ∀ p m, decode (code p) m =
    QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℤ))

abbrev Intersection {A : StateSpec.Family T B F a Q} (L : Cover A) :=
  L.star.comap A.model.incl

abbrev Fibre {A : StateSpec.Family T B F a Q} (L : Cover A) :=
  A.K ⧸ (Intersection L).subgroupOf A.K

/-- Formula (6.3), where the fractional affine substitution is used only for
the smooth factor and the modular substitution only for the rational one. -/
def extension (A : StateSpec.Family T B F a Q) (L : Cover A)
    (ν : @Measure (Fibre L) (borel _)) (lift : A.model.Y.AdaptedPolynomial)
    (b : ↑T.labels → ℤ) (p : ↑T.labels) (n : ℤ) : ℂ :=
  letI : MeasurableSpace (Fibre L) := borel _
  A.c p * ∫ z, F (QuotientGroup.mk (
    FilteredLieGroup.AdaptedPolynomial.eval (A.E p) (((n : ℝ) - T.r p) / p.val) *
    A.model.incl (FilteredLieGroup.AdaptedPolynomial.eval lift (n : ℝ) * (z.out : A.model.H.G)) *
    FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (b p * (n - (T.r p : ℤ)) : ℤ))) ∂ν

def coverStatement : Prop :=
  ∀ s k, ∃ C : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {d M Q : ℕ}
    {X : FilteredNilmanifold G k} {T : StateSpec.TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence},
    G.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    ∀ A : StateSpec.Family T B F a Q, ∃ L : Cover A,
      L.period ≤ GridsSpec.budget d (M * A.denominator) C ∧
      L.modulus ^ (d * (k + 1)) ≤ GridsSpec.budget d (M * A.denominator) C

def extensionStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{u,v}} {k d Q : ℕ} {X : FilteredNilmanifold G k}
    {T : StateSpec.TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence},
    Continuous F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ (A : StateSpec.Family T B F a Q) (L : Cover A), (L.period : ℝ) < T.P →
    ∃ (ν : @Measure (Fibre L) (borel _)) (lift : A.model.Y.AdaptedPolynomial)
      (b : ↑T.labels → ℤ),
      StateSpec.FibreProbability (Intersection L) A.K ν ∧
      (∀ t, @QuotientGroup.mk' _ _ A.K A.normal
        (FilteredLieGroup.AdaptedPolynomial.eval lift t) = A.β t) ∧
      (∀ p, (p.val : ℤ) * b p ≡ 1 [ZMOD (L.period : ℤ)]) ∧
      (∀ p, sampleOn (localWindow T p)
        (StateSpec.averagedAtom A L.star L.plus L.samples ν p) ∈
          AtomSpec.closedAtomHull F (localWindow T p)) ∧
      (∀ p, sampleOn (fullWindow T) (extension A L ν lift b p) ∈
        AtomSpec.closedAtomHull F (fullWindow T)) ∧
      ∀ p m, extension A L ν lift b p ((T.r p : ℤ) + (p.val : ℤ) * m) =
        StateSpec.averagedAtom A L.star L.plus L.samples ν p m

/-- The extension depends on the middle polynomial only through its image in
the quotient by the normal subgroup. -/
def liftIndependentStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{u,v}} {k d Q : ℕ} {X : FilteredNilmanifold G k}
    {T : StateSpec.TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence},
    Continuous F → ∀ (A : StateSpec.Family T B F a Q) (L : Cover A)
      (ν : @Measure (Fibre L) (borel _)), StateSpec.FibreProbability (Intersection L) A.K ν →
      ∀ (lift₁ lift₂ : A.model.Y.AdaptedPolynomial),
        (∀ t, @QuotientGroup.mk' _ _ A.K A.normal (FilteredLieGroup.AdaptedPolynomial.eval lift₁ t) =
          @QuotientGroup.mk' _ _ A.K A.normal (FilteredLieGroup.AdaptedPolynomial.eval lift₂ t)) →
        ∀ b p n, extension A L ν lift₁ b p n = extension A L ν lift₂ b p n

/-- Internal sup-norm net at any reciprocal-integer accuracy, with an explicit
mesh count multiplied by the number of coefficient tables and affine residues. -/
def netStatement : Prop :=
  ∀ s k, ∃ C₁ C₂ : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {d M Q J : ℕ}
    {X : FilteredNilmanifold G k} {T : StateSpec.TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence},
    G.lowerCentral (s + 1) = ⊥ → 1 ≤ M → Q ≤ M → 1 ≤ J →
    (T.N : ℝ) ≤ T.V + 1 → 1 ≤ T.V → T.P ≤ T.V →
    ChartSpec.RationalBasis B.basis M → (∀ x, ‖F x‖ ≤ 1) →
    (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) →
    ∀ (A : StateSpec.Family T B F a Q) (L : Cover A)
      (ν : @Measure (Fibre L) (borel _)), StateSpec.FibreProbability (Intersection L) A.K ν →
      ∀ (lift : A.model.Y.AdaptedPolynomial) (b : ↑T.labels → ℤ),
      let H := M * ChainMetricSpec.budget d ((k + 2) * 2 ^ (k + 1) * M) C₁ * ChainMetricSpec.budget d M C₂
      let mesh := ⌈(1 + H) * (J : ℝ) * (M : ℝ) * (k + 2) ^ 2 * 2 ^ (k + 5)⌉₊
      ∃ R : Finset ↑T.labels,
        R.card ≤ (2 * M * mesh + 1) ^ (d * (k + 1) + 4) *
          L.modulus ^ (d * (k + 1)) * L.period ^ 2 ∧
        ∀ p, ∃ q ∈ R, ∀ n : ↑(fullWindow T).integers,
          ‖extension A L ν lift b p n - extension A L ν lift b q n‖ ≤ 1 / (J : ℝ)

def extensionType.{a,b} := type_of% @extension.{a,b}

end

end LocalUniformity.FiberSpec
