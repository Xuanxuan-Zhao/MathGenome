import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NormalSublattice
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarBox
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ShiftedTest
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ChainMetric

open MeasureTheory

namespace LocalUniformity.StateSpec

universe u v
noncomputable section
set_option linter.checkUnivs false

/-- Labels and representatives in the translated interval of length `V`.
The local variable is `m` and the translated full variable is `r + p*m`. -/
structure TranslatedGrids where
  labels : Finset ℕ
  P : ℝ
  V : ℝ
  N : ℕ
  r : ↑labels → ℕ
  positiveP : 0 < P
  positiveV : 0 < V
  prime : ∀ p : ↑labels, p.val.Prime
  band : ∀ p : ↑labels, P ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ 2 * P
  residue : ∀ p : ↑labels, 1 ≤ r p ∧ r p ≤ p.val

def gridSubstitution (T : TranslatedGrids) (p : ↑T.labels) (m : ℝ) : ℝ :=
  (T.r p : ℝ) + (p.val : ℝ) * m

def gridWindow (T : TranslatedGrids) (p : ↑T.labels) (m : ℤ) : Prop :=
  1 ≤ (T.r p : ℤ) + (p.val : ℤ) * m ∧
    (T.r p : ℤ) + (p.val : ℤ) * m ≤ (T.N : ℤ)

variable {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold G k}

/-- A model of the connected rational subgroup with its own rational filtration.
The group homomorphism is its actual inclusion in the original group.
Both the subgroup and every filtration layer have bounded height in the original basis. -/
structure SubgroupModel (X : FilteredNilmanifold G k) (B : AdaptedIntegralBasis X d)
    (Q : ℕ) where
  H : NilpotentLieGroup.{u,v}
  Y : FilteredNilmanifold H k
  incl : H.G →* G.G
  embedding : Topology.IsEmbedding incl
  lattice_eq : Y.lattice = X.lattice.comap incl
  layer_le : ∀ i, (Y.layer i).map incl ≤ X.layer i
  height : B.subgroupHeightAtMost incl.range Q
  layer_height : ∀ i, B.subgroupHeightAtMost ((Y.layer i).map incl) Q

/-- A polynomial for the image filtration on `H/K`, specified by an adapted
lift. The logarithmic coefficients in each image layer admit lifts in that
layer of H. -/
def IsQuotientPolynomial {H : NilpotentLieGroup.{u,v}} (Y : FilteredLieGroup H k)
    (K : Subgroup H.G) [K.Normal] (β : ℝ → H.G ⧸ K) : Prop :=
  ∃ b : Y.AdaptedPolynomial, ∀ t, QuotientGroup.mk' K (b.eval t) = β t

/-- The image-of-an-adapted-lift representation is equivalent to using
adapted polynomials in the Lie group model of the image filtration. -/
def quotientPolynomialStatement : Prop :=
  ∀
    {H R : NilpotentLieGroup.{u,v}} {k : ℕ}
    (Y : FilteredLieGroup H k) (Z : FilteredLieGroup R k)
    (K : Subgroup H.G) [K.Normal] (f : R.G ≃* (H.G ⧸ K))
    (L : H.Algebra →ₗ[ℝ] R.Algebra) (J : R.Algebra →ₗ[ℝ] H.Algebra),
    (∀ x, f (R.exp (L x)) = QuotientGroup.mk' K (H.exp x)) →
    (∀ i x, x ∈ Y.lieLayer i → L x ∈ Z.lieLayer i) →
    (∀ i x, x ∈ Z.lieLayer i → J x ∈ Y.lieLayer i) →
    Function.RightInverse J L → ∀ β : ℝ → H.G ⧸ K,
    IsQuotientPolynomial Y K β ↔ Z.IsAdapted (fun t => f.symm (β t))

/-- The scalar and polynomial data of (6.1) for the array in local indices. -/
structure Family (T : TranslatedGrids) (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (a : ↑T.labels → IntegerSequence) (Q : ℕ) where
  model : SubgroupModel X B Q
  K : Subgroup model.H.G
  normal : K.Normal
  rationalK : IsRationalSubgroup model.Y.lattice K
  heightK : B.subgroupHeightAtMost (K.map model.incl) Q
  c : ↑T.labels → ℂ
  scalarBound : ∀ p, ‖c p‖ ≤ 1
  E : ↑T.labels → X.AdaptedPolynomial
  γ : ↑T.labels → X.AdaptedPolynomial
  h : ↑T.labels → model.Y.AdaptedPolynomial
  β : ℝ → model.H.G ⧸ K
  adaptedβ : @IsQuotientPolynomial _ _ model.Y.toFilteredLieGroup K normal β
  projects : ∀ p m,
    @QuotientGroup.mk' _ _ K normal ((FilteredLieGroup.AdaptedPolynomial.eval (h p)) m) = β (gridSubstitution T p m)
  smooth : ∀ p, B.smoothOn (FilteredLieGroup.AdaptedPolynomial.eval (E p)) ⟨0, T.V / T.P⟩ Q
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : denominator ≤ Q
  rationalγ : ∀ p, NormalSublatticeSpec.CoefficientGrid B.basis denominator (γ p)
  represents : ∀ p m, gridWindow T p m →
    a p m = c p * F (QuotientGroup.mk ((FilteredLieGroup.AdaptedPolynomial.eval (E p)) m *
      model.incl ((FilteredLieGroup.AdaptedPolynomial.eval (h p)) m) * (FilteredLieGroup.AdaptedPolynomial.eval (γ p)) m))

/-- Common over-lattice, normal sublattice and period from Appendix A.3. -/
def commonLatticesStatement : Prop :=
  ∀ s k, ∃ C : ℕ, ∀ (G : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold G k) (B : AdaptedIntegralBasis X d),
    G.lowerCentral (s+1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    ∀ b : ℕ, 0 < b →
    let Q := GridsSpec.budget d (M * b) C
    ∃ (Ystar Yplus : FilteredNilmanifold G k)
      (Bs : AdaptedIntegralBasis Ystar d) (Bp : AdaptedIntegralBasis Yplus d)
      (D : ℕ),
      Ystar.toFilteredLieGroup = X.toFilteredLieGroup ∧
      Yplus.toFilteredLieGroup = X.toFilteredLieGroup ∧
      Ystar.lattice ≤ X.lattice ∧ X.lattice ≤ Yplus.lattice ∧
      (Ystar.lattice.subgroupOf Yplus.lattice).Normal ∧
      Finite (Yplus.lattice ⧸ Ystar.lattice.subgroupOf Yplus.lattice) ∧
      (Ystar.lattice.subgroupOf Yplus.lattice).index ≤ Q ∧ 0 < D ∧ D ≤ Q ∧
      GridsSpec.BoundedChange B.basis Bs.basis Q ∧
      GridsSpec.BoundedChange B.basis Bp.basis Q ∧
      ChartSpec.RationalBasis Bs.basis Q ∧ ChartSpec.RationalBasis Bp.basis Q ∧
      ∀ γ : X.AdaptedPolynomial,
        NormalSublatticeSpec.CoefficientGrid B.basis b γ →
        (∀ m : ℤ, FilteredLieGroup.AdaptedPolynomial.eval γ m ∈ Yplus.lattice) ∧
        NormalSublatticeSpec.HasPeriod Ystar.lattice D (fun m : ℤ => FilteredLieGroup.AdaptedPolynomial.eval γ m)

/-- The map from the normal subgroup fibre over a representative. -/
def fibrePoint {H : Type v} [Group H] (Λ K : Subgroup H) (x : H)
    (z : K ⧸ Λ.subgroupOf K) : H ⧸ Λ :=
  QuotientGroup.mk (x * (z.out : H))

/-- Haar probability on the fibre is the invariant probability for the
intersection lattice, with its Borel measurable structure. -/
def FibreProbability {H : Type v} [Group H] [TopologicalSpace H] (Λ K : Subgroup H)
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _)) : Prop :=
  letI : MeasurableSpace (K ⧸ Λ.subgroupOf K) := borel _
  HaarBoxSpec.IsInvariantProbability (Λ.subgroupOf K) ν ∧
    ∀ ν', HaarBoxSpec.IsInvariantProbability (Λ.subgroupOf K) ν' → ν' = ν

def fibreIntegral {H : Type v} [Group H] [TopologicalSpace H] (Λ K : Subgroup H)
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _)) (A : H ⧸ Λ → ℂ) (x : H) : ℂ :=
  letI : MeasurableSpace (K ⧸ Λ.subgroupOf K) := borel _
  ∫ z, A (fibrePoint Λ K x z) ∂ν

def fibreAverage {H : Type v} [Group H] [TopologicalSpace H] (Λ K : Subgroup H)
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _)) (A : H ⧸ Λ → ℂ)
    (q : H ⧸ Λ) : ℂ :=
  fibreIntegral Λ K ν A q.out

def quotientAverage {H : Type v} [Group H] [TopologicalSpace H] (Λ K : Subgroup H)
    [K.Normal] (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _)) (A : H ⧸ Λ → ℂ)
    (q : (H ⧸ K) ⧸ Λ.map (QuotientGroup.mk' K)) : ℂ :=
  fibreIntegral Λ K ν A q.out.out

/-- Formula (6.2), on the local grid. -/
def averagedAtom {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence} {Q : ℕ}
    (A : Family T B F a Q) (Γstar Γplus : Subgroup G.G)
    (samples : ∀ p (m : ℤ), (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p)) m ∈ Γplus)
    (ν : @Measure (A.K ⧸ (Γstar.comap A.model.incl).subgroupOf A.K) (borel _))
    (p : ↑T.labels) (m : ℤ) : ℂ :=
  let Λ := Γstar.comap A.model.incl
  let y : Γplus := ⟨(FilteredLieGroup.AdaptedPolynomial.eval (A.γ p)) m, samples p m⟩
  A.c p * fibreAverage Λ A.K ν
    (ShiftedTestSpec.shiftedTest Λ X.lattice A.model.incl F ((FilteredLieGroup.AdaptedPolynomial.eval (A.E p)) m) y)
    (QuotientGroup.mk ((FilteredLieGroup.AdaptedPolynomial.eval (A.h p)) m))

def fibreRepresentativeStatement : Prop :=
  ∀ {H : Type v} [Group H] (Λ K : Subgroup H) (x : H) (z : K),
    fibrePoint Λ K x (QuotientGroup.mk z) = QuotientGroup.mk (x * (z : H))

def quotientRepresentativeStatement : Prop :=
  ∀ {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (Λ K : Subgroup H) [K.Normal]
    (ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _)), FibreProbability Λ K ν →
    ∀ (A : H ⧸ Λ → ℂ), Continuous A → ∀ x : H,
      fibreAverage Λ K ν A (QuotientGroup.mk x) = fibreIntegral Λ K ν A x ∧
      quotientAverage Λ K ν A (QuotientGroup.mk (QuotientGroup.mk' K x)) =
        fibreIntegral Λ K ν A x

def fibreProbabilityStatement : Prop :=
  ∀ {H : NilpotentLieGroup.{u,v}} {k : ℕ} (Y : FilteredNilmanifold H k)
    (K : Subgroup H.G), IsRationalSubgroup Y.lattice K →
    ∃ ν : @Measure (K ⧸ Y.lattice.subgroupOf K) (borel _), FibreProbability Y.lattice K ν

/-- Change to the actual intersection lattice while keeping the filtration. -/
def intersectionLatticeModelStatement : Prop :=
  ∀ {G H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H k)
    (j : H.G →* G.G), Y.lattice = X.lattice.comap j →
    ∀ Γstar : Subgroup G.G, Γstar ≤ X.lattice → IsLattice Γstar →
      ∃ Z : FilteredNilmanifold H k,
        Z.toFilteredLieGroup = Y.toFilteredLieGroup ∧ Z.lattice = Γstar.comap j

def intersectionFibreProbabilityStatement : Prop :=
  ∀ {G H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H k)
    (j : H.G →* G.G), Y.lattice = X.lattice.comap j →
    ∀ K : Subgroup H.G, IsRationalSubgroup Y.lattice K →
    ∀ Γstar : Subgroup G.G, Γstar ≤ X.lattice → IsLattice Γstar →
      let Λ := Γstar.comap j
      ∃ ν : @Measure (K ⧸ Λ.subgroupOf K) (borel _), FibreProbability Λ K ν

/-- On the grid, the averaged term uses the value of the single full polynomial
in the quotient, evaluated at the translated coordinate. -/
def averagedAtomQuotientStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold G k}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence} {Q : ℕ}
    (A : Family T B F a Q) (Γstar Γplus : Subgroup G.G)
    (samples : ∀ p (m : ℤ), FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m ∈ Γplus),
    Γstar ≤ X.lattice → X.lattice ≤ Γplus → (Γstar.subgroupOf Γplus).Normal →
    Continuous F →
    let Λ := Γstar.comap A.model.incl
    ∀ (ν : @Measure (A.K ⧸ Λ.subgroupOf A.K) (borel _)), FibreProbability Λ A.K ν →
    ∀ (p : ↑T.labels) (m : ℤ),
      letI := A.normal
      let Tm := ShiftedTestSpec.shiftedTest Λ X.lattice A.model.incl F
        (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m)
      averagedAtom A Γstar Γplus samples ν p m =
        A.c p * quotientAverage Λ A.K ν Tm (QuotientGroup.mk (A.β (gridSubstitution T p m)))

/-- The auxiliary fibre representative and the observable vary continuously. -/
def fibreContinuousStatement : Prop :=
  ∀ {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (Λ K : Subgroup H) (x : H), Continuous (fibrePoint Λ K x)

/-- Initial data use the full group, the trivial quotient, and identity
outer factors even when the grid polynomials are unrelated. Each initial layer
has height at most one, as its logarithms are spanned by a tail of the original basis. -/
def initialStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (T : TranslatedGrids) (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (a : ↑T.labels → IntegerSequence) (Q : ℕ), 1 ≤ Q →
    ∀ (c : ↑T.labels → ℂ) (g : ↑T.labels → X.AdaptedPolynomial),
    (∀ p, ‖c p‖ ≤ 1) →
    (∀ p m, gridWindow T p m → a p m = c p * AtomSpec.nilsequence F (g p) m) →
    ∃ A : Family T B F a Q,
      A.model.incl.range = ⊤ ∧ A.K = ⊤ ∧
      (∀ i, (A.model.Y.layer i).map A.model.incl = X.layer i) ∧
      (∀ p t, FilteredLieGroup.AdaptedPolynomial.eval (A.E p) t = 1) ∧
      (∀ p t, FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) t = 1)

/-- The fibre-average test retains the bound on the original observable.
Its Lipschitz bound on the intersection-lattice quotient is uniform
in the right decoration and in the points of the averaging fibre. -/
def averagedLipschitzStatement : Prop :=
  ∀ s t k l : ℕ, ∃ C D : ℕ,
    ∀ (G H : NilpotentLieGroup.{u,v}) (d e M : ℕ)
      (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H l)
      (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e),
      G.lowerCentral (s + 1) = ⊥ → H.lowerCentral (t + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis E.basis M →
      ∀ (Γstar Γplus : Subgroup G.G), Γstar ≤ X.lattice → X.lattice ≤ Γplus →
      (Γstar.subgroupOf Γplus).Normal →
      ∀ (j : H.G →* G.G) (J : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ)),
        ‖J‖ ≤ (M : ℝ) →
        (∀ x, ChartSpec.logCoords B.basis (j x) = J (ChartSpec.logCoords E.basis x)) →
        Y.lattice ≤ Γstar.comap j →
        ∀ (K : Subgroup H.G) [K.Normal]
          (ν : @Measure (K ⧸ Y.lattice.subgroupOf K) (borel _)),
          FibreProbability Y.lattice K ν →
        ∀ (a : G.G), ‖ChartSpec.logCoords B.basis a‖ ≤ (M : ℝ) →
        ∀ (F : X.Quotient → ℂ) (L : ℝ), 0 ≤ L →
        (∀ x, ‖F x‖ ≤ 1) →
        (∀ x z, ‖F x - F z‖ ≤ L * B.quotientDistance x z) →
        ∀ (y : Γplus),
          let A := ShiftedTestSpec.shiftedTest Y.lattice X.lattice j F a y
          let P := fibreAverage Y.lattice K ν A
          (∀ x, ‖P x‖ ≤ 1) ∧ ∀ x z,
            ‖P x - P z‖ ≤ L *
              (ChainMetricSpec.budget d M C * ChainMetricSpec.budget (e + d) M D) *
              E.quotientDistance x z

/-- A controlled logarithmic section gives the quotient metric estimate.
The formula on representatives fixes the function on the image-lattice quotient. -/
def quotientLipschitzStatement : Prop :=
  ∀ s t k l : ℕ, ∃ C D b : ℕ,
    ∀ (H R : NilpotentLieGroup.{u,v}) (e r M : ℕ)
      (Y : FilteredNilmanifold H k) (Z : FilteredNilmanifold R l)
      (E : AdaptedIntegralBasis Y e) (B : AdaptedIntegralBasis Z r),
      H.lowerCentral (s + 1) = ⊥ → R.lowerCentral (t + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis E.basis M → ChartSpec.RationalBasis B.basis M →
      ∀ (π : H.G →* R.G) (J : (Fin r → ℝ) →L[ℝ] (Fin e → ℝ))
        (σ : R.G → H.G), ‖J‖ ≤ (M : ℝ) → Function.RightInverse σ π →
        (∀ g, ChartSpec.logCoords E.basis (σ g) = J (ChartSpec.logCoords B.basis g)) →
        Y.lattice.map π = Z.lattice →
      ∀ (P : Y.Quotient → ℂ) (P₀ : Z.Quotient → ℂ) (L : ℝ), 0 ≤ L →
        (∀ x, ‖P x‖ ≤ 1) →
        (∀ x z, ‖P x - P z‖ ≤ L * E.quotientDistance x z) →
        (∀ x, P₀ (QuotientGroup.mk (π x)) = P (QuotientGroup.mk x)) →
        ∀ x z, ‖P₀ x - P₀ z‖ ≤
          (2 + L * ChainMetricSpec.budget e M C) *
            (1 + (M : ℝ) * ChainMetricSpec.budget r M D * (2 : ℝ)^b) *
            B.quotientDistance x z

/-- Obtain the representative formula and its quantitative bound on a realized
quotient by a rational ideal, with the image of the original lattice. -/
def quotientFromGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C C₁ D₁ b : ℕ,
    ∀ (H : NilpotentLieGroup.{u,v}) (e M : ℕ) (Y : FilteredNilmanifold H k)
      (E : AdaptedIntegralBasis Y e) (I : LieIdeal ℝ H.Algebra) (i : ℕ)
      (a : Module.Basis (Fin i) ℝ I),
      H.lowerCentral (s+1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis E.basis M →
      (∀ j l, RationalEntryHeightAtMost (E.basis.repr (a j : H.Algebra) l) M) →
    let H₀ := GridsSpec.budget e M C
    ∃ (K : Subgroup H.G) (_ : K.Normal),
      (K : Set H.G) = H.exp '' (I : Set H.Algebra) ∧
      ∃ (R : NilpotentLieGroup.{u,v}) (Z : FilteredNilmanifold R k) (r : ℕ)
        (B : AdaptedIntegralBasis Z r) (f : R.G ≃* (H.G ⧸ K)),
        r ≤ e ∧ Continuous f ∧ Continuous f.symm ∧
        Z.lattice.map f.toMonoidHom = Y.lattice.map (QuotientGroup.mk' K) ∧
        (∀ n, (Z.layer n).map f.toMonoidHom = (Y.layer n).map (QuotientGroup.mk' K)) ∧
        ChartSpec.RationalBasis B.basis H₀ ∧
        let V := max M (max H₀ (r^2 * H₀^2))
        ∀ (ν : @Measure (K ⧸ Y.lattice.subgroupOf K) (borel _)),
          FibreProbability Y.lattice K ν →
        ∀ (A : Y.Quotient → ℂ), Continuous A →
          let P := fibreAverage Y.lattice K ν A
          ∀ L : ℝ, 0 ≤ L →
            (∀ x, ‖P x‖ ≤ 1) →
            (∀ x z, ‖P x - P z‖ ≤ L * E.quotientDistance x z) →
            ∃ P₀ : Z.Quotient → ℂ,
              (∀ x, P₀ (QuotientGroup.mk (f.symm (QuotientGroup.mk' K x))) =
                    quotientAverage Y.lattice K ν A (QuotientGroup.mk (QuotientGroup.mk' K x))) ∧
              ∀ x z, ‖P₀ x - P₀ z‖ ≤
                (2 + L * ChainMetricSpec.budget e V C₁) *
                  (1 + (V : ℝ) * ChainMetricSpec.budget r V D₁ * (2 : ℝ)^b) *
                  B.quotientDistance x z

def gridSubstitutionType := type_of% @gridSubstitution
def gridWindowType := type_of% @gridWindow
def translatedGridsType := type_of% TranslatedGrids
def translatedGridsValue : translatedGridsType := TranslatedGrids
def subgroupModelType.{a,b} := type_of% @SubgroupModel.{a,b}
def subgroupModelValue.{a,b} : subgroupModelType.{a,b} := @SubgroupModel.{a,b}
def isQuotientPolynomialType.{a,b} := type_of% @IsQuotientPolynomial.{a,b}
def familyType.{a,b} := type_of% @Family.{a,b}
def familyValue.{a,b} : familyType.{a,b} := @Family.{a,b}
def fibrePointType.{a} := type_of% @fibrePoint.{a}
def fibreProbabilityType.{a} := type_of% @FibreProbability.{a}
def fibreIntegralType.{a} := type_of% @fibreIntegral.{a}
def fibreAverageType.{a} := type_of% @fibreAverage.{a}
def quotientAverageType.{a} := type_of% @quotientAverage.{a}
def averagedAtomType.{a,b} := type_of% @averagedAtom.{a,b}

end
end LocalUniformity.StateSpec
