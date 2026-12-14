import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graded

open scoped BigOperators

namespace LocalUniformity.PolarControlledQuotientSpec

open InvPolySpec InvMultidegreeDataSpec InvSizeSpec GridsSpec GradedSpec

noncomputable section

universe u v w

def descendObservableStatement.{a,b,c} : Prop :=
  ∀ {G : Type a} {K : Type b} {E : Type c} [Group G] [Group K]
    (π : G →* K), Function.Surjective π → ∀ (Γ : Subgroup G) (f : (G ⧸ Γ) → E),
    (∀ z : G, π z = 1 → ∀ x : G,
      f (QuotientGroup.mk (z * x)) = f (QuotientGroup.mk x)) →
    ∃ F : (K ⧸ Γ.map π) → E, ∀ x : G,
      F (QuotientGroup.mk (π x)) = f (QuotientGroup.mk x)

def projectTrajectoryDropStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {P : NilpotentLieGroup.{0,0}}
    {r t : ℕ} {L : Filtration N (totalDegreeSet r (t + 1))}
    {L' : Filtration P (totalDegreeSet r t)} (π : N.Algebra →ₗ[ℝ] P.Algebra),
    (∀ α, L.layer α ≤ (L'.layer α).comap π) → ∀ p : Trajectory L,
    ∃ p' : Trajectory L', ∀ x, p'.logPolynomial x = π (p.logPolynomial x)

def normProdSubStatement.{a} : Prop :=
  ∀ {I : Type a} (s : Finset I) (a b : I → ℂ) {M δ : ℝ},
    1 ≤ M → 0 ≤ δ →
    (∀ i ∈ s, ‖a i‖ ≤ M) → (∀ i ∈ s, ‖b i‖ ≤ M) →
    (∀ i ∈ s, ‖a i - b i‖ ≤ δ) →
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * M ^ s.card * δ

def descendProductRadialStatement.{a} : Prop :=
  ∀ {G : Type a} [Group G] {P : NilpotentLieGroup.{0,0}}
    {k d n : ℕ} {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (π : G →* P.G), Function.Surjective π →
    ∀ (N : Fin n → NilpotentLieGroup.{0,0}) (k' d' : Fin n → ℕ)
    (Y' : ∀ i, FilteredNilmanifold (N i) (k' i))
    (B' : ∀ i, AdaptedIntegralBasis (Y' i) (d' i))
    (f : ∀ i, (Y' i).Quotient → ℂ)
    (e : ∀ i, G →* (N i).G) (F : Y.Quotient → ℂ),
    (∀ x, F (QuotientGroup.mk (π x)) = ∏ i, f i (QuotientGroup.mk (e i x))) →
    ∀ {M L J H : ℝ}, 1 ≤ M → 0 ≤ L → 0 ≤ J → 0 < H →
    (∀ i x, ‖f i x‖ ≤ M) →
    (∀ i x y, ‖f i x - f i y‖ ≤ L * (B' i).quotientDistance x y) →
    (∀ i (g : (N i).G), ‖ChartSpec.logCoords (B' i).basis g‖ ≤ 1 →
      (B' i).stepCost 1 g ≤ J * ‖ChartSpec.logCoords (B' i).basis g‖) →
    ∀ (v : ∀ i : Fin n, Fin d → (N i).Algebra),
    (∀ i j, ‖(B' i).basis.equivFun (v i j)‖ ≤ H) →
    (∀ (j : Fin d) (δ : ℝ), ∃ u : G,
      π u = P.exp (δ • B.basis j) ∧ ∀ i, e i u = (N i).exp (δ • v i j)) →
    (∀ x, ‖F x‖ ≤ M ^ n) ∧
    ∀ x y, ‖F x - F y‖ ≤
      ((d : ℝ) * ((n : ℝ) * M ^ n * (L * (J * H)))) * B.quotientDistance x y

/-- Controlled rational linear subspaces in the fixed ambient coordinates. -/
def HasRationalBasis {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (S : Submodule ℝ E) (H : ℝ) : Prop :=
  ∃ (m : ℕ) (a : Module.Basis (Fin m) ℝ S),
    ∀ i j, RationalEntryHeightAtMost (b.repr (a i : E) j) H

/-- Realize the given ambient algebra with a common exponential grid and quotient by the
specified central ideal. For a product algebra the maps to the factors are its projections.
The ordinary ambient layers supply the metric and lattice geometry. The weighted layers
supply the filtration of the polynomial and are mapped exactly into the output filtration.
The observable family is quantified after the common geometry and trajectory are chosen. -/
def productQuotientStatement.{c} : Prop :=
  ∀ (s k K t r n C : ℕ), ∃ D : ℕ, ∀ (A : ℝ), 2 ≤ A →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [InvBCHSpec.RealLieBracket E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (S : ℕ → LieSubalgebra ℝ E)
    (G : Fin n → NilpotentLieGroup.{0,0}) (d' : Fin n → ℕ)
    (X : ∀ j, FilteredNilmanifold (G j) k) (B : ∀ j, AdaptedIntegralBasis (X j) (d' j))
    (e : ∀ j, E →ₗ⁅ℝ⁆ (G j).Algebra)
    (W : ℕ → Submodule ℝ E) (I : LieIdeal ℝ E)
    (p : MultiIndex r K → E),
    LieModule.lowerCentralSeries ℝ E E s = ⊥ →
    S 0 = ⊤ → S 1 = ⊤ → Antitone S → (∀ i, k < i → S i = ⊥) →
    (∀ i j z q, z ∈ S i → q ∈ S j → ⁅z,q⁆ ∈ S (i+j)) →
    ControlledCount A C d →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    (∀ i ≤ k, HasRationalBasis b (S i).toSubmodule (Q A C)) →
    (∀ j, (G j).lowerCentral (s+1) = ⊥ ∧ ControlledCount A C (d' j) ∧
      (B j).structureConstantsHeightAtMost (Q A C) ∧
      ∀ i l, RationalEntryHeightAtMost ((B j).basis.repr (e j (b i)) l) (Q A C)) →
    W 0 = ⊤ → Antitone W →
    (∀ i j z q, z ∈ W i → q ∈ W j → ⁅z,q⁆ ∈ W (i+j)) →
    (∀ i ≤ t, HasRationalBasis b (W i) (Q A C)) →
    HasRationalBasis b I.toSubmodule (Q A C) →
    (∀ z ∈ I, ∀ x : E, ⁅z,x⁆ = 0) →
    (∀ i, t < i → W i ≤ I.toSubmodule) →
    (∀ α, p α ∈ W (totalDegree α.val)) →
    ∃ (N P : NilpotentLieGroup.{0,0}) (a : E ≃ₗ⁅ℝ⁆ N.Algebra)
      (q : ℕ) (Y : FilteredNilmanifold N k) (Z : FilteredNilmanifold P k)
      (m : ℕ) (B₀ : AdaptedIntegralBasis Z m)
      (f : ∀ j, N.G →* (G j).G) (π : N.G →* P.G)
      (L : E →ₗ⁅ℝ⁆ P.Algebra) (J : P.Algebra →ₗ[ℝ] E)
      (F : Filtration P (totalDegreeSet r t)) (p' : Trajectory F),
      m ≤ d ∧ ControlledFiltration B₀ A D F ∧
      0 < q ∧ (q : ℝ) ≤ Q A D ∧
      (Y.lattice : Set N.G) = (fun z => N.exp (a (b.equivFun.symm z))) '' Grid d q ∧
      (∀ i z, a z ∈ Y.lieLayer i ↔ z ∈ S i) ∧
      Function.Surjective π ∧ Z.lattice = Y.lattice.map π ∧
      L.toLinearMap.ker = I.toSubmodule ∧ Function.RightInverse J L ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (J (B₀.basis i)) j) (Q A D)) ∧
      (∀ z, π (N.exp (a z)) = P.exp (L z)) ∧
      (∀ j z, f j (N.exp (a z)) = (G j).exp (e j z)) ∧
      (∀ j g, g ∈ Y.lattice → f j g ∈ (X j).lattice) ∧
      (∀ α, totalDegree α ≤ t → F.layer α = (W (totalDegree α)).map L.toLinearMap) ∧
      (∀ x, p'.logPolynomial x =
        L (∑ α : MultiIndex r K, monomial α.val x • p α)) ∧
      ∀ {U : Type c} (h : U → ∀ j, (X j).Quotient → ℂ),
        (∀ u j, ControlledObservable (B j) A C (h u j)) →
        (∀ u (z : I) (x : ∀ j, (G j).G),
          (∏ j, h u j (QuotientGroup.mk ((G j).exp (e j z.val) * x j))) =
            ∏ j, h u j (QuotientGroup.mk (x j))) →
        ∃ H : U → Z.Quotient → ℂ,
          (∀ u, ControlledObservable B₀ A D (H u)) ∧
          ∀ u g, H u (QuotientGroup.mk (π g)) = ∏ j, h u j (QuotientGroup.mk (f j g))

/-- Controlled descent for joint observables on the component quotients.
The invariance is imposed along the component image of the ambient group.
One choice of geometry works for every indexed family. -/
def jointQuotientStatement.{c} : Prop :=
  ∀ (s k K t r n C : ℕ), ∃ D : ℕ, ∀ (A : ℝ), 2 ≤ A →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [InvBCHSpec.RealLieBracket E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (S : ℕ → LieSubalgebra ℝ E)
    (G : Fin n → NilpotentLieGroup.{0,0}) (d' : Fin n → ℕ)
    (X : ∀ j, FilteredNilmanifold (G j) k) (B : ∀ j, AdaptedIntegralBasis (X j) (d' j))
    (e : ∀ j, E →ₗ⁅ℝ⁆ (G j).Algebra)
    (W : ℕ → Submodule ℝ E) (I : LieIdeal ℝ E)
    (p : MultiIndex r K → E),
    LieModule.lowerCentralSeries ℝ E E s = ⊥ →
    S 0 = ⊤ → S 1 = ⊤ → Antitone S → (∀ i, k < i → S i = ⊥) →
    (∀ i j z q, z ∈ S i → q ∈ S j → ⁅z,q⁆ ∈ S (i+j)) →
    ControlledCount A C d →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    (∀ i ≤ k, HasRationalBasis b (S i).toSubmodule (Q A C)) →
    (∀ j, (G j).lowerCentral (s+1) = ⊥ ∧ ControlledCount A C (d' j) ∧
      (B j).structureConstantsHeightAtMost (Q A C) ∧
      ∀ i l, RationalEntryHeightAtMost ((B j).basis.repr (e j (b i)) l) (Q A C)) →
    W 0 = ⊤ → Antitone W →
    (∀ i j z q, z ∈ W i → q ∈ W j → ⁅z,q⁆ ∈ W (i+j)) →
    (∀ i ≤ t, HasRationalBasis b (W i) (Q A C)) →
    HasRationalBasis b I.toSubmodule (Q A C) →
    (∀ z ∈ I, ∀ x : E, ⁅z,x⁆ = 0) →
    (∀ i, t < i → W i ≤ I.toSubmodule) →
    (∀ α, p α ∈ W (totalDegree α.val)) →
    ∃ (N P : NilpotentLieGroup.{0,0}) (a : E ≃ₗ⁅ℝ⁆ N.Algebra)
      (q : ℕ) (Y : FilteredNilmanifold N k) (Z : FilteredNilmanifold P k)
      (m : ℕ) (B₀ : AdaptedIntegralBasis Z m)
      (f : ∀ j, N.G →* (G j).G) (π : N.G →* P.G)
      (L : E →ₗ⁅ℝ⁆ P.Algebra) (J : P.Algebra →ₗ[ℝ] E)
      (F : Filtration P (totalDegreeSet r t)) (p' : Trajectory F),
      m ≤ d ∧ ControlledFiltration B₀ A D F ∧
      0 < q ∧ (q : ℝ) ≤ Q A D ∧
      (Y.lattice : Set N.G) = (fun z => N.exp (a (b.equivFun.symm z))) '' Grid d q ∧
      (∀ i z, a z ∈ Y.lieLayer i ↔ z ∈ S i) ∧
      Function.Surjective π ∧ Z.lattice = Y.lattice.map π ∧
      L.toLinearMap.ker = I.toSubmodule ∧ Function.RightInverse J L ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (J (B₀.basis i)) j) (Q A D)) ∧
      (∀ z, π (N.exp (a z)) = P.exp (L z)) ∧
      (∀ j z, f j (N.exp (a z)) = (G j).exp (e j z)) ∧
      (∀ j g, g ∈ Y.lattice → f j g ∈ (X j).lattice) ∧
      (∀ α, totalDegree α ≤ t → F.layer α = (W (totalDegree α)).map L.toLinearMap) ∧
      (∀ x, p'.logPolynomial x =
        L (∑ α : MultiIndex r K, monomial α.val x • p α)) ∧
      ∀ {U : Type c} (h : U → ((j : Fin n) → (X j).Quotient) → ℂ),
        (∀ u x, ‖h u x‖ ≤ Q A C) →
        (∀ u x y, ‖h u x - h u y‖ ≤ Q A C *
          ∑ j, (B j).quotientDistance (x j) (y j)) →
        (∀ u (z : I) (g : N.G),
          h u (fun j => QuotientGroup.mk ((G j).exp (e j z.val) * f j g)) =
            h u (fun j => QuotientGroup.mk (f j g))) →
        ∃ H : U → Z.Quotient → ℂ,
          (∀ u, ControlledObservable B₀ A D (H u)) ∧
          ∀ u g, H u (QuotientGroup.mk (π g)) = h u (fun j => QuotientGroup.mk (f j g))

end

end LocalUniformity.PolarControlledQuotientSpec
