import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData

open scoped BigOperators

namespace LocalUniformity.InvMultiSpec

open InvMultidegreeDataSpec InvPolySpec

noncomputable section

universe u v w

/-- The positive ordinary layers are sums over the total-degree tails.
The zeroth layer equals the first, so the ambient algebra of the resulting
filtration is the first layer. -/
def totalLayer {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    (L : Filtration N D) (i : ℕ) : Submodule ℝ N.Algebra :=
  ⨆ (α : Fin r → ℕ) (_ : α ∈ D.indices) (_ : max 1 i ≤ totalDegree α), L.layer α

/-- A variable is either fixed, or sent to a retained variable. Sending two
variables to the same retained variable identifies them. -/
def projectedIndex {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (α : Fin r → ℕ) (j : Fin t) : ℕ :=
  ∑ i : Fin r, if ρ i = some j then α i else 0

def substitute {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (c : Fin r → ℝ) (x : Fin t → ℝ) (i : Fin r) : ℝ :=
  (ρ i).elim (c i) x

/-- Fixing variables sums over their indices. Identifying variables groups
their indices by the sum, with downward closure in the new index. -/
def projectedLayer {N : NilpotentLieGroup.{u,v}} {r t : ℕ} {D : DegreeSet r}
    (L : Filtration N D) (ρ : Fin r → Option (Fin t))
    (β : Fin t → ℕ) : Submodule ℝ N.Algebra :=
  ⨆ (α : Fin r → ℕ) (_ : β ≤ projectedIndex ρ α), L.layer α

/-- Formation of the ordinary Lie filtration, including centrality of every
maximal multidegree layer against the first ordinary layer. -/
def totalLayersStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {r : ℕ} {D : DegreeSet r} (L : Filtration N D),
    totalLayer L 0 = totalLayer L 1 ∧
    Antitone (totalLayer L) ∧
    (∀ i, D.bound < i → totalLayer L i = ⊥) ∧
    (∀ i j X Y, X ∈ totalLayer L i → Y ∈ totalLayer L j →
      ⁅X, Y⁆ ∈ totalLayer L (i + j)) ∧
    (∀ α ∈ D.indices, 0 < totalDegree α → L.layer α ≤ totalLayer L (totalDegree α)) ∧
    ∀ α ∈ D.indices, (∀ β ∈ D.indices, α ≤ β → α = β) →
      ∀ X ∈ L.layer α, ∀ Y ∈ totalLayer L 1, ⁅X, Y⁆ = 0

/-- One projected filtration works for every choice of the fixed values,
without a size restriction on those values. A smaller degree bound may be
used whenever all projected indices satisfy it. -/
def reindexStatement.{a,b} : Prop :=
  ∀ r t K J C : ℕ, ∃ C' : ℕ,
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {D : DegreeSet r}
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
    (L : Filtration N D) (A : ℝ) (ρ : Fin r → Option (Fin t)),
    D.bound ≤ K → 2 ≤ A → ControlledFiltration B A C L →
    (∀ α ∈ D.indices, totalDegree (projectedIndex ρ α) ≤ J) →
    ∃ (D' : DegreeSet t) (L' : Filtration N D'),
      D'.bound = J ∧
      D'.indices = {β | ∃ α ∈ D.indices, β ≤ projectedIndex ρ α} ∧
      (∀ β, L'.layer β = projectedLayer L ρ β) ∧
      ControlledFiltration B A C' L' ∧ InvSizeSpec.Q A C ≤ InvSizeSpec.Q A C' ∧
      ∀ (p : Trajectory L) (c : Fin r → ℝ), ∃ p' : Trajectory L',
        ∀ x, p'.logPolynomial x = p.logPolynomial (substitute ρ c x)

/-- Quantitative reduction to the connected first-layer subgroup with its
actual intersection lattice. The embedding intertwines the exponential maps.
The normalized multidegree trajectory also gives an ordinary trajectory on
the subgroup, with the original total-degree bound. -/
def restrictTotalStatement.{a,b,c} : Prop :=
  ∀ r K s k C : ℕ, ∃ C' : ℕ,
  ∀ {N : NilpotentLieGroup.{a,b}} {D : DegreeSet r} {d : ℕ}
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
    (L : Filtration N D) (A : ℝ) {E : Type c} [NormedAddCommGroup E]
    (F : Test L M E),
    D.bound ≤ K → N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → F.IsControlled B A C →
    ∃ (H : Subgroup N.G) (P : NilpotentLieGroup.{a,b})
      (Y : FilteredNilmanifold P D.bound) (e : ℕ) (B' : AdaptedIntegralBasis Y e)
      (f : P.G ≃* H) (S : LieSubalgebra ℝ N.Algebra) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
      (a γ : N.G) (q : Trajectory L) (p : AdaptedPolynomial Y.toFilteredLieGroup r)
      (F' : Y.Quotient → E),
      (S : Set N.Algebra) = (totalLayer L 1 : Set N.Algebra) ∧
      (H : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      (∀ z, (f (P.exp z) : N.G) = N.exp (l z : N.Algebra)) ∧
      f.toMonoidHom '' (Y.lattice : Set P.G) = (M.lattice.subgroupOf H : Set H) ∧
      (∀ i z, z ∈ Y.lieLayer i ↔ (l z : N.Algebra) ∈ totalLayer L i) ∧
      e ≤ d ∧ InvSizeSpec.ControlledCount A C' e ∧
      B'.structureConstantsHeightAtMost (InvSizeSpec.Q A C') ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (B'.basis i) : N.Algebra) j)
        (InvSizeSpec.Q A C')) ∧
      γ ∈ M.lattice ∧ F.trajectory.eval 0 = a * γ ∧
      ‖ChartSpec.logCoords B.basis a‖ ≤ InvSizeSpec.Q A C' ∧
      B.chainDistance 1 a ≤ InvSizeSpec.Q A C' ∧
      q.logPolynomial 0 = 0 ∧
      (∀ x, q.eval x = a⁻¹ * F.trajectory.eval x * γ⁻¹) ∧
      (∀ α, (l (p.coefficient α) : N.Algebra) = q.coefficient α) ∧
      (∀ g : P.G, F' (QuotientGroup.mk g) = F.observable (QuotientGroup.mk (a * f g))) ∧
      ControlledObservable B' A C' F' ∧
      (∀ x, F' (QuotientGroup.mk (p.eval x)) = F.eval x) ∧
      ∀ (Z : N.Algebra), (∀ X : N.Algebra, ⁅Z, X⁆ = 0) → ∀ z : P.Algebra,
        (l z : N.Algebra) = Z →
        (∀ x : P.Algebra, ⁅z, x⁆ = 0) ∧
        (P.exp z ∈ Y.lattice ↔ N.exp Z ∈ M.lattice) ∧
        ∀ g : P.G, F' (QuotientGroup.mk (P.exp z * g)) =
          F.observable (N.exp Z • (QuotientGroup.mk (a * f g) : M.Quotient))

end

end LocalUniformity.InvMultiSpec
