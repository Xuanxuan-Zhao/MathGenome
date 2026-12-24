import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.AddCircle.Real

namespace YeChenII.ClTorsionSpec

open ClFlatSpec

abbrev flatAffine_type :=
  (Λ : FullLattice) → ℕ → FlatTorus Λ → FlatTorus Λ → FlatTorus Λ

def flatAffine : flatAffine_type := fun _ n β u => n • u + β

abbrev flatAffine_holomorphic_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ) (β : FlatTorus Λ),
    FlatHolomorphicOn Λ Λ Set.univ (flatAffine Λ n β)

/-- Each affine lift has the stated complex derivative in translation coordinates. -/
abbrev flatAffine_lift_derivative_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ) (b : ℂ),
    (flatProjection Λ ∘ fun z : ℂ => (n : ℂ) * z + b) =
      flatAffine Λ n (flatProjection Λ b) ∘ flatProjection Λ ∧
    ∀ z : ℂ, HasDerivAt (fun w : ℂ => (n : ℂ) * w + b) (n : ℂ) z

abbrev flatAffine_surjective_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ), 0 < n → ∀ β : FlatTorus Λ,
    Function.Surjective (flatAffine Λ n β)

/-- In a lattice basis, the class of each integer coordinate divided by n
identifies the two-coordinate quotient with the n-torsion subgroup. -/
abbrev flatTorsion_coordinates_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier) (n : ℕ) [NeZero n],
    ∃ e : (Fin 2 → ZMod n) ≃+ (nsmulAddMonoidHom (α := FlatTorus Λ) n).ker,
      ∀ (k : Fin 2 → ZMod n) (i : Fin 2),
        flatBasisEquiv Λ b hb (e k : FlatTorus Λ) i = ZMod.toAddCircle (k i)

abbrev flatTorsion_card_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ), 0 < n → Nat.card (flatTorsion Λ n) = n ^ 2

abbrev flatAffine_fiber_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ) (β u : FlatTorus Λ),
    (flatAffine Λ n β) ⁻¹' {flatAffine Λ n β u} =
      (fun t => u + t) '' flatTorsion Λ n

abbrev flatAffine_fiber_card_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ), 0 < n → ∀ β v : FlatTorus Λ,
    Nat.card ((flatAffine Λ n β) ⁻¹' {v}) = n ^ 2

/-- Commutation with negation makes the affine map preserve sign orbits. -/
abbrev flatAffine_neg_type : Prop :=
  ∀ (Λ : FullLattice) (n : ℕ) (β : FlatTorus Λ), (2 : ℕ) • β = 0 →
    ∀ u : FlatTorus Λ, flatAffine Λ n β (-u) = -flatAffine Λ n β u

end YeChenII.ClTorsionSpec
