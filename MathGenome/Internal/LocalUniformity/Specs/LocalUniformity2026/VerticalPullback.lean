import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalModels
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalProduct
import Mathlib.Combinatorics.Pigeonhole

namespace LocalUniformity.VerticalPullbackSpec

universe u v

/-- Height in the fixed coordinates of the two original factors. -/
def ProductSubgroupHeight {H G : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ H.Algebra) (c : Module.Basis (Fin e) ℝ G.Algebra)
    (S : Subgroup (H.G × G.G)) (M : ℝ) : Prop :=
  ∃ (W : Submodule ℝ (H.Algebra × G.Algebra)) (j : ℕ)
      (a : Module.Basis (Fin j) ℝ W),
    (W : Set (H.Algebra × G.Algebra)) =
      (fun z : H.Algebra × G.Algebra => (H.exp z.1, G.exp z.2)) ⁻¹' (S : Set _) ∧
    (∀ i s, RationalEntryHeightAtMost (b.repr (a i : H.Algebra × G.Algebra).1 s) M) ∧
    (∀ i s, RationalEntryHeightAtMost (c.repr (a i : H.Algebra × G.Algebra).2 s) M)

open VerticalModelsSpec VerticalProductSpec

/-- Lifting the per-label factorization, with the bounds in the original variable. -/
def factorizationStatement : Prop :=
  ∀ {H G : NilpotentLieGroup.{u,v}} {k l d e m M : ℕ}
    {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
    {D : AdaptedIntegralBasis Y d} (B : AdaptedIntegralBasis X e)
    {K U V : Subgroup H.G} (Q : QuotientModel D U V M)
    (hk : k ≤ m) (hl : l ≤ m)
    (F : AdaptedIntegralBasis (productSpace Q.Z X hk hl) (Q.dim + e))
    (σ : Fin (Q.dim + e) ≃ (Fin Q.dim ⊕ Fin e)),
    (∀ z : (productGroup Q.R G).Algebra, ∀ i,
      F.basis.repr z (σ.symm i) =
        Sum.elim (fun j => Q.basis.basis.repr z.1 j) (fun j => B.basis.repr z.2 j) i) →
    1 ≤ M → U ≤ K →
    ∀ (S : Subgroup (Q.R.G × G.G)) (x : Q.R.G),
    x ∈ U.map Q.proj → x ≠ 1 → (x, 1) ∉ S →
    ∀ (f : Y.AdaptedPolynomial) (g : X.AdaptedPolynomial)
      (ε w ρ : ℝ → Q.R.G × G.G) (I : ShortInterval) (Ms Mr : ℝ),
    F.smoothOn ε I Ms → F.denominatorAtMost ρ Mr →
    (∀ t, w t ∈ S) →
    (∀ t, (Q.proj (FilteredLieGroup.AdaptedPolynomial.eval f t),
       FilteredLieGroup.AdaptedPolynomial.eval g t) = ε t * w t * ρ t) →
    let π : H.G × G.G →* Q.R.G × G.G := Q.proj.prodMap (MonoidHom.id G.G)
    let T := S.comap π
    ¬ K.prod (⊥ : Subgroup G.G) ≤ T ∧
    ∃ (ε₁ u₁ ρ₁ : ℝ → H.G) (ε₂ u₂ ρ₂ : ℝ → G.G),
      D.smoothOn ε₁ I ((d : ℝ) * M * Ms) ∧ B.smoothOn ε₂ I Ms ∧
      D.denominatorAtMost ρ₁ (((M ^ (d * d) : ℕ) : ℝ) * Mr) ∧
      B.denominatorAtMost ρ₂ Mr ∧
      Y.IsAdapted u₁ ∧ X.IsAdapted u₂ ∧
      (∀ t, (u₁ t, u₂ t) ∈ T) ∧
      ∀ t, (FilteredLieGroup.AdaptedPolynomial.eval f t,
        FilteredLieGroup.AdaptedPolynomial.eval g t) =
          (ε₁ t, ε₂ t) * (u₁ t, u₂ t) * (ρ₁ t, ρ₂ t)

/-- The exponential preimage, and each actual induced layer, have controlled bases. -/
def geometryStatement : Prop :=
  ∀ k l : ℕ, ∃ C : ℕ,
    ∀ {H G : NilpotentLieGroup.{u,v}} {d e m M : ℕ}
      {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
      (D : AdaptedIntegralBasis Y d) (B : AdaptedIntegralBasis X e)
      {U V : Subgroup H.G} (Q : QuotientModel D U V M)
      (hk : k ≤ m) (hl : l ≤ m)
      (F : AdaptedIntegralBasis (productSpace Q.Z X hk hl) (Q.dim + e))
      (σ : Fin (Q.dim + e) ≃ (Fin Q.dim ⊕ Fin e)),
    (∀ z : (productGroup Q.R G).Algebra, ∀ i,
      F.basis.repr z (σ.symm i) =
        Sum.elim (fun j => Q.basis.basis.repr z.1 j) (fun j => B.basis.repr z.2 j) i) →
    ∀ N : ℕ, 1 ≤ N → M ≤ N →
    ChartSpec.RationalBasis D.basis N → ChartSpec.RationalBasis B.basis N →
    ∀ S : Subgroup (Q.R.G × G.G), F.subgroupHeightAtMost S N →
    let T := S.comap (Q.proj.prodMap (MonoidHom.id G.G))
    ∀ i, let Tᵢ := T ⊓ (Y.layer i).prod (X.layer i)
         IsRationalSubgroup (Y.lattice.prod X.lattice) Tᵢ ∧
           ProductSubgroupHeight D.basis B.basis Tᵢ (GridsSpec.budget (d + e) N C)

/-- Encode each subgroup by one basis matrix padded to a square matrix. -/
def countStatement : Prop :=
  ∀ {H G : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ H.Algebra) (c : Module.Basis (Fin e) ℝ G.Algebra)
    (M : ℕ), 1 ≤ M →
    Nonempty ({S : Subgroup (H.G × G.G) // ProductSubgroupHeight b c S M} ↪
      (Fin (d + e) × Fin (d + e) → Fin (2 * M + 1) × Fin M))

end LocalUniformity.VerticalPullbackSpec
