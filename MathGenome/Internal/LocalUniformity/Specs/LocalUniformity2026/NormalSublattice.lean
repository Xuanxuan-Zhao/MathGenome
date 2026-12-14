import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Word
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace LocalUniformity.NormalSublatticeSpec

universe u v

noncomputable section

open ChartSpec GridsSpec

/-- Periodicity of the right cosets on all integer samples. -/
def HasPeriod {G : Type v} [Group G] (L : Subgroup G) (P : ℕ) (g : ℤ → G) : Prop :=
  ∀ n : ℤ, QuotientGroup.mk (s := L) (g (n + (P : ℤ))) = QuotientGroup.mk (s := L) (g n)

def commonPeriodStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k)
    (L U : Subgroup N.G) (_ : L ≤ U),
    (L.subgroupOf U).Normal → Finite (U ⧸ L.subgroupOf U) →
    ∀ g : ℝ → N.G, F.OnGrid 1 U g →
      HasPeriod L (k.factorial * (L.subgroupOf U).index) (fun n : ℤ => g n)

/-- The coefficients in the logarithmic coordinates of the chosen basis
are integral multiples of the reciprocal of the common denominator. -/
def CoefficientGrid {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {F : FilteredLieGroup N k} (A : Module.Basis (Fin d) ℝ N.Algebra) (q : ℕ)
    (p : F.AdaptedPolynomial) : Prop :=
  ∀ j : Fin (k + 1), ∀ i : Fin d, ∃ z : ℤ,
    A.repr (p.coefficient j) i = (z : ℝ) / (q : ℝ)

def coverStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (A : Module.Basis (Fin d) ℝ N.Algebra),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → RationalBasis B.basis M →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (A i) j) M) →
      ∀ b : ℕ, 0 < b →
        let H := budget d (M * b) C
        ∃ (Ystar Yplus : FilteredNilmanifold N k)
          (Bstar : AdaptedIntegralBasis Ystar d) (Bplus : AdaptedIntegralBasis Yplus d),
          Ystar.toFilteredLieGroup = X.toFilteredLieGroup ∧
          Yplus.toFilteredLieGroup = X.toFilteredLieGroup ∧
          Ystar.lattice ≤ X.lattice ∧ X.lattice ≤ Yplus.lattice ∧
          let L := Ystar.lattice
          let U := Yplus.lattice
          let F := X.toFilteredLieGroup
          (L.subgroupOf U).Normal ∧ Finite (U ⧸ L.subgroupOf U) ∧
          (∀ x ∈ DenominatorGrid d b, expCoords B.basis x ∈ U ∧ expCoords A x ∈ U) ∧
          BoundedChange B.basis Bstar.basis H ∧ BoundedChange B.basis Bplus.basis H ∧
          BoundedChange A Bstar.basis H ∧ BoundedChange A Bplus.basis H ∧
          RationalBasis Bstar.basis H ∧ RationalBasis Bplus.basis H ∧
          (L.subgroupOf U).index ≤ H ∧ k.factorial * (L.subgroupOf U).index ≤ H ∧
          (∀ g : ℝ → N.G, F.OnGrid 1 U g →
            HasPeriod L (k.factorial * (L.subgroupOf U).index) (fun n : ℤ => g n)) ∧
          ∃ (E : Module.Basis (Fin d) ℝ N.Algebra) (m : ℕ),
            0 < m ∧ m ^ (d * (k + 1)) ≤ H ∧ BoundedChange B.basis E H ∧
            ∃ decode : (Fin (k + 1) → Fin d → ZMod m) → (ℤ → N.G ⧸ L),
              ∀ (p : F.AdaptedPolynomial),
                CoefficientGrid B.basis b p ∨ CoefficientGrid A b p →
                ∃ z : Fin (k + 1) → Fin d → ℤ,
                  (∀ j i, E.repr (p.coefficient j) i = (z j i : ℝ)) ∧
                  decode (fun j i => (z j i : ZMod m)) =
                    (fun n : ℤ => QuotientGroup.mk (s := L) (p.eval n))

end

end LocalUniformity.NormalSublatticeSpec
