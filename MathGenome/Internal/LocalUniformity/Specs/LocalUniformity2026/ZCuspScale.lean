import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Kub

namespace LocalUniformity.Eisenstein.ZCuspScaleSpec

open KubSpec

noncomputable section
open Classical

/-- The multiplicative monoid of primary Eisenstein integers. -/
def primaryElements : Submonoid Integer where
  carrier := {x | IsPrimary x}
  one_mem' := by
    change (1 : Integer) - 1 ∈ principal 3
    simp
  mul_mem' := by
    intro x y hx hy
    change x - 1 ∈ principal 3 at hx
    change y - 1 ∈ principal 3 at hy
    change x * y - 1 ∈ principal 3
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact (principal 3).add_mem ((principal 3).mul_mem_left x hy) hx

/-- Primary residues modulo the fourth power of the ramified prime.
All elements of this finite monoid are invertible. -/
def primaryResidues : Submonoid Residue := primaryElements.map reduce.toMonoidHom

def primaryResidue (x : Integer) (hx : IsPrimary x) : primaryResidues :=
  ⟨reduce x, x, hx, rfl⟩

abbrev Character := primaryResidues →* ℂˣ

/-- The weight in a translate, with its indicator and the original J removed. -/
def cuspFactor (g : Group) (ν : Character) (v : Row) : ℂ :=
  let w := rowMul v g⁻¹
  if h : IsPrimary (w 0) then
    (ν (primaryResidue (w 0) h) : ℂ) * W w / J v
  else 0

def cuspFactorType := Group → Character → Row → ℂ

def row (u : Integerˣ) (k : ℕ) (c D : Integer) : Row :=
  ![(u : Integer) * ramifiedInteger ^ k * c, D]

def residueStatement : Prop :=
  ∀ (g : Group) (ν : Character) (u : Integerˣ) (k : ℕ) (c D c₁ D₁ : Integer),
    IsPrimary c → IsPrimary c₁ → Primitive (row u k c D) → Primitive (row u k c₁ D₁) →
    reduce c = reduce c₁ → reduce D = reduce D₁ →
    cuspFactor g ν (row u k c D) = cuspFactor g ν (row u k c₁ D₁)

def periodicStatement : Prop :=
  ∀ (g : Group) (ν : Character) (u : Integerˣ) (k k₁ : ℕ) (c D c₁ D₁ : Integer),
    4 ≤ k → 4 ≤ k₁ → k % 3 = k₁ % 3 →
    IsPrimary c → IsPrimary c₁ → Primitive (row u k c D) → Primitive (row u k₁ c₁ D₁) →
    reduce c = reduce c₁ → reduce D = reduce D₁ →
    cuspFactor g ν (row u k c D) = cuspFactor g ν (row u k₁ c₁ D₁)

/-- A primitive lift may even keep the first component exactly equal to the
scaled first component. The second component is prescribed only modulo the level. -/
def scaledLiftStatement : Prop :=
  ∀ (u : Integerˣ) (k : ℕ) (c D β : Integer),
    IsPrimary c → IsPrimary β → Primitive (row u k c D) →
    ∃ D₁ : Integer, reduce D₁ = reduce (β * D) ∧ Primitive (row u k (β * c) D₁)

/-- Scaling on local data, evaluated at any primitive representative of the
scaled residues with the same unit and ramified valuation of the first entry. -/
def scalingStatement : Prop :=
  ∀ (g : Group) (ν : Character) (u : Integerˣ) (k : ℕ) (c D β : Integer)
    (hβ : IsPrimary β) (c₁ D₁ : Integer),
    IsPrimary c → IsPrimary c₁ → Primitive (row u k c D) → Primitive (row u k c₁ D₁) →
    reduce c₁ = reduce (β * c) → reduce D₁ = reduce (β * D) →
    cuspFactor g ν (row u k c₁ D₁) =
      (ν (primaryResidue β hβ) : ℂ) *
        cubicSymbol (primaryIdeal β) ((u : Integer) * ramifiedInteger ^ k) *
        cuspFactor g ν (row u k c D)

end

end LocalUniformity.Eisenstein.ZCuspScaleSpec
