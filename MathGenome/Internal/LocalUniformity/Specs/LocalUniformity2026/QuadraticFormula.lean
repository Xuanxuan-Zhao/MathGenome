import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Eis

namespace LocalUniformity.Eisenstein.QuadraticSpec

noncomputable section

open scoped BigOperators

abbrev Residues (n : Integer) := Integer ⧸ principal n

def residue (n : Integer) : Integer →+* Residues n := Ideal.Quotient.mk (principal n)

def odd (c : Integer) : Prop := IsUnit (residue 2 c)

def gammaValue (c : Integer) : ℂ :=
  (‖embedding c‖ : ℂ)⁻¹ *
    ∑ᶠ x : Residues c, phase (embedding (Quotient.out x) ^ 2 / embedding c)

def reciprocityValue (a b : Integer) : ℂ :=
  gammaValue (a * b) / (gammaValue a * gammaValue b)

def fourTerm (c : Integer) : ℂ :=
  (1 + Complex.I ^ (-c.im) + Complex.I ^ c.re + Complex.I ^ (c.im - c.re)) / 2

def dualSum (c : Integer) : ℂ :=
  (∑ᶠ y : Residues 2, phase (-embedding c * embedding (Quotient.out y) ^ 2 / 4)) / 2

def gammaType := Integer → ℂ

def reciprocityType := Integer → Integer → ℂ

def phaseDescentStatement : Prop :=
  (∀ c : Integer, c ≠ 0 → ∀ x y : Integer, residue c x = residue c y →
    phase (embedding x ^ 2 / embedding c) = phase (embedding y ^ 2 / embedding c)) ∧
  (∀ c x y : Integer, residue 2 x = residue 2 y →
    phase (-embedding c * embedding x ^ 2 / 4) =
    phase (-embedding c * embedding y ^ 2 / 4))

def finiteIdentityStatement : Prop :=
  ∀ c : Integer, c ≠ 0 → odd c → gammaValue c = dualSum c

def closedFormStatement : Prop :=
  ∀ c : Integer, dualSum c = fourTerm c

def invarianceStatement : Prop :=
  (∀ c d : Integer, c ≠ 0 → d ≠ 0 → odd c → odd d →
    residue 4 c = residue 4 d → gammaValue c = gammaValue d) ∧
  (∀ c v : Integer, c ≠ 0 → odd c → odd v → gammaValue (c * v ^ 2) = gammaValue c)

/-- The four square classes are parametrized by the two Boolean exponents. -/
def classRep (e f : Bool) : Integer :=
  (if e then -1 else 1) * (if f then ramifiedInteger else 1)

def squareSubgroupStatement : Prop :=
  (∀ c : Integer, odd c ↔ IsUnit (residue 4 c)) ∧
  (∀ y : Residues (4 : Integer),
    (∃ u : Residues (4 : Integer), IsUnit u ∧ y = u ^ 2) ↔
    y ∈ ({1, residue 4 integralOmega, residue 4 (integralOmega ^ 2)} : Set (Residues 4)))

def squareClassesStatement : Prop :=
  ∀ u : Residues (4 : Integer), IsUnit u →
    ∃! ef : Bool × Bool, ∃ v : Residues (4 : Integer), IsUnit v ∧
      u = residue 4 (classRep ef.1 ef.2) * v ^ 2

def tableStatement : Prop :=
  gammaValue 1 = 1 ∧ gammaValue (-1) = 1 ∧
    gammaValue ramifiedInteger = Complex.I ∧ gammaValue (-ramifiedInteger) = -Complex.I

def reciprocityExponentStatement : Prop :=
  ∀ e f g h : Bool,
    reciprocityValue (classRep e f) (classRep g h) =
      (-1 : ℂ) ^ (e.toNat * h.toNat + f.toNat * g.toNat + f.toNat * h.toNat)

def normStatement : Prop :=
  ∀ c : Integer, c ≠ 0 → odd c → ‖gammaValue c‖ = 1

/-- Multiplicativity and symmetry on odd lifts, with descent through squares
in both variables. Together with invariance modulo four this expresses the
bicharacter on the square-class group. -/
def bicharacterStatement : Prop :=
  (∀ a b : Integer, odd a → odd b →
    reciprocityValue a b ∈ ({1, -1} : Set ℂ) ∧
    reciprocityValue a b = reciprocityValue b a) ∧
  (∀ a b c : Integer, odd a → odd b → odd c →
    reciprocityValue (a * b) c = reciprocityValue a c * reciprocityValue b c ∧
    reciprocityValue a (b * c) = reciprocityValue a b * reciprocityValue a c) ∧
  (∀ a b v : Integer, odd a → odd b → odd v →
    reciprocityValue (a * v ^ 2) b = reciprocityValue a b ∧
    reciprocityValue a (b * v ^ 2) = reciprocityValue a b)

end
end LocalUniformity.Eisenstein.QuadraticSpec
