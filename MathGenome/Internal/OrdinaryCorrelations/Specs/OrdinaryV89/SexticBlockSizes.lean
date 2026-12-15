import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace OrdinaryV89.SexticBlockSizes.Spec

open LocalUniformity.Eisenstein SexticSieveDefs.Spec
open scoped BigOperators

noncomputable section
open Classical

abbrev q (I : Ideal Integer) : ℝ := Nat.card (Integer ⧸ I)

def blockIndices (S : Set (Ideal Integer)) (B : ℝ) : Set (Fin 5 → ℕ) :=
  {k | ∃ b ∈ columnsValue S B, inBlockValue k b}

def dyadicPartition : Prop :=
  ∀ (S : Set (Ideal Integer)) (B : ℝ), 1 ≤ B →
    (∀ b ∈ columnsValue S B, ∃! k, inBlockValue k b) ∧
    (blockIndices S B).Finite ∧
    (Nat.card (blockIndices S B) : ℝ) ≤ (1 + Real.log B / Real.log 2) ^ 5

def supportedSeparation : Prop :=
  ∀ (b g : NonzeroIdeal), ∃! p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal,
    (∀ P, idealValuation P p.1 = (if g.val ≤ P then idealValuation P b else 0)) ∧
    (∀ P, idealValuation P p.2.1 =
      (if 2 ≤ idealValuation P b ∧ ¬ g.val ≤ P then idealValuation P b else 0)) ∧
    (∀ P, idealValuation P p.2.2 =
      (if idealValuation P b = 1 ∧ ¬ g.val ≤ P then 1 else 0)) ∧
    p.1.val = sharedPartValue b g.val ∧
    p.2.1.val = higherPartValue b g.val ∧
    p.2.2.val = linearPartValue b g.val ∧
    p.1.val * p.2.1.val * p.2.2.val = b.val

def linearScale (k : Fin 5 → ℕ) (d : NonzeroIdeal) : ℝ :=
  max 1 (2 ^ k 0 / q (componentValue d 0))

def higherScale (k : Fin 5 → ℕ) (d : NonzeroIdeal) : ℝ :=
  max 1 (∏ j ∈ Finset.univ.erase (0 : Fin 5), (2 : ℝ) ^ k j / q (componentValue d j))

/-- The scales depend only on the common dyadic block and the two shared patterns,
represented by their full prime-power ideals. -/
def blockSizes : Prop :=
  ∀ (S : Set (Ideal Integer)) (B : ℝ), 1 ≤ B →
  ∀ (k : Fin 5 → ℕ) (b b' : NonzeroIdeal),
    b ∈ columnsValue S B → b' ∈ columnsValue S B →
    inBlockValue k b → inBlockValue k b' →
    let g := commonRadicalValue b b'
    let U' := reducedScaleValue (blockScaleValue k) b b'
    let C : ℝ := conductorNormValue b b'
    (0 < q g ∧ 0 < U' ∧ 0 < q (differingRadicalValue b b') ∧
      q (differingRadicalValue b b') * U'^2 ≤ C ∧
      C ≤ 1024 * q (differingRadicalValue b b') * U'^2) ∧
    ∀ a ∈ ({b, b'} : Set NonzeroIdeal), ∀ d y x : NonzeroIdeal,
      d.val = sharedPartValue a g →
      y.val = higherPartValue a g →
      x.val = linearPartValue a g →
      let X := linearScale k d
      let Y := higherScale k d
      (X ≤ q x ∧ q x ≤ 2 * X) ∧
      (Y ≤ q (radicalValue y) ∧ q (radicalValue y) ≤ 16 * Y) ∧
      (U' ≤ X * Y ∧ X * Y ≤ 32 * U') ∧
      q g * X * Y^2 ≤ B ∧ q g * U'^2 ≤ X * B

def dualSizes : Prop :=
  ∀ (S : Set (Ideal Integer)) (A B : ℝ), 1 ≤ A → 1 ≤ B →
  ∀ (k : Fin 5 → ℕ) (b b' e : NonzeroIdeal),
    b ∈ columnsValue S B → b' ∈ columnsValue S B →
    inBlockValue k b → inBlockValue k b' → matchingRadicalValue b b' ≤ e.val →
    let g := commonRadicalValue b b'
    let U' := reducedScaleValue (blockScaleValue k) b b'
    let C : ℝ := conductorNormValue b b'
    let Z := dualScaleValue A (blockScaleValue k) b b' e
    (A / (q e.val * Real.sqrt C) ≤ A / U' ∧
      ∀ Φ f K, SexticIdeals.Spec.majorantValue Φ f K →
        ∀ h : Integer, RadialSpec.profile (fourier f) (A * normSquared (embedding h) / (C * q e.val)) ≠ 0 →
          normSquared (embedding h) ≤ 1024 * K * Z) ∧
    ∀ a ∈ ({b, b'} : Set NonzeroIdeal), ∀ d : NonzeroIdeal,
      d.val = sharedPartValue a g → Z ≤ linearScale k d * B / A

def higherPartsUpTo (Y : ℝ) : Set NonzeroIdeal :=
  {y | q (radicalValue y) ≤ Y ∧ ∀ P,
    idealValuation P y = 0 ∨ (2 ≤ idealValuation P y ∧ idealValuation P y < 6)}

def higherPartCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
    (higherPartsUpTo Y).Finite ∧
    (Nat.card (higherPartsUpTo Y) : ℝ) ≤ K * Y * Y ^ ε

/-- The data in a squared mass sum, with the other column's pattern represented
by its full prime-power ideal on the common radical. -/
abbrev MassIndex := NonzeroIdeal × NonzeroIdeal × NonzeroIdeal ×
  NonzeroIdeal × NonzeroIdeal × NonzeroIdeal

def groupedMass {family : Set NonzeroIdeal} (z : family → ℂ) (p : MassIndex) : ℝ :=
  let (g, d, other, e, t, y) := p
  if radicalValue d = g.val ∧ radicalValue other = g.val ∧ sixthPowerFreeValue other ∧ g.val ≤ e.val then
    coefficientMassValue family z g.val d.val y.val t.val
  else 0

def massBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (S : Set (Ideal Integer)) (B : ℝ), 1 ≤ B →
    ∀ (family : Set NonzeroIdeal), family ⊆ columnsValue S B →
    ∀ z : family → ℂ, 
      (Function.support (groupedMass z)).Finite ∧
      (∑ᶠ p : MassIndex, groupedMass z p) ≤ K * (2 * B) ^ ε * ∑ᶠ b : family, ‖z b‖^2

end

end OrdinaryV89.SexticBlockSizes.Spec
