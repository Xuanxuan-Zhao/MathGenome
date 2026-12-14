import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRadial

namespace LocalUniformity.Eisenstein.PairSpec

open CoeffSpec FixedSpec
open Classical
open scoped BigOperators

noncomputable section

/-- The two directions of the interchange, indexed by whether the initial
coefficient is (a). -/
def coefficient (forward : Bool) (I : NonzeroIdeal) : ℂ :=
  if forward then aValue I else (idealMobius I : ℂ)

def exponent (forward : Bool) : ℤ := if forward then 1 else -1

def pairing (b c : NonzeroIdeal) (j : ℤ) (k : Integer) : ℂ :=
  residueSymbolPower 6 b j k * star (residueSymbolPower 6 c j k)

def integralNorm (k : Integer) : ℝ := normSquared (embedding k)

/-- Evaluate the descended phase at a primary residue by lifting it to a good
ideal. The fixed-residue results ensure existence and independence of the lift
for an admissible modulus. -/
def phaseAt (S : Set (Ideal Integer)) {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (v : PrimaryResidues M hm) : ℂ :=
  letI : Nonempty NonzeroIdeal := ⟨⟨⊤, top_ne_bot⟩⟩
  GValue (Classical.epsilon (fun I : NonzeroIdeal => IsGood S I.val ∧ Represents I v))

def pairStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (b c C : NonzeroIdeal),
    Good moduli S b → Good moduli S c → Good moduli S C →
    Squarefree b → Squarefree c → Coprime b c → Coprime b C → Coprime c C →
    ∀ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      AdmissibleModulus moduli S M →
    ∀ (v u : PrimaryResidues M hm), Represents b v → Represents c u →
    ∀ (forward : Bool) (H : ℝ), 0 < H →
    ∀ (Φ : ℝ → ℂ) (f : SchwartzMap ℂ ℂ), (∀ z, f z = Φ (normSquared z)) →
      let B : ℝ := (idealNorm b : ℝ) * (idealNorm c : ℝ)
      let j := exponent forward
      let j' := exponent (!forward)
      coefficient forward b * star (coefficient forward c) *
          (∑' k : Integer, if principal k ⊔ C.val = ⊤ then
            pairing b c j k * Φ (integralNorm k / H) else 0) =
        ((H / Real.sqrt B : ℝ) : ℂ) *
          coefficient (!forward) b * star (coefficient (!forward) c) *
          phaseAt S (if forward then v / u else u / v) *
          (∑ᶠ e : NonzeroIdeal, if C.val ≤ e.val then
            ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
              pairing b c j (normalizedGenerator e) *
              (∑' h : Integer, pairing b c j' h *
                RadialSpec.profile (fourier f) (H * integralNorm h / (B * idealNorm e)))
            else 0)

/-- The dual zero frequency vanishes unless both column ideals are the unit
ideal, in which case its character factor is one. -/
def zeroFrequencyStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (b c : NonzeroIdeal),
    Good moduli S b → Good moduli S c → ∀ forward : Bool,
    pairing b c (exponent forward) 0 = if b.val = ⊤ ∧ c.val = ⊤ then 1 else 0

end

end LocalUniformity.Eisenstein.PairSpec
