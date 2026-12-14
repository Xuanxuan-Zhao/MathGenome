import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Kub
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace LocalUniformity.Eisenstein.ZSeriesSpec

open scoped Matrix ContDiff
open Hyperbolic
open KubSpec (Group Row Primitive rowMul level W ratio upperShear)
open Classical

noncomputable section

def reduceAt (m : Integer) : Integer →+* Integer ⧸ principal m :=
  Ideal.Quotient.mk (principal m)

theorem level_eq_nine : level = (9 : Integer) := by decide

def reduceThree : KubSpec.Residue →+* Integer ⧸ principal 3 :=
  Ideal.Quotient.lift (principal level) (reduceAt 3) <| by
    rw [level_eq_nine]
    rintro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr (show (3 : Integer) ∣ 9 from ⟨3, by decide⟩)))) hx

/-- The multiplicative monoid of residues congruent to one modulo three.
The exponent theorem makes every element invertible within this monoid. -/
def primaryResidues : Submonoid KubSpec.Residue where
  carrier := {r | reduceThree r = 1}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by
    change reduceThree (a * b) = 1
    change reduceThree a = 1 at ha
    change reduceThree b = 1 at hb
    rw [map_mul, ha, hb, mul_one]

abbrev Character := primaryResidues →* ℂˣ

def primaryClass (c : Integer) (hc : IsPrimary c) : primaryResidues :=
  ⟨KubSpec.reduce c, by
    change reduceAt 3 c = 1
    rw [← map_one (reduceAt 3), ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc⟩

def characterValue (ν : Character) (c : Integer) : ℂ :=
  if hc : IsPrimary c then (ν (primaryClass c hc) : ℂ) else 0

abbrev PrimaryPrime := {π : Integer // IsPrimary π ∧ Prime π}

def primeIdeal (π : PrimaryPrime) : NonzeroIdeal :=
  ⟨principal π.val, fun h => π.property.2.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩

def primeNorm (π : PrimaryPrime) : ℝ := idealNorm (primeIdeal π)

def criticalParameter : ℂ := 4 / 3

abbrev PrimitiveRow := {v : Row // Primitive v}
abbrev Weight := PrimitiveRow → ℂ
abbrev Series := Coordinates → ℂ → ℂ

def kernelTerm (v : PrimitiveRow) (p : Coordinates) (s : ℂ) : ℂ :=
  (rowHeight (embedding (v.val 0)) (embedding (v.val 1)) p : ℂ) ^ s

def eWeight (ν : Character) (v : PrimitiveRow) : ℂ :=
  characterValue ν (v.val 0) * W v.val

def uWeight (ν : Character) (π : PrimaryPrime) (v : PrimitiveRow) : ℂ :=
  eWeight ν v * cubicSymbol (primeIdeal π) (v.val 0)

def vWeight (ν : Character) (π : PrimaryPrime) (v : PrimitiveRow) : ℂ :=
  if π.val ∣ v.val 0 then
    eWeight ν v * (characterValue ν π.val)⁻¹ *
      (cubicSymbol (primeIdeal π) (v.val 1))⁻¹
  else 0

def summand (w : Weight) (s : ℂ) (v : PrimitiveRow) (p : Coordinates) : ℂ :=
  w v * kernelTerm v p s

def series (w : Weight) (p : Coordinates) (s : ℂ) : ℂ :=
  ∑' v, summand w s v p

def E (ν : Character) : Series := series (eWeight ν)

def U (ν : Character) (π : PrimaryPrime) : Series := series (uWeight ν π)

def V (ν : Character) (π : PrimaryPrime) : Series := series (vWeight ν π)

def integralAction (g : Group) : Coordinates → Coordinates :=
  action (g.val.map embedding)

def translate (t : Integer) (p : Coordinates) : Coordinates :=
  ![p 0 + (embedding t).re, p 1 + (embedding t).im, p 2]

def dilate (π : PrimaryPrime) (p : Coordinates) : Coordinates :=
  ![(embedding π.val * horizontal p).re, (embedding π.val * horizontal p).im,
    ‖embedding π.val‖ * p 2]

def rowResidue (m : Integer) (v : PrimitiveRow) : Fin 2 → Integer ⧸ principal m :=
  fun i => reduceAt m (v.val i)

abbrev ResidueRows (m : Integer) := Set.range (rowResidue m)

def residueRow (m : Integer) (v : PrimitiveRow) : ResidueRows m :=
  ⟨rowResidue m v, ⟨v, rfl⟩⟩

abbrev CubeRoot := rootsOfUnity 3 ℂ

def reducedGroup (m : Integer) : Group →*
    Matrix.SpecialLinearGroup (Fin 2) (Integer ⧸ principal m) :=
  Matrix.SpecialLinearGroup.map (reduceAt m)

def exponentStatement : Prop :=
  (∀ r : primaryResidues, r ^ 3 = 1) ∧ ∃ r : primaryResidues, r ≠ 1

/-- Locally summable bounds in space, including order zero, with
differentiation of the sum at every order. -/
def NormalSpatial (w : Weight) (s : ℂ) : Prop :=
  (∀ v, ContDiffOn ℝ ∞ (summand w s v) upper) ∧
  (∀ (K : Set Coordinates), IsCompact K → K ⊆ upper → ∀ n : ℕ,
    ∃ b : PrimitiveRow → ℝ, Summable b ∧
      ∀ v p, p ∈ K → ‖iteratedFDeriv ℝ n (summand w s v) p‖ ≤ b v) ∧
  ContDiffOn ℝ ∞ (fun p => series w p s) upper ∧
  ∀ (n : ℕ) (p : Coordinates), p ∈ upper →
    iteratedFDeriv ℝ n (fun q => series w q s) p =
      ∑' v, iteratedFDeriv ℝ n (summand w s v) p

/-- Uniform normal convergence on compact sets in both space and the spectral
half-plane, with all the stated derivatives taken only in space. -/
def UniformNormalSpatial (w : Weight) : Prop :=
  ∀ (K : Set Coordinates) (L : Set ℂ), IsCompact K → K ⊆ upper →
    IsCompact L → L ⊆ {s | 2 < s.re} → ∀ n : ℕ,
    ∃ b : PrimitiveRow → ℝ, Summable b ∧
      ∀ v p s, p ∈ K → s ∈ L → ‖iteratedFDeriv ℝ n (summand w s v) p‖ ≤ b v

def convergenceStatement : Prop :=
  (∀ (ν : Character) (s : ℂ), 2 < s.re →
    NormalSpatial (eWeight ν) s ∧
    ∀ π : PrimaryPrime, NormalSpatial (uWeight ν π) s ∧ NormalSpatial (vWeight ν π) s) ∧
  ∀ ν : Character, UniformNormalSpatial (eWeight ν) ∧
    ∀ π : PrimaryPrime, UniformNormalSpatial (uWeight ν π) ∧ UniformNormalSpatial (vWeight ν π)

def Eigenfunction (f : Series) (s : ℂ) : Prop :=
  ∀ p ∈ upper, laplacian (fun q => f q s) p = s * (2 - s) * f p s

def eigenvalueStatement : Prop :=
  ∀ (ν : Character) (s : ℂ), 2 < s.re →
    Eigenfunction (E ν) s ∧
    ∀ π : PrimaryPrime, Eigenfunction (U ν π) s ∧ Eigenfunction (V ν π) s

def PeriodicAtInfinity (f : Series) : Prop :=
  ∀ (s : ℂ), 2 < s.re → ∀ p ∈ upper, ∀ t : Integer, f (translate t p) s = f p s

def periodicityStatement : Prop :=
  ∀ ν : Character, PeriodicAtInfinity (E ν) ∧
    ∀ π : PrimaryPrime, PeriodicAtInfinity (U ν π) ∧ PeriodicAtInfinity (V ν π)

def dilationStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (s : ℂ), 2 < s.re → ∀ p ∈ upper,
    E ν (dilate π p) s =
      (primeNorm π : ℂ) ^ (s / 2) * V ν π p s +
      (primeNorm π : ℂ) ^ (-s / 2) * U ν π p s

/-- Encode the source's weighted substitutions by permutations of residue and
cube-root pairs. Pullback along the permutation acts on the function of
residues by the stated inverse-row substitution and the cubic multiplier. -/
def MonomialFormula (m : Integer)
    (ρ : Group →* Equiv.Perm (ResidueRows m × CubeRoot)) : Prop :=
  ∀ (g : Group) (v w : PrimitiveRow), w.val = rowMul v.val g⁻¹ →
    ∀ ζ : CubeRoot,
      (ρ g (residueRow m v, ζ)).1 = residueRow m w ∧
      (((ρ g (residueRow m v, ζ)).2 : ℂˣ) : ℂ) =
        (ζ.val : ℂ) * ratio v.val g⁻¹

def invariantStatement (m : Integer) (weights : Set Series) : Prop :=
  ∃ (ρ : Group →* Equiv.Perm (ResidueRows m × CubeRoot)) (H : Subgroup Group),
    MonomialFormula m ρ ∧ Finite (ResidueRows m) ∧
    H = ρ.ker ⊓ (reducedGroup m).ker ∧ H.Normal ∧ H.FiniteIndex ∧
    (∀ (t : Integer), m ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H) ∧
    ∀ f ∈ weights, ∀ g ∈ H, ∀ (s : ℂ), 2 < s.re →
      ∀ p ∈ upper, f (integralAction g p) s = f p s

def commonGroupStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime),
    invariantStatement (level * π.val) {E ν, U ν π, V ν π}

def baseGroupStatement : Prop :=
  ∀ ν : Character, invariantStatement level {E ν}

def criticalParameterType := ℂ
def eSeriesType := Character → Series
def auxiliarySeriesType := Character → PrimaryPrime → Series

end
end LocalUniformity.Eisenstein.ZSeriesSpec
