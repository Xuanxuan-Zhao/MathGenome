import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCuspScale
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZZeta

namespace LocalUniformity.Eisenstein.CuspSpec

open Hyperbolic
open KubSpec (Group Row Primitive rowMul level J W)
open ZSeriesSpec (Character PrimaryPrime PrimitiveRow Series reduceAt primeIdeal primeNorm
  characterValue integralAction criticalParameter)
open MeasureTheory
open scoped Matrix

noncomputable section
open Classical

/-- The base series uses level R, and the two auxiliary series use level Rπ. -/
inductive Family where
  | base
  | u (π : PrimaryPrime)
  | v (π : PrimaryPrime)

def modulus : Family → Integer
  | .base => level
  | .u π | .v π => level * π.val

def familySeries (ν : Character) : Family → Series
  | .base => ZSeriesSpec.E ν
  | .u π => ZSeriesSpec.U ν π
  | .v π => ZSeriesSpec.V ν π

def coordinatesAt (z : ℂ) (y : ℝ) : Coordinates := ![z.re, z.im, y]

/-- Parametrize the period cell by its two lattice generators, so that
integration over the unit square is integration against normalized area. -/
def mean (f : Series) (m : Integer) (g : Group) (y : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ico (0 : ℝ) 1, ∫ u in Set.Ico (0 : ℝ) 1,
    f (integralAction g (coordinatesAt
      (embedding m * ((t : ℂ) + (u : ℂ) * omega)) y)) s

def average (ν : Character) (f : Family) (g : Group) (y : ℝ) : ℂ → ℂ :=
  mean (familySeries ν f) (modulus f) g y

def extra (ν : Character) : Family → Row → ℂ
  | .base, _ => 1
  | .u π, w => cubicSymbol (primeIdeal π) (w 0)
  | .v π, w =>
      if π.val ∣ w 0 then (characterValue ν π.val)⁻¹ *
        (cubicSymbol (primeIdeal π) (w 1))⁻¹ else 0

def translatedWeight (ν : Character) (f : Family) (g : Group) (v : Row) : ℂ :=
  let w := rowMul v g⁻¹
  characterValue ν (w 0) * W w * extra ν f w

def constantCoefficient (ν : Character) (f : Family) (g : Group) : ℂ :=
  ∑' D : Integerˣ, translatedWeight ν f g ![0, (D : Integer)]

def elementNorm (a : Integer) : ℝ := normSquared (embedding a)

def planeFactor (y : ℝ) (s : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * (y : ℂ) ^ (2 - s) / ((Real.sqrt 3 : ℂ) * (s - 1))

def representative (m : Integer) (d : Integer ⧸ principal m) : Integer :=
  Function.surjInv Ideal.Quotient.mk_surjective d

def residueMean (m : Integer) (f : (Integer ⧸ principal m) → ℂ) : ℂ :=
  (∑' d, f d) / Nat.card (Integer ⧸ principal m)

/-- The two frozen representations of primary classes agree under inclusion. -/
def toSeriesResidues : ZCuspScaleSpec.primaryResidues →* ZSeriesSpec.primaryResidues where
  toFun r := ⟨r.val, by
    obtain ⟨c, hc, hr⟩ := r.property
    change KubSpec.reduce c = r.val at hr
    rw [← hr]
    exact (ZSeriesSpec.primaryClass c hc).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def cuspCharacter (ν : Character) : ZCuspScaleSpec.Character :=
  ν.comp toSeriesResidues

def unfoldedCoefficient (ν : Character) (f : Family) (g : Group) (C : Integer) : ℂ :=
  (∑' d : Integer ⧸ principal (C * modulus f),
    let D := representative (C * modulus f) d
    let v : Row := ![C, D]
    if Primitive v then J v * ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) v *
      extra ν f (rowMul v g⁻¹) else 0) / (elementNorm (modulus f) : ℂ)

def unfoldingStatement : Prop :=
  ∀ (ν : Character) (f : Family) (g : Group) (y : ℝ) (s : ℂ), 0 < y → 2 < s.re →
    average ν f g y s =
      constantCoefficient ν f g * (y : ℂ) ^ s +
      planeFactor y s * ∑' C : {C : Integer // C ≠ 0},
        (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val

/-- The value is taken on a primitive lift of the residue, with first
entry exactly uλ^k. The zero branch implements the ramified indicator. -/
def ramifiedValue (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (d : KubSpec.Residue) : ℂ :=
  if h : ∃ D : Integer, KubSpec.reduce D = d ∧ Primitive (ZCuspScaleSpec.row u k 1 D)
  then ZCuspScaleSpec.cuspFactor g (cuspCharacter ν)
    (ZCuspScaleSpec.row u k 1 (Classical.choose h))
  else 0

def ramifiedCoefficient (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ) : ℂ :=
  (3 : ℂ) ^ k * residueMean level (ramifiedValue ν g u k)

def primeMultiplier (ν : Character) (π : PrimaryPrime) (u : Integerˣ) (k : ℕ) : ℂ :=
  characterValue ν π.val * cubicSymbol (primeIdeal π) ((u : Integer) * ramifiedInteger ^ k)

def primeCoefficient (ν : Character) (π : PrimaryPrime) (f : Family) (g : Group)
    (u : Integerˣ) (k l : ℕ) : ℂ :=
  (primeNorm π : ℂ) ^ l * residueMean π.val (fun d =>
    let D := representative π.val d
    let v := ZCuspScaleSpec.row u k (π.val ^ l) D
    if l = 0 then extra ν f (rowMul v g⁻¹)
    else if d = 0 then 0
    else cubicSymbol (primeIdeal π) D ^ l * extra ν f (rowMul v g⁻¹))

def totient (b : Integer) : ℕ := Nat.card (Integer ⧸ principal b)ˣ

def cubeCoefficient (b : Integer) : ℂ :=
  if ∃ a : Integer, IsPrimary a ∧ b = a ^ 3 then (totient b : ℂ) else 0

def localCoefficientStatement : Prop :=
  ∀ (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ) (b : Integer),
    IsPrimary b →
    unfoldedCoefficient ν .base g ((u : Integer) * ramifiedInteger ^ k * b) =
      ramifiedCoefficient ν g u k * cubeCoefficient b ∧
    ∀ (π : PrimaryPrime) (l : ℕ), ¬ π.val ∣ b →
      ∀ (f : Family), f = .u π ∨ f = .v π →
        unfoldedCoefficient ν f g ((u : Integer) * ramifiedInteger ^ k * (π.val ^ l * b)) =
          ramifiedCoefficient ν g u k * primeMultiplier ν π u k ^ l *
            primeCoefficient ν π f g u k l * cubeCoefficient b

/-- The excluded ideals are exactly the ramified prime and, for U and V,
the chosen auxiliary prime. -/
def removed (f : Family) (P : ZZetaSpec.PrimeIdeal) : Prop :=
  P.val.val = principal ramifiedInteger ∨
    match f with
    | .base => False
    | .u π | .v π => P.val.val = principal π.val

def deletedZeta (f : Family) (s : ℂ) : ℂ :=
  ZZetaSpec.idealSeries (fun I => if ∀ P : ZZetaSpec.PrimeIdeal, removed f P →
    ¬ I.val ≤ P.val.val then 1 else 0) s

def allowedBase (f : Family) (b : Integer) : Prop :=
  IsPrimary b ∧ match f with
    | .base => True
    | .u π | .v π => ¬ π.val ∣ b

def eulerStatement : Prop :=
  ∀ (f : Family) (s : ℂ), (4 / 3 : ℝ) < s.re →
    (∑' b : {b : Integer // allowedBase f b},
      cubeCoefficient b.val * (elementNorm b.val : ℂ) ^ (-s)) =
      deletedZeta f (3 * s - 3) / deletedZeta f (3 * s - 2)

def primeSeries (ν : Character) (f : Family) (g : Group) (u : Integerˣ)
    (k : ℕ) (s : ℂ) : ℂ :=
  match f with
  | .base => 1
  | .u π | .v π => ∑' l : ℕ, (primeNorm π : ℂ) ^ (-s * l) *
      primeMultiplier ν π u k ^ l * primeCoefficient ν π f g u k l

def localSeries (ν : Character) (f : Family) (g : Group) (s : ℂ) : ℂ :=
  ∑' uk : Integerˣ × ℕ, (3 : ℂ) ^ (-s * uk.2) *
    ramifiedCoefficient ν g uk.1 uk.2 * primeSeries ν f g uk.1 uk.2 s

def factorizationStatement : Prop :=
  ∀ (ν : Character) (f : Family) (g : Group) (y : ℝ) (s : ℂ), 0 < y → 2 < s.re →
    average ν f g y s = constantCoefficient ν f g * (y : ℂ) ^ s +
      planeFactor y s * (deletedZeta f (3 * s - 3) / deletedZeta f (3 * s - 2)) *
        localSeries ν f g s

def residueComparisonStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (g : Group) (u : Integerˣ) (k : ℕ),
    primeSeries ν (.u π) g u k criticalParameter =
      ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        primeSeries ν (.v π) g u k criticalParameter

def continuationDomain : Set ℂ := ZZetaSpec.halfPlane (7 / 6)

/-- If the numerator vanishes at s*, the pole is removable. Its value
at s* is the residue in both the removable and the simple-pole cases. -/
def IsMeanNumerator (F N : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ N continuationDomain ∧
    ∀ s : ℂ, 2 < s.re → N s = (s - criticalParameter) * F s

def continuationStatement : Prop :=
  ∀ (ν : Character) (f : Family) (g : Group) (y : ℝ), 0 < y →
    ∃ N : ℂ → ℂ, IsMeanNumerator (average ν f g y) N

def nonzeroResidueStatement : Prop :=
  ∀ (ν : Character) (y : ℝ), 0 < y →
    ∃ N : ℂ → ℂ, IsMeanNumerator (average ν .base 1 y) N ∧ N criticalParameter ≠ 0

def regularCombinationStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (g : Group) (y : ℝ), 0 < y →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F continuationDomain ∧
      ∀ s : ℂ, 2 < s.re →
        F s = average ν (.u π) g y s -
          ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * average ν (.v π) g y s

end
end LocalUniformity.Eisenstein.CuspSpec
