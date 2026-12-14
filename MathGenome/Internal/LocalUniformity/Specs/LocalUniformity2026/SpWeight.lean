import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Congruences
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter
open scoped Asymptotics BigOperators

namespace LocalUniformity.SpWeightSpec

noncomputable section

universe w

/-- A long interval has both endpoints on the positive side and a length of scale
`X (log X)^{O(1)}`. The divisor counting estimate is uniform in its left endpoint. -/
def IsLongInterval {ι : Type w} (l : Filter ι) (X : ι → ℝ)
    (J : ι → ShortInterval) : Prop :=
  SpScaleSpec.IsLogarithmicScale l X (fun i => (J i).length) ∧
    ∀ᶠ i in l, 0 ≤ (J i).v

def weightMoment (J : ShortInterval) (W : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ n ∈ J.integers, (SpecdefSpec.intervalWeight W n) ^ m) / J.length

/-- The three independent factors from §8. An absent second band contributes one. -/
def weightFactor (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ) (b B : ℝ)
    (second : Option (ℝ × ℝ)) (k : Fin 3) (n : ℕ) : ℝ :=
  if k = 0 then SpecdefSpec.initialWeight P ν s n
  else if k = 1 then SpecdefSpec.logPrimeBandWeight X b B n
  else match second with
    | none => 1
    | some (b', B') => SpecdefSpec.logPrimeBandWeight X b' B' n

def subproduct (k : Finset (Fin 3)) (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ) (b B : ℝ)
    (second : Option (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ∏ i ∈ k, weightFactor X P ν s b B second i n

def harmonicMassStatement : Prop :=
  ∀ b B : ℝ, 0 < b → b < B →
    (fun X : ℝ => harmonicMass (SpecdefSpec.logPrimeBand X b B) -
        Real.log (B / b)) =O[atTop] (fun X => (Real.log (SpScaleSpec.L X))⁻¹)

def tupleMeanStatement : Prop := by
  classical
  exact
    ∀ {ι : Type w} (l : Filter ι) (X : ι → ℝ) (J : ι → ShortInterval)
      (r : ℕ) (d : ι → Fin r → ℕ) (a : ι → Fin r → ℤ),
      Tendsto X l atTop →
      SpScaleSpec.IsLogarithmicScale l X (fun i => (J i).length) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ j, 0 < d i j ∧
        (d i j : ℝ) ≤ (SpScaleSpec.L (X i)) ^ K) →
      ∀ ε : ℝ, 0 < ε →
      (fun i =>
        (∑ n ∈ (J i).integers, CongruenceSpec.divisorWeight Finset.univ (d i) (a i) n) /
          (J i).length -
          (if CongruenceSpec.Compatible Finset.univ (d i) (a i) then
            (∏ j, (d i j : ℝ)) / ((Finset.univ.lcm (d i) : ℕ) : ℝ) else 0)) =O[l]
        (fun i => X i ^ (-1 + ε))

def longMeanStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P : ι → ℝ) (ν : ι → ℕ → ℝ)
    (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (J : ι → ShortInterval),
    Tendsto X l atTop → SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
    IsLongInterval l X J → ∀ k : Finset (Fin 3), ∀ ε : ℝ, 0 < ε →
    (fun i => weightMoment (J i) (subproduct k (X i) (P i) (ν i) s b B second) 1 - 1)
      =O[l] (fun i => X i ^ (-1 + ε))

def longMomentsStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P : ι → ℝ) (ν : ι → ℕ → ℝ)
    (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (J : ι → ShortInterval),
    Tendsto X l atTop → SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
    IsLongInterval l X J → ∀ k : Finset (Fin 3), ∀ m : ℕ, 0 < m →
    SpScaleSpec.IsSubpowerBound l X
      (fun i => weightMoment (J i) (subproduct k (X i) (P i) (ν i) s b B second) m)

/-- A fixed finite collection of independent prime draw laws, including a second
band with a general probability law of individually subpower harmonic size. -/
def generalMomentsStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X : ι → ℝ) (J : ι → ShortInterval)
    (r : ℕ) (S : ι → Fin r → Finset ℕ) (ν : ι → Fin r → ℕ → ℝ) (s : Fin r → ℕ),
    Tendsto X l atTop → IsLongInterval l X J →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ k, IsProbabilityWeight (S i k) (ν i k) ∧
      ∀ p ∈ S i k, p.Prime ∧ (p : ℝ) ≤ (SpScaleSpec.L (X i)) ^ K) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ k, ∀ p ∈ S i k, (p : ℝ) * ν i k p ≤ C * (SpScaleSpec.L (X i)) ^ ε) →
    ∀ m : ℕ, 0 < m → SpScaleSpec.IsSubpowerBound l X
      (fun i => weightMoment (J i) (fun n => ∏ k, primeDrawWeight (S i k) (ν i k) (s k) n) m)

def centeredGowers (W : ℕ → ℝ) (j : ℕ) (x ell : ℝ) : ℝ :=
  (CubeSpec.intervalGowers j ⟨x, ell⟩
    (fun n => ((SpecdefSpec.intervalWeight W n - 1 : ℝ) : ℂ))) ^ (2 ^ j : ℕ)

def gowersLocationMean (J : ShortInterval) (ell : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∫ x in J.v..(J.v + J.length), centeredGowers W j x ell) / J.length

/-- Uniform in the short length, with the saving exponent chosen before that length. -/
def localGowersStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P : ι → ℝ) (ν : ι → ℕ → ℝ)
    (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (J : ι → ShortInterval),
    Tendsto X l atTop → SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
    IsLongInterval l X J → ∀ j : ℕ, 0 < j → ∀ u v : ℝ, 0 < u → u ≤ v →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l,
      ∀ ell : ℝ, (SpScaleSpec.L (X i)) ^ u ≤ ell →
        ell ≤ (SpScaleSpec.L (X i)) ^ v →
        let W := SpecdefSpec.terminalWeight (X i) (P i) (ν i) s b B second
        let W' := SpecdefSpec.intermediateWeight (X i) (P i) (ν i) s second
        gowersLocationMean (J i) ell W j ≤ C * (SpScaleSpec.L (X i)) ^ (-c) ∧
        gowersLocationMean (J i) ell W' j ≤ C * (SpScaleSpec.L (X i)) ^ (-c)

end

end LocalUniformity.SpWeightSpec
