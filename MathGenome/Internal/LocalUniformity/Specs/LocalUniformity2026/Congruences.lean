import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace LocalUniformity.CongruenceSpec

universe u

/-- The common compatibility test for signed offsets. -/
def Compatible {ι : Type u} (s : Finset ι) (d : ι → ℕ) (b : ι → ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, Int.ModEq (Nat.gcd (d i) (d j) : ℤ) (b i) (b j)

/-- The shifted divisor weight of a single integer. -/
noncomputable def divisorWeight {ι : Type u} (s : Finset ι) (d : ι → ℕ)
    (b : ι → ℤ) (n : ℤ) : ℝ :=
  ∏ i ∈ s, if (d i : ℤ) ∣ n + b i then (d i : ℝ) else 0

/-- Compatibility is equivalent to the existence of a simultaneous solution. -/
def solvabilityStatement : Prop :=
  ∀ {ι : Type u} (s : Finset ι) (d : ι → ℕ) (b : ι → ℤ),
    (∀ i ∈ s, 0 < d i) →
      ((∃ n : ℤ, ∀ i ∈ s, (d i : ℤ) ∣ n + b i) ↔ Compatible s d b)

/-- Given any solution, the full solution set is its residue class. -/
def solutionClassStatement : Prop :=
  ∀ {ι : Type u} (s : Finset ι) (d : ι → ℕ) (b : ι → ℤ),
    (∀ i ∈ s, 0 < d i) →
    ∀ r : ℤ, (∀ i ∈ s, (d i : ℤ) ∣ r + b i) →
      ∀ n : ℤ, (∀ i ∈ s, (d i : ℤ) ∣ n + b i) ↔
        Int.ModEq ((s.lcm d : ℕ) : ℤ) n r

/-- The main term in the real-length normalized divisor average, with error constant one. -/
noncomputable def divisorMeanStatement : Prop := by
  classical
  exact
    ∀ {ι : Type u} (s : Finset ι) (d : ι → ℕ) (b : ι → ℤ)
      (J : ShortInterval), (∀ i ∈ s, 0 < d i) → 0 < J.length →
      let D : ℝ := ∏ i ∈ s, (d i : ℝ)
      |(∑ n ∈ J.integers, divisorWeight s d b n) / J.length -
          (if Compatible s d b then D / ((s.lcm d : ℕ) : ℝ) else 0)| ≤ D / J.length

/-- CRT identifies both rings and unit groups, compatibly with reduction. -/
def chineseRemainderStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ), (∀ i, 0 < d i) →
    Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
    ∃ (e : ZMod (∏ i, d i) ≃+* (∀ i, ZMod (d i)))
      (eu : (ZMod (∏ i, d i))ˣ ≃* (∀ i, (ZMod (d i))ˣ)),
      (∀ (n : ℤ) i, e (n : ZMod (∏ i, d i)) i = (n : ZMod (d i))) ∧
      (∀ (x : (ZMod (∏ i, d i))ˣ) i, ((eu x i : (ZMod (d i))ˣ) : ZMod (d i)) =
        e (x : ZMod (∏ i, d i)) i)

/-- On any k complete periods a rectangular residue event has the exact
count given by the product of its coordinate cardinalities. Singleton events
give uniformity, and unrestricted events give the total sample size. -/
noncomputable def residueLawStatement : Prop := by
  classical
  exact
    ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ), (∀ i, 0 < d i) →
      Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
      ∀ (v : ℝ) (k : ℕ) (A : ∀ i, Finset (ZMod (d i))),
        let J : ShortInterval := ⟨v, ((k * ∏ i, d i : ℕ) : ℝ)⟩
        (J.integers.filter fun n => ∀ i, (n : ZMod (d i)) ∈ A i).card =
          k * ∏ i, (A i).card

/-- The corresponding counts for unit residue events. Taking all the unit
sets unrestricted gives the number of unit samples, so division yields the
independent uniform law conditioned on sampling units. -/
noncomputable def unitResidueLawStatement : Prop := by
  classical
  exact
    ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ), (∀ i, 0 < d i) →
      Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
      ∀ (v : ℝ) (k : ℕ) (A : ∀ i, Finset (ZMod (d i))ˣ),
        let J : ShortInterval := ⟨v, ((k * ∏ i, d i : ℕ) : ℝ)⟩
        (J.integers.filter fun n => ∀ i, ∃ x ∈ A i, (x : ZMod (d i)) = n).card =
          k * ∏ i, (A i).card

end LocalUniformity.CongruenceSpec
