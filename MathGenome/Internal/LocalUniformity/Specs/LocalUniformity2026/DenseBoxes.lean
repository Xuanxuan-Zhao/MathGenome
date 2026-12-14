import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dual

open Filter
open scoped BigOperators

namespace LocalUniformity.DenseBoxesSpec

noncomputable section

def sample (N : ℕ) : ShortInterval := ⟨0, N⟩

open Classical in
/-- Extension by zero off the entire sample, including above its right endpoint. -/
def truncate (N : ℕ) (f : IntegerSequence) : ℤ →₀ ℂ :=
  Finsupp.onFinset (sample N).integers
    (fun n => if n ∈ (sample N).integers then f n else 0)
    (fun n hn => by by_contra h; exact hn (if_neg h))

/-- All step-`q` cubes, with no normalization in either the base or the shifts. -/
def lineCube (s q : ℕ) (g : ℤ →₀ ℂ) : ℂ :=
  ∑ᶠ c : ℤ × (Fin s → ℤ),
    CubeSpec.cornerProduct (fun _ => ⇑g) c.1 (fun i => (q : ℤ) * c.2 i)

def coefficient {s : ℕ} (u : Fin s → ℤ) (ω : CubeVertex s) : ℤ :=
  ∑ i ∈ ω, u i

/-- Pushforward of the uniform draw in `[L]` by multiplication, with multiplicities. -/
def direction (c : ℤ) (L : ℕ) : Multiset ℤ :=
  ((initialSegment L).val.map fun a : ℕ => c * (a : ℤ))

def longBox (s q : ℕ) (H : ℝ) (g : ℤ →₀ ℂ) : ℝ :=
  (CubeSpec.integerBox (j := s) (fun _ => direction q ⌊3 * H⌋₊) g).re

def vectors (s : ℕ) (H : ℝ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc ⌈-2 * H⌉ ⌊2 * H⌋)

def shortDirections (s : ℕ) (hs : 0 < s) (P : ℝ) (u : Fin s → ℤ)
    (i : Option {ω : CubeVertex s // ω ≠ ∅}) : Multiset ℤ :=
  direction (i.elim (u ⟨0, hs⟩) (fun ω => coefficient u ω.val)) ⌊P⌋₊

def shortBox (s : ℕ) (hs : 0 < s) (P : ℝ) (u : Fin s → ℤ) (g : ℤ →₀ ℂ) : ℝ :=
  let e := Fintype.equivFin (Option {ω : CubeVertex s // ω ≠ ∅})
  (CubeSpec.integerBox (fun i => shortDirections s hs P u (e.symm i)) g).re

/-- The exact interval in the progression index when the residue representative is r. -/
def progression (N q r : ℕ) : ShortInterval :=
  ⟨-(r : ℝ) / q, (N : ℝ) / q⟩

def hypotheses.{w,u,v} {ι : Type w} (l : Filter ι)
    (t h P X : ι → ℝ) (N : ι → ℕ) (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ)
    (d₀ J j : ℕ) (f : ι → IntegerSequence) (B : ι → ℕ → IntegerSequence) : Prop :=
  QuantSpec.LocalScale l t h P X primes ν ∧
  1 ≤ j ∧ j ≤ J ∧
  (∃ c d : ℝ, 0 < c ∧ c ≤ d ∧ ∀ᶠ i in l,
    c * (h i * P i ^ j) ≤ (N i : ℝ) ∧ (N i : ℝ) ≤ d * (h i * P i ^ j)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
    (∀ n ∈ (sample (N i)).integers, ‖f i n‖ ≤ 1) ∧
    (∀ q ∈ primes i, OneBoundedOnIntegers (B i q) ∧
      ∀ r < q, ∃ A : IntegerSequence,
        ControlledSpec.IsTestAt.{u,v} d₀ (t i) C A ∧
        ∀ m ∈ (progression (N i) q r).integers,
          B i q ((r : ℤ) + (q : ℤ) * m) = A m) ∧
    (Real.exp (t i ^ C))⁻¹ ≤
      ‖finiteAverage (sample (N i)).integers
        (fun n => f i n * weightedAverage (primes i) (ν i) (fun q => B i q n))‖)

def lineCubeStatement.{w,u,v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ) (N : ι → ℕ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (d₀ J j : ℕ)
    (f : ι → IntegerSequence) (B : ι → ℕ → IntegerSequence),
    hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      (N i : ℝ) * ((N i : ℝ) / P i) ^ (max 2 (d₀ + 1)) / Real.exp (t i ^ C) ≤
        weightedAverage (primes i) (ν i)
          (fun q => (lineCube (max 2 (d₀ + 1)) q (truncate (N i) (f i))).re)

def longBoxesStatement.{w,u,v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ) (N : ι → ℕ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (d₀ J j : ℕ)
    (f : ι → IntegerSequence) (B : ι → ℕ → IntegerSequence),
    hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, P i ≤ (N i : ℝ) / P i →
      (N i : ℝ) / Real.exp (t i ^ C) ≤ finiteAverage (primes i)
        (fun q => longBox (max 2 (d₀ + 1)) q ((N i : ℝ) / P i) (truncate (N i) (f i)))

def shortBoxesStatement.{w,u,v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ) (N : ι → ℕ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (d₀ J j : ℕ)
    (f : ι → IntegerSequence) (B : ι → ℕ → IntegerSequence),
    hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (N i : ℝ) / P i < P i →
      (N i : ℝ) / Real.exp (t i ^ C) ≤
        finiteAverage (vectors (max 2 (d₀ + 1)) ((N i : ℝ) / P i))
          (fun u => shortBox (max 2 (d₀ + 1)) (by omega) (P i) u (truncate (N i) (f i)))

end
end LocalUniformity.DenseBoxesSpec
