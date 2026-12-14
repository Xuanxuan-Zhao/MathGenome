import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sample
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CrossDetectionResidueLocationsSpec

noncomputable section

open QuantSpec WeightMomSpec ResponsesSpec

def residue (p : ℕ) (hp : 0 < p) (n : ℤ) : Fin p :=
  ⟨((n - 1) % (p : ℤ)).toNat, by
    have h : 0 < (p : ℤ) := by exact_mod_cast hp
    exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne') ▸ Int.emod_lt_of_pos (n - 1) h)⟩


def rowTerm {primes : Finset ℕ} (ν : ℕ → ℝ) (rs : Residues primes)
    (a : Rows primes) (p : Label primes) (i : ℕ) : ℂ :=
  (ν p.val * p.val * gridIndicator p.val (rs p) i : ℝ) • a p (progressionIndex p.val i)


def windowEmbedding (I : ShortInterval) : ℕ ↪ ℤ :=
  ⟨fun i => ⌊I.v⌋ + (i : ℤ), fun _ _ h => Int.ofNat.inj (add_left_cancel h)⟩


def locationResidues (I : ShortInterval) {primes : Finset ℕ}
    (hp : ∀ p : Label primes, 0 < p.val) : Residues primes :=
  fun p => residue p.val (hp p) (-⌊I.v⌋)

def locationRows (I : ShortInterval) {primes : Finset ℕ}
    (hp : ∀ p : Label primes, 0 < p.val) (a : PairingSpec.GridArray) : Rows primes :=
  fun p => ControlledSpec.translate
    ((⌊I.v⌋ + (locationResidues I hp p).val + 1) / (p.val : ℤ)) (a p.val)


def residueType := type_of% @residue
def rowTermType := type_of% @rowTerm
def windowEmbeddingType := type_of% @windowEmbedding
def locationResiduesType := type_of% @locationResidues
def locationRowsType := type_of% @locationRows

def field_indicesStatement : Prop :=
  ∀ {p i : ℕ} (hp : 0 < p) (hi : 1 ≤ i),
    (residue p hp (i : ℤ)).val = (i - 1) % p ∧
      ((i : ℤ) - 1) / (p : ℤ) = progressionIndex p i

def rowTerm_translateStatement : Prop :=
  ∀ {primes : Finset ℕ} (ν : ℕ → ℝ) (a : PairingSpec.GridArray) (b : ℤ)
    (hp : ∀ p : Label primes, 0 < p.val) (p : Label primes) (i : ℕ) (hi : 1 ≤ i),
    let rs : Residues primes := fun q => residue q.val (hp q) (-b)
    let rows : Rows primes := fun q =>
      ControlledSpec.translate ((b + (rs q).val + 1) / (q.val : ℤ)) (a q.val)
    rowTerm ν rs rows p i =
      ν p.val • PairingSpec.gridComponent p.val (a p.val) (b + (i : ℤ))

def countWeight_locationStatement : Prop :=
  ∀ (I : ShortInterval) {primes : Finset ℕ}
    (ν : ℕ → ℝ) (hp : ∀ p : Label primes, 0 < p.val)
    {i : ℕ} (hi : 1 ≤ i),
    countWeight ν (locationResidues I hp) i =
      QuantSpec.currentWeight primes ν (⌊I.v⌋ + (i : ℤ)).natAbs

def windowEmbedding_applyStatement : Prop :=
  ∀ (I : ShortInterval) (i : ℕ),
    windowEmbedding I i = ⌊I.v⌋ + (i : ℤ)

def window_mapStatement : Prop :=
  ∀ (I : ShortInterval),
    I.integers = (initialSegment I.integers.card).map (windowEmbedding I)

/-- Uniform transfer of the clipped off-diagonal estimate from independent
residues to locations. The cutoff exponent and cutoff functions are fixed
before the requested exceptional-set precision. -/
def good_locationsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ),
      IntervalRegime l h P X Z a b J V →
      ∀ (da db : ℕ) (Ca Cb A : ℝ), 0 < Ca → 0 < Cb → 0 < A →
        ∃ c d F : ℝ, 0 < c ∧ c ≤ d ∧ 0 < F ∧
          ∃ D₀ D₁ : ι → ℝ,
            ∀ E : ℝ, 0 < E → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in l,
              CutoffBounds (D₀ x) (D₁ x) (Real.exp (t x ^ F)) ∧
              (∀ p ∈ primes x, 0 < p) ∧
              4 * D₀ x / ((primes x).card : ℝ) ≤ Real.exp (-(t x ^ (A + 1))) / 4 ∧
              ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z x) a b ∧
                locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(t x ^ E))) ∧
                ∀ j : ℕ, 1 ≤ j → j ≤ J →
                  ∀ z ∈ locationRange (Z x) a b, z ∉ bad →
                    ∀ hp : ∀ p : Label (primes x), 0 < p.val,
                      let I : ShortInterval := ⟨z, V x j z⟩
                      let N := I.integers.card
                      let W := PairingSpec.previousGridWeight (oldLaw useOld old μ x)
                      let Wc := fun i => min (W (windowEmbedding I i)) (D₀ x)
                      let rs := locationResidues I hp
                      let σ := Real.exp (-(t x ^ (A + 1)))
                      let T := {B : IntegerSequence | ControlledSpec.IsTestAt.{0,0} db (t x) Cb B}
                      0 < N ∧ c * (h x * P x ^ j) ≤ (N : ℝ) ∧
                      (N : ℝ) ≤ d * (h x * P x ^ j) ∧
                      1 / 2 ≤ (N : ℝ) / I.length ∧ (N : ℝ) / I.length ≤ 2 ∧
                      (∀ p ∈ primes x, p ≤ N) ∧
                      (∀ n ∈ I.integers, 0 ≤ W n ∧ W n ≤ D₀ x) ∧
                      Count N (ν x) rs (D₁ x) ∧
                      (∑ p ∈ primes x, (ν x p) ^ 2 *
                        ((∑ m ∈ (I.divide ((p : ℝ) ^ 2)).integers, W m) /
                          (I.divide ((p : ℝ) ^ 2)).length)) ≤ Real.exp (-(t x ^ A)) / 4 ∧
                      ∀ rows cols : Rows (primes x),
                        (∀ p, ControlledSpec.IsTestAt.{0,0} da (t x) Ca (rows p)) →
                        (∀ q, cols q ∈ T) →
                        σ ≤ ‖SampleSpec.offDiagonal N (ν x) rs Wc rows cols‖ →
                        σ / 2 ≤ SampleSpec.allResidueMean N (ν x) rs Wc rows (fun _ _ => T)

end

end LocalUniformity.CrossDetectionResidueLocationsSpec
