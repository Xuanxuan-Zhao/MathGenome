import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MuZ
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZZeta
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chars

namespace LocalUniformity.Eisenstein.ZReciprocalSpec

open FixedSpec RowsSpec ZZetaSpec
open scoped ContDiff

noncomputable section

/-- The excluded set contains every nonzero prime ideal above the conductor. -/
def ExcludesConductor (q : ℕ) (S : Set (Ideal Integer)) : Prop :=
  ∀ P : Ideal Integer, P ≠ ⊥ → P.IsPrime → principal (q : Integer) ≤ P → P ∈ S

def normWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (I : NonzeroIdeal) : ℂ :=
  χ (idealNorm I : ZMod q)

open Classical in
def goodNormWeight {q : ℕ} (S : Set (Ideal Integer)) (χ : DirichletCharacter ℂ q)
    (I : NonzeroIdeal) : ℂ :=
  if IsGood S I.val then normWeight χ I else 0

def goodPrimes (S : Set (Ideal Integer)) :=
  {P : PrimeIdeal // P.val.val ∉ S}

def mobiusSeries {q : ℕ} (S : Set (Ideal Integer)) (χ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  ∑' I : {I : NonzeroIdeal // GoodSquarefree S I},
    (idealMobius I.val : ℂ) * normWeight χ I.val * (idealNorm I.val : ℂ) ^ (-s)

def normCharacterStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)), ValidExclusions moduli S → ExcludesConductor q S →
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      AdmissibleModulus moduli S M ∧ M.val ≤ principal (q : Integer) ∧
        ∃ ξ : Character M hm, ∀ I : NonzeroIdeal, IsGood S I.val →
          fixedValue ξ I = normWeight χ I

def eulerReciprocalStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Set (Ideal Integer))
    (s : ℂ), (∀ P ∈ S, P.IsPrime) → 1 < s.re →
    HasProd (fun P : goodPrimes S => (1 - dirichletTerm (normWeight χ) s P.val.val)⁻¹)
      (idealSeries (goodNormWeight S χ) s) ∧
    idealSeries (goodNormWeight S χ) s ≠ 0 ∧
    mobiusSeries S χ s = (idealSeries (goodNormWeight S χ) s)⁻¹

def IsCutoff (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ (∀ x ≤ 1, w x = 1) ∧ (∀ x ≥ 2, w x = 0)

def window : CompactRatios := ⟨1 / 2, 2, by norm_num, by norm_num⟩

def dyadicTest (w : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-s) * ((w x : ℂ) - (w (2 * x) : ℂ))

def dyadicTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (w : ℝ → ℝ) (l : ℕ) (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ l) ^ (-s) *
    MuZSpec.mobiusSum S ξ (dyadicTest w s) window.upper ((2 : ℝ) ^ l)

def cutoffStatement : Prop := ∃ w : ℝ → ℝ, IsCutoff w

def continuationStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)), ValidExclusions moduli S → ExcludesConductor q S →
    ∀ w : ℝ → ℝ, IsCutoff w →
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (ξ : Character M hm),
      AdmissibleModulus moduli S M ∧ M.val ≤ principal (q : Integer) ∧
      (∀ I : NonzeroIdeal, IsGood S I.val → fixedValue ξ I = normWeight χ I) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ halfPlane (47 / 48) →
        ∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
          ∀ (l : ℕ) (s : ℂ), s ∈ K → ‖dyadicTerm S ξ w l s‖ ≤ C * ρ ^ l) ∧
      AnalyticOnNhd ℂ (fun s => ∑' l : ℕ, dyadicTerm S ξ w l s) (halfPlane (47 / 48)) ∧
      ∀ s : ℂ, 1 < s.re →
        (∑' l : ℕ, dyadicTerm S ξ w l s) = mobiusSeries S χ s

end
end LocalUniformity.Eisenstein.ZReciprocalSpec
