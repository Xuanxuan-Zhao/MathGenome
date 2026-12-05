import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicData

/-! The Banach and series properties of the complex Euclidean atomic Hardy space. -/

open MeasureTheory

namespace Specs.AN06.Hardy

def hardyCompleteType : Prop :=
  ∀ (d : ℕ), CompleteSpace (H1 d)

def embeddingInjectiveType : Prop :=
  ∀ (d : ℕ), Function.Injective (embedding d)

def embeddingNormLeType : Prop :=
  ∀ {d : ℕ} (h : H1 d), ‖embedding d h‖ ≤ ‖h‖

def integralZeroType : Prop :=
  ∀ {d : ℕ} (h : H1 d), (∫ x, embedding d h x) = 0

def atomicSeriesIffType : Prop :=
  ∀ {d : ℕ} (f : L1 d),
    (∃ h : H1 d, embedding d h = f) ↔
      ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
        Summable (fun j => ‖c j‖) ∧ HasSum (fun j => c j • (a j).val) f

def atomicSeriesExistsUniqueType : Prop :=
  ∀ {d : ℕ} (a : ℕ → Atom d) (c : ℕ → ℂ),
    Summable (fun j => ‖c j‖) →
      ∃! h : H1 d, HasSum (fun j => c j • (a j).val) (embedding d h)

def atomicNormEqInfType : Prop :=
  ∀ {d : ℕ} (h : H1 d),
    ‖h‖ = sInf {r : ℝ | ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
      Summable (fun j => ‖c j‖) ∧
      HasSum (fun j => c j • (a j).val) (embedding d h) ∧
      (∑' j, ‖c j‖) = r}

def finiteAtomicSumsDenseType : Prop :=
  ∀ (d : ℕ), Dense {h : H1 d | ∃ (n : ℕ) (a : Fin n → Atom d) (c : Fin n → ℂ),
    embedding d h = ∑ j, c j • (a j).val}

end Specs.AN06.Hardy
