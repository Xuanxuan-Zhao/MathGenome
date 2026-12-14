import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReflectLiftedCusp

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ReflectActiveSumsSpec

open Classical
open ZMaskSpec (movingPrimes localFourier)
open ReflectLiftedCuspSpec (localMultiplier fixedUnit levelUnit residueUnit)
open ZLocalReflectionSpec (activeSum localFactor)

noncomputable section

universe u v

def frequencySupportType :=
  ∀ {ι : Type u} [Fintype ι] {Q : ι → Type v} [∀ i, Zero (Q i)],
    (∀ i, Q i) → Finset ι

/-- Use the same support as the lifted Fourier cusp, so the two formulas
apply on the very same fibers. -/
abbrev frequencySupport : frequencySupportType.{u, v} :=
  @ReflectLiftedCuspSpec.frequencySupport

abbrev FrequencyFiber {ι : Type u} [Fintype ι] {Q : ι → Type v} [∀ i, Zero (Q i)]
    (s : Finset ι) :=
  {x : (∀ i, Q i) // frequencySupport x = s}

/-- At an active index this is the nonzero subtype. At every other index
the only permitted value is zero. -/
abbrev FrequencyAt {ι : Type u} {Q : ι → Type v} [∀ i, Zero (Q i)]
    (s : Finset ι) (i : ι) :=
  {x : Q i // (x ≠ 0 ↔ i ∈ s)}

def frequencyEquivType :=
  ∀ {ι : Type u} [Fintype ι] {Q : ι → Type v} [∀ i, Zero (Q i)] (s : Finset ι),
    FrequencyFiber (Q := Q) s ≃ ∀ i, FrequencyAt (Q := Q) s i

/-- The coordinate projections give the product description of a support
fiber, also when the prescribed support is empty. -/
def frequencyEquiv : frequencyEquivType.{u, v} := by
  intro ι _ Q _ s
  have mem_support (x : ∀ i, Q i) (i : ι) :
      i ∈ frequencySupport x ↔ x i ≠ 0 := by
    simp [frequencySupport, ReflectLiftedCuspSpec.frequencySupport]
  exact {
    toFun := fun x i =>
      ⟨x.val i, (mem_support x.val i).symm.trans (by rw [x.property])⟩
    invFun := fun x => ⟨fun i => (x i).val, Finset.ext fun i =>
      (mem_support (fun j => (x j).val) i).trans (x i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun _ => Subtype.ext rfl }

def sum_frequencySupportStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] {Q : ι → Type v}
    [∀ i, Fintype (Q i)] [∀ i, Zero (Q i)] (f : (∀ i, Q i) → ℂ),
    ∑ x, f x = ∑ s : Finset ι, ∑ x : FrequencyFiber (Q := Q) s, f x.val

abbrev MovingResidues (S : Set (Ideal Integer)) (w : Integer) :=
  ∀ P : movingPrimes S w, Integer ⧸ P.val.val

/-- The ideal indexing set used for the factors and for the denominator of
the lifted cusp. -/
def activeIdeals {S w} (s : Finset (movingPrimes S w)) : Finset NonzeroIdeal :=
  s.map ⟨Subtype.val, Subtype.val_injective⟩

/-- The contribution of one support fiber after removing the fixed Fourier
coefficient and the factors common to all lifts on that support. -/
def fiberSum {S w} [Fintype (movingPrimes S w)]
    [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (j : NonzeroIdeal → Fin 6) (cF h : Integer) : ℂ :=
  ∑ x : FrequencyFiber (Q := fun P : movingPrimes S w => Integer ⧸ P.val.val) s,
    (∏ P : movingPrimes S w, localFourier P.val (j P.val) (x.val P)) *
      ∏ P ∈ s, localMultiplier P.val (fixedUnit cF (activeIdeals s) P.val)
        (levelUnit P.val) (residueUnit (x.val P)) h

def sum_local_multipliersStatement : Prop :=
  ∀ {S w} [Fintype (movingPrimes S w)]
    [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (j : NonzeroIdeal → Fin 6) (cF h : Integer),
      fiberSum s j cF h =
        (∏ P ∈ Finset.univ.filter (· ∉ s), localFourier P.val (j P.val) 0) *
          ∏ P ∈ activeIdeals s, activeSum P (j P) (fixedUnit cF (activeIdeals s) P)
            (levelUnit P) (Ideal.Quotient.mk P.val h)

def product_active_sumsStatement : Prop :=
  ∀ (s : Finset NonzeroIdeal) (j : NonzeroIdeal → Fin 6)
    (u R : ∀ P : NonzeroIdeal, (Integer ⧸ P.val)ˣ),
    (∀ P ∈ s, P.val.IsPrime) → (∀ P ∈ s, (6 : Integer) ∉ P.val) →
    ∃ A : ℂ, ‖A‖ ≤ 1 ∧ ∀ h : Integer,
      (∏ P ∈ s, activeSum P (j P) (u P) (R P) (Ideal.Quotient.mk P.val h)) =
        A * ∏ P ∈ s, localFactor P (j P) (Ideal.Quotient.mk P.val h)

def vanishing_fiberStatement : Prop :=
  ∀ {moduli S w}, ValidExclusions moduli S → ∀ [Fintype (movingPrimes S w)]
    [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (j : NonzeroIdeal → Fin 6) (cF : Integer),
    (∃ P : movingPrimes S w, P ∉ s ∧ j P.val ≠ 0) →
    ∀ h : Integer, fiberSum s j cF h = 0

def evaluated_fiberStatement : Prop :=
  ∀ {moduli S w}, ValidExclusions moduli S → ∀ [Fintype (movingPrimes S w)]
    [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (j : NonzeroIdeal → Fin 6) (cF : Integer),
    (∀ P : movingPrimes S w, P ∉ s → j P.val = 0) →
    ∃ A : ℂ, ‖A‖ ≤ 1 ∧ ∀ h : Integer,
      fiberSum s j cF h =
        A * ∏ P ∈ activeIdeals s, localFactor P (j P) (Ideal.Quotient.mk P.val h)

end
end LocalUniformity.Eisenstein.ReflectActiveSumsSpec
