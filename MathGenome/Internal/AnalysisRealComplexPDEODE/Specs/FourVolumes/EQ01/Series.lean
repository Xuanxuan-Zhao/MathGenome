import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Finsupp.Multiset

/-! Ordinary coordinate series for EQ01, chapter D. A coordinate set may
have arbitrary finite labels. In spacetime, none denotes time and some i
denotes the i-th spatial variable. All formal variables are increments. -/
noncomputable section
open Filter Topology MvPowerSeries
open scoped Classical
namespace FourVolumes.EQ01.Series.Spec

abbrev ScalarType := Type → Type → Type
abbrev Scalar : ScalarType :=
  fun D K => MvPowerSeries D K

abbrev VectorType := Type → Type → Type → Type
abbrev Vector : VectorType :=
  fun D I K => I → Scalar D K

abbrev spatialIndexType := {d : ℕ} → (Fin d →₀ ℕ) → Spatial.Spec.MultiIndex d
abbrev spatialIndex : spatialIndexType :=
  fun {_} α => α.toMultiset

abbrev SameGermType := {E B : Type} → [TopologicalSpace E] → E → (E → B) → (E → B) → Prop
abbrev SameGerm : SameGermType :=
  fun {_ _} _ x f g => f =ᶠ[𝓝 x] g

abbrev AnalyticGermType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → (D → K) → ((D → K) → K) → Prop
abbrev AnalyticGerm : AnalyticGermType :=
  fun {K} _ {_} _ x f => AnalyticAt K f x

abbrev partialAtType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → D → ((D → K) → K) → (D → K) → K
abbrev partialAt : partialAtType :=
  fun {K} _ {_} _ i f x => fderiv K f x (Pi.single i 1)

abbrev mixedPartialType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → (D →₀ ℕ) → ((D → K) → K) → (D → K) → K
abbrev mixedPartial : mixedPartialType :=
  fun {_} _ {_} _ α f => α.toMultiset.toList.foldr partialAt f

/-- Ordinary coefficients at x, including the inverse multiindex factorial. -/
abbrev taylorType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → (D → K) → ((D → K) → K) → Scalar D K
abbrev taylor : taylorType :=
  fun {K} _ {D} _ x f α =>
    mixedPartial α f x / (↑(∏ i : D, Nat.factorial (α i)) : K)

abbrev vectorTaylorType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → {I : Type} → (D → K) → ((D → K) → I → K) → Vector D I K
abbrev vectorTaylor : vectorTaylorType :=
  fun {_} _ {_} _ {_} x f i => taylor x (fun y => f y i)

abbrev plusType := {K : Type} → [RCLike K] → {D : Type} → Scalar D K → Scalar D K → Scalar D K
abbrev plus : plusType :=
  fun {_} _ {_} f g => f + g

abbrev timesType := {K : Type} → [RCLike K] → {D : Type} → Scalar D K → Scalar D K → Scalar D K
abbrev times : timesType :=
  fun {_} _ {_} f g => f * g

abbrev diffType := {K : Type} → [RCLike K] → {D : Type} → D → Scalar D K → Scalar D K
abbrev diff : diffType :=
  fun {_} _ {_} i f => MvPowerSeries.pderiv i f

abbrev ZeroConstantsType := {K : Type} → [RCLike K] → {D I : Type} → Vector D I K → Prop
abbrev ZeroConstants : ZeroConstantsType :=
  fun {_} _ {_ _} g => ∀ i, constantCoeff (g i) = 0

/-- Formal substitution for inner series satisfying ZeroConstants. -/
abbrev composeType := {K : Type} → [RCLike K] → {D I : Type} → Scalar I K → Vector D I K → Scalar D K
abbrev compose : composeType :=
  fun {_} _ {_ _} f g => MvPowerSeries.subst g f

abbrev MajorizedType := {K : Type} → [RCLike K] → {D : Type} → Scalar D K → Scalar D ℝ → Prop
abbrev Majorized : MajorizedType :=
  fun {_} _ {_} f G => ∀ α, ‖coeff α f‖ ≤ coeff α G

abbrev VectorMajorizedType := {K : Type} → [RCLike K] → {D I : Type} → Vector D I K → Vector D I ℝ → Prop
abbrev VectorMajorized : VectorMajorizedType :=
  fun {_} _ {_ _} f G => ∀ i, Majorized (f i) (G i)

abbrev vectorPlusType := {K : Type} → [RCLike K] → {D I : Type} → Vector D I K → Vector D I K → Vector D I K
abbrev vectorPlus : vectorPlusType :=
  fun {_} _ {_ _} f g i => plus (f i) (g i)

abbrev vectorTimesType := {K : Type} → [RCLike K] → {D I : Type} → Vector D I K → Vector D I K → Vector D I K
abbrev vectorTimes : vectorTimesType :=
  fun {_} _ {_ _} f g i => times (f i) (g i)

abbrev vectorDiffType := {K : Type} → [RCLike K] → {D I : Type} → D → Vector D I K → Vector D I K
abbrev vectorDiff : vectorDiffType :=
  fun {_} _ {_ _} j f i => diff j (f i)

abbrev vectorComposeType := {K : Type} → [RCLike K] → {D I : Type} → {J : Type} → Vector J I K → Vector D J K → Vector D I K
abbrev vectorCompose : vectorComposeType :=
  fun {_} _ {_ _} {_} f g i => compose (f i) g

abbrev sliceType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → ℕ → Scalar (Option D) K → Scalar D K
abbrev slice : sliceType :=
  fun {_} _ {D} _ k f α =>
    coeff (Finsupp.equivFunOnFinite.symm (fun i : Option D => i.elim k α)) f

/-- Each ordinary time coefficient is represented by an analytic spatial germ. Its neighborhood may depend on the coefficient. -/
abbrev AnalyticSlicesType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → {I : Type} → (D → K) → Vector (Option D) I K → Prop
abbrev AnalyticSlices : AnalyticSlicesType :=
  fun {_} _ {_} _ {_} x u => ∀ i k, ∃ f, AnalyticGerm x f ∧
    slice k (u i) = taylor x f

abbrev argumentsType := {D J K : Type} → K → (D → K) → (J → K) → (Option D ⊕ J) → K
abbrev arguments : argumentsType :=
  fun {_ _ _} t x z => Sum.elim (fun i => i.elim t x) z

/-- Expand F at its initial arguments. The input jets v have constant coefficients z. -/
abbrev formalRhsType := {K : Type} → [RCLike K] → {D : Type} → [Fintype D] → {J : Type} → [Fintype J] → ((Option D ⊕ J → K) → K) → (D → K) → (J → K) → Vector (Option D) J K → Scalar (Option D) K
abbrev formalRhs : formalRhsType :=
  fun {_} _ {_} _ {_} _ F x z v =>
    compose (taylor (arguments 0 x z) F)
      (Sum.elim (fun i => X i) (fun j => v j - C (z j)))

abbrev FirstJetType := ℕ → ℕ → Type
abbrev FirstJet : FirstJetType :=
  fun d N => Fin N ⊕ (Fin N × Fin d)

abbrev FirstRhsType := ℕ → ℕ → Type → Type
abbrev FirstRhs : FirstRhsType :=
  fun d N K => (Option (Fin d) ⊕ FirstJet d N → K) → Fin N → K

abbrev FirstDataType := ℕ → ℕ → Type → Type
abbrev FirstData : FirstDataType :=
  fun d N K => (Fin d → K) → Fin N → K

abbrev firstInitialType := {K : Type} → [RCLike K] → {d N : ℕ} → FirstData d N K → (Fin d → K) → FirstJet d N → K
abbrev firstInitial : firstInitialType :=
  fun {_} _ {_ _} g x =>
    Sum.elim (g x) (fun p => partialAt p.2 (fun y => g y p.1) x)

abbrev FirstAnalyticType := {K : Type} → [RCLike K] → {d N : ℕ} → (Fin d → K) → FirstRhs d N K → FirstData d N K → Prop
abbrev FirstAnalytic : FirstAnalyticType :=
  fun {K} _ {_ _} x F g =>
    AnalyticAt K g x ∧ AnalyticAt K F (arguments 0 x (firstInitial g x))

abbrev FirstSolutionType := {K : Type} → [RCLike K] → {d N : ℕ} → (Fin d → K) → FirstRhs d N K → FirstData d N K → ((Option (Fin d) → K) → Fin N → K) → Prop
abbrev FirstSolution : FirstSolutionType :=
  fun {K} _ {d _} x F g u =>
    let a : Option (Fin d) → K := fun i => i.elim 0 x
    AnalyticAt K u a ∧
    (∀ᶠ y in 𝓝 x, u (fun i => i.elim 0 y) = g y) ∧
    ∀ᶠ y in 𝓝 a, ∀ i,
      partialAt none (fun w => u w i) y =
        F (arguments (y none) (fun j => y (some j))
          (Sum.elim (u y) (fun p => partialAt (some p.2) (fun w => u w p.1) y))) i

abbrev FirstFormalType := {K : Type} → [RCLike K] → {d N : ℕ} → (Fin d → K) → FirstRhs d N K → FirstData d N K → Vector (Option (Fin d)) (Fin N) K → Prop
abbrev FirstFormal : FirstFormalType :=
  fun {K} _ {d N} x F g u =>
    let z := firstInitial g x
    let jets : Vector (Option (Fin d)) (FirstJet d N) K :=
      Sum.elim u (fun p => diff (some p.2) (u p.1))
    (∀ i, slice 0 (u i) = taylor x (fun y => g y i)) ∧
    (∀ j, constantCoeff (jets j) = z j) ∧
    ∀ i, diff none (u i) = formalRhs (fun y => F y i) x z jets

/-- Component j, time order ℓ < q j, and spatial counts α with |α| + ℓ ≤ q j. -/
abbrev MixedJetType := ℕ → {N : ℕ} → (Fin N → ℕ) → Type
abbrev MixedJet : MixedJetType :=
  fun d {N} q => Σ j : Fin N,
    {p : Fin (q j) × (Fin d → Fin (q j + 1)) //
      (∑ h, (p.2 h).val) + p.1.val ≤ q j}

abbrev MixedDataType := ℕ → {N : ℕ} → (Fin N → ℕ) → Type → Type
abbrev MixedData : MixedDataType :=
  fun d {N} q K => (j : Fin N) → Fin (q j) → (Fin d → K) → K

abbrev MixedRhsType := ℕ → {N : ℕ} → (Fin N → ℕ) → Type → Type
abbrev MixedRhs : MixedRhsType :=
  fun d {N} q K => (Option (Fin d) ⊕ MixedJet d q → K) → Fin N → K

abbrev mixedInitialType := {K : Type} → [RCLike K] → {d N : ℕ} → (q : Fin N → ℕ) → MixedData d q K → (Fin d → K) → MixedJet d q → K
abbrev mixedInitial : mixedInitialType :=
  fun {_} _ {_ _} _ g x r =>
    mixedPartial (Finsupp.equivFunOnFinite.symm (fun h => (r.2.val.2 h).val))
      (g r.1 r.2.val.1) x

abbrev MixedAnalyticType := {K : Type} → [RCLike K] → {d N : ℕ} → (q : Fin N → ℕ) → (Fin d → K) → MixedRhs d q K → MixedData d q K → Prop
abbrev MixedAnalytic : MixedAnalyticType :=
  fun {K} _ {_ _} q x F g =>
    (∀ j, 0 < q j) ∧ (∀ j l, AnalyticAt K (g j l) x) ∧
    AnalyticAt K F (arguments 0 x (mixedInitial q g x))

abbrev jetIndexType := {d N : ℕ} → {q : Fin N → ℕ} → MixedJet d q → (Option (Fin d) →₀ ℕ)
abbrev jetIndex : jetIndexType :=
  fun {_ _} {_} r => Finsupp.equivFunOnFinite.symm
    (fun i => i.elim r.2.val.1.val (fun h => (r.2.val.2 h).val))

abbrev MixedSolutionType := {K : Type} → [RCLike K] → {d N : ℕ} → (q : Fin N → ℕ) → (Fin d → K) → MixedRhs d q K → MixedData d q K → ((Option (Fin d) → K) → Fin N → K) → Prop
abbrev MixedSolution : MixedSolutionType :=
  fun {K} _ {d _} q x F g u =>
    let a : Option (Fin d) → K := fun i => i.elim 0 x
    AnalyticAt K u a ∧
    (∀ᶠ y in 𝓝 x, ∀ j (l : Fin (q j)),
      (partialAt none)^[l.val] (fun w => u w j) (fun i => i.elim 0 y) = g j l y) ∧
    ∀ᶠ y in 𝓝 a, ∀ i,
      (partialAt none)^[q i] (fun w => u w i) y =
        F (arguments (y none) (fun j => y (some j))
          (fun r => mixedPartial (jetIndex r) (fun w => u w r.1) y)) i

abbrev mixedDiffType := {K : Type} → [RCLike K] → {D : Type} → (D →₀ ℕ) → Scalar D K → Scalar D K
abbrev mixedDiff : mixedDiffType :=
  fun {_} _ {_} α f => α.toMultiset.toList.foldr diff f

abbrev MixedFormalType := {K : Type} → [RCLike K] → {d N : ℕ} → (q : Fin N → ℕ) → (Fin d → K) → MixedRhs d q K → MixedData d q K → Vector (Option (Fin d)) (Fin N) K → Prop
abbrev MixedFormal : MixedFormalType :=
  fun {K} _ {d _} q x F g u =>
    let z := mixedInitial q g x
    let jets : Vector (Option (Fin d)) (MixedJet d q) K :=
      fun r => mixedDiff (jetIndex r) (u r.1)
    (∀ j (l : Fin (q j)), slice 0 ((diff none)^[l.val] (u j)) = taylor x (g j l)) ∧
    (∀ r, constantCoeff (jets r) = z r) ∧
    ∀ i, (diff none)^[q i] (u i) = formalRhs (fun y => F y i) x z jets

end FourVolumes.EQ01.Series.Spec
