import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableLattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableObservable
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvTwoVariable

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvSizeSpec InvTwoVariableSpec
open InvRankDataSpec.Filtration

open private Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private controlledModel_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private controlledFiltration_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

universe u v

/-- Enlarge the complexity bound of the same ordered model. -/
private def enlargeBound {N : NilpotentLieGroup.{u,v}} {t m : ℕ}
    {F : FilteredLieGroup N t} {L : Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} {G : GridModel b q (squareZeroSupport : Set _)}
    {A : ℝ} {C D : ℕ} (H : SemidirectModel (F := F) G m A C)
    (hA : 2 ≤ A) (hCD : C ≤ D) : SemidirectModel (F := F) G m A D :=
  { H with
    gridSpacing_bound := H.gridSpacing_bound.trans (Q_mono hA hCD)
    control := controlledModel_mono H.basis hA hCD H.control
    filtration_control := controlledFiltration_weaken H.basis H.filtration hA hCD
      H.filtration_control }

/-- The ordered lattice and the global tests use a common uniform exponent. -/
theorem realization : realizationStatement.{u,v} := by
  intro t c
  obtain ⟨C, hModel⟩ := InvTwoVariableLattice.existsControlledModel.{u,v} t c
  obtain ⟨D, hObservable⟩ := InvTwoVariableObservable.observable.{u,v} t c C
  refine ⟨max C D, ?_⟩
  intro A hA N d M B L b q G ht hB hL hb hq hqA hG hComponent m hm
  obtain ⟨H, hH⟩ := hModel A hA N B G ht hB hL hb hq hqA hG hComponent m hm
  refine ⟨enlargeBound H hA (le_max_left C D), ?_⟩
  intro r Θ ξ hΘ hUnit hξ
  obtain ⟨η, hPullback, hFrequencyBound, hTests⟩ :=
    hObservable A hA N B G ht hG m hm H hH r Θ ξ hΘ hUnit hξ
  have hQ : Q A D ≤ Q A (max C D) := Q_mono hA (le_max_right C D)
  refine ⟨η, hPullback, fun i hi => (hFrequencyBound i hi).trans hQ, ?_⟩
  intro s constant amplitude β lo hi hWidth
  obtain ⟨p, hp, hCoordinates⟩ := hTests s constant amplitude β lo hi hWidth
  refine ⟨p, hp, ?_⟩
  intro a
  obtain ⟨O, ⟨sup, lip, hSup, hLip, hSum, hBound, hLipschitz⟩, hFrequency, hChart, hAgreement⟩ :=
    hCoordinates a
  exact ⟨O, ⟨sup, lip, hSup, hLip, hSum.trans hQ, hBound, hLipschitz⟩,
    hFrequency, hChart, hAgreement⟩

end LocalUniformity.InvTwoVariable
