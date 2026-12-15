import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraPseudo
import Mathlib.Topology.MetricSpace.Basic

open Filter
open scoped Topology

namespace Geo05

universe u

/-- The metric ultralimit of a pointed family, formed by separating its pseudometric
space of admissible sequences. This construction applies in particular to every
free ultrafilter, with the source index (i + 1) represented by (i : ℕ). -/
noncomputable def Ultralimit (ω : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ i, MetricSpace (X i)] (o : ∀ i, X i) : Type u :=
  letI := ultraPseudoMetricSpace (X := X) (o := o) ω
  SeparationQuotient (AdmissibleSequence X o)

noncomputable instance ultralimitMetricSpace (ω : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ i, MetricSpace (X i)] (o : ∀ i, X i) : MetricSpace (Ultralimit ω X o) :=
  @SeparationQuotient.instMetricSpace (AdmissibleSequence X o) (ultraPseudoMetricSpace ω)

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

/-- The class of an admissible sequence in the ultralimit. -/
noncomputable def ultralimitMk (ω : Ultrafilter ℕ) (x : AdmissibleSequence X o) :
    Ultralimit ω X o :=
  letI := ultraPseudoMetricSpace (X := X) (o := o) ω
  SeparationQuotient.mk x

/-- The class of the sequence of origins. -/
noncomputable def ultralimitOrigin (ω : Ultrafilter ℕ) (o : ∀ i, X i) : Ultralimit ω X o :=
  ultralimitMk ω (admissibleOrigin o)

theorem ultralimitMkSurjective (o : ∀ i, X i) (ω : Ultrafilter ℕ) :
    Function.Surjective (ultralimitMk (X := X) (o := o) ω) := by
  let m := ultraPseudoMetricSpace (X := X) (o := o) ω
  exact @SeparationQuotient.surjective_mk _ m.toUniformSpace.toTopologicalSpace

@[simp]
theorem ultralimitDistMk (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    dist (ultralimitMk ω x) (ultralimitMk ω y) = ultraDist ω x y :=
  rfl

theorem ultralimitMkEqIff (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    ultralimitMk ω x = ultralimitMk ω y ↔ ultraDist ω x y = 0 := by
  rw [← ultralimitDistMk, dist_eq_zero]

theorem ultralimitMkEqIffTendsto (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    ultralimitMk ω x = ultralimitMk ω y ↔
      Tendsto (fun i => dist (x.val i) (y.val i)) ω.toFilter (𝓝 0) := by
  rw [ultralimitMkEqIff]
  refine ⟨fun h => h ▸ tendstoUltraDist ω x y, fun h => ?_⟩
  exact tendsto_nhds_unique (tendstoUltraDist ω x y) h

theorem ultralimitDistIndependent (ω : Ultrafilter ℕ) (x x' y y' : AdmissibleSequence X o)
    (hx : ultraDist ω x x' = 0) (hy : ultraDist ω y y' = 0) :
    ultraDist ω x y = ultraDist ω x' y' := by
  simp only [← ultralimitDistMk, (ultralimitMkEqIff ω x x').2 hx,
    (ultralimitMkEqIff ω y y').2 hy]

end Geo05
