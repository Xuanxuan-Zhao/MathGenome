import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U014.Main
import MathGenome.Internal.VariationalMethods.VariationalNotes.Flux.LpDuality

open MeasureTheory VariationalNotes.Flux.LpDuality
open scoped ENNReal

namespace NotesR057.P106.U014

/-- R057-P1-06-014. Only finiteness of the restriction enters vector duality. -/
theorem isometric_duality : Statement := by
  intro d Ω hfin p hp E μ P Q
  let : ENNReal.HolderConjugate P Q := (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  let : Fact (1 ≤ P) := ⟨ENNReal.HolderConjugate.one_le P Q⟩
  let : Fact (1 ≤ Q) := ⟨ENNReal.HolderConjugate.one_le Q P⟩
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have fiber (h : d = 0) : Subsingleton E := by
    subst d
    exact ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  refine ⟨fun Ω' h => ⟨Measure.restrict_congr_set h, (measure_congr h) ▸ hfin⟩,
    fiber, ?_, ?_⟩
  · intro hz
    have trivialLp (r : ℝ≥0∞) : Subsingleton (Lp E r μ) := by
      constructor
      intro f g
      apply Lp.ext
      rcases hz with hd | hvol
      · exact Filter.Eventually.of_forall fun _ => (fiber hd).elim _ _
      · have hm : μ = 0 := Measure.restrict_eq_zero.mpr hvol
        simp [Filter.EventuallyEq, ae_eq_bot.mpr hm]
    refine ⟨trivialLp P, trivialLp Q, ⟨?_⟩⟩
    intro L M
    apply ContinuousLinearMap.ext
    intro v
    rw [(trivialLp P).elim v 0, map_zero, map_zero]
  · obtain ⟨A, hA⟩ := ExpandedFA.PartIV.VectorLpDual.isometric_equivalence
      ℝ (hilbert_reflexive (E := E)) μ P Q ENNReal.ofReal_ne_top
    let riesz := InnerProductSpace.toDual ℝ E
    let R := liftLpIsometry riesz Q μ
    let T := R.trans A
    have pairing (σ : Lp E Q μ) (v : Lp E P μ) :
        Integrable (fun x => inner ℝ (σ x) (v x)) μ ∧
        T σ v = ∫ x, inner ℝ (σ x) (v x) ∂μ := by
      have he : (fun x => R σ x (v x)) =ᵐ[μ] fun x => inner ℝ (σ x) (v x) := by
        filter_upwards [liftLpIsometry_ae riesz Q μ σ] with x hx
        exact congrArg (fun f : E →L[ℝ] ℝ => f (v x)) hx
      exact ⟨(hA (R σ) v).1.congr he, (hA (R σ) v).2.trans (integral_congr_ae he)⟩
    refine ⟨T, pairing, ?_, ?_⟩
    · intro L
      have represents (σ : Lp E Q μ) :
          (∀ v : Lp E P μ, L v = ∫ x, inner ℝ (σ x) (v x) ∂μ) ↔ L = T σ := by
        simp only [← (pairing σ _).2, ContinuousLinearMap.ext_iff]
      obtain ⟨σ, hσ⟩ := T.surjective L
      subst L
      exact ⟨σ, ⟨(represents σ).mpr rfl, (T.norm_map σ).symm⟩,
        fun τ hτ => T.injective ((represents τ).mp hτ.1).symm⟩
    · intro σ τ
      simp only [← (pairing σ _).2, ← (pairing τ _).2, ← ContinuousLinearMap.ext_iff,
        T.injective.eq_iff]
      exact ⟨fun h => by subst τ; exact Filter.EventuallyEq.rfl, Lp.ext⟩

end NotesR057.P106.U014
