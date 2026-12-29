import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedNorm

open MeasureTheory Set
namespace FourVolumes.EQ01.Weighted.Spec
universe u

abbrev FiniteRep (q : Params) (E : Type u) [NormedAddCommGroup E] :=
  {v : ℝ → E // Mem q v}

def aeSetoid (q : Params) (E : Type u) [NormedAddCommGroup E] : Setoid (FiniteRep q E) where
  r v w := SameAE q v.val w.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.refl _ _,
    fun h => Filter.EventuallyEq.symm h, fun h g => Filter.EventuallyEq.trans h g⟩

abbrev TraceDomain (q : Params) (E : Type u) [NormedAddCommGroup E] :=
  Quotient (aeSetoid q E)

def cls {q : Params} {E : Type u} [NormedAddCommGroup E] (v : FiniteRep q E) :
    TraceDomain q E := Quotient.mk _ v

/-- Linear operations are expressed on generating representatives of the quotient.
The membership proofs ensure both operations are everywhere defined. -/
def upperTrace : Prop :=
  ∀ (q : Params), theta q < q.k →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∃ (T : TraceDomain q E → E) (K : ℝ), 0 < K ∧
      AgreesOnSmooth q (fun v => T (cls v)) ∧
      (∀ v : FiniteRep q E, ‖T (cls v)‖ ≤ K * weightedNorm q v.val ∧
        ∃ f : ℝ → E, ContinuousOn f (Icc 0 q.b) ∧ SameAE q v.val f ∧ T (cls v) = f 0) ∧
      (∀ v w : FiniteRep q E, ∃ h : Mem q (v.val + w.val),
        T (cls ⟨v.val + w.val, h⟩) = T (cls v) + T (cls w)) ∧
      (∀ (c : ℝ) (v : FiniteRep q E), ∃ h : Mem q (c • v.val),
        T (cls ⟨c • v.val, h⟩) = c • T (cls v))

def lowerTrace : Prop :=
  ∀ (q : Params), q.k < theta q →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
    ¬ ∃ (T : FiniteRep q E → E) (K : ℝ), AgreesOnSmooth q T ∧
      ∀ v, ‖T v‖ ≤ K * weightedNorm q v.val

end FourVolumes.EQ01.Weighted.Spec
