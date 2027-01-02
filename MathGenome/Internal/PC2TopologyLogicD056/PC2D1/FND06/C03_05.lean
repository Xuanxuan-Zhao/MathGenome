import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hull
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_08

namespace PC2D1.FND06.Regularity
open Analytic MeasureTheory Set TopologicalSpace PC2D1.FND05.SequenceTrees
universe u
variable {X : Type u}

section Category
variable [TopologicalSpace X] [PolishSpace X]

/-- Take the union of the basic opens on which E is meagre. -/
theorem category_hull (E : Set X) :
    ∃ H : Set X, BaireMeasurableSet H ∧ E ⊆ H ∧
      ∀ B : Set X, BaireMeasurableSet B → B ⊆ H \ E → IsMeagre B := by
  let D := {V ∈ countableBasis X | IsMeagre (E ∩ V)}
  let O := ⋃ V ∈ D, V
  have ho : IsOpen O := isOpen_biUnion fun V hV => isOpen_of_mem_countableBasis hV.1
  have hm : IsMeagre (E ∩ O) := by
    simp only [O, inter_iUnion]
    exact isMeagre_biUnion ((countable_countableBasis X).mono fun _ h => h.1)
      fun _ h => h.2
  refine ⟨Oᶜ ∪ (E ∩ O), ho.baireMeasurableSet.compl.union hm.baireMeasurableSet,
    fun x hx => ?_, fun B hb hsub => ?_⟩
  · by_cases h : x ∈ O
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl h
  · by_contra hn
    obtain ⟨U, hu, _, hsmall, meet⟩ := localize_nonmeagre hb hn
    obtain ⟨x, ⟨hx, hxb⟩, _⟩ := meet univ Filter.univ_mem
    obtain ⟨V, hv, hxv, hvu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hu
    have hd : V ∈ D := ⟨hv, IsMeagre.mono (s := U \ B) (t := E ∩ V) (fun y hy =>
      ⟨hvu hy.2, fun hyb => (hsub hyb).2 hy.1⟩) hsmall⟩
    have hxo : x ∈ O := mem_iUnion₂.mpr ⟨V, hd, hxv⟩
    exact (hsub hxb).1.elim (fun h => h hxo) (fun h => (hsub hxb).2 h.1)

theorem analytic_baire {s : Set X} (hs : analytic s) : BaireMeasurableSet s := by
  obtain ⟨F, hF, rfl⟩ := (C02_03.analytic_iff_closed_scheme s).mp hs
  have pref (a : Baire) (n : ℕ) : initial a n = (List.range n).map a := by
    apply List.ext_getElem <;> simp [initial]
  simp only [pref]
  let : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact measurableSet_suslin_of_hulls IsMeagre (fun _ => isMeagre_iUnion)
    (fun _ _ h hsub => (h.mono hsub).baireMeasurableSet) category_hull F
    (fun t => (hF t).isOpen_compl.baireMeasurableSet.of_compl)

theorem generated_baire {s : Set X}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {A : Set X | analytic A}] s) :
    BaireMeasurableSet s := by
  exact MeasurableSpace.generateFrom_le
    (m := eventuallyMeasurableSpace (borel X) (residual X))
    (s := {A : Set X | analytic A}) (fun _ h => analytic_baire h) s hs

theorem coanalytic_baire {s : Set X} (hs : coanalytic s) : BaireMeasurableSet s :=
  (analytic_baire (s := sᶜ) hs).of_compl

end Category

section Measure
variable [m : MeasurableSpace X] [StandardBorelSpace X]

theorem generated_universal {s : Set X}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {A : Set X | standardAnalytic A}] s)
    (μ : Measure X) (hμ : SigmaFinite μ) : NullMeasurableSet s μ := by
  refine MeasurableSpace.generateFrom_le (m := eventuallyMeasurableSpace m (ae μ))
    (s := {A : Set X | standardAnalytic A}) ?_ s hs
  rintro A ⟨t, p, he, ha⟩
  let : BorelSpace X := ⟨he⟩
  exact JointAnalysis.AN03.D04_08.analytic_completion μ ha

theorem coanalytic_universal {s : Set X} (hs : standardCoanalytic s)
    (μ : Measure X) (hμ : SigmaFinite μ) : NullMeasurableSet s μ := by
  apply generated_universal _ μ hμ
  exact MeasurableSet.of_compl (MeasurableSpace.measurableSet_generateFrom hs)

end Measure
end PC2D1.FND06.Regularity
