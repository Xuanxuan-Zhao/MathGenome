import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_01

open Set MeasureTheory Filter
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.FiniteEssentialSup

open D02_01

theorem exists_essentialSup {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (P : Set X) (_hP : MeasurableSet P) (hfin : μ P < ∞) (A : Set (Set X))
    (hm : ∀ E ∈ A, MeasurableSet E) (hsub : ∀ E ∈ A, E ⊆ P) :
    ∃ G : Set X, G ⊆ P ∧ essentialSup μ A G ∧
      ∃ F : ℕ → Finset A, G = ⋃ n, ⋃ E ∈ F n, (E : Set X) := by
  classical
  let U (I : Finset A) : Set X := ⋃ E ∈ I, (E : Set X)
  have hU (I : Finset A) : U I ⊆ P :=
    iUnion₂_subset fun E _ => hsub E E.property
  have mU (I : Finset A) : MeasurableSet (U I) :=
    MeasurableSet.biUnion I.countable_toSet fun E _ => hm E E.property
  let S := range (fun I : Finset A => μ (U I))
  have hs : sSup S < ∞ := by
    refine lt_of_le_of_lt (sSup_le ?_) hfin
    rintro _ ⟨I, rfl⟩
    exact measure_mono (hU I)
  obtain ⟨r, _, hr, hrS⟩ := exists_seq_tendsto_sSup
    (show S.Nonempty from ⟨_, ∅, rfl⟩) (OrderTop.bddAbove S)
  choose F hF using (show ∀ n, ∃ I, μ (U I) = r n from hrS)
  let G := ⋃ n, U (F n)
  have hG := essentialSup_iUnion μ (fun n => U (F n)) (fun n => mU (F n))
  refine ⟨G, iUnion_subset (fun n => hU (F n)), ⟨hG.1, ?_, ?_⟩, F, rfl⟩
  · intro E hE
    -- The same remainder can be added disjointly to every approximating union.
    have bound : sSup S + μ (E \ G) ≤ sSup S := by
      apply le_of_tendsto (hr.add tendsto_const_nhds)
      refine Eventually.of_forall fun n => ?_
      have hd : Disjoint (U (F n)) (E \ G) :=
        disjoint_left.mpr fun _ hx hy => hy.2 (mem_iUnion.mpr ⟨n, hx⟩)
      rw [← hF n, ← measure_union hd ((hm E hE).diff hG.1)]
      have hu : U (F n) ∪ (E \ G) ⊆ U (insert ⟨E, hE⟩ (F n)) := by
        rintro x (hx | hx)
        · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨B, Finset.mem_insert_of_mem hB, hxB⟩
        · exact mem_iUnion₂.mpr ⟨⟨E, hE⟩, Finset.mem_insert_self _ _, hx.1⟩
      exact (measure_mono hu).trans (le_sSup (s := S) ⟨_, rfl⟩)
    unfold essentialLE
    by_contra h
    exact (show sSup S < sSup S + μ (E \ G) by
      simpa using ENNReal.add_lt_add_left hs.ne (pos_of_ne_zero h)).not_ge bound
  · intro H mH hH
    apply hG.2.2 H mH
    rintro _ ⟨n, rfl⟩
    simp only [essentialLE, U, iUnion_sdiff]
    exact (measure_biUnion_null_iff (F n).countable_toSet).mpr fun E _ => hH E E.property

end JointAnalysis.AN03.FiniteEssentialSup
