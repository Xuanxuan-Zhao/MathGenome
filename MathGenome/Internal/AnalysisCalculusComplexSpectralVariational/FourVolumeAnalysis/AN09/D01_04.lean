import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.KatoRellich

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem coreSum (A B : Operator ℂ H H) (D : Submodule ℂ H)
    (hA : selfAdjoint A) (hc : IsCore A D) (hB : symmetric B) (hd : D ≤ B.domain)
    (a b : ℝ) (ha : a < 1)
    (hb : ∀ x : (A.domRestrict D).domain,
      ‖B ⟨x, hd x.prop.1⟩‖ ≤ a * ‖(A.domRestrict D) x‖ + b * ‖(x : H)‖) :
    selfAdjoint (A + B.closure) ∧ ((A + B).domRestrict D).IsClosable ∧
    ((A + B).domRestrict D).closure = A + B.closure ∧
    ((A + B).domRestrict D).closure.domain = A.domain := by
  have hclosed : A.IsClosed := hc.1
  have hg : A.graph.topologicalClosure = A.graph :=
    IsClosed.submodule_topologicalClosure_eq hclosed
  have he : A.closure = A := LinearPMap.eq_of_eq_graph
    (hclosed.isClosable.graph_closure_eq_closure_graph.symm.trans hg)
  have hes : essentiallySelfAdjoint A := ⟨hA.1, hclosed.isClosable, he.symm ▸ hA⟩
  have ht := (graphTests A).2.2.2.2.2.2.2.2 hclosed D hc.2.1
  have hv : OperatorDomainsSpec.coreValue A D :=
    ⟨hc.2.1, (ht.2.1.mp hc).trans hg.symm⟩
  obtain ⟨_, _, _, hs, hcl, heq, hdom⟩ := kato_rellich_core A B D hes hv hB hd a b ha hb
  rw [he] at hs heq hdom
  exact ⟨hs, hcl, heq, hdom⟩

theorem katoRellich : PerturbationSpec.katoRellich := by
  intro H _ _ _ A B hA hB h a b _ ha _ hb
  obtain ⟨hs, he⟩ := kato_rellich A B hA hB h a b ha hb
  refine ⟨hs, he, ?_⟩
  intro D hc
  have hd : D ≤ (A + B).domain := he.symm ▸ hc.2.1
  have hclosed : (A + B).IsClosed :=
    ExpandedFA.Unbounded.IsSelfAdjoint.isClosed_operator hs
  apply ((graphTests (A + B)).2.2.2.2.2.2.2.2 hclosed D hd).2.2.mpr
  obtain ⟨_, _, hcl, _⟩ := coreSum A B D hA hc hB (hc.2.1.trans h) a b ha
    (fun x => hb ⟨x, x.prop.2⟩)
  rw [hcl]
  symm
  apply LinearPMap.ext_iff.mpr
  refine ⟨he.trans (inf_eq_left.mpr (h.trans B.le_closure.1)).symm, ?_⟩
  intro x hx hy
  exact congrArg (fun y => A ⟨x, hx.1⟩ + y)
    (show B ⟨x, hx.2⟩ = B.closure ⟨x, hy.2⟩ from B.le_closure.2 rfl)

theorem katoRellichCore : PerturbationSpec.katoRellichCore := by
  intro H _ _ _ A B D hA hc h hB a b _ ha _ hb
  have hd : D ≤ (B.domRestrict D).domain := le_inf le_rfl h
  obtain ⟨hs, hcl, he, hdom⟩ := coreSum A (B.domRestrict D) D hA hc hB hd a b ha hb
  have eq : (A + B.domRestrict D).domRestrict D = (A + B).domRestrict D := by
    apply LinearPMap.ext_iff.mpr
    refine ⟨le_antisymm ?_ ?_, by intros; rfl⟩
    · exact fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩
    · exact fun _ hx => ⟨hx.1, hx.2.1, hx.1, hx.2.2⟩
  rw [eq] at hcl he hdom
  have dense : Dense (((A + B).domRestrict D).domain : Set H) :=
    hB.1.mono (fun _ hx => ⟨hx.1, hc.2.1 hx.1, hx.2⟩)
  refine ⟨⟨dense, hcl, ?_⟩, he, hdom⟩
  rw [he]
  exact hs

end FourVolumeAnalysis.AN09
