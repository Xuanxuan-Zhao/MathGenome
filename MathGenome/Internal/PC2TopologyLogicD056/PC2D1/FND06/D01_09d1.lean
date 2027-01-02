import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09d1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousFilters
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousModels

namespace PC2D1.FND06.D01_09d1
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Los
open Homogeneity HomogeneousModels
universe u

theorem equivalence : Expected.equivalence.{u} := by
  intro A _ E ω X γ T η
  constructor
  · rintro ⟨μ,p,d,b⟩
    obtain ⟨M,j,f,_,data,_,test,_⟩ := forward E ω X γ T η μ p d
    exact ⟨M,j,f,p,data,fun x hx => test x hx.1 (b x hx)⟩
  · rintro ⟨M,j,f,p,d,b⟩
    obtain ⟨μ,data,_,test⟩ := HomogeneousFilters.fromModels E ω X γ T η M j f p d
    exact ⟨μ,p,data,fun x hx => test x hx.1 (b x hx)⟩

/-- Collect the sections along x in the ambient model. The simultaneous
witness for this particular graph supplies all nodes of a branch. -/
private theorem ofSimultaneous {A : Type u} [Nonempty A] {E : A → A → Prop}
    {ω X γ T η μ x : A} (p : parameters E ω X γ T η)
    (d : filterData E ω X γ T η μ) (hx : finiteSeq E X ω x)
    (sim : simultaneous E ω γ μ x) : projects E ω X γ T x := by
  have H : modelsZF E := fun σ h => p.1 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies E Core.choiceAx default := p.1 _ ((memZFC _).mpr (.inl rfl))
  let P := fun n B => ∃ s U, cut E x n s ∧ graphValue E μ s U ∧
    E B U ∧ sectionAt E γ T n s B
  have total (n) (hn : E n ω) : ∃ B, P n B := by
    obtain ⟨s,hs,_⟩ := existsCut H hx.1 ((omegaOrder E H ω p.2.1).1 n hn)
    have fs := seqCut hx hs
    obtain ⟨D,words,g⟩ := d.1
    have hu := readG g ((words s).mpr ⟨n,hn,fs⟩)
    obtain ⟨B,hB,b⟩ := (d.2 n hn s fs _ hu).2.1
    exact ⟨B,s,_,hs,hu,b,hB⟩
  have definable : Binary E P := by
    unfold Binary P cut setIncl sectionAt node
    repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply System.pairD | apply exD | apply allD | apply seqD | apply onD | apply valD | apply memD | apply constD | apply varD
  obtain ⟨Z,g,v⟩ := UP.chooseOn H ac ω P definable total
  obtain ⟨z,hz,w⟩ := sim Z g (by
    intro n hn
    obtain ⟨s,U,hs,hu,b,_⟩ := v n hn
    exact ⟨s,U,_,hs,hu,readG g hn,b⟩)
  refine ⟨hx,z,hz,?_⟩
  intro n hn
  obtain ⟨s,U,hs,_,_,sec⟩ := v n hn
  obtain ⟨B,t,hB,ht,b⟩ := w n hn
  rw [← readEq g hB] at b
  exact ⟨s,t,hs,ht,((sec t).mp b).2⟩

theorem filterBranch : Expected.filterBranch.{u} := by
  intro A _ E ω X γ T η μ h x hx
  exact ⟨h.2.2 x, ofSimultaneous h.1 h.2.1 hx⟩

theorem modelBranch : Expected.modelBranch.{u} := by
  intro A _ E ω X γ T η M j f h x hx
  refine ⟨h.2.2 x, fun wf => ?_⟩
  obtain ⟨μ,d,_,test⟩ := HomogeneousFilters.fromModels E ω X γ T η M j f h.1 h.2.1
  exact ofSimultaneous h.1 d hx (test x hx wf)

end PC2D1.FND06.D01_09d1
