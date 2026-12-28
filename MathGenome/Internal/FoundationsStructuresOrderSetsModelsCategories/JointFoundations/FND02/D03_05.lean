import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperPreservation
universe u w
namespace JointFoundations.FND02.D03_05
open Core Core.Forcing
open Specs.JointFoundations.FND02.D03_05
open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem oneColumn : oneColumn_type.{w} := by
  intro A _ E Z ac
  obtain ⟨build, facts⟩ := Cohen.ground E Z ac
  constructor
  · obtain ⟨ω, ⟨hω, _⟩, _⟩ := omegaExists E Z
    obtain ⟨a, ha, emptyA⟩ := hω.1.1
    obtain ⟨θ, _, succA⟩ := hω.1.2 a ha
    obtain ⟨o,z,b,X,B,P,R,d⟩ := build θ
    have az := voidEq Z emptyA d.2.1
    exact ⟨θ,o,z,b,X,B,P,R,az ▸ succA,d⟩
  · intro θ o z b X B P R hz d
    obtain ⟨pos, chain, count⟩ := facts θ o z b X B P R d
    obtain ⟨a, ha, emptyA⟩ := d.1.1.1
    have zo : E z o := voidEq Z emptyA d.2.1 ▸ ha
    have sub : setIncl E θ o := by
      intro x hx
      rcases (hz x).mp hx with h | rfl
      · exact (d.2.1 x h).elim
      · exact zo
    exact ⟨pos, count (inclusionInjection Z sub), chain,
      fun K => (masterCriteria E Z ac K P R z pos).1 chain⟩

theorem newReal : newReal_type.{u} := by
  obtain ⟨C,N,φ,ψ,S,laws,sub,meaning,ext⟩ := Cohen.extension.{u}
  refine ⟨C,N,φ,ψ,laws,meaning,?_⟩
  intro M _ tr E Z ac
  obtain ⟨_,ef,clauses,fc,run⟩ := ext M tr (by
    intro σ hσ
    rcases Set.mem_insert_iff.mp (sub hσ) with rfl | h
    · exact ac
    · exact Z σ h)
  refine ⟨ef,clauses,fc,?_⟩
  intro θ o z b X B P R hz d
  obtain ⟨pos,forced,actual⟩ := run θ o z b X B P R d
  refine ⟨pos,forced,?_⟩
  intro G gen
  obtain ⟨W,hw,g,f,_,fw,_,_,graph,_,cols⟩ := actual G gen
  have index : z.val ∈ θ.val := (hz z).mpr (Or.inr rfl)
  obtain ⟨a,ha⟩ := (graph.1.1 z.val).mp index
  obtain ⟨seq,fresh,_⟩ := cols z.val a ha
  -- Recover membership in W by transitivity through the ordered pair in f.
  obtain ⟨U,hu,tu,_⟩ := ef P.val R.val z.val G P.property R.property pos gen.1
  have fu := (hu f).mpr ((hw f).mp fw)
  obtain ⟨t,tf,s,_,p,hp,ht⟩ := ha
  have pt := (ht p).mpr (Or.inr rfl)
  have ap := (hp a).mpr (Or.inr rfl)
  have au := tu p (tu t (tu f fu t tf) p pt) a ap
  exact ⟨U,hu,a,au,seq,fresh⟩

open Specs.JointFoundations.FND02.Preservation

private theorem restrictGround {A : Type w} [Nonempty A] {E : A → A → Prop}
    {C : Atomic.Codes} {L : Names.Codes} (h : groundPreorder E C L) :
    ground E C L := by
  intro K P R t o b pos
  exact h K P R t o b ⟨pos.1.1, pos.2⟩

private theorem restrictPreservation (h : properPreorderPreservation_type.{u}) :
    properPreservation_type.{u} := by
  obtain ⟨C,L,r,e,s,g,ext⟩ := h
  refine ⟨C,L,r,e,s,restrictGround g,?_⟩
  intro M _ tr Z ac
  obtain ⟨rM,aM,gM,actual⟩ := ext M tr Z ac
  refine ⟨rM,aM,restrictGround gM,?_⟩
  intro K P R t o b pos
  exact actual K P R t o b ⟨pos.1.1, pos.2⟩

theorem result_conditional
    (iteration : Specs.JointFoundations.FND02.ProperIteration.iteration_type.{u})
    (preorderPres : Specs.JointFoundations.FND02.Preservation.properPreorderPreservation_type.{u}) :
    result_type.{u} := by
  obtain ⟨P,hP⟩ := internalCodes.{u+1}
  exact ⟨⟨⟨P,hP⟩⟩, masterPreorderCriteria, genericMasterPreorder,
    preorderPres, restrictPreservation preorderPres,
    iteration, ⟨LocalTest.setTransfer, LocalTest.classTransfer, LocalTest.liftTest⟩,
    oneColumn, newReal⟩

end JointFoundations.FND02.D03_05

universe v8_closure_c421fc8c2839b5f1_u0
theorem _root_.«JointFoundations».«FND02».«D03_05».«result» : _root_.«Specs».«JointFoundations».«FND02».«D03_05».«result_type».{v8_closure_c421fc8c2839b5f1_u0} :=
  @_root_.«JointFoundations».«FND02».«D03_05».«result_conditional».{v8_closure_c421fc8c2839b5f1_u0} (@_root_.«JointFoundations».«FND02».«ProperIteration».«iteration».{v8_closure_c421fc8c2839b5f1_u0}) (@_root_.«JointFoundations».«FND02».«properPreorderPreservation».{v8_closure_c421fc8c2839b5f1_u0})
