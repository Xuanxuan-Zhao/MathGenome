import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubCofinality
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private selfCof tooSmall from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private ClubProof.limReal ClubProof.clubReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubCofinality

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}

private theorem cfReal (a m : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.cofinality a m) v ↔
      isCofinality E (v a) (v m) := (cofinalRealize E v a m).2.1

private theorem layerReal (k m s : α) (v : α → M) :
    Core.satisfies E (Core.cofinalitySet k m s) v ↔
    isOrdSet E (v k) ∧ ∀ x, E x (v s) ↔ E x (v k) ∧ isCofinality E x (v m) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.cofinalitySet,Formula.realize_inf,univClause,
    Formula.realize_iff,Hartogs.ro,memReal,cfReal,Option.elim]

private def MeetsClubs (E : M → M → Prop) (a s : M) :=
  ∀ c, Core.satisfies E (Core.club (0 : Fin 2) 1) ![a,c] → ∃ x, E x c ∧ E x s

private theorem belowReal (a s : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.stationaryBelow a s) v ↔
      (isOrdSet E (v a) ∧ limitAt E (v a)) ∧ MeetsClubs E (v a) (v s) := by
  let _ := interpret E
  simp only [Core.stationaryBelow,Core.bex,Formula.realize_inf,univClause,
    Formula.realize_imp,existClause,ClubProof.limReal,memReal,Option.elim]
  apply and_congr_right'
  apply forall_congr'
  intro c
  apply imp_congr_left
  exact (ClubProof.clubReal _ _ _).trans (ClubProof.clubReal 0 1 ![v a,c]).symm

-- A stationary trace would place a point of cofinality m on a club
-- whose points all have cofinality below cf(a). But a injects into m.
private theorem noTrace (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    {m k s : M} (succ : isSuccessorCardinal E m k)
    (layer : ∀ x, E x s ↔ E x k ∧ isCofinality E x m)
    (a : M) (ak : E a k) (oa : isOrdSet E a) (la : limitAt E a)
    (meet : MeetsClubs E a s) : False := by
  obtain ⟨t,ct,_⟩ := (cofinalSequences E H ac a oa).1
  obtain ⟨_,c,_,_,club,small,_⟩ := continuousCofinalClub E H ac a oa la t ct
  obtain ⟨x,xc,xs⟩ := meet c club
  obtain ⟨u,cu,ut⟩ := small x xc
  obtain ⟨xk,cm⟩ := (layer x).mp xs
  have ox := ordMember succ.2.1.1 xk
  have um := (cofinalSequences E H ac x ox).1.unique cu cm
  subst u
  exact tooSmall H ac ct ut (selfCof oa) (((successorBounds E H m k succ).2.2 a).mp ak).2

theorem stationaryNonreflection :
    Specs.JointFoundations.FND02.stationaryNonreflection_type.{w} := by
  intro M _ E H ac
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨m,k,sm,sk,om,rm,ok,rk⟩ := firstRegularSuccessors E H ac o ho
  obtain ⟨s,layer⟩ := cut H k (fun x => isCofinality E x m)
    (Core.cofinality none (some (0 : Fin 1))) (fun _ => m)
    (fun _ => cfReal _ _ _)
  refine ⟨k,m,s,(successorRealize E ![k,m,s] 0 0).2.2.mpr ⟨m,⟨o,ho,sm⟩,sk⟩,
    (successorRealize E ![k,m,s] 1 1).2.1.mpr ⟨o,ho,sm⟩,
    (layerReal 0 1 2 ![k,m,s]).mpr ⟨sk.2.1.1,layer⟩,?_,?_⟩
  · let _ := interpret E
    simp only [Core.satisfies,Core.stationary,Core.subset,Core.ball,univClause,
      Formula.realize_inf,Formula.realize_imp,memReal,Option.elim,belowReal]
    refine ⟨fun x hx => ((layer x).mp hx).1,
      ⟨sk.2.1.1,infiniteInitialLimit E H k o sk.2.1 ho ok⟩,?_⟩
    intro c hc
    have regK := (cofinalRealize E ![k,m,c] 0 0).2.2.mpr
      ⟨(sizeRealize E ![k,m,c] 0 0).2.2.2.mpr ⟨sk.2.1,o,ho,ok⟩,rk⟩
    have regM := (cofinalRealize E ![k,m,c] 1 1).2.2.mpr
      ⟨(sizeRealize E ![k,m,c] 1 1).2.2.2.mpr ⟨sm.2.1,o,ho,om⟩,rm⟩
    have h := (ClubProof.clubReal 0 1 ![k,c]).mp hc
    obtain ⟨x,xc,cf⟩ := clubCofinality E H ac k m c regK regM sk.2.2.1
      ((ClubProof.clubReal 0 2 ![k,m,c]).mpr h)
    exact ⟨x,xc,(layer x).mpr ⟨h.1.2.1 x xc,cf⟩⟩
  · let _ := interpret E
    simp only [Core.satisfies,Core.reflects,Core.bex,existClause,
      Formula.realize_inf,memReal,Option.elim,belowReal]
    rintro ⟨_,a,ak,_,⟨oa,la⟩,meet⟩
    exact noTrace H ac sk layer a ak oa la meet

end JointFoundations.FND02
