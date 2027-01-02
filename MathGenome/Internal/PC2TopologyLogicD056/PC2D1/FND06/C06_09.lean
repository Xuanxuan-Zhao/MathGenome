import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousTuples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AnnotatedGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrivateLabels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.UniformReplies
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ReplyTransfer
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private realInitial realOmegaSet smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {w a t b k p q D V : M}

private theorem baseZF (Z : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ h => Z σ ((memZFC σ).mpr (.inr h))

theorem integerSmall (Z : SetTheory.models E Core.ZFC) (hk : Core.measurableCardinal E k)
    (G : game E w w t b) : Core.sizeBelow E t k := by
  have H := baseZF Z
  obtain ⟨o,ho,lt⟩ := hk.1.2
  have h : leastInductive E o := (realOmegaSet () (fun _ => o)).mp ho
  have hw : leastInductive E w := G.1
  have eq : w = o := extSet H fun i => ⟨hw.2 o h.1 i,h.2 w hw.1 i⟩
  subst o
  apply smaller H (Z _ ((memZFC _).mpr (.inl rfl))) ((realInitial () (fun _ => k)).mp hk.1.1) lt
  obtain ⟨e,he⟩ := enumeration E Z w hw
  let φ : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) none (some none)
  refine (buildInjection H t w (fun s i => graphValue E e i s) φ (fun _ => e)
    (fun s i => (graphFormulas E (fun j : Option (Option (Fin 1)) =>
      j.elim i (fun l => l.elim s (fun _ => e))) (some (some 0)) none (some none)).2.1)
    ?_ ?_ ?_).1
  · intro s hs
    obtain ⟨n,⟨hn,gs⟩,_⟩ := G.2.1.2 s hs
    exact he.2.2.1 n hn s gs
  · exact fun s i _ g => (he.1.1.1 i).mpr ⟨s,g⟩
  · intro s r i _ _ gs gr
    exact (he.1.1.2 i ((he.1.1.1 i).mpr ⟨s,gs⟩)).unique gs gr

theorem present (Z : SetTheory.models E Core.ZFC) (G : game E w a t b)
    {F : M} (h : Projects E w a t F (fun x => E x b) ∨
      Projects E w a t F (fun x => ¬ E x b)) :
    ∃ p q D V, alternates E w p ∧ alternates E w q ∧ opposite E w p q ∧
      Presentation E w a t b p D V := by
  classical
  have H := baseZF Z
  obtain ⟨i,j,ai,aj,op,si,_⟩ := playersIn H G.1
  have sj := (OpenGame.startOpp H G.1 op).mp si
  obtain ⟨p,q,ap,aq,op',D,dom,hc,hw⟩ :
      ∃ p q, alternates E w p ∧ alternates E w q ∧ opposite E w p q ∧
        ∃ D, (∀ x, E x D ↔ branch E w a t x) ∧ ClosedOn E w a D F ∧
        ∀ x, E x D → (wins E b p x ↔ ¬ ∃ y, graphValue E F x y) := by
    rcases h with ⟨D,d,c,f⟩|⟨D,d,c,f⟩
    · refine ⟨j,i,aj,ai,Opening.swap op,D,d,c,fun x hx => ?_⟩
      simp only [wins,sj,iff_false,f x hx]
    · refine ⟨i,j,ai,aj,op,D,d,c,fun x hx => ?_⟩
      simp only [wins,si,iff_true,← f x hx,not_not]
  obtain ⟨e,he⟩ := enumeration E Z w G.1
  obtain ⟨U,V,A⟩ := construction E Z w G.1 e he a D F hc
  refine ⟨p,q,D,V,ap,aq,op',dom,⟨e,F,U,he,hc,A⟩,?_⟩
  intro x R hr
  have hx := (A.2.1.1.1 x).mpr ⟨R,hr⟩
  obtain ⟨T,ht,_⟩ := A.1.1.2 x hx
  exact (hw x hx).trans (A.2.2.1 x hx T R ht hr).2.2.2.2.symm

theorem specializeIntegers (small : Expected.smallGames.{u}) : Expected.analyticIntegers.{u} := by
  rintro M _ E Z ⟨k,hk⟩ w t b G _ ⟨F,h⟩
  exact small E Z k hk w w t b G (integerSmall Z hk G) F (.inl h)

/-- Assembly of the auxiliary-game arguments, with the measure chosen once.
The quantified arguments are intermediate lemmas to discharge in smallGames. -/
theorem reduceToTransfers
    (Z : SetTheory.models E Core.ZFC) (hk : Core.measurableCardinal E k)
    (lt : Core.sizeBelow E t k)
    (aux : ∃ A T, Decorated E w a t k p A T ∧
      ((∃ S, Solution E w k p A T D V p S) ∨ ∃ S, Solution E w k p A T D V q S))
    (erase : ∀ A T S, Decorated E w a t k p A T →
      Solution E w k p A T D V p S → hasWin E w a t b p)
    (hom : ∀ A T S U, Core.sizeBelow E t k → Core.normalMeasure E k U →
      Decorated E w a t k p A T → strategy E w A T q S →
      ∃ B, E B U ∧ Stable E w a t p q D V S B)
    (transfer : ∀ A T S B, Decorated E w a t k p A T →
      Solution E w k p A T D V q S → incl E B k → Core.measureCardinality E B k →
      Stable E w a t p q D V S B → hasWin E w a t b q) :
    determined E w a t b := by
  obtain ⟨A,T,d,⟨S,h⟩|⟨S,h⟩⟩ := aux
  · exact ⟨p,erase A T S d h⟩
  obtain ⟨U,mu⟩ := Measure.existsNormalMeasure E Z k hk
  obtain ⟨B,hB,c⟩ := hom A T S U lt mu d h.1
  exact ⟨q,transfer A T S B d h (mu.2.1.1.1.1.1.1 B hB)
    (HomogeneousTuples.fullSize E Z k U mu B hB) c⟩

/-- The player pursuing well-foundedness announces the ordinal labels.
Allowing either player to do this handles both payoff polarities on the original tree. -/
theorem smallGames : Expected.smallGames.{u} := by
  intro M _ E Z k hk w a t b G lt F h
  obtain ⟨p,q,D,V,ap,aq,op,P⟩ := present Z G h
  exact reduceToTransfers Z hk lt
    (auxiliary E Z k w a t b p q D V hk G ap aq op P)
    (erase E Z k hk w a t b p q D V G ap aq op P)
    (uniform E Z k w a t b p q D V hk G ap aq op P)
    (transfer E Z k hk w a t b p q D V G ap aq op P)

theorem analyticIntegers : Expected.analyticIntegers.{u} :=
  specializeIntegers smallGames

end PC2D1.FND06.Erasure
