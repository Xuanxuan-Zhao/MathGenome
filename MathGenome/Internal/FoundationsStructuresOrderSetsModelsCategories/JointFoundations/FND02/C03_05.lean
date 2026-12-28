import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubCofinality
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private clubR from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k : M}

private theorem positiveClub (C : Clubs.Context E k) :
    ∃ t, isClub E k t ∧ ∀ d, E d t → ¬ Omega.voidSet E d := by
  obtain ⟨t,ht⟩ := cut C.zf k (fun d => ¬ Omega.voidSet E d)
    (Core.empty (none : Option (Fin 0))).not Fin.elim0 (by
      intro d
      let _ := interpret E
      simp only [Core.satisfies,Core.empty,Formula.realize_not,univClause,memReal,
        Option.elim,Omega.voidSet])
  refine ⟨t,⟨C.lim,fun d h => ((ht d).mp h).1,
    fun d hd l _ => (ht d).mpr ⟨hd,l.2.1⟩,?_⟩,fun d h => ((ht d).mp h).2⟩
  intro x hx
  obtain ⟨y,hy,xy⟩ := higher C.ord C.lim.2 hx
  exact ⟨y,hy,(ht y).mpr ⟨hy,fun h => h x xy⟩,.inl xy⟩

theorem pressingDown : Specs.JointFoundations.FND02.pressingDown_type.{w} := by
  intro M _ E H ac k reg s f hs gf into down
  have C : Clubs.Context E k := ⟨H,ac,reg⟩
  by_contra bad
  obtain ⟨A,hA⟩ := power H k
  let R (i c : M) := isClub E k c ∧ ∀ d, E d c → ¬ graphValue E f d i
  let p : Form (Option (Option (Fin 2))) :=
    Core.club (some (some 0)) none ⊓ Core.ball none
      (Core.eval (some (some (some 1))) none (some (some none))).not
  have spec (i c) : instanceRel E p ![k,f] i c ↔ R i c := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,R,Core.ball,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_not,clubR,realEval,memReal,Option.elim]
    rfl
  have ex (i) (hi : E i k) : ∃ c, E c A ∧ R i c := by
    obtain ⟨t,ht⟩ := cut H s (fun d => graphValue E f d i)
      (Core.eval (some (0 : Fin 2)) none (some 1)) ![f,i] (by
        intro d
        exact realEval _ _ _ _)
    by_contra no
    refine bad ⟨i,t,hi,ht,fun d h => hs.1 d ((ht d).mp h).1,C.lim,fun c hc => ?_⟩
    by_contra miss
    refine no ⟨c,(hA c).mpr hc.2.1,hc,fun d hd v => ?_⟩
    exact miss ⟨d,hd,(ht d).mpr ⟨(gf.1.1 d).mpr ⟨i,v⟩,v⟩⟩
  obtain ⟨g,gg,hg⟩ := Clubs.choose H ac k A R p ![k,f] spec ex
  obtain ⟨u,du,cu⟩ := Clubs.diagonal C gg (fun i c h => (hg i c h).2.1)
  obtain ⟨a,ca,pos⟩ := positiveClub C
  obtain ⟨b,hb,sb⟩ := Clubs.stationaryIntersection C hs ca
  obtain ⟨d,du',db⟩ := sb.2.2 u cu
  obtain ⟨ds,da⟩ := (hb d).mp db
  obtain ⟨i,v⟩ := (gf.1.1 d).mp ds
  obtain ⟨c,hc,dc⟩ := ((du.2.2 d).mp du').2 i (down d i v (pos d da))
  exact (hg i c hc).2.2 d dc v

theorem stationaryCofinality : Specs.JointFoundations.FND02.stationaryCofinality_type.{w} := by
  intro M _ E H ac k reg m mk hm
  have C : Clubs.Context E k := ⟨H,ac,reg⟩
  obtain ⟨t,ht⟩ := cut H k (fun d => isCofinality E d m)
    (Core.cofinality none (some (0 : Fin 1))) ![m] (by
      intro d
      exact (cofinalRealize E (fun i : Option (Fin 1) => i.elim d ![m]) none (some 0)).2.1)
  refine ⟨t,ht,fun d h => ((ht d).mp h).1,C.lim,fun c hc => ?_⟩
  obtain ⟨o,ho,ok⟩ := reg.2.2
  obtain ⟨im,cm⟩ := (cofinalRealize E ![m] 0 0).2.2.mp hm
  obtain ⟨x,xc,cx⟩ := clubCofinality E H ac k m c
    ((cofinalRealize E ![k,m,c] 0 0).2.2.mpr ⟨(sizeRealize E ![k,m,c] 0 0).2.2.2.mpr
      ⟨reg.1,o,ho,C.ord.1 o ok⟩,reg.2.1⟩)
    ((cofinalRealize E ![k,m,c] 1 1).2.2.mpr ⟨(sizeRealize E ![k,m,c] 1 1).2.2.2.mpr
      ((sizeRealize E ![m] 0 0).2.2.2.mp im),cm⟩)
    mk ((clubRealize E ![k,m,c] 0 1 2).1.mpr hc)
  exact ⟨x,xc,(ht x).mpr ⟨hc.2.1 x xc,cx⟩⟩

theorem clubsAndStationarity : Specs.JointFoundations.FND02.clubsAndStationarity_type.{w} :=
  ⟨clubIntersections,pressingDown,stationaryCofinality⟩

end JointFoundations.FND02
