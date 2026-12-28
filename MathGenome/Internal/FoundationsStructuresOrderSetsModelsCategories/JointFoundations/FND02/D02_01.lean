import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_05
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet memReal eqReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private initReal binarySpace encodeSubsets from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private Clubs.strictTail Clubs.both from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections

namespace MahloProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type} {k d : M}

def powSize (E : M → M → Prop) (i y : M) :=
  satisfies E (Core.twoPower (0 : Fin 2) 1) ![i,y]

private theorem powReal (i y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.twoPower i y) v ↔
      powSize E (v i) (v y) := by
  let _ := interpret E
  simp only [powSize,Core.satisfies,Core.ball,Core.bex,Core.twoPower,Core.numeral,
    Core.empty,Core.successor,Core.cardinalPow,Core.functionSet,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,Formula.realize_sup,Formula.realize_iff,
    univClause,existClause,initReal,realCard,realGraph,realEval,memReal,eqReal,Option.elim]
  rfl

def boundedPowers (E : M → M → Prop) (d : M) :=
  ∀ i, E i d → isInitial E i → ∃ y, E y d ∧ powSize E i y

private theorem slReal (i : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.strongLimit i) v ↔
      isInitial E (v i) ∧ boundedPowers E (v i) := by
  let _ := interpret E
  simp only [Core.strongLimit,Core.ball,Core.bex,Formula.realize_inf,Formula.realize_imp,
    univClause,existClause,initReal,powReal,memReal,Option.elim,boundedPowers]

private theorem regReal (i : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.uncountableRegular i) v ↔
      regularUncountable E (v i) := by
  let _ := interpret E
  rw [Core.uncountableRegular,Formula.realize_inf]
  have r := (cofinalRealize E v i i).2.2
  have b := (sizeRealize E v i i).2.2.2
  unfold Core.satisfies at r b
  rw [r,b]
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim]
  change ((_ ∧ _) ∧ _) ∧ (∃ o, E o (v i) ∧ Omega.leastInductive E o) ↔ _
  constructor
  · rintro ⟨⟨⟨hi,_⟩,hc⟩,o,h,ho⟩
    exact ⟨hi,hc,o,ho,h⟩
  · rintro ⟨hi,hc,o,ho,h⟩
    exact ⟨⟨⟨hi,o,ho,hi.1.1 o h⟩,hc⟩,o,h,ho⟩

/-- A noninitial ordinal would contain both its cardinal and the power
of that cardinal, contradicting Cantor's theorem. -/
theorem initial (H : modelsZF E) (ac : satisfies E choiceAx default)
    (od : isOrdSet E d) (bp : boundedPowers E d) : isInitial E d := by
  refine ⟨od,fun t ht st => ?_⟩
  obtain ⟨m,⟨cm,im⟩,_⟩ := cardinalExists E H ac d
  have md : E m d := by
    rcases (ordinalComparison E H m t cm.1 (ordMember od ht)).1 with h|h|h
    · exact od.1 t ht m h
    · exact h.symm ▸ ht
    · exact (cm.2.2 t h st).elim
  obtain ⟨y,hy,hp⟩ := bp m md im
  let _ := interpret E
  simp only [powSize,Core.satisfies,Core.ball,Core.bex,Core.twoPower,Core.numeral,
    Core.empty,Core.successor,Core.cardinalPow,Core.functionSet,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,Formula.realize_sup,Formula.realize_iff,
    univClause,existClause,initReal,realCard,realGraph,realEval,memReal,eqReal,Option.elim] at hp
  obtain ⟨b,⟨u,⟨z,hz,hu⟩,hb⟩,_,s,hs,cs⟩ := hp
  have zu := (hu z).mpr (.inr rfl)
  have uz : u ≠ z := fun e => hz z (e ▸ zu)
  obtain ⟨p,hp⟩ := power H d
  have j := encodeSubsets H hp (sizeInjections H cm.2.1).1 (show binarySpace E m b s from hs)
    ((hb z).mpr (.inl zu)) ((hb u).mpr (.inr rfl)) uz
  exact (cantorPower E H d p hp).2.1 (injectionTrans H j
    (injectionTrans H (sizeInjections H cs.2.1).1 (inclusionInjection H (od.1 y hy))))

open private limReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections

def largeLimit (E : M → M → Prop) (d : M) :=
  isLimitOrdinal E d ∧ isInitial E d ∧ boundedPowers E d

theorem largeReal (C : Clubs.Context E k) (hd : E d k) :
    satisfies E (Core.infiniteCardinal (0 : Fin 1) ⊓ Core.strongLimit 0) ![d] ↔
      largeLimit E d := by
  let _ := interpret E
  have inf := (sizeRealize E ![d] 0 0).2.2.2
  simp only [Core.satisfies] at inf ⊢
  rw [Formula.realize_inf,inf,slReal]
  constructor
  · rintro ⟨⟨hi,o,ho,sub⟩,h⟩
    exact ⟨⟨hi.1,infiniteInitialLimit E C.zf d o hi ho sub⟩,h⟩
  · rintro ⟨ld,hi,bp⟩
    obtain ⟨o,ho,ok⟩ := C.reg.2.2
    refine ⟨⟨hi,o,ho,?_⟩,hi,bp⟩
    rcases C.ord.2.2.2.1 o ok d hd with e|e|e
    · subst o
      exact fun _ h => h
    · exact ld.1.1 o e
    · rcases ((omegaOrder E C.zf o ho).2 d e).2.2.1 with h|⟨x,_,h⟩
      · exact (ld.2.1 h).elim
      · exact (ld.2.2 ⟨x,h⟩).elim

theorem strongLimitClub (C : Clubs.Context E k) (bp : boundedPowers E k) :
    ∃ c, (∀ d, E d c ↔ E d k ∧ largeLimit E d) ∧ isClub E k c := by
  obtain ⟨c,hc⟩ := cut C.zf k (largeLimit E)
    (Core.nonzeroLimit (none : Option (Fin 0)) ⊓ Core.strongLimit none) Fin.elim0 (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_inf,limReal,slReal,Option.elim,largeLimit])
  refine ⟨c,hc,C.lim,fun x h => ((hc x).mp h).1,?_,?_⟩
  · intro x hx lx m
    have b : boundedPowers E x := by
      intro i hi ii
      obtain ⟨y,hy,yc,iy⟩ := Clubs.strictTail lx m hi
      obtain ⟨z,hz,p⟩ := ((hc y).mp yc).2.2.2 i iy ii
      exact ⟨z,lx.1.1 y hy z hz,p⟩
    exact (hc x).mpr ⟨hx,lx,initial C.zf C.ac lx.1 b,b⟩
  · let R (i y : M) := isInitial E i → powSize E i y
    let F : Form (Option (Option (Fin 0))) :=
      (Core.initialOrdinal (some none)).imp (Core.twoPower (some none) none)
    obtain ⟨f,gf,hf⟩ := Clubs.choose C.zf C.ac k k R F Fin.elim0 (by
      intro i y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,F,Formula.realize_imp,initReal,powReal,Option.elim,R])
      (by
        intro i hi
        by_cases h : isInitial E i
        · obtain ⟨y,hy,p⟩ := bp i hi h
          exact ⟨y,hy,fun _ => p⟩
        · exact ⟨i,hi,fun e => (h e).elim⟩)
    obtain ⟨t,ht,ct⟩ := Clubs.closure C gf (fun i y h => (hf i y h).1)
    intro x hx
    obtain ⟨y,hy,yt,xy⟩ := ct.2.2.2 x hx
    obtain ⟨_,ly,cl⟩ := (ht y).mp yt
    have b : boundedPowers E y := by
      intro i hi ii
      obtain ⟨z,hz⟩ := (gf.1.1 i).mp (C.ord.1 y hy i hi)
      exact ⟨z,cl i z hi hz,(hf i z hz).2 ii⟩
    exact ⟨y,hy,(hc y).mpr ⟨hy,ly,initial C.zf C.ac ly.1 b,b⟩,xy⟩

theorem above (C : Clubs.Context E k) {s : M} (hs : isStationary E k s)
    (a : M) (ha : E a k) : ∃ d, E d s ∧ E a d := by
  obtain ⟨t,ht⟩ := cut C.zf k (fun d => E a d)
    (Core.mem (some (0 : Fin 1)) none) ![a] (fun _ => memReal _ _ _ _)
  have ct : isClub E k t := by
    refine ⟨C.lim,fun x h => ((ht x).mp h).1,?_,?_⟩
    · intro x hx l m
      obtain ⟨z,hz⟩ := Classical.byContradiction
        (show ¬ ¬ ∃ z, E z x from fun h => l.2.1 fun z e => h ⟨z,e⟩)
      obtain ⟨y,hy,yt,_⟩ := m z hz
      exact (ht x).mpr ⟨hx,l.1.1 y hy a ((ht y).mp yt).2⟩
    · intro x hx
      obtain ⟨y,hy,ay,xy⟩ := Clubs.both C.lim ha hx
      exact ⟨y,hy,(ht y).mpr ⟨hy,ay⟩,.inl xy⟩
  obtain ⟨d,dt,ds⟩ := hs.2.2 t ct
  exact ⟨d,ds,((ht d).mp dt).2⟩

def inaccessible (E : M → M → Prop) (d : M) :=
  regularUncountable E d ∧ isInitial E d ∧ boundedPowers E d

private theorem siReal (i : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.stronglyInaccessible i) v ↔
      inaccessible E (v i) := by
  let _ := interpret E
  simp only [Core.stronglyInaccessible,Formula.realize_inf,regReal,slReal,inaccessible]

private theorem statReal (i j : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.stationary i j) v ↔
      isStationary E (v i) (v j) := (clubRealize E v i i j).2.1

private theorem mahloReal (H : modelsZF E) (v : α → M) (i : α)
    (hi : inaccessible E (v i)) {s : M}
    (hs : ∀ d, E d s ↔ E d (v i) ∧ inaccessible E d) :
    satisfies E (Core.mahlo i) v ↔ isStationary E (v i) s := by
  let _ := interpret E
  simp only [Core.satisfies,Core.mahlo,Core.inaccessiblesBelow,Formula.realize_inf,
    existClause,univClause,Formula.realize_iff,memReal,siReal,statReal,Option.elim]
  constructor
  · rintro ⟨_,t,ht,st⟩
    have e : t = s := extSet H fun d => (ht d).trans (hs d).symm
    exact e ▸ st
  · exact fun h => ⟨hi,s,hs,h⟩

end MahloProof
open MahloProof

theorem inaccessibleMahlo : Specs.JointFoundations.FND02.inaccessibleMahlo_type.{w} := by
  refine ⟨cumulativeHierarchy,rankModel,strongToWeak,?_⟩
  intro M _ E H ac α v i h
  have hi := (siReal (E := E) i v).mp h
  have C : Clubs.Context E (v i) := ⟨H,ac,hi.1⟩
  obtain ⟨c,hc,cc⟩ := strongLimitClub C hi.2.2
  obtain ⟨s,hs⟩ := cut H (v i) (inaccessible E)
    (Core.stronglyInaccessible (none : Option (Fin 0))) Fin.elim0 (fun _ => siReal _ _)
  obtain ⟨r,hr⟩ := cut H (v i) (regularUncountable E)
    (Core.uncountableRegular (none : Option (Fin 0))) Fin.elim0 (fun _ => regReal _ _)
  have mh := mahloReal H v i hi hs
  refine ⟨c,s,r,?_,cc,?_,?_,?_,mh,fun m => above C (mh.mp m)⟩
  · intro d
    rw [hc]
    exact and_congr_right fun hd => (largeReal C hd).symm
  · intro d
    exact (hs d).trans (and_congr_right' (siReal (E := E) 0 ![d]).symm)
  · intro d
    exact (hr d).trans (and_congr_right' (regReal (E := E) 0 ![d]).symm)
  · constructor
    · intro st
      refine ⟨fun x h => ((hr x).mp h).1,C.lim,fun b cb => ?_⟩
      obtain ⟨d,db,ds⟩ := st.2.2 b cb
      obtain ⟨dk,reg,_⟩ := (hs d).mp ds
      exact ⟨d,db,(hr d).mpr ⟨dk,reg⟩⟩
    · intro rt
      obtain ⟨t,ht,st⟩ := Clubs.stationaryIntersection C rt cc
      refine ⟨fun x h => ((hs x).mp h).1,C.lim,fun b cb => ?_⟩
      obtain ⟨d,db,dt⟩ := st.2.2 b cb
      obtain ⟨dr,dc⟩ := (ht d).mp dt
      obtain ⟨dk,reg⟩ := (hr d).mp dr
      exact ⟨d,db,(hs d).mpr ⟨dk,reg,((hc d).mp dc).2.2⟩⟩

end JointFoundations.FND02
