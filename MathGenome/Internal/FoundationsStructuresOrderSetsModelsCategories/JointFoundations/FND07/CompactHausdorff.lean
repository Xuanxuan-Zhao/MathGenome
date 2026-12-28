import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactHausdorff
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relatedCut traceExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace

namespace JointFoundations.FND07.Topology
variable {M : Type w} [Nonempty M] {E : M → M → Prop} (H : modelsZF E)
include H
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₄" x:max => some (some (some (some x)))

-- Intersect the neighborhoods as we go. No family of choices indexed by K is needed.
private theorem avoidFinite {X T x D : M} (ht : isTopology E X T) (hx : E x X)
    (fd : isFinite E D)
    (sep : ∀ U, E U D → ∃ V, E V T ∧ E x V ∧ ∀ z, E z U → ¬ E z V) :
    ∃ V, E V T ∧ E x V ∧ ∀ U, E U D → ∀ z, E z U → ¬ E z V := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := fd
  let P := fun m => ∃ V, E V T ∧ E x V ∧ ∀ i, E i m →
    ∀ U, graphValue E f i U → ∀ z, E z U → ¬ E z V
  let φ : Form (Option (Fin 3)) :=
    Core.bex (some 0) (Core.mem (↑₂ 1) v0 ⊓ Core.ball v1
      (Core.univ ((Core.eval (↑₄ 2) v1 v0).imp
        (Core.ball v0 (Core.mem v0 (some v2)).not))))
  have hs (m : M) : Core.satisfies E φ (fun i => i.elim m ![T,x,f]) ↔ P m := by
    let _ := Core.interpret E
    simp only [Core.satisfies, φ, Core.bex, Core.ball, existClause, univClause,
      Formula.realize_inf, Formula.realize_imp, Formula.realize_not, memReal, realEval, Option.elim]
    rfl
  have all : ∀ m, E m o → P m := by
    apply indBy H ho P φ ![T,x,f] hs
    · exact fun z hz => ⟨X,ht.2.2.1,hx,fun i hi => (hz i hi).elim⟩
    · rintro m s _ ns ⟨V,hv,xv,ih⟩
      by_cases hm : E m n
      · obtain ⟨U,hu⟩ := (hf.1.1 m).mp hm
        obtain ⟨W,hw,xw,miss⟩ := sep U ((hr U).mpr ⟨m,hu⟩)
        obtain ⟨B,hb,k⟩ := ht.2.2.2.2 V hv W hw
        refine ⟨B,hb,(k x).mpr ⟨xv,xw⟩,?_⟩
        intro i hi A ha z hz h
        rcases (ns i).mp hi with l|rfl
        · exact ih i l A ha z hz ((k z).mp h).1
        · have e := (hf.1.2 i hm).unique ha hu
          exact miss z (e ▸ hz) ((k z).mp h).2
      · refine ⟨V,hv,xv,?_⟩
        intro i hi A ha
        rcases (ns i).mp hi with l|rfl
        · exact ih i l A ha
        · exact (hm ((hf.1.1 i).mpr ⟨A,ha⟩)).elim
  obtain ⟨V,hv,xv,k⟩ := all n hn
  refine ⟨V,hv,xv,fun U hu => ?_⟩
  obtain ⟨i,hi⟩ := (hr U).mp hu
  exact k i ((hf.1.1 i).mpr ⟨U,hi⟩) U hi

private theorem outsideOpen {X T K S x : M} (ht : isHausdorff E X T)
    (sub : isSubspace E X T K S) (hk : isCompact E K S) (hx : E x X) (out : ¬ E x K) :
    ∃ V, E V T ∧ E x V ∧ ∀ z, E z K → ¬ E z V := by
  obtain ⟨C,hc⟩ := relatedCut H
    (fun a _ U V => E a V ∧ ∀ z, E z U → ¬ E z V) x x
    (fun a _ U V => Core.mem a V ⊓ Core.ball U (Core.mem v0 (some V)).not)
    (fun s i _ u v => by
      let _ := Core.interpret E
      simp only [Core.ball, Formula.realize_inf, univClause, Formula.realize_imp,
        Formula.realize_not, memReal, Option.elim]) T T
  have cov : covers E K C := by
    intro y hy
    obtain ⟨U,hu,yu,V,hv,xv,k⟩ := ht.2 y (sub.2.1 y hy) x hx (fun e => out (e ▸ hy))
    exact ⟨U,(hc U).mpr ⟨hu,V,hv,xv,k⟩,yu⟩
  obtain ⟨D,hd,fd,cd⟩ := (compactAmbient E H X T K S sub).mp hk C
    (fun U h => ((hc U).mp h).1) cov
  obtain ⟨V,hv,xv,k⟩ := avoidFinite H ht.1 hx fd (fun U h => ((hc U).mp (hd U h)).2)
  refine ⟨V,hv,xv,fun z hz => ?_⟩
  obtain ⟨U,hu,zu⟩ := cd z hz
  exact k U hu z zu

end JointFoundations.FND07.Topology

theorem JointFoundations.FND07.compactIsClosed :
    Specs.JointFoundations.FND07.compactIsClosed_type.{w} := by
  intro M _ E H X T K S ht sub hk
  obtain ⟨C,hc⟩ := cut H T (fun V => ∀ z, E z K → ¬ E z V) (k := 1)
    (Core.ball (some 0) (Core.mem none (some none)).not) (fun _ => K) (by
      intro V
      let _ := Core.interpret E
      simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp,
        Formula.realize_not, memReal, Option.elim])
  obtain ⟨U,hu,k⟩ := ht.1.2.2.2.1 C (fun V h => ((hc V).mp h).1)
  refine ⟨sub.2.1,U,hu,fun x => (k x).trans ?_⟩
  constructor
  · rintro ⟨V,hv,xv⟩
    obtain ⟨vT,d⟩ := (hc V).mp hv
    exact ⟨ht.1.1 V vT x xv,fun h => d x h xv⟩
  · rintro ⟨hx,out⟩
    obtain ⟨V,hv,xv,d⟩ := outsideOpen H ht sub hk hx out
    exact ⟨V,(hc V).mpr ⟨hv,d⟩,xv⟩

namespace JointFoundations.FND07.Topology
variable {M : Type w} [Nonempty M] {E : M → M → Prop} (H : modelsZF E)
include H

private theorem restrictContinuous {X T Y R f A S : M}
    (cont : isContinuous E X T Y R f) (sub : isSubspace E X T A S) :
    ∃ r, isContinuous E A S Y R r ∧
      ∀ x y, graphValue E r x y ↔ E x A ∧ graphValue E f x y := by
  let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) (some none) none
  have sem (x y : M) : instanceRel E p (fun _ => f) x y ↔ graphValue E f x y :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) => i.elim y (fun j => j.elim x (fun _ : Fin 1 => f)))
      (some (some 0)) (some none) none).2.1
  obtain ⟨_,hy,hf,ran,pre⟩ := cont
  have tot (x : M) (hx : E x A) : ∃! y, instanceRel E p (fun _ => f) x y := by
    simp only [sem]
    exact hf.1.2 x (sub.2.1 x hx)
  obtain ⟨r,⟨hr,k⟩,_⟩ := exactGraph E H p (fun _ => f) A tot
  have rel (x y : M) : graphValue E r x y ↔ E x A ∧ graphValue E f x y :=
    (k x y).trans (and_congr_right' (sem x y))
  refine ⟨r,⟨subspaceTopology H sub,hy,hr,fun x y h => ran x y ((rel x y).mp h).2,?_⟩,rel⟩
  intro V hv
  obtain ⟨U,hu,l⟩ := pre V hv
  obtain ⟨B,hb⟩ := traceExists H A U
  refine ⟨B,(sub.2.2 B).mpr ⟨U,hu,hb⟩,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨ha,h⟩
    obtain ⟨_,y,hv,kf⟩ := (l x).mp h
    exact ⟨ha,y,hv,(rel x y).mpr ⟨ha,kf⟩⟩
  · rintro ⟨ha,y,hv,kr⟩
    exact ⟨ha,(l x).mpr ⟨sub.2.1 x ha,y,hv,((rel x y).mp kr).2⟩⟩

theorem closedImage {X T Y R f A : M} (compact : isCompact E X T)
    (haus : isHausdorff E Y R) (cont : isContinuous E X T Y R f)
    (closed : isClosed E X T A) :
    ∃ B, isClosed E Y R B ∧ ∀ y, E y B ↔ ∃ x, E x A ∧ graphValue E f x y := by
  obtain ⟨S,hs,_⟩ := (traceTopology E H X T A compact.1 closed.1).1
  obtain ⟨r,cr,rel⟩ := restrictContinuous H cont hs
  have ca := compactClosed E H X T A S compact closed hs
  obtain ⟨⟨B,hb,inc⟩,image⟩ := compactImage E H A S Y R r ca cr
  obtain ⟨D,hd,_⟩ := (traceTopology E H Y R B haus.1 inc).1
  exact ⟨B,compactIsClosed E H Y R B D haus hd (image B D hb hd),
    fun y => (hb y).trans (exists_congr fun x => rel x y)⟩

end JointFoundations.FND07.Topology

theorem JointFoundations.FND07.compactBijectionHomeomorphism :
    Specs.JointFoundations.FND07.compactBijectionHomeomorphism_type.{w} := by
  intro M _ E H X T Y R f compact haus cont bij
  let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) none (some none)
  have sem (y x : M) : instanceRel E p (fun _ => f) y x ↔ graphValue E f x y :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) => i.elim x (fun j => j.elim y (fun _ : Fin 1 => f)))
      (some (some 0)) none (some none)).2.1
  have tot (y : M) (hy : E y Y) : ∃! x, instanceRel E p (fun _ => f) y x := by
    simp only [sem]
    exact bij y hy
  obtain ⟨g,⟨hg,k⟩,_⟩ := exactGraph E H p (fun _ => f) Y tot
  have inv (y x : M) : graphValue E g y x ↔ graphValue E f x y :=
    (k y x).trans ⟨fun h => (sem y x).mp h.2,
      fun h => ⟨cont.2.2.2.1 x y h,(sem y x).mpr h⟩⟩
  have dom (y x : M) (h : graphValue E g y x) : E x X :=
    (cont.2.2.1.1.1 x).mpr ⟨y,(inv y x).mp h⟩
  refine ⟨g,⟨haus.1,compact.1,hg,dom,?_⟩,inv⟩
  intro U hu
  obtain ⟨A,ha⟩ := cut H X (fun x => ¬ E x U) (k := 1)
    (Core.mem none (some 0)).not (fun _ => U) (by
      intro x
      let _ := Core.interpret E
      simp only [Core.satisfies, Formula.realize_not, memReal, Option.elim])
  have closed : isClosed E X T A := by
    refine ⟨fun x h => ((ha x).mp h).1,U,hu,fun x => ?_⟩
    constructor
    · exact fun h => ⟨compact.1.1 U hu x h,fun a => ((ha x).mp a).2 h⟩
    · rintro ⟨hx,out⟩
      exact Classical.byContradiction fun h => out ((ha x).mpr ⟨hx,h⟩)
  obtain ⟨B,⟨_,V,hv,cv⟩,image⟩ := closedImage H compact haus cont closed
  refine ⟨V,hv,fun y => (cv y).trans ?_⟩
  constructor
  · rintro ⟨hy,out⟩
    obtain ⟨x,hx,_⟩ := bij y hy
    refine ⟨hy,x,?_,(inv y x).mpr hx⟩
    exact Classical.byContradiction fun h => out ((image y).mpr
      ⟨x,(ha x).mpr ⟨dom y x ((inv y x).mpr hx),h⟩,hx⟩)
  · rintro ⟨hy,x,hx,kx⟩
    refine ⟨hy,fun h => ?_⟩
    obtain ⟨z,hz,kz⟩ := (image y).mp h
    have e := (bij y hy).unique ((inv y x).mp kx) kz
    exact ((ha z).mp hz).2 (e ▸ hx)
