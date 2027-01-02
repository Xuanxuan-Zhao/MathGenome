import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OrdinalLabels
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realInitial realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {w k R B : M}

theorem labelsSound (E : M → M → Prop) (Z : SetTheory.models E Core.ZFC)
    (k : M) (hk : Core.measurableCardinal E k) (w R f : M)
    (h : Embeds E w R k f) : minimalProperty E w R := by
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ok : isInitial E k := (realInitial () (fun _ => k)).mp hk.1.1
  rintro S sub ⟨i,hi⟩
  let φ : Form (Option (Fin 2)) :=
    Core.bex (some 0) (Core.eval (some (some 1)) none (some none))
  obtain ⟨T,ht⟩ := cut H k (fun y => ∃ x, E x S ∧ graphValue E f x y)
    φ ![S,f] (by
      let _ := Core.interpret E
      intro y
      simp only [φ,Core.bex,Core.satisfies,existClause,Formula.realize_inf,memReal,
        realEval,Option.elim]
      rfl)
  have img (x y) (hx : E x S) (v : graphValue E f x y) :=
    (ht y).mpr ⟨h.1.2 x y v,x,hx,v⟩
  obtain ⟨c,hc,_⟩ := h.1.1.1.2 i (sub i hi)
  obtain ⟨d,hd,m⟩ := ok.1.2.1 T (fun y hy => ((ht y).mp hy).1) ⟨c,img i c hi hc⟩
  obtain ⟨j,hj,vj⟩ := ((ht d).mp hd).2
  refine ⟨j,hj,?_⟩
  intro l hl r
  obtain ⟨e,ve,_⟩ := h.1.1.1.2 l (sub l hl)
  exact m e (img l e hl ve) ((h.2 l j e d ve vj).mp r)

private theorem subsetOrder (H : modelsZF E) (ok : isOrdSet E k) (sub : incl E B k) :
    ∃ C g, isOrdSet E C ∧ graphOn E g B ∧ isRange E g C ∧
      (∀ x y z, graphValue E g x z → graphValue E g y z → x = y) ∧
      ∀ x y z t, graphValue E g x z → graphValue E g y t → (E x y ↔ E z t) := by
  obtain ⟨r,_,hr⟩ := relationOf H B B E (Core.mem (some none) none) Fin.elim0
    (fun _ _ => Iff.rfl)
  have wf : minimalProperty E B r := by
    intro S s ne
    obtain ⟨x,hx,m⟩ := ok.2.1 S (fun y hy => sub y (s y hy)) ne
    exact ⟨x,hx,fun y hy h => m y hy ((hr y x).mp h).2.2⟩
  obtain ⟨C,g,oc,⟨hg,_,dom,_,ran,inj,iso⟩,_⟩ := ordinalOrderType E H B r wf
    (fun x hx h => ok.2.2.1 x (sub x hx) ((hr x x).mp h).2.2)
    (fun x hx y hy => by
      rw [hr,hr]
      simpa [hx,hy] using ok.2.2.2.1 x (sub x hx) y (sub y hy))
    (fun x hx y hy z hz u v => (hr x z).mpr ⟨hx,hz,
      ok.2.2.2.2 x (sub x hx) y (sub y hy) z (sub z hz)
        ⟨((hr x y).mp u).2.2,((hr y z).mp v).2.2⟩⟩)
  refine ⟨C,g,oc,hg,ran,inj,?_⟩
  intro x y z t u v
  rw [← iso x y z t u v,hr]
  exact ⟨fun h => ⟨dom x z u,dom y t v,h⟩,fun h => h.2.2⟩

-- Match each rank in the first order with its unique preimage in B.
private theorem matchRanks {A C f g : M} (H : modelsZF E)
    (sub : setIncl E A C) (hf : Collapse.setIso E w R A f)
    (hg : graphOn E g B) (ran : isRange E g C)
    (inj : ∀ x y z, graphValue E g x z → graphValue E g y z → x = y)
    (iso : ∀ x y z t, graphValue E g x z → graphValue E g y t → (E x y ↔ E z t)) :
    ∃ h, Embeds E w R B h := by
  let φ : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) (some none) none)
  let v := ![f,g]
  have spec (i x) : instanceRel E φ v i x ↔
      ∃ z, graphValue E f i z ∧ graphValue E g x z := by
    let _ := Core.interpret E
    simp only [φ,v,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      realEval,Option.elim]
    rfl
  obtain ⟨_,_,_,fn,rf,_,rel⟩ := hf
  have total (i) (hi : E i w) : ∃! x, instanceRel E φ v i x := by
    obtain ⟨z,hz,uz⟩ := fn i hi
    obtain ⟨x,hx⟩ := (ran z).mp (sub z ((rf z).mpr ⟨i,hz⟩))
    refine ⟨x,(spec i x).mpr ⟨z,hz,hx⟩,?_⟩
    intro y hy
    obtain ⟨t,ht,gy⟩ := (spec i y).mp hy
    exact inj y x z (uz t ht ▸ gy) hx
  obtain ⟨h,⟨gh,val⟩,_⟩ := exactGraph E H φ v w total
  have ranks (i x) (u : graphValue E h i x) := (spec i x).mp ((val i x).mp u).2
  refine ⟨h,⟨gh,?_⟩,?_⟩
  · intro i x u
    obtain ⟨z,_,gz⟩ := ranks i x u
    exact (hg.1.1 x).mpr ⟨z,gz⟩
  · intro i j x y u v'
    obtain ⟨z,fz,gz⟩ := ranks i x u
    obtain ⟨t,ft,gt⟩ := ranks j y v'
    exact (rel i j z t fz ft).trans (iso x y z t gz gt).symm

private theorem rankBound {A C : M} (H : modelsZF E)
    (hk : isInitial E k) (wk : E w k) (oa : isOrdSet E A) (oc : isOrdSet E C)
    (sw : sameSize E w A) (sb : sameSize E B C) (card : Core.measureCardinality E B k) :
    setIncl E A C := by
  have cb : isCardOf E B k :=
    (sizeRealize E (fun b : Bool => if b then k else B) false true).2.1.mp card
  rcases (ordinalComparison E H A C oa oc).1 with lt|eq|gt
  · exact oc.1 A lt
  · exact eq ▸ (fun _ h => h : setIncl E A A)
  · have kc := injectionTrans H (sizeInjections H cb.2.1).2 (sizeInjections H sb).1
    have ka := injectionTrans H kc (inclusionInjection H (oa.1 C gt))
    have kw := injectionTrans H ka (sizeInjections H sw).2
    exact (hk.2 w wk (cantorBernstein E H k w kw (inclusionInjection H (hk.1.1 w wk)))).elim

theorem labels (E : M → M → Prop) (Z : SetTheory.models E Core.ZFC)
    (k : M) (hk : Core.measurableCardinal E k) (w a t b p q D V : M)
    (G : game E w a t b) (_hp : alternates E w p) (_hq : alternates E w q)
    (_op : opposite E w p q) (P : Presentation E w a t b p D V)
    (x R : M) (v : graphValue E V x R) (B : M) (sub : incl E B k)
    (card : Core.measureCardinality E B k) :
    minimalProperty E w R ↔ ∃ f, Embeds E w R B f := by
  constructor
  · intro wf
    have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
    have ok : isInitial E k := (realInitial () (fun _ => k)).mp hk.1.1
    obtain ⟨o,ho,lt⟩ := hk.1.2
    have h : leastInductive E o := (realOmegaSet () (fun _ => o)).mp ho
    have hw : leastInductive E w := G.1
    have eq : w = o := extSet H fun i => ⟨hw.2 o h.1 i,h.2 w hw.1 i⟩
    obtain ⟨e,F,U,_,_,ass⟩ := P.2.1
    have xd := (ass.2.1.1.1 x).mpr ⟨R,v⟩
    obtain ⟨T,u,_⟩ := ass.1.1.2 x xd
    obtain ⟨_,irr,tr,lin,_⟩ := (ass.2.2.1 x xd T R u v).2.2.2.1
    obtain ⟨A,f,oa,hf,_⟩ := ordinalOrderType E H w R wf irr
      (fun i hi j hj => or_iff_not_imp_left.mpr (lin i hi j hj))
      (fun i _ j _ l _ => tr i j l)
    obtain ⟨C,g,oc,hg,ran,inj,iso⟩ := subsetOrder H ok.1 sub
    have sw : sameSize E w A := ⟨f,hf.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1⟩
    have ac := rankBound H ok (eq.symm ▸ lt : E w k) oa oc sw ⟨g,hg,ran,inj⟩ card
    exact matchRanks H ac hf hg ran inj iso
  · rintro ⟨f,hf⟩
    exact labelsSound E Z k hk w R f
      ⟨⟨hf.1.1,fun i y v' => sub y (hf.1.2 i y v')⟩,hf.2⟩

end PC2D1.FND06.Erasure
