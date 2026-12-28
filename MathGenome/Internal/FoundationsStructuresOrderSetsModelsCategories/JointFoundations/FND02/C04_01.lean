import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

namespace PartialChoice
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₃" x:max => some (some (some x))

private theorem inclusionOrder (H : modelsZF E) (P : M) :
    ∃ r, (∀ z, E z r → ∃ x, E x P ∧ ∃ y, E y P ∧ kuratowski E x y z) ∧
      ∀ x, E x P → ∀ y, E y P → (graphValue E r x y ↔ setIncl E x y) := by
  obtain ⟨D,hD,_⟩ := existsProduct E H P P
  obtain ⟨r,hr⟩ := cut H D (fun z => ∃ x y, kuratowski E x y z ∧ setIncl E x y)
    (k := 1) (exist (exist (Core.pair v1 v0 v2 ⊓ Core.subset v1 v0))) (fun _ => P) (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Core.subset,Core.ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,Hartogs.rp,memReal,Option.elim,setIncl])
  refine ⟨r,fun z hz => (hD z).mp ((hr z).mp hz).1,?_⟩
  intro x hx y hy
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨_,a,b,l,h⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y a b z z k l).mp rfl
    exact h
  · intro h
    obtain ⟨z,k,_⟩ := pairExists E H x y
    exact ⟨z,(hr z).mpr ⟨(hD z).mpr ⟨x,hx,y,hy,k⟩,x,y,k,h⟩,k⟩

private theorem maximal (H : modelsZF E) (Z : Core.satisfies E zornAx default)
    (P : M) (ne : ∃ x, E x P)
    (ub : ∀ C, setIncl E C P →
      (∀ x, E x C → ∀ y, E y C → setIncl E x y ∨ setIncl E y x) →
      ∃ u, E u P ∧ ∀ x, E x C → setIncl E x u) :
    ∃ f, E f P ∧ ∀ g, E g P → setIncl E f g → f = g := by
  let _ := interpret E
  simp only [Core.satisfies,Core.zornAx,Choice.partialOrder,Choice.chain,Choice.boundedChains,
    Choice.hasMaximal,Core.subset,Core.bex,Core.ball,Core.empty,Core.relationOn,
    univClause,existClause,Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,memReal,eqReal,realEval,Hartogs.rp,Option.elim,not_forall,
    Classical.not_not] at Z
  obtain ⟨r,rel,le⟩ := inclusionOrder H P
  have hm := Z P r
  have h : ∃ f, E f P ∧ ∀ g, E g P → graphValue E r f g → f = g := by
    apply hm
    refine ⟨⟨ne,⟨⟨⟨rel,?_⟩,?_⟩,?_⟩⟩,?_⟩
    · exact fun x hx => (le x hx x hx).mpr fun _ h => h
    · intro x hx y hy h
      exact extSet H fun t => ⟨(le x hx y hy).mp h.1 t,(le y hy x hx).mp h.2 t⟩
    · intro x hx y hy z hz h
      exact (le x hx z hz).mpr fun t ht =>
        (le y hy z hz).mp h.2 t ((le x hx y hy).mp h.1 t ht)
    · rintro C ⟨sub,comp⟩
      obtain ⟨u,hu,b⟩ := ub C sub fun x hx y hy =>
        (comp x hx y hy).imp (le x (sub x hx) y (sub y hy)).mp (le y (sub y hy) x (sub x hx)).mp
      exact ⟨u,hu,fun x hx => (le x (sub x hx) u hu).mpr (b x hx)⟩
  obtain ⟨f,hf,m⟩ := h
  exact ⟨f,hf,fun g hg s => m g hg ((le f hf g hg).mpr s)⟩

private theorem allowedPairs (H : modelsZF E) (I A : M) :
    ∃ B, ∀ z, E z B ↔ ∃ i, E i I ∧ ∃ y, graphValue E A i y ∧
      ∃ x, E x y ∧ kuratowski E i x z := by
  obtain ⟨R,hR,_⟩ := existsRange E H A
  obtain ⟨U,hU⟩ := unionSet H R
  obtain ⟨D,hD,_⟩ := existsProduct E H I U
  obtain ⟨B,hB⟩ := cut H D (fun z => ∃ i, E i I ∧ ∃ y, graphValue E A i y ∧
      ∃ x, E x y ∧ kuratowski E i x z) (k := 2)
    (Core.bex (some 0) (exist (Core.eval (↑₃ (1 : Fin 2)) v1 v0 ⊓
      Core.bex v0 (Core.pair v2 v0 v3)))) (fun j => if j = 0 then I else A) (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,
        Hartogs.rp,realEval,memReal,Option.elim]
      rfl)
  refine ⟨B,fun z => ⟨fun h => ((hB z).mp h).2,fun h => (hB z).mpr ⟨?_,h⟩⟩⟩
  obtain ⟨i,hi,y,v,x,hx,k⟩ := h
  exact (hD z).mpr ⟨i,hi,x,(hU x).mpr ⟨y,(hR y).mpr ⟨i,v⟩,hx⟩,k⟩

private def functional (E : M → M → Prop) (f : M) :=
  ∀ i x y, graphValue E f i x → graphValue E f i y → x = y

private theorem partialGraphs (H : modelsZF E) (B : M) :
    ∃ P, ∀ f, E f P ↔ setIncl E f B ∧ functional E f := by
  obtain ⟨D,hD⟩ := power H B
  obtain ⟨P,hP⟩ := cut H D (functional E) (k := 1)
    (univ (univ (univ ((Core.eval v3 v2 v1).imp
      ((Core.eval v3 v2 v0).imp (Core.eq v1 v0)))))) (fun _ => B) (by
      intro f
      let _ := interpret E
      simp only [Core.satisfies,univClause,Formula.realize_imp,realEval,eqReal,
        Option.elim,functional])
  exact ⟨P,fun f => (hP f).trans (and_congr_left' (hD f))⟩

private theorem maximalGraph (H : modelsZF E) (Z : Core.satisfies E zornAx default)
    (B : M) : ∃ f, setIncl E f B ∧ functional E f ∧
      ∀ g, setIncl E g B → functional E g → setIncl E f g → f = g := by
  obtain ⟨P,hP⟩ := partialGraphs H B
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
  have ep : E e P := (hP e).mpr ⟨fun t h => (he t h).elim,by
    rintro i x y ⟨z,hz,_⟩
    exact (he z hz).elim⟩
  have hm := maximal H Z P ⟨e,ep⟩
  suffices h : ∃ f, E f P ∧ ∀ g, E g P → setIncl E f g → f = g by
    obtain ⟨f,hf,m⟩ := h
    obtain ⟨sub,fn⟩ := (hP f).mp hf
    exact ⟨f,sub,fn,fun g s a => m g ((hP g).mpr ⟨s,a⟩)⟩
  apply hm
  intro C sub comp
  obtain ⟨u,hu⟩ := unionSet H C
  refine ⟨u,(hP u).mpr ⟨?_,?_⟩,fun f hf z hz => (hu z).mpr ⟨f,hf,hz⟩⟩
  · intro z hz
    obtain ⟨f,hf,h⟩ := (hu z).mp hz
    exact ((hP f).mp (sub f hf)).1 z h
  · rintro i x y ⟨z,hz,k⟩ ⟨t,ht,l⟩
    obtain ⟨f,hf,a⟩ := (hu z).mp hz
    obtain ⟨g,hg,b⟩ := (hu t).mp ht
    rcases comp f hf g hg with s|s
    · exact ((hP g).mp (sub g hg)).2 i x y ⟨z,s z a,k⟩ ⟨t,b,l⟩
    · exact ((hP f).mp (sub f hf)).2 i x y ⟨z,a,k⟩ ⟨t,s t b,l⟩

private theorem covers (H : modelsZF E) {B f : M} (sub : setIncl E f B)
    (fn : functional E f)
    (maximality : ∀ g, setIncl E g B → functional E g → setIncl E f g → f = g)
    {i x : M} (available : graphValue E B i x) : ∃ y, graphValue E f i y := by
  by_contra missing
  obtain ⟨p,hp,k⟩ := available
  obtain ⟨g,hg⟩ := cut H B (fun z => E z f ∨ z = p) (k := 2)
    (Core.mem v0 (some 0) ⊔ Core.eq v0 (some 1)) (fun j => if j = 0 then f else p) (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_sup,memReal,eqReal,Option.elim]
      rfl)
  have casesVal (j y : M) (v : graphValue E g j y) :
      graphValue E f j y ∨ j = i ∧ y = x := by
    obtain ⟨z,hz,l⟩ := v
    rcases ((hg z).mp hz).2 with h|h
    · exact .inl ⟨z,h,l⟩
    · exact .inr ((pairEquality E H j y i x z p l k).mp h)
  have fg : f = g := by
    refine maximality g (fun z hz => ((hg z).mp hz).1) ?_
      (fun z hz => (hg z).mpr ⟨sub z hz,.inl hz⟩)
    intro j y t a b
    rcases casesVal j y a with u|⟨rfl,rfl⟩
    · rcases casesVal j t b with v|⟨rfl,rfl⟩
      · exact fn j y t u v
      · exact (missing ⟨y,u⟩).elim
    · rcases casesVal j t b with v|⟨_,e⟩
      · exact (missing ⟨t,v⟩).elim
      · exact e.symm
  apply missing
  rw [fg]
  exact ⟨x,p,(hg p).mpr ⟨hp,.inr rfl⟩,k⟩

end PartialChoice
open PartialChoice

theorem zornChoice : Specs.JointFoundations.FND02.zornChoice_type.{w} := by
  intro M _ E H Z
  apply (choiceSemantics E).mpr
  rintro I A ⟨family,ne⟩
  obtain ⟨B,hB⟩ := allowedPairs H I A
  obtain ⟨f,sub,fn,m⟩ := maximalGraph H Z B
  have valid (i x : M) (v : graphValue E f i x) :
      E i I ∧ ∃ y, graphValue E A i y ∧ E x y := by
    obtain ⟨z,hz,k⟩ := v
    obtain ⟨j,hj,y,v,t,ht,l⟩ := (hB z).mp (sub z hz)
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x j t z z k l).mp rfl
    exact ⟨hj,y,v,ht⟩
  have total (i : M) (hi : E i I) : ∃ y, graphValue E f i y := by
    obtain ⟨y,v,_⟩ := family.1.2 i hi
    obtain ⟨x,hx⟩ := ne i hi y v
    obtain ⟨z,k,_⟩ := pairExists E H i x
    exact covers H sub fn m (x := x) ⟨z,(hB z).mpr ⟨i,hi,y,v,x,hx,k⟩,k⟩
  refine ⟨f,⟨⟨fun i => ⟨total i,?_⟩,?_⟩,?_⟩,?_⟩
  · rintro ⟨x,v⟩
    exact (valid i x v).1
  · intro i hi
    obtain ⟨x,v⟩ := total i hi
    exact ⟨x,v,fun y u => fn i y x u v⟩
  · intro z hz
    obtain ⟨i,hi,_,_,x,_,k⟩ := (hB z).mp (sub z hz)
    exact ⟨i,hi,x,k⟩
  · intro i hi y v
    obtain ⟨x,u⟩ := total i hi
    obtain ⟨t,w,h⟩ := (valid i x u).2
    exact ⟨x,(family.1.2 i hi).unique w v ▸ h,u⟩

theorem choiceEquivalences : Specs.JointFoundations.FND02.choiceEquivalences_type.{w} := by
  intro M _ E H
  have a := choiceWellOrdering E H
  have b := wellOrderingZorn E H
  have c := zornChoice E H
  exact ⟨⟨a,fun h => c (b h)⟩,⟨b,fun h => a (c h)⟩,⟨c,fun h => b (a h)⟩⟩

end JointFoundations.FND02
