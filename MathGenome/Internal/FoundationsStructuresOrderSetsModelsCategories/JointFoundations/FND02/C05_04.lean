import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Constructible Core.Absolute Core.Canonical Codes Codes.Grid
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {P : Programs}
  {a : M} {q c : Form (Fin 3)}

/-- Intersect the square with the order at a level containing A.
Transitivity of that level bounds both coordinates. -/
theorem restrictLevelOrder (H : modelsZF E)
    (L : HierarchyLaws E P false false a) (O : Laws E P false a q c)
    (A : M) (hA : ∃ i m, level E P false false a i m ∧ E A m) :
    ∃ r, wellOrdersSet E A r ∧
      ∀ x y, graphValue E r x y ↔ E x A ∧ E y A ∧ At E false a c x y := by
  obtain ⟨i,m,hm,ha⟩ := hA
  have lm := L.2.1 i m hm
  have inc := lm.2.1 A ha
  obtain ⟨s,hs,_⟩ := O.1 i lm.1
  have W := ((O.2.1 i s hs).2 m hm).2.1
  obtain ⟨z,hz,_⟩ := existsProduct E H A A
  obtain ⟨r,hr⟩ := cut H z (fun t => E t s) (k := 1) (mem none (some 0)) ![s]
    (fun _ => Iff.rfl)
  have onA : On E A r := fun t ht => (hz t).mp ((hr t).mp ht).1
  have eq (x) (hx : E x A) (y) (hy : E y A) :
      graphValue E r x y ↔ graphValue E s x y := by
    constructor
    · rintro ⟨t,ht,k⟩
      exact ⟨t,((hr t).mp ht).2,k⟩
    · rintro ⟨t,ht,k⟩
      exact ⟨t,(hr t).mpr ⟨(hz t).mpr ⟨x,hx,y,hy,k⟩,ht⟩,k⟩
  have small : Well E A (graphValue E s) :=
    ⟨fun b hb => W.1 b (fun x hx => inc x (hb x hx)),
     fun x hx => W.2.1 x (inc x hx),
     fun x hx y hy => W.2.2.1 x (inc x hx) y (inc y hy),
     fun x hx y hy t ht => W.2.2.2 x (inc x hx) y (inc y hy) t (inc t ht)⟩
  refine ⟨r,⟨onA,small.congr eq⟩,?_⟩
  intro x y
  have agree (hx : E x A) (hy : E y A) :=
    (eq x hx y hy).trans (O.2.2.2.1 i m s hm hs y (inc y hy) x).symm
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := onA.ends H h
    exact ⟨hx,hy,(agree hx hy).mp h⟩
  · rintro ⟨hx,hy,h⟩
    exact (agree hx hy).mpr h

theorem choiceOfLevelCover (H : modelsZF E)
    (L : HierarchyLaws E P false false a) (O : Laws E P false a q c)
    (cover : ∀ x, ∃ i m, level E P false false a i m ∧ E x m) :
    Core.satisfies E choiceAx default := by
  apply (choiceEquivalences E H).1.mpr
  apply Enumeration.wellIff.mpr
  intro A
  obtain ⟨r,wo,_⟩ := restrictLevelOrder H L O A (cover A)
  exact ⟨r,wo⟩

theorem constructibleChoice : Specs.JointFoundations.FND02.constructibleChoice_type.{w} := by
  obtain ⟨P,T,hT,agree⟩ := hierarchyAbsoluteness.{w}
  obtain ⟨q,hq⟩ := ordersExist.{w} P false
  refine ⟨P,q,classOrder false q,?_⟩
  intro M _ E H
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,codes⟩ := (agree E H).1 o ho
  refine ⟨⟨o,ho,D,l,r,codes⟩,?_⟩
  have C : Context D P := ⟨H,ho,l,r⟩
  let K := {x : M | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}
  have model : innerModel E ZF K := by
    have e : K = {x | ∃ i m, level E P false false o i m ∧ E x m} :=
      Set.ext fun x => inL_iff_level C (fun _ => x) () o
    rw [e]
    exact ((hierarchyZF E H o ho D P l r).2 o).1.1
  let a₀ : K := ⟨o,model.2.1 o ((Reflection.ordIff E o).mpr (Verify.omegaOrd H ho))⟩
  let : Nonempty K := ⟨a₀⟩
  let R := sub E K
  have Z : modelsZF R := model.2.2
  have d : Down E K := model.1
  obtain ⟨w,hi,hw,pw,⟨B,lb,rep,_,I,A,_⟩,st⟩ :=
    (agree E H).2 K d (fun σ hs => Z σ (hT hs))
  have Bc : Context B P := ⟨H,hw,lb,rep⟩
  have J : Context I P := ⟨Z,hi,A.1,A.2.1⟩
  have step := st.2.2.2 false false
  -- Lift each ambient witness at the very same ordinal into the inner model.
  have cover (a x : K) : ∃ i m, level R P false false a i m ∧ R x m := by
    obtain ⟨i,m,hm,hx⟩ := (inL_iff_level C (fun _ => x.val) () a.val).mp x.property
    have L := hierarchyLaws C false false a.val
    have oi := (L.2.1 i m hm).1
    let j : K := ⟨i,model.2.1 i ((Reflection.ordIff E i).mpr oi)⟩
    obtain ⟨n,hn,_⟩ := (step a j).2.1 oi
    have e : m = n.val := (L.1 i oi).unique hm (((step a j).2.2 n).mp hn)
    rw [e] at hx
    exact ⟨j,n,hn,hx⟩
  refine ⟨model,⟨a₀⟩,choiceOfLevelCover Z (hierarchyLaws J false false a₀)
    (orderLaws J (hq J a₀)) (cover a₀),?_⟩
  intro _ a
  have U := orderLaws J (hq J a)
  have O := orderLaws Bc (hq Bc a.val)
  refine ⟨O,U,cover a,?_,fun X => restrictLevelOrder Z
    (hierarchyLaws J false false a) U X (cover a X)⟩
  intro x y
  obtain ⟨i,m,hm,hy⟩ := cover a y
  have oi := ((hierarchyLaws J false false a).2.1 i m hm).1
  have same := absolute d Bc J A pw (hq Bc a.val) (hq J a) i
  obtain ⟨s,hs,hs'⟩ := same (by
    intro j hj
    have oj : isOrdSet R j := hj.elim (fun h => ordMember oi h) (fun h => h.symm ▸ oi)
    obtain ⟨n,hn,_⟩ := (hierarchyLaws J false false a).1 j oj
    exact ⟨n,hn,((step a j).2.2 n).mp hn,by simp⟩) i (.inr rfl)
  exact (U.2.2.2.1 i m s hm hs y hy x).trans ((valueIff d s x y).trans
    (O.2.2.2.1 i.val m.val s.val (((step a i).2.2 m).mp hm) hs' y.val hy x.val).symm)

end JointFoundations.FND02
