import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WoodinSize
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Woodin
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a1
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u
namespace PC2D1.FND06.WoodinSize
open Core Reflection ExtenderTruth.Codes Woodin
noncomputable section
variable {M : Type u} [Nonempty M] {r : M → M → Prop} {δ H κ μ : M}
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private selfCof selfCard higher realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realRegular realInitial realOmegaSet realTwo realMaps from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

section
variable {B : Base M M} (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
  (E : Extender B) {α : M} {e : Below B.r α → Rep B}

-- A coded segment cannot name a strictly smaller constant below the critical point.
include U Z in
theorem noDrop (oa : isOrdSet B.r α) (sg : Segment E.toShort α e)
    {rank : Rep B → Ordinal.{0}} (Lw : Laws E.toShort rank)
    {j : M → Ult E.toShort rank} {c : M → Fn B}
    (hc : ∀ q i, value (c q) i = q)
    (hj : ∀ q a, j q = name E.toShort rank (c q,a))
    (small : ∀ a, B.r a B.κ → ∀ y, edge E.toShort rank y (j a) →
      ∃ i, B.r i a ∧ j i = y)
    (i : Below B.r α) (d : M) (hd : B.r d B.κ) (lt : B.r d i.val)
    (eq : j d = name E.toShort rank (e i)) : False := by
  have zf : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨⟨g,hg,ge⟩,seg⟩ := sg
  obtain ⟨h,ch⟩ := coding (B := B) zf
  have dr : Def₂ B.r (related E.toShort) := relatedD U zf ch E.codes
  let P := fun x => B.r x α ∧ ∃ y p q, B.r y B.κ ∧ B.r y x ∧
    graphValue B.r g x p ∧ constPair B y q ∧ related E.toShort p q
  have dp : D B.r (fun s : Unit → M => P (s ())) := by
    unfold P
    repeat' first | apply memC | apply D.mem | apply graphC | apply constD | apply dr |
      apply D.and | apply D.ex
  let N := name E.toShort rank
  have make (a : Below B.r α) (b : M) (hb : B.r b B.κ) (l : B.r b a.val)
      (m : j b = N (e a)) : P a.val := by
    obtain ⟨p,hp,kp⟩ := ge a
    let t : Rep B := (c b,⟨B.κ,B.lt⟩)
    obtain ⟨q,kq⟩ := pairTotal zf t
    refine ⟨a.property,b,p,q,hb,l,hp,(constReal U _ _).mpr ⟨t,kq,hc b⟩,?_⟩
    rw [fiberEq zf Lw kp]
    exact ⟨t,m.symm.trans (hj b _),kq⟩
  obtain ⟨x,⟨_,⟨hx,y,p,q,hy,l,hp,hq,rel⟩,mn⟩,_⟩ :=
    Reflection.least zf (P := P) dp ⟨_,ordMember oa i.property,make i d hd lt eq⟩
  let a : Below B.r α := ⟨x,hx⟩
  obtain ⟨p',hp',kp⟩ := ge a
  obtain rfl := (hg.1.2 x hx).unique hp hp'
  rw [fiberEq zf Lw kp] at rel
  obtain ⟨t,et,kt⟩ := rel
  obtain ⟨t',kt',ht⟩ := (constReal U _ _).mp hq
  obtain rfl := pairInj zf kt kt'
  have ey : N (e a) = j y := by
    rw [hj y t.2]
    apply et.trans
    apply (Lw.equal _ _).mpr
    apply (eqIff (fragment U zf (Z _ (.inl rfl))) E.toShort _ _).mpr
    apply (bigTrue E.toShort).mono
    intro w _
    exact (ht (w t.2)).trans (hc y (w t.2)).symm
  let b : Below B.r α := ⟨y,oa.1 x hx y l⟩
  have hmem : edge E.toShort rank (N (e b)) (j y) := by
    rw [← ey]
    exact (Lw.member _ _).mpr ((seg a _).mpr ⟨b,l,(Lw.equal _ _).mp rfl⟩)
  obtain ⟨v,hv,ev⟩ := small y hy _ hmem
  exact mn y l (make b v (SeedOrdinal.transitive B.small.ord y hy v hv) hv ev)
end

theorem testPoint (Z : SetTheory.models r Core.ZFC) (s : StrongBelow r δ H κ)
    (i α : M) (hi : r i H) (ia : r i α) (ha : r α δ) :
    Measure.measurable r κ ∧ (∃ x, r x H ∧ r x κ) ∧
    ∀ A b, setIncl r H A → sameSize r A b → r b κ → ¬ setIncl r κ i := by
  have oa := ordMember s.1.1 ha
  obtain ⟨B,rfl,U,rfl,E,w⟩ := s.2.2.2 α ha
  obtain ⟨build,m⟩ := D01_09a1.onUniverse.{u,0} U Z E
  let rank : Rep B → Ordinal.{0} := fun _ => 0
  have Lw := (build rank).1.1
  obtain ⟨c,j,hc,hj,el,_⟩ := Lw.embedding
  letI : Nonempty (Ult E.toShort rank) := ⟨j B.cut⟩
  have elem : SetTheory.elementary B.r (edge E.toShort rank) j := by
    rw [← U.rel]
    exact el
  obtain ⟨D,e,hd,sg,_,_,tr⟩ := w
  let a : Below B.r α := ⟨i,ia⟩
  let z := name E.toShort rank (e a)
  have hz : edge E.toShort rank z (j D) := by
    rw [hj D ⟨B.κ,B.lt⟩]
    exact (Lw.member _ _).mpr ((tr a).mpr hi _ (hc D) _)
  refine ⟨m,?_,?_⟩
  · have t := elem (Core.exist (Core.mem none (some (0 : Fin 1)))) (fun _ => D)
    simp only [Core.satisfies,existClause,memReal,Option.elim,Function.comp_apply] at t
    obtain ⟨x,hx⟩ := t.mpr ⟨z,hz⟩
    exact ⟨x,(hd x).mp hx⟩
  intro A b sub sz bk ki
  have t := elem (Core.ball (0 : Fin 2) (Core.mem none (some 1))) ![D,A]
  simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,
    Option.elim,Function.comp_apply] at t
  have za : edge E.toShort rank z (j A) :=
    t.mp (fun x hx => sub x ((hd x).mp hx).1) z hz
  have zf : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨I,S⟩ := SeedOrdinal.seeds (fragment U zf (Z _ (.inl rfl))) E.toShort rank c j hc hj
  have fixed (x : B.K) : j x.val = name E.toShort rank (I,B.lift x) := by
    rw [← U.coord x,S.fixed]
  have small (x : M) (hx : B.r x B.κ) (y) (hy : edge E.toShort rank y (j x)) :
      ∃ v, B.r v x ∧ j v = y := by
    have eq : j x = _ := fixed ⟨x,hx⟩
    rw [eq,S.initial] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨v.val,hv,fixed ⟨v.val,SeedOrdinal.transitive B.small.ord x hx _ hv⟩⟩
  obtain ⟨d,_,eq⟩ := D01_09a1.noNew elem small bk sz z za
  have dk := ((hd d).mp ((elem (Core.mem (0 : Fin 2) 1) ![d,D]).mpr
    (show edge E.toShort rank (j d) (j D) from eq.symm ▸ hz))).2
  exact noDrop U Z E oa sg Lw hc hj small a d dk (ki d dk) eq

theorem size : Expected.size.{u} := by
  intro M _ r Z δ W
  have zf : modelsZF r := fun σ h => Z σ (.inr h)
  obtain ⟨init,⟨w,ow,wd⟩,wood⟩ := W
  have od := init.1
  have sub := od.1 w wd
  have lim := infiniteInitialLimit r zf δ w init ow sub
  have many : ∀ β, r β δ → ∃ κ, r β κ ∧ r κ δ ∧ Measure.measurable r κ := by
    intro β hb
    obtain ⟨H,hH⟩ := cut zf δ (fun x => x = β) (Core.eq none (some (0 : Fin 1)))
      (fun _ => β) (fun _ => Iff.rfl)
    obtain ⟨κ,s⟩ := wood H (fun x hx => ((hH x).mp hx).1)
    obtain ⟨α,ha,l⟩ := higher od lim hb
    obtain ⟨m,⟨x,hx,xk⟩,_⟩ := testPoint Z s β α ((hH β).mpr ⟨hb,rfl⟩) l ha
    exact ⟨κ,((hH x).mp hx).2 ▸ xk,s.2.2.1,m⟩
  refine ⟨?_,many⟩
  have reg : isCofinality r δ δ := by
    refine ⟨⟨δ,selfCof od,selfCard zf init⟩,?_⟩
    rintro μ hm ⟨A,cof,card⟩
    obtain ⟨H,hH⟩ := cut zf A (fun x => r μ x) (Core.mem (some (0 : Fin 1)) none)
      (fun _ => μ) (fun _ => Iff.rfl)
    obtain ⟨κ,s⟩ := wood H (fun x hx => cof.2.1 x ((hH x).mp hx).1)
    have above (x : M) (hx : r x δ) : ∃ y, r y A ∧ r x y := by
      obtain ⟨t,ht,xt⟩ := higher od lim hx
      obtain ⟨y,hy,l|e⟩ := cof.2.2 t ht
      · exact ⟨y,hy,(ordMember od (cof.2.1 y hy)).1 t l x xt⟩
      · exact ⟨y,hy,e ▸ xt⟩
    obtain ⟨y,hy,my⟩ := above μ hm
    obtain ⟨α,ha,ya⟩ := higher od lim (cof.2.1 y hy)
    obtain ⟨_,⟨x,hx,xk⟩,_⟩ := testPoint Z s y α ((hH y).mpr ⟨hy,my⟩) ya ha
    have ok := ordMember od s.2.2.1
    have mk := ok.1 x xk μ ((hH x).mp hx).2
    obtain ⟨i,hi,ki⟩ := above κ s.2.2.1
    have oi := ordMember od (cof.2.1 i hi)
    obtain ⟨a,had,ia⟩ := higher od lim (cof.2.1 i hi)
    have ih := (hH i).mpr ⟨hi,oi.1 κ ki μ mk⟩
    exact (testPoint Z s i a ih ia had).2.2 A μ (fun v hv => ((hH v).mp hv).1)
      card.2.1 mk (oi.1 κ ki)
  let _ := Core.interpret r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc]
  refine ⟨init,⟨w,ow,sub⟩,reg,⟨w,wd,ow⟩,init,?_⟩
  intro i hi ii
  obtain ⟨κ,ik,kd,m⟩ := many i hi
  have strong := Measure.stronglyInaccessible r Z κ m
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc] at strong
  obtain ⟨_,_,_,_,_,bound⟩ := strong
  obtain ⟨b,bk,hb⟩ := bound i ik ii
  exact ⟨b,od.1 κ kd b bk,hb⟩
end
end PC2D1.FND06.WoodinSize
