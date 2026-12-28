import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PriestleyRecovery
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactHausdorff
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Topology.Syntax
open private memReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private power cut build valSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private flipComp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP

namespace JointFoundations.FND07.Points
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {X T R A z i u Y Q S W f F : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

open private unionSet interExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private closed total from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime

theorem continuousOfSubbasis (H : modelsZF E) (t : Topology.isTopology E X T)
    (w : leastTopology E Y S W) (g : graphOn E f X)
    (r : ∀ x y, graphValue E f x y → E y Y)
    (s : ∀ V, E V S → ∃ U, E U T ∧ Topology.preimage E X f V U) :
    Topology.isContinuous E X T Y W f := by
  obtain ⟨P,p⟩ := power H Y
  obtain ⟨B,b⟩ := cut H P (fun V => ∃ U, E U T ∧ Topology.preimage E X f V U)
    (bex (↑₁ 0) (preimageF (↑₂ 1) (↑₂ 2) v1 v0)) ![T,X,f] (by
      intro V
      let _ := interpret E
      simp only [satisfies,bex,existClause,Formula.realize_inf,memReal,preimageSemantics,Option.elim]
      rfl)
  have sub (V) (h : E V B) := (p V).mp ((b V).mp h).1
  have sb : incl E S B := fun V h => (b V).mpr ⟨(p V).mpr (w.1.1 V (w.2.1 V h)),s V h⟩
  refine ⟨t,w.1,g,r,fun V h => ((b V).mp (w.2.2 B ?_ sb V h)).2⟩
  refine ⟨sub,?_,?_,?_,?_⟩
  · obtain ⟨a,o,d⟩ := t.2.1
    exact ⟨a,(b a).mpr ⟨(p a).mpr fun x h => (d x h).elim,a,o,
      fun x => iff_of_false (d x) fun ⟨_,y,h,_⟩ => d y h⟩,d⟩
  · refine (b Y).mpr ⟨(p Y).mpr fun _ h => h,X,t.2.2.1,fun x => ⟨fun h => ?_,And.left⟩⟩
    obtain ⟨y,e⟩ := (g.1.1 x).mp h
    exact ⟨h,y,r x y e,e⟩
  · intro C c
    obtain ⟨V,v⟩ := unionSet H C
    obtain ⟨D,d⟩ := cut H T (fun U => ∃ Z, E Z C ∧ Topology.preimage E X f Z U)
      (bex (↑₁ 0) (preimageF (↑₂ 1) (↑₂ 2) v0 v1)) ![C,X,f] (by
        intro U
        let _ := interpret E
        simp only [satisfies,bex,existClause,Formula.realize_inf,memReal,preimageSemantics,Option.elim]
        rfl)
    obtain ⟨U,o,k⟩ := t.2.2.2.1 D fun Z h => ((d Z).mp h).1
    refine ⟨V,(b V).mpr ⟨(p V).mpr ?_,U,o,?_⟩,v⟩
    · intro y h
      obtain ⟨Z,l,m⟩ := (v y).mp h
      exact sub Z (c Z l) y m
    · intro x
      rw [k]
      constructor
      · rintro ⟨L,l,h⟩
        obtain ⟨_,Z,j,q⟩ := (d L).mp l
        obtain ⟨a,y,yz,e⟩ := (q x).mp h
        exact ⟨a,y,(v y).mpr ⟨Z,j,yz⟩,e⟩
      · rintro ⟨a,y,yv,e⟩
        obtain ⟨Z,j,yz⟩ := (v y).mp yv
        obtain ⟨L,l,q⟩ := ((b Z).mp (c Z j)).2
        exact ⟨L,(d L).mpr ⟨l,Z,j,q⟩,(q x).mpr ⟨a,y,yz,e⟩⟩
  · intro V h Z j
    obtain ⟨L,l,q⟩ := ((b V).mp h).2
    obtain ⟨N,n,a⟩ := ((b Z).mp j).2
    obtain ⟨U,o,k⟩ := t.2.2.2.2 L l N n
    obtain ⟨D,d⟩ := interExists H V Z
    refine ⟨D,(b D).mpr ⟨(p D).mpr (fun y m => sub V h y ((d y).mp m).1),U,o,?_⟩,d⟩
    intro x
    rw [k,q,a]
    constructor
    · rintro ⟨⟨hx,y,hy,e⟩,_,z,hz,i⟩
      have eq := (g.1.2 x hx).unique i e
      exact ⟨hx,y,(d y).mpr ⟨hy,eq ▸ hz⟩,e⟩
    · rintro ⟨hx,y,hy,e⟩
      exact ⟨⟨hx,y,((d y).mp hy).1,e⟩,hx,y,((d y).mp hy).2,e⟩


private theorem finiteConstraints (H : modelsZF E)
    (L : upsetLattice E X T R A z i u) (p : primeBoolFilter E A z X i u F)
    {D : M} (fd : Topology.isFinite E D)
    (d : ∀ B, E B D → E B F ∨ ∃ V, E V A ∧ ¬ E V F ∧ Topology.complement E X V B) :
    ∃ x, Topology.commonPoint E X D x := by
  obtain ⟨o,ho,n,hn,g,hg,hr⟩ := fd
  obtain ⟨⟨⟨sub,top,up,meet⟩,bot⟩,prime⟩ := p
  have lat := L.2.2.1.1
  have ops := L.2.2.2
  let P := fun m => ∃ U, E U F ∧ ∃ V, E V A ∧ ¬ E V F ∧
    ∀ j, E j m → ∀ B, graphValue E g j B → ∀ x, E x U → ¬ E x V → E x B
  let φ : Form (Option (Fin 3)) :=
    bex (↑₁ 0) (bex (↑₂ 1) ((mem v0 (↑₃ 0)).not ⊓
      ball v2 (univ ((eval (some (↑₄ 2)) v1 v0).imp
        (ball v3 ((mem v0 v3).not.imp (mem v0 v1)))))))
  have hs (m) : satisfies E φ (fun j => j.elim m ![F,A,g]) ↔ P m := by
    let _ := interpret E
    simp only [satisfies,φ,bex,ball,existClause,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_not,memReal,valSem,Option.elim]
    rfl
  have all : ∀ m, E m o → P m := by
    apply indBy H ho P φ ![F,A,g] hs
    · exact fun b hb => ⟨X,top,z,lat.1,bot,fun j h => (hb j h).elim⟩
    · rintro m s _ ns ⟨U,a,V,b,c,ih⟩
      by_cases hm : E m n
      · obtain ⟨B,hB⟩ := (hg.1.1 m).mp hm
        have step (J K) (hJ : E J F) (hK : E K A) (k : ¬ E K F)
            (h : ∀ x, E x J → ¬ E x K → E x U ∧ ¬ E x V ∧ E x B) : P s := by
          refine ⟨J,hJ,K,hK,k,?_⟩
          intro j hj C e x l r
          obtain ⟨xu,xv,xb⟩ := h x l r
          rcases (ns j).mp hj with hj|rfl
          · exact ih j hj C e x xu xv
          · exact (hg.1.2 j hm).unique hB e ▸ xb
        rcases d B ((hr B).mpr ⟨m,hB⟩) with h|⟨Z,hZ,out,comp⟩
        · obtain ⟨J,_,e⟩ := total H lat.2.2.1 (sub U a) (sub B h)
          have k := ((ops U B (sub U a) (sub B h)).2.1 J).mp e
          exact step J V (meet U B J a h e) b c fun x l r =>
            ⟨((k x).mp l).1,r,((k x).mp l).2⟩
        · obtain ⟨K,hK,e⟩ := total H lat.2.2.2.1 b hZ
          have k := ((ops V Z b hZ).2.2 K).mp e
          refine step U K a hK (fun h => (prime V Z K b hZ e h).elim c out) ?_
          intro x l r
          exact ⟨l,fun q => r ((k x).mpr (.inl q)),(comp x).mpr
            ⟨((L.1 U).mp (sub U a)).1.2.1 x l,fun q => r ((k x).mpr (.inr q))⟩⟩
      · refine ⟨U,a,V,b,c,?_⟩
        intro j hj C e
        rcases (ns j).mp hj with h|rfl
        · exact ih j h C e
        · exact (hm ((hg.1.1 j).mpr ⟨C,e⟩)).elim
  obtain ⟨U,a,V,b,c,k⟩ := all n hn
  have bad : ¬ incl E U V := fun h => c (up U V a b ((ops U V (sub U a) b).1.mpr h))
  unfold incl at bad
  push Not at bad
  obtain ⟨x,l,r⟩ := bad
  refine ⟨x,((L.1 U).mp (sub U a)).1.2.1 x l,fun B h => ?_⟩
  obtain ⟨j,e⟩ := (hr B).mp h
  exact k j ((hg.1.1 j).mpr ⟨B,e⟩) B e x l r


theorem primeRealized (H : modelsZF E) (compact : Topology.isCompact E X T)
    (L : upsetLattice E X T R A z i u) (p : primeBoolFilter E A z X i u F) :
    ∃ x, E x X ∧ ∀ U, E U F ↔ E U A ∧ E x U := by
  obtain ⟨C,c⟩ := cut H T (fun B => E B F ∨
      ∃ V, E V A ∧ ¬ E V F ∧ Topology.complement E X V B)
    (mem v0 (↑₁ 0) ⊔ bex (↑₁ 1) ((mem v0 (↑₂ 0)).not ⊓ complementF (↑₂ 2) v0 v1))
    ![F,A,X] (by
      intro B
      let _ := interpret E
      simp only [satisfies,bex,existClause,Formula.realize_sup,Formula.realize_inf,
        Formula.realize_not,memReal,complementSemantics,Option.elim]
      rfl)
  have sub := p.1.1.1
  have fam : Topology.familyOn E X C := fun B h => compact.1.1 B ((c B).mp h).1
  have cl (B) (h : E B C) : Topology.isClosed E X T B := by
    rcases ((c B).mp h).2 with a|⟨V,b,_,k⟩
    · exact ((L.1 B).mp (sub B a)).1.2
    · have v := ((L.1 V).mp b).1
      exact ⟨fam B h,V,v.1,flipComp v.2.1 k⟩
  obtain ⟨x,hx,k⟩ := (compact_iff_closed_fip E H X T compact.1).mp compact C cl
    ⟨fam,fun D h fd => finiteConstraints H L p fd fun B l => ((c B).mp (h B l)).2⟩
  refine ⟨x,hx,fun U => ⟨fun a => ⟨sub U a,k U ((c U).mpr
    ⟨((L.1 U).mp (sub U a)).1.1,.inl a⟩)⟩,?_⟩⟩
  rintro ⟨b,l⟩
  by_contra n
  obtain ⟨V,o,q⟩ := ((L.1 U).mp b).1.2.2
  exact ((q x).mp (k V ((c V).mpr ⟨o,.inr ⟨U,b,n,q⟩⟩))).2 l

omit [Nonempty M] in
private theorem evaluationPrime (L : upsetLattice E X T R A z i u)
    {x : M} (hx : E x X) (k : ∀ U, E U F ↔ E U A ∧ E x U) :
    primeBoolFilter E A z X i u F := by
  have lat := L.2.2.1.1
  have ops := L.2.2.2
  refine ⟨⟨⟨fun U h => ((k U).mp h).1,(k X).mpr ⟨lat.2.1,hx⟩,?_,?_⟩,
    fun h => L.2.1 x ((k z).mp h).2⟩,?_⟩
  · intro U V h b le
    obtain ⟨a,l⟩ := (k U).mp h
    exact (k V).mpr ⟨b,(ops U V a b).1.mp le x l⟩
  · intro U V D h j e
    obtain ⟨a,l⟩ := (k U).mp h
    obtain ⟨b,r⟩ := (k V).mp j
    exact (k D).mpr ⟨closed lat.2.2.1 a b e,(((ops U V a b).2.1 D).mp e x).mpr ⟨l,r⟩⟩
  · intro U V D a b e h
    exact ((((ops U V a b).2.2 D).mp e x).mp ((k D).mp h).2).imp
      (fun l => (k U).mpr ⟨a,l⟩) (fun r => (k V).mpr ⟨b,r⟩)


theorem priestleyRecovery : Specs.JointFoundations.FND07.Points.priestleyRecovery_type.{w} := by
  intro M _ E H X T R space A z i u L Y Q S W spec
  obtain ⟨compact,ord,sep⟩ := space
  have gen := spec.2.2.2.2
  have haus := (separation E Y W Q gen.1 spec.2.1
    (hatMap E H A z X i u L.2.2.1 Y Q S W spec).1).1
  obtain ⟨f,g,v⟩ := build H X (fun x F => ∀ U, E U F ↔ E U A ∧ E x U)
    (exactSet (mem v0 (↑₃ 0) ⊓ mem v2 v0) v0) (fun _ : Fin 1 => A) (by
      intro x F
      let _ := interpret E
      simp only [instanceRel,satisfies,exactSet,univClause,Formula.realize_iff,
        Formula.realize_inf,memReal,Option.elim]) (by
      intro x _
      obtain ⟨F,k⟩ := cut H A (fun U => E x U) (mem (some 0) none)
        (fun _ : Fin 1 => x) (fun _ => Iff.rfl)
      exact ⟨F,k,fun G l => extSet H fun U => (l U).trans (k U).symm⟩)
  have ran (x F) (e : graphValue E f x F) : E F Y :=
    (spec.1 F).mpr (evaluationPrime L ((v x F).mp e).1 ((v x F).mp e).2)
  have emb (x y F G) (e : graphValue E f x F) (d : graphValue E f y G) :
      graphValue E R x y ↔ graphValue E Q F G := by
    rw [spec.2.2.1 F G (ran x F e) (ran y G d)]
    obtain ⟨hx,k⟩ := (v x F).mp e
    obtain ⟨hy,l⟩ := (v y G).mp d
    constructor
    · intro r U h
      obtain ⟨a,b⟩ := (k U).mp h
      exact (l U).mpr ⟨a,((L.1 U).mp a).2 x b y hy r⟩
    · intro inc
      by_contra n
      obtain ⟨U,a,b,c⟩ := sep x hx y hy n
      exact c ((l U).mp (inc U ((k U).mpr ⟨(L.1 U).mpr a,b⟩))).2
  have bij (F) (a : E F Y) : ∃! x, graphValue E f x F := by
    obtain ⟨x,h⟩ := primeRealized H compact L ((spec.1 F).mp a)
    have e := (v x F).mpr h
    have r := spec.2.1.2.1 F a
    exact ⟨x,e,fun y d => ord.2.2.1 y x ((v y F).mp d).1 h.1
      ((emb y x F F d e).mpr r) ((emb x y F F e d).mpr r)⟩
  have cont : Topology.isContinuous E X T Y W f := by
    apply continuousOfSubbasis H compact.1 gen g ran
    intro B b
    obtain ⟨U,a,k⟩ := (spec.2.2.2.1 B).mp b
    obtain ⟨o,s,V,l,c⟩ := ((L.1 U).mp a).1
    rcases k with pos|neg
    · refine ⟨U,o,fun x => ⟨fun h => ?_,?_⟩⟩
      · obtain ⟨F,e⟩ := (g.1.1 x).mp (s x h)
        exact ⟨s x h,F,(pos F).mpr ⟨ran x F e,(((v x F).mp e).2 U).mpr ⟨a,h⟩⟩,e⟩
      · rintro ⟨_,F,h,e⟩
        exact ((((v x F).mp e).2 U).mp ((pos F).mp h).2).2
    · refine ⟨V,l,fun x => (c x).trans ⟨?_,?_⟩⟩
      · rintro ⟨hx,n⟩
        obtain ⟨F,e⟩ := (g.1.1 x).mp hx
        exact ⟨hx,F,(neg F).mpr ⟨ran x F e,fun h => n ((((v x F).mp e).2 U).mp h).2⟩,e⟩
      · rintro ⟨hx,F,h,e⟩
        exact ⟨hx,fun m => ((neg F).mp h).2 ((((v x F).mp e).2 U).mpr ⟨a,m⟩)⟩
  exact ⟨f,cont,v,emb,bij,compactBijectionHomeomorphism E H X T Y W f compact haus cont bij⟩

end JointFoundations.FND07.Points

