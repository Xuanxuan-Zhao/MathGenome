import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOperations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
open PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
open PC2D1.FND06.D01_09c2
universe u v t
namespace PC2D1.FND06.D01_09c4
noncomputable section
variable {M : Type u} {W : World M} {n m : ℕ}

theorem pull {X : Type v} {Y : Type t} {s : X → X → Prop} {r : Y → Y → Prop}
    {R : X → Y → Prop} (h : Diagram s r R) {x y c} (xy : R x y)
    (hc : Contains W r y c) : Contains W s x c := by
  obtain ⟨D,d,z,hz,zy⟩ := hc
  obtain ⟨u,hu⟩ := h.right xy z zy
  refine ⟨fun a b => ∃ i, R a i ∧ D i b,?_,u,⟨z,hu,hz⟩,(h.mem hu xy).mpr zy⟩
  constructor
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,e,f⟩
    exact (h.eq a e).trans (d.eq b f)
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,e,f⟩
    exact (h.mem a e).trans (d.mem b f)
  · rintro _ _ ⟨_,a,b⟩ i hi
    obtain ⟨j,hj⟩ := h.left a i hi
    obtain ⟨k,hk⟩ := d.left b j ((h.mem hj a).mp hi)
    exact ⟨k,j,hj,hk⟩
  · rintro _ _ ⟨_,a,b⟩ i hi
    obtain ⟨j,hj⟩ := d.right b i hi
    obtain ⟨k,hk⟩ := h.right a j ((d.mem hj b).mpr hi)
    exact ⟨k,j,hk,hj⟩

theorem domainMember [Nonempty M] {e : Over W} (fr : Fragment e.B)
    (ρ : ExtenderTruth.Rep e.B → Ordinal.{0}) (d : M → Fn e.B)
    (j : M → Ult e.E.toShort ρ) (hd : ∀ q i, value (d q) i = q)
    (hj : ∀ q a, j q = name e.E.toShort ρ (d q,a))
    {τ} (ht : W.r τ e.B.support) :
    Contains W (edge e.E.toShort ρ) (j e.B.κ) τ := by
  obtain ⟨I,H⟩ := SeedOrdinal.seeds fr e.E.toShort ρ d j hd hj
  let f := fun b : e.B.Lg => name e.E.toShort ρ (I,b)
  have rel (a b : e.B.Lg) : edge e.E.toShort ρ (f a) (f b) ↔ W.r a.val b.val := by
    rw [← e.ambient]
    exact (H.initial b _).trans ⟨by rintro ⟨i,hi,h⟩; rwa [H.injective h],fun h => ⟨a,h,rfl⟩⟩
  let b : e.B.Lg := ⟨τ,by rwa [e.ambient]⟩
  refine ⟨fun x y => ∃ i, x = f i ∧ y = i.val,?_,f b,⟨b,rfl,rfl⟩,e.cut ▸ H.height.2 b⟩
  constructor
  · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact ⟨fun h => congrArg Subtype.val (H.injective h),fun h => congrArg f (Subtype.ext h)⟩
  · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact rel i j
  · rintro _ _ ⟨i,rfl,rfl⟩ x hx
    obtain ⟨a,_,ha⟩ := (H.initial i x).mp hx
    exact ⟨_,a,ha,rfl⟩
  · rintro _ _ ⟨i,rfl,rfl⟩ x hx
    have o := (ordinalRealize e.B.r (fun _ => e.B.support) ()).2.1.mp e.B.large.ord
    rw [← e.ambient] at hx
    exact ⟨_,⟨x,o.1 _ i.property _ hx⟩,rfl,rfl⟩

def atomCode (W : World M) (p : Fin n ↪ Fin m) (y : M) :=
  code W (nameCode W) (.lower p (.param y) .delta Name.slot)

section
variable [Nonempty M] (H : modelsZF W.r)
include H

theorem renameAtom (p : Fin n ↪ Fin m) {y l} (hy : inV W y l) (o : Option M) :
    Internal.rename W (W.num n) l none o (atomCode W p y) (atomCode W p y) := by
  let v := fun i : Fin n => W.pair (W.num 0) (W.num i.val)
  unfold Internal.rename
  refine deriveAtom fun _ => .inl (.inr (.inr (.inl
    ⟨_,_,_,_,_,_,_,_,_,injectionValid H p,rfl,?_,?_,?_,rfl⟩)))
  · exact baseTerm (.inr (.inr (.inr ⟨_,hy,rfl,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  · exact vectorArgs H v v fun i => baseTerm (.inl ⟨_,numMem W i.isLt,rfl,_,rfl,rfl⟩)

theorem renameFixed (p : Fin n ↪ Fin m) {y l d} (hy : inV W y l)
    (h : Internal.rename W (W.num n) l none (some l) (atomCode W p y) d) :
    atomCode W p y = d := by
  have unique : Functional (Internal.term W false
      (Internal.free W (W.num n) l none (some l)) (W.num 0)) := by
    have read {x z} (a : Internal.term W false
        (Internal.free W (W.num n) l none (some l)) (W.num 0) x z) :
        Internal.free W (W.num n) l none (some l) x z := by
      obtain ⟨g,hg,s⟩ := a
      rcases s _ _ _ hg with ⟨_,r⟩|⟨i,j,e,_⟩
      · exact r
      · exact (zero_ne_pair W i j e).elim
    intro x a b ha hb
    have r := read ha
    have s := read hb
    simp [Internal.free,Option.elim] at r s
    rcases r with ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩ <;>
      simp [pairEq,numEq] at s <;> grind
  have get {b} (r : Internal.rename W (W.num n) l none (some l) (atomCode W p y) b) :
      Internal.atom W (Internal.term W false (Internal.free W (W.num n) l none (some l))
        (W.num 0)) (atomCode W p y) b := by
    obtain ⟨g,hg,s⟩ := r
    rcases s _ _ _ hg with a|⟨_,_,_,_,e,_⟩|⟨_,_,e,_⟩
    · exact a
    all_goals cases W.num_injective (W.pair_injective e).1
  exact atomUnique H unique _ _ _ (get (renameAtom H p hy _)) (get h)

theorem atomTruth {A : Stage M} {η l δ y} {x : Fin n → M} (p : Fin n ↪ Fin m)
    (hy : inV W y l)
    (h : Internal.L W A (W.num n) (W.num m) (injectionCode W p) y δ (vectorCode W n x)) :
    atomCode W p y ∈ Internal.completeType W (fun _ => A) η (W.num n) l δ (vectorCode W n x) := by
  refine ⟨renameAtom H p hy none,?_⟩
  unfold Internal.truth
  dsimp only
  refine deriveAtom fun _ => .inl ⟨W.pair (W.num 4) (W.pair (W.num n)
    (W.pair (W.num m) (W.pair (injectionCode W p) (W.pair y
      (W.pair δ (vectorCode W n x)))))),?_,.inl ⟨rfl,.inr (.inl ⟨_,rfl,h⟩)⟩⟩
  refine .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,injectionValid H p,rfl,?_,?_,?_,rfl⟩))
  · exact baseTerm (.inr (.inr (.inr ⟨hy,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  · exact vectorArgs H (fun i : Fin n => W.pair (W.num 0) (W.num i.val)) x fun i =>
      baseTerm (.inl ⟨_,numMem W i.isLt,rfl,vectorGet H x i⟩)

theorem persist {A : M → Stage M} (ha : Hierarchy W A) {ζ η δ κ b d}
    (p : Fin n ↪ Fin m) {x : Fin n → M}
    (r : Realizes W A ζ δ x ⟨κ,b⟩) (s : Realizes W A η δ x ⟨κ,d⟩)
    (lt : W.r ζ η) (y : M) (h : W.r (atomCode W p y) b) :
    W.r (atomCode W p y) d := by
  have ht := (Set.ext_iff.mp r.2.2.2.2 _).mp h
  apply (Set.ext_iff.mp s.2.2.2.2 _).mpr
  refine ⟨ht.1,?_⟩
  obtain ⟨g,hg,step⟩ := ht.2
  rcases step _ _ _ hg with ⟨z,hz,sign⟩|⟨_,_,_,_,e,_⟩|⟨_,e,_⟩
  case inr.inl => cases W.num_injective (W.pair_injective e).1
  case inr.inr => cases W.num_injective (W.pair_injective e).1
  have hold := sign.elim And.right (fun h => by cases W.num_injective h.1)
  have move (i j q c t u) (hL : Internal.L W (A ζ) i j q c t u) :
      Internal.L W (A η) i j q c t u := by
    obtain ⟨hc,ht,⟨hn,hv,hx⟩,a,v,ν,k,b,z,hν,eq,rr,hm⟩ :=
      ((ha ζ r.2.2.1.1).1 _ _ _ _ _ _).mp hL
    have o := s.2.2.1.1
    refine ((ha η o).1 _ _ _ _ _ _).mpr ⟨inVMono H o lt hc,inVMono H o lt ht,
      ⟨hn,hv,?_⟩,a,v,ν,k,b,z,((ordinalRealize W.r (fun _ => η) ()).2.1.mp o).1 _ lt _ hν,
      eq,rr,hm⟩
    intro i hi
    obtain ⟨w,hw,hw'⟩ := hx i hi
    exact ⟨_,hw,inVMono H o lt hw'⟩
  unfold Internal.truth
  dsimp only
  refine deriveAtom fun _ => .inl ⟨z,hz,.inl ⟨rfl,?_⟩⟩
  rcases hz with ⟨e,_⟩|⟨k,_,_,_,_,hk,e,_⟩|⟨i,j,q,_,_,_,c,t,u,_,_,_,_,_,rfl⟩|
    ⟨_,_,_,_,_,_,_,_,e,_⟩
  · exact (pair_ne_zero W _ _ e).elim
  · rcases hk with rfl|rfl|rfl <;> cases W.num_injective (W.pair_injective e).1
  · simp [Internal.holds,pairEq,numEq] at hold ⊢
    exact move i j q c t u hold
  · cases W.num_injective (W.pair_injective e).1

theorem recordOf {A : M → Stage M} {η δ} {x : Fin n → M} {a : Fields M n}
    (r : Realizes W A η δ x a) : Record W a :=
  ⟨numNat H _,r.1,fun c hc => ((Set.ext_iff.mp r.2.2.2.2 c).mp hc).1⟩
end

open Reflection FirstOrder.Language
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

section
variable [Nonempty M]
theorem ord {x} (o : IsOrdinal W.r x) : isOrdSet W.r x :=
  (ordinalRealize W.r (fun _ => x) ()).2.1.mp o

theorem gap (Z : SetTheory.models W.r Core.ZFC) {δ a}
    (hδ : Inacc W δ) (ha : W.r a δ)
    (hw : ∃ o, Omega.leastInductive W.r o ∧ W.r o a) :
    ∃ l, PlusOmega W a l ∧ W.r l δ := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ac := Z Core.choiceAx (.inl rfl)
  have reg : Core.satisfies W.r (Core.regularCardinal ()) (fun _ => δ) := by
    let _ := Core.interpret W.r
    simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Formula.realize_inf] at hδ
    exact hδ.1.1
  obtain ⟨inf,cof⟩ := (cofinalRealize W.r (fun _ => δ) () ()).2.2.mp reg
  obtain ⟨init,_⟩ := (sizeRealize W.r (fun _ => δ) () ()).2.2.2.mp inf
  have od := init.1
  have oa := ordMember od ha
  obtain ⟨o,ho,wo⟩ := hw
  have wδ := od.1 _ ha _ wo
  have ow := ordMember oa wo
  have lim := infiniteInitialLimit W.r H δ o init ho (od.1 _ wδ)
  obtain ⟨A,op⟩ := Iteration.sums.{u}
  obtain ⟨add,S⟩ := op W.r H
  obtain ⟨f,⟨hf,hv⟩,_⟩ := exactGraph W.r H A (fun _ => a) o (by
    intro i hi
    simp only [(S.closed a oa i (ordMember ow hi)).2]
    exact ⟨_,rfl,fun _ e => e⟩)
  have val (i y) : graphValue W.r f i y ↔ W.r i o ∧ y = add a i := by
    rw [hv]
    exact and_congr_right fun hi => (S.closed a oa i (ordMember ow hi)).2 y
  have up (t) (ot : isOrdSet W.r t) (at' : W.r a t)
      (lt : ∀ x, W.r x t → ∃ y, W.r x y ∧ W.r y t) :
      ∀ i, W.r i o → W.r (add a i) t := by
    let P := fun i => W.r i o → ∀ y, graphValue W.r f i y → W.r y t
    have dp : D W.r (fun s : Unit → M => P (s ())) := by
      unfold P
      exact (dparam () o).imp (D.all ((dgraph f (some ()) none).imp (dparam none t)))
    intro i hi
    refine setInduction H dp ?_ i hi _ ((val i _).mpr ⟨hi,rfl⟩)
    intro j ih hj y hy
    rw [((val _ _).mp hy).2]
    rcases ((omegaOrder W.r H o ho).2 j hj).2.2.1 with z|⟨k,hk,s⟩
    · rwa [(S.run a oa).zero j (ordMember ow hj) z]
    obtain ⟨u,ku,ut⟩ := lt _ (ih k ((s k).mpr (.inr rfl)) hk _ ((val _ _).mpr ⟨hk,rfl⟩))
    have sub : setIncl W.r (add a j) u := by
      intro x hx
      rcases (S.succ oa (ordMember ow hj) s x).mp hx with e|rfl
      · exact (ordMember ot ut).1 _ ku _ e
      · exact ku
    rcases (ordinalComparison W.r H _ _ (S.ord oa (ordMember ow hj))
      (ordMember ot ut)).2.2.2.1.mp sub with e|e
    · exact ot.1 _ ut _ e
    · rwa [e]
  have below := up δ od ha (by
    intro x hx
    obtain ⟨y,hy,h⟩ := Iteration.later H od lim hx
    exact ⟨y,h,hy⟩)
  obtain ⟨z,hz,zero⟩ := ho.1.1
  have al : W.r a (add a o) :=
    (S.range H oa ow _).mpr (.inr ⟨z,hz,((S.run a oa).zero z (ordMember ow hz) zero).symm⟩)
  have ol := S.ord oa ow
  refine ⟨add a o,⟨⟨(ordinalRealize W.r (fun _ => add a o) ()).2.1.mpr ol,
    ⟨o,(UP.omegaReal o).mpr ho,ol.1 _ al _ wo⟩,?_⟩,al,?_⟩,?_⟩
  · intro x hx
    rcases (S.range H oa ow x).mp hx with h|⟨i,hi,rfl⟩
    · exact ⟨a,h,al⟩
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    exact ⟨_,S.strict H oa j (ordMember ow hj) i ((s _).mpr (.inr rfl)),S.strict H oa o ow j hj⟩
  · intro t ht at'
    apply Or.symm
    apply (ordinalComparison W.r H _ _ ol (ord ht.1)).2.2.2.1.mp
    intro x hx
    rcases (S.range H oa ow x).mp hx with h|⟨i,hi,rfl⟩
    · exact (ord ht.1).1 _ at' _ h
    · exact up t (ord ht.1) at' ht.2.2 i hi
  obtain ⟨r,hr,_⟩ := existsRange W.r H f
  obtain ⟨k,⟨ck,_⟩,_⟩ := cardinalExists W.r H ac r
  have kd : W.r k δ := by
    have inj := injectionTrans H (sizeInjections H ck.2.1).2 (rangeInj H ow hf hr)
    rcases (ordinalComparison W.r H k δ ck.1 od).1 with h|h|h
    · exact h
    · subst k
      exact (init.2 _ wδ (cantorBernstein W.r H _ _ inj (inclusionInjection H (od.1 _ wδ)))).elim
    · exact (init.2 _ wδ (cantorBernstein W.r H _ _
        (injectionTrans H (inclusionInjection H (ck.1.1 _ h)) inj) (inclusionInjection H (od.1 _ wδ)))).elim
  rcases (ordinalComparison W.r H _ _ ol od).1 with h|h|h
  · exact h
  all_goals
    exfalso
    apply cof.2 k kd
    refine ⟨r,⟨od,?_,?_⟩,ck⟩
    · intro y hy
      obtain ⟨i,hi⟩ := (hr y).mp hy
      obtain ⟨e,rfl⟩ := (val _ _).mp hi
      exact below i e
    · intro x hx
      have xl : W.r x (add a o) := by first | exact ol.1 _ h _ hx | rwa [h]
      rcases (S.range H oa ow x).mp xl with t|⟨i,hi,rfl⟩
      · exact ⟨a,(hr _).mpr ⟨z,(val _ _).mpr ⟨hz,((S.run a oa).zero z (ordMember ow hz) zero).symm⟩⟩,.inl t⟩
      · exact ⟨_,(hr _).mpr ⟨i,(val _ _).mpr ⟨hi,rfl⟩⟩,.inr rfl⟩
end

section
variable [Nonempty M] {e : Over W}
theorem ub (e : Over W) : UniverseBase e.B :=
  ⟨e.ground.trans e.ambient.symm,e.cut,e.id⟩

theorem seedEdge (fr : Fragment e.B) (ρ : ExtenderTruth.Rep e.B → Ordinal.{0})
    (f g : Fn e.B) (i j : e.B.Lg) :
    seedMem W e f.val i g.val j ↔
      edge e.E.toShort ρ (name e.E.toShort ρ (f,i)) (name e.E.toShort ρ (g,j)) := by
  have ev (v : Fn e.B) (a : e.B.K) (x) : graphValue W.r v.val a.val x ↔ value v a = x := by
    rw [← e.ambient]
    exact Codes.valReal (ub e) v a x
  rw [(ultrapower fr e.E.toShort ρ).member]
  unfold seedMem
  have iff (a b : e.B.K) : (∃ x y, graphValue W.r f.val a.val x ∧
      graphValue W.r g.val b.val y ∧ W.r x y) ↔ W.r (value f a) (value g b) := by
    simp [ev,eq_comm]
  simp only [iff]
  constructor
  · rintro ⟨X,h,t⟩
    refine ⟨_,⟨X,?_,fun _ => Iff.rfl⟩,t⟩
    intro a
    rw [e.ground]
    exact (h (a 0) (a 1)).symm
  · rintro ⟨D,⟨X,h,k⟩,t⟩
    refine ⟨X,fun a b => ?_,(k _).mp t⟩
    have r := (h ![a,b]).symm
    rw [e.ground] at r
    exact r

theorem localDef (H : modelsZF W.r) (e : Over W) (ρ : ExtenderTruth.Rep e.B → Ordinal.{0})
    (fr : Fragment e.B) (a C : M) :
    D W.r (fun s : Unit → M => ∀ x y, links e ρ a C x (s ()) →
      links e ρ a C y (s ()) → x = y) := by
  have Z : modelsZF e.B.r := by rwa [e.ambient]
  obtain ⟨h,hc⟩ := Codes.coding (B := e.B) Z
  let P := fun f i z => graphOn W.r f e.B.κ ∧ W.r i e.B.support ∧
    (∀ j y, graphValue W.r f j y → W.r y a) ∧
    ∃ p, kuratowski W.r f i p ∧ graphValue W.r C p z
  have dp {α : Type} (f i z : α) : D W.r (fun s => P (s f) (s i) (s z)) := by
    unfold P
    repeat' first | apply Codes.fnD | apply Codes.memC | apply graphD | apply Codes.graphC |
      apply Codes.pairD | apply D.and | apply D.all | apply D.imp | apply D.ex
  have dt {α : Type} (f i g j : α) : D W.r (fun s =>
      Codes.testEq e.B h e.E.graph (s f) (s i) (s g) (s j)) := by
    rw [← e.ambient]
    exact Codes.testD _ _ _ _ _ _ _
  let Q := fun z => ∀ f i g j, P f i z → P g j z → Codes.testEq e.B h e.E.graph f i g j
  have dq : D W.r (fun s : Unit → M => Q (s ())) := by
    unfold Q
    repeat' first | apply dp | apply dt | apply D.all | apply D.imp
  have ev (v : Fn e.B) (i : e.B.K) (x) : graphValue W.r v.val i.val x ↔ value v i = x := by
    rw [← e.ambient]
    exact Codes.valReal (ub e) v i x
  have get {f i z} (p : P f i z) : ∃ (v : Fn e.B) (b : e.B.Lg),
      v.val = f ∧ b.val = i ∧ links e ρ a C (name e.E.toShort ρ (v,b)) z := by
    obtain ⟨hf,hi,sub,r,hp,hr⟩ := p
    let v : Fn e.B := ⟨f,by rw [e.ground,e.cut]; exact hf⟩
    let b : e.B.Lg := ⟨i,by rwa [e.ambient]⟩
    obtain rfl := (pairExists W.r H f i).unique hp (W.pairs _ _)
    exact ⟨v,b,rfl,rfl,v,b,fun j => by rw [e.ground]; exact sub _ _ ((ev v j _).mpr rfl),rfl,hr⟩
  have put (f : Fn e.B) (i : e.B.Lg) {z} (hf : Within f a)
      (hz : graphValue W.r C (W.pair f.val i.val) z) : P f.val i.val z := by
    refine ⟨by rw [← e.ground,← e.cut]; exact f.property,by rw [← e.ambient]; exact i.property,
      ?_,_,W.pairs _ _,hz⟩
    intro j y hy
    have hj := (f.property.1.1 j).mpr ⟨y,by rw [← e.ground] at hy; exact hy⟩
    rw [e.cut,(ub e).rel] at hj
    let k : e.B.K := ⟨j,hj⟩
    rw [← (ev f k y).mp hy,← e.ground]
    exact hf k
  have eq (v w : ExtenderTruth.Rep e.B) :=
    (Codes.testReal (ub e) Z hc e.E.codes v w).trans ((ultrapower fr e.E.toShort ρ).equal v w).symm
  apply dq.cong
  intro s
  constructor
  · rintro q _ _ ⟨v,i,hv,rfl,hi⟩ ⟨w,j,hw,rfl,hj⟩
    exact (eq (v,i) (w,j)).mp (q _ _ _ _ (put v i hv hi) (put w j hw hj))
  · intro u f i g j p q
    obtain ⟨v,b,rfl,rfl,x⟩ := get p
    obtain ⟨w,c,rfl,rfl,y⟩ := get q
    exact (eq (v,b) (w,c)).mpr (u _ _ x y)
end

section
variable [Nonempty M]
theorem diagramOfCollapse {X : Type v} {s : X → X → Prop} {R : X → M → Prop}
    (H : modelsZF W.r) (ext : ∀ x y, (∀ z, s z x ↔ s z y) → x = y)
    (defin : D W.r (fun t : Unit → M => ∀ x y, R x (t ()) → R y (t ()) → x = y))
    (left : ∀ x y, R x y → ∀ z, s z x → ∃ b, R z b)
    (pred : ∀ x y, R x y → ∀ b, W.r b y ↔ ∃ z, s z x ∧ R z b) :
    Diagram s W.r R := by
  have inj (a) : ∀ x y, R x a → R y a → x = y := by
    refine setInduction (P := fun b => ∀ x y, R x b → R y b → x = y) H defin ?_ a
    intro b ih x y hx hy
    have sub (u v) (hu : R u b) (hv : R v b) (z) (hz : s z u) : s z v := by
      obtain ⟨c,hc⟩ := left u b hu z hz
      have cb := (pred u b hu c).mpr ⟨z,hz,hc⟩
      obtain ⟨w,hw,he⟩ := (pred v b hv c).mp cb
      rwa [ih c cb z w hc he]
    exact ext _ _ fun z => ⟨sub _ _ hx hy z,sub _ _ hy hx z⟩
  constructor
  · intro x a y b h k
    constructor
    · rintro rfl
      exact setExt H fun t => (pred _ _ h t).trans (pred _ _ k t).symm
    · rintro rfl
      exact inj _ _ _ h k
  · intro x a y b h k
    rw [pred _ _ k]
    exact ⟨fun e => ⟨x,e,h⟩,by rintro ⟨z,hz,he⟩; rwa [inj _ _ _ h he]⟩
  · exact fun h => left _ _ h
  · intro x a h b hb
    obtain ⟨z,_,hz⟩ := (pred _ _ h b).mp hb
    exact ⟨z,hz⟩

variable {e : Over W}
theorem repWithin (f : Fn e.B) (a : M) :
    TypeRecords.Rep W e.B.κ a f.val ↔ Within f a := by
  have ev (i : e.B.K) (x) : graphValue W.r f.val i.val x ↔ value f i = x := by
    rw [← e.ambient]
    exact Codes.valReal (ub e) f i x
  constructor
  · rintro ⟨_,h⟩ i
    rw [e.ground]
    exact h _ _ ((ev i _).mpr rfl)
  · intro h
    refine ⟨by rw [← e.ground,← e.cut]; exact f.property,?_⟩
    intro i y hy
    have hi := (f.property.1.1 i).mpr ⟨y,by rw [← e.ground] at hy; exact hy⟩
    rw [e.cut,(ub e).rel] at hi
    let k : e.B.K := ⟨i,hi⟩
    rw [← (ev k y).mp hy,← e.ground]
    exact h k

theorem imageDiagram (H : modelsZF W.r) (fr : Fragment e.B)
    (ρ : ExtenderTruth.Rep e.B → Ordinal.{0}) (d : M → Fn e.B)
    (j : M → Ult e.E.toShort ρ) (hd : ∀ q i, value (d q) i = q)
    (hj : ∀ q a, j q = name e.E.toShort ρ (d q,a)) {x y}
    (h : Image W e x y) : ∃ a C, Cover W e a C x ∧
      Diagram (edge e.E.toShort ρ) W.r (links e ρ a C) ∧ links e ρ a C (j x) y := by
  obtain ⟨a,C,xa,tr,step,f,hf,hx,i,hy⟩ := h
  let E := e.E.toShort
  have L := ultrapower fr E ρ
  obtain ⟨_,k,_,_,el,_⟩ := L.embedding
  letI : Nonempty (Ult E ρ) := ⟨k x⟩
  have ext := (extensionalitySemantics (edge E ρ)).mp (by
    let t : Empty → ExtenderTruth.Rep e.B := Empty.elim
    have q := truthBig fr E ρ Core.extensionalityAx t
    have z : Core.satisfies e.B.s Core.extensionalityAx default := by
      rw [e.ground]
      exact H _ ((memZF _).mpr (.inl rfl))
    have r := q.mpr ((bigTrue E).mono fun w _ => by
      rw [Subsingleton.elim (vals t w) default]
      exact z)
    rw [Subsingleton.elim (name E ρ ∘ t) default] at r
    exact r)
  let F : Fn e.B := ⟨f,by rw [e.ground,e.cut]; exact hf.1⟩
  have c (b : e.B.K) : value F b = x := by
    apply (Codes.valReal (ub e) F b x).mp
    have t := hx b.val (e.ambient ▸ b.property)
    rw [← e.ambient] at t
    exact t
  have eq : j x = name E ρ (F,i) := by
    rw [hj x i,L.equal,eqIff fr]
    exact (bigTrue E).mono fun w _ => (hd x _).trans (c _).symm
  refine ⟨a,C,⟨xa,tr,step⟩,diagramOfCollapse H ext (localDef H e ρ fr a C) ?_ ?_,
    F,i,(repWithin (e := e) F a).mp hf,eq,hy⟩
  · rintro _ _ ⟨g,b,hg,rfl,_⟩ z hz
    obtain ⟨v,t,rfl,hv⟩ := boundedName fr ρ d hd hz (V := a) (by
      intro l u hu
      have h := hg l
      rw [e.ground] at h hu ⊢
      exact tr _ h _ hu)
    obtain ⟨q,hq⟩ := (step _ ((repWithin (e := e) v a).mpr hv) t).1.exists
    exact ⟨q,v,t,hv,rfl,hq⟩
  · rintro _ u ⟨g,b,hg,rfl,hu⟩ z
    rw [(step _ ((repWithin (e := e) g a).mpr hg) b).2 u hu z]
    constructor
    · rintro ⟨v,hv,t,ht,hz⟩
      let V : Fn e.B := ⟨v,by rw [e.ground,e.cut]; exact hv.1⟩
      exact ⟨_,(seedEdge fr ρ V g t b).mp ht,V,t,(repWithin (e := e) V a).mp hv,rfl,hz⟩
    · rintro ⟨_,hz,v,t,hv,rfl,hq⟩
      exact ⟨_,(repWithin (e := e) v a).mpr hv,t,(seedEdge fr ρ v g t b).mpr hz,hq⟩
end
section
variable [Nonempty M] {e : Over W}
    {ρ : ExtenderTruth.Rep e.B → Ordinal.{0}}
    {R : Ult e.E.toShort ρ → M → Prop}

theorem valBig (fr : Fragment e.B) (ρ : ExtenderTruth.Rep e.B → Ordinal.{0})
    (x y : ExtenderTruth.Rep e.B) (q : Core.ClassRec.Rel 1)
    (h : letI : Nonempty (Ult e.E.toShort ρ) := ⟨name e.E.toShort ρ x⟩
         Iteration.val (edge e.E.toShort ρ) q (name e.E.toShort ρ x)
           (name e.E.toShort ρ x) (name e.E.toShort ρ y)) :
    Big e.E.toShort (fun w => Iteration.val W.r q (atWorld x w) (atWorld x w) (atWorld y w)) := by
  let E := e.E.toShort
  let t : Option (Option (Fin 1)) → ExtenderTruth.Rep e.B := fun i => i.elim y (fun _ => x)
  have b := (truthBig fr E ρ q t).mp (by
    unfold Iteration.val instanceRel at h
    unfold Core.truth
    rw [show name E ρ ∘ t = fun i : Option (Option (Fin 1)) =>
      i.elim (name E ρ y) (fun j => j.elim (name E ρ x) (fun _ => name E ρ x)) from by
        funext i
        rcases i with _|(_|_) <;> rfl]
    exact h)
  apply b.mono
  intro w hw
  rw [e.ground] at hw
  unfold Iteration.val instanceRel
  unfold Core.truth at hw
  rw [show vals t w = fun i : Option (Option (Fin 1)) =>
    i.elim (atWorld y w) (fun j => j.elim (atWorld x w) (fun _ => atWorld x w)) from by
      funext i
      rcases i with _|(_|_) <;> rfl] at hw
  exact hw

theorem numeralBig (H : modelsZF W.r) (fr : Fragment e.B)
    (D : Diagram (edge e.E.toShort ρ) W.r R) (k : ℕ) (x : ExtenderTruth.Rep e.B)
    (hx : R (name e.E.toShort ρ x) (W.num k)) :
    Big e.E.toShort (fun w => atWorld x w = W.num k) := by
  let E := e.E.toShort
  letI : Nonempty (Ult e.E.toShort ρ) := ⟨name E ρ x⟩
  induction k generalizing x with
  | zero =>
    have b := valBig fr ρ x x Iteration.startZero (by
      apply (Iteration.zeroReal ..).mpr
      intro a ha
      obtain ⟨z,hz⟩ := D.left hx a ha
      exact W.zero z ((D.mem hz hx).mp ha))
    exact b.mono fun w hw => setExt H fun z => iff_of_false
      ((Iteration.zeroReal ..).mp hw z) (W.zero z)
  | succ k ih =>
    obtain ⟨⟨_,y,rfl⟩,hy⟩ := D.right hx _ ((W.succ k _).mpr (.inr rfl))
    have b := valBig fr ρ y x Iteration.advance (by
      apply (Iteration.advanceReal ..).mpr
      intro a
      constructor
      · intro ha
        obtain ⟨z,hz⟩ := D.left hx a ha
        exact ((W.succ k z).mp ((D.mem hz hx).mp ha)).imp (D.mem hz hy).mpr (D.eq hz hy).mpr
      · rintro (h|rfl)
        · obtain ⟨z,hz⟩ := D.left hy a h
          exact (D.mem hz hx).mpr ((W.succ k z).mpr (.inl ((D.mem hz hy).mp h)))
        · exact (D.mem hy hx).mpr ((W.succ k _).mpr (.inr rfl)))
    apply (b.meet (ih y hy)).mono
    intro w hw
    apply setExt H
    intro z
    rw [(Iteration.advanceReal ..).mp hw.1 z,hw.2,W.succ]

theorem pairBig (H : modelsZF W.r) (fr : Fragment e.B)
    (D : Diagram (edge e.E.toShort ρ) W.r R) {a b}
    (x : ExtenderTruth.Rep e.B) (hx : R (name e.E.toShort ρ x) (W.pair a b)) :
    ∃ y z : ExtenderTruth.Rep e.B, R (name e.E.toShort ρ y) a ∧ R (name e.E.toShort ρ z) b ∧
      Big e.E.toShort (fun w => atWorld x w = W.pair (atWorld y w) (atWorld z w)) := by
  obtain ⟨⟨_,y,rfl⟩,⟨_,z,rfl⟩,hy,hz,h⟩ := D.rev.pair hx (W.pairs a b)
  refine ⟨y,z,hy,hz,?_⟩
  let E := e.E.toShort
  letI : Nonempty (Ult E ρ) := ⟨name E ρ x⟩
  let t : Fin 3 → ExtenderTruth.Rep e.B := ![y,z,x]
  have g := (truthBig fr E ρ (Core.pair 0 1 2) t).mp
    ((graphFormulas (edge E ρ) (name E ρ ∘ t) 0 1 2).1.mpr h)
  apply g.mono
  intro w hw
  rw [e.ground] at hw
  exact (pairExists _ H _ _).unique ((graphFormulas W.r (vals t w) 0 1 2).1.mp hw) (W.pairs _ _)
end

section
variable [Nonempty M] {e : Over W}
    {ρ : ExtenderTruth.Rep e.B → Ordinal.{0}}
    {R : Ult e.E.toShort ρ → M → Prop}

theorem atomBig (H : modelsZF W.r) (fr : Fragment e.B)
    (D : Diagram (edge e.E.toShort ρ) W.r R) (p : Fin n ↪ Fin m) (a : M)
    (x : ExtenderTruth.Rep e.B) (hx : R (name e.E.toShort ρ x) (atomCode W p a)) :
    Big e.E.toShort (fun w => ∃ y, atWorld x w = atomCode W p y) := by
  let E := e.E.toShort
  let fixed := fun c => ∀ z, R (name E ρ z) c → Big E (fun w => atWorld z w = c)
  have num (k) : fixed (W.num k) := numeralBig H fr D k
  have pair {b c} (hb : fixed b) (hc : fixed c) : fixed (W.pair b c) := by
    intro z hz
    obtain ⟨u,v,hu,hv,r⟩ := pairBig H fr D z hz
    exact (r.meet ((hb u hu).meet (hc v hv))).mono fun w h =>
      h.1.trans (congrArg₂ W.pair h.2.1 h.2.2)
  have vec (k) (v : Fin k → M) (h : ∀ i, fixed (v i)) : fixed (vectorCode W k v) := by
    induction k with
    | zero => exact num 0
    | succ k ih => exact pair (h 0) (ih (fun i => v i.succ) (fun i => h i.succ))
  let pat := fun f : M → M => ∀ z, R (name E ρ z) (f a) →
    Big E (fun w => ∃ y, atWorld z w = f y)
  have pre {c} {f : M → M} (hc : fixed c) (hf : pat f) : pat (fun y => W.pair c (f y)) := by
    intro z hz
    obtain ⟨u,v,hu,hv,r⟩ := pairBig H fr D z hz
    apply (r.meet ((hc u hu).meet (hf v hv))).mono
    rintro w ⟨h,g,y,b⟩
    exact ⟨y,h.trans (congrArg₂ W.pair g b)⟩
  have post {c} {f : M → M} (hf : pat f) (hc : fixed c) : pat (fun y => W.pair (f y) c) := by
    intro z hz
    obtain ⟨u,v,hu,hv,r⟩ := pairBig H fr D z hz
    apply (r.meet ((hf u hu).meet (hc v hv))).mono
    rintro w ⟨h,⟨y,b⟩,g⟩
    exact ⟨y,h.trans (congrArg₂ W.pair b g)⟩
  have hole : pat id := fun z _ => (bigTrue E).mono fun w _ => ⟨_,rfl⟩
  have labels := vec n (fun i => W.pair (W.num 0) (W.num i.val)) (fun i => pair (num 0) (num i.val))
  have inj := vec n (fun i => W.num (p i).val) (fun i => num (p i).val)
  have tail := post (pre (num 3) hole) (pair (pair (num 1) (num 0)) labels)
  let f := fun y => W.pair (W.pair (W.num 3) y)
    (W.pair (W.pair (W.num 1) (W.num 0))
      (vectorCode W n fun i => W.pair (W.num 0) (W.num i.val)))
  let g := fun y => W.pair (injectionCode W p) (f y)
  let h := fun y => W.pair (W.num m) (g y)
  have t1 := pre (f := f) inj tail
  have t2 := pre (f := g) (num m) t1
  have t3 := pre (f := h) (num n) t2
  have full := pre (f := fun y => W.pair (W.num n) (h y)) (num 4) t3
  exact full x hx

theorem imageTest (H : modelsZF W.r) (fr : Fragment e.B) (p : Fin n ↪ Fin m)
    {a b c t τ : M} (im : Image W e b c) (mem : W.r (atomCode W p a) c)
    (move : ∀ y, W.r (atomCode W p y) b → W.r (atomCode W p y) t)
    (ht : W.r τ e.B.support) :
    BelowImage W e.E.toShort e.B.κ t τ (atomCode W p a) := by
  intro ρ d j hd hj
  refine ⟨domainMember fr ρ d j hd hj ht,?_⟩
  obtain ⟨u,C,_,hD,dc⟩ := imageDiagram H fr ρ d j hd hj im
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := hD.right dc _ mem
  let D := links e ρ u C
  change D (name e.E.toShort ρ x) (atomCode W p a) at hx
  have h := (hD.mem hx dc).mpr mem
  let E := e.E.toShort
  have L := ultrapower fr e.E.toShort ρ
  rw [hj b x.2,L.member,memIff fr] at h
  refine ⟨D,hD,_,hx,?_⟩
  rw [hj t x.2,L.member,memIff fr]
  apply (h.meet (atomBig H fr hD p a x hx)).mono
  rintro w ⟨hw,y,hy⟩
  have cb (z) : atWorld (B := e.B) (d z,x.2) w = z := hd z _
  rw [cb,hy,e.ground] at hw ⊢
  exact move y hw
end

theorem bounds [Nonempty M] (Z : SetTheory.models W.r Core.ZFC) {δ τ b}
    (hδ : Inacc W δ) (ht : Domain W τ) (td : W.r τ δ) (bd : W.r b δ) :
    ∃ l L, PlusOmega W τ l ∧ Domain W L ∧ W.r τ L ∧ W.r b L ∧ W.r L δ := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have reg : Core.satisfies W.r (Core.regularCardinal ()) (fun _ => δ) := by
    let _ := Core.interpret W.r
    simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Formula.realize_inf] at hδ
    exact hδ.1.1
  have od := (cofinalRealize W.r (fun _ => δ) () ()).2.2.mp reg |>.2.1
  obtain ⟨_,⟨o,_,_⟩,_⟩ := od
  obtain ⟨k,hk,kt⟩ := ht.2.1
  have ok := (UP.omegaReal k).mp hk
  obtain ⟨l,hl,ld⟩ := gap Z hδ td ⟨k,ok,kt⟩
  rcases (ordinalComparison W.r H b τ (ordMember o bd) (ord ht.1)).1 with e|e|e
  · exact ⟨l,l,hl,hl.1,hl.2.1,(ord hl.1.1).1 _ hl.2.1 _ e,ld⟩
  · exact ⟨l,l,hl,hl.1,hl.2.1,e.symm ▸ hl.2.1,ld⟩
  · obtain ⟨L,hL,Ld⟩ := gap Z hδ bd ⟨k,ok,(ordMember o bd).1 _ e _ kt⟩
    exact ⟨l,L,hl,hL.1,(ord hL.1.1).1 _ hL.2.1 _ e,hL.2.1,Ld⟩


section
variable [Nonempty M] {e : Over W}
open private two unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem extendGraph (Z : SetTheory.models W.r Core.ZFC) (e : Over W) (a C A : M) :
    ∃ G, ∀ f, TypeRecords.Rep W e.B.κ A f → ∀ i : e.B.Lg,
      (∃! b, graphValue W.r G (W.pair f i.val) b) ∧
      ∀ b, graphValue W.r G (W.pair f i.val) b → ∀ z, W.r z b ↔ predVal W e a C f i z := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  have gr : Raw.Ground W e.B := ⟨e.ambient,e.ground,e.cut,e.id⟩
  obtain ⟨p,h,_⟩ := Raw.chartLink H gr
  obtain ⟨_,act⟩ := Raw.graphActs H gr e.E.codes
  let P := fun f i z => ∃ g, TypeRecords.Rep W e.B.κ a g ∧ ∃ j, W.r j e.B.support ∧
    Raw.Seed W e.B.κ e.E.graph p g j f i ∧ ∃ x, x = W.pair g j ∧ graphValue W.r C x z
  have ds {α : Type} (g j f i : α) : D W.r (fun s =>
      Raw.Seed W e.B.κ e.E.graph p (s g) (s j) (s f) (s i)) := by
    obtain ⟨q,hq⟩ := Uniform.uSeed.{u} (α := Fin 7) 0 1 2 3 4 5 6
    exact ⟨Fin 7,inferInstance,q,![.inr e.B.κ,.inr e.E.graph,.inr p,.inl g,.inl j,.inl f,.inl i],
      fun s => hq W Z _⟩
  have dp {α : Type} (f i z : α) : D W.r (fun s => P (s f) (s i) (s z)) := by
    unfold P TypeRecords.Rep
    repeat' first | apply ds | apply Codes.fnD | apply Codes.memC | apply graphD |
      apply Codes.graphC | apply dpair H | apply D.and | apply D.all | apply D.imp | apply D.ex
  let R := fun x b => ∀ f i, x = W.pair f i → ∀ z, W.r z b ↔ P f i z
  have dr : D W.r (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    repeat' first | apply dp | apply dpair H | apply D.mem | apply D.all | apply D.imp | apply diff
  obtain ⟨T,hT⟩ := (existsProduct _ H e.B.κ A).exists
  obtain ⟨F,hF⟩ := power H T
  obtain ⟨X,hX⟩ := (existsProduct _ H F e.B.support).exists
  obtain ⟨Y,hY⟩ := (existsRange _ H C).exists
  obtain ⟨_,q,v,hq⟩ := D.binary (R := R) dr
  have tot (x) (hx : W.r x X) : ∃! b, instanceRel W.r q v x b := by
    simp_rw [hq]
    obtain ⟨f,_,i,_,pair⟩ := (hX x).mp hx
    obtain rfl := (pairExists _ H _ _).unique pair (W.pairs f i)
    have dz : D W.r (fun s : Unit → M => P f i (s ())) :=
      (dp (α := Fin 3) 0 1 2).sub ![.inr f,.inr i,.inl ()]
    obtain ⟨_,r,w,hr⟩ := one (P := P f i) dz
    obtain ⟨b,hb,_⟩ := exactSubset _ H r w Y
    simp_rw [hr] at hb
    have eq (z) : W.r z b ↔ P f i z := by
      rw [hb]
      refine and_iff_right_of_imp ?_
      rintro ⟨_,_,_,_,_,_,_,hz⟩
      exact (hY _).mpr ⟨_,hz⟩
    refine ⟨b,?_,fun d hd => setExt H fun z => (hd f i rfl z).trans (eq z).symm⟩
    intro g j hgj
    obtain ⟨rfl,rfl⟩ := W.pair_injective hgj
    exact eq
  obtain ⟨G,_,hg⟩ := (exactGraph _ H q v X tot).exists
  refine ⟨G,fun f hf i => ?_⟩
  have hx : W.r (W.pair f i.val) X := by
    refine (hX _).mpr ⟨f,(hF _).mpr ?_,i.val,by rw [← e.ambient]; exact i.property,W.pairs _ _⟩
    intro z hz
    obtain ⟨x,hx,y,hy⟩ := hf.1.2 _ hz
    exact (hT _).mpr ⟨_,hx,_,hf.2 x y ⟨z,hz,hy⟩,hy⟩
  constructor
  · simp_rw [hg,and_iff_right hx]
    exact tot _ hx
  intro b hb z
  rw [(hq _ _).mp ((hg _ _).mp hb).2 f i.val rfl z]
  unfold P predVal
  have ex (Q : M → Prop) : (∃ j, W.r j e.B.support ∧ Q j) ↔ ∃ j : e.B.Lg, Q j.val := h.toGround.ex
  simp only [ex,Raw.seed_iff (e := e) h act,exists_eq_left]

theorem parameterCover (H : modelsZF W.r) {A : M → Stage M} {η δ κ b a C}
    {x : Fin n → M} (r : Realizes W A η δ x ⟨κ,b⟩) (cv : Cover W e a C b)
    (y : M) (hy : inV W y κ) : W.r y a := by
  let v := W.pair (W.num 3) y
  have h : W.r (W.pair (W.num 1) (W.pair v v)) b := by
    apply (Set.ext_iff.mp r.2.2.2.2 _).mpr
    constructor
    · unfold Internal.legal Internal.rename
      refine deriveAtom fun _ => .inl (.inr (.inl ⟨_,v,v,v,v,.inl rfl,rfl,?_,?_,rfl⟩))
      all_goals exact baseTerm (.inr (.inr (.inr ⟨_,hy,rfl,rfl⟩)))
    · unfold Internal.truth
      dsimp only
      refine deriveAtom fun _ => .inl ⟨W.pair (W.num 1) (W.pair y y),
        .inr (.inl ⟨_,v,v,y,y,.inl rfl,rfl,?_,?_,rfl⟩),
        .inl ⟨rfl,.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩
      all_goals exact baseTerm (.inr (.inr (.inr ⟨hy,rfl⟩)))
  have right {i j} (h : W.r (W.pair i j) a) : W.r j a := by
    obtain ⟨_,_,t,ht,hp⟩ := W.pairs i j
    exact cv.2.1 _ (cv.2.1 _ h t ((hp t).mpr (.inr rfl))) _ ((ht j).mpr (.inr rfl))
  exact right (right (right (cv.2.1 _ cv.1 _ h)))

theorem change (H : modelsZF W.r) {a : Fields M n} {p : Fin n ↪ Fin m} {w : Fields M m} {y : Fields M n}
    (fr : Fragment e.B) (hk : e.B.κ = a.dom)
    (small : ∀ x, W.r x a.body → inV W x a.dom)
    (i : Image W e a.dom y.dom) (ib : Image W e a.body y.body) (l : Lower W p w y) :
    Changed.{u,v} W e a p w y := by
  refine ⟨i,ib,l,?_⟩
  intro Q B F R S f V U T P G base
  have hb : Sub e.B.s a.body (U 0) := fun x hx =>
    (base x).mpr (small x (by rwa [← e.ground]))
  obtain ⟨b,rb⟩ := S.common.right (G 1).related _ (P.power 0 a.body hb)
  refine ⟨b,rb,?_⟩
  intro ρ σ d g j k hd hj hg hk'
  obtain ⟨D,o,_,_,maps,rep⟩ :=
    (compareRanks S f fr ρ σ d g j k hd hj hg hk').2.1 V U T P G 1
  have cut := maps _ _ S.cut (T.power 0 _ T.start)
  rw [e.cut,hk] at cut
  have body := maps _ _ rb ((S.common.mem rb (G 1).related).mpr (P.power 0 _ hb))
  have transport {x z u c} (rel : D x (k z)) (im : Image W e z u) (mem : W.r c u) :
      Transported W (edge F ρ) e σ D x (k z) z u c := by
    obtain ⟨A,C,cv,diag,root⟩ := imageDiagram H fr σ g k hg hk' im
    obtain ⟨q,hq⟩ := diag.right root c mem
    obtain ⟨v,hv⟩ := o.right rel q ((diag.mem hq root).mpr mem)
    exact ⟨A,C,cv,diag,root,v,q,(o.mem hv rel).mpr ((diag.mem hq root).mpr mem),hv,hq⟩
  exact ⟨D,o,cut,body,transport cut i l.1,transport body ib l.2,rep⟩

theorem predEdge (fr : Fragment e.B) (ρ : ExtenderTruth.Rep e.B → Ordinal.{0})
    (a C : M) (f : Fn e.B) (i : e.B.Lg) (z : M) :
    predVal W e a C f.val i z ↔ ∃ x, edge e.E.toShort ρ x (name e.E.toShort ρ (f,i)) ∧
      links e ρ a C x z := by
  constructor
  · rintro ⟨g,hg,j,s,h⟩
    let G : Fn e.B := ⟨g,by rw [e.ground,e.cut]; exact hg.1⟩
    exact ⟨_,(seedEdge fr ρ G f j i).mp s,G,j,(repWithin (e := e) G a).mp hg,rfl,h⟩
  · rintro ⟨_,s,g,j,hg,rfl,h⟩
    exact ⟨_,(repWithin (e := e) g a).mpr hg,j,(seedEdge fr ρ g f j i).mpr s,h⟩

/-- Extend the internal collapse by one level. Every predecessor has a
representative in the old set, even for functions mixing old and new values. -/
theorem adjoinImage (Z : SetTheory.models W.r Core.ZFC) (fr : Fragment e.B)
    (ρ : ExtenderTruth.Rep e.B → Ordinal.{0}) (d : M → Fn e.B)
    (hd : ∀ q i, value (d q) i = q) {a C b t z}
    (cv : Cover W e a C b) (sub : ∀ y, W.r y t → W.r y a)
    (i : e.B.Lg) (hz : predVal W e a C (d t).val i z) :
    ∃ y, Image W e t y ∧ W.r z y := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨s,hs⟩ := two H t t
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨A,hA⟩ := unionSet H p
  have inc (x) (hx : W.r x a) := (hA x).mpr ⟨a,(hp _).mpr (.inl rfl),hx⟩
  have ta := (hA t).mpr ⟨s,(hp _).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
  have down (x) (hx : W.r x A) (y) (hy : W.r y x) : W.r y a := by
    obtain ⟨u,hu,hx⟩ := (hA x).mp hx
    rcases (hp _).mp hu with rfl|rfl
    · exact cv.2.1 _ hx _ hy
    · rcases (hs _).mp hx with rfl|rfl <;> exact sub _ hy
  obtain ⟨G,hg⟩ := extendGraph Z e a C A
  have same (g : Fn e.B) (j : e.B.Lg) (hg' : Within g a) (u)
      (hu : graphValue W.r C (W.pair g.val j.val) u) :
      graphValue W.r G (W.pair g.val j.val) u := by
    have ga := (repWithin (e := e) g a).mpr hg'
    have gA : TypeRecords.Rep W e.B.κ A g.val := ⟨ga.1,fun x y h => inc y (ga.2 x y h)⟩
    obtain ⟨v,hv⟩ := (hg _ gA j).1.exists
    have eq : u = v := setExt H fun x =>
      ((cv.2.2 _ ga j).2 u hu x).trans ((hg _ gA j).2 v hv x).symm
    rwa [eq]
  have step (f) (hf : TypeRecords.Rep W e.B.κ A f) (j : e.B.Lg) (v)
      (hv : graphValue W.r G (W.pair f j.val) v) (u) :
      W.r u v ↔ predVal W e A G f j u := by
    let F : Fn e.B := ⟨f,by rw [e.ground,e.cut]; exact hf.1⟩
    rw [(hg _ hf j).2 _ hv u,predEdge fr ρ a C F,predEdge fr ρ A G F]
    constructor
    · rintro ⟨_,h,g,k,g0,rfl,hu⟩
      refine ⟨_,h,g,k,?_,rfl,same g k g0 u hu⟩
      intro l
      rw [e.ground]
      exact inc _ (by rw [← e.ground]; exact g0 l)
    · rintro ⟨_,h,g,k,g0,rfl,hu⟩
      obtain ⟨r,l,eq,hr⟩ := boundedName fr ρ d hd h (V := a) (by
        intro m x hx
        have w := (repWithin (e := e) F A).mp hf m
        rw [e.ground] at w hx ⊢
        exact down _ w _ hx)
      obtain ⟨q,hq⟩ := (cv.2.2 _ ((repWithin (e := e) r a).mpr hr) l).1.exists
      have qu : u = q := by
        apply setExt H
        intro x
        rw [(hg _ ((repWithin (e := e) g A).mpr g0) k).2 _ hu x,
          (cv.2.2 _ ((repWithin (e := e) r a).mpr hr) l).2 _ hq x,
          predEdge fr ρ a C g,predEdge fr ρ a C r,eq]
      exact ⟨_,h,r,l,hr,eq,qu.symm ▸ hq⟩
  have dt : TypeRecords.Rep W e.B.κ A (d t).val := by
    apply (repWithin (e := e) _ _).mpr
    intro j
    rw [hd,e.ground]
    exact ta
  obtain ⟨y,hy⟩ := (hg _ dt i).1.exists
  refine ⟨y,⟨A,G,ta,fun x hx u hu => inc _ (down x hx u hu),
    fun f hf j => ⟨(hg f hf j).1,step f hf j⟩,_,dt,?_,i,hy⟩,
    ((hg _ dt i).2 _ hy z).mpr hz⟩
  intro x hx
  let k : e.B.K := ⟨x,by rwa [e.ambient]⟩
  rw [← e.ambient]
  exact (Codes.valReal (ub e) (d t) k t).mpr (hd t k)

theorem imageTrans (H : modelsZF W.r) (fr : Fragment e.B) {k}
    (im : Image W e e.B.κ k) : Core.transSet W.r k := by
  let ρ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  obtain ⟨d,j,hd,hj,_⟩ := (ultrapower fr e.E.toShort ρ).embedding
  obtain ⟨_,h⟩ := SeedOrdinal.seeds fr e.E.toShort ρ d j hd hj
  have tr := SeedOrdinal.transitive h.height.1
  rw [e.cut] at tr
  obtain ⟨_,_,_,D,hk⟩ := imageDiagram H fr ρ d j hd hj im
  intro u hu v hv
  obtain ⟨x,hx⟩ := D.right hk u hu
  obtain ⟨y,hy⟩ := D.right hx v hv
  exact (D.mem hy hk).mp (tr x ((D.mem hx hk).mpr hu) y ((D.mem hy hx).mpr hv))

theorem transferAtom (Z : SetTheory.models W.r Core.ZFC) (fr : Fragment e.B)
    (p : Fin n ↪ Fin m) {a b c t κ ζ δ} {A : M → Stage M} {x : Fin n → M}
    (r : Realizes W A ζ δ x ⟨κ,b⟩) (im : Image W e b c)
    (mem : W.r (atomCode W p a) c)
    (move : ∀ y, W.r (atomCode W p y) b → W.r (atomCode W p y) t)
    (small : ∀ y, W.r y t → inV W y κ) :
    ∃ y, Image W e t y ∧ W.r (atomCode W p a) y := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  let ρ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  have L := ultrapower fr e.E.toShort ρ
  obtain ⟨d,j,hd,hj,_⟩ := L.embedding
  obtain ⟨u,C,cv,hD,dc⟩ := imageDiagram H fr ρ d j hd hj im
  obtain ⟨⟨_,v,rfl⟩,hv⟩ := hD.right dc _ mem
  change links e ρ u C (name e.E.toShort ρ v) (atomCode W p a) at hv
  have h := (hD.mem hv dc).mpr mem
  rw [hj b v.2,L.member,memIff fr] at h
  refine adjoinImage Z fr ρ d hd cv (fun y hy => parameterCover H r cv y (small y hy)) v.2 ?_
  rw [predEdge fr ρ]
  refine ⟨_,?_,hv⟩
  rw [L.member,memIff fr]
  apply (h.meet (atomBig H fr hD p a v hv)).mono
  rintro w ⟨hw,y,hy⟩
  have cb (z) : atWorld (B := e.B) (d z,v.2) w = z := hd z _
  rw [cb,hy,e.ground] at hw ⊢
  exact move y hw
end

theorem oneStep : Expected.oneStep.{u,v} := by
  intro M _ W Z A δ n m p w a elastic exc td b bd
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨kt,inj,η,ν,ξ,x,z,nx,xe,ra,rw',match'⟩ := exc
  obtain ⟨xs,rfl⟩ := vecRead H ra.2.2.2.1.2.1
  have r : Realizes W A.val η δ xs a := ra
  have recw : Internal.Record W (W.num m) w.dom w.body :=
    ⟨numNat H _,rw'.1,fun c hc => ((Set.ext_iff.mp rw'.2.2.2.2 c).mp hc).1⟩
  have rankw := (ranks W Z _ _ _ recw).2
  obtain ⟨hd,_,_,ζ,s,ds,tuple,choose⟩ :=
    (elasticTest W Z A.val A.property η δ ra.2.2.1.1 a xs r).mp elastic
  have nz : W.r ν ζ := by
    rcases (s ξ).mp xe with h|e
    · exact (ord ds.1).1 _ h _ nx
    · rwa [← e]
  obtain ⟨l,L,hl,hL,tL,bL,Ld⟩ := bounds Z hd rw'.1 td bd
  obtain ⟨e,ge,crit,Ls,hs,str,d,rd,stretch⟩ :=
    choose L hL ((ord hL.1).1 _ tL _ kt) Ld
  have os : isOrdSet W.r e.B.support := ord (W := W) str.1
  have ls : W.r l e.B.support := by
    rcases hl.2.2 L hL tL with h|h
    · rwa [h]
    · exact os.1 _ Ls _ h
  have fr : Fragment e.B := (classUltrapower.{u,0} (ub e)
    (by rw [e.ambient]; exact Z) e.E.toShort e.E.graph e.E.codes).1
  have low : Internal.L W (A.val ζ) (W.num n) (W.num m) (injectionCode W p)
      (pack W w) δ (vectorCode W n xs) := by
    apply ((A.property ζ ds.1).1 _ _ _ _ _ _).mpr
    have dz : W.r δ ζ := by
      obtain ⟨_,a',f,_,hf,tr,step,k,hk,lt⟩ := ds
      have eq : ∀ i, isOrdSet W.r i → ∀ j, graphValue W.r f i j → i = j := by
        refine setInduction H ?_ ?_
        · exact (D.ord W.r ()).imp (D.all ((dgraph f (some ()) none).imp (deq _ (some ()) none)))
        intro i ih oi j hj
        apply setExt H
        intro t
        rw [(step i j hj).2]
        constructor
        · intro ht
          obtain ⟨u,hu⟩ := (hf.1.1 t).mp (tr i ((hf.1.1 i).mpr ⟨_,hj⟩) t ht)
          exact ⟨t,u,ht,hu,.inr (ih t ht (ordMember oi ht) u hu)⟩
        · rintro ⟨u,v,hu,hv,h⟩
          obtain rfl := ih u hu (ordMember oi hu) v hv
          exact h.elim (oi.1 u hu t) (fun r => r.symm ▸ hu)
      have reg : Core.satisfies W.r (Core.regularCardinal ()) (fun _ => δ) := by
        let _ := Core.interpret W.r
        simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Formula.realize_inf] at hd
        exact hd.1.1
      obtain ⟨_,⟨_,⟨od,_,_⟩,_⟩,_⟩ := (cofinalRealize W.r (fun _ => δ) () ()).2.2.mp reg
      rwa [eq δ od k hk]
    exact ⟨inVMono H ds.1 ((ord ds.1).1 _ dz _ Ld) (rankw _ hL tL),
      ds,tuple,inj,tuple.2.1,ν,w.dom,w.body,z,nz,rfl,rw',match'⟩
  obtain ⟨_,_,_,k,c,ik,im,Lk,eq⟩ := stretch
  have hw : inV W (pack W w) L := rankw _ hL tL
  have hmem : W.r (atomCode W p (pack W w)) c := by
    have g : atomCode W p (pack W w) ∈ Internal.completeType W A.val ζ (W.num n) L δ
        (vectorCode W n xs) := atomTruth H p hw low
    rw [eq] at g
    rcases g.2 with ⟨_,h⟩|⟨_,q,h,hq⟩
    · exact h
    · rwa [renameFixed H p hw h]
  have move := persist H A.property p (κ := a.dom) (b := d) (d := a.body)
    (x := xs) rd r ((s ζ).mpr (.inr rfl))
  have small := (ranks W Z _ _ _ (recordOf H r)).1
  obtain ⟨y,iy,hy⟩ := transferAtom Z fr p (A := A.val) (ζ := ζ) (δ := δ)
    (x := xs) (κ := a.dom) (b := d) rd im hmem move small
  have tr := imageTrans H fr (k := k) (by rw [crit]; exact ik)
  have lk : W.r l k ∨ l = k := by
    rcases hl.2.2 L hL tL with e'|h
    · rwa [e']
    · left
      exact Lk.elim (fun q => tr L q l h) (fun q => q ▸ h)
  have full : Lower W p w (⟨k,y⟩ : Fields M n) :=
    ⟨lk.elim (fun q => tr l q _ hl.2.1) (fun q => q ▸ hl.2.1),hy⟩
  refine ⟨l,hl,e,ge,crit,os.1 _ Ls _ bL,ls,hs,str,⟨k,y⟩,ik,iy,lk,full,
    ⟨crit.symm,(ord hl.1.1).1 _ hl.2.1 _ kt,hl.1,k,y,ik,iy,lk,rfl⟩,
    ⟨hl.1,?_⟩,change H fr crit small ik iy full⟩
  rcases lk with h|h
  · exact .inr ⟨h,_,renameAtom H p (rankw l hl.1 hl.2.1) (some l),hy⟩
  · exact .inl ⟨h,hy⟩
end
end PC2D1.FND06.D01_09c4
