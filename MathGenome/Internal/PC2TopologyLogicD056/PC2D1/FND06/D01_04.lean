import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BinaryTransport
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_04

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinGraph
namespace PC2D1.FND06.D01_04
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible Bernstein Bernstein.Trees Reflection
open private nextEq voidEq naturalFacts comparable noLoop
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o A : M}
private theorem iffD {α : Type} {P Q : (α → M) → Prop}
    (d : Reflection.D E P) (e : Reflection.D E Q) :
    Reflection.D E (fun s => P s ↔ Q s) :=
  ((d.imp e).and (e.imp d)).cong fun _ => iff_iff_implies_and_implies.symm

local macro "proveDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply iffD
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | with_reducible apply inclD
    | with_reducible apply nearbyD
    | with_reducible apply prefixD
    | with_reducible apply pairD
    | dsimp only [Function.comp_apply]))

private theorem unionSmall (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) {f} (gf : graphOn E f o)
    (h : ∀ i K, graphValue E f i K → injectsInto E K o) :
    ∃ T, (∀ x, E x T ↔ ∃ i K, graphValue E f i K ∧ E x K) ∧ injectsInto E T o :=
  boundedUnion E H ac o o (firstUncountables E H ac o ho).1 ho (fun _ => id)
    o f gf (inclusionInjection H fun _ => id) h

private theorem twoSmall (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) {U V}
    (su : injectsInto E U o) (sv : injectsInto E V o) :
    ∃ T, injectsInto E T o ∧ setIncl E U T ∧ setIncl E V T := by
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨j,hj,nj⟩ := ho.1.2 z hz
  have ne : j ≠ z := fun h => noLoop H j ((nj j).mpr (.inr h))
  let R := fun i y => (i = z → y = U) ∧ (¬ i = z → y = V)
  have d : Reflection.D E (fun s : Bool → M => R (s true) (s false)) := by
    have e (b : Bool) (x : M) : Reflection.D E (fun s : Bool → M => s b = x) :=
      (eqD E true false).sub fun t => if t then .inl b else .inr x
    exact ((e true z).imp (e false U)).and ((e true z).neg.imp (e false V))
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := R) d
  obtain ⟨f,gf,val⟩ := graphOf H o R p v hp (by
    intro i _
    by_cases h : i = z <;> simp [R,h])
  obtain ⟨T,hT,st⟩ := unionSmall H ho ac gf (by
    intro i K h
    have a := ((val i K).mp h).2
    by_cases e : i = z
    · rw [a.1 e]; exact su
    · rw [a.2 e]; exact sv)
  exact ⟨T,st,fun x hx => (hT x).mpr ⟨z,U,(val z U).mpr ⟨hz,by simp [R]⟩,hx⟩,
    fun x hx => (hT x).mpr ⟨j,V,(val j V).mpr ⟨hj,by simp [R,ne]⟩,hx⟩⟩

private theorem tiny (H : modelsZF E) (ho : leastInductive E o) {V x}
    (one : ∀ y, E y V → y = x) : injectsInto E V o := by
  obtain ⟨z,hz,_⟩ := ho.1.1
  have d : Reflection.D E (fun s : Bool → M => s false = z) :=
    (eqD E true false).sub fun t => if t then .inl false else .inr z
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := fun _ y => y = z) d
  obtain ⟨f,gf,val⟩ := graphOf H V _ p v hp (by simp)
  exact ⟨f,gf,fun i y h => ((val i y).mp h).2.symm ▸ hz,fun i j y h k =>
    (one i ((val i y).mp h).1).trans (one j ((val j y).mp k).1).symm⟩

private def Slice (E : M → M → Prop) (o K k B : M) :=
  ∀ x, E x B ↔ E x K ∧ ∃ n, E n o ∧ Prefix E x n k

private def Piece (E : M → M → Prop) (o K k B : M) :=
  ∀ x, E x B ↔ ∃ V, Slice E o K k V ∧ injectsInto E V o ∧ E x V

private theorem pieceD (E : M → M → Prop) {α : Type} (o K k B : α) :
    Reflection.D E (fun s => Piece E (s o) (s K) (s k) (s B)) := by
  unfold Piece Slice injectsInto
  proveDef

private theorem removeSmall (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (K : M) :
    ∃ U, injectsInto E U o ∧
      ∀ x, E x U ↔ ∃ k V, E k o ∧ Slice E o K k V ∧ injectsInto E V o ∧ E x V := by
  have ext := (extensionalitySemantics E).mp (H _ (by simp [memZF]))
  have uniq {k V W} (h : Slice E o K k V) (g : Slice E o K k W) : V = W :=
    ext V W fun x => (h x).trans (g x).symm
  have total (k) (_ : E k o) : ∃! B, Piece E o K k B := by
    obtain ⟨B,hB⟩ := separate H K (fun x => ∃ V, Slice E o K k V ∧ injectsInto E V o ∧ E x V)
      (by
        suffices d : Reflection.D E (fun s : Fin 4 → M =>
          ∃ V, Slice E (s 0) (s 1) (s 2) V ∧ injectsInto E V (s 0) ∧ E (s 3) V) from
          d.sub ![.inr o,.inr K,.inr k,.inl ()]
        unfold Slice injectsInto
        proveDef)
    have h : Piece E o K k B := fun x => (hB x).trans (and_iff_right_of_imp (by
      rintro ⟨V,hV,_,hx⟩
      exact ((hV x).mp hx).1))
    exact ⟨B,h,fun W hw => ext W B fun x => (hw x).trans (h x).symm⟩
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := Piece E o K)
    ((pieceD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr K,.inl true,.inl false])
  obtain ⟨f,gf,val⟩ := graphOf H o _ p v hp total
  obtain ⟨U,hU,su⟩ := unionSmall H ho ac gf (by
    intro k B g
    have b := ((val k B).mp g).2
    by_cases h : ∃ x, E x B
    · obtain ⟨x,hx⟩ := h
      obtain ⟨V,hV,sv,_⟩ := (b x).mp hx
      refine injectionTrans H (inclusionInjection H ?_) sv
      intro y hy
      obtain ⟨W,hw,_,yw⟩ := (b y).mp hy
      exact uniq hw hV ▸ yw
    exact tiny H ho (x := o) fun y hy => (h ⟨y,hy⟩).elim)
  refine ⟨U,su,fun x => (hU x).trans ⟨?_,?_⟩⟩
  · rintro ⟨k,B,g,hx⟩
    obtain ⟨hk,b⟩ := (val k B).mp g
    obtain ⟨V,hv⟩ := (b x).mp hx
    exact ⟨k,V,hk,hv⟩
  · rintro ⟨k,V,hk,hv⟩
    obtain ⟨B,g⟩ := (gf.1.1 k).mp hk
    exact ⟨k,B,g,(((val k B).mp g).2 x).mpr ⟨V,hv⟩⟩

private theorem closedSmall (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) {K : M} (cl : Closed E o K)
    (thin : ∀ B, ClosedPerfect E o (fun x => E x B) → setIncl E B K → False) :
    injectsInto E K o := by
  obtain ⟨U,su,hu⟩ := removeSmall H ho ac K
  obtain ⟨B,hB⟩ := separate H K (fun x => ¬ E x U)
    ((Reflection.D.mem E true false).sub (fun b => if b then .inl () else .inr U)).neg
  have bk : setIncl E B K := fun x h => ((hB x).mp h).1
  have real (x) (h : E x B) := cl.1 x (bk x h)
  by_cases ne : ∃ x, E x B
  · exfalso
    refine thin B ⟨ne,real,?_,?_⟩ bk
    · intro x dx approx
      have xk := cl.2 x dx (fun n hn => by
        obtain ⟨y,hy,a⟩ := approx n hn
        exact ⟨y,bk y hy,a⟩)
      refine (hB x).mpr ⟨xk,fun h => ?_⟩
      obtain ⟨k,V,hk,s,sv,xv⟩ := (hu x).mp h
      obtain ⟨_,n,hn,p⟩ := (s x).mp xv
      obtain ⟨y,hy,a⟩ := approx n hn
      exact ((hB y).mp hy).2 ((hu y).mpr
        ⟨k,V,hk,s,sv,(s y).mpr ⟨bk y hy,n,hn,move p a⟩⟩)
    · intro x hx n hn
      by_contra fail
      obtain ⟨k,hk,p⟩ := prefixTotal H ho x n hn
      obtain ⟨V,s⟩ := separate H K (fun y => ∃ m, E m o ∧ Prefix E y m k) (by
        suffices d : Reflection.D E (fun v : Fin 3 → M =>
          ∃ m, E m (v 0) ∧ Prefix E (v 1) m (v 2)) from
          d.sub ![.inr o,.inl (),.inr k]
        proveDef)
      obtain ⟨W,w⟩ := separate H V (fun y => ¬ E y U)
        ((Reflection.D.mem E true false).sub (fun b => if b then .inl () else .inr U)).neg
      have sw := tiny H ho (V := W) (x := x) (by
        intro y hy
        obtain ⟨yv,yu⟩ := (w y).mp hy
        obtain ⟨yk,m,hm,q⟩ := (s y).mp yv
        exact Classical.byContradiction fun e => fail
          ⟨y,(hB y).mpr ⟨yk,yu⟩,e,(decodePrefix H ho n hn m x y k hm p q).2⟩)
      obtain ⟨T,st,ut,wt⟩ := twoSmall H ho ac su sw
      have vt : setIncl E V T := by
        intro y hy
        by_cases l : E y U
        · exact ut y l
        exact wt y ((w y).mpr ⟨hy,l⟩)
      exact ((hB x).mp hx).2 ((hu x).mpr ⟨k,V,hk,s,
        injectionTrans H (inclusionInjection H vt) st,(s x).mpr ⟨bk x hx,n,hn,p⟩⟩)
  have ku : setIncl E K U := fun x h => Classical.byContradiction fun l =>
    ne ⟨x,(hB x).mpr ⟨h,l⟩⟩
  exact injectionTrans H (inclusionInjection H ku) su

private theorem nonregular (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) {C : Bool → M}
    (part : ∀ x, setIncl E x o → (E x (C true) ↔ ¬ E x (C false)))
    (sm : ∀ b K, Closed E o K → setIncl E K (C b) → injectsInto E K o) :
    NoRegularMeasure E o C := by
  rintro I h ⟨⟨f,N,gf,sn,hf,cf⟩,g,L,gg,sl,hg,cg⟩
  obtain ⟨U,hu,su⟩ := unionSmall H ho ac gf fun i K v => sm false K (hf i K v).1 (hf i K v).2
  obtain ⟨V,hv,sv⟩ := unionSmall H ho ac gg fun i K v => sm true K (hg i K v).1 (hg i K v).2
  obtain ⟨T,st,ut,vt⟩ := twoSmall H ho ac su sv
  obtain ⟨x,dx,xn,xl,xt⟩ := h N L T sn sl st
  by_cases e : E x (C false)
  · exact xt (ut x ((hu x).mpr (cf x e xn)))
  exact xt (vt x ((hv x).mpr (cg x ((part x dx).mpr e) xl)))

section Measure
open PC2D1.FND05.SequenceTrees MeasureTheory Set
open scoped ENNReal
private theorem nullSide {S : Set Cantor}
    (thin : ∀ K : Set Cantor, Perfect K → K.Nonempty → ¬ K ⊆ S)
    (m : NullMeasurableSet S Binary.coin) : Binary.coin S = 0 := by
  have : NullSingletonClass Binary.coin := ⟨fun x => Binary.null_of_boxes fun n => by
    rw [← Binary.cyl_mass x n]
    exact measure_mono (singleton_subset_iff.mpr (PiNat.self_mem_cylinder x n))⟩
  by_contra ne
  let _ : PolishSpace Cantor := by constructor
  obtain ⟨K,ks,hk,lt⟩ := compactInnerRegular Binary.coin m _ (pos_iff_ne_zero.mpr ne)
  obtain ⟨V,P,hv,hp,e⟩ := exists_countable_union_perfect_of_isClosed hk.isClosed
  have empty : P = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    thin P hp h ((show P ⊆ K from e.symm ▸ subset_union_right).trans ks)
  rw [empty,union_empty] at e
  subst K
  have h := measure_union_le (S \ V) V (μ := Binary.coin)
  rw [hv.measure_zero _, add_zero] at h
  exact lt.not_ge ((measure_mono (show S ⊆ (S \ V) ∪ V by grind)).trans h)

theorem lebesgue_conditional : Expected.lebesgue := by
  intro A h
  suffices fail : ¬ Binary.nullRegular Binary.coin A from
    ⟨fail,fun m => fail ((Binary.transport.1 A).1.mpr m)⟩
  rintro ⟨B,hb,e⟩
  have m : NullMeasurableSet A Binary.coin :=
    hb.nullMeasurableSet.congr (measure_symmDiff_eq_zero_iff.mp e).symm
  have z := nullSide (fun K p ne inc => by
    obtain ⟨x,hx,l⟩ := (h K p ne).2
    exact l (inc hx)) m
  have w := nullSide (fun K p ne inc => by
    obtain ⟨x,hx,l⟩ := (h K p ne).1
    exact inc hx l) m.compl
  have b := measure_union_le A Aᶜ (μ := Binary.coin)
  simp [z,w] at b
end Measure

private def Avoid (E : M → M → Prop) (o f i y m : M) :=
  ∀ B, graphValue E f i B → ∀ z, setIncl E z o → Nearby E z y m → ¬ E z B

private def Clear (E : M → M → Prop) (o f x : M) :=
  setIncl E x o ∧ ∀ i, E i o → ∃ n, E n o ∧ ∀ j, E j i → Avoid E o f j x n

private def Refine (E : M → M → Prop) (o f i p q : M) :=
  ∃ x n y m, kuratowski E x n p ∧ kuratowski E y m q ∧
    Narrows E x n y m ∧ Avoid E o f i y m

private theorem clearDense (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    (dom : ∀ x, E x A ↔ setIncl E x o) {f : M}
    (dense : ∀ i, E i o → ∀ x n, setIncl E x o → E n o →
      ∃ y m, setIncl E y o ∧ E m o ∧ Narrows E x n y m ∧ Avoid E o f i y m)
    (a l : M) (da : setIncl E a o) (hl : E l o) :
    ∃ x, Clear E o f x ∧ Nearby E x a l := by
  obtain ⟨P,hP,_⟩ := existsProduct E H A o
  obtain ⟨X,hX⟩ := separate H P (fun p => ∃ x n, kuratowski E x n p ∧ Narrows E a l x n) (by
    suffices d : Reflection.D E (fun s : Fin 3 → M =>
        ∃ x n, kuratowski E x n (s 0) ∧ Narrows E (s 1) (s 2) x n) from
      d.sub ![.inl (),.inr a,.inr l]
    unfold Narrows
    proveDef)
  have unpack (p) (hp : E p X) :
      ∃ x n, kuratowski E x n p ∧ setIncl E x o ∧ E n o ∧ Narrows E a l x n := by
    obtain ⟨u,x,n,k,b⟩ := (hX p).mp hp
    obtain ⟨y,hy,m,hm,t⟩ := (hP p).mp u
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x n y m p p k t).mp rfl
    exact ⟨x,n,k,(dom x).mp hy,hm,b⟩
  have pack (x n) (dx : setIncl E x o) (hn : E n o) (b : Narrows E a l x n) :
      ∃ p, E p X ∧ kuratowski E x n p := by
    obtain ⟨p,k,_⟩ := pairExists E H x n
    exact ⟨p,(hX p).mpr ⟨(hP p).mpr ⟨x,(dom x).mpr dx,n,hn,k⟩,x,n,k,b⟩,k⟩
  obtain ⟨p,hp,_⟩ := pack a l da hl ⟨fun _ => id,fun _ _ => Iff.rfl⟩
  have d : Reflection.D E (fun s : Fin 3 → M => Refine E o f (s 0) (s 1) (s 2)) := by
    suffices e : Reflection.D E (fun s : Fin 5 → M => Refine E (s 0) (s 1) (s 2) (s 3) (s 4)) from
      e.sub ![.inr o,.inr f,.inl 0,.inl 1,.inl 2]
    unfold Refine Narrows Avoid
    proveDef
  obtain ⟨g,gg,into,step⟩ := indexedChoice H ho ac _ d (X := X) ⟨p,hp⟩ (by
    intro i hi u hu
    obtain ⟨x,n,k,dx,hn,b⟩ := unpack u hu
    obtain ⟨y,m,dy,hm,c,t⟩ := dense i hi x n dx hn
    obtain ⟨v,hv,w⟩ := pack y m dy hm (b.trans c)
    exact ⟨v,hv,x,n,y,m,k,w,c,t⟩)
  have atI (i) (hi : E i o) :
      ∃ x n, State E g i x n ∧ E n o ∧ Narrows E a l x n := by
    obtain ⟨u,v⟩ := (gg.1.1 i).mp hi
    obtain ⟨x,n,k,_,hn,b⟩ := unpack u (into i u v)
    exact ⟨x,n,⟨u,v,k⟩,hn,b⟩
  have adj (i j x n y m) (hi : E i o) (ij : Next E i j)
      (s : State E g i x n) (t : State E g j y m) :
      Narrows E x n y m ∧ Avoid E o f i y m := by
    obtain ⟨u,v,k⟩ := s
    obtain ⟨w,r,h⟩ := t
    obtain ⟨x',n',y',m',k',h',e⟩ := step i j u w hi ij v r
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x n x' n' u u k k').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H y m y' m' w w h h').mp rfl
    exact e
  have nested : ∀ j, E j o → ∀ i x n y m, E i j → State E g i x n →
      State E g j y m → Narrows E x n y m ∧ Avoid E o f i y m := by
    apply natInd H ho
    · suffices e : Reflection.D E (fun s : Fin 4 → M => ∀ i x n y m, E i (s 0) →
        State E (s 1) i x n → State E (s 1) (s 0) y m →
          Narrows E x n y m ∧ Avoid E (s 2) (s 3) i y m) from
        e.sub ![.inl (),.inr g,.inr o,.inr f]
      unfold State Narrows Avoid
      proveDef
    · intro j hj i _ _ _ _ h
      exact (hj i h).elim
    · intro j k hj jk ih i x n y m ik s t
      obtain ⟨z,b,u,_⟩ := atI j hj
      rcases (jk i).mp ik with ij|rfl
      · obtain ⟨c,h⟩ := ih i x n z b ij s u
        have r := (adj j k z b y m hj jk u t).1
        exact ⟨c.trans r,fun B v w dw e => h B v w dw (r.transfer e)⟩
      exact adj i k x n y m hj jk s t
  obtain ⟨z,hz⟩ := separate H o (fun k => ∃ i x n, State E g i x n ∧ E k n ∧ E k x) (by
    suffices e : Reflection.D E (fun s : Bool → M =>
      ∃ i x n, State E (s true) i x n ∧ E (s false) n ∧ E (s false) x) from
      e.sub fun b => if b then .inr g else .inl ()
    unfold State
    proveDef)
  have near (i x n) (hi : E i o) (hn : E n o) (s : State E g i x n) : Nearby E z x n := by
    intro k hk
    refine ⟨fun h => ?_,fun h => (hz k).mpr ⟨(naturalFacts H ho n hn).1 k hk,i,x,n,s,hk,h⟩⟩
    obtain ⟨_,j,y,m,t,km,ky⟩ := (hz k).mp h
    have hj : E j o := t.elim fun w hw => (gg.1.1 j).mpr ⟨w,hw.1⟩
    rcases comparable H ho i hi j hj with e|rfl|e
    · exact ((nested i hi j y m x n e t s).1.2 k km).mpr ky
    · exact (stateUnique H gg hj s t).1.symm ▸ ky
    · exact ((nested j hj i x n y m e s t).1.2 k hk).mp ky
  obtain ⟨x,n,s,hn,b⟩ := atI l hl
  refine ⟨z,⟨fun k h => ((hz k).mp h).1,?_⟩,b.transfer (near l x n hl hn s)⟩
  intro i hi
  obtain ⟨y,m,t,hm,_⟩ := atI i hi
  refine ⟨m,hm,?_⟩
  intro j ji B v w dw e
  obtain ⟨u,r,h,_⟩ := atI j ((naturalFacts H ho i hi).1 j ji)
  exact (nested i hi j u r y m ji h t).2 B v w dw
    fun k hk => (e k hk).trans (near i y m hi hm t k hk)

/-- At a given prefix, predict the next bit using the least clear extension.
Between two errors require avoidance of all exceptions indexed below the
first error. This closed rule permits a further split after any prefix. -/
private def Predict (E : M → M → Prop) (D r x n y : M) :=
  First (graphValue E r) (fun z => E z D ∧ Nearby E z x n) y

private def ErrorAt (E : M → M → Prop) (D r x n : M) :=
  ∃ y, Predict E D r x n y ∧ ¬ (E n x ↔ E n y)

private def Rule (E : M → M → Prop) (o f D r l x : M) :=
  ∀ k, E k o → setIncl E l k → ErrorAt E D r x k → ∀ j, E j k → ErrorAt E D r x j →
    ∀ i, E i j → Avoid E o f i x k

section RuleLemmas
variable {D r x y z n m f : M}

omit [Nonempty M] in
private theorem predictMove (p : Predict E D r x n y) (nm : setIncl E n m)
    (a : Nearby E y z m) : Predict E D r z m y := by
  refine ⟨⟨p.1.1,a⟩,fun w h => p.2 w ⟨h.1,fun i hi => ?_⟩⟩
  exact ((h.2 i (nm i hi)).trans (a i (nm i hi)).symm).trans (p.1.2 i hi)

private theorem low (H : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) (hm : E m o) (h : ¬ E m n) : setIncl E n m := by
  rcases comparable H ho n hn m hm with a|rfl|a
  · exact (h a).elim
  · exact fun _ => id
  exact (naturalFacts H ho m hm).2.1 n a

private theorem errorMove (H : modelsZF E) (ho : leastInductive E o)
    (hm : E m o) (nm : E n m) (a : Nearby E x z m)
    (e : ErrorAt E D r x n) : ErrorAt E D r z n := by
  obtain ⟨y,p,b⟩ := e
  have u := (naturalFacts H ho m hm).2.1 n nm
  exact ⟨y,predictMove p (fun _ => id)
    (fun i hi => (p.1.2 i hi).trans (a i (u i hi))),
    fun l => b ((a n nm).trans l)⟩

private theorem ruleMove (H : modelsZF E) (ho : leastInductive E o)
    (hm : E m o) (a : Nearby E x z m) {l : M} (rule : Rule E o f D r l z)
    (k) (hk : E k o) (km : E k m) (lk : setIncl E l k) (e : ErrorAt E D r x k)
    (j) (jk : E j k) (d : ErrorAt E D r x j) (i) (ij : E i j) :
    Avoid E o f i x k := by
  have u := (naturalFacts H ho m hm).2.1 k km
  exact fun B v w dw h =>
    rule k hk lk (errorMove H ho hm km a e) j jk (errorMove H ho hm (u j jk) a d)
      i ij B v w dw (fun t ht => (h t ht).trans (a t (u t ht)))

private theorem firstDiff (H : modelsZF E) (ho : leastInductive E o)
    (dx : setIncl E x o) (dy : setIncl E y o) (ne : x ≠ y) :
    ∃ i, E i o ∧ Nearby E x y i ∧ ¬ (E i x ↔ E i y) := by
  obtain ⟨B,hB⟩ := separate H o (fun i => ¬ (E i x ↔ E i y)) (by
    suffices d : Reflection.D E (fun s : Fin 3 → M => ¬ (E (s 0) (s 1) ↔ E (s 0) (s 2))) from
      d.sub ![.inl (),.inr x,.inr y]
    proveDef)
  have b : ∃ i, E i B := by
    by_contra h
    apply ne
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro i
    by_cases hi : E i o
    · exact Classical.byContradiction fun e => h ⟨i,(hB i).mpr ⟨hi,e⟩⟩
    exact ⟨fun v => (hi (dx i v)).elim,fun v => (hi (dy i v)).elim⟩
  obtain ⟨i,hi,minimal⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) B b
  obtain ⟨io,e⟩ := (hB i).mp hi
  exact ⟨i,io,fun j ji => Classical.byContradiction fun l =>
    minimal j ji ((hB j).mpr ⟨(naturalFacts H ho i io).1 j ji,l⟩),e⟩

private theorem flip (H : modelsZF E) (dx : setIncl E x o) (hn : E n o) :
    ∃ y, setIncl E y o ∧ Nearby E y x n ∧ ¬ (E n y ↔ E n x) := by
  obtain ⟨y,h⟩ := separate H o (fun i => ¬ (E i x ↔ i = n)) (by
    suffices d : Reflection.D E (fun s : Fin 3 → M => ¬ (E (s 0) (s 1) ↔ s 0 = s 2)) from
      d.sub ![.inl (),.inr x,.inr n]
    proveDef)
  refine ⟨y,fun i v => ((h i).mp v).1,?_,?_⟩
  · intro i hi
    have ne : i ≠ n := by rintro rfl; exact noLoop H i hi
    simp [h,ne, and_iff_right_of_imp (dx i)]
  simp [h,hn]
end RuleLemmas

private theorem perfectAvoid (H : modelsZF E) (ho : leastInductive E o)
    {D r f : M} (dom : ∀ x, E x A ↔ setIncl E x o)
    (dclear : ∀ x, E x D ↔ Clear E o f x)
    (predict : ∀ x n, setIncl E x o → E n o → ∃! y, Predict E D r x n y)
    {a l} (da : setIncl E a o) (hl : E l o) :
    ∃ K, ClosedPerfect E o (fun x => E x K) ∧
      ∀ x, E x K → Nearby E x a l ∧ ∀ i B, graphValue E f i B → E i o → ¬ E x B := by
  obtain ⟨K,hK⟩ := separate H A (fun x => Nearby E x a l ∧ Rule E o f D r l x) (by
    suffices d : Reflection.D E (fun s : Fin 7 → M =>
      Nearby E (s 0) (s 1) (s 2) ∧ Rule E (s 3) (s 4) (s 5) (s 6) (s 2) (s 0)) from
      d.sub ![.inl (),.inr a,.inr l,.inr o,.inr f,.inr D,.inr r]
    unfold Rule ErrorAt Predict First Avoid
    proveDef)
  have clear {x n y} (p : Predict E D r x n y) := (dclear y).mp p.1.1
  have correct {x n y} (hn : E n o) (p : Predict E D r x n y)
      (k) (hk : E k o) (e : ErrorAt E D r y k) : E k n := by
    by_contra bad
    obtain ⟨z,q,b⟩ := e
    have u : Predict E D r y k y := predictMove p (low H ho hn hk bad) (fun _ _ => Iff.rfl)
    have eq := (predict y k (clear p).1 hk).unique q u
    exact b (eq ▸ Iff.rfl)
  have real (x) (h : E x K) := (dom x).mp ((hK x).mp h).1
  have extend {x n y} (hx : E x K) (hn : E n o) (ln : setIncl E l n)
      (p : Predict E D r x n y) : E y K := by
    obtain ⟨_,a',rule⟩ := (hK x).mp hx
    exact (hK y).mpr ⟨(dom y).mpr (clear p).1,fun i hi =>
      (p.1.2 i (ln i hi)).trans (a' i hi),fun k hk lk e =>
        ruleMove H ho hn p.1.2 rule k hk (correct hn p k hk e) lk e⟩
  refine ⟨K,⟨?_,real,?_,?_⟩,?_⟩
  · obtain ⟨x,p,_⟩ := predict a l da hl
    -- Start the rule above the prescribed prefix.
    refine ⟨x,(hK x).mpr ⟨(dom x).mpr (clear p).1,p.1.2,?_⟩⟩
    intro k hk lk e
    exact False.elim (by
      have := correct hl p k hk e
      exact noLoop H k (lk k this))
  · intro x dx ap
    obtain ⟨y,hy,b⟩ := ap l hl
    refine (hK x).mpr ⟨(dom x).mpr dx,fun i hi =>
      (b i hi).trans (((hK y).mp hy).2.1 i hi),?_⟩
    intro k hk lk e
    obtain ⟨m,hm,km⟩ := ho.1.2 k hk
    obtain ⟨z,hz,c⟩ := ap m hm
    exact ruleMove H ho hm c ((hK z).mp hz).2.2 k hk ((km k).mpr (.inr rfl)) lk e
  · intro x hx t ht
    obtain ⟨n,hn,ln,tn⟩ := commonNat H ho hl ht
    have sub := (naturalFacts H ho n hn).2.1 t tn
    obtain ⟨y,p,_⟩ := predict x n (real x hx) hn
    by_cases eq : y = x
    · subst y
      obtain ⟨b,hb,v⟩ := (clear p).2 n hn
      obtain ⟨m,hm,bm,nm⟩ := commonNat H ho hb hn
      have inc := (naturalFacts H ho m hm).2.1 n nm
      obtain ⟨w,dw,wx,diff⟩ := flip H (real x hx) hm
      obtain ⟨u,hu,mu⟩ := ho.1.2 m hm
      obtain ⟨z,q,_⟩ := predict w u dw hu
      have zx : Nearby E z x m := fun i hi =>
        (q.1.2 i ((mu i).mpr (.inl hi))).trans (wx i hi)
      refine ⟨z,(hK z).mpr ⟨(dom z).mpr (clear q).1,fun i hi =>
        (zx i (inc i (ln i hi))).trans (((hK x).mp hx).2.1 i hi),?_⟩,?_,
        fun i hi => (zx i (inc i (sub i hi))).symm⟩
      · intro k hk lk e j jk d i ij
        rcases (mu k).mp (correct hu q k hk e) with km|rfl
        · exact ruleMove H ho hm zx ((hK x).mp hx).2.2 k hk km lk e j jk d i ij
        have jn := correct hn p j ((naturalFacts H ho k hm).1 j jk)
          (errorMove H ho hm jk zx d)
        exact fun B g s ds sz => v i ((naturalFacts H ho n hn).2.1 j jn i ij) B g s ds
          fun h he => (sz h (bm h he)).trans (zx h (bm h he))
      · rintro rfl
        exact diff (q.1.2 m ((mu m).mpr (.inr rfl))).symm
    exact ⟨y,extend hx hn ln p,eq,fun i hi => (p.1.2 i (sub i hi)).symm⟩
  · intro x hx
    refine ⟨((hK x).mp hx).2.1,?_⟩
    intro i B g hi xb
    have bad (n) (hn : E n o) (in' : E i n) : ∃ k, E k o ∧ ¬ E k n ∧ ErrorAt E D r x k := by
      obtain ⟨y,p,_⟩ := predict x n (real x hx) hn
      have ne : x ≠ y := by
        rintro rfl
        obtain ⟨b,_,h⟩ := (clear p).2 n hn
        exact h i in' B g x (real x hx) (fun _ _ => Iff.rfl) xb
      obtain ⟨k,hk,a',e⟩ := firstDiff H ho (real x hx) (clear p).1 ne
      have kn : ¬ E k n := fun h => e (p.1.2 k h).symm
      exact ⟨k,hk,kn,y,predictMove p (low H ho hn hk kn) (fun j h => (a' j h).symm),e⟩
    obtain ⟨n,hn,_,in'⟩ := commonNat H ho hl hi
    obtain ⟨j,hj,b,d⟩ := bad n hn in'
    have ij := low H ho hn hj b i in'
    obtain ⟨m,hm,lm,jm⟩ := commonNat H ho hl hj
    obtain ⟨k,hk,c,e⟩ := bad m hm ((naturalFacts H ho m hm).2.1 j jm i ij)
    exact ((hK x).mp hx).2.2 k hk (fun i h => low H ho hm hk c i (lm i h)) e j (low H ho hm hk c j jm) d i ij B g x
      (real x hx) (fun _ _ => Iff.rfl) xb

open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

private theorem noBaire (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (dom : ∀ x, E x A ↔ setIncl E x o)
    {C : Bool → M} (part : ∀ x, setIncl E x o → (E x (C true) ↔ ¬ E x (C false)))
    (hits : ∀ K, ClosedPerfect E o (fun x => E x K) → ∀ b, ∃ x, E x K ∧ E x (C b)) :
    ¬ BaireProperty E o (C false) := by
  rintro ⟨U,f,op,gf,nd,agree⟩
  obtain ⟨D,hd⟩ := separate H A (Clear E o f) (by
    suffices d : Reflection.D E (fun s : Fin 3 → M => Clear E (s 0) (s 1) (s 2)) from
      d.sub ![.inr o,.inr f,.inl ()]
    unfold Clear Avoid
    proveDef)
  have dc (x) : E x D ↔ Clear E o f x :=
    (hd x).trans (and_iff_right_of_imp fun h => (dom x).mpr h.1)
  obtain ⟨r,w⟩ := Enumeration.wellIff.mp (choiceWellOrdering E H ac) A
  have W : Well E A (graphValue E r) := ⟨w.2.1,w.2.2⟩
  have pred (x n) (dx : setIncl E x o) (hn : E n o) : ∃! y, Predict E D r x n y := by
    apply leastOf H W (Q := fun z => E z D ∧ Nearby E z x n)
    · suffices d : Reflection.D E (fun s : Fin 4 → M =>
        E (s 0) (s 1) ∧ Nearby E (s 0) (s 2) (s 3)) from
        d.sub ![.inl (),.inr D,.inr x,.inr n]
      proveDef
    · exact fun z h => ((hd z).mp h.1).1
    obtain ⟨y,hy,b⟩ := clearDense H ho ac dom (f := f) (by
      intro i hi a l da hl
      obtain ⟨B,v⟩ := (gf.1.1 i).mp hi
      obtain ⟨t,m,dt,hm,s,u,e⟩ := nd i B v a l da hl
      exact ⟨t,m,dt,hm,⟨s,u⟩,fun L g => (gf.1.2 i hi).unique v g ▸ e⟩) x n dx hn
    exact ⟨y,(dc y).mpr hy,b⟩
  have localize (a l) (da : setIncl E a o) (hl : E l o) (b : Bool) :
      ∃ x, setIncl E x o ∧ Nearby E x a l ∧ E x (C b) ∧ (E x (C false) ↔ E x U) := by
    obtain ⟨K,hk,g⟩ := perfectAvoid H ho dom dc pred da hl
    obtain ⟨x,hx,c⟩ := hits K hk b
    have dx := hk.2.1 x hx
    exact ⟨x,dx,(g x hx).1,c,agree x dx fun i B v =>
      (g x hx).2 i B v ((gf.1.1 i).mpr ⟨B,v⟩)⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨x,_,_,c,e⟩ := localize z z (fun i h => (vz i h).elim) hz false
  obtain ⟨dx,n,hn,ball⟩ := op x (e.mp c)
  obtain ⟨y,dy,b,k,g⟩ := localize x n dx hn true
  exact (part y dy).mp k (g.mpr (ball y dy (fun i hi => (b i hi).symm)))

open private closeNext closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

section Coin
variable {w K L t : M}

omit [Nonempty M] in
private theorem transferLit {k u d : M} (hd : E d o)
    (e : ∀ i a, E i o → (Digit E w k i a ↔ Digit E w u i a))
    (h : Lit E w k d) : Lit E w u d := by
  obtain ⟨a,g,p⟩ := h
  exact ⟨a,(e d a hd).mp g,p⟩

private theorem flowFork (H : modelsZF E) (ho : leastInductive E o)
    (flow : CoinFlow E o K L w)
    (put : ∀ x n k, E n o → Prefix E x n k → Live E o w k → E k t)
    {x n k d : M} (hn : E n o) (p : Prefix E x n k)
    (hd : E d o) (l : Lit E w k d) : Fork E o t x n := by
  by_contra fail
  have run : ∀ i, E i o → setIncl E n i →
      ∃ y r, Nearby E x y n ∧ Prefix E y i r ∧ Lit E w r d := by
    apply natInd H ho
    · suffices e : Reflection.D E (fun s : Fin 5 → M =>
        setIncl E (s 0) (s 1) → ∃ y r, Nearby E (s 2) y (s 0) ∧
          Prefix E y (s 1) r ∧ Lit E (s 3) r (s 4)) from
        e.sub ![.inr n,.inl (),.inr x,.inr w,.inr d]
      unfold Lit Digit voidSet
      proveDef
    · intro i hi sub
      obtain rfl := voidEq H (show voidSet E n from fun a h => hi a (sub a h)) hi
      exact ⟨x,k,fun _ _ => Iff.rfl,p,l⟩
    intro i j hi ij ih sub
    have hj := closeNext H ho.1 hi ij
    by_cases eq : n = j
    · subst j
      exact ⟨x,k,fun _ _ => Iff.rfl,p,l⟩
    have ni : setIncl E n i := low H ho hn hi (by
      intro h
      apply eq
      apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
      intro a
      refine ⟨sub a,fun e => ?_⟩
      rcases (ij a).mp e with u|rfl
      · exact (naturalFacts H ho n hn).2.1 i h a u
      exact h)
    have nj := (ij n).mpr (Or.symm (by
      rcases comparable H ho n hn i hi with h|h|h
      · exact (noLoop H i (ni i h)).elim
      · exact .inl h.symm
      exact .inr h))
    obtain ⟨y,r,a,q,b⟩ := ih ni
    obtain ⟨s,hs⟩ := separate H o (fun h => E h y) ((Reflection.D.mem E true false).sub
      fun c => if c then .inl () else .inr y)
    obtain ⟨z,_,zs,diff⟩ := flip H (x := s) (fun h e => ((hs h).mp e).1) hi
    have yz : Nearby E y z i := fun h e =>
      ((hs h).trans (and_iff_right ((naturalFacts H ho i hi).1 h e))).symm.trans (zs h e).symm
    have ne : ¬ Nearby E y z j := fun e => diff
      ((e i ((ij i).mpr (.inr rfl))).symm.trans ((hs i).trans (and_iff_right hi)).symm)
    have az : Nearby E x z n := fun h e => (a h e).trans (yz h (ni h e))
    obtain ⟨u,_,pu⟩ := prefixTotal H ho y j hj
    obtain ⟨v,_,pv⟩ := prefixTotal H ho z j hj
    have add := (flow y i r hi q).2.2.2 j y z u v ij (fun _ _ => Iff.rfl) yz ne pu pv
    by_cases hu : Live E o w u
    · by_cases hv : Live E o w v
      · exact (fail ⟨j,y,z,hj,nj,⟨u,pu,put y j u hj pu hu⟩,
          ⟨v,pv,put z j v hj pv hv⟩,a,az,ne⟩).elim
      exact ⟨y,u,a,pu,transferLit hd (add.2.1 hv) b⟩
    exact ⟨z,v,az,pv,transferLit hd (add.1 hu) b⟩
  obtain ⟨j,hj,dj⟩ := ho.1.2 d hd
  have nd := low H ho hn hd (fun e => (flow x n k hn p).1.2.2.1 d e l)
  obtain ⟨y,r,_,q,b⟩ := run j hj fun a h => (dj a).mpr (.inl (nd a h))
  exact (flow y j r hj q).1.2.2.1 d ((dj d).mpr (.inr rfl)) b

private theorem coinPerfect (H : modelsZF E) (ho : leastInductive E o)
    (dom : ∀ x, E x A ↔ setIncl E x o)
    (flow : CoinFlow E o K L w) {z k : M} (hz : E z o) (p : Prefix E z z k)
    (live : Live E o w k) :
    ∃ B, ClosedPerfect E o (fun x => E x B) ∧
      ∀ x, E x B → ∀ n, E n o → ∃ y, (E y K ∨ E y L) ∧ Nearby E x y n := by
  obtain ⟨T,hT⟩ := separate H o (fun r => ∃ x n, E n o ∧ Prefix E x n r ∧ Live E o w r) (by
    suffices e : Reflection.D E (fun s : Fin 3 → M => ∃ x n, E n (s 0) ∧
        Prefix E x n (s 1) ∧ Live E (s 0) (s 2) (s 1)) from
      e.sub ![.inr o,.inl (),.inr w]
    unfold Live Lit Digit voidSet
    proveDef)
  have put (x n r) (hn : E n o) (q : Prefix E x n r) (l : Live E o w r) : E r T :=
    (hT r).mpr ⟨(prefixPositive H ho n hn x r q).1,x,n,hn,q,l⟩
  have test : TestTree E o T := by
    refine ⟨⟨k,put z z k hz p live⟩,?_⟩
    intro r hr
    obtain ⟨_,x,n,hn,q,d,hd,l⟩ := (hT r).mp hr
    refine ⟨n,x,hn,q,?_,flowFork H ho flow put hn q hd l⟩
    intro i hi
    have io := (naturalFacts H ho n hn).1 i hi
    obtain ⟨s,_,ps⟩ := prefixTotal H ho x i io
    exact ⟨s,ps,put x i s io ps ⟨d,hd,(flow x n r hn q).2.2.1 i s hi ps d hd l⟩⟩
  obtain ⟨B,hB⟩ := separate H A (Path E o T)
    ((pathD E (0 : Fin 3) 1 2).sub ![.inr o,.inr T,.inl ()])
  have branch (x) : E x B ↔ setIncl E x o ∧ Path E o T x :=
    (hB x).trans (and_congr_left' (dom x))
  refine ⟨B,?_,?_⟩
  · have eq := funext fun x => propext (branch x)
    rw [eq]
    exact ((goodIff H ho).mpr test).1
  intro x hx n hn
  obtain ⟨r,q,hr⟩ := ((branch x).mp hx).2 n hn
  obtain ⟨_,_,_,_,_,l⟩ := (hT r).mp hr
  exact (flow x n r hn q).2.1 l

private theorem noCoin (H : modelsZF E) (ho : leastInductive E o)
    (dom : ∀ x, E x A ↔ setIncl E x o)
    {C : Bool → M} (part : ∀ x, setIncl E x o → (E x (C true) ↔ ¬ E x (C false)))
    (hits : ∀ K, ClosedPerfect E o (fun x => E x K) → ∀ b, ∃ x, E x K ∧ E x (C b)) :
    ¬ CoinMeasurable E o (C false) := by
  intro m
  obtain ⟨i,hi,vi⟩ := ho.1.1
  obtain ⟨d,hd,id'⟩ := ho.1.2 i hi
  obtain ⟨K,L,w,z,k,a,b,cl,dl,inc,out,flow,vz,p,g,q,big⟩ := m d hd
  obtain rfl := voidEq H vi vz
  obtain ⟨u,pu,child⟩ := prefixPrev H id' q
  have ud := nextEq H (prefixZero vi pu) id'
  subst u
  have db := (childLarger H ho hd vi ((id' i).mpr (.inr rfl)) child).2
  have live : Live E o w k := by
    refine ⟨d,hd,a,g,fun va => ?_⟩
    rcases big with h|h
    · exact va d (h d db)
    rcases (h d).mp db with e|e
    · exact va d e
    exact va i (e ▸ (id' i).mpr (.inr rfl))
  obtain ⟨B,perf,near⟩ := coinPerfect H ho dom flow hi p live
  obtain ⟨x,hx,cx⟩ := hits B perf false
  have ex : ∃ n, E n o ∧ ¬ ∃ y, E y L ∧ Nearby E x y n := by
    by_contra! h
    exact out x (dl.2 x (perf.2.1 x hx) (fun n hn => by simpa using h n hn)) cx
  obtain ⟨n,hn,avoid⟩ := ex
  obtain ⟨D,hD⟩ := separate H B (fun y => Nearby E x y n)
    ((nearbyD E (0 : Fin 3) 1 2).sub ![.inr x,.inl (),.inr n])
  have sub (y) (hy : E y D) := ((hD y).mp hy).1
  have pd : ClosedPerfect E o (fun y => E y D) := by
    refine ⟨⟨x,(hD x).mpr ⟨hx,fun _ _ => Iff.rfl⟩⟩,fun y hy => perf.2.1 y (sub y hy),?_,?_⟩
    · intro y dy ap
      obtain ⟨u,hu,e⟩ := ap n hn
      refine (hD y).mpr ⟨perf.2.2.1 y dy ?_,fun j hj =>
        (((hD u).mp hu).2 j hj).trans (e j hj).symm⟩
      intro r hr
      obtain ⟨v,hv,a'⟩ := ap r hr
      exact ⟨v,sub v hv,a'⟩
    intro y hy r hr
    obtain ⟨s,hs,ns,rs⟩ := commonNat H ho hn hr
    obtain ⟨v,hv,ne,e⟩ := perf.2.2.2 y (sub y hy) s hs
    have tr := (naturalFacts H ho s hs).2.1
    exact ⟨v,(hD v).mpr ⟨hv,fun j hj =>
      (((hD y).mp hy).2 j hj).trans (e j (ns j hj))⟩,ne,fun j hj => e j (tr r rs j hj)⟩
  obtain ⟨y,hy,cy⟩ := hits D pd true
  have dy := pd.2.1 y hy
  apply (part y dy).mp cy
  apply inc
  apply cl.2 y dy
  intro r hr
  obtain ⟨s,hs,ns,rs⟩ := commonNat H ho hn hr
  obtain ⟨v,hv,e⟩ := near y (sub y hy) s hs
  have tr := (naturalFacts H ho s hs).2.1
  rcases hv with b'|b'
  · exact ⟨v,b',fun j hj => e j (tr r rs j hj)⟩
  exact (avoid ⟨v,b',fun j hj =>
    (((hD y).mp hy).2 j hj).trans (e j (ns j hj))⟩).elim
end Coin

section Sandwich
variable {μ d j : M}
private theorem shrinkCover {P Q : M → Prop} (c : Covered E μ d P)
    (h : ∀ x, Q x → P x) : Covered E μ d Q := by
  obtain ⟨U,b,u⟩ := c
  exact ⟨U,b,fun x hx => u x (h x hx)⟩

private theorem splitCover (m : CoinBounds E o μ) (hd : E d o) (dj : Next E d j)
    {P Q R : M → Prop} (a : Covered E μ j P) (b : Covered E μ j Q)
    (h : ∀ x, R x → P x ∨ Q x) : Covered E μ d R := by
  obtain ⟨U,u,hu⟩ := a
  obtain ⟨V,v,hv⟩ := b
  exact shrinkCover (m.halves d j U V hd dj u v) fun x hx => (h x hx).imp (hu x) (hv x)

private theorem seriesCover (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (m : CoinBounds E o μ)
    (hd : E d o) (P : M → M → Prop)
    (dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)))
    (h : ∀ i k, E i o → E k o → SumNat E j i k → Covered E μ k (P i))
    (dj : Next E d j) :
    Covered E μ d (fun x => ∃ i, E i o ∧ P i x) := by
  have un := (unionSemantics E).mp (H _ (by simp [memZF]))
  obtain ⟨B,hB⟩ := un μ
  obtain ⟨T,hT⟩ := un B
  let Q := fun i U => ∃ k, E k o ∧ SumNat E j i k ∧ BoundAt E μ k U ∧ ∀ x, P i x → E x U
  have dq : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub fun b => if b then .inl none else .inr o
    apply Reflection.D.and
    · exact (plusD E (0 : Fin 3) 1 2).sub ![.inr j,.inl (some true),.inl none]
    apply Reflection.D.and
    · exact (Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr μ,.inl none,.inl (some false)]
    apply Reflection.D.all
    exact (dp.sub (fun b => if b then .inl (some (some true)) else .inl none)).imp
      (Reflection.D.mem E none (some (some false)))
  obtain ⟨f,gf,hf⟩ := ThinGraph.chooseEach H ac T Q dq (A := o) (by
    intro i hi
    obtain ⟨k,hk,p⟩ := plusTotal H ho (closeNext H ho.1 hd dj) i hi
    obtain ⟨U,b,u⟩ := h i k hi hk p
    refine ⟨U,?_,k,hk,p,b,u⟩
    obtain ⟨z,hz,s,_,r,a,c⟩ := b
    exact (hT U).mpr ⟨r,(hB r).mpr ⟨z,hz,(c r).mpr (.inr rfl)⟩,(a U).mpr (.inr rfl)⟩)
  apply shrinkCover (m.series d j f hd dj gf (by
    intro i U v
    obtain ⟨k,hk,p,b,_⟩ := (hf i U v).2
    exact ⟨k,hk,p,b⟩))
  rintro x ⟨i,hi,hx⟩
  obtain ⟨U,v⟩ := (gf.1.1 i).mp hi
  obtain ⟨_,_,_,_,u⟩ := (hf i U v).2
  exact ⟨i,U,v,u x hx⟩

private theorem countCover (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (m : CoinBounds E o μ)
    {T : M} (sm : injectsInto E T o) (hd : E d o) :
    Covered E μ d (fun x => setIncl E x o ∧ E x T) := by
  obtain ⟨f,gf,into,inj⟩ := sm
  obtain ⟨j,_,dj⟩ := ho.1.2 d hd
  let P := fun i x => setIncl E x o ∧ graphValue E f x i
  have dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)) :=
    ((inclD E true false).sub fun b => if b then .inl false else .inr o).and
      ((Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr f,.inl false,.inl true])
  apply shrinkCover (seriesCover H ho ac m hd P dp (j := j) ?_ dj)
  · rintro x ⟨dx,hx⟩
    obtain ⟨i,v⟩ := (gf.1.1 x).mp hx
    exact ⟨i,into x i v,dx,v⟩
  intro i k _ hk _
  by_cases e : ∃ y, graphValue E f y i
  · obtain ⟨y,hy⟩ := e
    apply shrinkCover (m.cylinder k hk y)
    rintro x ⟨dx,v⟩
    obtain rfl := inj x y i v hy
    exact ⟨dx,fun _ _ => Iff.rfl⟩
  exact shrinkCover (m.cylinder k hk i) fun x hx => (e ⟨x,hx.2⟩).elim

private def Inner (E : M → M → Prop) (o μ : M) (P : M → Prop) :=
  ∀ d, E d o → ∃ K, Closed E o K ∧ (∀ x, E x K → P x) ∧
    Covered E μ d (fun x => P x ∧ ¬ E x K)

private def Reg (E : M → M → Prop) (o μ B : M) :=
  (∀ x, E x B → setIncl E x o) ∧ Inner E o μ (fun x => E x B) ∧
    Inner E o μ (fun x => setIncl E x o ∧ ¬ E x B)

private theorem closedD' {α : Type} (a b : α) :
    Reflection.D E (fun s => Closed E (s a) (s b)) := by
  unfold Closed
  proveDef

private theorem regD {α : Type} (a b c : α) :
    Reflection.D E (fun s => Reg E (s a) (s b) (s c)) := by
  unfold Reg Inner Covered BoundAt
  proveDef
  all_goals apply closedD'

private def PartialUnion (E : M → M → Prop) (f n x : M) :=
  ∃ i K, E i n ∧ graphValue E f i K ∧ E x K

private theorem partialClosed (H : modelsZF E) (ho : leastInductive E o)
    (dom : ∀ x, E x A ↔ setIncl E x o) {f : M} (gf : graphOn E f o)
    (cl : ∀ i K, graphValue E f i K → Closed E o K) (n) (hn : E n o) :
    ∃ K, Closed E o K ∧ ∀ x, E x K ↔ PartialUnion E f n x := by
  have real (x) (h : PartialUnion E f n x) : setIncl E x o := by
    obtain ⟨i,K,_,v,hx⟩ := h
    exact (cl i K v).1 x hx
  obtain ⟨K,hK⟩ := separate H A (PartialUnion E f n) (by
    suffices t : Reflection.D E (fun s : Fin 3 → M => PartialUnion E (s 0) (s 1) (s 2)) from
      t.sub ![.inr f,.inr n,.inl ()]
    unfold PartialUnion
    proveDef)
  have eq (x) := (hK x).trans (and_iff_right_of_imp fun h => (dom x).mpr (real x h))
  refine ⟨K,⟨fun x hx => real x ((eq x).mp hx),?_⟩,eq⟩
  intro x dx ap
  have avoid : ∀ u, E u o → ¬ PartialUnion E f u x →
      ∃ r, E r o ∧ ∀ y, Nearby E x y r → ¬ PartialUnion E f u y := by
    apply natInd H ho
    · suffices t : Reflection.D E (fun s : Fin 4 → M =>
        ¬ PartialUnion E (s 0) (s 1) (s 2) → ∃ r, E r (s 3) ∧
          ∀ y, Nearby E (s 2) y r → ¬ PartialUnion E (s 0) (s 1) y) from
        t.sub ![.inr f,.inl (),.inr x,.inr o]
      unfold PartialUnion
      proveDef
    · intro u vu _
      obtain ⟨z,hz,_⟩ := ho.1.1
      refine ⟨z,hz,?_⟩
      rintro y _ ⟨i,_,hi,_⟩
      exact vu i hi
    intro i j hi ij ih e
    obtain ⟨r,hr,a⟩ := ih (by
      rintro ⟨l,B,hl,v,b⟩
      exact e ⟨l,B,(ij l).mpr (.inl hl),v,b⟩)
    obtain ⟨B,v⟩ := (gf.1.1 i).mp hi
    have ex : ∃ s, E s o ∧ ¬ ∃ y, E y B ∧ Nearby E x y s := by
      by_contra! h
      exact e ⟨i,B,(ij i).mpr (.inr rfl),v,(cl i B v).2 x dx
        (fun s hs => by simpa using h s hs)⟩
    obtain ⟨s,hs,b⟩ := ex
    obtain ⟨t,ht,rt,st⟩ := commonNat H ho hr hs
    refine ⟨t,ht,?_⟩
    rintro y p ⟨l,L,hl,w,hy⟩
    rcases (ij l).mp hl with h|rfl
    · exact a y (fun k hk => p k (rt k hk)) ⟨l,L,h,w,hy⟩
    obtain rfl := (gf.1.2 _ hi).unique w v
    exact b ⟨y,hy,fun k hk => p k ((naturalFacts H ho t ht).2.1 _ st k hk)⟩
  apply (eq x).mpr
  by_contra e
  obtain ⟨r,hr,h⟩ := avoid n hn e
  obtain ⟨y,hy,p⟩ := ap r hr
  exact h y p ((eq y).mp hy)

private theorem familyInner (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (m : CoinBounds E o μ)
    (dom : ∀ x, E x A ↔ setIncl E x o) (P : M → M → Prop)
    (dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)))
    (inn : ∀ i, E i o → Inner E o μ (P i)) (hd : E d o) :
    ∃ f, graphOn E f o ∧
      (∀ i K, graphValue E f i K → Closed E o K ∧ ∀ x, E x K → P i x) ∧
      Covered E μ d (fun x => ∃ i K, graphValue E f i K ∧ P i x ∧ ¬ E x K) := by
  obtain ⟨j,hj,dj⟩ := ho.1.2 d hd
  obtain ⟨B,hB⟩ := (powerSetSemantics E).mp (H _ (by simp [memZF])) A
  let Q := fun i K => Closed E o K ∧ (∀ x, E x K → P i x) ∧
    ∃ k, E k o ∧ SumNat E j i k ∧ Covered E μ k (fun x => P i x ∧ ¬ E x K)
  have dq : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.and
    · exact (closedD' (E := E) true false).sub fun b => if b then .inr o else .inl false
    apply Reflection.D.and
    · apply Reflection.D.all
      exact (Reflection.D.mem E none (some false)).imp
        (dp.sub fun b => if b then .inl (some true) else .inl none)
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub fun b => if b then .inl none else .inr o
    apply Reflection.D.and
    · exact (plusD E (0 : Fin 3) 1 2).sub ![.inr j,.inl (some true),.inl none]
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr μ,.inl (some none),.inl none]
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact (dp.sub fun b => if b then .inl (some (some (some true))) else .inl none).and
        (Reflection.D.mem E none (some (some (some false)))).neg
    exact Reflection.D.mem E none (some none)
  obtain ⟨f,gf,hf⟩ := ThinGraph.chooseEach H ac B Q dq (A := o) (by
    intro i hi
    obtain ⟨k,hk,p⟩ := plusTotal H ho hj i hi
    obtain ⟨K,cl,sub,c⟩ := inn i hi k hk
    exact ⟨K,(hB K).mpr fun x hx => (dom x).mpr (cl.1 x hx),cl,sub,k,hk,p,c⟩)
  refine ⟨f,gf,fun i K v => ⟨(hf i K v).2.1,(hf i K v).2.2.1⟩,?_⟩
  let R := fun i x => ∃ K, graphValue E f i K ∧ P i x ∧ ¬ E x K
  have dr : Reflection.D E (fun s : Bool → M => R (s true) (s false)) := by
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr f,.inl (some true),.inl none]
    exact (dp.sub fun b => .inl (some b)).and (Reflection.D.mem E (some false) none).neg
  apply shrinkCover (seriesCover H ho ac m hd R dr (j := j) ?_ dj)
  · rintro x ⟨i,K,v,h⟩
    exact ⟨i,(gf.1.1 i).mpr ⟨K,v⟩,K,v,h⟩
  intro i k hi hk p
  obtain ⟨K,v⟩ := (gf.1.1 i).mp hi
  obtain ⟨l,hl,q,c⟩ := (hf i K v).2.2.2
  have eq : k = l := (plusCompare H ho i hi j j k l hj hj p q).2.1 rfl
  subst l
  apply shrinkCover c
  rintro x ⟨L,w,h⟩
  obtain rfl := (gf.1.2 i hi).unique w v
  exact h

private theorem regUnion (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (m : CoinBounds E o μ)
    (dom : ∀ x, E x A ↔ setIncl E x o) {g U : M} (gg : graphOn E g o)
    (rg : ∀ i K, graphValue E g i K → Reg E o μ K)
    (u : ∀ x, E x U ↔ ∃ i K, graphValue E g i K ∧ E x K) : Reg E o μ U := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,K,v,h⟩ := (u x).mp hx
    exact (rg i K v).1 x h
  · let P := fun i x => ∃ B, graphValue E g i B ∧ E x B
    have dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)) := by
      apply Reflection.D.ex
      exact ((Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr g,.inl (some true),.inl none]).and
        (Reflection.D.mem E (some false) none)
    have inn (i) (hi : E i o) : Inner E o μ (P i) := by
      obtain ⟨B,v⟩ := (gg.1.1 i).mp hi
      have eq : P i = fun x => E x B := by
        funext x
        apply propext
        refine ⟨?_,fun h => ⟨B,v,h⟩⟩
        rintro ⟨D,w,h⟩
        rwa [← (gg.1.2 i hi).unique w v]
      rw [eq]
      exact (rg i B v).2.1
    intro d hd
    obtain ⟨j,hj,dj⟩ := ho.1.2 d hd
    obtain ⟨f,gf,hf,c⟩ := familyInner H ho ac m dom P dp inn hj
    have cl := fun i K v => (hf i K v).1
    obtain ⟨n,hn,t⟩ := m.continuity f gf cl j hj
    obtain ⟨K,ck,e⟩ := partialClosed H ho dom gf cl n hn
    refine ⟨K,ck,?_,splitCover m hd dj c t ?_⟩
    · intro x hx
      obtain ⟨i,L,_,v,h⟩ := (e x).mp hx
      exact (u x).mpr ⟨i,(hf i L v).2 x h⟩
    rintro x ⟨hx,hk⟩
    obtain ⟨i,B,w,h⟩ := (u x).mp hx
    obtain ⟨L,v⟩ := (gf.1.1 i).mp ((gg.1.1 i).mpr ⟨B,w⟩)
    by_cases b : E x L
    · exact .inr ⟨⟨i,L,v,b⟩,fun p => hk ((e x).mpr p)⟩
    exact .inl ⟨i,L,v,⟨B,w,h⟩,b⟩
  let P := fun i x => setIncl E x o ∧ ∀ B, graphValue E g i B → ¬ E x B
  have dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)) := by
    apply Reflection.D.and
    · exact (inclD E true false).sub fun b => if b then .inl false else .inr o
    apply Reflection.D.all
    exact ((Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr g,.inl (some true),.inl none]).imp
      (Reflection.D.mem E (some false) none).neg
  have inn (i) (hi : E i o) : Inner E o μ (P i) := by
    obtain ⟨B,v⟩ := (gg.1.1 i).mp hi
    have eq : P i = fun x => setIncl E x o ∧ ¬ E x B := by
      funext x
      apply propext
      refine and_congr_right fun _ => ⟨fun h => h B v,?_⟩
      intro h D w
      rwa [(gg.1.2 i hi).unique w v]
    rw [eq]
    exact (rg i B v).2.2
  intro d hd
  obtain ⟨f,gf,hf,c⟩ := familyInner H ho ac m dom P dp inn hd
  obtain ⟨K,hK⟩ := separate H A (fun x => ∀ i L, graphValue E f i L → E x L) (by
    suffices t : Reflection.D E (fun s : Bool → M =>
        ∀ i L, graphValue E (s true) i L → E (s false) L) from
      t.sub fun b => if b then .inr f else .inl ()
    proveDef)
  have real (x) (hx : E x K) := (dom x).mp ((hK x).mp hx).1
  refine ⟨K,⟨real,?_⟩,fun x hx => ⟨real x hx,?_⟩,shrinkCover c ?_⟩
  · intro x dx ap
    refine (hK x).mpr ⟨(dom x).mpr dx,?_⟩
    intro i L v
    apply (hf i L v).1.2 x dx
    intro n hn
    obtain ⟨y,hy,p⟩ := ap n hn
    exact ⟨y,((hK y).mp hy).2 i L v,p⟩
  · intro e
    obtain ⟨i,B,w,h⟩ := (u x).mp e
    obtain ⟨L,v⟩ := (gf.1.1 i).mp ((gg.1.1 i).mpr ⟨B,w⟩)
    exact ((hf i L v).2 x (((hK x).mp hx).2 i L v)).2 B w h
  rintro x ⟨⟨dx,e⟩,k⟩
  by_contra fail
  apply k
  refine (hK x).mpr ⟨(dom x).mpr dx,?_⟩
  intro i L v
  exact Classical.byContradiction fun h => fail ⟨i,L,v,⟨dx,fun B w b =>
    e ((u x).mpr ⟨i,B,w,b⟩)⟩,h⟩

private theorem borelReg (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (m : CoinBounds E o μ)
    (dom : ∀ x, E x A ↔ setIncl E x o) {B : M} (b : BorelSet E o B) : Reg E o μ B := by
  obtain ⟨V,hV⟩ := (powerSetSemantics E).mp (H _ (by simp [memZF])) A
  obtain ⟨S,hS⟩ := separate H V (Reg E o μ)
    ((regD (E := E) (0 : Fin 3) 1 2).sub ![.inr o,.inr μ,.inl ()])
  have eq (K) : E K S ↔ Reg E o μ K :=
    (hS K).trans (and_iff_right_of_imp fun r =>
      (hV K).mpr fun x hx => (dom x).mpr (r.1 x hx))
  apply (eq B).mp
  apply b
  · intro K L ck cl e
    apply (eq K).mpr
    refine ⟨ck.1,?_,?_⟩
    · intro d hd
      exact ⟨K,ck,fun _ => id,shrinkCover (m.cylinder d hd K)
        fun _ h => (h.2 h.1).elim⟩
    intro d hd
    exact ⟨L,cl,fun x hx => ⟨cl.1 x hx,(e x (cl.1 x hx)).mp hx⟩,
      shrinkCover (m.cylinder d hd L) fun x h => (h.2 ((e x h.1.1).mpr h.1.2)).elim⟩
  · intro K L hk e
    obtain ⟨real,inn,out⟩ := (eq K).mp hk
    apply (eq L).mpr
    refine ⟨fun x hx => ((e x).mp hx).1,?_,?_⟩
    · rwa [show (fun x => E x L) = (fun x => setIncl E x o ∧ ¬ E x K) from
        funext fun x => propext (e x)]
    have dbl : (fun x => setIncl E x o ∧ ¬ E x L) = fun x => E x K := by
      funext x
      apply propext
      rw [e]
      exact ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
        fun h => ⟨real x h,fun t => t.2 h⟩⟩
    rwa [dbl]
  intro f U gf hf u
  exact (eq U).mpr (regUnion H ho ac m dom gf (fun i K v => (eq K).mp (hf i K v)) u)

private theorem noCompleted (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    (dom : ∀ x, E x A ↔ setIncl E x o) {C : Bool → M}
    (part : ∀ x, setIncl E x o → (E x (C true) ↔ ¬ E x (C false)))
    (sm : ∀ b K, Closed E o K → setIncl E K (C b) → injectsInto E K o) :
    ¬ Completed E o (C false) := by
  rintro ⟨μ,B,D,m,b,t,bc,cd,gap⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨i,hi,zi⟩ := ho.1.2 z hz
  obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
  obtain ⟨k,hk,jk⟩ := ho.1.2 j hj
  obtain ⟨K,cl,sub,c⟩ := (borelReg H ho ac m dom b).2.1 k hk
  obtain ⟨L,dl,out,e⟩ := (borelReg H ho ac m dom t).2.2 k hk
  have sk := sm false K cl fun x hx => bc x (sub x hx)
  have sl := sm true L dl fun x hx => (part x (out x hx).1).mpr
    fun h => (out x hx).2 (cd x h)
  obtain ⟨T,st,kt,lt⟩ := twoSmall H ho ac sk sl
  have side : Covered E μ j (fun x => (E x B ∧ ¬ E x K) ∨
      ((setIncl E x o ∧ ¬ E x D) ∧ ¬ E x L)) :=
    splitCover m hj jk c e fun _ => id
  have rest : Covered E μ j (fun x => (E x D ∧ ¬ E x B) ∨ (setIncl E x o ∧ E x T)) :=
    splitCover m hj jk (gap k hk) (countCover H ho ac m st hk) fun _ => id
  apply m.unit z i vz zi
  apply splitCover m hi ij side rest
  intro x dx
  by_cases h : E x T
  · exact .inr (.inr ⟨dx,h⟩)
  by_cases r : E x B
  · exact .inl (.inl ⟨r,fun a => h (kt x a)⟩)
  by_cases s : E x D
  · exact .inr (.inl ⟨s,r⟩)
  exact .inl (.inr ⟨⟨dx,s⟩,fun a => h (lt x a)⟩)

/-- Reserve one more term's entire tail budget after each finite
partial sum. This induction is over the model's own natural numbers. -/
private theorem geometric (H : modelsZF E) (ho : leastInductive E o)
    {S : M} (m : ProbabilityCuts E o S μ) : CoinBounds E o μ := by
  refine ⟨m.unit,m.cylinder,m.halves,?_,fun f gf cl =>
    m.remainder f gf fun i K v => m.closed K (cl i K v)⟩
  intro d j f hd dj gf terms
  have hj := closeNext H ho.1 hd dj
  apply m.below f gf (by
    intro i U v
    obtain ⟨k,hk,_,b⟩ := terms i U v
    exact m.domain k U hk b) d hd
  have run : ∀ n, E n o → ∀ k l W, SumNat E j n k → Next E l k →
      BoundAt E μ l W → Covered E μ d (fun x => PartialUnion E f n x ∨ E x W) := by
    apply natInd H ho
    · suffices t : Reflection.D E (fun s : Fin 5 → M =>
        ∀ k l W, SumNat E (s 0) (s 1) k → Next E l k →
        BoundAt E (s 2) l W → Covered E (s 2) (s 3)
          (fun x => PartialUnion E (s 4) (s 1) x ∨ E x W)) from
        t.sub ![.inr j,.inl (),.inr μ,.inr d,.inr f]
      unfold BoundAt Covered PartialUnion
      unfold BoundAt
      proveDef
      all_goals first | apply plusD | apply nextD | apply Bernstein.orD <;> proveDef
    · intro n vn k l W p lk w
      obtain rfl := plusZero vn (show Plus E j n k from p)
      have eq : l = d := by
        by_contra ne
        have a := (lk d).mp ((dj d).mpr (.inr rfl))
        have b := (dj l).mp ((lk l).mpr (.inr rfl))
        have dl := a.resolve_right (Ne.symm ne)
        exact noLoop H d ((naturalFacts H ho d hd).2.1 l (b.resolve_right ne) d dl)
      subst l
      refine ⟨W,w,?_⟩
      rintro x (⟨i,_,hi,_⟩|e)
      · exact (vn i hi).elim
      exact e
    intro n r hn nr ih k l W p lk w
    obtain ⟨a,q,ak⟩ := plusPrev H nr (show Plus E j r k from p)
    have ha := plusNat H ho hn hj q
    have eq : l = a := by
      by_contra ne
      have al := ((lk a).mp ((ak a).mpr (.inr rfl))).resolve_right (Ne.symm ne)
      have la := ((ak l).mp ((lk l).mpr (.inr rfl))).resolve_right ne
      exact noLoop H a ((naturalFacts H ho a ha).2.1 l la a al)
    subst l
    obtain ⟨V,v⟩ := (gf.1.1 n).mp hn
    obtain ⟨b,_,t,u⟩ := terms n V v
    obtain rfl := (plusCompare H ho n hn j j a b hj hj q t).2.1 rfl
    have pred : ∃ c, E c o ∧ Next E c a := by
      have aux : ∀ i, E i o → ∀ y, Plus E j i y → ∃ c, E c o ∧ Next E c y := by
        apply natInd H ho
        · suffices e : Reflection.D E (fun s : Fin 3 → M => ∀ y, Plus E (s 0) (s 1) y →
              ∃ c, E c (s 2) ∧ Next E c y) from e.sub ![.inr j,.inl (),.inr o]
          proveDef
          all_goals first | apply plusD | apply nextD
        · intro i vi y h
          rw [plusZero vi h]
          exact ⟨d,hd,dj⟩
        intro i t hi it _ y h
        obtain ⟨c,z,b⟩ := plusPrev H it h
        exact ⟨c,plusNat H ho hi hj z,b⟩
      exact aux n hn a q
    obtain ⟨c,hc,ca⟩ := pred
    obtain ⟨Z,z,inc⟩ := m.halves c a V W hc ca u w
    apply shrinkCover (ih a c Z q ca z)
    rintro x (⟨i,L,hi,g,e⟩|e)
    · rcases (nr i).mp hi with h|rfl
      · exact .inl ⟨i,L,h,g,e⟩
      obtain rfl := (gf.1.2 _ hn).unique g v
      exact .inr (inc x (.inl e))
    exact .inr (inc x (.inr e))
  intro n hn
  obtain ⟨k,hk,p⟩ := plusTotal H ho hj n hn
  obtain ⟨U,v⟩ := (gf.1.1 n).mp hn
  obtain ⟨a,ha,q,u⟩ := terms n U v
  obtain rfl := (plusCompare H ho n hn j j k a hj hj p q).2.1 rfl
  obtain ⟨r,hr,nr⟩ := ho.1.2 n hn
  obtain ⟨b,_,t⟩ := plusTotal H ho hj r hr
  obtain ⟨c,h,cb⟩ := plusPrev H nr t
  obtain rfl := (plusCompare H ho n hn j j k c hj hj p h).2.1 rfl
  apply shrinkCover (run r hr b k U t cb u)
  rintro x ⟨i,L,hi,g,e⟩
  exact .inl ⟨i,L,(nr i).mpr (.inl hi),g,e⟩
end Sandwich

private theorem assembleExamples (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    {P : Programs} {a : M} {R : M → M → Prop} {test : Bool → Bernstein.Test}
    {p : Bernstein.Test} (result : Result E o P a R test)
    (graph : ∀ C, (∀ x, E x C ↔ setIncl E x o ∧
      ∃ d f g b, Bernstein.Binary E o d ∧ Bernstein.Binary E o f ∧ Bernstein.Binary E o g ∧
        Bernstein.Binary E o b ∧ Matrix E o (test false) a x d f g b) →
      ThinGraph.Conclusion E o (test false) p a C)
    (dom : ∀ x, E x A ↔ setIncl E x o) : Examples E o a test p := by
  obtain ⟨h,C,_,color,hits,cert⟩ := result
  have part (x) (dx : setIncl E x o) : E x (C true) ↔ ¬ E x (C false) := by
    simp [color,Color,dx]
  have defs (b x) : E x (C b) ↔ setIncl E x o ∧
      ∃ d f g t, Bernstein.Binary E o d ∧ Bernstein.Binary E o f ∧ Bernstein.Binary E o g ∧
        Bernstein.Binary E o t ∧ Matrix E o (test b) a x d f g t := by
    refine ⟨fun hx => ?_,fun h => (cert b x h.1).1.mpr h.2⟩
    have dx := ((color b x).mp hx).1
    exact ⟨dx,(cert b x dx).1.mp hx⟩
  have sm (b K) (cl : Closed E o K) (inc : setIncl E K (C b)) : injectsInto E K o := by
    apply closedSmall H ho ac cl
    intro B perf bk
    obtain ⟨x,hx,c⟩ := hits B perf (!b)
    have e := inc x (bk x hx)
    have u := part x (perf.2.1 x hx)
    cases b
    · exact u.mp c e
    · exact u.mp e c
  refine ⟨C,part,defs,hits,graph _ (defs false),noBaire H ho ac dom part hits,sm,
    nonregular H ho ac part sm,noCoin H ho dom part hits,noCompleted H ho ac dom part sm,?_⟩
  rintro ⟨S,μ,B,D,m,t⟩
  exact noCompleted H ho ac dom part sm ⟨μ,B,D,geometric H ho m,t⟩

/-- Minimality of the ordinary hierarchy identifies the full ambient domain
even if the graph theorem uses different syntax programs. -/
theorem counterexamples_conditional (thin : ThinGraph.Expected.thinGraph.{u}) :
    Expected.counterexamples.{u} := by
  obtain ⟨P,T,q,c,hT,build⟩ := PC2D1.FND06.Constructible.construction.{u}
  obtain ⟨Q,ord,cmp,test,p,graphs⟩ := thin
  refine ⟨P,test,p,?_⟩
  intro N _ F Z w hw z hz
  have dz : setIncl F z w := fun i h => (hz i h).elim
  obtain ⟨agree,_,hier⟩ := build F Z
  obtain ⟨machine,laws⟩ := hier w hw
  have eq := (laws z dz).2.2.2.1 hz
  refine ⟨machine,eq,?_⟩
  intro vl
  rw [Core.Constructible.vEqualsL,sat_all] at vl
  obtain ⟨K,_,ne,v,a,hv,ha,I,res,g⟩ := graphs F Z w hw z dz
  let S := relativeL F Q z
  let J := sub F S
  have ZJ : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies J Core.choiceAx default :=
    K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨A,_,_,dom,_⟩ := I.2.2.2.2.2.2
  refine ⟨S,?_,v,a,hv,ha,assembleExamples ZJ I.1 ac res g dom⟩
  obtain ⟨D,l,rep,_⟩ := machine
  have ctx : Context D P := ⟨Z,hw,l,rep⟩
  have allAgree (B : Set N) [Nonempty B] (b : Core.innerModel F Core.ZF B) :
      Agreement F B P := agree B b.1 fun σ h => b.2.2 σ (hT h)
  have submodel : Core.innerModel F Core.ZF S := ⟨K.1,K.2.1,ZJ⟩
  have zs : z ∈ S := ha ▸ a.property
  intro x
  obtain ⟨i,m,h,mem⟩ := (inL_iff_level ctx _ _ z).mp (vl x)
  exact K.1 x m mem (Relative.contains ctx allAgree submodel zs h)

end PC2D1.FND06.D01_04

universe v8_closure_29ea385664ac4a1b_u0
theorem _root_.«PC2D1».«FND06».«D01_04».«counterexamples» : _root_.«PC2D1».«FND06».«D01_04».«Expected».«counterexamples».{v8_closure_29ea385664ac4a1b_u0} :=
  @_root_.«PC2D1».«FND06».«D01_04».«counterexamples_conditional».{v8_closure_29ea385664ac4a1b_u0} (@_root_.«PC2D1».«FND06».«ThinGraph».«thinGraph».{v8_closure_29ea385664ac4a1b_u0})
theorem _root_.«PC2D1».«FND06».«D01_04».«lebesgue» : _root_.«PC2D1».«FND06».«D01_04».«Expected».«lebesgue» :=
  @_root_.«PC2D1».«FND06».«D01_04».«lebesgue_conditional»
