import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTruthTransfer
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCriticalSchemes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCriticalSchemes
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalTruthTransfer
open InternalCopyTruth InternalIteration InternalCuts InternalDescentDiagram
open InternalEvaluation InternalEvaluation.Syntax Core.Absolute DescentCutLegal
open Reflection ExtenderTruth.Codes Core.Omega
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {M : Type u} {E : M → M → Prop} {o N P k φ F W f n A B : M}
  {I : Machine E o} {pr : Programs} {π s t d x y a b l : M}
private theorem down (tr : Core.transSet E A) :
    Absolute.Down E {x | E x A} := fun x y h hy => tr y hy x h

variable [Nonempty M]
abbrev Pt (E : M → M → Prop) (B : M) := {x // E x B}
def world (E : M → M → Prop) (B : M) [Nonempty (Pt E B)] : World :=
  ⟨Pt E B,inferInstance,fun x y => E x.val y.val⟩
structure MapData (E : M → M → Prop) {o : M} (I : Machine E o) (B P π : M) : Prop where
  src : Core.transSet E B
  dst : Core.transSet E P
  em : Embedding E I B P π
  el : Instances E B P π

namespace MapData
variable (m : MapData E I B P π)
include m
theorem get (hx : E x B) : ∃ y, graphValue E π x y := (m.em.1.1.1.1 x).mp hx
theorem left (h : graphValue E π x y) : E x B := (m.em.1.1.1.1 x).mpr ⟨_,h⟩
theorem right (h : graphValue E π x y) : E y P := m.em.1.2 _ _ h
theorem move {n : ℕ} {R : ∀ W : World.{u}, (Fin n → W.carrier) → Prop}
    (r : Express R) [Nonempty (Pt E B)] [Nonempty (Pt E P)]
    (u : Fin n → Pt E B) (v : Fin n → Pt E P)
    (h : ∀ i, graphValue E π (u i).val (v i).val) :
    R (world E B) u ↔ R (world E P) v := by
  obtain ⟨p,hp⟩ := r
  exact (hp (world E B) u).symm.trans ((m.el n p u v h).trans (hp (world E P) v))

theorem mem (g : graphValue E π a b) (h : graphValue E π x y) : E a x ↔ E b y := by
  let u : Pt E B := ⟨a,m.left g⟩
  let v : Pt E P := ⟨b,m.right g⟩
  let _ : Nonempty (Pt E B) := ⟨u⟩
  let _ : Nonempty (Pt E P) := ⟨v⟩
  exact m.move (member (0 : Fin 2) 1) ![u,⟨x,m.left h⟩] ![v,⟨y,m.right h⟩]
    (by intro i; fin_cases i; exact g; exact h)

theorem val {r : M} (w : graphValue E π f r) (g : graphValue E π a b)
    (h : graphValue E π x y) : graphValue E f a x ↔ graphValue E r b y := by
  let u : Pt E B := ⟨f,m.left w⟩
  let v : Pt E P := ⟨r,m.right w⟩
  let _ : Nonempty (Pt E B) := ⟨u⟩
  let _ : Nonempty (Pt E P) := ⟨v⟩
  exact (valueIff (down m.src) u ⟨a,m.left g⟩ ⟨x,m.left h⟩).symm.trans
    ((m.move (value (0 : Fin 3) 1 2) ![u,⟨a,m.left g⟩,⟨x,m.left h⟩]
    ![v,⟨b,m.right g⟩,⟨y,m.right h⟩]
    (by intro i; fin_cases i; exact w; exact g; exact h)).trans
    (valueIff (down m.dst) v ⟨b,m.right g⟩ ⟨y,m.right h⟩))

theorem omega (Z : modelsZF E) (ho : leastInductive E o) (op : E o P)
    (v : graphValue E π k l) : graphValue E π o o := by
  let _ : Nonempty (Pt E B) := ⟨⟨k,m.left v⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨l,m.right v⟩⟩
  let NatDom := fun (W : World.{u}) (z : W.carrier) => leastInductive W.rel z ∧
    ∀ i, W.rel i z → InternalIteration.Zero W.rel i ∨ ∃ j, W.rel j z ∧ Next W.rel j i
  have expr {α : Type} (i : α) : Express.{u} (fun W s => NatDom W (s i)) := by
    unfold NatDom
    repeat' first | apply InternalEvaluation.Syntax.omegaForm | apply ZeroForm | apply NextForm | apply member | apply both | apply either | apply implies | apply allQ | apply InternalEvaluation.Syntax.someQ
  have existsN : Express.{u} (fun W (_ : Fin 1 → W.carrier) => ∃ z, NatDom W z) :=
    InternalEvaluation.Syntax.someQ (expr none)
  have target : NatDom (world E P) ⟨o,op⟩ := by
    refine ⟨InternalCuts.omegaDown (down m.dst) ho op,?_⟩
    intro i hi
    rcases ((omegaOrder E Z o ho).2 i.val hi).2.2.1 with h|⟨j,hj,h⟩
    · exact .inl ((zeroAbs (down m.dst) i).mpr h)
    exact .inr ⟨⟨j,m.dst _ op _ hj⟩,hj,(nextAbs (down m.dst) _ _).mpr h⟩
  obtain ⟨u,hu⟩ := (m.move existsN ![⟨k,m.left v⟩] ![⟨l,m.right v⟩]
    (by intro i; fin_cases i; exact v)).mpr ⟨_,target⟩
  obtain ⟨z,hz⟩ := m.get u.property
  let w : Pt E P := ⟨z,m.right hz⟩
  have hw : NatDom (world E P) w := (m.move (expr (0 : Fin 1)) (fun _ => u)
    (fun _ => w) (fun _ => hz)).mp hu
  have eq {r} (h : leastInductive E r) : r = o :=
    (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) _ _ fun i =>
      ⟨h.2 o ho.1 i,ho.2 _ h.1 i⟩
  have e1 := eq (omegaUp Z (down m.src) (o := u) hu.1 hu.2)
  have e2 : z = o := eq (omegaUp Z (down m.dst) (o := w) hw.1 hw.2)
  rwa [e1,e2] at hz

theorem fixed (Z : modelsZF E) (ho : leastInductive E o) (vo : graphValue E π o o) :
    ∀ n, E n o → graphValue E π n n := by
  let _ : Nonempty (Pt E B) := ⟨⟨o,m.left vo⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨o,m.right vo⟩⟩
  have ext (x y) (h : ∀ t, E t x ↔ E t y) : x = y :=
    (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) _ _ h
  suffices ∀ n, E n o → E n o → graphValue E π n n from fun i h => this i h h
  obtain ⟨p,hp⟩ := (show Express.{u} (fun W (s : Option (Fin 2) → W.carrier) =>
    W.rel (s none) (s (some 0)) → graphValue W.rel (s (some 1)) (s none) (s none)) from
      implies (member ..) (value ..))
  apply indBy Z ho _ p ![o,π] (fun n => hp ⟨M,inferInstance,E⟩ _)
  · intro n hn h
    obtain ⟨y,v⟩ := m.get (m.src _ (m.left vo) _ h)
    have r := (m.move (ZeroForm (0 : Fin 1)) (fun _ => ⟨n,m.left v⟩) (fun _ => ⟨y,m.right v⟩)
      (fun _ => v)).mp ((zeroAbs (down m.src) _).mpr hn)
    have hy := (zeroAbs (down m.dst) ⟨y,m.right v⟩).mp r
    rwa [ext y n (fun t => iff_of_false (hy t) (hn t))] at v
  intro i j hi step ih hj
  obtain ⟨y,v⟩ := m.get (m.src _ (m.left vo) _ hj)
  have r := (m.move (NextForm (0 : Fin 2) 1) ![⟨i,m.left (ih hi)⟩,⟨j,m.left v⟩]
    ![⟨i,m.right (ih hi)⟩,⟨y,m.right v⟩] (by intro n; fin_cases n; exact ih hi; exact v)).mp
      ((nextAbs (down m.src) _ _).mpr step)
  have hy := (nextAbs (down m.dst) ⟨i,m.right (ih hi)⟩ ⟨y,m.right v⟩).mp r
  rwa [ext y j (fun t => (hy t).trans (step t).symm)] at v
end MapData
section Aux
variable {z u g c h v w i j fs : M}
private theorem coords (tr : Core.transSet E N) {x y z : M} (hz : E z N)
    (h : kuratowski E x y z) : E x N ∧ E y N := by
  obtain ⟨_,_,p,hp,hz'⟩ := h
  have pp := tr z hz p ((hz' p).mpr (.inr rfl))
  exact ⟨tr p pp x ((hp x).mpr (.inl rfl)),tr p pp y ((hp y).mpr (.inr rfl))⟩

private theorem inside (tr : Core.transSet E N) {x y f : M} (hf : E f N)
    (h : graphValue E f x y) : E x N ∧ E y N := by
  obtain ⟨z,hz,p⟩ := h
  exact coords tr (tr f hf z hz) p
theorem restrictionIn
    (frag : Fragment E (fun x => E x N) N k) (hf : E f N) (hn : E n N) :
    ∃ g, E g N ∧ isRestriction E f n g := by
  obtain ⟨tr,_,_,hk,_,sep⟩ := frag
  let X := ↥({x | E x N} : Set M)
  let _ : Nonempty X := ⟨⟨k,hk⟩⟩
  let a : X := ⟨n,hn⟩
  let b : X := ⟨f,hf⟩
  let pred := fun z : X => ∃ x, (sub E {x | E x N}) x a ∧ ∃ y, kuratowski ((sub E {x | E x N})) x y z
  have defn : D ((sub E {x | E x N})) (fun s : Unit → X => pred (s ())) := by
    unfold pred
    repeat' first | apply pairD | apply memC | apply D.and | apply D.ex
  obtain ⟨m,p,v,hp⟩ := one (P := pred) defn
  obtain ⟨d,hd⟩ := (separationSemantics ((sub E {x | E x N})) p).mp (sep m p) b v
  have eq (z : X) : E z.val d.val ↔ E z.val f ∧ pred z :=
    (hd z).trans (and_congr_right fun _ => hp z)
  refine ⟨d.val,d.property,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨h,x,hx,y,hy⟩ := (eq ⟨z,tr _ d.property _ hz⟩).mp hz
    exact ⟨h,x.val,hx,y.val,pairUp (down tr) hy⟩
  · rintro ⟨hz,x,hx,y,hy⟩
    have zn := tr _ hf _ hz
    obtain ⟨xa,ya⟩ := coords tr zn hy
    exact (eq ⟨z,zn⟩).mpr ⟨hz,⟨x,xa⟩,hx,⟨y,ya⟩,pairDown (down tr) hy⟩

theorem shortGraph (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (hn : setIncl E n o) (mem : E n N) (hf : Into E f n N) : E f N := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  let R := fun i y => E y N ∧ (E i n → graphValue E f i y)
  have d : Def₂ E R := by
    intro α i y
    exact (memC E y N).and ((memC E i n).imp (graphC E f i y))
  obtain ⟨g,hg,values⟩ := D01_09b1.Internal.selectGraph Z o R d (by
    intro i _
    by_cases h : E i n
    · obtain ⟨y,v⟩ := (hf.1.1.1 i).mp h
      exact ⟨y,hf.2 i y v,fun _ => v⟩
    · exact ⟨o,on',fun h' => (h h').elim⟩)
  have gn : E g N := cl g ⟨hg,by
    intro i y v
    obtain ⟨u,w,h,_⟩ := values i ((hg.1.1 i).mpr ⟨_,v⟩)
    rwa [graphUnique hg v w]⟩
  obtain ⟨t,ht,rest⟩ := restrictionIn frag gn mem
  have same : f = t := by
    apply (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl)))
    intro z
    rw [rest]
    constructor
    · intro hz
      obtain ⟨i,hi,y,pair⟩ := hf.1.2 z hz
      obtain ⟨u,⟨w,hw,q⟩,_,v⟩ := values i (hn i hi)
      have e : y = u := graphUnique hf.1 ⟨z,hz,pair⟩ (v hi)
      subst u
      exact ⟨(pairExists E zf i y).unique q pair ▸ hw,i,hi,y,pair⟩
    · rintro ⟨hz,i,hi,y,pair⟩
      obtain ⟨u,v,_,w⟩ := values i (hn i hi)
      have e : y = u := graphUnique hg ⟨z,hz,pair⟩ v
      subst u
      obtain ⟨t',ht',q⟩ := w hi
      exact (pairExists E zf i y).unique q pair ▸ ht'
  rwa [same]
structure Axes (E : M → M → Prop) (o z u d t : M) : Prop where
  zero : Zero E z
  one : Next E z u
  two : Next E u d
  three : Next E d t
  dz : E d o
  tz : E t o
  pred : ∀ i j n, E n o → Next E i n → Next E j n → i = j

theorem axes (Z : modelsZF E) (ho : Omega.leastInductive E o) :
    ∃ z u d t, Axes E o z u d t := by
  obtain ⟨z,hz,h⟩ := ho.1.1
  obtain ⟨u,hu,s⟩ := ho.1.2 z hz
  obtain ⟨d,hd,q⟩ := ho.1.2 u hu
  obtain ⟨t,ht,r⟩ := ho.1.2 d hd
  refine ⟨z,u,d,t,h,s,q,r,hd,ht,?_⟩
  intro i j n hn hi hj
  have ord := omegaOrder E Z o ho
  have im := (hi i).mpr (.inr rfl)
  have jm := (hj j).mpr (.inr rfl)
  rcases (hi j).mp jm with lt|eq
  · rcases (hj i).mp im with gt|eq
    · have w := ord.2 i (ord.1 _ hn _ im)
      exact (w.2.1 (w.1 j lt i gt)).elim
    · exact eq
  · exact eq.symm

theorem tupleInjective {p : M} (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (t : Tuple E p a d f x)
    (u : Tuple E p a d g x) : f = g := by
  obtain ⟨gf,c,m,nm,fc,vx⟩ := t
  obtain ⟨gg,h,n,nn,fh,wx⟩ := u
  obtain ⟨_,_,_,_,ax⟩ := axes Z ho
  have mn := ax.pred m n d hd nm nn
  subst n
  have ord := omegaOrder E Z o ho
  have step (l v) (hl : E l d) (vc : graphValue E c l v) (vh : graphValue E h l v) :
      (∀ j, Next E j l → ∃ w, graphValue E c j w ∧ graphValue E h j w) ∧
      ∃ w, graphValue E f l w ∧ graphValue E g l w := by
    obtain ⟨y,b,vy,vb,zy,sy⟩ := fc.2 l hl
    obtain ⟨z,e,vz,ve,zz,sz⟩ := fh.2 l hl
    obtain rfl := graphUnique fc.1.1 vb vc
    obtain rfl := graphUnique fh.1.1 ve vh
    have prev (j) (nj : Next E j l) :
        (∃ w, graphValue E c j w ∧ graphValue E h j w) ∧ y = z := by
      obtain ⟨r,vr,pr⟩ := sy _ nj
      obtain ⟨s,vs,ps⟩ := sz _ nj
      have eq := (pk.2.2.2.2 _ _ _ _ _ _ (fc.1.2 _ _ vr) (gf.2 _ _ vy)
        (fh.1.2 _ _ vs) (gg.2 _ _ vz) pr ps).1.mp rfl
      exact ⟨⟨r,vr,eq.1.symm ▸ vs⟩,eq.2⟩
    refine ⟨fun j nj => (prev j nj).1,y,vy,?_⟩
    rcases (ord.2 l (ord.1 _ hd _ hl)).2.2.1 with zero|⟨j,_,nj⟩
    · rwa [(zy zero).symm,zz zero]
    rwa [(prev j nj).2]
  apply graphExt Z gf.1 gg.1
  intro i y
  by_cases hi : E i d
  · let Good := fun l => ¬ E l i ∧ ∃ v, graphValue E c l v ∧ graphValue E h l v
    have dg : D E (fun s : Unit → M => Good (s ())) := by
      unfold Good
      repeat' first | apply memC | apply graphC | apply D.and | apply D.neg | apply D.ex
    have im : ¬ E m i := by
      intro mi
      rcases (nm i).mp hi with h|h
      · exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ((ord.2 _ (ord.1 _ hd _ hi)).1 _ mi _ h)
      · subst m
        exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 mi
    obtain ⟨l,hl,⟨lo,v,vc,vh⟩,least⟩ := minimal Z d Good dg
      ⟨m,(nm m).mpr (.inr rfl),im,_,vx,wx⟩
    have p := step l v hl vc vh
    have eq : i = l := by
      rcases ((ord.2 _ (ord.1 _ hd _ hi)).2.2.2.1 _ (ord.1 _ hd _ hl)) with lt|eq|lt
      · exact (lo lt).elim
      · exact eq.symm
      obtain ⟨j,_,nj⟩ := ((ord.2 _ (ord.1 _ hd _ hl)).2.2.1.resolve_left (fun z => z i lt))
      have jl := (nj j).mpr (.inr rfl)
      apply False.elim
      apply least j jl ((ord.2 _ hd).1 _ hl _ jl)
      refine ⟨?_,p.1 j nj⟩
      intro ji
      rcases (nj i).mp lt with ij|ij
      · exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ((ord.2 _ (ord.1 _ hd _ hi)).1 _ ji _ ij)
      · subst j
        exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ji
    rw [eq]
    obtain ⟨w,vw,ww⟩ := p.2
    exact ⟨fun h => graphUnique gf.1 vw h ▸ ww,fun h => graphUnique gg.1 ww h ▸ vw⟩
  exact iff_of_false (fun v => hi ((gf.1.1.1 _).mpr ⟨_,v⟩)) (fun v => hi ((gg.1.1.1 _).mpr ⟨_,v⟩))
theorem pushSequence (Z : SetTheory.models E Core.ZFC)
    (map : Into E f A B) (seq : Into E s d A) :
    ∃ t, Into E t d B ∧ Related E f s t := by
  let R := fun i y => ∃ x, graphValue E s i x ∧ graphValue E f x y
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply D.ex | apply D.and
  obtain ⟨t,gt,val⟩ := D01_09b1.Internal.selectGraph Z d R dr (by
    intro i hi
    obtain ⟨x,vx⟩ := (seq.1.1.1 _).mp hi
    obtain ⟨y,vy⟩ := (map.1.1.1 _).mp (seq.2 _ _ vx)
    exact ⟨y,x,vx,vy⟩)
  refine ⟨t,⟨gt,?_⟩,?_⟩
  · intro i y vy
    obtain ⟨z,vz,_,_,v⟩ := val _ ((gt.1.1 _).mpr ⟨_,vy⟩)
    rw [graphUnique gt vy vz]
    exact map.2 _ _ v
  · intro i x y vx vy
    obtain ⟨z,vz,b,vb,v⟩ := val _ ((seq.1.1.1 _).mpr ⟨_,vx⟩)
    rw [graphUnique seq.1 vb vx] at v
    rwa [graphUnique map.1 vy v]

theorem membershipUnique (Z : modelsZF E) {a b : M}
    (h : Membership E A a) (k : Membership E A b) : a = b := by
  have sub {l r} (u : Membership E A l) (v : Membership E A r) : setIncl E l r := by
    intro w hw
    obtain ⟨x,_,y,_,q⟩ := u.1.2.1 _ hw
    obtain ⟨z,hz,pair⟩ := (v.2 x y).mpr ((u.2 x y).mp ⟨w,hw,q⟩)
    rwa [(pairExists E Z x y).unique q pair]
  exact (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) a b
    (fun i => ⟨sub h k i,sub k h i⟩)

theorem relatedUnique (Z : modelsZF E) {v : M} (map : Into E f A B)
    (gs : Into E s d A) (gt : Into E t d B) (gv : Into E v d B)
    (r : Related E f s t) (q : Related E f s v) : t = v := by
  apply graphExt Z gt.1 gv.1
  intro i x
  by_cases hi : E i d
  · obtain ⟨y,vy⟩ := (gs.1.1.1 i).mp hi
    obtain ⟨z,vz⟩ := (map.1.1.1 y).mp (gs.2 _ _ vy)
    have tz := r _ _ _ vy vz
    have zz := q _ _ _ vy vz
    exact ⟨fun h => graphUnique gt.1 tz h ▸ zz,fun h => graphUnique gv.1 zz h ▸ tz⟩
  exact iff_of_false (fun h => hi ((gt.1.1.1 i).mpr ⟨x,h⟩)) (fun h => hi ((gv.1.1.1 i).mpr ⟨x,h⟩))

variable {p : Programs}
theorem readsExist (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    (tr : Core.transSet E P) (ma : Membership E P a) (hd : E d o)
    (gf : Into E fs d P) (func : ∀ i f, graphValue E fs i f → graphOn E f k)
    (gt : Into E t d k) : ∃ s, Into E s o P ∧ Reads E d fs t s := by
  let R := fun i y => ∃ f j, graphValue E fs i f ∧ graphValue E t i j ∧ graphValue E f j y
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply graphD | apply D.ex | apply D.and
  obtain ⟨b,gb,val⟩ := D01_09b1.Internal.selectGraph Z d R dr (by
    intro i hi
    obtain ⟨f,vf⟩ := (gf.1.1.1 _).mp hi
    obtain ⟨j,vj⟩ := (gt.1.1.1 _).mp hi
    obtain ⟨x,vx⟩ := ((func _ _ vf).1.1 j).mp (gt.2 _ _ vj)
    exact ⟨x,f,j,vf,vj,vx⟩)
  have bp : Into E b d P := by
    refine ⟨gb,?_⟩
    intro i y vy
    obtain ⟨x,vx,f,j,vf,_,h⟩ := val _ ((gb.1.1 i).mpr ⟨_,vy⟩)
    rw [graphUnique gb vy vx]
    exact (inside tr (gf.2 _ _ vf) h).2
  obtain ⟨s,gs,rs⟩ := padTuple ctx ma.1.1 ⟨d,hd⟩ b bp
  refine ⟨s,gs,?_⟩
  intro i hi
  obtain ⟨x,vx,f,j,vf,vj,h⟩ := val _ hi
  let l : Num E o := ⟨i,(omegaOrder E ctx.H o ctx.ho).1 _ hd _ hi⟩
  exact ⟨_,_,_,vf,vj,h,(restrictRead (i := l) rs hi x).mpr vx⟩

theorem readAgreement (ctx : Context I p) (ma : Membership E P a)
    (c : Num E o) (gf : Into E fs (arity I c).val P)
    (func : ∀ i f, graphValue E fs i f → graphOn E f k)
    (gt : Into E t (arity I c).val k) (gs : Into E s o P) (gw : Into E w o P)
    (rs : Reads E (arity I c).val fs t s) (rw : Reads E (arity I c).val fs t w) :
    TrueAt E p false P a P c.val s ↔ TrueAt E p false P a P c.val w := by
  apply truthCongr ctx ma.1 gs gw (c := c)
  intro i hi _ v
  have h := (ctx.Lw.next (width I c) i.val).mpr (.inl hi)
  obtain ⟨f,j,x,vf,vj,vx,sx⟩ := rs i.val h
  obtain ⟨g,l,y,vg,vl,vy,wy⟩ := rw i.val h
  rw [graphUnique gf.1 vg vf,graphUnique gt.1 vl vj] at vy
  rw [graphUnique (func _ _ vf) vy vx] at wy
  exact ⟨fun u => graphUnique gs.1 sx u ▸ wy,fun u => graphUnique gw.1 wy u ▸ sx⟩

end Aux

def Lists (E : M → M → Prop) (o B : M) :=
  ∀ n, E n o → ∀ f, Into E f n B → E f B

theorem Lists.closed (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (frag : Fragment E (fun x => E x P) P l) (cl : Closed E o P) (op : E o P) :
    Lists E o P := fun _ h _ g => shortGraph Z frag cl op
      ((omegaOrder E (fun _ w => Z _ (.inr w)) o ho).1 _ h) (frag.1 _ op _ h) g

theorem Lists.fc (h : Lists E o P) (tr : Core.transSet E P) : FinClosed E P o :=
  fun n hn _ f ha g => h n hn f ⟨g.1,fun _ _ v => tr _ ha _ (g.2 _ _ v)⟩

namespace MapData
variable (m : MapData E I B P π)
include m

theorem graphMove {r j : M} (v : graphValue E π f r) (w : graphValue E π d j)
    (g : graphOn E f d) : graphOn E r j := by
  let _ : Nonempty (Pt E B) := ⟨⟨f,m.left v⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨r,m.right v⟩⟩
  exact (graphIff (down m.dst) ⟨r,m.right v⟩ ⟨j,m.right w⟩).mp
    ((m.move (graph (0 : Fin 2) 1) ![⟨f,m.left v⟩,⟨d,m.left w⟩]
      ![⟨r,m.right v⟩,⟨j,m.right w⟩] (by intro i; fin_cases i; exact v; exact w)).mp
      ((graphIff (down m.src) _ _).mpr g))

theorem lists (Z : modelsZF E) (ho : leastInductive E o) (vo : graphValue E π o o)
    (lp : Lists E o P) : Lists E o B := by
  let _ : Nonempty (Pt E B) := ⟨⟨o,m.left vo⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨o,m.right vo⟩⟩
  have fx := m.fixed Z ho vo
  let R := fun (W : World.{u}) (v : Fin 4 → W.carrier) =>
    ∃ g, graphOn W.rel g (v 2) ∧ graphValue W.rel g (v 1) (v 3) ∧
      ∀ i y, graphValue W.rel (v 0) i y → graphValue W.rel g i y
  have expr : Express R := by
    unfold R
    repeat' first | apply graph | apply value | apply both | apply implies | apply allQ | apply InternalEvaluation.Syntax.someQ
  let Q := fun n => E n o → ∀ f, Into E f n B → E f B
  have form : Express.{u} (fun W (v : Option (Fin 2) → W.carrier) =>
      W.rel (v none) (v (some 0)) → ∀ f, Into W.rel f (v none) (v (some 1)) → W.rel f (v (some 1))) := by
    repeat' first | apply intoForm | apply member | apply implies | apply allQ
  obtain ⟨p,hp⟩ := form
  suffices ∀ n, E n o → Q n from fun n hn => this n hn hn
  apply indBy Z ho Q p ![o,B] (fun n => hp ⟨M,inferInstance,E⟩ _)
  · intro z hz zo f gf
    have eq := graphExt Z gf.1 (emptyGraph hz) fun i y =>
      ⟨fun u => (hz i ((gf.1.1.1 i).mpr ⟨_,u⟩)).elim, fun ⟨w,h,_⟩ => (hz w h).elim⟩
    rw [eq]; exact m.left (fx _ zo)
  intro n j hn nj ih hj f gf
  obtain ⟨r,gr,law⟩ := restrictGraph Z gf.1 (B := n) (fun i hi => (nj i).mpr (.inl hi))
  have rb := ih hn r ⟨gr,fun _ _ v => gf.2 _ _ ((law _ _).mp v).2⟩
  obtain ⟨x,vx⟩ := (gf.1.1.1 n).mp ((nj n).mpr (.inr rfl))
  obtain ⟨y,vy⟩ := m.get (gf.2 _ _ vx)
  obtain ⟨s,vs⟩ := m.get rb
  have gs := m.graphMove vs (fx _ hn) gr
  obtain ⟨g,gg,w,keep⟩ := appendGraph Z gs nj y
  have gp := lp j hj g ⟨gg,by
    intro i z u
    rcases (nj i).mp ((gg.1.1 _).mpr ⟨_,u⟩) with hi|rfl
    · exact (inside m.dst (m.right vs) ((keep i hi z).mp u)).2
    rw [graphUnique gg u w]; exact m.right vy⟩
  let a : Fin 4 → Pt E B := ![⟨r,rb⟩,⟨n,m.left (fx _ hn)⟩,⟨j,m.left (fx _ hj)⟩,⟨x,m.left vy⟩]
  let b : Fin 4 → Pt E P := ![⟨s,m.right vs⟩,⟨n,m.right (fx _ hn)⟩,⟨j,m.right (fx _ hj)⟩,⟨y,m.right vy⟩]
  have lift : R (world E P) b := by
    let G : Pt E P := ⟨g,gp⟩
    refine ⟨G,(graphIff (down m.dst) G (b 2)).mpr gg,(valueIff (down m.dst) G (b 1) (b 3)).mpr w,?_⟩
    intro i z v
    have h : graphValue E s i.val z.val := (valueIff (down m.dst) (b 0) i z).mp v
    exact (valueIff (down m.dst) G i z).mpr ((keep _ ((gs.1.1 _).mpr ⟨_,h⟩) _).mpr h)
  obtain ⟨h,gh,v,save⟩ := (m.move expr a b (by
    intro i; fin_cases i; exact vs; exact fx _ hn; exact fx _ hj; exact vy)).mpr lift
  have tab : graphOn E h.val j := (graphIff (down m.src) h (a 2)).mp gh
  have inc (i z) (u : graphValue E f i z) : graphValue E h.val i z := by
    rcases (nj i).mp ((gf.1.1.1 i).mpr ⟨_,u⟩) with hi|rfl
    · let i' : Pt E B := ⟨i,m.src _ (m.left (fx _ hn)) _ hi⟩
      let z' : Pt E B := ⟨z,gf.2 _ _ u⟩
      exact (valueIff (down m.src) h i' z').mp (save i' z'
        ((valueIff (down m.src) (a 0) i' z').mpr ((law i z).mpr ⟨hi,u⟩)))
    rw [graphUnique gf.1 u vx]; exact (valueIff (down m.src) h (a 1) (a 3)).mp v
  have eq : f = h.val := by
    apply graphExt Z gf.1 tab
    intro i z
    refine ⟨inc i z,fun u => ?_⟩
    obtain ⟨y,w⟩ := (gf.1.1.1 i).mp ((tab.1.1 i).mpr ⟨_,u⟩)
    rwa [graphUnique tab u (inc _ _ w)]
  rw [eq]; exact h.property
end MapData



-- The fixed-formula compiler below adapts the slot and syntax arguments of
-- MathGenome FND02 LocalEmbedding.lean, lines 2327–2496, to the membership
-- graphs used here. It only needs the transitive model's own membership data.
namespace Compile
open Core.Hull Codes.Grid FirstOrder.Language
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
abbrev rel (E : M → M → Prop) (B : M) (x y : Pt E B) := E x.val y.val
variable {e g l h j : M} {D : Machine E o} {prog : Programs} {α : Type}
local notation "NumV" => Codes.Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nodeC" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
variable (T : Core.Truth.Context D prog) {len m i₁ i₂ : Codes.Num E o}
omit [Nonempty M] in
lemma varTerm {β : Type} (t : L.Term β) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f => nomatch f

include T in
theorem appVal (q : appended E h j x g) (k y : M) :
    graphValue E g k y ↔ graphValue E h k y ∨ k = j ∧ y = x := by
  constructor
  · rintro ⟨z,hz,p⟩
    exact ((q z).mp hz).imp (fun w => ⟨z,w,p⟩) (ChangeBase.pairUnique p)
  rintro (⟨z,hz,p⟩|⟨rfl,rfl⟩)
  · exact ⟨z,(q z).mpr (.inl hz),p⟩
  obtain ⟨z,p⟩ := (pairExists E T.H k y).exists
  exact ⟨z,(q z).mpr (.inr p),p⟩

section
variable {x y n : Codes.Num E o}
include T
lemma readUnique {n x : Codes.Num E o} (hs : graphOn E s o) (hh : graphOn E h n.val)
    {a b : M} (ha : readVar D s h x a) (hb : readVar D s h x b) : a = b := by
  obtain ⟨i,⟨rfl,hi⟩|⟨rfl,hi⟩⟩ := ha <;>
    obtain ⟨j,⟨eq,hj⟩|⟨eq,hj⟩⟩ := hb
  all_goals
    have left := congrArg D.ops.left eq
    have right := congrArg D.ops.right eq
    simp only [T.Lw.fst,T.Lw.snd] at left right
  · subst j
    exact (hs.1.2 _ i.property).unique hi hj
  · exact ((base T).nz _ left).elim
  · exact ((base T).nz _ left.symm).elim
  · have e := (base T).inj left
    subst j
    exact graphUnique hh hi hj

lemma checkRead {f y : M} (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (rx : readVar D s h x f) :
    readVar D s h x y ↔ y = f :=
  ⟨fun t => readUnique T hs.1 hh.1 t rx,fun t => t.symm ▸ rx⟩
omit T
def Slot (D : Machine E o) (n x : Num E o) :=
  (∃ i, D.ops.pair D.ops.zero i = x) ∨
  (∃ i : Num E o, E i.val n.val ∧ D.ops.pair (D.ops.succ i) D.ops.zero = x)

include T

lemma slotStats (u : Slot D n x) :
    D.ops.variableStep .malformed Z Z x = Z ∧
    ¬ E n.val (D.ops.variableStep .levels Z Z x).val := by
  rcases u with ⟨i,rfl⟩|⟨i,h,rfl⟩
  · simp [Ops.variableStep,T.Lw.fst,(T.Lw.select Z Z _ _).1 rfl,T.Lw.empty _]
  · simp only [Ops.variableStep,T.Lw.fst,T.Lw.snd,
      (T.Lw.select (S i) Z Z Z).2 ((base T).nz i),(T.Lw.select Z Z _ _).1 rfl,true_and]
    exact fun p => ((base T).ltS _ _).mp p |>.elim ((base T).asymm h)
      (fun e => noLoop T.H _ (e ▸ h : E i.val i.val))

lemma underMax (a b : NumV) (ha : ¬ E n.val a.val) (hb : ¬ E n.val b.val) :
    ¬ E n.val (D.ops.max a b).val := by
  by_cases h : E a.val b.val
  · rwa [(T.Lw.maximum a b).1 h]
  rwa [(T.Lw.maximum a b).2 h]

lemma atomOK (a : Slot D n x) (b : Slot D n y) :
    D.accepts false n (nodeC 0 x y) ∧ D.accepts false n (nodeC 1 x y) := by
  obtain ⟨i,j⟩ := slotStats T a
  obtain ⟨k,r⟩ := slotStats T b
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ j r
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [i,k,z,m]

lemma impOK (a : D.accepts false n x) (b : D.accepts false n y) :
    D.accepts false n (nodeC 3 x y) := by
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ a.2.1 b.2.1
  have h := a.2.2.resolve_left (by decide)
  have j := b.2.2.resolve_left (by decide)
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,b.1,h,j,z,m]

lemma allOK (a : D.accepts false (S n) x) :
    D.accepts false n (nodeC 4 x Z) := by
  have h := a.2.2.resolve_left (by decide)
  have m : ¬ E n.val (D.ops.pred (D.compute .levels Z Z x)).val := by
    have k := a.2.1
    generalize D.compute .levels Z Z x = d at k ⊢
    rcases (base T).casesN d with rfl|⟨j,rfl⟩
    · rw [show D.ops.pred (base T).z = Z from T.Lw.predZero]
      exact T.Lw.empty _
    rw [show D.ops.pred ((base T).s j) = j from T.Lw.predSucc j]
    exact mt ((base T).sLt n j).mpr k
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,h,m]

lemma botOK (n : NumV) : D.accepts false n Z := by
  have z (t) : D.compute t Z Z Z = Z := by
    rw [T.Lw.recursion,Ops.step,(T.Lw.select Z Z _ _).1 rfl]
  simp [Machine.accepts,z,T.Lw.empty _]



lemma oldSlot (a : Slot D n x) : Slot D (S n) x := by
  rcases a with h|⟨i,hi,q⟩
  · exact .inl h
  exact .inr ⟨i,((base T).ltS _ _).mpr (.inl hi),q⟩

lemma oldRead {v : M} (p : appended E h n.val a g) (r : readVar D s h x v) :
    readVar D s g x v := by
  obtain ⟨j,q|⟨q,hj⟩⟩ := r
  · exact ⟨j,.inl q⟩
  exact ⟨j,.inr ⟨q,(appVal T p _ _).mpr (.inl hj)⟩⟩

lemma impLaw (hl : Graph D false B e B l) (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (a : D.accepts false n x) (b : D.accepts false n y) :
    Holds E l (nodeC 3 x y).val s h ↔ (Holds E l x.val s h → Holds E l y.val s h) := by
  rw [holdsStep T hl (impOK T a b) hs hh,nodeBranch T]
  simp [Branch,T.Lw.inject.eq_iff]

local notation "U" => Pt E B

/- Compile fixed formulas with arbitrary internal free and bound slot numbers. -/
lemma compile (hl : Graph D false B e B l) (eb : InternalDescentDiagram.Membership E B e)
    {j : ℕ} (p : L.BoundedFormula α j) (f : α ⊕ Fin j → NumV) (hf : ∀ i, Slot D n (f i)) :
    letI := Core.interpret (rel E B)
    ∃ z : NumV, D.accepts false n z ∧
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ (v : α → U) (b : Fin j → U),
      (∀ i, readVar D s h (f i) (Sum.elim v b i).val) →
      (Holds E l z.val s h ↔ p.Realize v b) := by
  let _ := Core.interpret (rel E B)
  induction p generalizing n with
  | falsum => exact ⟨Z,botOK T n,fun s h _ _ _ _ _ => iff_of_false (botFalse T hl s h) id⟩
  | equal a b =>
    obtain ⟨i,rfl⟩ := varTerm a
    obtain ⟨j,rfl⟩ := varTerm b
    have ok := (atomOK T (hf i) (hf j)).1
    refine ⟨_,ok,fun s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    simp [Branch,T.Lw.inject.eq_iff,read,Subtype.val_inj]
    rfl
  | rel a ts =>
    let i := Fin.cast a.down.symm 0
    let j := Fin.cast a.down.symm 1
    obtain ⟨k,hk⟩ := varTerm (ts i)
    obtain ⟨m,hm⟩ := varTerm (ts j)
    have ok := (atomOK T (hf k) (hf m)).2
    refine ⟨_,ok,fun s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    change _ ↔ rel E B ((ts i).realize (Sum.elim v b)) ((ts j).realize (Sum.elim v b))
    rw [hk,hm]
    simpa [Branch,T.Lw.inject.eq_iff,read] using (eb.2 _ _).trans
      (and_iff_right (Sum.elim v b k).property |>.trans (and_iff_right (Sum.elim v b m).property))
  | imp p q ip iq =>
    obtain ⟨x,hx,rx⟩ := ip f hf
    obtain ⟨y,hy,ry⟩ := iq f hf
    refine ⟨_,impOK T hx hy,fun s h hs hh v b r => ?_⟩
    exact (impLaw T hl hs hh hx hy).trans (imp_congr (rx s h hs hh v b r) (ry s h hs hh v b r))
  | @all j p ih =>
    let f' := Sum.elim (f ∘ Sum.inl) (Fin.snoc (f ∘ Sum.inr) (D.ops.pair (S n) Z))
    have ok : ∀ i, Slot D (S n) (f' i) := by
      rintro (i|i)
      · exact oldSlot T (hf (.inl i))
      cases i using Fin.lastCases with
      | last => simp only [f',Sum.elim_inr,Fin.snoc_last]; exact .inr ⟨n,(base T).self n,rfl⟩
      | cast i => simpa [f'] using oldSlot T (hf (.inr i))
    obtain ⟨x,hx,rx⟩ := ih f' ok
    refine ⟨_,allOK T hx,fun s h hs hh v b r => ?_⟩
    rw [nodeAll T hl (allOK T hx) hs hh,BoundedFormula.realize_all]
    have step (y : U) (g) (q : appended E h n.val y.val g) :
        Holds E l x.val s g ↔ p.Realize v (Fin.snoc b y) := by
      apply rx s g hs (appendSeq T hh y.property q)
      rintro (i|i)
      · exact oldRead T q (r (.inl i))
      cases i using Fin.lastCases with
      | last =>
        simp only [f',Sum.elim_inr,Fin.snoc_last]
        exact ⟨n,.inr ⟨rfl,lastRead T q⟩⟩
      | cast i => simpa [f'] using oldRead T q (r (.inr i))
    constructor
    · intro a y
      obtain ⟨g,q,w⟩ := a y.val y.property
      exact (step y g q).mp w
    · intro a y hy
      obtain ⟨g,⟨q,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2 h hh).2.2 y hy _ (T.Lw.next n)
      exact ⟨g,q,(step ⟨y,hy⟩ g q).mpr (a _)⟩

variable (hl : Graph D false B e B l) (eb : InternalDescentDiagram.Membership E B e)
include hl eb
lemma template (p : Form α) (f : α → NumV) (hf : ∀ i, Slot D n (f i)) :
    ∃ z : NumV, D.accepts false n z ∧
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ v : α → U, (∀ i, readVar D s h (f i) (v i).val) →
      (Holds E l z.val s h ↔ truth (rel E B) p v) := by
  obtain ⟨z,hz,q⟩ := compile T hl eb p (Sum.elim f Fin.elim0)
    (Sum.rec hf (fun i => i.elim0))
  refine ⟨z,hz,fun s h hs hh v r => q s h hs hh v Fin.elim0 ?_⟩
  rintro (i|i)
  · exact r i
  exact i.elim0

variable {v : M}
omit eb in
lemma forallLaw (hx : D.accepts false (S n) x) (hv : finiteSeq E B o v)
    (hg : finiteSeq E B n.val g) :
    Holds E l (nodeC 4 x Z).val v g ↔ ∀ y, E y B → ∀ a, appended E g n.val y a →
      Holds E l x.val v a := by
  rw [nodeAll T hl (allOK T hx) hv hg]
  constructor
  · intro f y hy a pa
    obtain ⟨b,pb,hb⟩ := f y hy
    rwa [show a = b from extSet T.H fun z => (pa z).trans (pb z).symm]
  intro f y hy
  obtain ⟨b,⟨pb,_⟩,_⟩ :=
    (((finiteSequences E T.H o T.ho B).2 _ n.property).2 g hg).2.2 y hy _ (T.Lw.next n)
  exact ⟨b,pb,f y hy b pb⟩

end
end Compile
open Core.Hull Compile Codes.Grid
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
local notation "NN" => Num E o
local notation "zz" => I.ops.zero
local notation "ss" => I.ops.succ
local notation "nd" a:max x:max y:max => I.ops.mkNode (I.ops.num a) x y
variable {R S g h z u v r w : M}
section
variable (Z : SetTheory.models E Core.ZFC) (C : Context I pr)
include Z
theorem put (hs : Into E s o B) (i : NN) (hx : E x B) :
    ∃ t, Into E t o B ∧ graphValue E t i.val x ∧
      ∀ j, j ≠ i.val → ∀ y, graphValue E t j y ↔ graphValue E s j y := by
  let P := fun j y => (j = i.val → y = x) ∧ (¬ j = i.val → graphValue E s j y)
  have eq {α : Type} (j : α) (z : M) : D E (fun a => a j = z) :=
    (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl j else .inr z)
  have dp : Def₂ E P := fun j y =>
    ((eq j i.val).imp (eq y x)).and ((eq j i.val).neg.imp (graphC E s j y))
  obtain ⟨t,gt,q⟩ := D01_09b1.Internal.selectGraph Z o P dp (by
    intro j hj
    by_cases e : j = i.val
    · exact ⟨x,fun _ => rfl,fun h => (h e).elim⟩
    obtain ⟨y,vy⟩ := (hs.1.1.1 _).mp hj
    exact ⟨y,fun h => (e h).elim,fun _ => vy⟩)
  have read (j y) (v : graphValue E t j y) : P j y := by
    obtain ⟨b,w,p⟩ := q _ ((gt.1.1 j).mpr ⟨_,v⟩)
    rwa [graphUnique gt v w]
  refine ⟨t,⟨gt,?_⟩,?_,?_⟩
  · intro j y v
    by_cases e : j = i.val
    · rwa [(read _ _ v).1 e]
    exact hs.2 _ _ ((read _ _ v).2 e)
  · obtain ⟨y,w,p⟩ := q _ i.property
    rwa [← p.1 rfl]
  intro j e y
  refine ⟨fun v => (read _ _ v).2 e,fun v => ?_⟩
  obtain ⟨b,w,p⟩ := q _ ((hs.1.1.1 j).mpr ⟨_,v⟩)
  rwa [graphUnique hs.1 v (p.2 e)]

omit Z
include C
theorem widthLaw (hr : Graph I false B a B R) {c : NN}
    (gs : Into E s o B) (gt : Into E t o B) (ag : Agree I c s t) (g : M) :
    Holds E R c.val s g ↔ Holds E R c.val t g :=
  compareAt C (F := fun _ => True) (G := fun _ => True) hr hr gs gt ag
    (fun _ _ => ⟨trivial,trivial⟩) _

theorem memValid (i : NN) :
    I.accepts false (ss zz) (nd 1 (I.ops.pair (ss zz) zz) (I.ops.pair zz i)) :=
  (atomOK C (.inr ⟨zz,(base C).self _,rfl⟩) (.inl ⟨i,rfl⟩)).2

theorem memLaw (hr : Graph I false B a B R) (ma : Membership E B a)
    (hs : Into E s o B) (hg : Into E g (ss zz).val B) {i : NN}
    (vx : graphValue E s i.val x) (vy : graphValue E g I.ops.zero.val y) :
    Holds E R (nd 1 (I.ops.pair (ss zz) zz) (I.ops.pair zz i)).val s g ↔ E y x := by
  rw [holdsStep C hr (memValid C i) hs hg,nodeBranch C]
  simp [Branch,C.Lw.inject.eq_iff]
  have p : readVar I s g (I.ops.pair (ss zz) zz) y := ⟨zz,.inr ⟨rfl,vy⟩⟩
  have q : readVar I s g (I.ops.pair zz i) x := ⟨i,.inl ⟨rfl,vx⟩⟩
  simp only [checkRead C hs hg p,checkRead C hs hg q,exists_eq_left,ma.2,
    hs.2 _ _ vx,hg.2 _ _ vy,true_and]

theorem transferOne (m : MapData E I B P π)
    (ma : Membership E B a) (mb : Membership E P b)
    (hr : Graph I false B a B R) (ht : Graph I false P b P S)
    (hs : Into E s o B) (hv : Into E v o P) (rel : Related E π s v)
    (c : NN) (hc : I.accepts false zz c) :
    Holds E R c.val s I.ops.zero.val ↔ Holds E S c.val v I.ops.zero.val := by
  obtain ⟨map,u,w,r,t,mu,mw,gr,gt,move⟩ := m.em
  obtain rfl := membershipUnique C.H ma mu
  obtain rfl := membershipUnique C.H mb mw
  obtain rfl := (graphExists C false B a B).unique hr gr
  obtain rfl := (graphExists C false P b P).unique ht gt
  obtain ⟨v',hv',q,law⟩ := move s hs
  obtain rfl := relatedUnique C.H map hs hv hv' rel q
  exact law c hc

def Body (I : Machine E o) (R s : M) (c : NN) (x : M) :=
  ∀ g, appended E I.ops.zero.val I.ops.zero.val x g → Holds E R c.val s g

theorem bodyCongr (hr : Graph I false B a B R) {c : NN}
    (gs : Into E s o B) (gt : Into E t o B) (ag : Agree I c s t) (x : M) :
    Body I R s c x ↔ Body I R t c x :=
  forall_congr' fun g => imp_congr_right fun _ => widthLaw C hr gs gt ag g

theorem appExists (hx : E x B) :
    ∃ g, appended E I.ops.zero.val I.ops.zero.val x g := by
  obtain ⟨g,⟨p,_⟩,_⟩ := (((finiteSequences E C.H o C.ho B).2 _ I.ops.zero.property).2 _
    (Core.Truth.emptySeq C B)).2.2 x hx _ (C.Lw.next zz)
  exact ⟨g,p⟩

include Z
theorem separate (tr : Core.transSet E B) (ma : Membership E B a) (hr : Graph I false B a B R)
    (sch : InternalCriticalSchemes.SchemesAt E I pr B k) (hk : E k B)
    (hs : Into E s o B) {c : NN} (hc : I.accepts false (ss zz) c) :
    ∃ X, E X B ∧ ∀ z, E z X ↔ E z k ∧ Body I R s c z := by
  let i := width I c
  obtain ⟨X,hX,law⟩ := (sch a ma _ (wrapValid C i hc).2 s hs i i).1 rfl
  refine ⟨X,hX,fun z => (law z).trans (and_congr_right fun hz => ?_)⟩
  have zb := tr k hk z hz
  constructor
  · rintro ⟨v,hv,p,_,keep,h⟩
    rw [trueSpec C ma.1 hr] at h
    intro g pg
    have ag : Agree I c v s := fun j hj _ y => keep _ j.property
      (fun e => by have eq : j = width I c := Subtype.ext e; rw [eq] at hj; exact (base C).asymm hj hj)
      (fun e => by have eq : j = width I c := Subtype.ext e; rw [eq] at hj; exact (base C).asymm hj hj) y
    exact (widthLaw C hr hv hs ag g).mp ((wrapTruth C hr hc hv (Core.Truth.emptySeq C B) p pg).mp h)
  intro h
  obtain ⟨v,hv,p,keep⟩ := put Z hs i zb
  refine ⟨v,hv,p,p,fun j _ ne _ => keep j ne,?_⟩
  rw [trueSpec C ma.1 hr]
  obtain ⟨g,pg⟩ := appExists C zb
  apply (wrapTruth C hr hc hv (Core.Truth.emptySeq C B) p pg).mpr
  refine (widthLaw C hr hv hs (c := c) ?_ g).mpr (h g pg)
  intro j hj _ y
  apply keep
  intro e
  have eq : j = width I c := Subtype.ext e
  rw [eq] at hj
  exact (base C).asymm hj hj
end

section
variable (C : Context I pr) {c e : Codes.Num E o} {X Y : M}
include C
theorem bodyAt (pg : appended E I.ops.zero.val I.ops.zero.val z g) :
    Body I R s c z ↔ Holds E R c.val s g := by
  refine ⟨fun h => h g pg,fun h u pu => ?_⟩
  have eq : u = g := (extensionalitySemantics E).mp (C.H _ (by simp [Core.ZF])) _ _
    (fun i => (pu i).trans (pg i).symm)
  rwa [eq]

theorem rule (ma : Membership E B a) (hr : Graph I false B a B R)
    (hs : Into E s o B) {i : NN} (vk : graphValue E s i.val k)
    (hc : I.accepts false (ss zz) c) (he : I.accepts false (ss zz) e) :
    Holds E R (nd 4 (nd 3 (nd 1 (I.ops.pair (ss zz) zz) (I.ops.pair zz i)) (nd 3 c e)) zz).val
      s I.ops.zero.val ↔ ∀ z, E z B → E z k → Body I R s c z → Body I R s e z := by
  erw [forallLaw C hr (n := zz) (impOK C (memValid C i) (impOK C hc he)) hs (Core.Truth.emptySeq C B)]
  refine forall_congr' fun z => imp_congr_right fun hz => ?_
  have eq (g) (pg : appended E I.ops.zero.val I.ops.zero.val z g) := by
    have hg := appendSeq C (n := zz) (Core.Truth.emptySeq C B) hz pg
    exact (impLaw C hr hs hg (memValid C i) (impOK C hc he)).trans
      (imp_congr (memLaw C hr ma hs hg vk (lastRead C (n := zz) pg))
        ((impLaw C hr hs hg hc he).trans (imp_congr
          (bodyAt C (R := R) (s := s) (c := c) pg).symm
          (bodyAt C (R := R) (s := s) (c := e) pg).symm)))
  obtain ⟨g,pg⟩ := appExists C hz
  exact ⟨fun h => (eq g pg).mp (h g pg),fun h u p => (eq u p).mpr h⟩

theorem memBody (ma : Membership E B a) (hr : Graph I false B a B R)
    (hs : Into E s o B) {i : NN} (vx : graphValue E s i.val X) (hz : E z B) :
    Body I R s (nd 1 (I.ops.pair (ss zz) zz) (I.ops.pair zz i)) z ↔ E z X := by
  obtain ⟨g,pg⟩ := appExists C hz
  exact (bodyAt C pg).trans (memLaw C hr ma hs
    (appendSeq C (n := zz) (Core.Truth.emptySeq C B) hz pg) vx (lastRead C (n := zz) pg))

theorem moveRule (m : MapData E I B P π)
    (ma : Membership E B a) (mb : Membership E P b)
    (hr : Graph I false B a B R) (ht : Graph I false P b P S)
    (hs : Into E s o B) (hv : Into E v o P) (rel : Related E π s v)
    {i : NN} (vk : graphValue E s i.val k) (vl : graphValue E v i.val l)
    (hc : I.accepts false (ss zz) c) (he : I.accepts false (ss zz) e) :
    (∀ z, E z B → E z k → Body I R s c z → Body I R s e z) ↔
    ∀ z, E z P → E z l → Body I S v c z → Body I S v e z :=
  (rule C ma hr hs vk hc he).symm.trans
    ((transferOne C m ma mb hr ht hs hv rel _
      (allOK C (impOK C (memValid C i) (impOK C hc he)))).trans
      (rule C mb ht hv vl hc he))

theorem belowWidth {c : NN} (i : NN) (h : ¬ E i.val (width I c).val)
    (keep : ∀ j, j ≠ i.val → ∀ x, graphValue E t j x ↔ graphValue E s j x) :
    Agree I c s t := by
  intro j hj _ x
  exact (keep _ (fun e => h (e ▸ hj)) _).symm

theorem agreePush (m : MapData E I B P π) (gs : Into E s o B)
    (gu : Into E u o P) (gv : Into E v o P)
    (su : Related E π s u) (tv : Related E π t v) (ag : Agree I c s t) :
    Agree I c u v := by
  intro i hi occ y
  obtain ⟨x,vx⟩ := (gs.1.1.1 _).mp i.property
  obtain ⟨w,vw⟩ := m.get (gs.2 _ _ vx)
  have p := su _ _ _ vx vw
  have q := tv _ _ _ ((ag i hi occ _).mp vx) vw
  exact ⟨fun h => graphUnique gu.1 p h ▸ q,fun h => graphUnique gv.1 q h ▸ p⟩

theorem imageBody (Z : SetTheory.models E Core.ZFC) (m : MapData E I B P π)
    (ma : Membership E B a) (mb : Membership E P b)
    (hr : Graph I false B a B R) (ht : Graph I false P b P S)
    (sch : InternalCriticalSchemes.SchemesAt E I pr B k) (vk : graphValue E π k l)
    (gs : Into E s o B) (gu : Into E u o P) (su : Related E π s u)
    (hc : I.accepts false (ss zz) c) :
    ∃ X Y, graphValue E π X Y ∧ setIncl E X k ∧ setIncl E Y l ∧
      ∀ z, E z l → (E z Y ↔ Body I S u c z) := by
  let i := width I c
  let j := ss i
  obtain ⟨r,gr,kr,ag⟩ := freshValue C gs (m.left vk) c
  obtain ⟨X,hX,law⟩ := separate Z C m.src ma hr sch (m.left vk) gr hc
  obtain ⟨Y,vy⟩ := m.get hX
  have sub : setIncl E X k := fun z hz => ((law z).mp hz).1
  let _ : Nonempty (Pt E B) := ⟨⟨X,hX⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨Y,m.right vy⟩⟩
  have sub' : setIncl E Y l := (inclIff (down m.dst) ⟨Y,m.right vy⟩ ⟨l,m.right vk⟩).mp
    ((m.move (setInclForm (0 : Fin 2) 1) ![⟨X,hX⟩,⟨k,m.left vk⟩]
      ![⟨Y,m.right vy⟩,⟨l,m.right vk⟩] (by intro n; fin_cases n; exact vy; exact vk)).mp
      ((inclIff (down m.src) _ _).mpr sub))
  obtain ⟨t,gt,xt,keep⟩ := put Z gr j hX
  have ij : E i.val j.val := (base C).self i
  have kt : graphValue E t i.val k := (keep _ (by
    intro e; have eq : i = j := Subtype.ext e
    exact (base C).asymm ij (congrArg₂ E (congrArg Subtype.val eq) (congrArg Subtype.val eq.symm) ▸ ij)) _).mpr kr
  have ag' := belowWidth C (c := c) j ((base C).asymm ij) keep
  have st : Agree I c s t := fun i h oc y => (ag i h oc y).trans (ag' i h oc y)
  obtain ⟨v,gv,tv⟩ := pushSequence Z m.em.1 gt
  have uv := agreePush C m gs gu gv su tv st
  have lv := tv _ _ _ kt vk
  have yv := tv _ _ _ xt vy
  have eq (z) (zb : E z B) (zk : E z k) :=
    (memBody C ma hr gt xt zb).trans (((law z).trans (and_iff_right zk)).trans
      (bodyCongr C hr gr gt ag' z))
  have forward := (moveRule C m ma mb hr ht gt gv tv kt lv (memValid C j) hc).mp
    (fun z zb zk => (eq z zb zk).mp)
  have reverse := (moveRule C m ma mb hr ht gt gv tv kt lv hc (memValid C j)).mp
    (fun z zb zk => (eq z zb zk).mpr)
  refine ⟨X,Y,vy,sub,sub',fun z zl => ?_⟩
  have zp := m.dst _ (m.right vk) _ zl
  exact (memBody C mb ht gv yv zp).symm.trans
    ((Iff.intro (forward z zp zl) (reverse z zp zl)).trans (bodyCongr C ht gu gv uv z).symm)
end


section
variable (C : Context I pr)
theorem depthInduction (ctx : Context I pr) (Good : M → Prop)
    (defn : D E (fun s : Unit → M => Good (s ())))
    (step : ∀ c : Num E o, (∀ x : Num E o, E (depth I x).val (depth I c).val → Good x.val) →
      Good c.val) (c : Num E o) : Good c.val := by
  let test := fun x y => Core.satisfies E (pr (.test .depth))
    ![o,I.ops.zero.val,I.ops.zero.val,x,y]
  have td {α : Type} (x y : α) : D E (fun s => test (s x) (s y)) := by
    refine ⟨Fin 5,inferInstance,pr (.test .depth),
      ![.inr o,.inr I.ops.zero.val,.inr I.ops.zero.val,.inl x,.inl y],?_⟩
    intro s
    unfold test
    apply iff_of_eq
    congr 1
    funext j
    fin_cases j <;> rfl
  have law (x : Num E o) (y : M) : test x.val y ↔ y = (depth I x).val :=
    ctx.R _ I.ops.zero I.ops.zero x y
  let Bad := fun y => ∃ x, E x o ∧ test x y ∧ ¬ Good x
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad
    exact ((memC E none o).and ((td none (some ())).and
      (defn.sub (fun _ => .inl none)).neg)).ex
  by_contra no
  obtain ⟨d,_,⟨x,hx,h,fail⟩,least⟩ := minimal ctx.H o Bad db
    ⟨_,(depth I c).property,_,c.property,(law c _).mpr rfl,no⟩
  obtain rfl := (law ⟨x,hx⟩ d).mp h
  apply fail
  apply step ⟨x,hx⟩
  intro y hy
  exact Classical.byContradiction fun bad =>
    least _ hy (depth I y).property ⟨_,y.property,(law y _).mpr rfl,bad⟩

theorem codeInduction (ctx : Context I pr) (Good : M → Prop)
    (defn : D E (fun s : Unit → M => Good (s ())))
    (baseCase : ∀ c : Num E o,
      (∀ x y, I.ops.mkNode (I.ops.num 3) x y ≠ c) →
      (∀ x y, I.ops.mkNode (I.ops.num 4) x y ≠ c) → Good c.val)
    (imp : ∀ x y, Good x.val → Good y.val → Good (I.ops.mkNode (I.ops.num 3) x y).val)
    (all : ∀ x y, Good x.val → Good (I.ops.mkNode (I.ops.num 4) x y).val) :
    ∀ c : Num E o, Good c.val := by
  apply depthInduction ctx Good defn
  intro c ih
  by_cases h : ∃ x y, I.ops.mkNode (I.ops.num 3) x y = c
  · obtain ⟨x,y,rfl⟩ := h
    rw [(node3 ctx x y).1] at ih
    have both (i j : Num E o) :
        E i.val (I.ops.succ (I.ops.max i j)).val ∧ E j.val (I.ops.succ (I.ops.max i j)).val := by
      by_cases lt : E i.val j.val
      · rw [(ctx.Lw.maximum i j).1 lt]
        exact ⟨(ctx.Lw.next _ _).mpr (.inl lt),(base ctx).self _⟩
      rw [(ctx.Lw.maximum i j).2 lt]
      exact ⟨(base ctx).self _,((base ctx).ltS _ _).mpr (leCases ctx lt)⟩
    have t := both (depth I x) (depth I y)
    exact imp x y (ih x t.1) (ih y t.2)
  by_cases j : ∃ x y, I.ops.mkNode (I.ops.num 4) x y = c
  · obtain ⟨x,y,rfl⟩ := j
    rw [(node4 ctx x y).1] at ih
    exact all x y (ih x ((base ctx).self _))
  exact baseCase c (fun x y e => h ⟨x,y,e⟩) (fun x y e => j ⟨x,y,e⟩)

/-- The target keeps the tuple code and the assignment in its first two
slots. Subsequent bound variables are shifted by two positions. -/
def Shift (E : M → M → Prop) (P o one n m s h g : M) :=
  Into E s o P ∧ Into E h n P ∧ Into E g m P ∧ graphValue E g one s ∧
  ∀ i j k x, Next E i j → Next E j k → graphValue E h i x → graphValue E g k x

def Translates (I : Machine E o) (P S u : M) (c : NN) :=
  ∀ n : NN, ∃ q : NN, I.accepts false (I.ops.succ (I.ops.succ n)) q ∧
    ∀ s h g, Shift E P o (I.ops.succ I.ops.zero).val n.val (I.ops.succ (I.ops.succ n)).val s h g →
      (Holds E S c.val s h ↔ Holds E S q.val u g)

def Valid (E : M → M → Prop) (pr : Programs) (o z m q : M) :=
  Core.satisfies E (acceptForm pr false (0 : Fin 4) 1 2 3) ![o,z,m,q]

def Raw (E : M → M → Prop) (pr : Programs) (P S u o z one c : M) :=
  ∀ n j m, E n o → E j o → E m o → Next E n j → Next E j m →
  ∃ q, E q o ∧ Valid E pr o z m q ∧
    ∀ s h g, Shift E P o one n m s h g → (Holds E S c s h ↔ Holds E S q u g)

attribute [local instance] World.ne
theorem rawD (pr : Programs) (P S u o z one : M) :
    D E (fun s : Unit → M => Raw E pr P S u o z one (s ())) := by
  have expr : Express.{u} (fun W (a : Fin 7 → W.carrier) =>
      Raw W.rel pr (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)) := by
    have val {α : Type} (o z m q : α) :
        Express.{u} (fun W v => Valid W.rel pr (v o) (v z) (v m) (v q)) := by
      refine ⟨FirstOrder.Language.Formula.relabel ![o,z,m,q]
        (acceptForm pr false (0 : Fin 4) 1 2 3),fun W v => ?_⟩
      let _ := Core.interpret W.rel
      unfold Valid Core.satisfies
      rw [FirstOrder.Language.Formula.realize_relabel]
      apply iff_of_eq
      congr 1
      funext i; fin_cases i <;> rfl
    have hold {α : Type} (l c s h : α) :
        Express.{u} (fun W v => Holds W.rel (v l) (v c) (v s) (v h)) :=
      ⟨holds l c s h,fun _ v => satHolds v l c s h⟩
    unfold Raw Shift
    repeat' first | apply val | apply hold | apply NextForm | apply intoForm | apply value
                  | apply member | apply both | apply InternalEvaluation.Syntax.equiv | apply implies
                  | apply allQ | apply InternalEvaluation.Syntax.someQ
  obtain ⟨p,hp⟩ := expr
  exact ⟨Fin 7,inferInstance,p,![.inr P,.inr S,.inr u,.inr o,.inr z,.inr one,.inl ()],
    fun _ => hp ⟨M,inferInstance,E⟩ _⟩

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
include C
theorem rawLaw (c : NN) :
    Raw E pr P S u o I.ops.zero.val (ss zz).val c.val ↔ Translates I P S u c := by
  have valid (m q : NN) : Valid E pr o I.ops.zero.val m.val q.val ↔ I.accepts false m q :=
    accepts_clause C.R false ![o,I.ops.zero.val,m.val,q.val] 0 1 2 3 m q rfl rfl rfl rfl
  constructor
  · intro h n
    obtain ⟨q,hq,v,l⟩ := h _ _ _ n.property (ss n).property (ss (ss n)).property
      (C.Lw.next n) (C.Lw.next (ss n))
    exact ⟨⟨q,hq⟩,(valid _ ⟨q,hq⟩).mp v,l⟩
  intro h n j m hn _ _ nj jm
  let i : NN := ⟨n,hn⟩
  rw [nextEq C.H nj (C.Lw.next i)] at jm
  rw [nextEq C.H jm (C.Lw.next (ss i))]
  obtain ⟨q,v,l⟩ := h i
  exact ⟨_,q.property,(valid _ _).mpr v,l⟩

theorem shiftAppend {n : NN}
    (a : Shift E P o (ss zz).val n.val (ss (ss n)).val s h g)
    (xp : E x P) (ph : appended E h n.val x r) (pg : appended E g (ss (ss n)).val x w) :
    Shift E P o (ss zz).val (ss n).val (ss (ss (ss n))).val s r w := by
  refine ⟨a.1,appendSeq C a.2.1 xp ph,appendSeq C a.2.2.1 xp pg,
    (appVal C pg _ _).mpr (.inl a.2.2.2.1),?_⟩
  intro i j k y ij jk hy
  apply (appVal C pg _ _).mpr
  rcases (appVal C ph _ _).mp hy with v|⟨rfl,rfl⟩
  · exact .inl (a.2.2.2.2 _ _ _ _ ij jk v)
  rw [nextEq C.H ij (C.Lw.next n)] at jk
  exact .inr ⟨nextEq C.H jk (C.Lw.next (ss n)),rfl⟩
end


def Fetch (E : M → M → Prop) (a : Bool) (x y z : M) :=
  if a then graphValue E x y z else x = z

def Compare (E : M → M → Prop) (a b m : Bool) (v : Fin 4 → M) :=
  ∃ x y, Fetch E a (v 0) (v 1) x ∧ Fetch E b (v 2) (v 3) y ∧
    (if m then E x y else x = y)

theorem compareForm (a b m : Bool) :
    Express.{u} (fun W v => Compare W.rel a b m v) := by
  cases a <;> cases b <;> cases m <;> simp only [Compare,Fetch,ite_true,Bool.false_eq_true,ite_false]
  all_goals repeat' first | apply member | apply value | apply equal | apply both | apply InternalEvaluation.Syntax.someQ

section
variable (C : Context I pr) {n c x₁ x₂ tag : Codes.Num E o}
  (ht : Graph I false P b P S) (mb : Membership E P b) (tr : Core.transSet E P)
  (gu : Into E u o P) (ids : ∀ i, E i o → graphValue E u i i)
include C gu ids tr

theorem accessVariable (slot : Slot I n x₁) :
    ∃ a : Bool, ∃ i j : NN, Slot I (ss (ss n)) i ∧ Slot I (ss (ss n)) j ∧
    ∀ s h g, Shift E P o (ss zz).val n.val (ss (ss n)).val s h g →
    ∃ d e : Pt E P, readVar I u g i d.val ∧ readVar I u g j e.val ∧
      ∀ z : Pt E P, readVar I s h x₁ z.val ↔ Fetch (Compile.rel E P) a d e z := by
  rcases slot with ⟨i,rfl⟩|⟨i,hi,rfl⟩
  · have lo : E (ss zz).val (ss (ss n)).val := by
      apply ((base C).sLt _ _).mpr
      apply ((base C).ltS _ _).mpr
      exact leCases C (C.Lw.empty _)
    refine ⟨true,I.ops.pair (ss (ss zz)) zz,I.ops.pair zz i,
      .inr ⟨ss zz,lo,rfl⟩,.inl ⟨i,rfl⟩,?_⟩
    intro s h g a
    have v := ids i.val i.property
    let d : Pt E P := ⟨s,a.2.2.1.2 _ _ a.2.2.2.1⟩
    let e : Pt E P := ⟨i.val,gu.2 _ _ v⟩
    refine ⟨d,e,⟨ss zz,.inr ⟨rfl,a.2.2.2.1⟩⟩,⟨i,.inl ⟨rfl,v⟩⟩,fun z => ?_⟩
    obtain ⟨x,vx⟩ := (a.1.1.1.1 _).mp i.property
    refine Iff.trans ?_ (valueIff (down tr) d e z).symm
    rw [checkRead C a.1 a.2.1 (x := I.ops.pair zz i) (f := x) ⟨i,.inl ⟨rfl,vx⟩⟩]
    exact ⟨fun eq => eq.symm ▸ vx,fun v => graphUnique a.1.1 v vx⟩
  · let j := I.ops.pair (ss (ss (ss i))) zz
    have sj : Slot I (ss (ss n)) j :=
      .inr ⟨ss (ss i),((base C).sLt _ _).mpr (((base C).sLt _ _).mpr hi),rfl⟩
    refine ⟨false,j,j,sj,sj,?_⟩
    intro s h g a
    obtain ⟨x,vx⟩ := (a.2.1.1.1.1 _).mp hi
    let d : Pt E P := ⟨x,a.2.1.2 _ _ vx⟩
    have rd : readVar I u g j x := ⟨ss (ss i),.inr ⟨rfl,
      a.2.2.2.2 _ _ _ _ (C.Lw.next i) (C.Lw.next (ss i)) vx⟩⟩
    refine ⟨d,d,rd,rd,fun z => ?_⟩
    rw [checkRead C a.1 a.2.1 (x := I.ops.pair (ss i) zz) (f := x) ⟨i,.inr ⟨rfl,vx⟩⟩]
    exact ⟨fun eq => Subtype.ext eq.symm,fun eq => congrArg Subtype.val (Eq.symm (show d = z from eq))⟩

include ht mb
theorem atomicCode (slot₁ : Slot I n x₁) (slot₂ : Slot I n x₂)
    (casesTag : tag = I.ops.num 0 ∨ tag = I.ops.num 1)
    (ok : I.accepts false n (I.ops.mkNode tag x₁ x₂)) :
    ∃ q : NN, I.accepts false (ss (ss n)) q ∧
    ∀ s h g, Shift E P o (ss zz).val n.val (ss (ss n)).val s h g →
      (Holds E S (I.ops.mkNode tag x₁ x₂).val s h ↔ Holds E S q.val u g) := by
  classical
  obtain ⟨a,i,j,si,sj,rx⟩ := accessVariable C tr gu ids slot₁
  obtain ⟨l,k,d,sk,sd,ry⟩ := accessVariable C tr gu ids slot₂
  let m := decide (tag = I.ops.num 1)
  obtain ⟨p,hp⟩ := compareForm.{u} a l m
  obtain ⟨q,hq,r⟩ := template C ht mb p ![i,j,k,d] (by
    intro t; fin_cases t; exact si; exact sj; exact sk; exact sd)
  refine ⟨q,hq,fun s h g A => ?_⟩
  obtain ⟨v,w,pv,pw,x⟩ := rx s h g A
  obtain ⟨f,t,pf,pt,y⟩ := ry s h g A
  let _ : Nonempty (Pt E P) := ⟨v⟩
  let arg := ![v,w,f,t]
  have law := (r u g gu A.2.2.1 arg (by
    intro z; fin_cases z; exact pv; exact pw; exact pf; exact pt)).trans (hp (world E P) arg)
  refine Iff.trans ?_ law.symm
  let ends := fun u v => if m then E u v else u = v
  have eq : (∃ z w, readVar I s h x₁ z ∧ readVar I s h x₂ w ∧ ends z w) ↔
      Compare (world E P).rel a l m arg := by
    have test (z w : Pt E P) : ends z.val w.val ↔
        if m then Compile.rel E P z w else z = w := by
      unfold ends; split
      · exact Iff.rfl
      exact Subtype.ext_iff.symm
    constructor
    · rintro ⟨z,w,r₁,r₂,e⟩
      let Z : Pt E P := ⟨z,readIn A.1 A.2.1 r₁⟩
      let W : Pt E P := ⟨w,readIn A.1 A.2.1 r₂⟩
      exact ⟨Z,W,(x Z).mp r₁,(y W).mp r₂,(test Z W).mp e⟩
    rintro ⟨z,w,r₁,r₂,e⟩
    exact ⟨_,_,(x z).mpr r₁,(y w).mpr r₂,(test z w).mpr e⟩
  refine Iff.trans ?_ eq
  rw [holdsStep C ht ok A.1 A.2.1,nodeBranch C]
  have edge (z w) (p : readVar I s h x₁ z) (q : readVar I s h x₂ w) :
      graphValue E b z w ↔ E z w :=
    (mb.2 z w).trans ((and_iff_right (readIn A.1 A.2.1 p)).trans (and_iff_right (readIn A.1 A.2.1 q)))
  rcases casesTag with rfl|rfl <;> simp [Branch,C.Lw.inject.eq_iff,ends,m]
  exact exists_congr fun z => and_congr_right fun p => exists_congr fun w =>
    and_congr_right fun q => edge z w p q


omit mb tr ids gu in
theorem noTruth (c n : NN)
    (bad : ∀ s h, Into E s o P → Into E h n.val P → ¬ Holds E S c.val s h) :
    ∃ q : NN, I.accepts false (ss (ss n)) q ∧
    ∀ s h g, Shift E P o (ss zz).val n.val (ss (ss n)).val s h g →
      (Holds E S c.val s h ↔ Holds E S q.val u g) :=
  ⟨_,botOK C _,fun _ _ _ a => iff_of_false (bad _ _ a.1 a.2.1) (botFalse C ht _ _)⟩

theorem simulation : ∀ c, Translates I P S u c := by
  have atomic (c : NN) (ni : ∀ x y, nd 3 x y ≠ c) (na : ∀ x y, nd 4 x y ≠ c) :
      Translates I P S u c := by
    intro n
    by_cases ex : ∃ s h, Into E s o P ∧ Into E h n.val P ∧ Holds E S c.val s h
    case neg => exact noTruth C ht c n (fun s h a b v => ex ⟨s,h,a,b,v⟩)
    obtain ⟨s,h,gs,gh,w⟩ := ex
    have ok := validOf C ht gh w
    obtain ⟨tag,x,y,eq,_⟩ := (holdsStep C ht ok gs gh).mp w
    subst c
    have t3 : tag ≠ I.ops.num 3 := fun e => ni x y (by rw [e])
    have t4 : tag ≠ I.ops.num 4 := fun e => na x y (by rw [e])
    have t2 : tag ≠ I.ops.num 2 := by
      rintro rfl
      have bad := ok.2.2.resolve_left (by decide)
      change I.compute .usesUnary zz zz (nd 2 x y) = zz at bad
      rw [computeNode C] at bad
      simp only [Ops.branch,Machine.Laws.zero_num I.ops,
        Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C] at bad
      simp [C.Lw.inject.eq_iff] at bad
    rw [holdsStep C ht ok gs gh,nodeBranch C] at w
    simp only [Branch,t2,t3,t4,false_and,or_false] at w
    obtain ⟨a,b,v,w,r⟩ := w
    have sl {x : NN} {z : M} (rd : readVar I s h x z) : Slot I n x := by
      obtain ⟨i,⟨e,_⟩|⟨e,u⟩⟩ := rd
      · exact .inl ⟨i,e⟩
      exact .inr ⟨i,(gh.1.1.1 _).mpr ⟨_,u⟩,e⟩
    exact atomicCode C ht mb tr gu ids (sl v) (sl w) (r.imp And.left And.left) ok
  have imp (x y : NN) (hx : Translates I P S u x) (hy : Translates I P S u y) :
      Translates I P S u (nd 3 x y) := by
    intro n
    by_cases ok : I.accepts false n (nd 3 x y)
    case neg => exact noTruth C ht _ n (fun _ _ _ gh t => ok (validOf C ht gh t))
    obtain ⟨v,hv,p⟩ := hx n
    obtain ⟨w,hw,q⟩ := hy n
    refine ⟨_,impOK C hv hw,fun s h g a => ?_⟩
    rw [impLaw C ht gu a.2.2.1 hv hw,holdsStep C ht ok a.1 a.2.1,nodeBranch C]
    simpa [Branch,C.Lw.inject.eq_iff] using imp_congr (p _ _ _ a) (q _ _ _ a)
  have univ (x y : NN) (hx : Translates I P S u x) :
      Translates I P S u (nd 4 x y) := by
    intro n
    by_cases ok : I.accepts false n (nd 4 x y)
    case neg => exact noTruth C ht _ n (fun _ _ _ gh t => ok (validOf C ht gh t))
    obtain ⟨v,hv,p⟩ := hx (ss n)
    refine ⟨_,allOK C hv,fun s h g a => ?_⟩
    rw [nodeAll C ht ok a.1 a.2.1,nodeAll C ht (allOK C hv) gu a.2.2.1]
    constructor
    · intro law z hz
      obtain ⟨r,pr,w⟩ := law z hz
      obtain ⟨t,⟨pt,_⟩,_⟩ := (((finiteSequences E C.H o C.ho P).2 _
        (ss (ss n)).property).2 g a.2.2.1).2.2 z hz _ (C.Lw.next (ss (ss n)))
      exact ⟨t,pt,(p _ _ _ (shiftAppend C a hz pr pt)).mp w⟩
    intro law z hz
    obtain ⟨t,pt,w⟩ := law z hz
    obtain ⟨r,⟨pr,_⟩,_⟩ := (((finiteSequences E C.H o C.ho P).2 _
      n.property).2 h a.2.1).2.2 z hz _ (C.Lw.next n)
    exact ⟨r,pr,(p _ _ _ (shiftAppend C a hz pr pt)).mpr w⟩
  intro c
  apply (rawLaw C c).mp
  exact codeInduction C _ (rawD pr P S u o I.ops.zero.val (ss zz).val)
    (fun c ni na => (rawLaw C c).mpr (atomic c ni na))
    (fun x y a b => (rawLaw C _).mpr (imp x y ((rawLaw C x).mp a) ((rawLaw C y).mp b)))
    (fun x y a => (rawLaw C _).mpr (univ x y ((rawLaw C x).mp a))) c
end

section
variable (C : Context I pr)
include C
theorem simulateAssignment (ht : Graph I false P b P S) (mb : Membership E P b)
    (tr : Core.transSet E P) (gu : Into E u o P)
    (ids : ∀ i, E i o → graphValue E u i i) (c : NN) :
    ∃ q : NN, I.accepts false (ss (ss zz)) q ∧
      ∀ s g, Into E s o P → Into E g (ss (ss zz)).val P → graphValue E g (ss zz).val s →
        (Holds E S q.val u g ↔ TrueAt E pr false P b P c.val s) := by
  obtain ⟨q,hq,h⟩ := simulation C ht mb tr gu ids c zz
  refine ⟨q,hq,fun s g gs gg v => ?_⟩
  rw [trueSpec C mb.1 ht]
  refine (h _ _ _ ⟨gs,Core.Truth.emptySeq C P,gg,v,?_⟩).symm
  rintro i j k x _ _ ⟨z,hz,_⟩
  exact (C.Lw.empty _ hz).elim
end
section
variable (C : Context I pr)
include C
theorem addParams (Z : SetTheory.models E Core.ZFC) (gs : Into E s o B) (c : NN)
    {n : ℕ} (a : Fin n → Pt E B) :
    ∃ t, Into E t o B ∧ Agree I c s t ∧
    ∃ f : Fin n → NN, ∃ j : NN, ¬ E j.val (width I c).val ∧
      ∀ i, E (f i).val j.val ∧ graphValue E t (f i).val (a i).val := by
  induction n with
  | zero =>
    exact ⟨s,gs,fun _ _ _ _ => Iff.rfl,Fin.elim0,width I c,
      fun h => (base C).asymm h h,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t,gt,ag,f,j,hj,law⟩ := ih (fun i => a i.succ)
    obtain ⟨v,gv,w,keep⟩ := put Z gt j (a 0).property
    have ag' := belowWidth C (c := c) j hj keep
    refine ⟨v,gv,fun i h r x => (ag i h r x).trans (ag' i h r x),Fin.cons j f,ss j,
      fun h => hj (transLT C ((base C).self j) h),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨(base C).self j,w⟩
    | succ i =>
      obtain ⟨lt,vx⟩ := law i
      have ne : (f i).val ≠ j.val := by
        intro e
        exact (base C).asymm lt (Eq.mp (congrArg₂ E e e.symm) lt)
      exact ⟨((base C).ltS _ _).mpr (.inl lt),(keep _ ne _).mpr vx⟩
end


variable {p q fs hs : M}
def Guard (E : M → M → Prop) (o p k d fs z s : M) :=
  graphOn E s o ∧ ∃ t, Tuple E p k d t z ∧ Reads E d fs t s

theorem guardForm : Express.{u} (fun W (v : Fin 7 → W.carrier) =>
    Guard W.rel (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Guard Reads
  repeat' first | apply tupleForm | apply graph | apply value | apply member | apply both
                | apply implies | apply allQ | apply InternalEvaluation.Syntax.someQ

theorem guardAbs (tr : Core.transSet E P) (lp : Lists E o P) (op : E o P)
    (p k d fs z s : Pt E P) (hd : E d.val o) :
    Guard (Compile.rel E P) ⟨o,op⟩ p k d fs z s ↔
      Into E s.val o P ∧ ∃ t, Tuple E p.val k.val d.val t z.val ∧ Reads E d.val fs.val t s.val := by
  have a := down tr
  have fc := lp.fc tr
  constructor
  · rintro ⟨gs,t,ht,r⟩
    refine ⟨⟨(graphIff a s ⟨o,op⟩).mp gs,fun _ _ v => (inside tr s.property v).2⟩,
      t.val,(tupleAbs a fc p k d t z hd).mp ht,?_⟩
    intro i hi
    let j : Pt E P := ⟨i,tr _ d.property _ hi⟩
    obtain ⟨f,l,x,vf,vl,vx,w⟩ := r j hi
    exact ⟨_,_,_,(valueIff a fs j f).mp vf,(valueIff a t j l).mp vl,
      (valueIff a f l x).mp vx,(valueIff a s j x).mp w⟩
  rintro ⟨gs,t,ht,r⟩
  let T : Pt E P := ⟨t,fc _ hd _ _ k.property ht.1⟩
  refine ⟨(graphIff a s ⟨o,op⟩).mpr gs.1,T,(tupleAbs a fc p k d T z hd).mpr ht,?_⟩
  intro i hi
  obtain ⟨f,j,x,vf,vj,vx,w⟩ := r i.val hi
  let F : Pt E P := ⟨f,(inside tr fs.property vf).2⟩
  let J : Pt E P := ⟨j,(inside tr T.property vj).2⟩
  let X : Pt E P := ⟨x,gs.2 _ _ w⟩
  exact ⟨F,J,X,(valueIff a fs i F).mpr vf,(valueIff a T i J).mpr vj,
    (valueIff a F J X).mpr vx,(valueIff a s i X).mpr w⟩

section
variable (C : Context I pr)
include C
theorem guardCode (ht : Graph I false P b P S) (mb : Membership E P b)
    (tr : Core.transSet E P) (lp : Lists E o P) (op : E o P)
    (hp : E p P) (hk : E k P) (hd : E d o) (hf : E fs P)
    (gv : Into E v o P) (f : Fin 5 → NN)
    (args : ∀ i, graphValue E v (f i).val (![o,p,k,d,fs] i)) :
    ∃ r : NN, I.accepts false (ss (ss zz)) r ∧
    ∀ g z s, Into E g (ss (ss zz)).val P → graphValue E g I.ops.zero.val z →
      graphValue E g (ss zz).val s →
      (Holds E S r.val v g ↔ Into E s o P ∧ ∃ t, Tuple E p k d t z ∧ Reads E d fs t s) := by
  let free (i : Fin 5) := I.ops.pair zz (f i)
  let slots := ![free 0,free 1,free 2,free 3,free 4,I.ops.pair (ss zz) zz,I.ops.pair (ss (ss zz)) zz]
  have valid : ∀ i, Slot I (ss (ss zz)) (slots i) := by
    intro i
    fin_cases i
    · exact .inl ⟨f 0,rfl⟩
    · exact .inl ⟨f 1,rfl⟩
    · exact .inl ⟨f 2,rfl⟩
    · exact .inl ⟨f 3,rfl⟩
    · exact .inl ⟨f 4,rfl⟩
    · exact .inr ⟨zz,((base C).ltS _ _).mpr (.inl ((base C).self _)),rfl⟩
    · exact .inr ⟨ss zz,(base C).self _,rfl⟩
  obtain ⟨φ,hφ⟩ := guardForm.{u}
  obtain ⟨r,hr,law⟩ := template C ht mb φ slots valid
  refine ⟨r,hr,fun g z s gg vz vs => ?_⟩
  let O : Pt E P := ⟨o,op⟩
  let _ : Nonempty (Pt E P) := ⟨O⟩
  let a : Fin 7 → Pt E P := ![O,⟨p,hp⟩,⟨k,hk⟩,⟨d,tr _ op _ hd⟩,⟨fs,hf⟩,⟨z,gg.2 _ _ vz⟩,⟨s,gg.2 _ _ vs⟩]
  have read : ∀ i, readVar I v g (slots i) (a i).val := by
    intro i
    fin_cases i
    · exact ⟨f 0,.inl ⟨rfl,args 0⟩⟩
    · exact ⟨f 1,.inl ⟨rfl,args 1⟩⟩
    · exact ⟨f 2,.inl ⟨rfl,args 2⟩⟩
    · exact ⟨f 3,.inl ⟨rfl,args 3⟩⟩
    · exact ⟨f 4,.inl ⟨rfl,args 4⟩⟩
    · exact ⟨zz,.inr ⟨rfl,vz⟩⟩
    · exact ⟨ss zz,.inr ⟨rfl,vs⟩⟩
  exact (law v g gv gg a read).trans ((hφ (world E P) a).trans
    (guardAbs tr lp op (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hd))

theorem bodyCode (Z : SetTheory.models E Core.ZFC) (m : MapData E I B P π)
    (ht : Graph I false P b P S) (mb : Membership E P b)
    (lp : Lists E o P) (cl : Closed E o P)
    (vo : graphValue E π o o) (vp : graphValue E π p q) (vk : graphValue E π k l)
    (vh : graphValue E π fs hs) (c : NN)
    (gh : Into E hs (arity I c).val P)
    (func : ∀ i f, graphValue E hs i f → graphOn E f l)
    (code : Coding E q l) :
    ∃ s v, Into E s o B ∧ Into E v o P ∧ Related E π s v ∧
      ∃ e : NN, I.accepts false (ss zz) e ∧
      ∀ t z w, Tuple E q l (arity I c).val t z →
        Into E w o P → Reads E (arity I c).val hs t w →
        (Body I S v e z ↔ TrueAt E pr false P b P c.val w) := by
  have fx := m.fixed C.H C.ho vo
  let d := arity I c
  obtain ⟨u,gu,id⟩ := D01_09b1.Internal.selectGraph Z o (fun i j => i = j)
    (fun i j => ExtenderTruth.Ambient.eqD E i j) (fun i _ => ⟨i,rfl⟩)
  have ids (i) (hi : E i o) : graphValue E u i i := by
    obtain ⟨j,w,rfl⟩ := id i hi
    exact w
  have into (A : M) (tr : Core.transSet E A) (oa : E o A) : Into E u o A := by
    refine ⟨gu,fun i y h => ?_⟩
    have hi := (gu.1.1 _).mpr ⟨_,h⟩
    rw [graphUnique gu h (ids i hi)]
    exact tr _ oa _ hi
  have ub := into B m.src (m.left vo)
  have up := into P m.dst (m.right vo)
  have uu : Related E π u u := by
    intro i x y hx hy
    have hi := (gu.1.1 _).mpr ⟨_,hx⟩
    rw [graphUnique gu hx (ids i hi)] at hy
    rw [graphUnique m.em.1.1 hy (fx i hi)]
    exact ids i hi
  obtain ⟨a,ha,sim⟩ := simulateAssignment C ht mb m.dst up ids c
  let args : Fin 5 → Pt E B :=
    ![⟨o,m.left vo⟩,⟨p,m.left vp⟩,⟨k,m.left vk⟩,⟨d.val,m.left (fx _ d.property)⟩,⟨fs,m.left vh⟩]
  obtain ⟨s,gs,ag,f,_,_,vals⟩ := addParams C Z ub a args
  obtain ⟨v,gv,rel⟩ := pushSequence Z m.em.1 gs
  have uv := agreePush C m ub up gv uu rel ag
  have moves : ∀ i, graphValue E π (args i).val (![o,q,l,d.val,hs] i) := by
    intro i; fin_cases i; exact vo; exact vp; exact vk; exact fx _ d.property; exact vh
  obtain ⟨r,hr,guard⟩ := guardCode C ht mb m.dst lp (m.right vo) (m.right vp)
    (m.right vk) d.property (m.right vh) gv f (fun i => rel _ _ _ (vals i).2 (moves i))
  refine ⟨s,v,gs,gv,rel,_,allOK C (impOK C hr ha),fun t z w tt gw rw' => ?_⟩
  have ttCopy := tt
  obtain ⟨gt,_,_,_,fold,zv⟩ := tt
  have zp := m.dst _ (m.right vk) _ (fold.1.2 _ _ zv)
  obtain ⟨g,pg⟩ := appExists C zp
  have gg := appendSeq C (n := zz) (Core.Truth.emptySeq C P) zp pg
  erw [bodyAt C pg,forallLaw C ht (n := ss zz) (impOK C hr ha) gv gg]
  have step (y) (yp : E y P) (h) (ph : appended E g (ss zz).val y h) := by
    have gr := appendSeq C (n := ss zz) gg yp ph
    have vz := (appVal C ph _ _).mpr (.inl (lastRead C (n := zz) pg))
    have vy := lastRead C (n := ss zz) ph
    exact (impLaw C ht gv gr hr ha).trans
      (imp_congr (guard h z y gr vz vy) (widthLaw C ht up gv uv h).symm)
  constructor
  · intro H
    obtain ⟨h,⟨ph,hh⟩,_⟩ := (((finiteSequences E C.H o C.ho P).2 _ (ss zz).property).2 g gg).2.2
      w (cl w gw) _ (C.Lw.next (ss zz))
    exact (sim w h gw hh (lastRead C (n := ss zz) ph)).mp
      ((step w (cl w gw) h ph).mp (H w (cl w gw) h ph) ⟨gw,t,by assumption,rw'⟩)
  intro H y yp h ph
  apply (step y yp h ph).mpr
  rintro ⟨gy,t',tt',ry⟩
  have eq := tupleInjective C.H C.ho code d.property tt' (by assumption : Tuple E q l d.val t z)
  subst t'
  apply (sim y h gy (appendSeq C (n := ss zz) gg yp ph) (lastRead C (n := ss zz) ph)).mpr
  exact (readAgreement C mb c gh func (by assumption) gw gy rw' ry).mp H
end


namespace MapData
variable (m : MapData E I B P π)
include m
theorem listImage (Z : modelsZF E) (ho : leastInductive E o) (vo : graphValue E π o o)
    (hd : E d o) (gs : Into E s d B) (v : graphValue E π s t) :
    Into E t d P ∧ Related E π s t := by
  have fx := m.fixed Z ho vo
  exact ⟨⟨m.graphMove v (fx _ hd) gs.1,fun _ _ h => (inside m.dst (m.right v) h).2⟩,
    fun i x y vx vy => (m.val v (fx _ ((omegaOrder E Z o ho).1 _ hd _
      ((gs.1.1.1 i).mpr ⟨_,vx⟩))) vy).mp vx⟩

theorem listMove (Z : modelsZF E) (ho : leastInductive E o) (vo : graphValue E π o o)
    (lb : Lists E o B) (hd : E d o) (gs : Into E s d B) (gt : Into E t d P)
    (st : Related E π s t) : graphValue E π s t := by
  obtain ⟨v,w⟩ := m.get (lb _ hd _ gs)
  obtain ⟨gv,sv⟩ := m.listImage Z ho vo hd gs w
  rwa [relatedUnique Z m.em.1 gs gt gv st sv]

theorem tupleImage (Z : modelsZF E) (ho : leastInductive E o) (vo : graphValue E π o o)
    (lb : Lists E o B) (lp : Lists E o P) (vp : graphValue E π p q) (vk : graphValue E π k l)
    (hd : E d o) (tt : Tuple E p k d t z) :
    ∃ w y, graphValue E π z y ∧ Tuple E q l d w y ∧ Related E π t w := by
  have gt : Into E t d B := ⟨tt.1.1,fun _ _ h => m.src _ (m.left vk) _ (tt.1.2 _ _ h)⟩
  obtain ⟨w,vw⟩ := m.get (lb _ hd _ gt)
  have rel := (m.listImage Z ho vo hd gt vw).2
  have zk : E z k := by
    obtain ⟨_,_,_,_,fold,read⟩ := tt
    exact fold.1.2 _ _ read
  obtain ⟨y,vy⟩ := m.get (m.src _ (m.left vk) _ zk)
  have vd := m.fixed Z ho vo _ hd
  let _ : Nonempty (Pt E B) := ⟨⟨o,m.left vo⟩⟩
  let _ : Nonempty (Pt E P) := ⟨⟨o,m.right vo⟩⟩
  let a : Fin 5 → Pt E B := ![⟨p,m.left vp⟩,⟨k,m.left vk⟩,⟨d,m.left vd⟩,⟨t,m.left vw⟩,⟨z,m.left vy⟩]
  let b : Fin 5 → Pt E P := ![⟨q,m.right vp⟩,⟨l,m.right vk⟩,⟨d,m.right vd⟩,⟨w,m.right vw⟩,⟨y,m.right vy⟩]
  have law := m.move (tupleForm (0 : Fin 5) 1 2 3 4) a b (by
    intro i; fin_cases i; exact vp; exact vk; exact vd; exact vw; exact vy)
  exact ⟨w,y,vy,(tupleAbs (down m.dst) (lp.fc m.dst) (b 0) (b 1) (b 2) (b 3) (b 4) hd).mp
    (law.mp ((tupleAbs (down m.src) (lb.fc m.src) (a 0) (a 1) (a 2) (a 3) (a 4) hd).mpr tt)),rel⟩

theorem readImage (vk : graphValue E π k l)
    (gf : Into E fs d B) (gt : Into E t d k) (gs : Into E s o B)
    (rh : Related E π fs hs) (rt : Related E π t w) (rs : Related E π s v)
    (rd : Reads E d fs t s) : Reads E d hs w v := by
  intro i hi
  obtain ⟨f,j,x,vf,vj,h,vx⟩ := rd i hi
  obtain ⟨f',u⟩ := m.get (gf.2 _ _ vf)
  obtain ⟨j',r⟩ := m.get (m.src _ (m.left vk) _ (gt.2 _ _ vj))
  obtain ⟨x',p⟩ := m.get (gs.2 _ _ vx)
  exact ⟨_,_,_,rh _ _ _ vf u,rt _ _ _ vj r,(m.val u r p).mp h,rs _ _ _ vx p⟩
end MapData

theorem corresponding (Z : SetTheory.models E Core.ZFC) (C : Context I pr)
    (m : MapData E I B P π) (op : E o P) (cl : Closed E o P)
    (frag : Fragment E (fun x => E x P) P l)
    (sch : InternalCriticalSchemes.SchemesAt E I pr B k)
    (vp : graphValue E π p q) (vk : graphValue E π k l)
    (pk : Coding E p k) (ql : Coding E q l) (rk : Coding E r k) (hl : Coding E h l) :
    CorrespondingSets I pr B k r P l h π := by
  intro a b ma mb c hc d fs hs gf gh rel _ func
  have vo := m.omega C.H C.ho op vk
  have lp := Lists.closed Z C.ho frag cl op
  have lb := m.lists C.H C.ho vo lp
  have hd : E d o := (arity I c).property
  have vh := m.listMove C.H C.ho vo lb hd gf gh rel
  obtain ⟨R,hr⟩ := (graphExists C false B a B).exists
  obtain ⟨S,ht⟩ := (graphExists C false P b P).exists
  obtain ⟨s,v,gs,gv,sv,e,he,body⟩ := bodyCode C Z m ht mb lp cl vo vp vk vh c gh func ql
  obtain ⟨X,Y,vy,sx,sy,law⟩ := imageBody C Z m ma mb hr ht sch vk gs gv sv he
  have target (t z w) (tt : Tuple E q l d t z) (gw : Into E w o P) (rw : Reads E d hs t w) :
      E z Y ↔ TrueAt E pr false P b P c.val w := by
    have zl : E z l := by
      obtain ⟨_,_,_,_,fold,read⟩ := tt
      exact fold.1.2 _ _ read
    exact (law z zl).trans (body t z w tt gw rw)
  refine ⟨X,Y,vy,⟨sx,?_⟩,⟨sy,fun t z w tt => target t z w (tupleChange C.H hl ql tt)⟩⟩
  intro t z w tt gw rw'
  obtain ⟨u,y,zy,tu,rt⟩ := m.tupleImage C.H C.ho vo lb lp vp vk hd (tupleChange C.H rk pk tt)
  obtain ⟨w',gw',ww⟩ := pushSequence Z m.em.1 gw
  have r' := m.readImage vk gf tt.1 gw rel rt ww rw'
  rw [m.mem zy vy,target u y w' tu gw' r',trueSpec C mb.1 ht,trueSpec C ma.1 hr]
  exact (transferOne C m ma mb hr ht gw gw' ww c hc).symm

theorem transfer_conditional.{v} :
    InternalCriticalSchemes.Expected.schemes.{v} → InternalCopyTruth.Expected.transfer.{v} := by
  intro schemes V ne e Z o ho tree rows treeOk diag I pr laws rep inst
    v H T q₀ t D reduction i j P σ hi next hist
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    active row parent succ nval pval sval pival l φ F images step sup par
    frag frag' legal op agree share pres W S L K col range constants lower copy names atomic
    p₀ p₁ _ _ vp pk pl q h _ _ qk _ hl _
  have sch := schemes e Z o ho tree rows treeOk diag I pr laws rep inst
    v H T q₀ t D reduction i j P σ hi next hist
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    active row parent succ nval pval sval pival l φ F images step sup par
    frag frag' legal op agree share pres W S L K col range constants lower copy names atomic
  exact corresponding Z (I := I) ⟨fun p hp => Z p (.inr hp),ho,laws,rep⟩
    ⟨step.parent.1,par.1,par.2.2.1,inst _ _ _ par.2.2.1⟩ op par.2.1 frag' sch.1
    vp images.2.1 pk pl qk hl
end PC2D1.FND06.InternalTruthTransfer

universe v8_closure_9306951a86432396_u0
theorem _root_.«PC2D1».«FND06».«InternalTruthTransfer».«transfer» : _root_.«PC2D1».«FND06».«InternalCopyTruth».«Expected».«transfer».{v8_closure_9306951a86432396_u0} :=
  @_root_.«PC2D1».«FND06».«InternalTruthTransfer».«transfer_conditional».{v8_closure_9306951a86432396_u0} (@_root_.«PC2D1».«FND06».«InternalCriticalSchemes».«schemes».{v8_closure_9306951a86432396_u0})
