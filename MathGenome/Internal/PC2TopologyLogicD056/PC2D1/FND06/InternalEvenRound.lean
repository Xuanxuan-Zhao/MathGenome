import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenRound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenComparison
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenDefinability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenImages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalFixation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddRound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalElastic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOneStep

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvenComparison
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvenDefinability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvenImages
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenRound
open TypeRecords LiftData ResponseTree D01_09e1 D01_09c2 D01_09c5 PreExtender
universe u
variable {M : Type u} [Nonempty M] {W : World M} {H : {B // Hierarchy W B}}
  {δ β L J h i j t l m p y x κ b r τ d : M}

theorem sameBody (F : modelsZF W.r)
    (a : Internal.Realizes W H.val h δ m x κ b)
    (c : Internal.Realizes W H.val h δ m x κ d) : b = d :=
  setExt F fun z => Set.ext_iff.mp (a.2.2.2.2.trans c.2.2.2.2.symm) z

theorem sameVector (F : modelsZF W.r) {z q : M}
    (lm : Internal.Succ W l m) (ip : initialSlots W l m p) (iq : initialSlots W l m q)
    (vx : Internal.Vec W m x) (vz : Internal.Vec W m z)
    (mx : Internal.Match W l p y x) (mz : Internal.Match W l q y z)
    (gx : Internal.Get W x l L) (gz : Internal.Get W z l L) : x = z := by
  apply vecExt F ip.1.2.1 vx vz
  intro a ha
  rcases (lm a).mp ha with al|rfl
  · obtain ⟨u,b,pu,yb,xb⟩ := mx a al
    obtain ⟨v,c,qv,yc,zc⟩ := mz a al
    obtain rfl := getUnique F (ip.2 a al) pu
    obtain rfl := getUnique F (iq.2 a al) qv
    obtain rfl := getUnique F yb yc
    exact ⟨_,xb,zc⟩
  exact ⟨_,gx,gz⟩

/-- All arities, including nonstandard ones, are indices in the supplying model. -/
theorem chooseResponse (Z : SetTheory.models W.r Core.ZFC) (wd : Woodin.IsWoodin W.r δ)
    (tops : InternalTops W H δ β L J h j t)
    (hl : TypeRecords.Domain W L) (dl : W.r δ L)
    (lh : Internal.Succ W L h) (hi : Internal.Succ W h i) (ij : Internal.Succ W i j)
    (small : Internal.Tuple W β l y) (ip : initialSlots W l m p)
    (mx : Internal.Match W l p y x) (gx : Internal.Get W x l L)
    (low : Internal.Realizes W H.val h δ m x κ b)
    (kd : W.r κ δ) (fl : flat W m κ b l r) :
    Internal.Realizes W H.val t δ l y κ r ∧
    ∃ τ d, aboveOmega W κ τ ∧ W.r τ δ ∧ Inacc W τ ∧
      Internal.Realizes W H.val j δ m x τ d ∧ Internal.Elastic W m d ∧
      Internal.Exceeds W H δ l m p τ d κ r ∧ inV W (Internal.pack W m τ d) δ := by
  have F : modelsZF W.r := fun _ a => Z _ (.inr a)
  obtain ⟨m',q,z,w,b',r',lm,inj,idq,mz,_,gz,_,rz,_,eq,_,high,ex⟩ :=
    tops l y small κ low.1 kd
  obtain rfl := succEq F fl.1 lm
  have iq : initialSlots W l m q := ⟨inj,idq⟩
  obtain rfl := sameVector F lm ip iq low.2.2.2.1.2.1 rz.2.2.2.1.2.1 mx mz gx gz
  obtain rfl := sameBody (H := H) F low rz
  obtain rfl := (flatUnique F fl ⟨lm,q,iq,eq⟩).2
  have pq := vecExt F small.1 ip.1.2.2.1 inj.2.2.1 (fun a ha => ⟨a,ip.2 a ha,idq a ha⟩)
  subst q
  refine ⟨high,?_⟩
  obtain ⟨_,oh,s,lh'⟩ := nextOrd F hl.1
  obtain rfl := succEq F lh s
  obtain ⟨_,oi,s,hi'⟩ := nextOrd F oh
  obtain rfl := succEq F hi s
  have di := transOrd oi (transOrd oh dl lh') hi'
  have tuple := low.2.2.2.1
  have lifted : Internal.Tuple W i m x := by
    refine ⟨tuple.1,tuple.2.1,fun a ha => ?_⟩
    obtain ⟨v,g,rank⟩ := tuple.2.2 a ha
    exact ⟨v,g,inVMono F oi hi' rank⟩
  obtain ⟨c,kc,cd,mc⟩ := (WoodinSize.size W.r Z δ wd).2 κ kd
  have ic : Inacc W c := Measure.stronglyInaccessible _ Z c mc
  have dc := (TypeArchive.inaccDomain F ic small.1).1
  obtain ⟨τ,ct,td,it,j',d,s,real,el⟩ :=
    InternalElastic.unbounded W Z H δ i wd oi di m x lifted c cd
  obtain rfl := succEq F ij s
  have dt := real.1
  obtain ⟨d',real',exc⟩ := ex τ dt (transOrd dt.1 kc ct) td
  obtain rfl := sameBody (H := H) F real real'
  exact ⟨τ,d,⟨c,dc,kc,ct⟩,td,it,real,el,exc,
    (ranks W Z _ _ _ (InternalOneStep.realizedRecord real)).2 δ
      (TypeArchive.inaccDomain F (WoodinSize.size W.r Z δ wd).1 small.1).1 td⟩

/-- Removing the last slot is possible even at an internal, nonstandard arity.
Use replacement for the values at the initial indices. -/
theorem removeLast (F : modelsZF W.r) (lm : Internal.Succ W l m)
    (ip : initialSlots W l m p) (tu : Internal.Tuple W h m x) :
    ∃ y, Internal.Vec W l y ∧ Internal.Match W l p y x ∧
      ∀ i, W.r i l → ∀ z, Internal.Get W x i z → Internal.Get W y i z := by
  have dr : Reflection.Def₂ W.r (Internal.Get W x) := by
    intro α a b
    exact (dGet F (0 : Fin 3) 1 2).sub ![.inr x,.inl a,.inl b]
  obtain ⟨y,_,vy,atIdx⟩ := argsBuild F dr ip.1.1 ip.1.2.2.1 (by
    intro i il
    obtain ⟨z,g,_⟩ := tu.2.2 i ((lm i).mpr (.inl il))
    exact ⟨i,z,ip.2 i il,g⟩)
  refine ⟨y,vy,atIdx,?_⟩
  intro i il z gz
  obtain ⟨a,b,pa,yb,xb⟩ := atIdx i il
  obtain rfl := getUnique F (ip.2 i il) pa
  obtain rfl := getUnique F gz xb
  exact yb

/-- Retain the comparison for changing the predecessor as well as the
lower test in the supplying model's own ultrapower. -/
theorem chooseExtender (Z : SetTheory.models W.r Core.ZFC)
    (ip : initialSlots W l m p) (el : Internal.Elastic W l r)
    (ex : Internal.Exceeds W H δ l m p τ d κ r) (td : W.r τ δ)
    {a : M} (ad : W.r a δ) :
    ∃ e : Over W, inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r a e.B.support ∧
      aboveOmega W τ e.B.support ∧ Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ K R, Image W e κ K ∧ Image W e r R ∧ bareLower W m τ d l K R ∧
      ∃ t, Internal.labels W l t ∧ InternalOneStep.Changed.{u,u} W e κ r K R τ
        (InternalRecordTests.lowerCode W l m p τ d t) := by
  obtain ⟨z,plus,_,e,small,crit,bound,below,ia,str,K,R,ik,ir,_,lt,_,_,_,_,_,t,lab,_,_,ch⟩ :=
    InternalOneStep.oneStep.{u,u} W Z H δ l m p τ d κ r el ex td a ad
  exact ⟨e,small,crit,bound,⟨z,plus.1,plus.2.1,below⟩,ia,str,K,R,ik,ir,⟨p,ip,lt⟩,t,lab,ch⟩

open InternalIteration InternalOddRound

variable {P : Data M} {T R Γ A n s c a q G c' o g u₀ e f ρ : M}

theorem markReturn (ass : assumptions W P A)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r) :
    ∃ b, (n = W.num 0 → b = o) ∧ (n ≠ W.num 0 → b = a) ∧
      Le W.r b o ∧ ∀ C, InternalEvaluation.Same W.r c' C o → Mark W.r C o b κ := by
  have ao := (ext.1 a).mpr (.inr rfl)
  by_cases hn : n = W.num 0
  · exact ⟨o,fun _ => rfl,fun h => (h hn).elim,.inr rfl,fun _ _ h => (irreflSet (zf ass) _ h).elim⟩
  have extCopy := ext
  obtain ⟨_,_,_,_,_,_,k,v,t,_,_,_,_,_,_,edge⟩ := extCopy
  obtain ⟨j,h,b,x,w,m,τ,d,p,σ,f,y,z,_,_,_,_,act,_,l,_,_,_,_,_,_⟩ := edge hn
  obtain ⟨i,ii,ki,is⟩ := l
  obtain ⟨x,y,z,val,hx,hy,hz⟩ := act
  have ordσ := ordMember ass.1.1.1 (ext.2.2.2.2.1 a b τ σ f ao ⟨x,y,z,val,hx,hy,hz⟩).2
  refine ⟨a,fun h => (hn h).elim,fun _ => rfl,.inl ao,fun C same _ =>
    ⟨a,b,τ,σ,f,.inr rfl,ao,⟨x,y,z,(same a ao x).mp val,hx,hy,hz⟩,ordσ.1 i is κ ki,?_⟩⟩
  intro z az za
  rcases az with h|rfl
  · have oa := (omegaOrder W.r (zf ass) _ (omega ass)).2 a
      ((omegaOrder W.r (zf ass) _ (omega ass)).1 o ext.2.2.2.1.1 a ao)
    exact (irreflSet (zf ass) _ (oa.1 _ za _ h)).elim
  exact (irreflSet (zf ass) _ za).elim

theorem fixesSmall
    (ass : assumptions W P A) (fin : InternalIteration.Finite W.r P.ω c e)
    (bd : Bounds W P c e) (oe : Next W.r o e) (act : Active W.r c o a κ ρ f)
    (dom : InternalIteration.Domain W.r P.ω c a x) (small : inV W x κ) :
    Map W.r P.ω c a e x x := by
  have b := ass.2.2.2.2.2.2.2.2.2
  have result := InternalFixation.fixed W.r (zfc ass) P.ω (omega ass) c e fin P.δ P.θ ass.1
    (ord b.2.2.1) b.2.2.2.1 bd
  obtain ⟨z,hz,lt⟩ := InternalOddRound.rankInside (zf ass) small
  exact result.edge o e a κ ρ f ((oe o).mpr (.inr rfl)) oe act x dom z hz lt

theorem collectChoices (ass : assumptions W P A)
    (form : Reflection.Def₂ W.r (InternalEvenRound.Step W P T L J R Γ))
    (bounded : ∃ B, ∀ x y, InternalEvenRound.Step W P T L J R Γ x y → W.r x B) :
    InternalEvenRound.Selection W P T L J R Γ := by
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨D,hD⟩ := TypeArchive.cutSet (zf ass) B
    (P := fun x => ∃ y, InternalEvenRound.Step W P T L J R Γ x y)
    (Reflection.D.ex (form (some ()) none))
  obtain ⟨F,g,sel⟩ := Factor.Tree.select (zf ass) (zfc ass _ (.inl rfl)) D _ form
    (fun x hx => ((hD x).mp hx).2)
  exact ⟨form,D,F,g,fun x => (hD x).trans ⟨And.right,fun ⟨y,h⟩ => ⟨hB x y h,y,h⟩⟩,sel⟩

/-- Transfer the syntactic and declaration clauses through the common universe.
The ordinal bounds and the lower test are read in the new even model. -/
theorem responseAcross {N B : Type u} [Nonempty N] [Nonempty B]
    {U : World N} {V : World B} {P' : Data N} {H' : {C // Hierarchy U C}}
    {k C : M} {l' m' τ' d' K Y : N} {ι : M ↪ B} {ι' : N ↪ B}
    (ass : assumptions W P A)
    (zu : SetTheory.models U.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (ins : InternalLiftTests.inside W V ι) (ins' : InternalLiftTests.inside U V ι')
    (ed : ι P.δ = ι' P'.δ) (el : ι l = ι' l') (em : ι m = ι' m')
    (et : ι τ = ι' τ') (eb : ι d = ι' d')
    (hk : Internal.NatCode W k) (kl : Internal.Succ W k l) (lm : Internal.Succ W l m)
    (real : Internal.Realizes W H.val j P.δ m x τ d) (elastic : Internal.Elastic W m d)
    (last : Internal.Get W x l L) (first : Internal.Get W x (W.num 0) P.S)
    (height : twoBelow W j L) (dl : W.r P.δ L) (sc : inV W P.S C) (cl : W.r C L)
    (ia : Inacc U τ') (above : U.r P'.θ τ') (below : U.r τ' P'.δ)
    (lower : bareLower U m' τ' d' l' K Y) : response U P' H' l' m' K Y τ' d' := by
  have inc := (InternalLiftTests.ops (W := W) (V := V) (zfc ass) zv ι ins).1
  have inc' := (InternalLiftTests.ops (W := U) (V := V) zu zv ι' ins').1
  have recV := (inc.record _ _ _).mp (InternalOneStep.realizedRecord real)
  have elV := (inc.elastic _ _).mp elastic
  rw [em,et,eb] at recV
  rw [em,eb] at elV
  refine ⟨⟨(inc'.record _ _ _).mpr recV,ia,above,below⟩,
    (inc'.elastic _ _).mpr elV,lower,?_⟩
  exact InternalLiftTests.answerTransfer (H := H) ass k l m τ d j x L P.S C
    hk kl lm real last first height dl sc cl U V zu zv ι ι' ins ins' P' H' l' m' τ' d'
    ed el em et eb

theorem entersTree {L₁ z q' : M} (F : modelsZF W.r)
    (tree : construction W P H T L L₁ R Γ) (mem : W.r q R)
    (ask : graphValue W.r Γ q (Internal.pack W m κ b)) (fl : flat W m κ b l r)
    (reply : response W P H l m κ r τ d)
    (step : Next W.r n z) (input : W.r x P.X)
    (app : Append W n z q (W.pair x (Internal.pack W m τ d)) q') : W.r q' R := by
  obtain ⟨_,_,_,_,gg,law⟩ := tree
  obtain ⟨k,s,t,l',m',κ',b',r',_,_,_,_,gv,req,_,_,_,_,extend⟩ := law q n mem app.1.1
  have eq := vals gg ask gv
  simp only [Internal.pack,pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  obtain ⟨rfl,rfl⟩ := flatUnique F fl req.2.2.2.1
  exact (extend z q' x _ step app.1 app.2.1 app.2.2).mpr ⟨input,τ,d,rfl,reply⟩

open private insertGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion

theorem appendGraph (F : modelsZF W.r) (next : Next W.r n m)
    (gq : graphOn W.r q n) (x : M) : ∃ q', Append W n m q x q' := by
  obtain ⟨q',g,sub,v⟩ := insertGraph F gq (irreflSet F n) next x
  exact ⟨q',⟨gq,sub⟩,g,v⟩

theorem twiceNext (ass : assumptions W P A) (hn : W.r n P.ω)
    (tw : Twice W n a) (nm : Next W.r n m) (ao : Next W.r a o) (oe : Next W.r o e) :
    Twice W m e := by
  obtain ⟨d,f,nd,g,z,fa,prev⟩ := tw
  obtain rfl := succEq (zf ass) (k := n) nm nd
  obtain ⟨l,_,ml⟩ := (omega ass).1.2 m (succNat ass hn nm)
  obtain ⟨F,⟨_,sub⟩,gf,v⟩ := appendGraph (zf ass) (n := m) ml g e
  refine ⟨l,F,ml,gf,gvSub sub z,v,?_⟩
  intro i hi
  rcases (nm i).mp hi with h|rfl
  · obtain ⟨j,x,y,z,ij,vx,xy,yz,vz⟩ := prev i h
    exact ⟨j,x,y,z,ij,gvSub sub vx,xy,yz,gvSub sub vz⟩
  exact ⟨m,a,o,e,nm,gvSub sub fa,ao,oe,v⟩

/-- The graph of the new witnesses is fixed before seeing the next letter. -/
theorem appendRound (ass : assumptions W P A)
    (pre : Prefix W P T L R Γ n s c a q G) (ao : Next W.r a o) (oe : Next W.r o e)
    (g w : M) :
    ∃ m G', Next W.r n m ∧ W.r m P.ω ∧ Twice W m e ∧ Append W n m G g G' ∧
      ∀ x, W.r x P.X → ∃ s' q', Append W n m s x s' ∧ Omega.finiteSeq W.r P.X m s' ∧
        Append W n m q (W.pair x w) q' := by
  obtain ⟨hn,seq,tw,_,_,gq,gG,_⟩ := pre
  obtain ⟨m,hm,nm⟩ := (omega ass).1.2 n hn
  obtain ⟨G',add⟩ := appendGraph (zf ass) nm gG g
  refine ⟨m,G',nm,hm,twiceNext ass hn tw nm ao oe,add,?_⟩
  intro x hx
  obtain ⟨s',ap,seq'⟩ := (((finiteSequences W.r (zf ass) _ (omega ass) P.X).2 _ hn).2 _ seq
    |>.2.2 x hx m nm).exists
  obtain ⟨q',reply⟩ := appendGraph (zf ass) nm gq (W.pair x w)
  exact ⟨s',q',⟨⟨seq.1,fun y hy => (ap y).mpr (.inl hy)⟩,seq'.1,
    _,(ap _).mpr (.inr (W.pairs n x)),W.pairs n x⟩,seq',reply⟩

namespace Restriction
variable {V : Type u} {E : V → V → Prop} {ω t s h i j b k r g n x y : V}

structure Agrees (E : V → V → Prop) (ω t s h : V) : Prop where
  ord : transSet E h
  same : InternalEvaluation.Same E t s h
  stable : InternalEvaluation.Stable E ω t s h
  succ : ∀ i j, E i h → E j ω → Next E i j → Le E j h

variable (agr0 : Agrees E ω t s h)
include agr0

theorem flip : Agrees E ω s t h :=
  ⟨agr0.ord,fun i a x => (agr0.same i a x).symm,
    ⟨fun j jh =>
      let h := agr0.stable.1 j jh
      ⟨fun x => (h.1 x).symm,fun v D U => (h.2.1 v D U).symm,
        fun i ij => ⟨(h.2.2 i ij).1.symm,fun x y => ((h.2.2 i ij).2 x y).symm⟩⟩,
     fun i ih f a x => (agr0.stable.2 i ih f a x).symm⟩,agr0.succ⟩

theorem below (ij : E i j) (jh : Le E j h) : E i h :=
  jh.elim (fun l => agr0.ord j l i ij) (fun e => e ▸ ij)

theorem pad (ih : E i h) : Pad E t i ↔ Pad E s i := by
  simp only [Pad, agr0.same i ih]

theorem active (ih : E i h) : Active E t i b k r g ↔ Active E s i b k r g := by
  simp only [Active, agr0.same i ih]

theorem parent (ih : E i h) : Parent E t i b ↔ Parent E s i b := by
  simp only [Parent,pad agr0 ih,active agr0 ih]

theorem node (jh : Le E j h) : Node E ω t j → Node E ω s j := by
  rintro ⟨hj,z|⟨i,x,ij,v⟩⟩
  · exact ⟨hj,.inl z⟩
  exact ⟨hj,.inr ⟨i,x,ij,(agr0.same i (below agr0 ((ij i).mpr (.inr rfl)) jh) x).mp v⟩⟩

theorem domEq (jh : Le E j h) :
    InternalIteration.Domain E ω t j = InternalIteration.Domain E ω s j :=
  funext fun x => propext ((agr0.stable.1 j jh).1 x)

theorem maps (jh : Le E j h) (p : Map E ω t i j x y) : Map E ω s i j x y :=
  ((agr0.stable.1 j jh).2.2 i p.1.2.2.1).2 x y |>.mp p

end Restriction

theorem agreement (ass : assumptions W P A) (hn : W.r n P.ω)
    (same : InternalEvaluation.Same W.r c c' n) :
    Restriction.Agrees W.r P.ω c c' n := by
  have facts := omegaOrder W.r (zf ass) _ (omega ass)
  refine ⟨(facts.2 n hn).1,same,stableOfSame (zf ass) (omega ass) hn same,?_⟩
  intro i j hi _ ij
  obtain ⟨z,_,iz,gap⟩ := (facts.2 i (facts.1 n hn i hi)).2.2.2.2
  obtain rfl := succEq (zf ass) (k := i) ij iz
  exact ((gap n hn).mp hi).symm

open JointFoundations.FND02.Reflection

/-- A positive index in a doubling table has a value two successors above
the previous one. -/
theorem twicePred (ass : assumptions W P A) (hn : W.r n P.ω)
    {D F i v : M} (nd : Next W.r n D) (gr : graphOn W.r F D)
    (zero : graphValue W.r F (W.num 0) (W.num 0))
    (steps : ∀ j, W.r j n → ∃ j' x y z, Next W.r j j' ∧
      graphValue W.r F j x ∧ Next W.r x y ∧ Next W.r y z ∧ graphValue W.r F j' z)
    (val : graphValue W.r F i v) :
    v = W.num 0 ∨ ∃ j x y, W.r j i ∧ graphValue W.r F j x ∧
      Internal.Succ W x y ∧ Internal.Succ W y v := by
  have fac := omegaOrder W.r (zf ass) _ (omega ass)
  have hd := succNat ass hn nd
  have id' := (gr.1.1 i).mpr ⟨v,val⟩
  have io := fac.1 _ hd _ id'
  rcases (fac.2 i io).2.2.1 with z|⟨j,hj,ji⟩
  · obtain rfl : i = W.num 0 := setExt (zf ass) fun t => iff_of_false (z t) (W.zero t)
    exact .inl (vals gr val zero)
  have ji' := (ji j).mpr (.inr rfl)
  have jn : W.r j n := by
    rcases (nd j).mp ((fac.2 D hd).1 i id' j ji') with h|rfl
    · exact h
    obtain rfl := succEq (zf ass) (k := j) ji nd
    exact (irreflSet (zf ass) _ id').elim
  obtain ⟨a,x,y,z,ja,gx,xy,yz,gz⟩ := steps j jn
  obtain rfl := succEq (zf ass) (k := j) ji ja
  obtain rfl := vals gr val gz
  exact .inr ⟨j,x,y,ji',gx,xy,yz⟩

theorem twiceNotOdd (ass : assumptions W P A) (hn : W.r n P.ω) (hm : W.r m P.ω)
    (na : Twice W n a) (mo : Twice W m o) (ao : Next W.r a o) : False := by
  obtain ⟨D,F,nd,gf,f0,fa,stepF⟩ := na
  obtain ⟨B,G,mb,gg,g0,go,stepG⟩ := mo
  suffices ∀ i x j y, graphValue W.r F i x → graphValue W.r G j y →
      Internal.Succ W x y → False from this _ _ _ _ fa go ao
  refine setInduction (zf ass) ?_ ?_
  · repeat' first | refine dgraph _ _ _ | refine dSucc _ _ | apply Reflection.D.all | apply Reflection.D.neg | apply Reflection.D.imp
  intro i ih x j y fx gy xy
  rcases twicePred ass hm mb gg g0 stepG gy with rfl|⟨k,z,t,_,gz,zt,ty⟩
  · exact W.zero _ ((xy _).mpr (.inr rfl))
  obtain rfl := uniquePred (zf ass) xy ty
  rcases twicePred ass hn nd gf f0 stepF fx with rfl|⟨l,u,v,li,fu,uv,vx⟩
  · exact W.zero _ ((zt _).mpr (.inr rfl))
  obtain rfl := uniquePred (zf ass) zt vx
  exact ih l li u k z fu gz uv

theorem stagesOfFinite (ass : assumptions W P A)
    (fin : InternalIteration.Finite W.r P.ω c e) :
    InternalStages.Result W.r P.ω c e :=
  InternalStages.stages W.r (zfc ass) P.ω (omega ass) c e (.inl fin.1) fin.2

theorem extendMap {z w : M} (ass : assumptions W P A)
    (fin : InternalIteration.Finite W.r P.ω c e)
    (p : Map W.r P.ω c z a x y) (q' : Map W.r P.ω c a e y w) :
    Map W.r P.ω c z e x w := by
  have ev := (stagesOfFinite ass fin).evaluated e q'.1.2.1
  exact (ev.compose z a e (.inr rfl) p.1 q'.1 x w).mpr ⟨y,p,q'⟩

namespace Restriction
variable {j k v w : M} (ag : Agrees W.r P.ω c c' n) (jn : Le W.r j n)
include ag jn

omit [Nonempty M] in
theorem imageEq : ImageAt W P c j = ImageAt W P c' j :=
  funext fun _ => funext fun _ => propext ⟨maps ag jn,maps (flip ag) jn⟩

omit [Nonempty M] in
theorem realize (ans : Bool) :
    Realization W P c j L k g w ans → Realization W P c' j L k g w ans := by
  unfold Realization AtStage Carrier
  rw [domEq ag jn,imageEq ag jn]
  exact id

omit [Nonempty M] in
theorem reply : LegalReply W P c j Γ q w → LegalReply W P c' j Γ q w := by
  unfold LegalReply AtStage Carrier
  rw [domEq ag jn,imageEq ag jn]
  exact id

omit [Nonempty M] in
theorem tree : InTree W P c j R q → InTree W P c' j R q := by
  simp only [InTree,imageEq ag jn,imp_self]

omit [Nonempty M] in
theorem sectionAt : Section W P c j k v t g → Section W P c' j k v t g := by
  simp only [Section,domEq ag jn,imageEq ag jn,imp_self]

omit [Nonempty M] in
theorem branch {G' : M} (aj : Next W.r a j) (incl : setIncl W.r G G') :
    Branch W P T c G i a j k t g → Branch W P T c' G' i a j k t g := by
  rintro ⟨zero,nz⟩
  have an := below ag ((aj a).mpr (.inr rfl)) jn
  refine ⟨fun h => ⟨(pad ag an).mp (zero h).1,(zero h).2⟩,?_⟩
  intro h
  obtain ⟨b,l,d,f,y,pr,pa,gv,mp,cut⟩ := nz h
  exact ⟨b,l,d,f,y,pr,(parent ag an).mp pa,gvSub incl gv,maps ag jn mp,cut⟩
end Restriction

omit [Nonempty M] in
theorem boundTrans (bound : InternalIteration.Bound W.r x) : transSet W.r x := by
  obtain ⟨a,d,H,oa,_,_,_,_,top,levels⟩ := bound
  intro y hy z hz
  obtain ⟨i,w,ia,wi,sub⟩ := (levels a x top y).mp hy
  obtain ⟨j,v,ji,vj,sub'⟩ := (levels i w wi z).mp (sub z hz)
  exact (levels a x top z).mpr ⟨j,v,oa.1 i ia j ji,vj,sub'⟩

theorem calculatorTrans {D U v B : M} (ass : assumptions W P A)
    (hn : W.r n P.ω) (cl : Calculation W.r c n v D U)
    (val : graphValue W.r D n B) : transSet W.r B := by
  obtain ⟨hv,⟨d,nd,gd⟩,_,root,steps⟩ := cl
  have F := zf ass
  have fac := omegaOrder W.r F _ (omega ass)
  have hd := succNat ass hn nd
  suffices ∀ i, W.r i d → ∀ T, graphValue W.r D i T → ∀ x, W.r x T →
      ∀ y, W.r y x → W.r y T from this n ((nd _).mpr (.inr rfl)) B val
  refine setInduction F ?_ ?_
  · repeat' first | refine dparam _ _ | refine dgraph _ _ _ | refine Reflection.D.mem _ _ _
                  | apply Reflection.D.all | apply Reflection.D.imp
  intro i ih hi T gt x hx y hy
  rcases (fac.2 i (fac.1 _ hd _ hi)).2.2.1 with z|⟨j,hj,ji⟩
  · obtain rfl := vals gd gt (root i z)
    exact boundTrans hv x hx y hy
  have lt := (ji j).mpr (.inr rfl)
  have jd := (fac.2 d hd).1 _ hi j lt
  have jn : W.r j n := by
    rcases (nd j).mp jd with h|rfl
    · exact h
    obtain rfl := succEq F (k := j) ji nd
    exact (irreflSet F _ hi).elim
  obtain ⟨k,S,C,jk,gs,_,st⟩ := steps j jn
  obtain rfl := succEq F (k := j) ji jk
  obtain rfl := vals gd gt gs
  rcases st with ⟨_,prev,_⟩|⟨b,k,r,g,Q,_,_,_,_,_,_,collapse,cut⟩
  · exact ih j lt jd T prev x hx y hy
  obtain ⟨xv,f,a,nm⟩ := (cut x).mp hx
  obtain ⟨_,_,_,_,_,_,law⟩ := collapse
  exact (cut y).mpr ⟨boundTrans hv _ xv _ hy,(law _ _ _ nm).2 y hy⟩

theorem domainTrans (ass : assumptions W P A)
    (dom : InternalIteration.Domain W.r P.ω c n x) (hy : W.r y x) :
    InternalIteration.Domain W.r P.ω c n y := by
  obtain ⟨nj,v,D,U,T,cl,gt,hx⟩ := dom
  exact ⟨nj,v,D,U,T,cl,gt,calculatorTrans ass nj.1 cl gt _ hx _ hy⟩

theorem carrierPair {U : World (Carrier W P c n)} (ass : assumptions W P A)
    (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) (u v : Carrier W P c n) :
    (U.pair u v).val = W.pair u.val v.val := by
  have two {x y z : Carrier W P c n} (hz : twoSet U.r x y z) :
      twoSet W.r x.val y.val z.val := by
    intro a
    constructor
    · intro ha
      let w : Carrier W P c n := ⟨a,domainTrans ass z.property ha⟩
      exact ((hz w).mp ((rel _ _).mpr ha)).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (rel x z).mp ((hz _).mpr (.inl rfl))
    exact (rel y z).mp ((hz _).mpr (.inr rfl))
  obtain ⟨a,ha,b,hb,h⟩ := U.pairs u v
  exact (pairExists W.r (zf ass) _ _).unique ⟨_,two ha,_,two hb,two h⟩ (W.pairs _ _)

variable {w k v C s' q' G' : M}

theorem nodeLe (ass : assumptions W P A) (fin : InternalIteration.Finite W.r P.ω c e)
    (nd : Node W.r P.ω c n) : Le W.r n e := by
  have fac := omegaOrder W.r (zf ass) _ (omega ass)
  rcases nd.2 with z|⟨i,x,h,g⟩
  · rcases (fac.2 n nd.1).2.2.2.1 e fin.1 with r|r|r
    · exact (z e r).elim
    · exact .inr r.symm
    exact .inl r
  have ie := (fin.2.2.1.1.1 i).mpr ⟨x,g⟩
  exact (agreement (c := c) (c' := c) ass fin.1 (fun _ _ _ => Iff.rfl)).succ _ _ ie nd.1 h

omit [Nonempty M] in
theorem extendPosition (pos : Position W P T s i k v t) (sub : setIncl W.r s s') :
    Position W P T s' i k v t :=
  ⟨pos.1,pos.2.1,pos.2.2.1,pos.2.2.2.1,pos.2.2.2.2.1,fun z h => sub _ (pos.2.2.2.2.2 z h)⟩

/-- Old histories continue to hold. The only new even node that must
be considered for fixation is e. -/
theorem retainHistory (ass : assumptions W P A)
    (pre : Prefix W P T L R Γ n s c a q G)
    (ao : Next W.r a o) (oe : Next W.r o e)
    (ag : Restriction.Agrees W.r P.ω c C a)
    (fin : InternalIteration.Finite W.r P.ω C e)
    (ret : ReturnEdge W P C n a o e q κ r w τ)
    (ss : setIncl W.r s s') (qq : setIncl W.r q q') (gg : setIncl W.r G G')
    (hi : W.r i n) : History W P T L R Γ s' C q' G' i := by
  obtain ⟨hn,_,tw,old,_,_,_,⟨Y,mp,_⟩,hist⟩ := pre
  obtain ⟨u,l,z,k,v,t,g,x,w₀,m,τ₀,d,p,K,σ,f,ti,ul,lz,pos,gG,gs,gq,pack,cut,tree,sec,
    branch,real,⟨b,ac,hb,hb'⟩,above,legal,fix⟩ := hist i hi
  obtain ⟨hv,hy,hz,gv,rest⟩ := ac
  have la := (old.2.2.1.1.1 l).mpr ⟨hv,gv⟩
  have za := ag.succ l z la (by
    obtain ⟨U,ne,_,H,_,D,J,Q,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := legal
    exact Q.property.1.1) lz
  have ua := ag.ord l la _ ((ul u).mpr (.inr rfl))
  refine ⟨u,l,z,k,v,t,g,x,w₀,m,τ₀,d,p,K,σ,f,ti,ul,lz,extendPosition pos ss,
    gvSub gg gG,gvSub ss gs,gvSub qq gq,pack,⟨cut.1,fun _ h => qq _ (cut.2 _ h)⟩,
    Restriction.tree ag (.inl ua) tree,Restriction.sectionAt ag (.inl la) sec,
    Restriction.branch ag (.inl la) ul gg branch,
    Restriction.realize ag (.inl la) true real,
    ⟨b,(Restriction.active ag la).mp ⟨hv,hy,hz,gv,rest⟩,hb,hb'⟩,
    above,Restriction.reply ag za legal,?_⟩
  intro j y hj ty nd zy
  rcases nodeLe ass fin nd with ye|rfl
  · have ya : Le W.r y a := by
      rcases (oe y).mp ye with yo|eq
      · exact (ao y).mp yo
      subst y
      exact (twiceNotOdd ass hn hj tw ty ao).elim
    exact Restriction.maps ag ya (fix j y hj ty (Restriction.node (Restriction.flip ag) ya nd) zy)
  obtain ⟨b',ρ',f',_,_,_,par,edge,_,_,_,_,_,_,_,_,fixed,_⟩ := ret
  have nz : n ≠ W.num 0 := fun eq => W.zero i (eq ▸ hi)
  obtain rfl := par nz
  have prior := Restriction.maps ag (.inr rfl) (fix n _ hn tw mp.1.2.1 za)
  exact extendMap ass fin prior (fixed i x w₀ hi gq)

theorem lastHistory (ass : assumptions W P A)
    (pre : Prefix W P T L R Γ n s c a q G)
    (ao : Next W.r a o) (oe : Next W.r o e)
    (ag : Restriction.Agrees W.r P.ω c C a) (ag' : Restriction.Agrees W.r P.ω c' C o)
    (fin : InternalIteration.Finite W.r P.ω C e)
    (pos : Position W P T s n k v t) (sec : Section W P c' o k v t g)
    (br : Branch W P T c' G n a o k t g)
    (real : Realization W P c' o L k g w true)
    (ret : ReturnEdge W P C n a o e q κ r w τ)
    (leg : LegalReply W P C e Γ q w)
    (ss : Append W n m s x s') (qq : Append W n m q (W.pair x w) q')
    (gg : Append W n m G g G') :
    History W P T L R Γ s' C q' G' n := by
  obtain ⟨b,ρ,f,K,y,b0,bn,ac,_,_,gap,_,_,_,_,_,_,_,_,
    U,ne,rel,H,_,l,M',D,d,_,_,dt,_,_,dw,_⟩ := ret
  have pack : w = Internal.pack W M'.val τ d.val := by
    rw [← dw,← dt]
    unfold Internal.pack
    rw [carrierPair ass rel,carrierPair ass rel]
  have dom : InternalIteration.Domain W.r P.ω C e w := dw ▸ (Internal.pack U M' D d).property
  refine ⟨a,o,e,k,v,t,g,x,w,M'.val,τ,d.val,q,κ,ρ,f,pre.2.2.1,ao,oe,
    extendPosition pos ss.1.2,gg.2.2,ss.2.2,qq.2.2,pack,qq.1,
    Restriction.tree ag (.inr rfl) pre.2.2.2.2.2.2.2.1,
    Restriction.sectionAt ag' (.inr rfl) sec,
    Restriction.branch ag' (.inr rfl) ao gg.1.2 br,
    Restriction.realize ag' (.inr rfl) true real,⟨b,ac,b0,bn⟩,gap,leg,?_⟩
  intro j z _ _ nd ez
  rcases nodeLe ass fin nd with ze|rfl
  · rcases ez with h|rfl
    · exact (irreflSet (zf ass) e (((omegaOrder W.r (zf ass) _ (omega ass)).2 e fin.1).1 _ ze _ h)).elim
    exact (irreflSet (zf ass) _ ze).elim
  have ev := (stagesOfFinite ass fin).evaluated z dom.1
  exact (ev.identity z (.inr rfl) w w).mpr ⟨dom,rfl⟩

namespace CarrierFacts
variable {U V : World (Carrier W P c n)}
  (ass : assumptions W P A) (rel : ∀ x y, U.r x y ↔ W.r x.val y.val)
include ass

theorem components (xy : InternalIteration.Domain W.r P.ω c n (W.pair x y)) :
    InternalIteration.Domain W.r P.ω c n x ∧ InternalIteration.Domain W.r P.ω c n y := by
  obtain ⟨_,_,t,ht,h⟩ := W.pairs x y
  have dom := domainTrans ass xy ((h _).mpr (.inr rfl))
  exact ⟨domainTrans ass dom ((ht _).mpr (.inl rfl)),domainTrans ass dom ((ht _).mpr (.inr rfl))⟩

include rel

theorem zero : (U.num 0).val = W.num 0 := by
  apply setExt (zf ass)
  intro t
  refine iff_of_false (fun h => ?_) (W.zero t)
  exact U.zero ⟨t,domainTrans ass (U.num 0).property h⟩ ((rel _ _).mpr h)

theorem succ {u v : Carrier W P c n} (s : Internal.Succ U u v) :
    Internal.Succ W u.val v.val := by
  intro z
  constructor
  · intro h
    let t : Carrier W P c n := ⟨z,domainTrans ass v.property h⟩
    exact ((s t).mp ((rel _ _).mpr h)).imp ((rel _ _).mp) (congrArg Subtype.val)
  rintro (h|rfl)
  · let t : Carrier W P c n := ⟨z,domainTrans ass u.property h⟩
    exact (rel t v).mp ((s _).mpr (.inl ((rel _ _).mpr h)))
  exact (rel u v).mp ((s _).mpr (.inr rfl))

theorem num (i : ℕ) : (U.num i).val = W.num i := by
  induction i with
  | zero => exact zero ass rel
  | succ i ih =>
    have step := succ ass rel (u := U.num i) (v := U.num (i+1)) (U.succ i)
    rw [ih] at step
    exact succEq (zf ass) step (W.succ i)

theorem unique (rel' : ∀ x y, V.r x y ↔ W.r x.val y.val) : U = V := by
  have er : U.r = V.r := funext fun x => funext fun y => propext ((rel x y).trans (rel' x y).symm)
  have ep : U.pair = V.pair := funext fun x => funext fun y => Subtype.ext
    ((carrierPair ass rel x y).trans (carrierPair ass rel' x y).symm)
  have en : U.num = V.num := funext fun i => Subtype.ext ((num ass rel i).trans (num ass rel' i).symm)
  cases U
  cases V
  cases er
  cases ep
  cases en
  rfl

theorem triple (g : Carrier W P c n) {x y z : M}
    (h : W.r (W.pair x (W.pair y z)) g.val) :
    ∃ a b d : Carrier W P c n, a.val = x ∧ b.val = y ∧ d.val = z ∧
      U.r (U.pair a (U.pair b d)) g := by
  obtain ⟨hx,yz⟩ := components ass (domainTrans ass g.property h)
  obtain ⟨hy,hz⟩ := components ass yz
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,rfl,rfl,rfl,(rel _ _).mpr ?_⟩
  rwa [carrierPair ass rel,carrierPair ass rel]

theorem tripleUp {g a b d : Carrier W P c n} (h : U.r (U.pair a (U.pair b d)) g) :
    W.r (W.pair a.val (W.pair b.val d.val)) g.val := by
  simpa only [carrierPair ass rel] using (rel _ _).mp h

theorem vec {l p : Carrier W P c n} (v : Internal.Vec U l p) :
    Internal.Vec W l.val p.val := by
  obtain ⟨g,start,rule⟩ := v
  refine ⟨g.val,?_,?_⟩
  · rw [← zero ass rel]
    exact tripleUp ass rel start
  intro x y z h
  obtain ⟨a,b,d,rfl,rfl,rfl,h'⟩ := triple ass rel g h
  rcases rule _ _ _ h' with ⟨rfl,rfl⟩|⟨i,u,v,ia,rfl,step⟩
  · exact .inl ⟨zero ass rel,zero ass rel⟩
  exact .inr ⟨_,_,_,succ ass rel ia,carrierPair ass rel _ _,
    by rw [← zero ass rel]; exact tripleUp ass rel step⟩

theorem get {l p v : Carrier W P c n} (h : Internal.Get U p l v) :
    Internal.Get W p.val l.val v.val := by
  obtain ⟨g,start,rule⟩ := h
  refine ⟨g.val,tripleUp ass rel start,?_⟩
  intro x y z h
  obtain ⟨a,b,d,rfl,rfl,rfl,h'⟩ := triple ass rel g h
  obtain ⟨u,v,rfl,step⟩ := rule _ _ _ h'
  refine ⟨_,_,carrierPair ass rel _ _,?_⟩
  rcases step with ⟨rfl,rfl⟩|⟨i,ib,next⟩
  · exact .inl ⟨zero ass rel,rfl⟩
  exact .inr ⟨_,succ ass rel ib,tripleUp ass rel next⟩

theorem flatUniqueAt {l m k b r s : Carrier W P c n}
    (hl : Internal.NatCode W l.val) (fl : flat U m k b l r) (fl' : flat U m k b l s) : r = s := by
  obtain ⟨_,p,ip,rp⟩ := fl
  obtain ⟨_,q,iq,sq⟩ := fl'
  have eq : p = q := by
    apply Subtype.ext
    apply vecExt (zf ass) hl (vec ass rel ip.1.2.2.1) (vec ass rel iq.1.2.2.1)
    intro i hi
    let a : Carrier W P c n := ⟨i,domainTrans ass l.property hi⟩
    have ha := (rel a l).mpr hi
    exact ⟨_,get ass rel (ip.2 a ha),get ass rel (iq.2 a ha)⟩
  subst q
  apply Subtype.ext
  apply setExt (zf ass)
  intro i
  have eqv (a) := (rel a r).symm.trans ((Set.ext_iff.mp (rp.trans sq.symm) a).trans (rel a s))
  exact ⟨fun h => (eqv ⟨i,domainTrans ass r.property h⟩).mp h,
    fun h => (eqv ⟨i,domainTrans ass s.property h⟩).mpr h⟩
end CarrierFacts

namespace SelectionProof
open InternalRecordTests

theorem mapUnique (ass : assumptions W P A)
    (table : InternalEvaluation.Table W.r P.ω c n)
    (jn : Le W.r j n) (h : Map W.r P.ω c i j x y) (h' : Map W.r P.ω c i j x w) : y = w := by
  let p := W.pair (W.num 2) (W.pair i (W.pair j x))
  obtain ⟨B,hB⟩ := adjoin (zf ass) (W.num 0) p
  obtain ⟨d,F,gr,spec⟩ := table B
  have read : ∀ v, Map W.r P.ω c i j x v → graphValue W.r F p v := by
    intro v h
    exact (spec _ _).mpr ⟨(hB _).mpr (.inl rfl),W.num 0,W.num 1,W.num 2,_,W.zero,W.succ 0,
      W.succ 1,.inr (.inr ⟨W.pairs _ _,i,j,x,_,jn,W.pairs _ _,W.pairs _ _,h⟩)⟩
  exact vals gr (read _ h) (read _ h')

theorem requestImage (ass : assumptions W P A) (ask : Asked W P c a Γ q k u₀ κ r) :
    ∃ J, ImageAt W P c a Γ J ∧ W.r (W.pair q u₀) J := by
  obtain ⟨U,_,rel,H,_,J,Q,K,l,m,b,d,z,im,eq,_,_,_,_,⟨t,ht,pt⟩,pack,_⟩ := ask
  -- The pair witnessing the graph value is unique already in ambient coordinates.
  have two {x y z : Carrier W P c a} (h : twoSet U.r x y z) :
      twoSet W.r x.val y.val z.val := by
    intro v
    constructor
    · intro hv
      let w : Carrier W P c a := ⟨v,domainTrans ass z.property hv⟩
      exact ((h w).mp ((rel _ _).mpr hv)).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (rel x z).mp ((h x).mpr (.inl rfl))
    exact (rel y z).mp ((h y).mpr (.inr rfl))
  obtain ⟨s,hs,v,hv,pt⟩ := pt
  have et := (pairExists W.r (zf ass) Q.val (Internal.pack U m d b).val).unique
    (show kuratowski W.r _ _ t.val from ⟨_,two hs,_,two hv,two pt⟩) (W.pairs _ _)
  exact ⟨J.val,im,by rw [← eq,← pack,← et]; exact (rel _ _).mp ht⟩

theorem requestFields {k' κ' r' : M} (ass : assumptions W P A)
    (hk : W.r k P.ω) (ask : Asked W P c a Γ q k u₀ κ r)
    (ask' : Asked W P c a Γ q k' u₀ κ' r') : κ = κ' ∧ r = r' := by
  obtain ⟨U,_,rel,H,_,J,Q,K,l,m,b,d,z,_,_,ek,kl,lm,ed,_,pack,fl,ez,_⟩ := ask
  obtain ⟨V,_,rel',H',_,J',Q',K',l',m',b',d',z',_,_,_,_,lm',ed',_,pack',fl',ez',_⟩ := ask'
  obtain rfl := CarrierFacts.unique ass rel rel'
  have eq := pack.trans pack'.symm
  simp only [Internal.pack,carrierPair ass rel,pairEq] at eq
  obtain ⟨hd,hm,hb⟩ := eq
  obtain rfl := Subtype.ext hd
  obtain rfl := Subtype.ext hm
  obtain rfl := Subtype.ext hb
  have ll := uniquePred (zf ass) (CarrierFacts.succ ass rel lm) (CarrierFacts.succ ass rel lm')
  obtain rfl := Subtype.ext ll
  have hl := natural ass (succNat ass (ek.symm ▸ hk) (CarrierFacts.succ ass rel kl))
  obtain rfl := CarrierFacts.flatUniqueAt ass rel hl fl fl'
  exact ⟨ed.symm.trans ed',ez.symm.trans ez'⟩

end SelectionProof

namespace SelectionProof
open InternalRecordTests
def Tail (W : World M) (P : Data M) (T L R Γ x u v : M) : Prop :=
  ∃ h i j d o g z, InternalOddRound.Step W P T L R Γ x h ∧
    h = W.pair d i ∧ i = W.pair o j ∧ j = W.pair g v ∧ v = W.pair u z

theorem dTail (F : modelsZF W.r) (form : Def₂ W.r (InternalOddRound.Step W P T L R Γ))
    {α : Type} (x u v : α) :
    D W.r (fun s => Tail W P T L R Γ (s x) (s u) (s v)) := by
  unfold Tail
  repeat' first | refine form _ _ | refine dpair F _ _ _ | apply D.ex | apply D.and

omit [Nonempty M] in
theorem tailAsked (h : Tail W P T L R Γ (key W n s c a q G) u₀ v) :
    ∃ k κ r, W.r k P.ω ∧ Asked W P c a Γ q k u₀ κ r ∧ v = W.pair u₀ (W.pair κ r) := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,eq,eq',_,ext⟩,rfl,rfl,rfl,rfl⟩ := h
  simp only [key,output,pairEq] at eq eq'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq'
  obtain ⟨_,_,_,_,_,_,k,v,t,pos,ask,_⟩ := ext
  exact ⟨_,_,_,pos.2.2.1,ask,rfl⟩

theorem tailFunctional (ass : assumptions W P A)
    (h : Tail W P T L R Γ (key W n s c a q G) u₀ v)
    (h' : Tail W P T L R Γ (key W n s c a q G) u₀ w) : v = w := by
  obtain ⟨k,κ,r,hk,ask,rfl⟩ := tailAsked h
  obtain ⟨k',κ',r',_,ask',rfl⟩ := tailAsked h'
  obtain ⟨rfl,rfl⟩ := requestFields ass hk ask ask'
  rfl

theorem requestBound (ass : assumptions W P A)
    (step : InternalOddRound.Step W P T L R Γ x y) :
    ∃ B, ∀ u v, Tail W P T L R Γ x u v → W.r u B := by
  obtain ⟨n,s,c,a,q,G,d,o,g,u,κ,r,rfl,_,_,ext⟩ := step
  obtain ⟨ao,_,stable,_,_,table,k,t,z,_,ask,_⟩ := ext
  obtain ⟨J,im,_⟩ := requestImage ass ask
  obtain ⟨l,K,cl,mem,_⟩ := box (zf ass) J J J
  refine ⟨K,fun u v h => ?_⟩
  obtain ⟨_,_,_,_,ask',_⟩ := tailAsked h
  obtain ⟨J',im',gv⟩ := requestImage ass ask'
  have tr := fun (b : M) (hb : ImageAt W P c a Γ b) =>
    ((stable.1 a (.inr rfl)).2.2 _ hb.1.2.2.1).2 Γ b |>.mp hb
  obtain rfl := mapUnique ass table (.inl ((ao a).mpr (.inr rfl))) (tr _ im) (tr _ im')
  exact (parts cl (cl.trans _ mem _ gv)).2

end SelectionProof

namespace SelectionProof
open InternalRecordTests
theorem collectRank {B : M} {S : M → M → Prop} (F : modelsZF W.r) (form : Def₂ W.r S)
    (bounded : ∀ x, W.r x B → ∃ K, ∀ v, S x v → W.r v K) :
    ∃ K, ∀ x, W.r x B → ∀ v, S x v → W.r v K := by
  let P := fun x l => ∀ v, S x v → inV W v l
  have dp : Def₂ W.r P := by
    intro α x l
    exact D.all ((form (some x) none).imp (dInV F none (some l)))
  have ex (x) (hx : W.r x B) : ∃ l, isOrdSet W.r l ∧ P x l := by
    obtain ⟨A,ha⟩ := bounded x hx
    obtain ⟨l,K,C,a,_⟩ := box F A A A
    exact ⟨l,ord ((C.level _).mpr a).1,fun v hv => (C.level _).mpr (C.trans _ a _ (ha v hv))⟩
  obtain ⟨l,ol,hl⟩ := Reflection.collect F B dp ex (by
    intro x hx a b oa ob ab ha v hv
    exact inVMono F (asOrd.mpr ob) ab (ha v hv))
  obtain ⟨L,dL,lt⟩ := Uniform.largerDomain F (asOrd.mpr ol)
  obtain ⟨K,C⟩ := closedLevel F dL
  exact ⟨K,fun x hx v hv => (C.level _).mp (inVMono F dL.1 lt (hl x hx v hv))⟩

theorem tailBound (ass : assumptions W P A)
    (form : Def₂ W.r (InternalOddRound.Step W P T L R Γ))
    (step : InternalOddRound.Step W P T L R Γ x y) :
    ∃ K, ∀ v, (∃ u, Tail W P T L R Γ x u v) → W.r v K := by
  have F := zf ass
  obtain ⟨B,hB⟩ := requestBound ass step
  obtain ⟨n,s,c,a,q,G,_,_,_,_,_,_,rfl,_⟩ := step
  let S := Tail W P T L R Γ (key W n s c a q G)
  have ds : Def₂ W.r S := by
    intro α i j
    exact (dTail F form (0 : Fin 3) 1 2).sub ![.inr (key W n s c a q G),.inl i,.inl j]
  obtain ⟨K,hK⟩ := collectRank (B := B) F ds (by
    intro u _
    by_cases ex : ∃ v, S u v
    · obtain ⟨v,hv⟩ := ex
      obtain ⟨_,K,_,mem,_⟩ := box F v v v
      exact ⟨K,fun z hz => (tailFunctional ass hv hz) ▸ mem⟩
    exact ⟨B,fun z hz => (ex ⟨z,hz⟩).elim⟩)
  exact ⟨K,fun v ⟨u,h⟩ => hK u (hB u v h) v h⟩

theorem allTails (ass : assumptions W P A) (sel : InternalOddRound.Selection W P T L R Γ) :
    ∃ D K, (∀ x, W.r x D ↔ ∃ y, InternalOddRound.Step W P T L R Γ x y) ∧
    ∀ x u v, Tail W P T L R Γ x u v → W.r v K := by
  obtain ⟨form,_,_,B,_,_,_,_,dom,_⟩ := sel
  have F := zf ass
  let S := fun x v => ∃ u, Tail W P T L R Γ x u v
  have ds : Def₂ W.r S := fun i j => D.ex (dTail F form (some i) none (some j))
  obtain ⟨K,hK⟩ := collectRank (B := B) F ds (by
    intro x hx
    obtain ⟨y,step⟩ := (dom x).mp hx
    exact tailBound ass form step)
  exact ⟨B,K,dom,fun x u v h =>
    hK x ((dom x).mpr (by obtain ⟨y,_,_,_,_,_,_,step,_⟩ := h; exact ⟨y,step⟩)) v ⟨u,h⟩⟩

end SelectionProof

namespace SelectionProof
open InternalRecordTests

/-- Every successful input is bounded, even if it was not the odd output
chosen by the selector. Recover the diagram and witness from a completed
prefix, and the request fields from the two collections above. -/
theorem inputBound {L₁ : M}
    (ass : assumptions W P A) (dh : Defined W H) (ls : listing W P T)
    (tops : indiscernibles W P H L L₁) (tree : construction W P H T L L₁ R Γ) (J : M) :
    ∃ B, ∀ x y, InternalEvenRound.Step W P T L J R Γ x y → W.r x B := by
  have F := zf ass
  obtain ⟨_,extend,sel⟩ := InternalOddRound.extend W P A H T L L₁ R Γ ass dh ls tops tree
  obtain ⟨B,K,dom,tails⟩ := allTails ass sel
  obtain ⟨l,U,cl,hB,hK,_⟩ := box F B K K
  obtain ⟨V,pow⟩ := (powerSetSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) U
  obtain ⟨_,Z,cz,uz,vz,_⟩ := box F U V V
  refine ⟨Z,?_⟩
  rintro x y ⟨n,s,c,a,q,G,d,o,g,u,k,r,C,e,w,rfl,_,pre,ext,done⟩
  have step : InternalOddRound.Step W P T L R Γ (key W n s c a q G) (output W d o g u k r) :=
    ⟨n,s,c,a,q,G,d,o,g,u,k,r,rfl,rfl,pre,ext⟩
  have small := cl.trans _ hB _ ((dom _).mpr ⟨_,step⟩)
  have hv := tails (key W n s c a q G) u (W.pair u (W.pair k r))
    ⟨_,_,_,_,_,_,_,step,rfl,rfl,rfl,rfl⟩
  obtain ⟨oe,same,_,_,_,_,_,_,_,_,m,G',_,_,_,_,_,_,_,gg,append⟩ := done
  obtain ⟨x,hx⟩ := ass.2.2.1
  obtain ⟨s',q',_,_,next⟩ := append x hx
  obtain ⟨d',o',g',u',k',r',ext'⟩ := extend _ _ _ _ _ _ next
  have keymem : W.r (key W m s' C e q' G') U :=
    cl.trans _ hB _ ((dom _).mpr ⟨_,m,s',C,e,q',G',d',o',g',u',k',r',rfl,rfl,next,ext'⟩)
  have tail := (parts cl (parts cl keymem).2).2
  have hc := (parts cl tail).1
  have he := (parts cl (parts cl tail).2).1
  have hg := (parts cl (parts cl (parts cl tail).2).2).2
  have ho := cl.trans _ he o ((oe o).mpr (.inr rfl))
  have sub : setIncl W.r d C := graphSub F ext.2.2.2.1.2.2.1
    (fun i hi y hy => (same i hi y).mp hy)
  have hd := (pow d).mpr (fun z hz => cl.trans C hc z (sub z hz))
  have ng := (TypeArchive.readGraphValue (A := W) F G' n g).mp gg.2.2
  have gmem := (parts cl (cl.trans _ hg _ ng)).2
  exact cz.pair (cz.trans _ uz _ small) (cz.pair (cz.trans _ vz _ hd)
    (cz.pair (cz.trans _ uz _ ho) (cz.pair (cz.trans _ uz _ gmem)
      (cz.trans _ uz _ (cl.trans _ hK _ hv)))))

theorem selection {L₁ : M}
    (ass : assumptions W P A) (dh : Defined W H) (ls : listing W P T)
    (tops : indiscernibles W P H L L₁) (tree : construction W P H T L L₁ R Γ)
    (form : Def₂ W.r (InternalEvenRound.Step W P T L J R Γ)) :
    InternalEvenRound.Selection W P T L J R Γ :=
  collectChoices ass form (inputBound ass dh ls tops tree J)
end SelectionProof

/-- Once the one-step response belongs to the image tree, the entire
history invariant follows for every choice of the next input. -/
theorem completeRound (ass : assumptions W P A)
    (pre : Prefix W P T L R Γ n s c a q G)
    (ao : Next W.r a o) (same : InternalEvaluation.Same W.r c c' a)
    (odd : InternalIteration.Finite W.r P.ω c' o)
    (pos : Position W P T s n k v t) (sec : Section W P c' o k v t g)
    (br : Branch W P T c' G n a o k t g)
    (real : Realization W P c' o L k g w true)
    (sw : Switch W P c' o L J u₀ κ r w τ) (small : inV W w P.δ)
    (oe : Next W.r o e) (same' : InternalEvaluation.Same W.r c' C o)
    (fin : InternalIteration.Finite W.r P.ω C e) (bd : Bounds W P C e)
    (ret : ReturnEdge W P C n a o e q κ r w τ)
    (leg : LegalReply W P C e Γ q w)
    (enter : ∀ m x q', Next W.r n m → W.r x P.X →
      Append W n m q (W.pair x w) q' → InTree W P C e R q') :
    Completion W P T L J R Γ n s a q G c' o g u₀ κ r C e w := by
  have ag' := agreement ass odd.1 same'
  have ag := agreement (c := c) (c' := C) ass pre.2.2.2.1.1 (fun i ia z =>
    (same i ia z).trans (same' i ((ao i).mpr (.inl ia)) z))
  obtain ⟨m,G',nm,hm,tw,gg,append⟩ := appendRound ass pre ao oe g w
  refine ⟨oe,same',ag'.stable,fin,bd,(stagesOfFinite ass fin).table,
    k,v,t,τ,m,G',pos,real,sw,small,ret,leg,nm,gg,?_⟩
  intro x hx
  obtain ⟨s',q',ss,seq,qq⟩ := append x hx
  refine ⟨s',q',ss,qq,hm,seq,tw,fin,bd,qq.2.1,gg.2.1,enter m x q' nm hx qq,?_⟩
  intro i hi
  rcases (nm i).mp hi with h|rfl
  · exact retainHistory ass pre ao oe ag fin ret ss.1.2 qq.1.2 gg.1.2 h
  exact lastHistory ass pre ao oe ag ag' fin pos sec br real ret leg ss qq gg

theorem shrinkLevel (dk : TypeRecords.Domain W κ) (h : inV W x κ) :
    ∃ b, W.r b κ ∧ inV W x b := by
  obtain ⟨_,t,f,xt,g,tr,step,l,v,lt⟩ := h
  obtain ⟨b,lb,bk⟩ := dk.2.2 l lt
  exact ⟨b,bk,asOrd.mpr (ordMember (ord dk.1) bk),t,f,xt,g,tr,step,l,v,lb⟩

/-- An internally finite graph of small values is small. The common
rank bound is built by internal induction, including nonstandard n. -/
theorem finiteGraphSmall (ass : assumptions W P A) (hn : W.r n P.ω)
    (dk : TypeRecords.Domain W κ) (gq : graphOn W.r q n)
    (small : ∀ i y, graphValue W.r q i y → inV W y κ) : inV W q κ := by
  have F := zf ass
  obtain ⟨K,cl⟩ := closedLevel F dk
  have pairs (i y) (gy : graphValue W.r q i y) : inV W (W.pair i y) κ :=
    (cl.level _).mpr (cl.pair (cl.trans _ (cl.nat (natural ass hn)) i ((gq.1.1 i).mpr ⟨y,gy⟩))
      ((cl.level _).mp (small i y gy)))
  let covered := fun j b => ∀ i, W.r i j → ∀ y, graphValue W.r q i y → inV W (W.pair i y) b
  have dcovered {α : Type} (j b : α) : D W.r (fun s => covered (s j) (s b)) := by
    have d {β : Type} (i y a : β) : D W.r (fun s => inV W (W.pair (s i) (s y)) (s a)) := by
      have d' : D W.r (fun s : β → M => ∃ t, t = W.pair (s i) (s y) ∧ inV W t (s a)) :=
        D.ex ((dpair F (some i) (some y) none).and (dInV F none (some a)))
      exact d'.cong fun _ => by simp
    unfold covered
    repeat' first | refine d _ _ _ | refine dgraph _ _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp
  obtain ⟨m,hm,nm⟩ := (omega ass).1.2 n hn
  have all : ∀ j, W.r j m → ∃ b, W.r b κ ∧ covered j b := by
    refine setInduction F ?_ ?_
    · exact (dparam () m).imp (D.ex ((dparam none κ).and (dcovered (some ()) none)))
    intro j ih jm
    have fac := omegaOrder W.r F _ (omega ass)
    rcases (fac.2 j (fac.1 _ hm _ jm)).2.2.1 with z|⟨i,_,ij⟩
    · obtain ⟨o,_,ok⟩ := dk.2.1
      exact ⟨o,ok,fun a h => (z _ h).elim⟩
    have lt := (ij i).mpr (.inr rfl)
    have im := (fac.2 _ hm).1 _ jm _ lt
    obtain ⟨b,bk,old⟩ := ih i lt im
    have hi : W.r i n := by
      rcases (nm _).mp im with h|rfl
      · exact h
      obtain rfl := succEq F (k := i) ij nm
      exact (irreflSet F _ jm).elim
    obtain ⟨y,gy⟩ := (gq.1.1 i).mp hi
    obtain ⟨a,ak,new⟩ := shrinkLevel dk (pairs _ _ gy)
    have ob := ordMember (ord dk.1) bk
    have oa := ordMember (ord dk.1) ak
    have larger : ∃ l, W.r l κ ∧ covered i l ∧ inV W (W.pair i y) l := by
      rcases (ordinalComparison W.r F a b oa ob).1 with h|rfl|h
      · exact ⟨b,bk,old,inVMono F (asOrd.mpr ob) h new⟩
      · exact ⟨a,ak,old,new⟩
      exact ⟨a,ak,fun t ht v hv => inVMono F new.1 h (old t ht v hv),new⟩
    obtain ⟨l,lk,old',new'⟩ := larger
    refine ⟨l,lk,fun t ht v hv => ?_⟩
    rcases (ij _).mp ht with h|rfl
    · exact old' t h v hv
    rwa [vals gq hv gy]
  obtain ⟨b,bk,cov⟩ := all n ((nm n).mpr (.inr rfl))
  apply buildV F dk.1 bk
  intro z hz
  obtain ⟨i,hi,y,py⟩ := gq.2 _ hz
  have h := cov i hi y ⟨z,hz,py⟩
  rwa [(pairExists W.r F _ _).unique py (W.pairs _ _)]

/-- The request at a node dominates every previous response, including
responses in branches of the listing unrelated to the current question. -/
theorem requestBoundsNode {L₁ : M} (ass : assumptions W P A)
    (tree : construction W P H T L L₁ R Γ)
    (mem : W.r q R) (gq : graphOn W.r q n)
    (ask : graphValue W.r Γ q (Internal.pack W m κ b)) : inV W q κ := by
  obtain ⟨_,_,tr,_,gr,rule⟩ := tree
  obtain ⟨j,hj,gj,entries⟩ := tr.1 q mem
  have F := zf ass
  obtain rfl := graphDomain F gq gj
  obtain ⟨k,s,t,l,m',k',b',r,_,_,_,_,gv,req,_,_,trans,_⟩ := rule q n mem gq
  have eq := vals gr ask gv
  simp only [Internal.pack,pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have ad := requestAdmissible F req
  have dk := ad.1.2.1
  have bd : bounds W P := ass.2.2.2.2.2.2.2.2.2
  obtain ⟨z,zt,xz,_⟩ := bd.2.2.2.2.2.2
  have xk := inVMono F dk.1 ad.2.2.1 (inVMono F bd.2.2.1 zt xz)
  obtain ⟨K,cl⟩ := closedLevel F dk
  obtain ⟨_,U,cu,hq,_⟩ := InternalRecordTests.box F q q q
  have seq : Omega.finiteSeq W.r U n q := by
    refine ⟨gq,fun i y gy => ?_⟩
    exact (InternalRecordTests.parts cu (cu.trans _ hq _
      ((TypeArchive.readGraphValue (A := W) F q i y).mp gy))).2
  apply finiteGraphSmall ass hj dk gq
  intro i y gy
  have hn := (gq.1.1 i).mpr ⟨y,gy⟩
  obtain ⟨a,w,ax,_,py⟩ := entries _ _ gy
  obtain rfl := (pairExists W.r F _ _).unique py (W.pairs a w)
  obtain ⟨p,cp⟩ := getCut ass hj seq hn
  have pr := tr.2 q mem n gq i hn p cp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,gp,_,_,_,_,_,ext⟩ := rule p i pr cp.1
  have fac := omegaOrder W.r F _ (omega ass)
  obtain ⟨j,_,ij,gap⟩ := (fac.2 i (fac.1 _ hj _ hn)).2.2.2.2
  obtain ⟨v,cv,vr⟩ : ∃ v, Homogeneity.cut W.r q j v ∧ W.r v R := by
    rcases (gap n hj).mp hn with rfl|lt
    · exact ⟨q,⟨gq,fun _ h => h⟩,mem⟩
    obtain ⟨v,cv⟩ := getCut ass hj seq lt
    exact ⟨v,cv,tr.2 q mem n gq j lt v cv⟩
  have sub : Homogeneity.cut W.r v i p := by
    refine ⟨cp.1,graphSub F cp.1 ?_⟩
    intro d hd u gu
    obtain ⟨y,hy⟩ := (cv.1.1.1 d).mp ((ij _).mpr (.inl hd))
    rwa [vals gq (gvSub cp.2 gu) (gvSub cv.2 hy)]
  have vi : graphValue W.r v i (W.pair a w) := by
    obtain ⟨y,hy⟩ := (cv.1.1.1 i).mp ((ij _).mpr (.inr rfl))
    rwa [vals gq gy (gvSub cv.2 hy)]
  obtain ⟨_,σ,e,rfl,reply⟩ := (ext j v a w ij sub cv.1 vi).mp vr
  obtain ⟨d,dd,sd,dk'⟩ := ((trans (fun eq => W.zero i (eq ▸ hn))).1
    i p _ a _ _ _ σ e hn cp gp gy).2
  have small := (ranks W (zfc ass) _ _ _ reply.1.1).2 d dd sd
  exact (cl.level _).mpr (cl.pair ((cl.level _).mp (down F xk ax))
    ((cl.level _).mp (inVMono F dk.1 dk' small)))

theorem fixesPrefix
    (ass : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (oe : Next W.r o e) (same' : InternalEvaluation.Same W.r c' C o)
    (fin : InternalIteration.Finite W.r P.ω C e) (bd : Bounds W P C e)
    (ac : Active W.r C o b κ ρ f)
    (b0 : n = W.num 0 → b = o) (bn : n ≠ W.num 0 → b = a)
    (small : inV W q κ) :
    Map W.r P.ω C a e q q ∧
    ∀ i x v, W.r i n → graphValue W.r q i (W.pair x v) → Map W.r P.ω C a e v v := by
  obtain ⟨ao,same,_,odd,_,_,_,_,_,_,_,_,_,_,pad,_⟩ := ext
  have ag := agreement (c := c) (c' := C) ass pre.2.2.2.1.1 (fun i ia z =>
    (same i ia z).trans (same' i ((ao i).mpr (.inl ia)) z))
  obtain ⟨Y,im,hy⟩ := Restriction.tree ag (.inr rfl) pre.2.2.2.2.2.2.2.1
  have dq := domainTrans ass (InternalOddRound.mapDomain (P := P) im).2 hy
  by_cases hn : n = W.num 0
  · subst n
    rw [b0 rfl] at ac
    have idq := Restriction.maps (agreement ass odd.1 same') (.inr rfl) (pad rfl q)
    exact ⟨extendMap ass fin idq (fixesSmall ass fin bd oe ac
      (InternalOddRound.mapDomain (P := P) idq).2 small),fun i _ _ hi => (W.zero i hi).elim⟩
  rw [bn hn] at ac
  refine ⟨fixesSmall ass fin bd oe ac dq small,?_⟩
  intro i x v _ gv
  have F := zf ass
  have mem := (TypeArchive.readGraphValue (A := W) F q i _).mp gv
  exact fixesSmall ass fin bd oe ac
    (CarrierFacts.components ass (CarrierFacts.components ass (domainTrans ass dq mem)).2).2
    (ResponseTree.Test.rightIn F (ResponseTree.Test.rightIn F (down F small mem)))

theorem carrierInside {U : World (Carrier W P c a)} (ass : assumptions W P A)
    (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    InternalLiftTests.inside U W (Function.Embedding.subtype _) := by
  intro x z
  constructor
  · intro hz
    exact ⟨⟨z,domainTrans ass x.property hz⟩,(rel _ _).mpr hz,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact (rel y x).mp hy

/-- The request itself identifies the old node in the transported tree.
Its length can be read there without first proving that n is fixed. -/
theorem smallAtRequest (ass : assumptions W P A)
    (ask : Asked W P c a Γ q k u₀ κ r)
    (transport : ∀ (U : World (Carrier W P c a)) [Nonempty (Carrier W P c a)],
      (∀ x y, U.r x y ↔ W.r x.val y.val) →
      ∀ (H' : {B // Hierarchy U B}), Defined U H' →
      ∀ J : Carrier W P c a, ImageAt W P c a Γ J.val →
      ∃ D A' T' L' L₁' R', assumptions U D A' ∧ construction U D H' T' L' L₁' R' J) :
    inV W q κ := by
  obtain ⟨U,ne,rel,H',dh,J,Q,K,l,m,b,d,z,im,rfl,_,_,_,rfl,gv,_⟩ := ask
  obtain ⟨D,A',T',L',L₁',R',ass',tree⟩ := transport U rel H' dh J im
  obtain ⟨_,_,tr,_,gr,_⟩ := id tree
  have mem := (gr.1.1 Q).mpr ⟨_,gv⟩
  obtain ⟨i,_,gi,_⟩ := tr.1 Q mem
  have small := requestBoundsNode ass' tree mem gi gv
  exact ((InternalLiftTests.ops (W := U) (V := W) (zfc ass') (zfc ass) _
    (carrierInside ass rel)).1.rank _ _).mp small

theorem appendUnique (F : modelsZF W.r) (nm : Next W.r n m)
    (p : Append W n m q x y) (p' : Append W n m q x z) : y = z := by
  have sub {y z} (h : Append W n m q x y) (g : Append W n m q x z) : setIncl W.r y z := by
    apply graphSub F h.2.1
    intro i hi v gv
    rcases (nm i).mp hi with hi|rfl
    · obtain ⟨u,gu⟩ := (h.1.1.1.1 i).mp hi
      rw [vals h.2.1 gv (gvSub h.1.2 gu)]
      exact gvSub g.1.2 gu
    rw [vals h.2.1 gv h.2.2]
    exact g.2.2
  exact setExt F fun t => ⟨sub p p' t,sub p' p t⟩

theorem appendUp [Nonempty (Carrier W P c e)] {U : World (Carrier W P c e)}
    (ass : assumptions W P A) (rel : ∀ x y, U.r x y ↔ W.r x.val y.val)
    (F : modelsZF U.r) {i j Q X Y : Carrier W P c e}
    (p : Append U i j Q X Y) : Append W i.val j.val Q.val X.val Y.val := by
  have inc : TypeArchive.Inclusion U W (Function.Embedding.subtype _) :=
    ⟨F,zf ass,carrierInside ass rel⟩
  refine ⟨⟨inc.graph p.1.1,?_⟩,inc.graph p.2.1,(inc.gv _ _ _).mpr p.2.2⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := (inc.members Q z).mp hz
  exact (rel t Y).mp (p.1.2 _ ht)

theorem entryAcross (ass : assumptions W P A) (leg : LegalReply W P c e Γ q w)
    (transport : ∀ (U : World (Carrier W P c e)) [Nonempty (Carrier W P c e)],
      (∀ x y, U.r x y ↔ W.r x.val y.val) →
      ∀ (H' : {B // Hierarchy U B}), Defined U H' →
      ∀ J : Carrier W P c e, ImageAt W P c e Γ J.val →
      ∃ D A' T' L' L₁' R', assumptions U D A' ∧ construction U D H' T' L' L₁' R' J ∧
        D.δ.val = P.δ ∧ D.θ.val = P.θ ∧ D.ω.val = P.ω ∧
        setIncl W.r P.X D.X.val ∧ ImageAt W P c e R R'.val)
    (nm : Next W.r n m) (hx : W.r x P.X) (app : Append W n m q (W.pair x w) q') :
    InTree W P c e R q' := by
  obtain ⟨U,ne,rel,H',dh,B,J,Q,l,h,K,b,r,t,d,bd,bt,im,rfl,gv,fl,rfl,reply⟩ := leg
  obtain ⟨D,A',T',L',L₁',R',ass',tree,dd,dt,_,xx,ir⟩ := transport U rel H' dh J im
  have rep : response U D H' l h K r t d := by
    unfold response admissible declares at reply ⊢
    rwa [show D.δ = B.δ from Subtype.ext (dd.trans bd.symm),
      show D.θ = B.θ from Subtype.ext (dt.trans bt.symm)]
  obtain ⟨_,_,tr,_,gr,_⟩ := id tree
  have mem := (gr.1.1 Q).mpr ⟨_,gv⟩
  obtain ⟨i,hi,gi,_⟩ := tr.1 Q mem
  obtain ⟨j,_,ij⟩ := (omega ass').1.2 i hi
  have inc : TypeArchive.Inclusion U W (Function.Embedding.subtype _) :=
    ⟨zf ass',zf ass,carrierInside ass rel⟩
  obtain ⟨X,hX,rfl⟩ := (inc.members D.X x).mp (xx _ hx)
  obtain ⟨Y,ap⟩ := appendGraph (W := U) (zf ass') ij gi (U.pair X (Internal.pack U h t d))
  have hy := entersTree (zf ass') tree mem gv fl rep ij hX ap
  have up := appendUp ass rel (zf ass') ap
  rw [carrierPair ass rel] at up
  have en : n = i.val := graphDomain (zf ass) app.1.1 (inc.graph gi)
  subst n
  have em : m = j.val := succEq (zf ass) nm (CarrierFacts.succ ass rel ij)
  subst m
  rw [appendUnique (zf ass) nm app up]
  exact ⟨_,ir,(rel _ _).mp hy⟩

/-- The two stages on either side of the odd step agree to a limit
above the request domain. The limit can be chosen in the old carrier. -/
theorem commonOdd
    (ass : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r) :
    ∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧ InternalIteration.Domain W.r P.ω c a l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
        (InternalIteration.Domain W.r P.ω c' o) l := by
  obtain ⟨ao,_,st,_,bd,_,_,_,_,_,ask,_,_,_,pad,edge⟩ := ext
  obtain ⟨_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,kd⟩ := ask
  have b := ass.2.2.2.2.2.2.2.2.2
  have res := InternalFixation.fixed W.r (zfc ass) P.ω (omega ass) c a pre.2.2.2.1 P.δ P.θ ass.1
    (ord b.2.2.1) b.2.2.2.1 pre.2.2.2.2.1
  obtain ⟨dom,_⟩ := res.woodin a Q.property.1
  have eq := (st.1 a (.inr rfl)).1
  by_cases hn : n = W.num 0
  · obtain ⟨l,kl,ld,meas⟩ := (WoodinSize.size W.r (zfc ass) P.δ ass.1).2 κ kd
    have il : Inacc W l := Measure.stronglyInaccessible _ (zfc ass) l meas
    refine ⟨l,(TypeArchive.inaccDomain (zf ass) il (numNat (zf ass) 0)).1,kl,
      domainTrans ass dom ld,?_⟩
    intro _ _ _ x _ _ _
    obtain ⟨_,_,_,_,_,gx,gy,d,_⟩ := pad hn x
    exact iff_of_true ((eq x).mpr (d _ _ gx)) (d _ _ gy)
  obtain ⟨_,_,b,_,_,_,τ,_,_,σ,f,_,_,_,_,_,_,ac,_,⟨l,dl,kl,ls⟩,_,_,agree,_⟩ := edge hn
  have sd := (bd a b τ σ f ((ao a).mpr (.inr rfl)) ac).2
  refine ⟨l,dl,kl,domainTrans ass dom (ass.1.1.1.1 _ sd _ ls),?_⟩
  intro R hr dr x α rx lt
  exact (eq x).trans (agree R hr dr x α rx ((ordMember ass.1.1.1 sd).1 _ ls _ lt))

structure ReturnDiagram (W : World M) (P : Data M) (n a c' o q κ ρ f b C e : M) : Prop where
  parentZero : n = W.num 0 → b = o
  parentPos : n ≠ W.num 0 → b = a
  next : Next W.r o e
  same : InternalEvaluation.Same W.r c' C o
  finite : InternalIteration.Finite W.r P.ω C e
  bounds : Bounds W P C e
  active : Active W.r C o b κ ρ f
  marked : Mark W.r C o b κ
  increases : ∀ i z k σ h, W.r i o → Active W.r C i z k σ h → W.r σ ρ
  common : ∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω C o)
      (InternalIteration.Domain W.r P.ω C b) l
  node : Map W.r P.ω C a e q q
  values : ∀ i x v, W.r i n → graphValue W.r q i (W.pair x v) → Map W.r P.ω C a e v v

theorem makeDiagram
    (ass : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (small : inV W q κ) :
    ∃ σ, W.r σ P.δ ∧ ∀ ρ f, W.r σ ρ → W.r ρ P.δ →
      Legal W.r (InternalIteration.Domain W.r P.ω c' o)
        (InternalIteration.Domain W.r P.ω c' o) P.ω κ ρ f →
      ∃ b C e, ReturnDiagram W P n a c' o q κ ρ f b C e := by
  have fin := ext.2.2.2.1
  obtain ⟨σ,sd,old⟩ := InternalOddRound.previousBound ass fin ext.2.2.2.2.1
  obtain ⟨b,b0,bn,bo,mark⟩ := markReturn ass ext
  obtain ⟨l,dl,kl,_,ag⟩ := commonOdd ass pre ext
  have common : InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c' o)
      (InternalIteration.Domain W.r P.ω c' b) l := by
    by_cases zero : n = W.num 0
    · rw [b0 zero]
      exact fun _ _ _ _ _ _ _ => Iff.rfl
    rw [bn zero]
    intro R hr dr x α rx lt
    exact (ag R hr dr x α rx lt).symm.trans ((ext.2.2.1.1 a (.inr rfl)).1 x)
  refine ⟨σ,sd,?_⟩
  intro ρ f sr rd leg
  have inc : ∀ i z k τ h, W.r i o → Active W.r c' i z k τ h → W.r τ ρ := by
    intro i z k τ h io ac
    rcases old _ _ _ _ _ io ac with lt|rfl
    · exact (ordMember ass.1.1.1 rd).1 _ sr _ lt
    exact sr
  have tk : W.r P.θ κ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ask,_⟩ := ext
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := ask
    exact h
  obtain ⟨C,e,oe,sm,st,fn,bd,ac,mk⟩ :=
    InternalOddRound.appendActive ass fin ext.2.2.2.2.1 bo tk rd
      (InternalOddRound.changeLegal (zf ass) dl.1 kl common leg) mark inc
  obtain ⟨fixQ,fixV⟩ := fixesPrefix ass pre ext oe sm fn bd ac b0 bn small
  refine ⟨b,C,e,b0,bn,oe,sm,fn,bd,ac,mk,?_,⟨l,dl,kl,?_⟩,fixQ,fixV⟩
  · exact fun i z k τ h io act => inc _ _ _ _ _ io ((sameActive sm io z k τ h).mpr act)
  intro R hr dr x α rx lt
  exact ((st.1 o (.inr rfl)).1 x).symm.trans
    ((common R hr dr x α rx lt).trans ((st.1 b bo).1 x))

theorem ReturnDiagram.fromParent (ass : assumptions W P A)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (D : ReturnDiagram W P n a c' o q κ ρ f b C e)
    (mp : Map W.r P.ω C b e x y) : Map W.r P.ω C a e x y := by
  by_cases hn : n = W.num 0
  · obtain ⟨_,_,_,fin,_,_,_,_,_,_,_,_,_,_,pad,_⟩ := ext
    have idm := Restriction.maps (agreement ass fin.1 D.same) (.inr rfl) (pad hn x)
    rw [← D.parentZero hn] at idm
    exact extendMap ass D.finite idm mp
  rw [D.parentPos hn] at mp
  exact mp

/-- Both images used by the lower test must come from the chosen parent.
When the parent is the padded root, first compose with the pad. -/
theorem ReturnDiagram.finish {K : M} (ass : assumptions W P A)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (D : ReturnDiagram W P n a c' o q κ ρ f b C e)
    (sf : inV W f P.δ) (gap : aboveOmega W τ ρ)
    (agree : InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω C o)
      (InternalIteration.Domain W.r P.ω C e) ρ)
    (mk : Map W.r P.ω C b e κ K) (mr : Map W.r P.ω C b e r y)
    (test : AtStage W P C e fun U _ _ =>
      ∃ l m B d k z, B.val = τ ∧ k.val = K ∧ z.val = y ∧
        (Internal.pack U m B d).val = w ∧ Internal.Succ U l m ∧ bareLower U m B d l k z) :
    ReturnEdge W P C n a o e q κ r w τ :=
  ⟨b,ρ,f,K,y,D.parentZero,D.parentPos,D.active,sf,D.marked,gap,
    (D.bounds _ _ _ _ _ ((D.next _).mpr (.inr rfl)) D.active).2,D.increases,D.common,agree,
    D.node,D.values,D.fromParent ass ext mk,D.fromParent ass ext mr,test⟩

/-- Identify the restriction computed in the old even stage with the
restriction of the actual lower realization in the odd stage. -/
theorem flatOdd
    (ass : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (models : ∀ U : World (Carrier W P c a), [Nonempty (Carrier W P c a)] →
      (∀ x y, U.r x y ↔ W.r x.val y.val) → SetTheory.models U.r Core.ZFC)
    {V : World (Carrier W P c' o)} [Nonempty (Carrier W P c' o)]
    (rel : ∀ x y, V.r x y ↔ W.r x.val y.val) (zv : SetTheory.models V.r Core.ZFC)
    {l' m' K B : Carrier W P c' o}
    (lm : Internal.Succ V l' m') (hb : Internal.Record V m' K B)
    (pack : (Internal.pack V m' K B).val = u₀) :
    K.val = κ ∧ ∃ R : Carrier W P c' o, R.val = r ∧ flat V m' K B l' R ∧
      Internal.Elastic V l' R := by
  obtain ⟨ρ,dρ,kρ,old,ag⟩ := commonOdd ass pre ext
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ask,_⟩ := ext
  obtain ⟨U,ne,ru,_,_,_,_,_,l,m,b,d,z,_,_,_,_,lm',rfl,_,pk,fl,rfl,el,_⟩ := ask
  have zu := models U ru
  have iu := carrierInside ass ru
  have iv := carrierInside ass rel
  have tu := (InternalLiftTests.ops (W := U) (V := W) zu (zfc ass) _ iu).1
  have tv := (InternalLiftTests.ops (W := V) (V := W) zv (zfc ass) _ iv).1
  have eq := pk.trans pack.symm
  simp only [Internal.pack,carrierPair ass ru,carrierPair ass rel,pairEq] at eq
  obtain ⟨dk,em,eb⟩ := eq
  have sl := CarrierFacts.succ ass ru lm'
  rw [em] at sl
  have le := uniquePred (zf ass) sl (CarrierFacts.succ ass rel lm)
  have recU : Internal.Record U m d b := by
    apply (tu.record _ _ _).mpr
    change Internal.Record W m.val d.val b.val
    rw [em,dk,eb]
    exact (tv.record _ _ _).mp hb
  let h : Carrier W P c a := ⟨ρ,old⟩
  have forward : ∀ x, inV U x h → ∃ y : Carrier W P c' o, x.val = y.val := by
    intro x hx
    obtain ⟨α,⟨R,hr,dr,rx⟩,lt⟩ := InternalOddRound.rankInside (zf ass) ((tu.rank _ _).mp hx)
    exact ⟨⟨_,(ag R hr dr _ _ rx lt).mp x.property⟩,rfl⟩
  have back : ∀ y, inV V y K → ∃ x : Carrier W P c a, x.val = y.val := by
    intro y hy
    have sm : inV W y.val K.val := (tv.rank _ _).mp hy
    rw [← dk] at sm
    obtain ⟨α,⟨R,hr,dr,rx⟩,lt⟩ := InternalOddRound.rankInside (zf ass) (inVMono (zf ass) dρ.1 kρ sm)
    exact ⟨⟨_,(ag R hr dr _ _ rx lt).mpr y.property⟩,rfl⟩
  obtain ⟨z',ez,fz⟩ := InternalLiftTests.flatAcross U V W zu zv (zfc ass) _ _ iu iv
    m d b l z h m' K B l' recU fl ((tu.domain h).mpr dρ) ((ru d h).mpr kρ)
    forward back em dk eb le
  refine ⟨dk.symm,z',ez.symm,fz,(tv.elastic _ _).mpr ?_⟩
  change Internal.Elastic W l'.val z'.val
  change z.val = z'.val at ez
  rw [← le,← ez]
  exact (tu.elastic _ _).mp el

/-- Use the ambient section directly for the size estimate. Only the
individual indexed pairs have to be read in the supplying stage. -/
theorem sectionTuple {U : World (Carrier W P c o)} [Nonempty (Carrier W P c o)]
    {K B S l' m' p' x' h' : Carrier W P c o}
    (ass : assumptions W P A) (rel : ∀ x y, U.r x y ↔ W.r x.val y.val)
    (zu : SetTheory.models U.r Core.ZFC) (table : InternalEvaluation.Table W.r P.ω c o)
    (sec : Section W P c o K.val v t g) (hk : W.r K.val P.ω)
    (im : ImageAt W P c o P.S S.val) (sv : inV U S B)
    (kl : Internal.Succ U K l') (lm : Internal.Succ U l' m')
    (ip : initialSlots U l' m' p') (tu : Internal.Tuple U h' m' x')
    (fst : Internal.Get U x' (U.num 0) S)
    (mid : ∀ a, U.r a K → ∃ b z, Internal.Succ U a b ∧ U.r b l' ∧
      graphValue W.r g a.val z.val ∧ Internal.Get U x' b (U.pair a z)) :
    ∃ y, Internal.Tuple U B l' y ∧ Internal.Match U l' p' y x' := by
  obtain ⟨_,S₀,γ,q,is₀,_,seq,sy,nd⟩ := sec
  obtain rfl := SelectionProof.mapUnique ass table (.inr rfl) is₀ im
  let D : Data M := {P with S := S.val, γ := γ}
  have sm : sectionMem W D K.val v t g := ⟨hk,seq,q,sy,nd⟩
  have tr := (InternalLiftTests.ops (W := U) (V := W) zu (zfc ass) _
    (carrierInside ass rel)).1
  have F : modelsZF U.r := fun _ h => zu _ (.inr h)
  obtain ⟨y,vy,matchY,pres⟩ := removeLast F lm ip tu
  refine ⟨y,⟨ip.1.1,vy,?_⟩,matchY⟩
  intro i hi
  obtain ⟨ω,hw,hl⟩ := natFacts F ip.1.1
  have fac := omegaOrder U.r F _ hw
  rcases (fac.2 i (fac.1 _ hl _ hi)).2.2.1 with z|⟨j,_,ji⟩
  · obtain rfl : i = U.num 0 := setExt F fun a => iff_of_false (z a) (U.zero a)
    exact ⟨_,pres _ hi _ fst,sv⟩
  have jk : U.r j K := by
    rcases (kl j).mp ((fac.2 _ hl).1 _ hi _ ((ji j).mpr (.inr rfl))) with h|rfl
    · exact h
    obtain rfl := succEq F ji kl
    exact (irreflSet F _ hi).elim
  obtain ⟨b,z,jb,_,gz,gx⟩ := mid j jk
  obtain rfl := succEq F ji jb
  refine ⟨_,pres _ hi _ gx,(tr.rank _ _).mpr ?_⟩
  change inV W (U.pair j z).val B.val
  rw [carrierPair ass rel]
  exact entryBound (zf ass) sm ((tr.rank _ _).mp sv) ((rel _ _).mp jk) gz

open InternalEvenImages (ModelsAt TopsAt DataAt Recomputed)
open InternalEvenComparison (Supplier)

theorem oddSwitch
    (ass : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (old : ModelsAt W P c a) (odd : ModelsAt W P c' o)
    (transport : TopsAt W P c' o L J) :
    ∃ k v t w τ, Position W P T s n k v t ∧ Section W P c' o k v t g ∧
      Branch W P T c' G n a o k t g ∧ Realization W P c' o L k g w true ∧
      Switch W P c' o L J u₀ κ r w τ ∧ inV W w P.δ := by
  obtain ⟨_,_,_,fin,bd,tab,k,v,t,pos,ask,sec,br,low,_⟩ := id ext
  obtain ⟨U,ne,rel,H',dh,S,B,δ,K,l,m,x,h,d,b,ds,db,dd,rfl,rfl,kl,lm,lh,rx,fst,last,mid⟩ := low
  have zu := odd U rel
  have F : modelsZF U.r := fun _ h => zu _ (.inr h)
  have bound := ass.2.2.2.2.2.2.2.2.2
  have res := InternalFixation.fixed W.r (zfc ass) P.ω (omega ass) c' o fin P.δ P.θ ass.1
    (ord bound.2.2.1) bound.2.2.2.1 bd
  obtain ⟨dom,wd⟩ := res.woodin o δ.property.1
  have woodin : Woodin.IsWoodin U.r δ := by
    rw [show U.r = (fun a b => W.r a.val b.val) from funext fun a =>
      funext fun b => propext (rel a b),show δ = ⟨P.δ,dom⟩ from Subtype.ext dd]
    exact wd
  obtain ⟨β,C,h',i,j,u,dc,tops,hl,dl,lh',hi,ij,ct,jt,sv⟩ := transport U rel H' dh S B δ ds db dd
  change Internal.Succ U B h at lh
  obtain rfl := succEq F lh lh'
  obtain ⟨ed,z,ez,fl,el⟩ := flatOdd ass pre ext old rel zu lm
    (InternalOneStep.realizedRecord rx) rfl
  have kd : U.r d δ := by
    rw [rel,ed,dd]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt⟩ := ask
    exact lt
  obtain ⟨p,ip,_⟩ := fl.2
  obtain ⟨y,ty,my⟩ := sectionTuple ass rel zu tab sec pos.2.2.1 ds sv kl lm ip rx.2.2.2.1 fst mid
  obtain ⟨high,τ,d',gap,td,ia,real,elastic,ex,small⟩ :=
    chooseResponse zu woodin tops hl dl lh hi ij ty ip my last rx kd fl
  refine ⟨K.val,v,t,(Internal.pack U m τ d').val,τ.val,pos,sec,br,?_,?_,?_⟩
  · exact ⟨U,ne,rel,H',dh,S,B,δ,K,l,m,x,j,τ,d',ds,db,dd,rfl,rfl,kl,lm,
      show twoBelow U j B from ⟨hl.1,h,i,lh,hi,ij⟩,real,fst,last,mid⟩
  · exact ⟨U,ne,rel,H',dh,δ,B,C,h,i,j,u,l,m,p,y,x,b,d',d,z,τ,dd,db,dc,ed,ez,rfl,
      lh,hi,ij,ct,jt,rfl,rfl,ip,my,last,rx,fl,high,el,gap,td,ia,real,elastic,ex⟩
  rw [← dd]
  exact ((InternalLiftTests.ops (W := U) (V := W) zu (zfc ass) _
    (carrierInside ass rel)).1.rank _ _).mp small

/-- Use the same initial injection and slot count for the lower test,
its labels and the changed-base code. -/
theorem supplyFromSwitch (ass : assumptions W P A)
    (odd : ModelsAt W P c' o) (sw : Switch W P c' o L J u₀ κ r w τ)
    {σ : M} (sd : W.r σ P.δ) :
    ∃ ρ f, W.r σ ρ ∧ W.r ρ P.δ ∧ aboveOmega W τ ρ ∧ inV W f P.δ ∧
      Supplier W P c' o κ r w τ ρ f := by
  obtain ⟨U,ne,rel,H',_,δ,B,C,h,i,j,u,l,m,p,y,x,b,d,K,R,D,dd,_,_,ek,er,et,
    _,_,_,_,_,_,ew,ip,_,_,_,hflat,_,el,_,td,_,_,_,ex⟩ := sw
  have zu := odd U rel
  have F : modelsZF U.r := fun _ h => zu _ (.inr h)
  have tr := (InternalLiftTests.ops (W := U) (V := W) zu (zfc ass) _
    (carrierInside ass rel)).1
  rw [← dd] at sd
  let s : Carrier W P c' o := ⟨σ,domainTrans ass δ.property sd⟩
  obtain ⟨E,hf,crit,inc,⟨v,dv,dv',vs⟩,ia,str,Y,Z,ik,ir,low,t,lab,ch⟩ :=
    chooseExtender zu ip el ex td ((rel s δ).mpr sd)
  refine ⟨E.B.support.val,E.E.graph.val,(rel _ _).mp inc,?_,?_,?_,U,ne,rel,zu,
    E,δ,K,R,m,D,d,l,p,Y,Z,t,dd,ek,er,et,ew,hflat.1,ip,crit,rfl,rfl,hf,ia,str,ik,ir,low,lab,ch⟩
  · rw [← dd]
    exact (rel _ _).mp (InternalOddRound.supportBelow F hf str)
  · rw [← et]
    exact ⟨v.val,(tr.domain _).mp dv,(rel _ _).mp dv',(rel _ _).mp vs⟩
  rw [← dd]
  exact (tr.rank _ _).mp hf

theorem switchFacts (ass : assumptions W P A) (odd : ModelsAt W P c o)
    (sw : Switch W P c o L J u₀ κ r w τ) :
    W.r κ τ ∧ W.r τ P.δ ∧ ∃ m d, w = Internal.pack W m τ d ∧ Internal.Elastic W m d := by
  obtain ⟨U,ne,rel,_,_,δ,B,C,h,i,j,u,l,m,p,y,x,b,d,K,R,D,dd,_,_,ek,_,et,
    _,_,_,_,_,_,ew,_,_,_,_,_,_,_,⟨z,_,kz,zd⟩,td,ia,_,el,_⟩ := sw
  have zu := odd U rel
  have F : modelsZF U.r := fun _ h => zu _ (.inr h)
  have tr := (InternalLiftTests.ops (W := U) (V := W) zu (zfc ass) _
    (carrierInside ass rel)).1
  have od := (TypeArchive.inaccDomain F ia (numNat F 0)).1.1
  rw [← et,← ek,← dd,← ew]
  exact ⟨(rel _ _).mp ((ord od).1 _ zd _ kz),(rel _ _).mp td,m.val,d.val,tr.pack _ _ _,
    (tr.elastic _ _).mp el⟩

theorem legalFromReturn (ass : assumptions W P A) (odd : ModelsAt W P c' o)
    (data : DataAt W P c' o L) (even : ModelsAt W P C e)
    (hk : W.r k P.ω) (tk : W.r P.θ κ)
    (real : Realization W P c' o L k g w true)
    (sw : Switch W P c' o L J u₀ κ r w τ)
    (ret : ReturnEdge W P C n a o e q κ r w τ)
    (recMap : ∀ K y, Map W.r P.ω C a e q q → Map W.r P.ω C a e κ K →
      Map W.r P.ω C a e r y → Recomputed W P C e Γ q K y w)
    (inaccessible : ∀ (V : World (Carrier W P C e)),
      (∀ x y, V.r x y ↔ W.r x.val y.val) → ∀ D : Carrier W P C e, D.val = τ → Inacc V D) :
    LegalReply W P C e Γ q w := by
  obtain ⟨kt,td,m₀,d₀,pack,el⟩ := switchFacts ass odd sw
  obtain ⟨U,ne,rel,H',_,S,B,δ,I,l,m,x,j,t,d,ds,db,dd,ei,ew,kl,lm,ht,rx,fst,last,_⟩ := real
  obtain ⟨D,A',Z,hD,rfl,rfl,_,dl,sc,cl⟩ := data U rel S B δ ds db dd
  have iu := carrierInside ass rel
  have tu := (InternalLiftTests.ops (W := U) (V := W) (zfc hD) (zfc ass) _ iu).1
  have eq : Internal.pack W m.val t.val d.val = Internal.pack W m₀ τ d₀ :=
    (tu.pack m t d).symm.trans (ew.trans pack)
  simp only [Internal.pack,pairEq] at eq
  obtain ⟨et,rfl,rfl⟩ := eq
  have el' := (tu.elastic m d).mpr el
  have hi : Internal.NatCode U I := (tu.nat I).mpr (natural ass (show W.r I.val P.ω by rwa [ei]))
  obtain ⟨_,_,_,K,y,_,_,_,_,_,_,_,_,_,_,mq,_,mk,my,
    V,ne',rv,G',dh,l',m',T',d',k',z,et',ek,ez,ew',lm',lower⟩ := ret
  have zv := even V rv
  have iv := carrierInside ass rv
  have tv := (InternalLiftTests.ops (W := V) (V := W) zv (zfc ass) _ iv).1
  have eq' : Internal.pack W m.val t.val d.val = Internal.pack W m'.val T'.val d'.val :=
    (tu.pack m t d).symm.trans (ew.trans (ew'.symm.trans (tv.pack m' T' d')))
  simp only [Internal.pack,pairEq] at eq'
  obtain ⟨ett,em,eb⟩ := eq'
  have sl := CarrierFacts.succ ass rel lm
  rw [em] at sl
  have le := uniquePred (zf ass) sl (CarrierFacts.succ ass rv lm')
  obtain ⟨D',J',Q,b,de,te,im,eqQ,gv,fl⟩ :=
    recMap K y mq mk my V rv G' dh l' m' k' z ek ez lm' ⟨T',d',ew'⟩
  have above : V.r D'.θ T' := by
    rw [rv,te,et']
    exact (ordMember ass.1.1.1 td).1 _ kt _ tk
  have below : V.r T' D'.δ := by rwa [rv,et',de]
  refine ⟨V,ne',rv,G',dh,D',J',Q,l',m',k',b,z,T',d',de,te,im,eqQ,gv,fl,ew',?_⟩
  exact responseAcross (H := H') hD zv (zfc ass) iu iv (dd.trans de.symm) le em ett eb
    hi kl lm rx el' last fst ht dl sc cl (inaccessible V rv T' et') above below lower

namespace Agreement
open TypeArchive
open FirstOrder.Language
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realRegular realInitial realOmegaSet realTwo realMaps mapsTo from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

theorem mapsBound (F : modelsZF W.r) (dl : TypeRecords.Domain W l)
    (ha : inV W a l) (hb : inV W b l) :
    ∃ c, W.r c l ∧ ∀ f, mapsTo W.r a b f → inV W f c := by
  obtain ⟨i,il,ai⟩ := shrinkLevel dl ha
  obtain ⟨j,jl,bj⟩ := shrinkLevel dl hb
  obtain ⟨k,kl,ak,bk⟩ : ∃ k, W.r k l ∧ inV W a k ∧ inV W b k := by
    rcases (ordinalComparison W.r F i j (ord ai.1) (ord bj.1)).1 with h|rfl|h
    · exact ⟨j,jl,inVMono F bj.1 h ai,bj⟩
    · exact ⟨i,il,ai,bj⟩
    exact ⟨i,il,ai,inVMono F ai.1 h bj⟩
  obtain ⟨u,ku,ul⟩ := dl.2.2 k kl
  obtain ⟨v,uv,vl⟩ := dl.2.2 u ul
  obtain ⟨c,vc,cl⟩ := dl.2.2 v vl
  have ords := fun z (zl : W.r z l) => asOrd.mpr (ordMember (ord dl.1) zl)
  refine ⟨c,cl,?_⟩
  rintro f ⟨gf,mf⟩
  apply buildV F (ords c cl) vc
  intro z hz
  obtain ⟨i,hi,y,py⟩ := gf.2 _ hz
  obtain ⟨t,ht,gt⟩ := mf _ hi
  obtain rfl : y = t := vals gf ⟨z,hz,py⟩ gt
  obtain ⟨s,hs,r,hr,hp⟩ := py
  apply buildV F (ords v vl) uv
  intro x hx
  apply buildV F (ords u ul) ku
  intro d hd
  rcases (hp x).mp hx with rfl|rfl
  · rcases (hs d).mp hd with rfl|rfl <;> exact down F ak hi
  rcases (hr d).mp hd with rfl|rfl
  · exact down F ak hi
  exact down F bk ht

variable {N B : Type u} [Nonempty N] [Nonempty B] {U : World N} {V : World B}
  {ι : N ↪ M} {ε : B ↪ M}

structure Common (U : World N) (V : World B) (W : World M) (ι : N ↪ M) (ε : B ↪ M) (l : M) : Prop where
  left : Inclusion U W ι
  right : Inclusion V W ε
  limit : TypeRecords.Domain W l
  toRight : ∀ x, inV W (ι x) l → ∃ y, ι x = ε y
  toLeft : ∀ y, inV W (ε y) l → ∃ x, ι x = ε y

theorem Common.flip (h : Common U V W ι ε l) : Common V U W ε ι l :=
  ⟨h.right,h.left,h.limit,fun y hy => (h.toLeft y hy).imp fun _ => Eq.symm,
    fun x hx => (h.toRight x hx).imp fun _ => Eq.symm⟩

theorem mapIff (J : Inclusion U W ι) (a b f : N) :
    mapsTo U.r a b f ↔ mapsTo W.r (ι a) (ι b) (ι f) := by
  constructor
  · rintro ⟨g,m⟩
    refine ⟨J.graph g,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hx
    obtain ⟨y,hy,gv⟩ := m _ hi
    exact ⟨_,(J.mem _ _).mpr hy,(J.gv _ _ _).mpr gv⟩
  rintro ⟨g,m⟩
  refine ⟨InternalLiftTests.graphBack J g,?_⟩
  intro i hi
  obtain ⟨y,hy,gv⟩ := m _ ((J.mem _ _).mpr hi)
  obtain ⟨j,hj,rfl⟩ := (J.members _ _).mp hy
  exact ⟨_,hj,(J.gv _ _ _).mp gv⟩

theorem bijIff (J : Inclusion U W ι) (a b f : N) :
    (graphOn U.r f a ∧ isRange U.r f b ∧
      ∀ x y z, graphValue U.r f x z → graphValue U.r f y z → x = y) ↔
    (graphOn W.r (ι f) (ι a) ∧ isRange W.r (ι f) (ι b) ∧
      ∀ x y z, graphValue W.r (ι f) x z → graphValue W.r (ι f) y z → x = y) := by
  constructor
  · rintro ⟨g,r,inj⟩
    have ga := J.graph g
    refine ⟨ga,?_,?_⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hy
        obtain ⟨x,hx⟩ := (r _).mp ht
        exact ⟨_,(J.gv _ _ _).mpr hx⟩
      rintro ⟨x,gx⟩
      obtain ⟨i,_,rfl⟩ := (J.members _ _).mp ((ga.1.1 _).mpr ⟨_,gx⟩)
      obtain ⟨t,rfl⟩ := J.valuePreimage gx
      exact (J.mem _ _).mpr ((r _).mpr ⟨_,(J.gv _ _ _).mp gx⟩)
    intro x y z gx gy
    obtain ⟨i,_,rfl⟩ := (J.members _ _).mp ((ga.1.1 _).mpr ⟨_,gx⟩)
    obtain ⟨j,_,rfl⟩ := (J.members _ _).mp ((ga.1.1 _).mpr ⟨_,gy⟩)
    obtain ⟨t,rfl⟩ := J.valuePreimage gx
    exact congrArg ι (inj _ _ _ ((J.gv _ _ _).mp gx) ((J.gv _ _ _).mp gy))
  rintro ⟨g,r,inj⟩
  refine ⟨InternalLiftTests.graphBack J g,?_,fun x y z gx gy =>
    ι.injective (inj _ _ _ ((J.gv _ _ _).mpr gx) ((J.gv _ _ _).mpr gy))⟩
  intro y
  rw [← J.mem,r]
  constructor
  · rintro ⟨x,gx⟩
    obtain ⟨i,_,rfl⟩ := (J.members _ _).mp ((g.1.1 _).mpr ⟨_,gx⟩)
    exact ⟨_,(J.gv _ _ _).mp gx⟩
  rintro ⟨x,gx⟩
  exact ⟨_,(J.gv _ _ _).mpr gx⟩

namespace Common
variable (bridge : Common U V W ι ε l) {a b : N} {a' b' : B}
include bridge

theorem size (ea : ι a = ε a') (eb : ι b = ε b')
    (ha : inV W (ι a) l) (hb : inV W (ι b) l) (s : sameSize U.r a b) :
    sameSize V.r a' b' := by
  obtain ⟨f,hf⟩ := s
  have gf := (bijIff bridge.left _ _ _).mp hf
  obtain ⟨c,cl,bd⟩ := mapsBound bridge.left.outer bridge.limit ha hb
  have mf : mapsTo W.r (ι a) (ι b) (ι f) := by
    refine ⟨gf.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := (gf.1.1.1 x).mp hx
    exact ⟨y,(gf.2.1 _).mpr ⟨x,hy⟩,hy⟩
  obtain ⟨g,eg⟩ := bridge.toRight f (inVMono bridge.left.outer bridge.limit.1 cl (bd _ mf))
  refine ⟨g,(bijIff bridge.right _ _ _).mpr ?_⟩
  rwa [← ea,← eb,← eg]

theorem same (ea : ι a = ε a') (eb : ι b = ε b')
    (ha : inV W (ι a) l) (hb : inV W (ι b) l) :
    sameSize U.r a b ↔ sameSize V.r a' b' :=
  ⟨bridge.size ea eb ha hb,bridge.flip.size ea.symm eb.symm (ea ▸ ha) (eb ▸ hb)⟩

theorem member {t : B} (ea : ι a = ε a') (ht : V.r t a') :
    ∃ i, U.r i a ∧ ι i = ε t :=
  (bridge.left.members a _).mp (by rw [ea]; exact (bridge.right.mem _ _).mpr ht)

theorem ordIff (ea : ι a = ε a') : isOrdSet U.r a ↔ isOrdSet V.r a' := by
  rw [← asOrd,← asOrd,InternalRecordTests.ordinal bridge.left,InternalRecordTests.ordinal bridge.right,ea]

theorem initial (ea : ι a = ε a') (ha : inV W (ι a) l) (s : isInitial U.r a) :
    isInitial V.r a' := by
  refine ⟨(bridge.ordIff ea).mp s.1,?_⟩
  intro t ht st
  obtain ⟨i,hi,ei⟩ := bridge.member ea ht
  exact s.2 i hi ((bridge.same ea ei ha (down bridge.left.outer ha ((bridge.left.mem _ _).mpr hi))).mpr st)

theorem card (ea : ι a = ε a') (eb : ι b = ε b')
    (ha : inV W (ι a) l) (hb : inV W (ι b) l) (s : isCardOf U.r a b) :
    isCardOf V.r a' b' := by
  refine ⟨(bridge.ordIff eb).mp s.1,bridge.size ea eb ha hb s.2.1,?_⟩
  intro t ht st
  obtain ⟨i,hi,ei⟩ := bridge.member eb ht
  exact s.2.2 i hi ((bridge.same ea ei ha (down bridge.left.outer hb ((bridge.left.mem _ _).mpr hi))).mpr st)

theorem cofinal (ea : ι a = ε a') (eb : ι b = ε b')
    (ha : inV W (ι a) l) (hb : inV W (ι b) l) (s : hasCofinalSize U.r a b) :
    hasCofinalSize V.r a' b' := by
  obtain ⟨z,⟨oa,sub,cof⟩,cd⟩ := s
  have hz : inV W (ι z) l := by
    obtain ⟨i,il,h⟩ := peel ha
    apply buildV bridge.left.outer bridge.limit.1 il
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (bridge.left.members _ _).mp hx
    exact h _ ((bridge.left.mem _ _).mpr (sub _ ht))
  obtain ⟨z',ez⟩ := bridge.toRight _ hz
  refine ⟨z',⟨(bridge.ordIff ea).mp oa,?_,?_⟩,bridge.card ez eb hz hb cd⟩
  · intro x hx
    obtain ⟨i,hi,ei⟩ := bridge.member ez hx
    rw [← bridge.right.mem,← ei,← ea]
    exact (bridge.left.mem _ _).mpr (sub _ hi)
  intro x hx
  obtain ⟨i,hi,ei⟩ := bridge.member ea hx
  obtain ⟨y,hy,lt⟩ := cof i hi
  obtain ⟨y',hy',ey⟩ := bridge.flip.member ez.symm hy
  refine ⟨y',hy',?_⟩
  rcases lt with lt|rfl
  · rw [← bridge.right.mem,← ei,ey]
    exact .inl ((bridge.left.mem _ _).mpr lt)
  exact .inr (ε.injective (ei.symm.trans ey.symm))

theorem regular (ea : ι a = ε a') (ha : inV W (ι a) l) (s : isCofinality U.r a a) :
    isCofinality V.r a' a' := by
  refine ⟨bridge.cofinal ea ea ha ha s.1,?_⟩
  intro t ht st
  obtain ⟨i,hi,ei⟩ := bridge.member ea ht
  have ha' : inV W (ε a') l := ea ▸ ha
  exact s.2 i hi (bridge.flip.cofinal ea.symm ei.symm ha'
    (down bridge.right.outer ha' ((bridge.right.mem _ _).mpr ht)) st)

theorem functions (ea : ι a = ε a') (eb : ι b = ε b')
    (ha : inV W (ι a) l) (hb : inV W (ι b) l) {z : N}
    (pool : ∀ f, U.r f z ↔ mapsTo U.r a b f) :
    ∃ z', ι z = ε z' ∧ inV W (ι z) l ∧ ∀ f, V.r f z' ↔ mapsTo V.r a' b' f := by
  have F := bridge.left.outer
  obtain ⟨c,cl,bd⟩ := mapsBound F bridge.limit ha hb
  have hz : inV W (ι z) l := by
    apply buildV F bridge.limit.1 cl
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (bridge.left.members _ _).mp hx
    exact bd _ ((mapIff bridge.left _ _ _).mp ((pool _).mp ht))
  obtain ⟨z',ez⟩ := bridge.toRight _ hz
  refine ⟨z',ez,hz,?_⟩
  intro f
  rw [mapIff bridge.right,← ea,← eb,← bridge.right.mem,← ez]
  constructor
  · intro hf
    obtain ⟨t,ht,et⟩ := (bridge.left.members _ _).mp hf
    rw [← et]
    exact (mapIff bridge.left _ _ _).mp ((pool _).mp ht)
  intro hf
  obtain ⟨t,et⟩ := bridge.toLeft _ (inVMono F bridge.limit.1 cl (bd _ hf))
  rw [← et] at hf ⊢
  exact (bridge.left.mem _ _).mpr ((pool _).mpr ((mapIff bridge.left _ _ _).mpr hf))

theorem inaccessible (ea : ι a = ε a') (ha : inV W (ι a) l) (ia : Inacc U a) :
    Inacc V a' := by
  have orig := ia
  have du := (inaccDomain bridge.left.ground ia (numNat bridge.left.ground 0)).1
  have dv : TypeRecords.Domain V a' := by
    rw [InternalRecordTests.domain bridge.right,← ea,← InternalRecordTests.domain bridge.left]
    exact du
  obtain ⟨o,ho,oa⟩ := dv.2.1
  have om := (UP.omegaReal _).mp ho
  have sub : setIncl V.r o a' := (ord dv.1).1 o oa
  let _ := Core.interpret U.r
  let _ := Core.interpret V.r
  simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc] at ia ⊢
  obtain ⟨init,_,cf,_,_,power⟩ := ia
  have init' := bridge.initial ea ha init
  refine ⟨init',⟨o,om,sub⟩,bridge.regular ea ha cf,⟨o,oa,om⟩,init',?_⟩
  intro d hd id
  obtain ⟨i,hi,ei⟩ := bridge.member ea hd
  have si := down bridge.left.outer ha ((bridge.left.mem _ _).mpr hi)
  have ini := bridge.flip.initial ei.symm (show inV W (ε d) l by rwa [← ei]) id
  obtain ⟨b,hb,t,⟨u,⟨z,hz,zu⟩,ut⟩,it,_,s,hs,cd⟩ := power i hi ini
  obtain rfl : z = U.num 0 := setExt bridge.left.ground fun x => iff_of_false (hz x) (U.zero x)
  obtain rfl := succEq bridge.left.ground (k := U.num 0) zu (U.succ 0)
  obtain rfl := succEq bridge.left.ground (k := U.num 1) ut (U.succ 1)
  have et : ι (U.num 2) = ε (V.num 2) := by
    rw [InternalRecordTests.num bridge.left,InternalRecordTests.num bridge.right]
  have st := down bridge.left.outer ha ((bridge.left.mem _ _).mpr
    (inaccDomain bridge.left.ground
      orig (numNat bridge.left.ground 2)).2)
  obtain ⟨b',hb',eb⟩ := bridge.flip.member ea.symm hb
  obtain ⟨s',es,ss,pool⟩ := bridge.functions ei et si st hs
  exact ⟨b',hb',V.num 2,⟨V.num 1,⟨V.num 0,V.zero,V.succ 0⟩,V.succ 1⟩,
    bridge.initial et st it,id,s',pool,
    bridge.card es eb.symm ss (down bridge.left.outer ha ((bridge.left.mem _ _).mpr hb)) cd⟩

end Common
end Agreement

/-- Transfer inaccessibility only across the shared part of the two
carriers. The agreement is for ranks computed in the ambient model. -/
theorem inaccAcross (ass : assumptions W P A)
    {U : World (Carrier W P c a)} {V : World (Carrier W P C e)}
    [Nonempty (Carrier W P c a)] [Nonempty (Carrier W P C e)]
    (ru : ∀ x y, U.r x y ↔ W.r x.val y.val) (rv : ∀ x y, V.r x y ↔ W.r x.val y.val)
    (zu : SetTheory.models U.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (dl : TypeRecords.Domain W l)
    (agree : InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω C e) l)
    {d : Carrier W P c a} {D : Carrier W P C e}
    (eq : d.val = D.val) (lt : W.r d.val l) (ia : Inacc U d) : Inacc V D := by
  have compare (x : M) (hx : inV W x l) :
      InternalIteration.Domain W.r P.ω c a x ↔ InternalIteration.Domain W.r P.ω C e x := by
    obtain ⟨α,⟨R,hr,dr,rx⟩,al⟩ := InternalOddRound.rankInside (zf ass) hx
    exact agree R hr dr x α rx al
  have common : Agreement.Common U V W (Function.Embedding.subtype _)
      (Function.Embedding.subtype _) l :=
    ⟨⟨fun _ h => zu _ (.inr h),zf ass,carrierInside ass ru⟩,
      ⟨fun _ h => zv _ (.inr h),zf ass,carrierInside ass rv⟩,dl,
      fun x hx => ⟨⟨_,(compare _ hx).mp x.property⟩,rfl⟩,
      fun x hx => ⟨⟨_,(compare _ hx).mpr x.property⟩,rfl⟩⟩
  exact common.inaccessible (a := d) eq (ordinalInV (zf ass) dl.1 lt) ia

/-- First use the request in the old even stage to recover the critical
point in the supplier. The change of parent is made only after this test. -/
theorem supplierLegal (ass : assumptions W P A)
    (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (old : ModelsAt W P c a) (data : DataAt W P c' o L)
    (real : Realization W P c' o L k g w true)
    (supplier : Supplier W P c' o κ r w τ ρ f) (rd : W.r ρ P.δ) :
    W.r P.θ κ ∧ Legal W.r (InternalIteration.Domain W.r P.ω c' o)
      (InternalIteration.Domain W.r P.ω c' o) P.ω κ ρ f := by
  obtain ⟨l,dl,kl,_,agree⟩ := commonOdd ass pre ext
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ask,_⟩ := ext
  obtain ⟨V,neV,rv,_,_,_,_,_,_,_,_,d,_,_,_,_,_,_,ed,_,_,_,_,_,ia,tk,_⟩ := ask
  obtain ⟨U,neU,ru,zu,E,δ,K,_,_,_,_,_,_,_,_,_,dd,ek,_,_,_,_,_,crit,sup,graph,hf,isup,str,_⟩ :=
    supplier
  obtain ⟨_,_,_,_,_,S,B,_,_,_,_,_,_,_,_,ds,db,_⟩ := real
  obtain ⟨D,A',_,hD,_,de,om,_⟩ := data U ru S B δ ds db dd
  have kc : E.B.κ.val = κ := (congrArg Subtype.val crit).trans ek
  have ik : Inacc U E.B.κ := inaccAcross ass rv ru (old V rv) zu dl agree
    (ed.trans kc.symm) (by rwa [ed]) ia
  have ok := InternalOddLegality.legal W P A ass c' o U
    ⟨zf hD,zf ass,carrierInside ass ru⟩ D A' hD om ((congrArg Subtype.val de).trans dd) E
    (by rwa [de]) ik isup str (by rwa [kc]) (by rwa [sup])
  rw [kc,sup,graph] at ok
  exact ⟨tk,ok⟩

theorem inaccAfterReturn (ass : assumptions W P A)
    (odd : ModelsAt W P c' o) (even : ModelsAt W P C e)
    (same : InternalEvaluation.Stable W.r P.ω c' C o)
    (sw : Switch W P c' o L J u₀ κ r w τ)
    (ret : ReturnEdge W P C n a o e q κ r w τ)
    (V : World (Carrier W P C e))
    (rv : ∀ x y, V.r x y ↔ W.r x.val y.val)
    (D : Carrier W P C e) (dt : D.val = τ) : Inacc V D := by
  obtain ⟨U,ne,rel,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,T,_,_,_,_,_,et,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ia,_⟩ := sw
  obtain ⟨_,ρ,_,_,_,_,_,_,_,_,⟨l,dl,tl,lr⟩,rd,_,_,agree,_⟩ := ret
  let inst : Nonempty (Carrier W P C e) := ⟨D⟩
  refine inaccAcross ass rel rv (odd U rel) (even V rv) dl ?_ (et.trans dt.symm)
    (by rwa [et]) ia
  intro R hr dr x α rx lt
  exact ((same.1 o (.inr rfl)).1 x).trans
    (agree R hr dr x α rx ((ordMember ass.1.1.1 rd).1 _ lr _ lt))

/-- Return from the given odd extension for every internal prefix. The
upper ordinal is fixed once at the root, as is the selection graph. -/
theorem extend_conditional
    (lower : InternalEvenComparison.Expected.lower.{u})
    (step : InternalEvenDefinability.Expected.step.{u})
    (images : InternalEvenImages.Expected.images.{u}) : Expected.extend.{u} := by
  intro M _ W P A H T L L₁ R Γ ass dh ls ind tree
  obtain ⟨β,B,J,gap,L₂,L₃,J₁,tops⟩ := id ind
  have form : Def₂ W.r (InternalEvenRound.Step W P T L J R Γ) :=
    step W P A H T L L₁ R Γ ass dh ls ind tree β B J gap L₂ L₃ J₁ tops
  obtain ⟨atStage,recompute⟩ :=
    images W P A H T L L₁ R Γ ass dh ls ind tree β B J gap L₂ L₃ J₁ tops
  obtain ⟨ob,db,dB,sB,bb,dL,dJ,bl,lj,dg,lg,gj,ll₁,ll₂,ll₃,jj₁,lt,top⟩ := tops
  refine ⟨β,B,J,gap,L₂,L₃,J₁,ob,db,dB,sB,bb,dL,dJ,bl,lj,dg,lg,gj,ll₁,ll₂,ll₃,jj₁,lt,top,
    ?_,SelectionProof.selection ass dh ls ind tree form⟩
  intro n s c a q G d o g u₀ κ r pre ext
  obtain ⟨old,_,_,oldTree⟩ := atStage c a pre.2.2.2.1 pre.2.2.2.2.1
  obtain ⟨odd,data,oddTops,_⟩ := atStage d o ext.2.2.2.1 ext.2.2.2.2.1
  -- The domain of the actual request bounds the node and its earlier responses.
  obtain ⟨ao,same,_,fin,_,_,_,_,_,_,ask,_⟩ := id ext
  have small : inV W q κ := by
    apply smallAtRequest ass ask
    intro U ne rel H' defH J' im
    obtain ⟨D,A',T',L',L₁',R',hD,hR,_⟩ := oldTree U rel H' defH J' im
    exact ⟨D,A',T',L',L₁',R',hD,hR⟩
  obtain ⟨σ,sd,append⟩ := makeDiagram ass pre ext small
  obtain ⟨k,v,t,w,τ,pos,sec,br,real,sw,smallW⟩ := oddSwitch ass pre ext old odd oddTops
  obtain ⟨ρ,f,sr,rd,high,smallF,supplier⟩ := supplyFromSwitch ass odd sw sd
  obtain ⟨tk,legal⟩ := supplierLegal ass pre ext old data real supplier rd
  obtain ⟨b,C,e,D⟩ := append ρ f sr rd legal
  have stable := stableOfSame (zf ass) (omega ass) fin.1 D.same
  -- The comparison is for this graph and its actual parent, including the pad.
  obtain ⟨agree,K,y,mk,my,test⟩ :=
    lower W P A H T L L₁ R Γ ass dh ls ind tree n s c a q G d o g u₀ κ r J w τ ρ f e C b
      pre ext sw supplier high smallF D.next D.same stable D.finite D.bounds
      D.parentZero D.parentPos D.active D.common
  have ret := D.finish ass ext smallF high agree mk my test
  obtain ⟨even,_,_,newTree⟩ := atStage C e D.finite D.bounds
  have reply : LegalReply W P C e Γ q w := by
    refine legalFromReturn ass odd data even pos.2.2.1 tk real sw ret ?_
      (inaccAfterReturn ass odd even stable sw ret)
    intro k' y' mq mk' my'
    exact recompute n s c a q G d o g u₀ κ r w τ e C k' y' pre ext sw
      D.next D.same D.finite D.bounds mq mk' my'
  -- The new diagram, response, and witness graph precede the universal input.
  refine ⟨C,e,w,completeRound ass pre ao same fin pos sec br real sw smallW D.next D.same
    D.finite D.bounds ret reply ?_⟩
  intro m x q' nm hx app
  exact entryAcross ass reply newTree nm hx app

theorem extend : Expected.extend.{u} :=
  extend_conditional.{u} (@InternalEvenComparison.lower.{u})
    (@InternalEvenDefinability.step.{u}) (@InternalEvenImages.images.{u})

end PC2D1.FND06.InternalEvenRound
