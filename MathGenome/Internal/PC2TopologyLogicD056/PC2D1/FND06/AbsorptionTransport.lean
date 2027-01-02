import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsorptionTransport
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.Absorption
open private sepIn keys key legal finiteRep from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private relation from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.AbsorptionTransport
set_option maxHeartbeats 1500000
variable {W : Set ZFSet.{u}} [Nonempty W]
local notation "E" => rel W

private theorem rectangleExists (m : modelsZF E) {P R Q S : W}
    (p : Core.Forcing.isPreorder E P R) (q : Core.Forcing.isPreorder E Q S) :
    ∃ D T, Products.rectangle W P R Q S D T := by
  obtain ⟨D,h,_⟩ := existsProduct E m P Q
  obtain ⟨T,r,g⟩ := relation m D D (fun a b => ∃ x y z w,
    kuratowski E x y a ∧ kuratowski E z w b ∧ graphValue E R x z ∧ graphValue E S y w)
    (k := 2) (Core.exist (Core.exist (Core.exist (Core.exist (Core.pair (some (some (some none))) (some (some none)) (some (some (some (some (some none))))) ⊓
      Core.pair (some none) none (some (some (some (some none)))) ⊓
      Core.eval (some (some (some (some (some (some 0)))))) (some (some (some none))) (some none) ⊓
      Core.eval (some (some (some (some (some (some 1)))))) (some (some none)) none))))) ![R,S] (by
      intro a b
      let _ := Core.interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim,and_assoc]
      rfl)
  have ord (a b x y z w : W) (ha : E a D) (hb : E b D)
      (i : kuratowski E x y a) (j : kuratowski E z w b) :
      graphValue E T a b ↔ graphValue E R x z ∧ graphValue E S y w := by
    rw [g]
    constructor
    · rintro ⟨_,_,u,v,s,t,l,k,o⟩
      obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ i l).mp rfl
      obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ j k).mp rfl
      exact o
    exact fun o => ⟨ha,hb,x,y,z,w,i,j,o⟩
  refine ⟨D,T,h,⟨?_,r,?_,?_⟩,ord⟩
  · obtain ⟨x,hx⟩ := p.1
    obtain ⟨y,hy⟩ := q.1
    obtain ⟨a,i,_⟩ := pairExists E m x y
    exact ⟨a,(h a).mpr ⟨x,hx,y,hy,i⟩⟩
  · intro a ha
    obtain ⟨x,hx,y,hy,i⟩ := (h a).mp ha
    exact (ord _ _ _ _ _ _ ha ha i i).mpr ⟨p.2.2.1 _ hx,q.2.2.1 _ hy⟩
  intro a b c ha hb hc ab bc
  obtain ⟨x,hx,y,hy,i⟩ := (h a).mp ha
  obtain ⟨z,hz,w,hw,j⟩ := (h b).mp hb
  obtain ⟨u,hu,v,hv,k⟩ := (h c).mp hc
  have l := (ord _ _ _ _ _ _ ha hb i j).mp ab
  have t := (ord _ _ _ _ _ _ hb hc j k).mp bc
  exact (ord _ _ _ _ _ _ ha hc i k).mpr
    ⟨p.2.2.2 _ _ _ hx hz hu l.1 t.1,q.2.2.2 _ _ _ hy hw hv l.2 t.2⟩

private def route (f g a b : W) := ∃ s r x p y z t,
  kuratowski E s r a ∧ graphValue E f s x ∧ kuratowski E p y x ∧
  kuratowski E y r z ∧ graphValue E g z t ∧ kuratowski E p t b

private theorem routeGraph (m : modelsZF E) (D I f g : W) :
    ∃ h, (∀ z, E z h → ∃ a, E a D ∧ ∃ b, E b I ∧ kuratowski E a b z) ∧
      ∀ a b, graphValue E h a b ↔ E a D ∧ E b I ∧ route f g a b := by
  apply relation m D I _ (k := 2)
    (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.pair (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some (some (some (some (some (some none)))))))) ⊓
      Core.eval (some (some (some (some (some (some (some (some (some 0))))))))) (some (some (some (some (some (some none)))))) (some (some (some (some none)))) ⊓
      Core.pair (some (some (some none))) (some (some none)) (some (some (some (some none)))) ⊓
      Core.pair (some (some none)) (some (some (some (some (some none))))) (some none) ⊓
      Core.eval (some (some (some (some (some (some (some (some (some 1))))))))) (some none) none ⊓
      Core.pair (some (some (some none))) none (some (some (some (some (some (some (some none))))))))))))))) ![f,g]
  intro a b
  let _ := Core.interpret E
  simp only [route,Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim,and_assoc]
  rfl


/-- Reassociate a tree embedding and a grouping embedding over a common factor. -/
private theorem liftTree (m : modelsZF E)
    {P R A B Q S U V T L X Y Z N D H I J f g : W}
    (pa : Products.rectangle W P R A B X Y)
    (aq : Products.rectangle W A B Q S Z N)
    (tq : Products.rectangle W T L Q S D H)
    (pu : Products.rectangle W P R U V I J)
    (e : Dense.Emb E T L X Y f) (d : Dense.Emb E Z N U V g)
    (q : Core.Forcing.isPreorder E Q S) :
    ∃ h, Dense.Emb E D H I J h := by
  obtain ⟨h,raw,law⟩ := routeGraph m D I f g
  have total (a) (ha : E a D) : ∃! b, graphValue E h a b := by
    obtain ⟨s,hs,r,hr,i⟩ := (tq.1 a).mp ha
    obtain ⟨x,hx⟩ := (e.fn.1.1 s).mp hs
    obtain ⟨p,hp,y,hy,j⟩ := (pa.1 x).mp (e.dst hx)
    obtain ⟨z,k,_⟩ := pairExists E m y r
    have hz := (aq.1 z).mpr ⟨y,hy,r,hr,k⟩
    obtain ⟨t,ht⟩ := (d.fn.1.1 z).mp hz
    obtain ⟨b,l,_⟩ := pairExists E m p t
    refine ⟨b,(law ..).mpr ⟨ha,(pu.1 b).mpr ⟨p,hp,t,d.dst ht,l⟩,
      s,r,x,p,y,z,t,i,hx,j,k,ht,l⟩,?_⟩
    intro c hc
    obtain ⟨_,_,s',r',x',p',y',z',t',i',hx',j',k',ht',l'⟩ := (law ..).mp hc
    obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ i i').mp rfl
    obtain rfl := (e.fn.1.2 s hs).unique hx hx'
    obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ j j').mp rfl
    obtain rfl := (pairExists E m y r).unique k k'
    obtain rfl := (d.fn.1.2 z hz).unique ht ht'
    exact (pairExists E m p t).unique l' l
  refine ⟨h,tq.2.1,pu.2.1,⟨⟨fun a => ⟨fun ha => (total a ha).exists,
    fun ⟨_,u⟩ => ((law ..).mp u).1⟩,total⟩,?_⟩,fun u => ((law ..).mp u).2.1,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,b,_,k⟩ := raw v hv
    exact ⟨a,ha,b,k⟩
  · intro a b c v ab cv
    obtain ⟨ha,hb,s,r,x,p,y,z,t,i,hx,j,k,ht,l⟩ := (law ..).mp ab
    obtain ⟨hc,hv,s',r',x',p',y',z',t',i',hx',j',k',ht',l'⟩ := (law ..).mp cv
    change graphValue E H a c ↔ graphValue E J b v
    rw [tq.2.2 _ _ _ _ _ _ ha hc i i',pu.2.2 _ _ _ _ _ _ hb hv l l']
    have ef : graphValue E L s s' ↔ graphValue E Y x x' := e.order hx hx'
    have dg : graphValue E N z z' ↔ graphValue E V t t' := d.order ht ht'
    rw [ef,← dg,pa.2.2 _ _ _ _ _ _ (e.dst hx) (e.dst hx') j j',
      aq.2.2 _ _ _ _ _ _ ((d.fn.1.1 z).mpr ⟨_,ht⟩) ((d.fn.1.1 z').mpr ⟨_,ht'⟩) k k',
      and_assoc]
  intro b hb
  obtain ⟨p,hp,t,ht,l⟩ := (pu.1 b).mp hb
  obtain ⟨z,u,gu,ut⟩ := d.below ht
  have hz := (d.fn.1.1 z).mpr ⟨_,gu⟩
  obtain ⟨y,hy,r,hr,k⟩ := (aq.1 z).mp hz
  obtain ⟨x,j,_⟩ := pairExists E m p y
  have hx := (pa.1 x).mpr ⟨p,hp,y,hy,j⟩
  obtain ⟨s,x',fx,xx⟩ := e.below hx
  obtain ⟨p',hp',y',hy',j'⟩ := (pa.1 x').mp (e.dst fx)
  obtain ⟨pp,yy⟩ := (pa.2.2 _ _ _ _ _ _ (e.dst fx) hx j' j).mp xx
  obtain ⟨z',k',_⟩ := pairExists E m y' r
  have hz' := (aq.1 z').mpr ⟨y',hy',r,hr,k'⟩
  obtain ⟨t',gt⟩ := (d.fn.1.1 z').mp hz'
  have tu := (d.order gt gu).mp ((aq.2.2 _ _ _ _ _ _ hz' hz k' k).mpr ⟨yy,q.2.2.1 _ hr⟩)
  obtain ⟨a,i,_⟩ := pairExists E m s r
  obtain ⟨c,l',_⟩ := pairExists E m p' t'
  have ha := (tq.1 a).mpr ⟨s,(e.fn.1.1 s).mpr ⟨_,fx⟩,r,hr,i⟩
  have hc := (pu.1 c).mpr ⟨p',hp',t',d.dst gt,l'⟩
  exact ⟨a,c,(law ..).mpr ⟨ha,hc,s,r,x',p',y',z',t',i,fx,j',k',gt,l'⟩,
    (pu.2.2 _ _ _ _ _ _ hc hb l' l).mpr
      ⟨pp,d.right.2.2.2 _ _ _ (d.dst gt) (d.dst gu) ht tu ut⟩⟩


private theorem compareProducts (w : ground W)
    {P R o I J t A B Q S U V z T L X Y X' Y' Z N f f' g : W}
    (p : forcing W P.val R.val o.val) (i : forcing W I.val J.val t.val)
    (q : forcing W Q.val S.val z.val) (u : forcing W U.val V.val z.val)
    (pa : Products.rectangle W P R A B X Y)
    (ia : Products.rectangle W I J A B X' Y')
    (aq : Products.rectangle W A B Q S Z N)
    (e : Dense.Emb E T L X Y f) (e' : Dense.Emb E T L X' Y' f')
    (d : Dense.Emb E Z N U V g) (M : Set ZFSet.{u}) :
    followed W P.val R.val U.val V.val M ↔ followed W I.val J.val U.val V.val M := by
  have m := (groundZF W w).2
  have pre := preorder W Q S z.val q
  obtain ⟨D,H,tq⟩ := rectangleExists m e.left pre
  have side (F O b X Y h : W) (a : forcing W F.val O.val b.val)
      (r : Products.rectangle W F O A B X Y) (emb : Dense.Emb E T L X Y h) :
      followed W F.val O.val U.val V.val M ↔ possible W D.val H.val M := by
    obtain ⟨C,K,fu,forward,back⟩ := Products.product W F O b U V z a u
    obtain ⟨j,lifted⟩ := liftTree m r aq tq fu emb d pre
    obtain ⟨up,down⟩ := Products.denseEmbedding W w D H C K j lifted
    constructor
    · rintro ⟨G,hG,H',hH,rfl⟩
      obtain ⟨k,same⟩ := forward G H' hG hH
      obtain ⟨G',link⟩ := down _ k
      exact ⟨G',link.1,(link.2.2.2.2.trans same).symm⟩
    rintro ⟨G,hG,rfl⟩
    obtain ⟨K',link⟩ := up G hG
    obtain ⟨G',H',hG',hH',_,same⟩ := back K' link.2.1
    exact ⟨G',hG',H',hH',link.2.2.2.2.trans same⟩
  exact (side P R o X Y f p pa e).trans (side I J t X' Y' f' i ia e').symm

theorem result : Expected.transport.{u} := by
  intro W _ κ δ l P R o I J t c hd hl p i treeP treeI M
  obtain ⟨tr,m⟩ := groundZF W c.1
  obtain ⟨hi,orders⟩ := Collapse.orders W κ c
  let indicesW : W := ⟨_,hi⟩
  let cut : W := ⟨δ,tr _ _ hd c.2.choose⟩
  let _ := Core.interpret (rel W)
  have ha : above κ δ ∈ W := sepIn tr m indicesW (fun x => x ∉ δ)
    (Core.mem none (some 0)).not ![cut] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]; rfl)
  let tailSet : W := ⟨_,ha⟩
  let rest := ZFSet.sep (fun x => x ≠ l.val) (above κ δ)
  have hr : rest ∈ W := sepIn tr m tailSet (fun x => x ≠ l.val)
    (Core.eq none (some 0)).not ![l] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,eqReal,Option.elim]
      exact not_congr Subtype.ext_iff)
  have hs : ({l.val} : ZFSet.{u}) ∈ W := by
    have eq : ({l.val} : ZFSet.{u}) = ZFSet.sep (fun x => x = l.val) (above κ δ) := by
      apply ZFSet.ext
      intro x
      rw [ZFSet.mem_singleton,ZFSet.mem_sep]
      exact ⟨fun h => ⟨h.symm ▸ hl,h⟩,And.right⟩
    rw [eq]
    exact sepIn tr m tailSet _ (Core.eq none (some 0)) ![l] (fun x => by
      simp only [Core.satisfies,eqReal,Option.elim]
      exact Subtype.ext_iff)
  have a := orders _ hs (fun _ h => (ZFSet.mem_singleton.mp h).symm ▸ (ZFSet.mem_sep.mp hl).1)
  have q := orders _ hr (fun _ h => (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp h).1).1)
  have u := orders _ ha (fun _ h => (ZFSet.mem_sep.mp h).1)
  let Q : W := ⟨_,q.2.1⟩
  let S : W := ⟨_,q.2.2.1⟩
  let U : W := ⟨_,u.2.1⟩
  let V : W := ⟨_,u.2.2.1⟩
  let z : W := ⟨top,tr _ _ q.2.2.2.2.1 Q.property⟩
  obtain ⟨A,B,T,L,hA,hB,hT,hL,build⟩ := treeP
  obtain ⟨A',B',T',L',hA',hB',hT',hL',build'⟩ := treeI
  have eqA : A' = A := Subtype.ext (hA'.trans hA.symm)
  have eqT : T' = T := Subtype.ext (hT'.trans hT.symm)
  subst A' T'
  have eqB : B' = B := Subtype.ext (hB'.trans hB.symm)
  have eqL : L' = L := Subtype.ext (hL'.trans hL.symm)
  subst B' L'
  have fa : forcing W A.val B.val z.val := by rw [hB,hA]; exact a
  obtain ⟨X,Y,pa,_⟩ := Products.product W P R o A B z p fa
  obtain ⟨X',Y',ia,_⟩ := Products.product W I J t A B z i fa
  obtain ⟨Z,N,aq,_⟩ := Products.product W A B z Q S z fa q
  obtain ⟨f,e⟩ := build X Y pa
  obtain ⟨f',e'⟩ := build' X' Y' ia
  have dis : Disjoint (keys {l.val}) (keys rest) := by
    apply Set.disjoint_left.mpr
    rintro b ⟨ξ,hξ,n,rfl⟩ ⟨η,hη,k,j⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp j
    exact (ZFSet.mem_sep.mp hη).2 (ZFSet.mem_singleton.mp hξ)
  have eq : keys (above κ δ) = keys {l.val} ∪ keys rest := by
    ext b
    constructor
    · rintro ⟨ξ,hξ,n,rfl⟩
      by_cases hx : ξ = l.val
      · exact .inl ⟨ξ,ZFSet.mem_singleton.mpr hx,n,rfl⟩
      exact .inr ⟨ξ,ZFSet.mem_sep.mpr ⟨hξ,hx⟩,n,rfl⟩
    rintro (⟨ξ,hξ,n,j⟩|⟨ξ,hξ,n,j⟩)
    · exact ⟨ξ,(ZFSet.mem_singleton.mp hξ).symm ▸ hl,n,j⟩
    exact ⟨ξ,(ZFSet.mem_sep.mp hξ).1,n,j⟩
  have all := finiteRep tr (above κ δ) U V rfl rfl
  rw [eq] at all
  obtain ⟨g,d,_⟩ := Products.grouping W c.1 _ _ _ _ _ dis A B Q S Z N U V
    (finiteRep tr _ A B hA hB) (finiteRep tr rest Q S rfl rfl) all aq (preorder W U V top u)
  exact compareProducts (o := o) (t := t) (z := z) c.1 p i q u pa ia aq e e' d M

end PC2D1.FND06.AbsorptionTransport

