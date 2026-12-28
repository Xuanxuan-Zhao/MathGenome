import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.Symmetry
open Core Core.ClassRec Core.Forcing Core.Names Core.Reduction Core.Symmetry
open NameProof HierarchyProof
open private extSet memReal eqReal power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private inductionOn unfoldName graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private buildMap childName namedF namedReal mapF mapReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R o D F f g h x y z p q a b : A} {α : Type} {c : Rel 1} {N : Names.Codes}
set_option maxHeartbeats 1500000

def symF (c : Rel 1) (D F x : α) :=
  Core.bex F (univ ((mem v0 v1).iff (mem v0 (↑₂ D) ⊓ mapF c v0 (↑₂ x) (↑₂ x))))

def hsF (c : Rel 1) (P D F x : α) :=
  namedF P x ⊓ exist (mem (↑₁ x) v0 ⊓ Core.ball v0
    (symF c (↑₂ D) (↑₂ F) v0 ⊓ univ (univ ((Core.eval v2 v1 v0).imp (mem v1 v3)))))

theorem hsReal (c : Rel 1) (P D F x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (hsF c P D F x) s ↔ HS E c (s P) (s D) (s F) (s x) := by
  let _ := interpret E
  simp only [hsF,symF,Core.bex,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,memReal,namedReal,mapReal,realEval,Option.elim,HS,symmetric]

theorem unfoldHS (H : modelsZF E) (c : Rel 1) (P D F x : A) :
    HS E c P D F x ↔ isName E P x ∧ symmetric E c D F x ∧
      ∀ s p, graphValue E x s p → HS E c P D F s := by
  constructor
  · rintro ⟨n,W,hx,l⟩
    exact ⟨n,(l x hx).1,fun s p k => ⟨(childName H n k).1,W,(l x hx).2 s p k,l⟩⟩
  rintro ⟨n,m,k⟩
  obtain ⟨W,hx,cl⟩ := n
  obtain ⟨B,hb⟩ := cut H W (fun t => t = x ∨ HS E c P D F t)
    (Core.eq v0 (some (0 : Fin 4)) ⊔ hsF c (some 1) (some 2) (some 3) v0) ![x,P,D,F] (by
      intro t
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_sup,eqReal,hsReal,Option.elim]
      rfl)
  refine ⟨⟨W,hx,cl⟩,B,(hb x).mpr ⟨hx,.inl rfl⟩,?_⟩
  intro t ht
  obtain ⟨tw,e⟩ := (hb t).mp ht
  have l : symmetric E c D F t ∧ ∀ s p, graphValue E t s p → HS E c P D F s := by
    rcases e with rfl | ⟨nt,U,tu,u⟩
    · exact ⟨m,k⟩
    exact ⟨(u t tu).1,fun s p j => ⟨(childName H nt j).1,U,(u t tu).2 s p j,u⟩⟩
  refine ⟨l.1,fun s p j => (hb s).mpr ⟨?_,.inr (l.2 s p j)⟩⟩
  obtain ⟨i,hi,r⟩ := j
  obtain ⟨b,hb,q,_,r'⟩ := cl t tw i hi
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ r r').mp rfl
  exact hb

omit [Nonempty A] in
private theorem src (j : Auto E P R f) (l : graphValue E f p a) : E p P :=
  (j.fn.1.1 p).mpr ⟨a,l⟩
omit [Nonempty A] in
private theorem dst (j : Auto E P R f) (l : graphValue E f p a) : E a P :=
  (j.onto a).mpr ⟨p,l⟩
omit [Nonempty A] in
private theorem uniq (j : Auto E P R f) (l : graphValue E f p a) (m : graphValue E f p b) :
    a = b := (j.fn.1.2 p (src j l)).unique l m

private theorem nameExt (H : modelsZF E) (n : isName E P x) (m : isName E P y)
    (e : ∀ s p, graphValue E x s p ↔ graphValue E y s p) : x = y := by
  have sub {x y} (n : isName E P x) (e : ∀ s p, graphValue E x s p → graphValue E y s p)
      {z} (hz : E z x) : E z y := by
    obtain ⟨s,_,p,_,k⟩ := (unfoldName H P x).mp n z hz
    obtain ⟨i,hi,l⟩ := e s p ⟨z,hz,k⟩
    exact (pairExists E H _ _).unique l k ▸ hi
  exact extSet H fun _ => ⟨sub n (fun s p => (e s p).mp),sub m (fun s p => (e s p).mpr)⟩

private abbrev Acts (E : A → A → Prop) (c : Rel 1) (P D : A) :=
  ∀ f, E f D → translates E P P (graphValue E f) (trName E c f)

omit [Nonempty A] in
private theorem fixedTop (S : System E P R o D F) (hf : E f D) : graphValue E f o o := by
  obtain ⟨a,k,_⟩ := (S.auto f hf).fn.1.2 o S.pos.2.1
  obtain ⟨p,l⟩ := ((S.auto f hf).onto o).mp S.pos.2.1
  have ha := dst (S.auto f hf) k
  have e := S.pos.1.2 a o ha S.pos.2.1 (S.pos.2.2 a ha)
    (((S.auto f hf).order l k).mp (S.pos.2.2 p (src (S.auto f hf) l)))
  exact e ▸ k

omit [Nonempty A] in
theorem toPreSystem (S : System E P R o D F) : PreSystem E P R o D F :=
  ⟨⟨S.pos.1.1,S.pos.2⟩,fun _ hf => fixedTop S hf,S.auto,S.group,S.nonempty,
    S.valid,S.up,S.inter,S.normal⟩

section
variable (H : modelsZF E) (S : PreSystem E P R o D F) (T : Acts E c P D)
include H S T

theorem preComposition (hf : E f D) (hg : E g D) (hh : E h D) (l : comp E f g h)
    (x) : isName E P x → ∀ y z, trName E c g x y → trName E c f y z → trName E c h x z := by
  refine inductionOn H (fun x => isName E P x → ∀ y z, trName E c g x y →
    trName E c f y z → trName E c h x z)
    ((namedF (some (0 : Fin 4)) v0).imp (univ (univ ((mapF c (↑₃ 1) v2 v1).imp
      ((mapF c (↑₃ 2) v1 v0).imp (mapF c (↑₃ 3) v2 v0)))))) ![P,g,f,h] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,namedReal,mapReal,Option.elim]
    rfl
  intro t ih nt y z u v
  obtain ⟨ny,ly⟩ := (T g hg).2 _ _ nt u
  obtain ⟨nz,lz⟩ := (T f hf).2 _ _ ny v
  obtain ⟨w,k,_⟩ := (T h hh).1 t
  obtain ⟨nw,lw⟩ := (T h hh).2 _ _ nt k
  suffices z = w by exact this.symm ▸ k
  apply nameExt H nz nw
  intro b r
  rw [lz,lw]
  constructor
  · rintro ⟨a,q,j,m,d⟩
    obtain ⟨s,p,i,n,e⟩ := (ly a q).mp j
    exact ⟨s,p,i,ih s (.inr ⟨p,i⟩) (childName H nt i).1 a b n m,l p q r e d⟩
  rintro ⟨s,p,i,n,e⟩
  obtain ⟨q,d,_⟩ := (S.auto g hg).fn.1.2 p (src (S.auto h hh) e)
  obtain ⟨r',j,_⟩ := (S.auto f hf).fn.1.2 q (dst (S.auto g hg) d)
  obtain rfl := uniq (S.auto h hh) e (l p q r' d j)
  obtain ⟨a,m,_⟩ := (T g hg).1 s
  obtain ⟨b',m',_⟩ := (T f hf).1 a
  obtain rfl := ((T h hh).1 s).unique n (ih s (.inr ⟨p,i⟩) (childName H nt i).1 a b' m m')
  exact ⟨a,q,(ly a q).mpr ⟨s,p,i,m,d⟩,m',j⟩

private theorem identityAct (hf : E f D) (idF : ∀ p, E p P → graphValue E f p p)
    (x) : isName E P x → trName E c f x x := by
  refine inductionOn H (fun x => isName E P x → trName E c f x x)
    ((namedF (some (0 : Fin 2)) v0).imp (mapF c (some 1) v0 v0)) ![P,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,namedReal,mapReal,Option.elim]
    rfl
  intro t ih nt
  obtain ⟨y,k,_⟩ := (T f hf).1 t
  obtain ⟨ny,l⟩ := (T f hf).2 _ _ nt k
  suffices y = t by exact this ▸ k
  apply nameExt H ny nt
  intro s p
  rw [l]
  constructor
  · rintro ⟨a,q,i,n,e⟩
    obtain ⟨na,hq⟩ := childName H nt i
    obtain rfl := uniq (S.auto f hf) e (idF q hq)
    obtain rfl := ((T f hf).1 a).unique n (ih a (.inr ⟨_,i⟩) na)
    exact i
  intro i
  obtain ⟨ns,hp⟩ := childName H nt i
  exact ⟨s,p,i,ih s (.inr ⟨p,i⟩) ns,idF p hp⟩

theorem preUndo (hf : E f D) (hg : E g D) (iv : inv E f g)
    (nx : isName E P x) (u : trName E c f x y) : trName E c g y x := by
  obtain ⟨i,hi,l⟩ := S.group.2.2 g hg f hf
  have idF (p) (hp : E p P) : graphValue E i p p := by
    obtain ⟨a,k,_⟩ := (S.auto f hf).fn.1.2 p hp
    exact l p a p k (iv p a k)
  obtain ⟨z,v,_⟩ := (T g hg).1 y
  have e := ((T i hi).1 x).unique (preComposition H S T hg hf hi l x nx y z u v)
    (identityAct H S T hi idF x nx)
  exact e ▸ v

private theorem conjugateFix (hf : E f D) (hg : E g D) (hh : E h D)
    (l : conjugate E f g h) (nx : isName E P x) (u : trName E c f x y) :
    trName E c g x x ↔ trName E c h y y := by
  obtain ⟨k,hk,m⟩ := S.group.2.2 f hf g hg
  have r : comp E h f k := by
    intro p a b v w
    obtain ⟨q,i,_⟩ := (S.auto g hg).fn.1.2 p (src (S.auto f hf) v)
    obtain ⟨d,j,_⟩ := (S.auto f hf).fn.1.2 q (dst (S.auto g hg) i)
    obtain rfl := uniq (S.auto h hh) w (l p q a d i v j)
    exact m _ _ _ i j
  constructor
  · intro e
    obtain ⟨z,v,_⟩ := (T h hh).1 y
    have eq := ((T k hk).1 x).unique (preComposition H S T hh hf hk r x nx y z u v)
      (preComposition H S T hf hg hk m x nx x y e u)
    exact eq ▸ v
  intro e
  obtain ⟨t,v,_⟩ := (T g hg).1 x
  obtain ⟨z,w,_⟩ := (T f hf).1 t
  have eq := ((T k hk).1 x).unique (preComposition H S T hf hg hk m x nx t z v w)
    (preComposition H S T hh hf hk r x nx y y u e)
  subst z
  obtain ⟨i,hi,iv⟩ := S.group.2.1 f hf
  have et := ((T i hi).1 y).unique (preUndo H S T hf hi iv ((T g hg).2 _ _ nx v).1 w)
    (preUndo H S T hf hi iv nx u)
  exact et ▸ v

private theorem moveSym (hf : E f D) (nx : isName E P x) (u : trName E c f x y)
    (sx : symmetric E c D F x) : symmetric E c D F y := by
  obtain ⟨U,hu,s⟩ := sx
  obtain ⟨V,hv,v⟩ := S.normal f hf U hu
  refine ⟨V,hv,fun h => (v h).trans ?_⟩
  constructor
  · rintro ⟨hh,g,j,l⟩
    obtain ⟨hg,e⟩ := (s g).mp j
    exact ⟨hh,(conjugateFix H S T hf hg hh l nx u).mp e⟩
  rintro ⟨hh,e⟩
  obtain ⟨i,hi,iv⟩ := S.group.2.1 f hf
  obtain ⟨k,hk,m⟩ := S.group.2.2 h hh f hf
  obtain ⟨g,hg,n⟩ := S.group.2.2 i hi k hk
  have l : conjugate E f g h := by
    intro p q a b d r t
    obtain ⟨b',j,_⟩ := (S.auto h hh).fn.1.2 a (dst (S.auto f hf) r)
    obtain ⟨q',w,_⟩ := (S.auto i hi).fn.1.2 b' (dst (S.auto h hh) j)
    obtain rfl := uniq (S.auto g hg) d (n _ _ _ (m _ _ _ r j) w)
    obtain rfl := (S.auto i hi).inj w (iv _ _ t)
    exact j
  exact ⟨hh,g,(s g).mpr ⟨hg,(conjugateFix H S T hf hg hh l nx u).mpr e⟩,l⟩

theorem preMoveHS (hf : E f D) (x) : HS E c P D F x → ∀ y, trName E c f x y → HS E c P D F y := by
  refine inductionOn H (fun x => HS E c P D F x → ∀ y, trName E c f x y → HS E c P D F y)
    ((hsF c (some (0 : Fin 4)) (some 1) (some 2) v0).imp
      (univ ((mapF c (↑₂ 3) v1 v0).imp (hsF c (↑₂ 0) (↑₂ 1) (↑₂ 2) v0)))) ![P,D,F,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,hsReal,mapReal,Option.elim]
    rfl
  intro t ih ht y l
  obtain ⟨nt,st,j⟩ := (unfoldHS H c P D F t).mp ht
  obtain ⟨ny,k⟩ := (T f hf).2 _ _ nt l
  refine (unfoldHS H c P D F y).mpr ⟨ny,moveSym H S T hf nt l st,?_⟩
  intro a b r
  obtain ⟨s,p,i,m,_⟩ := (k a b).mp r
  exact ih s (.inr ⟨p,i⟩) (j s p i) a m

theorem preCheckFixed (Lw : laws E N) (x) : ∀ y, check E N o x y →
    HS E c P D F y ∧ ∀ f, E f D → trName E c f y y := by
  refine inductionOn H (fun x => ∀ y, check E N o x y →
    HS E c P D F y ∧ ∀ f, E f D → trName E c f y y)
    (univ ((mapF N.checkF (↑₂ (0 : Fin 4)) v1 v0).imp
      (hsF c (↑₂ 1) (↑₂ 2) (↑₂ 3) v0 ⊓ Core.ball (↑₂ 2) (mapF c v0 v1 v1)))) ![o,P,D,F] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,hsReal,mapReal,Option.elim,
      Core.ball,Formula.realize_inf,memReal]
    rfl
  intro t ih y hy
  have l := (Lw.2.2.1 o).2 _ _ hy
  have ny : isName E P y := by
    apply (unfoldName H P y).mpr
    intro z hz
    obtain ⟨i,hi,s,hs,k⟩ := (l z).mp hz
    exact ⟨s,(ih i (.inl hi) s hs).1.1,o,S.pos.2.1,k⟩
  have child {s p} (r : graphValue E y s p) :
      p = o ∧ HS E c P D F s ∧ ∀ f, E f D → trName E c f s s := by
    obtain ⟨z,hz,k⟩ := r
    obtain ⟨i,hi,b,hb,m⟩ := (l z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
    exact ⟨rfl,ih i (.inl hi) _ hb⟩
  have fixY (f) (hf : E f D) : trName E c f y y := by
    obtain ⟨w,k,_⟩ := (T f hf).1 y
    obtain ⟨nw,j⟩ := (T f hf).2 _ _ ny k
    suffices w = y by exact this ▸ k
    apply nameExt H nw ny
    intro a b
    rw [j]
    constructor
    · rintro ⟨s,p,r,u,v⟩
      obtain ⟨e,_,d⟩ := child r
      subst p
      obtain rfl := uniq (S.auto f hf) v (S.fixed f hf)
      obtain rfl := ((T f hf).1 s).unique u (d f hf)
      exact r
    intro i
    obtain ⟨e,_,d⟩ := child i
    subst b
    exact ⟨a,o,i,d f hf,S.fixed f hf⟩
  obtain ⟨U,hu⟩ := S.nonempty
  have top := S.up U D hu (S.valid U hu).1 (fun _ => id) S.group
  exact ⟨(unfoldHS H c P D F y).mpr ⟨ny,⟨D,top,fun f =>
    ⟨fun h => ⟨h,fixY f h⟩,And.left⟩⟩,fun _ _ i => (child i).2.1⟩,fixY⟩

private theorem rankMove (Lw : laws E N) (hf : E f D) (x) :
    isName E P x → ∀ y, trName E c f x y → ∀ r, nameRank E N x r → nameRank E N y r := by
  refine inductionOn H (fun x => isName E P x → ∀ y, trName E c f x y →
    ∀ r, nameRank E N x r → nameRank E N y r)
    ((namedF (some (0 : Fin 2)) v0).imp (univ ((mapF c (↑₂ 1) v1 v0).imp
      (univ ((closedApp N.rankF v2 v0).imp (closedApp N.rankF v1 v0)))))) ![P,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,namedReal,mapReal,closedReal,Option.elim]
    rfl
  intro t ih nt y k r hr
  have l := (T f hf).2 _ _ nt k
  have rk := Lw.2.2.2.2.2
  obtain ⟨b,hb,_⟩ := rk.1 y
  suffices r = b by exact this.symm ▸ hb
  apply extSet H
  intro i
  rw [(rk.2 _ _ hr).2,(rk.2 _ _ hb).2]
  constructor
  · rintro ⟨s,⟨p,m⟩,a,ha,d⟩
    obtain ⟨ns,hp⟩ := childName H nt m
    obtain ⟨q,j,_⟩ := (S.auto f hf).fn.1.2 p hp
    obtain ⟨z,u,_⟩ := (T f hf).1 s
    exact ⟨z,⟨q,(l.2 _ _).mpr ⟨s,p,m,u,j⟩⟩,a,ih s (.inr ⟨p,m⟩) ns z u a ha,d⟩
  rintro ⟨z,⟨q,j⟩,a,ha,d⟩
  obtain ⟨s,p,m,u,_⟩ := (l.2 _ _).mp j
  obtain ⟨b,hb,_⟩ := rk.1 s
  obtain rfl := (rk.1 z).unique ha (ih s (.inr ⟨p,m⟩) (childName H nt m).1 z u b hb)
  exact ⟨s,⟨p,m⟩,_,hb,d⟩

private theorem valueMove (Lw : laws E N) (hf : E f D) {G K}
    (e : elts E K = direct E f (elts E G)) (x) :
    isName E P x → ∀ y, trName E c f x y → ∀ r, val E N G x r → val E N K y r := by
  refine inductionOn H (fun x => isName E P x → ∀ y, trName E c f x y →
    ∀ r, val E N G x r → val E N K y r)
    ((namedF (some (0 : Fin 4)) v0).imp (univ ((mapF c (↑₂ 1) v1 v0).imp
      (univ ((mapF N.valF (↑₃ 2) v2 v0).imp (mapF N.valF (↑₃ 3) v1 v0)))))) ![P,f,G,K] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,namedReal,mapReal,Option.elim]
    rfl
  intro t ih nt y k r hr
  have l := (T f hf).2 _ _ nt k
  have V := Lw.2.2.2.2.1
  obtain ⟨b,hb,_⟩ := (V K).1 y
  suffices r = b by exact this.symm ▸ hb
  apply extSet H
  intro i
  rw [(V G).2 _ _ hr,(V K).2 _ _ hb]
  constructor
  · rintro ⟨s,⟨p,hp,m⟩,d⟩
    obtain ⟨ns,pp⟩ := childName H nt m
    obtain ⟨q,j,_⟩ := (S.auto f hf).fn.1.2 p pp
    obtain ⟨z,u,_⟩ := (T f hf).1 s
    exact ⟨z,⟨q,(Set.ext_iff.mp e q).mpr ⟨p,hp,j⟩,(l.2 _ _).mpr ⟨s,p,m,u,j⟩⟩,
      ih s (.inr ⟨p,m⟩) ns z u i d⟩
  rintro ⟨z,⟨q,hq,j⟩,d⟩
  obtain ⟨s,p,m,u,w⟩ := (l.2 _ _).mp j
  obtain ⟨a,ha,v⟩ := (Set.ext_iff.mp e q).mp hq
  obtain rfl := (S.auto f hf).inj w v
  obtain ⟨b,hb,_⟩ := (V G).1 s
  obtain rfl := ((V K).1 z).unique d (ih s (.inr ⟨_,m⟩) (childName H nt m).1 z u b hb)
  exact ⟨s,⟨_,ha,m⟩,hb⟩
end

section
variable (H : modelsZF E) (S : System E P R o D F) (T : Acts E c P D)
include H S T

theorem composition (hf : E f D) (hg : E g D) (hh : E h D) (l : comp E f g h)
    (x) : isName E P x → ∀ y z, trName E c g x y → trName E c f y z → trName E c h x z :=
  preComposition H (toPreSystem S) T hf hg hh l x

theorem undo (hf : E f D) (hg : E g D) (iv : inv E f g)
    (nx : isName E P x) (u : trName E c f x y) : trName E c g y x :=
  preUndo H (toPreSystem S) T hf hg iv nx u

theorem moveHS (hf : E f D) (x) : HS E c P D F x → ∀ y, trName E c f x y → HS E c P D F y :=
  preMoveHS H (toPreSystem S) T hf x

theorem checkFixed (Lw : laws E N) (x) : ∀ y, check E N o x y →
    HS E c P D F y ∧ ∀ f, E f D → trName E c f y y :=
  preCheckFixed H (toPreSystem S) T Lw x

end

private def boundF (N : Names.Codes) : Rel 1 :=
  univ ((namedF (↑₃ 0) v0 ⊓ closedApp N.rankF v0 v2).imp (mem v0 v1))

private def bound (E : A → A → Prop) (N : Names.Codes) (P a B : A) :=
  ∀ x, isName E P x ∧ nameRank E N x a → E x B

private theorem boundReal (N : Names.Codes) (P a b : A) :
    instanceRel E (boundF N) (fun _ => P) a b ↔ bound E N P a b := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,boundF,univClause,Formula.realize_imp,
    Formula.realize_inf,namedReal,closedReal,memReal,Option.elim,bound,nameRank]

private theorem gather (H : modelsZF E) (N : Names.Codes) (P a : A)
    (ih : ∀ r, E r a → ∃ B, bound E N P r B) : ∃ U, ∀ x, level E N P a x → E x U := by
  obtain ⟨C,hc⟩ := collectionScheme E H (boundF N) (fun _ => P) a (by
    intro r hr
    obtain ⟨b,hb⟩ := ih r hr
    exact ⟨b,(boundReal N P r b).mpr hb⟩)
  obtain ⟨U,hu⟩ := unionSet H C
  refine ⟨U,?_⟩
  rintro x ⟨nx,r,hr,k⟩
  obtain ⟨b,hb,l⟩ := hc r hr
  exact (hu x).mpr ⟨b,hb,(boundReal N P r b).mp l x ⟨nx,k⟩⟩

private theorem boundRank (H : modelsZF E) (Lw : laws E N) (P a : A) :
    ∃ B, bound E N P a B := by
  refine inductionOn H (fun a => ∃ B, bound E N P a B)
    (exist (boundF N)) (fun _ => P) ?_ ?_ a
  · intro r
    let _ := interpret E
    simp only [point,Core.satisfies,existClause]
    exact exists_congr fun b => boundReal N P r b
  intro r ih
  obtain ⟨U,hu⟩ := gather H N P r (fun i hi => ih i (.inl hi))
  obtain ⟨d,hd,_⟩ := existsProduct E H U P
  obtain ⟨B,hb⟩ := power H d
  refine ⟨B,?_⟩
  rintro x ⟨nx,k⟩
  apply (hb x).mpr
  intro z hz
  obtain ⟨s,ns,p,hp,j⟩ := (unfoldName H P x).mp nx z hz
  have rk := Lw.2.2.2.2.2
  obtain ⟨i,l,_⟩ := rk.1 s
  have hi := ((rk.2 _ _ k).2 i).mpr ⟨s,⟨p,z,hz,j⟩,i,l,.inr rfl⟩
  exact (hd z).mpr ⟨s,hu s ⟨ns,i,hi,l⟩,p,hp,j⟩

private def levelF (N : Names.Codes) (P a x : α) :=
  namedF P x ⊓ Core.bex a (closedApp N.rankF (↑₁ x) v0)

private theorem levelReal (N : Names.Codes) (P a x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (levelF N P a x) s ↔ level E N (s P) (s a) (s x) := by
  let _ := interpret E
  simp only [levelF,Core.bex,existClause,Formula.realize_inf,memReal,namedReal,closedReal,
    Option.elim,level,nameRank]

theorem bounded (H : modelsZF E) (Lw : laws E N) (c : Rel 1) (P D F a : A) :
    (∃ B, ∀ x, E x B ↔ level E N P a x) ∧
    ∃ B, ∀ x, E x B ↔ level E N P a x ∧ HS E c P D F x := by
  obtain ⟨U,hu⟩ := gather H N P a (fun r _ => boundRank H Lw P r)
  obtain ⟨B,hb⟩ := cut H U (level E N P a)
    (levelF N (some (0 : Fin 2)) (some 1) v0) ![P,a] (by
      intro x
      exact levelReal N _ _ _ _)
  have e (x) := (hb x).trans (and_iff_right_of_imp (hu x))
  obtain ⟨C,hc⟩ := cut H B (HS E c P D F)
    (hsF c (some (0 : Fin 3)) (some 1) (some 2) v0) ![P,D,F] (by
      intro x
      exact hsReal c _ _ _ _ _)
  exact ⟨⟨B,e⟩,C,fun x => (hc x).trans (and_congr_left' (e x))⟩

open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
theorem preGround : Specs.JointFoundations.FND02.Symmetry.preGround_type.{w} := by
  obtain ⟨c,hc⟩ := buildMap.{w} false
  refine ⟨c,?_⟩
  intro A _ E H N Lw P R o D F S
  have T : Acts E c P D := fun f hf => hc E H P P f (fun _ _ l => dst (S.auto f hf) l)
  refine ⟨T,fun _ hf _ hg _ hh l x y z nx => preComposition H S T hf hg hh l x nx y z,
    unfoldHS H c P D F,?_,bounded H Lw c P D F,preCheckFixed H S T Lw,?_⟩
  · intro f hf x y nx k
    obtain ⟨g,hg,iv⟩ := S.group.2.1 f hf
    have v := preUndo H S T hf hg iv nx k
    have ny := ((T f hf).2 _ _ nx k).1
    refine ⟨fun r => ⟨rankMove H S T Lw hf x nx y k r,rankMove H S T Lw hg y ny x v r⟩,
      ⟨fun h => preMoveHS H S T hf x h y k,fun h => preMoveHS H S T hg y h x v⟩,?_⟩
    intro G K e z
    have m := valueMove H S T Lw hf e x nx y k
    refine ⟨m z,fun vz => ?_⟩
    obtain ⟨a,va,_⟩ := (Lw.2.2.2.2.1 G).1 x
    exact ((Lw.2.2.2.2.1 K).1 y).unique (m a va) vz ▸ va
  intro G g
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨x,k,_⟩ := (Lw.2.2.1 o).1 z
    obtain ⟨p,hp⟩ := g.2.1
    have ho := g.2.2.1 p hp o S.pos.2.1 (S.pos.2.2 p (g.1 p hp))
    exact ⟨x,(preCheckFixed H S T Lw z x k).1,(checkFacts H Lw P o G S.pos.2.1 ho z x k).2⟩
  · rintro z ⟨x,hx,v⟩ t ht
    obtain ⟨s,⟨p,_,j⟩,vs⟩ := ((Lw.2.2.2.2.1 G).2 x z v t).mp ht
    exact ⟨s,((unfoldHS H c P D F x).mp hx).2.2 s p j,vs⟩
  rintro z ⟨x,hx,v⟩
  exact ⟨x,hx.1,v⟩

theorem ground : Specs.JointFoundations.FND02.Symmetry.ground_type.{w} := by
  obtain ⟨c,h⟩ := preGround.{w}
  refine ⟨c,?_⟩
  intro A _ E H N l P R o D F S
  exact h E H N l P R o D F (toPreSystem S)

private theorem mapGeneric (H : modelsZF E) (j : Auto E P R f) {G} (g : genericOver E P R G) :
    genericOver E P R (direct E f G) := by
  have d := g.1
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rintro a ⟨p,_,k⟩
    exact dst j k
  · obtain ⟨p,hp⟩ := d.2.1
    obtain ⟨a,k,_⟩ := j.fn.1.2 p (d.1 p hp)
    exact ⟨a,p,hp,k⟩
  · rintro a ⟨p,hp,k⟩ b hb l
    obtain ⟨q,m⟩ := (j.onto b).mp hb
    exact ⟨q,d.2.2.1 p hp q (src j m) ((j.order k m).mpr l),m⟩
  · rintro a ⟨p,hp,k⟩ b ⟨q,hq,m⟩
    obtain ⟨r,hr,u,v⟩ := d.2.2.2 p hp q hq
    obtain ⟨s,l,_⟩ := j.fn.1.2 r (d.1 r hr)
    exact ⟨s,⟨r,hr,l⟩,(j.order l k).mp u,(j.order l m).mp v⟩
  intro B hb
  obtain ⟨U,hu⟩ := cut H P (fun p => ∃ a, E a B ∧ graphValue E f p a)
    (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![B,f] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  have du : dense E P R U := by
    refine ⟨fun p h => ((hu p).mp h).1,?_⟩
    intro p hp
    obtain ⟨a,k,_⟩ := j.fn.1.2 p hp
    obtain ⟨b,hb',l⟩ := hb.2 a (dst j k)
    obtain ⟨q,m⟩ := (j.onto b).mp (hb.1 b hb')
    exact ⟨q,(hu q).mpr ⟨src j m,b,hb',m⟩,(j.order m k).mpr l⟩
  obtain ⟨p,hp,k⟩ := g.2 U du
  obtain ⟨_,a,ha,l⟩ := (hu p).mp k
  exact ⟨a,⟨p,hp,l⟩,ha⟩

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
section
variable {M G K : ZFSet.{u}} [Nonempty ↥M] {P R f o : ↥M}

private theorem externalMove (tr : transSet Vmem M) (H : modelsZF (B M))
    (Lw : laws (M := ZFSet.{u}) Vmem N)
    (j : Auto (B M) P R f)
    (T : translates (B M) P P (graphValue (B M) f) (trName (B M) c f))
    (e : {a : ↥M | a.val ∈ K} = direct (B M) f {x | x.val ∈ G})
    (z : ZFSet.{u}) :
    ∀ x y : ↥M, isName (B M) P x → trName (B M) c f x y →
    val Vmem N G x.val z → val Vmem N K y.val z := by
  have vg := Lw.2.2.2.2.1 G
  have vk := Lw.2.2.2.2.1 K
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro x y nx k v
    obtain ⟨w,vw,_⟩ := vk.1 y.val
    have l := (T.2 x y nx k).2
    suffices z = w by exact this.symm ▸ vw
    apply ZFSet.ext
    intro t
    refine (vg.2 _ _ v t).trans (Iff.trans ?_ (vk.2 _ _ vw t).symm)
    constructor
    · rintro ⟨s,⟨p,hp,m⟩,d⟩
      have ht := (vg.2 _ _ v t).mpr ⟨s,⟨p,hp,m⟩,d⟩
      obtain ⟨hs,mp,r⟩ := graphDown tr (x := x) m
      obtain ⟨ns,pp⟩ := childName H nx r
      obtain ⟨q,a,_⟩ := j.fn.1.2 _ pp
      obtain ⟨b,u,_⟩ := T.1 ⟨s,hs⟩
      have hq : q.val ∈ K := (Set.ext_iff.mp e q).mpr ⟨⟨p,mp⟩,hp,a⟩
      exact ⟨b.val,⟨q.val,hq,graphUp tr ((l b q).mpr ⟨_,_,r,u,a⟩)⟩,ih t ht _ _ ns u d⟩
    rintro ⟨b,⟨q,hq,m⟩,d⟩
    obtain ⟨hb,mq,r⟩ := graphDown tr (x := y) m
    obtain ⟨s,p,i,u,a⟩ := (l _ _).mp r
    obtain ⟨p',hp,a'⟩ := (Set.ext_iff.mp e ⟨q,mq⟩).mp hq
    have ep := j.inj a' a
    subst p'
    obtain ⟨t',d',_⟩ := vg.1 s.val
    have ht' := (vg.2 _ _ v t').mpr ⟨s.val,⟨p.val,hp,graphUp tr i⟩,d'⟩
    have et := (vk.1 b).unique (ih t' ht' _ _ (childName H nx i).1 u d') d
    exact ⟨s.val,⟨p.val,hp,graphUp tr i⟩,et ▸ d'⟩

private theorem externalCheck (tr : transSet Vmem M) (H : modelsZF (B M))
    (Lw : laws (M := ZFSet.{u}) Vmem N) {J : Names.Codes} (l : laws (B M) J)
    (ho : o.val ∈ G) (x : ZFSet.{u}) :
    ∀ hx : x ∈ M, ∀ y : ↥M, check (B M) J o ⟨x,hx⟩ y → val Vmem N G y.val x := by
  have V := Lw.2.2.2.2.1 G
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx y hy
    have k := (l.2.2.1 o).2 _ _ hy
    obtain ⟨w,v,_⟩ := V.1 y.val
    suffices w = x by exact this ▸ v
    apply ZFSet.ext
    intro t
    refine (V.2 _ _ v t).trans ?_
    constructor
    · rintro ⟨s,⟨p,_,m⟩,d⟩
      obtain ⟨hs,mp,i,hi,r⟩ := graphDown tr (x := y) m
      obtain ⟨a,ha,b,hb,j⟩ := (k i).mp hi
      have eq := ((pairEquality (B M) H _ _ _ _ _ _ r j).mp rfl).1
      subst b
      have et := (V.1 s).unique (ih a.val ha a.property _ hb) d
      exact et ▸ (show a.val ∈ x from ha)
    intro ht
    let a : ↥M := ⟨t,tr x hx t ht⟩
    obtain ⟨b,hb,_⟩ := (l.2.2.1 o).1 a
    obtain ⟨i,j,_⟩ := pairExists (B M) H b o
    have m : graphValue (B M) y b o := ⟨i,(k i).mpr ⟨a,ht,b,hb,j⟩,j⟩
    exact ⟨b.val,⟨o.val,ho,graphUp tr m⟩,ih t ht a.property b hb⟩
end

theorem preActual : Specs.JointFoundations.FND02.Symmetry.preActual_type.{u} := by
  obtain ⟨C,N,Lw,h⟩ := forcingTheorem.{u}
  refine ⟨Reduction.localTests,C,N,Lw,?_⟩
  intro α φ
  obtain ⟨code,T,sub,k⟩ := h φ
  refine ⟨code,T,sub,?_,?_⟩
  · intro M g _
    exact ((k M g.2.1).2 g.2.2.2.1).2.2.2
  intro M _ tr H P R o D F S c act G gen
  obtain ⟨_,na,_,_⟩ := (k M tr).1 H
  constructor
  · intro f hf
    have j := S.auto f hf
    have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
    have gi := mapGeneric H j g
    let K := ZFSet.sep (fun a => ∃ h : a ∈ M, (⟨a,h⟩ : ↥M) ∈
      direct (B M) f {p | p.val ∈ G}) P.val
    have e : {a : ↥M | a.val ∈ K} = direct (B M) f {p | p.val ∈ G} := by
      ext a
      exact ZFSet.mem_sep.trans ⟨fun h => h.2.choose_spec,fun h => ⟨gi.1.1 a h,a.property,h⟩⟩
    have genK := (ExternalGround.groundGeneric M tr P R K
      (fun _ h => (ZFSet.mem_sep.mp h).1)).mp (by rw [e]; exact gi)
    refine ⟨K,genK,e,?_⟩
    intro x y nx u z
    have m (z) := externalMove tr H Lw j (act f hf) e z x y nx u
    refine ⟨m z,fun vz => ?_⟩
    obtain ⟨a,va,_⟩ := (Lw.2.2.2.2.1 G).1 x.val
    exact ((Lw.2.2.2.2.1 K).1 y.val).unique (m a va) vz ▸ va
  -- Form the full extension directly from the original preorder names.
  let X := {x : ↥M // name Vmem N P.val x.val}
  have vt := (Lw.2.2.2.2.1 G).1
  let value := fun x : X => (vt x.val.val).exists.choose
  let U := ZFSet.range value
  have hu (z) : z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z := by
    refine ZFSet.mem_range.trans ?_
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.val.property,x.property,(vt x.val.val).exists.choose_spec⟩
    rintro ⟨x,hx,n,v⟩
    exact ⟨⟨⟨x,hx⟩,n⟩,(vt x).unique (vt x).exists.choose_spec v⟩
  let sym := fun z => ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z
  have incl (z) (hz : sym z) : z ∈ U := by
    obtain ⟨x,n,v⟩ := hz
    exact (hu z).mpr ⟨x.val,x.property,(na P x).mp n.1,v⟩
  let W := ZFSet.sep sym U
  have hw (z) : z ∈ W ↔ sym z := ZFSet.mem_sep.trans (and_iff_right_of_imp (incl z))
  refine ⟨W,U,hu,hw,?_,?_,fun _ h => (ZFSet.mem_sep.mp h).1⟩
  · intro z hz t ht
    obtain ⟨x,n,v⟩ := (hw z).mp hz
    obtain ⟨s,⟨p,_,i⟩,vs⟩ := ((Lw.2.2.2.2.1 G).2 _ _ v t).mp ht
    obtain ⟨hs,mp,r⟩ := graphDown tr (x := x) i
    exact (hw t).mpr ⟨⟨s,hs⟩,((unfoldHS H c P D F x).mp n).2.2 _ _ r,vs⟩
  intro z hz
  obtain ⟨J,_,j⟩ := names.{u+1}
  have l := ((j (B M)).2 H).1
  obtain ⟨x,ck,_⟩ := (l.2.2.1 o).1 ⟨z,hz⟩
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have ho : o.val ∈ G := g.1.2.2.1 p hp o S.pos.2.1 (S.pos.2.2 p (g.1.1 p hp))
  exact (hw z).mpr ⟨x,(preCheckFixed H S act l _ x ck).1,externalCheck tr H Lw l ho z hz x ck⟩

theorem actual : Specs.JointFoundations.FND02.Symmetry.actual_type.{u} := by
  obtain ⟨tests,C,N,l,h⟩ := preActual.{u}
  refine ⟨tests,C,N,l,?_⟩
  intro α φ
  obtain ⟨code,T,sub,k,b⟩ := h φ
  refine ⟨code,T,sub,k,?_⟩
  intro M _ tr H P R o D F S
  exact b M tr H P R o D F (toPreSystem S)

end JointFoundations.FND02.Symmetry
