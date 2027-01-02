import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenSystem
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Homogeneity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalEvenSystem
open PreExtender TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalPrefixes InternalIteration
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {A D T L R Γ F : M} {N : M → Set M} {j : M → M → M → M}

open D01_09c2 TypeArchive
set_option maxHeartbeats 800000

theorem alphabet (h : assumptions W P A) (hd : ∀ x, W.r x D ↔ inV W x P.δ) :
    ∃ e, Bijection W D P.δ e := by
  have Z := zfc h
  have I := (D01_09c1.woodinSize W.r Z P.δ h.1).1
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r (zf h) Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 P.δ h.1.1.1).exists
  have eq : D = K := setExt (zf h) fun x => (hd x).trans (inVIff (zf h) V hK x)
  subst K
  have card := ((rankSizes W.r (zf h) (Z _ (.inl rfl)) (fun _ => P.δ) () I
    q Fin.elim0 _ V).2 D hK).2
  obtain ⟨e,g,b,i⟩ := card.2.1
  refine ⟨e,g,fun x y v => (b y).mpr ⟨x,v⟩,fun y hy => ?_⟩
  obtain ⟨x,v⟩ := (b y).mp hy
  exact ⟨x,v,fun z w => i z x y w v⟩

variable {e U q p n m x y s t a b X δ : M}

theorem collectGraph (Z : modelsZF W.r) {B : M → M → Prop}
    (d : Reflection.D W.r (fun f : Bool → M => B (f true) (f false)))
    (tot : ∀ i, W.r i n → ∃! y, B i y) :
    ∃ g, graphOn W.r g n ∧ ∀ i y, graphValue W.r g i y ↔ W.r i n ∧ B i y := by
  obtain ⟨_,φ,v,eq⟩ := Reflection.D.binary (R := B) d
  obtain ⟨g,h,k⟩ := (exactGraph W.r Z φ v n (by simp only [eq]; exact tot)).exists
  exact ⟨g,h,by simp only [k,eq]; intro _ _; trivial⟩

def Letter (W : World M) (e q i z : M) :=
  ∃ x a b, graphValue W.r q i (W.pair x a) ∧ graphValue W.r e a b ∧ z = W.pair x b

def ImageWord (W : World M) (e q p : M) :=
  ∃ n, graphOn W.r q n ∧ graphOn W.r p n ∧
    ∀ i, W.r i n → ∃ z, Letter W e q i z ∧ graphValue W.r p i z

theorem dLetter (Z : modelsZF W.r) {α : Type} (q i z : α) :
    Reflection.D W.r (fun f => Letter W e (f q) (f i) (f z)) := by
  unfold Letter
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.ex
  refine Reflection.D.and (dTermValue _ _ ?_) (Reflection.D.and (dgraph _ _ _) (dpair Z _ _ _))
  apply tpair Z <;> refine tvar _

theorem dImageWord (Z : modelsZF W.r) : Def₂ W.r (ImageWord W e) := by
  intro α i j
  unfold ImageWord
  repeat' first | refine dGraph _ _ | refine dLetter Z _ _ _ | refine graphD _ _ _ _
                | refine Reflection.D.mem _ _ _ | apply Reflection.D.ex | apply Reflection.D.all
                | apply Reflection.D.imp | apply Reflection.D.and

omit [Nonempty M] in
theorem uniqueLetter (g : graphOn W.r q n) (he : Bijection W D δ e)
    {i} (u : Letter W e q i a) (v : Letter W e q i b) : a = b := by
  obtain ⟨x,c,d,r,k,rfl⟩ := u
  obtain ⟨y,l,f,r',k',rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := W.pair_injective (vals g r r')
  rw [vals he.1 k k']

theorem graphExt (Z : modelsZF W.r) (g : graphOn W.r q n) (h : graphOn W.r p n)
    (eq : ∀ i, W.r i n → ∀ a b, graphValue W.r q i a → graphValue W.r p i b → a = b) :
    q = p := by
  apply setExt Z
  have sub : setIncl W.r q p := graphSub Z g fun i hi a ha => by
    obtain ⟨b,hb⟩ := (h.1.1 i).mp hi
    rwa [eq i hi a b ha hb]
  have rev : setIncl W.r p q := graphSub Z h fun i hi b hb => by
    obtain ⟨a,ha⟩ := (g.1.1 i).mp hi
    rwa [← eq i hi a b ha hb]
  exact fun i => ⟨sub i,rev i⟩

theorem imageExists (Z : modelsZF W.r) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (hq : W.r q R) : ∃! p, ImageWord W e q p := by
  obtain ⟨n,_,g,letters⟩ := tr.1 q hq
  have tot (i) (hi : W.r i n) : ∃! z, Letter W e q i z := by
    obtain ⟨c,hc⟩ := (g.1.1 i).mp hi
    obtain ⟨x,a,_,ha,k⟩ := letters i c hc
    obtain rfl := (pairExists W.r Z _ _).unique k (W.pairs x a)
    obtain ⟨b,v⟩ := (he.1.1.1 a).mp ha
    have l : Letter W e q i (W.pair x b) := ⟨x,a,b,hc,v,rfl⟩
    exact ⟨_,l,fun _ u => uniqueLetter g he u l⟩
  obtain ⟨p,gp,hp⟩ := collectGraph Z (B := Letter W e q)
    ((dLetter (e := e) Z (0 : Fin 3) 1 2).sub ![.inr q,.inl true,.inl false]) tot
  refine ⟨p,⟨n,g,gp,fun i hi => ?_⟩,?_⟩
  · obtain ⟨z,hz⟩ := (tot i hi).exists
    exact ⟨z,hz,(hp i z).mpr ⟨hi,hz⟩⟩
  rintro r ⟨m,gm,gr,u⟩
  obtain rfl := graphDomain Z g gm
  apply graphExt Z gr gp
  intro i hi a b va vb
  obtain ⟨z,l,v⟩ := u i hi
  exact (vals gr va v).trans (uniqueLetter g he l ((hp i b).mp vb).2)

theorem renameExists (Z : modelsZF W.r) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) : ∃ U, Renamed W e R U := by
  obtain ⟨G,_,eq⟩ := collectGraph Z (B := ImageWord W e) (dImageWord Z true false)
    (fun _ h => imageExists Z tr he h)
  obtain ⟨U,hu⟩ := (existsRange W.r Z G).exists
  refine ⟨U,fun p => ?_⟩
  rw [hu p]
  simp only [eq,ImageWord,Letter]
  constructor
  · rintro ⟨q,h,n,g,k,r⟩
    refine ⟨q,n,h,g,k,fun i hi => ?_⟩
    obtain ⟨_,⟨x,a,b,u,v,rfl⟩,w⟩ := r i hi
    exact ⟨x,a,b,u,v,w⟩
  rintro ⟨q,n,h,g,k,r⟩
  refine ⟨q,h,n,g,k,fun i hi => ?_⟩
  obtain ⟨x,a,b,u,v,w⟩ := r i hi
  exact ⟨_,⟨x,a,b,u,v,rfl⟩,w⟩

theorem takeGraph (Z : modelsZF W.r) (g : graphOn W.r q n) (sub : setIncl W.r m n) :
    ∃ p, cut W.r q m p := by
  obtain ⟨p,gp,hp⟩ := collectGraph Z (B := graphValue W.r q) (dgraph q true false)
    (fun i hi => g.1.2 i (sub i hi))
  exact ⟨p,gp,graphSub Z gp fun i _ y v => ((hp i y).mp v).2⟩

theorem renamedTree (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U) : tree W.r P.ω P.X P.δ U := by
  have Z := zf h
  constructor
  · intro p hp
    obtain ⟨q,n,hq,g,gp,r⟩ := (ren p).mp hp
    obtain ⟨m,hm,gm,letters⟩ := tr.1 _ hq
    obtain rfl := graphDomain Z g gm
    refine ⟨n,hm,gp,fun i z v => ?_⟩
    obtain ⟨x,a,b,w,l,u⟩ := r i ((gp.1.1 i).mpr ⟨_,v⟩)
    obtain ⟨y,c,hy,_,k⟩ := letters _ _ w
    have eq := (pairExists W.r Z _ _).unique k (W.pairs y c)
    obtain ⟨rfl,rfl⟩ := W.pair_injective eq
    rw [vals gp v u]
    exact ⟨_,_,hy,he.2.1 _ _ l,W.pairs _ _⟩
  intro p hp n gp m hm t ct
  obtain ⟨q,k,hq,g,gk,r⟩ := (ren p).mp hp
  obtain rfl := graphDomain Z gp gk
  obtain ⟨l,hl,gl,_⟩ := tr.1 _ hq
  obtain rfl := graphDomain Z g gl
  have sub := (omegaOrder W.r Z _ (D01_09e1.omega h)).2 n hl |>.1 m hm
  obtain ⟨u,cu⟩ := takeGraph Z g sub
  refine (ren t).mpr ⟨u,m,tr.2 _ hq n g m hm u cu,cu.1,ct.1,fun i hi => ?_⟩
  obtain ⟨x,a,b,v,w,z⟩ := r i (sub i hi)
  obtain ⟨y,vy⟩ := (cu.1.1.1 i).mp hi
  obtain ⟨c,vc⟩ := (ct.1.1.1 i).mp hi
  exact ⟨x,a,b,vals g (gvSub cu.2 vy) v ▸ vy,w,vals gp (gvSub ct.2 vc) z ▸ vc⟩

def Related (W : World M) (e n t p : M) :=
  ∀ i, W.r i n → ∃ a b, graphValue W.r t i a ∧ graphValue W.r e a b ∧ graphValue W.r p i b

theorem convertSeq (Z : modelsZF W.r) {B : M → M → Prop} (d : Def₂ W.r B)
    (tot : ∀ a, W.r a D → ∃! b, B a b) (rng : ∀ a b, B a b → W.r b δ)
    (sq : Omega.finiteSeq W.r D n t) :
    ∃ p, Omega.finiteSeq W.r δ n p ∧
      ∀ i, W.r i n → ∃ a b, graphValue W.r t i a ∧ B a b ∧ graphValue W.r p i b := by
  let C (i b : M) := ∃ a, graphValue W.r t i a ∧ B a b
  have dc : Reflection.D W.r (fun f : Bool → M => C (f true) (f false)) :=
    Reflection.D.ex ((dgraph t (some true) none).and (d none (some false)))
  obtain ⟨p,g,hp⟩ := collectGraph Z (B := C) dc (n := n) (by
    intro i hi
    obtain ⟨a,v⟩ := (sq.1.1.1 i).mp hi
    have u := tot a (sq.2 _ _ v)
    obtain ⟨b,w⟩ := u.exists
    refine ⟨b,⟨a,v,w⟩,?_⟩
    rintro c ⟨x,r,k⟩
    obtain rfl := vals sq.1 v r
    exact u.unique k w)
  refine ⟨p,⟨g,fun i b v => ?_⟩,fun i hi => ?_⟩
  · obtain ⟨_,a,_,k⟩ := (hp i b).mp v
    exact rng a b k
  obtain ⟨b,v⟩ := (g.1.1 i).mp hi
  obtain ⟨_,a,r,k⟩ := (hp i b).mp v
  exact ⟨a,b,r,k,v⟩

omit [Nonempty M] in
theorem relatedCut {v w} (r : Related W e m t p)
    (gt : graphOn W.r t m) (gp : graphOn W.r p m) (sub : setIncl W.r n m)
    (ct : cut W.r t n v) (cp : cut W.r p n w) : Related W e n v w := by
  intro i hi
  obtain ⟨x,y,u,l,k⟩ := r _ (sub i hi)
  obtain ⟨a,va⟩ := (ct.1.1.1 i).mp hi
  obtain ⟨b,vb⟩ := (cp.1.1.1 i).mp hi
  exact ⟨x,y,vals gt (gvSub ct.2 va) u ▸ va,l,vals gp (gvSub cp.2 vb) k ▸ vb⟩

theorem nodeIff (Z : modelsZF W.r) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U)
    (gt : graphOn W.r t n) (gp : graphOn W.r p n) (r : Related W e n t p) :
    node W.r U n s p ↔ node W.r R n s t := by
  constructor
  · rintro ⟨v,hv,gv,k⟩
    obtain ⟨q,m,hq,gq,gm,u⟩ := (ren _).mp hv
    obtain rfl := graphDomain Z gv gm
    refine ⟨q,hq,gq,fun i hi => ?_⟩
    obtain ⟨x,y,c,vx,vy,vc,hc⟩ := k _ hi
    obtain rfl := (pairExists W.r Z _ _).unique hc (W.pairs x y)
    obtain ⟨z,a,b,va,ve,vb⟩ := u i hi
    obtain ⟨rfl,rfl⟩ := W.pair_injective (vals gv vc vb)
    obtain ⟨d,f,vd,vl,vf⟩ := r i hi
    obtain rfl := vals gp vy vf
    obtain rfl := (he.2.2 _ (he.2.1 _ _ ve)).unique ve vl
    exact ⟨_,_,_,vx,vd,va,W.pairs _ _⟩
  rintro ⟨q,hq,gq,k⟩
  obtain ⟨v,m,gm,gv,u⟩ := (imageExists Z tr he hq).exists
  obtain rfl := graphDomain Z gq gm
  have hv : W.r v U := by
    apply (ren _).mpr
    refine ⟨q,n,hq,gq,gv,fun i hi => ?_⟩
    obtain ⟨_,⟨x,a,b,w,l,rfl⟩,y⟩ := u _ hi
    exact ⟨x,a,b,w,l,y⟩
  refine ⟨v,hv,gv,fun i hi => ?_⟩
  obtain ⟨x,y,c,vx,vy,vc,hc⟩ := k _ hi
  obtain rfl := (pairExists W.r Z _ _).unique hc (W.pairs x y)
  obtain ⟨_,⟨z,a,b,va,ve,rfl⟩,vb⟩ := u i hi
  obtain ⟨rfl,rfl⟩ := W.pair_injective (vals gq vc va)
  obtain ⟨d,f,vd,vl,vf⟩ := r i hi
  obtain rfl := vals gt vy vd
  obtain rfl := vals he.1 ve vl
  exact ⟨_,_,_,vx,vf,vb,W.pairs _ _⟩

theorem projection (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U) (x : M) :
    projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x := by
  have Z := zf h
  have sub := (omegaOrder W.r Z _ (D01_09e1.omega h)).1
  constructor
  · rintro ⟨hx,p,gp,k⟩
    obtain ⟨t,gt,r⟩ := convertSeq Z (B := fun a b => graphValue W.r e b a)
      (fun i j => dgraph e j i) he.2.2
      (fun a b v => (he.1.1.1 b).mpr ⟨a,v⟩) gp
    have rt : Related W e P.ω t p := by
      intro i hi
      obtain ⟨a,b,u,l,v⟩ := r i hi
      exact ⟨b,a,v,l,u⟩
    refine ⟨hx,t,gt,fun n hn => ?_⟩
    obtain ⟨s,w,cs,cw,l⟩ := k n hn
    obtain ⟨v,cv⟩ := takeGraph Z gt.1 (sub _ hn)
    exact ⟨s,v,cs,cv,(nodeIff Z tr he ren cv.1 cw.1
      (relatedCut rt gt.1 gp.1 (sub _ hn) cv cw)).mp l⟩
  rintro ⟨hx,t,gt,k⟩
  obtain ⟨p,gp,r⟩ := convertSeq Z (B := graphValue W.r e)
    (fun i j => dgraph e i j) he.1.1.2 he.2.1 gt
  refine ⟨hx,p,gp,fun n hn => ?_⟩
  obtain ⟨s,v,cs,cv,l⟩ := k n hn
  obtain ⟨w,cw⟩ := takeGraph Z gp.1 (sub _ hn)
  exact ⟨s,w,cs,cw,(nodeIff Z tr he ren cv.1 cw.1
    (relatedCut r gt.1 gp.1 (sub _ hn) cv cw)).mpr l⟩

theorem coding {H : {C // Hierarchy W C}} {L₁}
    (h : assumptions W P A) (c : construction W P H T L L₁ R Γ)
    (hd : ∀ x, W.r x D ↔ inV W x P.δ) (he : Bijection W D P.δ e) :
    ∃ U, Renamed W e R U ∧ parameters W.r P.ω P.X P.δ U P.χ ∧
      ∀ x, projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x := by
  obtain ⟨V,hV,tr,_⟩ := c
  obtain rfl : D = V := setExt (zf h) fun x => (hd x).trans (hV x).symm
  obtain ⟨U,ren⟩ := renameExists (zf h) tr he
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  exact ⟨U,ren,⟨zfc h,D01_09e1.omega h,h.2.2.1,h.2.2.2.1,h.1.1.1,
    renamedTree h tr he ren,bd.1⟩,projection h tr he ren⟩

section Models
open InternalEvaluation
variable (fam : Family W P T L R Γ F N j)
  {c G d H r l k b' p' G' : M}
include fam

omit [Nonempty M] in
theorem root : N (W.num 0) = Set.univ := by
  rw [fam.models _ _ _ _ _ _ fam.start]
  exact Set.eq_univ_of_forall ((fam.stages _ _ _ _ _ _ fam.start).root _ W.zero)

omit [Nonempty M] in
theorem transitive (hs : word W.r P.ω P.X s) :
    SetTheory.transitiveModel W.r (N s) Core.ZFC ∧ ∀ x ∈ N s, j s s x = x := by
  obtain ⟨m,hm,g⟩ := hs
  obtain ⟨c,a,q,G,u⟩ := fam.total s m hm g
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ u u (fun _ h => h)
  have facts := fam.stages _ _ _ _ _ _ u
  constructor
  · rw [fam.models _ _ _ _ _ _ u]
    exact facts.models a an.1
  intro x hx
  exact (((facts.evaluated _ an.1).identity a (.inr rfl) _ _).mp (f _ hx)).2.symm

omit [Nonempty M] in
theorem stageAt (u : Entry W F s m c a q G) (v : Entry W F t n d b p H)
    (st : setIncl W.r s t) : N s = InternalIteration.Domain W.r P.ω d a := by
  rw [fam.models _ _ _ _ _ _ u]
  have stab := (fam.agree _ _ _ _ _ _ _ _ _ _ _ _ u v st).2.2.2.2.2
  exact Set.ext (stab.1 a (.inr rfl)).1

omit [Nonempty M] in
theorem elem (hs : word W.r P.ω P.X s) (ht : word W.r P.ω P.X t)
    (st : setIncl W.r s t) : embedding W.r (N s) (N t) (j s t) := by
  obtain ⟨m,hm,gs⟩ := hs
  obtain ⟨n,hn,gt⟩ := ht
  obtain ⟨c,a,q,G,u⟩ := fam.total s m hm gs
  obtain ⟨d,b,p,H,v⟩ := fam.total t n hn gt
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ u v st
  obtain ⟨o,w,g,eq,el⟩ := (fam.stages _ _ _ _ _ _ v).elementary _ _ an
  rw [stageAt fam u v st] at f ⊢
  rw [fam.models _ _ _ _ _ _ v]
  have mem (x) (hx : InternalIteration.Domain W.r P.ω d a x) :
      InternalIteration.Domain W.r P.ω d b (j s t x) := by
    obtain ⟨_,_,_,_,_,_,y,z,_⟩ := f x hx
    exact z _ _ y
  refine ⟨mem,fun {i} φ z => ?_⟩
  have e : g ∘ z = fun l => ⟨j s t (z l),mem _ (z l).property⟩ := by
    funext l
    exact (eq _ _).mp (f _ (z l).property)
  rw [← e]
  exact el φ z

omit [Nonempty M] in
theorem commute (hs : word W.r P.ω P.X s) (ht : word W.r P.ω P.X t)
    (hr : word W.r P.ω P.X r) (st : setIncl W.r s t) (tr : setIncl W.r t r)
    (x) (hx : x ∈ N s) : j t r (j s t x) = j s r x := by
  obtain ⟨mem,_⟩ := elem fam hs ht st
  obtain ⟨m,hm,gs⟩ := hs
  obtain ⟨n,hn,gt⟩ := ht
  obtain ⟨l,hl,gr⟩ := hr
  obtain ⟨c,a,q,G,u⟩ := fam.total s m hm gs
  obtain ⟨d,b,p,H,v⟩ := fam.total t n hn gt
  obtain ⟨k,y,z,K,w⟩ := fam.total r l hl gr
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ u v st
  obtain ⟨bn,g⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ v w tr
  have sr : setIncl W.r s r := fun i hi => tr i (st i hi)
  obtain ⟨cn,h⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ u w sr
  have stab := (fam.agree _ _ _ _ _ _ _ _ _ _ _ _ v w tr).2.2.2.2.2
  have lnk := (stab.1 b (.inr rfl)).2.2 a an.2.2.1
  have ev := (fam.stages _ _ _ _ _ _ w).evaluated y cn.2.1
  have dom := hx
  rw [stageAt fam u w sr] at dom
  apply (ev.total a y (.inr rfl) cn x dom).unique _ (h _ hx)
  exact (ev.compose a b y (.inr rfl) (lnk.1.mp an) bn _ _).mpr
    ⟨_,(lnk.2 _ _).mp (f _ hx),g _ (mem _ hx)⟩

end Models

section Collect
open InternalOddRound
variable {c G d H J v w : M}

def LabelAt (W : World M) (s n q v t : M) :=
  graphOn W.r t n ∧ ∀ i, W.r i n → ∃ x a b, graphValue W.r s i x ∧
    graphValue W.r q i (W.pair x a) ∧ graphValue W.r v a b ∧ graphValue W.r t i b

def ReadLabel (W : World M) (F J e s t : M) :=
  ∃ n c a q G v, Entry W F s n c a q G ∧
    W.r (W.pair (W.pair (W.pair (W.num 0) s) e) v) J ∧ LabelAt W s n q v t

theorem dReadLabel (Z : modelsZF W.r) :
    Reflection.D W.r (fun f : Bool → M => ReadLabel W F J e (f true) (f false)) := by
  have dh : Reflection.D W.r (fun f : Fin 4 → M => ReadLabel W (f 0) (f 1) e (f 2) (f 3)) := by
    unfold ReadLabel InternalPrefixes.Entry key LabelAt
    repeat' first | refine dTermValue _ _ ?_ | refine tmem _ ?_ | refine dGraph _ _
                  | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.all
                  | apply Reflection.D.imp
                  | refine tvar _ | apply tpair Z | refine tconst _
  exact dh.sub ![.inr F,.inr J,.inl true,.inl false]

omit [Nonempty M] in
theorem entryUnique (fam : Family W P T L R Γ F N j)
    (u : Entry W F s n c a q G) (v : Entry W F s m d b p H) : n = m ∧ q = p := by
  obtain ⟨_,g,_⟩ := fam.graph
  have eq := W.pair_injective (vals g u v)
  exact ⟨eq.1,(W.pair_injective (W.pair_injective
    (W.pair_injective (W.pair_injective eq.2).2).2).2).1⟩

theorem labelUnique (Z : modelsZF W.r) (g : graphOn W.r q n)
    (gv : graphOn W.r v D) (a : LabelAt W s n q v t) (b : LabelAt W s n q v p) :
    t = p := by
  apply graphExt Z a.1 b.1
  intro i hi x y hx hy
  obtain ⟨_,l,c,_,u,h,k⟩ := a.2 _ hi
  obtain ⟨_,r,d,_,w,h',k'⟩ := b.2 _ hi
  obtain rfl := (W.pair_injective (vals g u w)).2
  obtain rfl := vals gv h h'
  exact (vals a.1 hx k).trans (vals b.1 k' hy)

theorem imageTable (Z : modelsZF W.r) (fam : Family W P T L R Γ F N j) (e : M) :
    ∃ J, ∀ s, word W.r P.ω P.X s → ∀ v,
      W.r (W.pair (W.pair (W.pair (W.num 0) s) e) v) J ↔ v = j (W.num 0) s e := by
  obtain ⟨B,_,C,mem,_⟩ := W.pairs e e
  obtain ⟨J,hJ⟩ := fam.restrictions C
  have r : word W.r P.ω P.X (W.num 0) :=
    ⟨_,(fam.valid _ _ _ _ _ _ fam.start).1,(fam.valid _ _ _ _ _ _ fam.start).2.1⟩
  refine ⟨J,fun s hs v => ?_⟩
  rw [hJ]
  constructor
  · rintro ⟨a,b,x,y,z,_,_,_,_,_,h,k,l⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) l).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) k).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) h).mp rfl
    rfl
  rintro rfl
  exact ⟨_,_,_,_,_,r,hs,fun i hi => (W.zero i hi).elim,(mem e).mpr (.inl rfl),
    by rw [root fam]; trivial,W.pairs _ _,W.pairs _ _,W.pairs _ _⟩

theorem collectLabels (Z : modelsZF W.r) (fam : Family W P T L R Γ F N j)
    (tot : ∀ s n c a q G, Entry W F s n c a q G →
      ∃! t, LabelAt W s n q (j (W.num 0) s e) t) :
    ∃ f, Labels W F j e f ∧ ∃ B, (∀ s, W.r s B ↔ word W.r P.ω P.X s) ∧ graphOn W.r f B := by
  obtain ⟨J,hJ⟩ := imageTable Z fam e
  obtain ⟨B,_,hb⟩ := fam.graph
  have eq (s n c a q G) (u : Entry W F s n c a q G) (t) :
      ReadLabel W F J e s t ↔ LabelAt W s n q (j (W.num 0) s e) t := by
    have hs : word W.r P.ω P.X s :=
      ⟨n,(fam.valid _ _ _ _ _ _ u).1,(fam.valid _ _ _ _ _ _ u).2.1⟩
    constructor
    · rintro ⟨m,d,b,p,H,v,w,hv,k⟩
      obtain ⟨rfl,rfl⟩ := entryUnique fam u w
      rwa [(hJ _ hs _).mp hv] at k
    exact fun k => ⟨_,_,_,_,_,_,u,(hJ _ hs _).mpr rfl,k⟩
  obtain ⟨f,g,hf⟩ := collectGraph Z (B := ReadLabel W F J e) (n := B) (dReadLabel Z) (by
    intro s hs
    obtain ⟨n,hn,gs⟩ := (hb s).mp hs
    obtain ⟨c,a,q,G,u⟩ := fam.total _ _ hn gs
    simp only [eq _ _ _ _ _ _ u]
    exact tot _ _ _ _ _ _ u)
  refine ⟨f,?_,B,hb,g⟩
  intro s n c a q G u
  obtain ⟨t,k⟩ := (tot _ _ _ _ _ _ u).exists
  have h := fam.valid _ _ _ _ _ _ u
  exact ⟨t,(hf _ _).mpr ⟨(hb _).mpr ⟨n,h.1,h.2.1⟩,(eq _ _ _ _ _ _ u _).mpr k⟩,k⟩

end Collect

section Low
open InternalEvaluation ExtenderTruth

def universeStage (W : World M) : Iteration.Stage := ⟨M,inferInstance,W.r⟩

theorem view {S : Set M} (h : SetTheory.transitiveModel W.r S Core.ZFC) :
    FixedDelta.View (universeStage W) (stage W.r S h.1) Subtype.val := by
  refine ⟨Subtype.val_injective,fun x z => ?_⟩
  exact ⟨fun hz => ⟨⟨z,h.2.1 _ _ hz x.property⟩,hz,rfl⟩,by rintro ⟨y,m,rfl⟩; exact m⟩

theorem graphUp {V B : Iteration.Stage.{u}} {f : B.X → V.X}
    (h : FixedDelta.View V B f) {g d} (G : graphOn B.r g d) :
    graphOn V.r (f g) (f d) := by
  refine ⟨⟨fun x => ?_,fun x hx => ?_⟩,fun z hz => ?_⟩
  · rw [h.members]
    constructor
    · rintro ⟨a,m,rfl⟩
      obtain ⟨b,v⟩ := (G.1.1 a).mp m
      exact ⟨_,h.graph v⟩
    rintro ⟨y,v⟩
    obtain ⟨a,b,rfl,rfl,u⟩ := h.pull v
    exact ⟨a,(G.1.1 a).mpr ⟨b,u⟩,rfl⟩
  · obtain ⟨a,m,rfl⟩ := (h.members _ _).mp hx
    obtain ⟨b,v,u⟩ := G.1.2 a m
    refine ⟨_,h.graph v,fun y w => ?_⟩
    obtain ⟨c,d,e,rfl,k⟩ := h.pull w
    obtain rfl := h.inj e
    exact congrArg f (u _ k)
  obtain ⟨w,hw,rfl⟩ := (h.members _ _).mp hz
  obtain ⟨a,ha,b,v⟩ := G.2 _ hw
  exact ⟨_,h.mem.mpr ha,_,h.pair v⟩

variable {o c i l k r g : M}

theorem edgeFixed (facts : InternalStages.Result W.r o c a)
    (hi : W.r i a) (nxt : Next W.r i l) (act : Active W.r c i b k r g)
    (hx : W.r x k) : Map W.r o c b l x x := by
  have S := facts.active i l b k r g hi nxt act
  obtain ⟨s,p,t,C,_,κ,cutK,supp,_,coord,names,maps,_⟩ := S.presentation
  have an := S.realizes.extended.2.1
  have model := facts.models b an.1
  have hv := view model
  have hb : InternalIteration.Domain W.r o c b x :=
    model.2.1 _ _ (show W.r x C.B.cut.val by rwa [cutK]) C.B.cut.property
  let z : (stage W.r _ p).X := ⟨x,hb⟩
  have hz : C.B.s z C.B.cut := by
    rw [C.parent]
    change W.r x C.B.cut.val
    rwa [cutK]
  obtain ⟨u,hu⟩ := C.B.identify.surjective ⟨z,hz⟩
  have eu : ground u = z := congrArg Subtype.val hu
  obtain ⟨f,j,hf,hj,_,_⟩ := (laws C.fragment C.F C.rank).embedding
  obtain ⟨I,seed⟩ := SeedOrdinal.seeds C.fragment C.F C.rank f j hf hj
  have gi : graphOn W.r I.val.val k := by
    rw [← cutK]
    apply graphUp hv
    rw [← C.parent]
    exact I.property
  have idI (y) (hy : W.r y k) : graphValue W.r I.val.val y y := by
    have hy' : W.r y C.B.cut.val := cutK.symm ▸ hy
    let w : (stage W.r _ p).X := ⟨y,model.2.1 _ _ hy' C.B.cut.property⟩
    have hw : C.B.s w C.B.cut := by rw [C.parent]; exact hy'
    obtain ⟨v,eq⟩ := C.B.identify.surjective ⟨w,hw⟩
    have val := readVal I v
    rw [seed.identity,show ground v = w from congrArg Subtype.val eq] at val
    apply hv.graph (x := w) (y := w) (f := I.val)
    rw [← C.parent]
    exact val
  have e : C.map z = C.repr (j z) := by
    unfold Iteration.Active.map
    rw [hj z ⟨C.B.κ,C.B.lt⟩]
    apply congrArg C.repr
    apply (same C.fragment C.F C.rank _ _).mpr
    apply (eqIff C.fragment C.F _ _).mpr
    exact (bigTrue C.F).mono fun _ _ => (C.constant z _).trans (hf z _).symm
  have yr : W.r (C.B.lift u).val.val r := by
    rw [← supp]
    have h := (C.B.lift u).property
    change (stage W.r _ s).r (C.B.lift u).val C.B.support
    rw [← C.supply]
    exact h
  have v := S.seeds _ I.val.property gi idI _ yr
  have uniq := (facts.evaluated l an.2.1).functional i ((nxt i).mpr (.inr rfl))
    _ _ _ _ (names I (C.B.lift u)) v
  have val : (C.map z).val = x := by
    rw [e,← eu,seed.fixed,uniq]
    exact (coord u).symm.trans (congrArg Subtype.val eu)
  have m : Map W.r o c b l x (C.map z).val := (maps z _).mpr rfl
  exact val ▸ m

variable (fam : Family W P T L R Γ F N j)
include fam

theorem ordinalMap (h : assumptions W P A) (u : Entry W F s n c a q g)
    (hx : Le W.r x P.θ) : Map W.r P.ω c (W.num 0) a x x := by
  have Z := zf h
  have facts := fam.stages _ _ _ _ _ _ u
  obtain ⟨_,_,_,fin,bd,_⟩ := fam.valid _ _ _ _ _ _ u
  obtain ⟨_,_,B,mem,_⟩ := W.pairs x x
  obtain ⟨_,J,_,hj⟩ := fam.tables B
  let test (y : M) := graphValue W.r J (W.pair s (W.pair (W.num 0) (W.pair y x))) x
  have iff (y) (hy : Le W.r y a) : test y ↔ Map W.r P.ω c (W.num 0) y x x := by
    unfold test
    rw [hj]
    constructor
    · rintro ⟨s',m,d,b,p,G,i,k,z,v,_,_,eq,f⟩
      obtain ⟨rfl,e⟩ := W.pair_injective eq
      obtain ⟨rfl,e2⟩ := W.pair_injective e
      obtain ⟨rfl,rfl⟩ := W.pair_injective e2
      obtain ⟨_,gf,_⟩ := fam.graph
      have ec := (W.pair_injective (W.pair_injective (W.pair_injective (vals gf u v)).2).2).1
      rwa [ec]
    exact fun f => ⟨_,_,_,_,_,_,_,_,_,u,hy,(mem _).mpr (.inl rfl),rfl,f⟩
  have defin : Reflection.D W.r (fun z : Unit → M => Le W.r (z ()) a → test (z ())) := by
    have d : Reflection.D W.r (fun z : Fin 4 → M => Le W.r (z 0) (z 1) →
        graphValue W.r (z 2) (W.pair s (W.pair (W.num 0) (W.pair (z 0) x))) (z 3)) := by
      unfold Le graphValue
      have dd : Reflection.D W.r (fun z : Fin 4 → M => Le W.r (z 0) (z 1) →
          W.r (W.pair (W.pair s (W.pair (W.num 0) (W.pair (z 0) x))) (z 3)) (z 2)) := by
        apply Reflection.D.imp
        · exact dor (Reflection.D.mem _ _ _) (deq _ _ _)
        refine tmem _ ?_
        repeat' first | apply tpair Z | refine tvar _ | refine tconst _
      apply dd.cong
      intro z
      apply imp_congr_right
      intro _
      exact ⟨fun k => ⟨_,k,W.pairs _ _⟩,by
        rintro ⟨p,hp,k⟩
        rwa [← (pairExists W.r Z _ _).unique k (W.pairs _ _)]⟩
    exact d.sub ![.inl (),.inr a,.inr J,.inr x]
  apply (iff a (.inr rfl)).mp
  refine setInduction Z (P := fun y => Le W.r y a → test y) defin ?_ a (.inr rfl)
  intro y ih hy
  apply (iff _ hy).mpr
  have O := omegaOrder W.r Z _ (D01_09e1.omega h)
  have yo := hy.elim (fun k => O.1 a fin.1 y k) (fun e => e.symm ▸ fin.1)
  rcases (O.2 y yo).2.2.1 with zero|⟨i,_,next⟩
  · obtain rfl : y = W.num 0 := setExt Z fun z => iff_of_false (zero z) (W.zero z)
    have node : Node W.r P.ω c (W.num 0) := ⟨yo,.inl zero⟩
    exact ((facts.evaluated _ node).identity (W.num 0) (.inr rfl) _ _).mpr ⟨facts.root _ zero _,rfl⟩
  have iy := (next i).mpr (.inr rfl)
  have ia : W.r i a := hy.elim (fun h => (O.2 a fin.1).1 y h i iy) (fun e => e ▸ iy)
  have step (b) (bi : Le W.r b i) (f : Map W.r P.ω c b y x x) :
      Map W.r P.ω c (W.num 0) y x x := by
    have by' := (next b).mpr bi
    have ba : Le W.r b a := .inl (hy.elim
      (fun h => (O.2 a fin.1).1 y h b by') (fun e => e ▸ by'))
    have v := (iff b ba).mp (ih b by' ba)
    exact ((facts.evaluated _ f.1.2.1).compose _ _ _ (.inr rfl) v.1 f.1 _ _).mpr ⟨_,v,f⟩
  rcases fin.2.2.2 i ia with pad|⟨b,k,r,g,act,bi,legal,_⟩
  · obtain ⟨_,_,map⟩ := facts.pads i y ia next pad
    have v := (iff _ (.inl ia)).mp (ih i iy (.inl ia))
    obtain ⟨_,_,_,_,_,_,v',dom,_⟩ := v
    exact step i (.inr rfl) ((map _ _).mpr ⟨dom _ _ v',rfl⟩)
  have tk := (bd _ _ _ _ _ ia act).1
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,_⟩ := legal
  have xk : W.r x k := hx.elim (fun h => ok.1.1 _ tk _ h) (fun e => e.symm ▸ tk)
  exact step b bi (edgeFixed facts ia next act xk)

omit [Nonempty M] in
theorem rootWord : word W.r P.ω P.X (W.num 0) := by
  have v := fam.valid _ _ _ _ _ _ fam.start
  exact ⟨_,v.1,v.2.1⟩

omit [Nonempty M] in
theorem rootMem (x) : x ∈ N (W.num 0) := by rw [root fam]; trivial

omit [Nonempty M] in
theorem fromRoot (hs : word W.r P.ω P.X s) :
    embedding W.r (N (W.num 0)) (N s) (j (W.num 0) s) :=
  elem fam (rootWord fam) hs (fun i hi => (W.zero i hi).elim)

omit [Nonempty M] in
theorem lands (hs : word W.r P.ω P.X s) (x) : j (W.num 0) s x ∈ N s :=
  (fromRoot fam hs).choose _ (rootMem fam x)

theorem rootElementary (hs : word W.r P.ω P.X s) :
    letI : Nonempty (N s) := ⟨⟨_,lands fam hs s⟩⟩
    SetTheory.elementary W.r (fun x y : N s => W.r x.val y.val)
      (fun x => ⟨j (W.num 0) s x,lands fam hs x⟩) := by
  intro n φ z
  let _ := Core.interpret W.r
  let _ := Core.interpret (fun x y : N (W.num 0) => W.r x.val y.val)
  let u : FirstOrder.Language.Equiv JointFoundations.FND02.L M (N (W.num 0)) :=
    { toFun := fun x => ⟨x,rootMem fam x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := by intro _ f; cases f
      map_rel' := by intros; rfl }
  obtain ⟨_,el⟩ := fromRoot fam hs
  exact (FirstOrder.Language.StrongHomClass.realize_formula u φ (v := z)).symm.trans
    (el φ (u ∘ z))

theorem rootCodes (h : assumptions W P A) (hs : word W.r P.ω P.X s) (B) :
    ∃ g, graphOn W.r g B ∧ ∀ x, W.r x B → graphValue W.r g x (j (W.num 0) s x) := by
  have Z := zf h
  obtain ⟨J,hJ⟩ := fam.restrictions B
  let C (x y : M) := W.r (W.pair (W.pair (W.pair (W.num 0) s) x) y) J
  have dc : Reflection.D W.r (fun z : Bool → M => C (z true) (z false)) := by
    have d : Reflection.D W.r (fun z : Fin 3 → M =>
        W.r (W.pair (W.pair (W.pair (W.num 0) s) (z 0)) (z 1)) (z 2)) := by
      refine tmem _ ?_
      repeat' first | apply tpair Z | refine tvar _ | refine tconst _
    exact d.sub ![.inl true,.inl false,.inr J]
  have good (x) (hx : W.r x B) : C x (j (W.num 0) s x) :=
    (hJ _).mpr ⟨_,_,_,_,_,rootWord fam,hs,fun i hi => (W.zero i hi).elim,hx,
      rootMem fam x,W.pairs _ _,W.pairs _ _,W.pairs _ _⟩
  obtain ⟨f,g,hf⟩ := collectGraph Z (B := C) (n := B) dc (by
    intro x hx
    refine ⟨_,good x hx,fun y hy => ?_⟩
    obtain ⟨a,b,t,u,v,_,_,_,_,_,d,k,l⟩ := (hJ _).mp hy
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) l).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) k).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ (W.pairs _ _) d).mp rfl
    rfl)
  exact ⟨_,g,fun x hx => (hf _ _).mpr ⟨hx,good x hx⟩⟩

theorem rootOrdinal (h : assumptions W P A) (hs : word W.r P.ω P.X s)
    (hx : Le W.r x P.θ) : j (W.num 0) s x = x := by
  obtain ⟨n,hn,g⟩ := hs
  obtain ⟨c,a,q,G,u⟩ := fam.total _ _ hn g
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ fam.start u (fun i hi => (W.zero i hi).elim)
  have facts := fam.stages _ _ _ _ _ _ u
  exact ((facts.evaluated _ an.2.1).total _ _ (.inr rfl) an _ (facts.root _ W.zero x)).unique
    (f _ (rootMem fam x)) (ordinalMap fam h u hx)

theorem rootRank (h : assumptions W P A) (hs : word W.r P.ω P.X s)
    (hx : inV W x P.θ) : j (W.num 0) s x = x := by
  have Z := zf h
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r Z Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 P.θ (ord hx.1)).exists
  obtain ⟨i,hi⟩ := (V.1.1 x).exists
  have it := ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hi).mp ((inVIff Z V hK x).mp hx)
  exact FixedDelta.rootLow (view (transitive fam hs).1) Z
    (j := fun y => ⟨j (W.num 0) s y,lands fam hs y⟩)
    (rootElementary fam hs) (rootCodes fam h hs) h.1.1.1 bd.2.2.2.1
    (fun _ e => rootOrdinal fam h hs e) V (fun a b => drel r a b) hi (.inl it)

omit [Nonempty M] in
theorem fixes (hs : word W.r P.ω P.X s)
    (ht : word W.r P.ω P.X t) (st : setIncl W.r s t)
    (fs : j (W.num 0) s x = x) (ft : j (W.num 0) t x = x) :
    x ∈ N s ∧ j s t x = x := by
  have e := commute fam (rootWord fam) hs ht (fun i hi => (W.zero i hi).elim) st x (rootMem fam x)
  rw [fs,ft] at e
  exact ⟨fs ▸ lands fam hs x,e⟩

theorem belowChi (h : assumptions W P A) (hs : word W.r P.ω P.X s)
    (ht : word W.r P.ω P.X t) (st : setIncl W.r s t)
    (hx : W.r x P.χ) : x ∈ N s ∧ j s t x = x := by
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  have lt := (ord bd.2.2.1).1 _ bd.2.2.2.2.1 _ hx
  exact fixes fam hs ht st (rootOrdinal fam h hs (.inl lt)) (rootOrdinal fam h ht (.inl lt))
end Low

section Transport
open InternalEvaluation
variable {S B : Set M} {f : M → M}

theorem graphMap (src : SetTheory.transitiveModel W.r S Core.ZFC)
    (dst : SetTheory.transitiveModel W.r B Core.ZFC) (el : embedding W.r S B f)
    (hq : q ∈ S) (v : graphValue W.r q x y) :
    x ∈ S ∧ y ∈ S ∧ graphValue W.r (f q) (f x) (f y) := by
  let _ : Nonempty S := ⟨⟨q,hq⟩⟩
  let _ : Nonempty B := ⟨⟨_,el.choose _ hq⟩⟩
  obtain ⟨a,b,rfl,rfl,gv⟩ := (view (W := W) src).pull (f := ⟨q,hq⟩) v
  obtain ⟨h,e⟩ := el
  let u : S → B := fun x => ⟨_,h _ x.property⟩
  let z : Fin 3 → S := ![⟨q,hq⟩,a,b]
  have y := (e (Core.eval (0 : Fin 3) 1 2) z).mp
    ((graphFormulas (stage W.r S src.1).r z 0 1 2).2.1.mpr gv)
  exact ⟨a.property,b.property,(view (W := W) dst).graph
    ((graphFormulas (stage W.r B dst.1).r (u ∘ z) 0 1 2).2.1.mp y)⟩

theorem graphImage (Z : modelsZF W.r) (src : SetTheory.transitiveModel W.r S Core.ZFC)
    (dst : SetTheory.transitiveModel W.r B Core.ZFC) (el : embedding W.r S B f)
    (hq : q ∈ S) (hn : n ∈ S) (v : graphOn W.r q n) :
    graphOn W.r (f q) (f n) := by
  let _ : Nonempty S := ⟨⟨q,hq⟩⟩
  let _ : Nonempty B := ⟨⟨_,el.choose _ hq⟩⟩
  let Q : S := ⟨q,hq⟩
  let I : S := ⟨n,hn⟩
  have H := view (W := W) src
  have down (x y : S) (k : graphValue W.r q x.val y.val) :
      graphValue (stage W.r S src.1).r Q x y := by
    obtain ⟨a,b,ea,eb,r⟩ := H.pull (f := Q) k
    rwa [← Subtype.ext ea,← Subtype.ext eb]
  have g : graphOn (stage W.r S src.1).r Q I := by
    refine ⟨⟨fun i => ?_,fun i hi => ?_⟩,fun z hz => ?_⟩
    · constructor
      · intro hi
        obtain ⟨b,m⟩ := (v.1.1 i.val).mp hi
        obtain ⟨x,y,e,rfl,u⟩ := H.pull (f := Q) m
        exact ⟨y,Subtype.ext e ▸ u⟩
      rintro ⟨b,m⟩
      exact (v.1.1 i.val).mpr ⟨_,H.graph m⟩
    · obtain ⟨b,m⟩ := (v.1.1 i.val).mp hi
      obtain ⟨x,y,e,rfl,u⟩ := H.pull (f := Q) m
      have w := down i y m
      exact ⟨y,w,fun t k => Subtype.ext (vals v (H.graph k) m)⟩
    obtain ⟨x,hx,y,p⟩ := v.2 z.val hz
    obtain ⟨a,b,rfl,rfl,w,hw,pw⟩ := H.pull (f := Q) (x := x) (y := y) ⟨z.val,hz,p⟩
    have zw : z = w := by
      apply Subtype.ext
      exact (pairExists W.r Z _ _).unique p (H.pair pw)
    exact ⟨a,hx,b,zw.symm ▸ pw⟩
  obtain ⟨h,e⟩ := el
  let u : S → B := fun x => ⟨_,h _ x.property⟩
  let z : Fin 2 → S := ![Q,I]
  have y := (e (Core.functionGraph (0 : Fin 2) 1) z).mp
    ((graphFormulas (stage W.r S src.1).r z 0 1 1).2.2.1.mpr g)
  exact graphUp (view (W := W) dst)
    ((graphFormulas (stage W.r B dst.1).r (u ∘ z) 0 1 1).2.2.1.mp y)

variable (fam : Family W P T L R Γ F N j)
include fam

theorem fixNat (h : assumptions W P A) (hs : word W.r P.ω P.X s)
    (hn : W.r n P.ω) : j (W.num 0) s n = n := by
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨o,ho,hc⟩ := bd.1.2
  have m := (D01_09e1.omega h).2 o ((UP.omegaReal _).mp ho).1 n hn
  have O := (ord bd.2.2.1).1
  exact rootOrdinal fam h hs (.inl (O _ (O _ bd.2.2.2.2.1 _ hc) _ m))

theorem fixWord (h : assumptions W P A) (hs : word W.r P.ω P.X s)
    (hn : W.r n P.ω) (gt : Omega.finiteSeq W.r P.X n t) : j (W.num 0) s t = t := by
  have Z := zf h
  have src := (transitive fam (rootWord fam)).1
  have dst := (transitive fam hs).1
  have el := fromRoot fam hs
  have g := graphImage Z src dst el (rootMem fam t) (rootMem fam n) gt.1
  rw [fixNat fam h hs hn] at g
  apply graphExt Z g gt.1
  intro i hi a b v w
  have u := (graphMap src dst el (rootMem fam t) w).2.2
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨l,lt,xl,_⟩ := bd.2.2.2.2.2.2
  have bw := down Z (inVMono Z bd.2.2.1 lt xl) (gt.2 _ _ w)
  rw [fixNat fam h hs ((omegaOrder W.r Z _ (D01_09e1.omega h)).1 n hn i hi),
    rootRank fam h hs bw] at u
  exact vals g v u

omit [Nonempty M] in
theorem imageR {c G} (u : Entry W F s n c a q G) : W.r q (j (W.num 0) s R) := by
  obtain ⟨hn,gs,_,_,_,_,_,⟨Y,y,hy⟩,_⟩ := fam.valid _ _ _ _ _ _ u
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ fam.start u (fun i hi => (W.zero i hi).elim)
  have facts := fam.stages _ _ _ _ _ _ u
  have eq := ((facts.evaluated _ an.2.1).total _ _ (.inr rfl) an _ (facts.root _ W.zero R)).unique
    (f _ (rootMem fam R)) y
  rwa [eq]
end Transport

section Sections
variable {B : M}

theorem wholeSection (h : assumptions W P A) (hn : W.r n P.ω) (U s : M) :
    ∃ B, sectionAt W.r P.δ U n s B := by
  have Z := zf h
  obtain ⟨K,hK⟩ := (((finiteSequences W.r Z _ (D01_09e1.omega h) P.δ).2 n hn).1).exists
  have dn : Reflection.D W.r (fun v : Fin 3 → M => node W.r U (v 0) (v 1) (v 2)) := by
    unfold node
    repeat' first | refine dGraph _ _ | refine graphD _ _ _ _ | refine ExtenderTruth.Codes.pairD _ _ _ _
                  | refine Reflection.D.mem _ _ _ | refine dparam _ _
                  | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.all
                  | apply Reflection.D.imp
  obtain ⟨B,hB⟩ := cutSet Z K (P := node W.r U n s) (dn.sub ![.inr n,.inr s,.inl ()])
  exact ⟨B,fun t => (hB t).trans (and_congr_left' (hK t))⟩

def SectionRule (W : World M) (R e n s B : M) :=
  ∀ q, W.r q R → ∃ m t, graphOn W.r q m ∧ graphOn W.r t m ∧
    (∀ i, W.r i m → ∃ x a b, graphValue W.r q i (W.pair x a) ∧
      graphValue W.r e a b ∧ graphValue W.r t i b) ∧
    (m = n → (∀ i x a y, W.r i m → graphValue W.r q i (W.pair x a) →
      graphValue W.r s i y → y = x) → W.r t B)

theorem pairValue {α : Type} (g i x a : α) :
    Uniform.U.{u} (fun W v => graphValue W.r (v g) (v i) (W.pair (v x) (v a))) := by
  have d : Uniform.U.{u} (fun W v => ∃ z, z = W.pair (v x) (v a) ∧
      graphValue W.r (v g) (v i) z) := by
    apply Uniform.U.ex
    exact (Uniform.pair _ _ _).and (Uniform.gv _ _ _)
  exact d.congr fun _ _ _ => by simp

theorem uniformRule : Uniform.U.{u} (fun W (v : Fin 5 → _) =>
    SectionRule W (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold SectionRule
  repeat' first | refine Uniform.mem _ _ | refine Uniform.eq _ _ | refine Uniform.gv _ _ _
                | refine pairValue _ _ _ _ | refine Uniform.graph _ _
                | apply Uniform.U.all | apply Uniform.U.ex | apply Uniform.U.and | apply Uniform.U.imp

theorem sectionRule (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U)
    (gs : graphOn W.r s n) (sec : sectionAt W.r P.δ U n s B) : SectionRule W R e n s B := by
  have Z := zf h
  intro q hq
  obtain ⟨p,m,g,gp,l⟩ := (imageExists Z tr he hq).exists
  have letters (i) (hi : W.r i m) : ∃ x a b, graphValue W.r q i (W.pair x a) ∧
      graphValue W.r e a b ∧ graphValue W.r p i (W.pair x b) := by
    obtain ⟨_,⟨x,a,b,v,w,rfl⟩,k⟩ := l _ hi
    exact ⟨x,a,b,v,w,k⟩
  have hp := (ren p).mpr ⟨_,_,hq,g,gp,letters⟩
  let C (i b : M) := ∃ x a, graphValue W.r q i (W.pair x a) ∧ graphValue W.r e a b
  have dc : Reflection.D W.r (fun z : Bool → M => C (z true) (z false)) := by
    have d : Reflection.D W.r (fun z : Fin 3 → M => ∃ x a,
        graphValue W.r (z 0) (z 1) (W.pair x a) ∧ graphValue W.r e a (z 2)) := by
      apply Reflection.D.ex
      apply Reflection.D.ex
      refine Reflection.D.and (dTermValue _ _ ?_) (dgraph _ _ _)
      apply tpair Z <;> refine tvar _
    exact d.sub ![.inr q,.inl true,.inl false]
  obtain ⟨t,gt,eq⟩ := collectGraph Z (B := C) (n := m) dc (by
    intro i hi
    obtain ⟨x,a,b,v,w,_⟩ := letters i hi
    refine ⟨b,⟨x,a,v,w⟩,?_⟩
    rintro c ⟨y,d,u,k⟩
    obtain rfl := (W.pair_injective (vals g v u)).2
    exact vals he.1 k w)
  refine ⟨m,t,g,gt,fun i hi => ?_,?_⟩
  · obtain ⟨x,a,b,v,w,_⟩ := letters i hi
    exact ⟨x,a,b,v,w,(eq _ _).mpr ⟨hi,x,a,v,w⟩⟩
  rintro rfl agree
  apply (sec t).mpr
  refine ⟨⟨gt,fun i b v => ?_⟩,p,hp,gp,fun i hi => ?_⟩
  · obtain ⟨_,_,a,_,w⟩ := (eq _ _).mp v
    exact he.2.1 _ _ w
  obtain ⟨x,a,b,v,w,u⟩ := letters i hi
  obtain ⟨y,k⟩ := (gs.1.1 i).mp hi
  obtain rfl := agree i x a y hi v k
  exact ⟨_,_,_,k,(eq _ _).mpr ⟨hi,_,_,v,w⟩,u,W.pairs _ _⟩

theorem moveRule (Z : SetTheory.models W.r Core.ZFC) {S : Set M}
    (model : SetTheory.transitiveModel W.r S Core.ZFC)
    (f : M → S)
    (el : letI : Nonempty S := ⟨f s⟩
          SetTheory.elementary W.r (fun a b : S => W.r a.val b.val) f)
    (rule : SectionRule W R e n s B) :
    ∀ q : S, W.r q.val (f R).val → ∃ m t : S, graphOn W.r q.val m.val ∧ graphOn W.r t.val m.val ∧
    (∀ i, W.r i m.val → ∃ x a b, graphValue W.r q.val i (W.pair x a) ∧
      graphValue W.r (f e).val a b ∧ graphValue W.r t.val i b) ∧
    (m.val = (f n).val → (∀ i x a y, W.r i m.val → graphValue W.r q.val i (W.pair x a) →
      graphValue W.r (f s).val i y → y = x) → W.r t.val (f B).val) := by
  let _ : Nonempty S := ⟨f s⟩
  let E := fun a b : S => W.r a.val b.val
  have zs : SetTheory.models E Core.ZFC := model.2.2
  obtain ⟨V,hV⟩ := D01_09c3.worldOf (r := E) (fun σ h => zs σ (.inr h))
  have h : SetTheory.models V.r Core.ZFC := hV.symm ▸ zs
  obtain ⟨φ,sem⟩ := uniformRule.{u}
  have rs : SectionRule V (f R) (f e) (f n) (f s) (f B) := by
    apply (sem V h (f ∘ ![R,e,n,s,B])).mp
    rw [hV]
    exact (el φ ![R,e,n,s,B]).mp ((sem W Z _).mpr rule)
  have hv := view (W := W) model
  have zf' : modelsZF W.r := fun σ h => Z σ (.inr h)
  have pair (x y : S) : (V.pair x y).val = W.pair x.val y.val := by
    have k := V.pairs x y
    rw [hV] at k
    exact (pairExists W.r zf' _ _).unique (hv.pair k) (W.pairs _ _)
  unfold SectionRule at rs
  rw [hV] at rs
  intro q hq
  obtain ⟨m,t,g,gt,letters,mem⟩ := rs q hq
  refine ⟨m,t,graphUp hv g,graphUp hv gt,fun i hi => ?_,fun eq agree => ?_⟩
  · let I : S := ⟨i,model.2.1 i m.val hi m.property⟩
    obtain ⟨x,a,b,u,v,w⟩ := letters I hi
    exact ⟨_,_,_,pair x a ▸ hv.graph u,hv.graph v,hv.graph w⟩
  apply mem (Subtype.ext eq)
  intro i x a y hi v w
  apply Subtype.ext
  exact agree _ _ _ _ hi (pair x a ▸ hv.graph v) (hv.graph w)

variable (fam : Family W P T L R Γ F N j)
include fam

theorem atWord {c G} (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U) (u : Entry W F s n c a q G) :
    ∃ t B, LabelAt W s n q (j (W.num 0) s e) t ∧ t ∈ N s ∧
      sectionAt W.r P.δ U n s B ∧ W.r t (j (W.num 0) s B) := by
  obtain ⟨hn,gs,_,_,_,gq,_,_,hist⟩ := fam.valid _ _ _ _ _ _ u
  have hs : word W.r P.ω P.X s := ⟨_,hn,gs⟩
  have model := (transitive fam hs).1
  obtain ⟨B,sec⟩ := wholeSection h hn U s
  have rule := sectionRule h tr he ren gs.1 sec
  have hq := imageR fam u
  let Q : N s := ⟨q,model.2.1 _ _ hq (lands fam hs R)⟩
  obtain ⟨m,t,gm,gt,l,k⟩ := moveRule (zfc h) model (fun y => ⟨_,lands fam hs y⟩)
    (rootElementary fam hs) rule Q hq
  have em : m.val = n := graphDomain (zf h) gm gq
  change graphOn W.r t.val m.val at gt
  change ∀ i, W.r i m.val → ∃ x a b, graphValue W.r q i (W.pair x a) ∧
    graphValue W.r (j (W.num 0) s e) a b ∧ graphValue W.r t.val i b at l
  rw [em] at gt l
  have reads (i x a) (hi : W.r i n) (v : graphValue W.r q i (W.pair x a)) :
      graphValue W.r s i x := by
    obtain ⟨_,_,_,_,_,_,_,y,w,_,_,_,_,_,_,_,_,_,_,_,_,vy,vw,_⟩ := hist i hi
    obtain rfl := (W.pair_injective (vals gq v vw)).1
    exact vy
  refine ⟨t.val,B,⟨gt,fun i hi => ?_⟩,t.property,sec,?_⟩
  · obtain ⟨x,a,b,v,w,y⟩ := l i hi
    exact ⟨_,_,_,reads _ _ _ hi v,v,w,y⟩
  apply k (em.trans (fixNat fam h hs hn).symm)
  intro i x a y hi v w
  change graphValue W.r (j (W.num 0) s s) i y at w
  rw [fixWord fam h hs hn gs] at w
  rw [em] at hi
  exact vals gs.1 w (reads i x a hi v)

theorem singleLabel {c G} (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U) (u : Entry W F s n c a q G) :
    ∃! t, LabelAt W s n q (j (W.num 0) s e) t := by
  obtain ⟨t,B,l,_⟩ := atWord fam h tr he ren u
  have v := fam.valid _ _ _ _ _ _ u
  have hs : word W.r P.ω P.X s := ⟨n,v.1,v.2.1⟩
  have g := graphImage (zf h) (transitive fam (rootWord fam)).1 (transitive fam hs).1
    (fromRoot fam hs) (rootMem fam e) (rootMem fam D) he.1
  exact ⟨t,l,fun _ k => labelUnique (zf h) v.2.2.2.2.2.1 g k l⟩
end Sections

section Coherence
open InternalOddRound InternalEvaluation
variable {i k l v w c d G H : M}

theorem twiceBound (h : assumptions W P A) (hn : W.r n P.ω) (lt : W.r i n)
    (ti : Twice W i k) (tn : Twice W n a)
    (kl : Next W.r k l) (lv : Next W.r l v) : Le W.r v a := by
  have Z := zf h
  have O := omegaOrder W.r Z _ (D01_09e1.omega h)
  obtain ⟨b,f,ib,gf,zf',fk,step⟩ := ti
  obtain ⟨d,g,nd,gg,zg,ga,next⟩ := tn
  have io := O.1 _ hn _ lt
  have bo : W.r b P.ω := by
    obtain ⟨b',hb,e⟩ := (D01_09e1.omega h).1.2 _ io
    rwa [succEq Z ib e]
  have od : W.r d P.ω := by
    obtain ⟨d',hd,e⟩ := (D01_09e1.omega h).1.2 _ hn
    rwa [succEq Z nd e]
  have same (j) : W.r j b → ∀ z, graphValue W.r f j z → graphValue W.r g j z := by
    refine setInduction Z (P := fun j => W.r j b → ∀ z, graphValue W.r f j z →
        graphValue W.r g j z) ?_ ?_ j
    · repeat' first | refine dparam _ _ | refine dgraph _ _ _ | apply Reflection.D.imp
                    | apply Reflection.D.all
    intro j ih jb z vz
    rcases (O.2 j (O.1 _ bo _ jb)).2.2.1 with zero|⟨r,_,rj⟩
    · obtain rfl : j = W.num 0 := setExt Z fun y => iff_of_false (zero y) (W.zero y)
      rwa [vals gf vz zf']
    have rmem := (rj r).mpr (.inr rfl)
    have ri := ((ib _).mp jb).elim (fun m => (O.2 i io).1 _ m _ rmem) (fun e => e ▸ rmem)
    obtain ⟨j',x,y,t,e,hx,xy,yt,ht⟩ := step r ri
    obtain ⟨j'',x',y',t',e',hx',xy',yt',ht'⟩ := next r ((O.2 n hn).1 _ lt _ ri)
    obtain rfl := succEq Z rj e
    obtain rfl := succEq Z rj e'
    obtain rfl := vals gg (ih r rmem ((ib _).mpr (.inl ri)) _ hx) hx'
    obtain rfl := succEq Z xy xy'
    obtain rfl := succEq Z yt yt'
    rwa [vals gf vz ht]
  have gk := same i ((ib _).mpr (.inr rfl)) _ fk
  have bound (j) : W.r j d → W.r i j → ∀ y, graphValue W.r g j y → Le W.r v y := by
    refine setInduction Z (P := fun j => W.r j d → W.r i j →
        ∀ y, graphValue W.r g j y → Le W.r v y) ?_ ?_ j
    · have defn : Reflection.D W.r (fun s : Fin 3 → M => W.r (s 0) d → W.r (s 1) (s 0) →
          ∀ y, graphValue W.r g (s 0) y → Le W.r (s 2) y) := by
        unfold Le
        repeat' first | refine Reflection.D.mem _ _ _ | refine dparam _ _ | refine dgraph _ _ _
                      | refine deq _ _ _ | apply Reflection.D.imp | apply Reflection.D.all | apply dor
      exact defn.sub ![.inl (),.inr i,.inr v]
    intro j ih jd ij y vy
    rcases (O.2 j (O.1 _ od _ jd)).2.2.1 with zero|⟨r,_,rj⟩
    · exact (zero _ ij).elim
    have rmem := (rj r).mpr (.inr rfl)
    have rn := ((nd _).mp jd).elim (fun m => (O.2 n hn).1 _ m _ rmem) (fun e => e ▸ rmem)
    obtain ⟨j',x,w,t,e,hx,xw,wt,ht⟩ := next r rn
    obtain rfl := succEq Z rj e
    obtain rfl := vals gg vy ht
    rcases (rj _).mp ij with ir|rfl
    · exact .inl ((wt _).mpr (.inl ((xw _).mpr (ih r rmem ((nd _).mpr (.inl rn)) ir _ hx))))
    obtain rfl := vals gg gk hx
    obtain rfl := succEq Z kl xw
    exact .inr (succEq Z lv wt)
  exact bound n ((nd n).mpr (.inr rfl)) lt _ ga

variable (fam : Family W P T L R Γ F N j)
include fam

theorem witnessFixed (h : assumptions W P A) (u : Entry W F s n c a q G)
    (z : Entry W F t m d b p H) (st : setIncl W.r s t)
    (hi : W.r i n) (vw : graphValue W.r q i (W.pair x w)) :
    w ∈ N s ∧ j s t w = w := by
  obtain ⟨hn,_,ta,_,_,_,_,_,_⟩ := fam.valid _ _ _ _ _ _ u
  obtain ⟨hm,_,tb,_,_,gp,_,_,hist⟩ := fam.valid _ _ _ _ _ _ z
  obtain ⟨_,ab,_,cq,_,_⟩ := fam.agree _ _ _ _ _ _ _ _ _ _ _ _ u z st
  obtain ⟨an,f⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ u z st
  obtain ⟨k,l,v,_,_,_,_,y,w',_,_,_,_,_,_,_,ti,kl,lv,_,_,_,vy,_,_,_,_,_,_,_,_,_,fix⟩ := hist _ ((gp.1.1 i).mpr ⟨_,gvSub cq.2 vw⟩)
  obtain rfl := (W.pair_injective (vals gp (gvSub cq.2 vw) vy)).2
  have va := twiceBound h hn hi ti ta kl lv
  have vb : Le W.r v b := by
    rcases ab with lt|rfl
    · exact .inl (va.elim (fun h' => ((omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 b
        an.2.1.1).1 _ lt _ h') (fun e => e.symm ▸ lt))
    exact va
  have fa' := fix n a hn ta an.1 va
  have ws : w ∈ N s := by
    rw [stageAt fam u z st]
    obtain ⟨_,_,_,_,_,_,v',dom,_⟩ := fa'
    exact dom _ _ v'
  have ev := (fam.stages _ _ _ _ _ _ z).evaluated b an.2.1
  have comp := (ev.compose v a b (.inr rfl) fa'.1 an _ _).mpr ⟨_,fa',f _ ws⟩
  have dom : InternalIteration.Domain W.r P.ω d v w := by
    obtain ⟨_,_,_,_,_,v',_,dom,_⟩ := fa'
    exact dom _ _ v'
  exact ⟨ws,(ev.total v b (.inr rfl) comp.1 _ dom).unique comp (fix m b hm tb an.2.1 vb)⟩

theorem extendLabel (h : assumptions W P A) (he : Bijection W D P.δ e)
    (u : Entry W F s n c a q G) (z : Entry W F t m d b p H) (st : setIncl W.r s t)
    (hv : v ∈ N s) (ls : LabelAt W s n q (j (W.num 0) s e) v)
    (lt : LabelAt W t m p (j (W.num 0) t e) w) : cut W.r w n (j s t v) := by
  obtain ⟨hn,gs,_⟩ := fam.valid _ _ _ _ _ _ u
  obtain ⟨hm,gt,_,_,_,gp,_⟩ := fam.valid _ _ _ _ _ _ z
  have hs : word W.r P.ω P.X s := ⟨_,hn,gs⟩
  have ht : word W.r P.ω P.X t := ⟨_,hm,gt⟩
  have src := (transitive fam hs).1
  have dst := (transitive fam ht).1
  have el := elem fam hs ht st
  have nat (i) (hi : W.r i P.ω) := fixes fam hs ht st (fixNat fam h hs hi) (fixNat fam h ht hi)
  have g := graphImage (zf h) src dst el hv (nat _ hn).1 ls.1
  rw [(nat _ hn).2] at g
  refine ⟨g,graphSub (zf h) g ?_⟩
  intro i hi y vy
  have cq := (fam.agree _ _ _ _ _ _ _ _ _ _ _ _ u z st).2.2.2.1
  obtain ⟨x,r,l,_,qr,er,vl⟩ := ls.2 i hi
  have pr := gvSub cq.2 qr
  obtain ⟨x',r',l',_,qr',er',vl'⟩ := lt.2 i ((gp.1.1 i).mpr ⟨_,pr⟩)
  obtain rfl := (W.pair_injective (vals gp pr qr')).2
  have E := (graphMap src dst el (lands fam hs e) er).2.2
  rw [commute fam (rootWord fam) hs ht (fun i hi => (W.zero i hi).elim) st e (rootMem fam e),
    (witnessFixed fam h u z st hi qr).2] at E
  have ge := graphImage (zf h) (transitive fam (rootWord fam)).1 dst (fromRoot fam ht)
    (rootMem fam e) (rootMem fam D) he.1
  have V := (graphMap src dst el hv vl).2.2
  rw [(nat _ ((omegaOrder W.r (zf h) _ (D01_09e1.omega h)).1 _ hn _ hi)).2,
    vals ge E er'] at V
  rwa [vals g vy V]

theorem buildSystem (h : assumptions W P A) (tr : tree W.r P.ω P.X D R)
    (he : Bijection W D P.δ e) (ren : Renamed W e R U) :
    ∃ f, Labels W F j e f ∧ modelData W.r P.ω P.X P.δ U P.χ N j f := by
  obtain ⟨f,lab,B,hB,gf⟩ := collectLabels (zf h) fam (e := e)
    (fun _ _ _ _ _ _ u => singleLabel fam h tr he ren u)
  refine ⟨f,lab,fam.restrictions,⟨B,hB,gf⟩,W.num 0,W.zero,root fam,?_⟩
  intro n hn s gs
  have hs : word W.r P.ω P.X s := ⟨_,hn,gs⟩
  obtain ⟨c,a,q,G,u⟩ := fam.total _ _ hn gs
  obtain ⟨v,K,ls,hv,sec,mem⟩ := atWord fam h tr he ren u
  obtain ⟨v',fv',ls'⟩ := lab _ _ _ _ _ _ u
  have eq := (singleLabel fam h tr he ren u).unique ls ls'
  subst v'
  obtain ⟨src,id⟩ := transitive fam hs
  refine ⟨src,id,v,K,fv',hv,sec,mem,?_⟩
  intro t ht st
  refine ⟨elem fam hs ht st,fun _ hα => belowChi fam h hs ht st hα,?_,
    fun _ hr tr => commute fam hs ht hr st tr⟩
  intro w fw
  obtain ⟨m,hm,gt⟩ := ht
  obtain ⟨d,b,p,H,z⟩ := fam.total _ _ hm gt
  obtain ⟨w',fw',lt⟩ := lab _ _ _ _ _ _ z
  obtain rfl := vals gf fw fw'
  exact extendLabel fam h he u z st hv ls lt
end Coherence

theorem data_conditional : Expected.data.{u} := by
  intro M _ W P A H T L L₁ R Γ h _ _ _ c F N j fam D hd
  refine ⟨alphabet h hd,fun e he => ?_⟩
  obtain ⟨U,ren,params,proj⟩ := coding h c hd he
  obtain ⟨V,hV,tr,_⟩ := c
  obtain rfl : D = V := setExt (zf h) fun x => (hd x).trans (hV x).symm
  exact ⟨U,ren,params,proj,buildSystem fam h tr he ren⟩

end PC2D1.FND06.InternalEvenSystem

theorem _root_.«PC2D1».«FND06».«InternalEvenSystem».«data» : _root_.«PC2D1».«FND06».«InternalEvenSystem».«Expected».«data» :=
  @_root_.«PC2D1».«FND06».«InternalEvenSystem».«data_conditional»
