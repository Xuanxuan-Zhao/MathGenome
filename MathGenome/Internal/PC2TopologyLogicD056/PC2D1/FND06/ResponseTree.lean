import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c5

set_option Elab.async false

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.ResponseTree
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 D01_09c5
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {H : {B // Hierarchy W B}} {A k s t l n κ b r τ d L L₁ : M}

theorem responseDrop (dh : Defined W H) (h : assumptions W P A)
    (req : request W P H k s t l n κ b r) (ans : response W P H l n κ r τ d) :
    prec W P H k s t τ d k s t κ b := by
  refine second W P H dh A h k s t κ b l n r τ d req.2.2.1 req.1 req.2.2.2.1
    ans.1 ans.2.2.1 ?_
  intro η x real a S last head
  have e := ans.2.2.2 η x real a S last head
  exact ⟨e.1,e.2.1⟩

theorem chooseTops (dh : Defined W H) (h : assumptions W P A) :
    ∃ L L₁, indiscernibles W P H L L₁ := by
  have F := zf h
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨z,hz⟩ := (V.1.1 P.S).exists
  obtain ⟨C,hC,zc⟩ := Uniform.largerDomain F (asOrd.mpr (V.1.2 _ _ hz).1)
  obtain ⟨K,hK⟩ := (V.2.2.1 C (ord hC.1)).exists
  have sc := (inVIff F V hK _).mpr (((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hz).mpr zc)
  obtain ⟨β,ob,db,cb⟩ := common F h.1.1.1 (ord hC.1)
  obtain ⟨φ,hφ⟩ := dh
  obtain ⟨L,J,g,L₁,L₂,L₃,J₁,hl,hj,bl,lj,hg,lg,gj,a,b,c,d,tops,_⟩ :=
    topsOfDefinition (zfc h) φ H hφ (asOrd.mpr ob) db
  obtain ⟨_,o₁,a',_⟩ := nextOrd F hl.1
  obtain rfl := succEq F a a'
  obtain ⟨_,o₂,b',_⟩ := nextOrd F o₁
  obtain rfl := succEq F b b'
  obtain ⟨_,o₃,c',_⟩ := nextOrd F o₂
  obtain rfl := succEq F c c'
  have lt := belowLimit F c o₃ hg (belowLimit F b o₂ hg (belowLimit F a o₁ hg lg))
  exact ⟨L,L₁,β,C,J,g,L₂,L₃,J₁,asOrd.mpr ob,db,hC,sc,cb,hl,hj,bl,lj,hg,lg,gj,
    a,b,c,d,(d _).mpr (.inl (transOrd hj.1 lt gj)),tops⟩

omit [Nonempty M] in
theorem emptySeq (Y : M) : Omega.finiteSeq W.r Y (W.num 0) (W.num 0) := by
  refine ⟨⟨⟨fun i => ⟨fun h => (W.zero i h).elim,?_⟩,fun i h => (W.zero i h).elim⟩,
    fun z h => (W.zero z h).elim⟩,?_⟩
  · rintro ⟨_,z,h,_⟩
    exact (W.zero z h).elim
  · rintro _ _ ⟨z,h,_⟩
    exact (W.zero z h).elim

theorem emptySupport (dh : Defined W H) (h : assumptions W P A)
    (ad : admissible W P (W.num 2) κ b) (dl : W.r P.δ L) (sl : inV W P.S L)
    (init : start W P H L L₁ κ b) :
    supported W P H (W.num 0) (W.num 0) (W.num 0) κ b := by
  have F := zf h
  obtain ⟨z,hz,ez⟩ := (D01_09e1.omega h).1.1
  have e : z = W.num 0 := setExt F fun i => iff_of_false (ez i) (W.zero i)
  subst z
  obtain ⟨D,dD,gD⟩ := (filters h).1
  obtain ⟨U,mu⟩ := (gD.1.2 _ ((dD _).mpr ⟨_,hz,emptySeq P.Y⟩)).exists
  obtain ⟨_,⟨B,secB,hB⟩,_⟩ := (filters h).2 _ hz _ (emptySeq P.Y) _ mu
  have sq : sync W P (W.num 0) (W.num 0) (W.num 0) (W.num 0) :=
    ⟨emptySeq _,emptySeq _,emptySeq _,fun i hi => (W.zero i hi).elim⟩
  refine ⟨⟨_,_,W.succ 0,W.succ 1,ad⟩,hz,_,_,_,sq,mu,hB,?_⟩
  intro f hf
  obtain ⟨ff,node⟩ := (secB f).mp hf
  have sec : sectionMem W P (W.num 0) (W.num 0) (W.num 0) f := ⟨hz,ff,_,sq,node⟩
  obtain ⟨p,ip⟩ := initMap F (numNat F 1) (numNat F 2) (W.succ 1)
  let y : Fin 1 → M := ![P.S]
  let x : Fin 2 → M := ![P.S,L]
  have ds : dataSlots W P.S (W.num 0) f (W.num 1) (vectorCode W 1 y) :=
    ⟨numNat F 0,ff.1,W.succ 0,vectorVec F y,vectorGet F y 0,fun i hi => (W.zero i hi).elim⟩
  have mt : Internal.Match W (W.num 1) p (vectorCode W 1 y) (vectorCode W 2 x) := by
    intro i hi
    rcases (W.succ 0 i).mp hi with h|rfl
    · exact (W.zero i h).elim
    exact ⟨_,P.S,ip.2 _ hi,vectorGet F y 0,vectorGet F x 0⟩
  have wi : witness W P H (W.num 0) f κ b L₁ :=
    ⟨_,_,_,_,_,_,ds,W.succ 1,ip,mt,vectorGet F x 1,dl,sl,init⟩
  obtain ⟨ν,hν,_⟩ := minimal h dh sec wi
  exact ⟨sec,ν,hν⟩

theorem rootRequest (dh : Defined W H) (h : assumptions W P A)
    (tops : indiscernibles W P H L L₁) :
    ∃ κ b r, start W P H L L₁ κ b ∧
      request W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b r := by
  have F := zf h
  obtain ⟨β,C,J,g,L₂,L₃,J₁,ob,db,_,sc,cb,hl,_,bl,_,_,_,_,a,_,_,_,_,top⟩ := tops
  have dl := transOrd hl.1 db bl
  have sb := inVMono F ob cb sc
  have sl := inVMono F hl.1 bl sb
  obtain ⟨_,o₁,a',_⟩ := nextOrd F hl.1
  obtain rfl := succEq F a a'
  let y : Fin 1 → M := ![P.S]
  have tuple (v) (sv : inV W P.S v) : Internal.Tuple W v (W.num 1) (vectorCode W 1 y) := by
    refine ⟨numNat F 1,vectorVec F y,?_⟩
    intro i hi
    rcases (W.succ 0 i).mp hi with h|rfl
    · exact (W.zero i h).elim
    exact ⟨P.S,vectorGet F y 0,sv⟩
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨κ,r,tk,kd,ik,real,el⟩ := makeElastic (H := H) (zfc h) h.1 hl.1 dl a o₁
    (tuple L sl) bd.2.2.2.1
  obtain ⟨m,p,z,w,b,d,sm,ip,gp,mt,_,gz,_,rz,_,eq,rd,_⟩ :=
    top _ _ (tuple β sb) κ real.1 kd
  obtain rfl := succEq F (W.succ 1) sm
  have er : r = d := setExt F fun i => Set.ext_iff.mp
    (real.2.2.2.2.trans rd.2.2.2.2.symm) i
  subst d
  let x : Fin 2 → M := ![P.S,L]
  have ex : z = vectorCode W 2 x := by
    apply vecExt F (numNat F 2) rz.2.2.2.1.2.1 (vectorVec F x)
    intro i hi
    rcases (W.succ 1 i).mp hi with h|rfl
    · obtain ⟨j,v,gj,gv,gg⟩ := mt i h
      obtain rfl := getUnique F (gp i h) gj
      rcases (W.succ 0 i).mp h with h|rfl
      · exact (W.zero i h).elim
      have e : v = P.S := getUnique F gv (vectorGet F y 0)
      subst v
      exact ⟨P.S,gg,vectorGet F x 0⟩
    exact ⟨L,gz,vectorGet F x 1⟩
  subst z
  have ad : admissible W P (W.num 2) κ b := ⟨rz.record,ik,tk,kd⟩
  exact ⟨κ,b,r,rz,W.succ 0,W.succ 1,emptySupport dh h ad dl sl rz,
    ⟨W.succ 1,p,⟨ip,gp⟩,eq⟩,el,largest F ((W.succ 1 _).mpr (.inr rfl)) rz gz hl.1 dl a⟩

theorem childRequest {u v β : M} (dh : Defined W H) (h : assumptions W P A)
    (req : request W P H k s t l n κ b r) (ans : response W P H l n κ r τ d)
    (su : Omega.finiteSeq W.r P.X l u) (tv : Omega.finiteSeq W.r P.ω l v)
    (cs : Homogeneity.cut W.r u k s) (ct : Homogeneity.cut W.r v k t) (bd : W.r β P.δ) :
    ∃ m σ e c p, W.r β σ ∧ request W P H l u v n m σ e c ∧
      prec W P H l u v σ e k s t τ d ∧ insertBeforeLast W l n m p ∧
      Internal.Exceeds W H P.δ n m p σ e τ d := by
  have sup := (responseDrop dh h req ans).1
  obtain ⟨σ,e,m,c,p,bt,nm,pr,fl,el,top,ip,exc⟩ :=
    first W P H dh A h k s t τ d l n sup req.1 req.2.1
      (fun η x re a S ga gs => (ans.2.2.2 η x re a S ga gs).2.2) u v su tv cs ct β bd
  exact ⟨m,σ,e,c,p,bt,⟨req.2.1,nm,pr.1,fl,el,top⟩,pr,ip,exc⟩

theorem requestAdmissible (F : modelsZF W.r) (req : request W P H k s t l n κ b r) :
    admissible W P n κ b := by
  obtain ⟨i,j,ki,ij,ad⟩ := req.2.2.1.1
  obtain rfl := succEq F req.1 ki
  obtain rfl := succEq F req.2.1 ij
  exact ad

/-- Use an intermediate request domain to absorb the extra ω.
The bound β may be the largest earlier request domain. -/
theorem childWithGap {u v β : M} (dh : Defined W H) (h : assumptions W P A)
    (req : request W P H k s t l n κ b r) (ans : response W P H l n κ r τ d)
    (su : Omega.finiteSeq W.r P.X l u) (tv : Omega.finiteSeq W.r P.ω l v)
    (cs : Homogeneity.cut W.r u k s) (ct : Homogeneity.cut W.r v k t) (bd : W.r β P.δ) :
    ∃ m σ e c p, aboveOmega W β σ ∧ request W P H l u v n m σ e c ∧
      prec W P H l u v σ e k s t τ d ∧ insertBeforeLast W l n m p ∧
      Internal.Exceeds W H P.δ n m p σ e τ d := by
  obtain ⟨_,γ,_,_,_,bg,tmp,_⟩ := childRequest dh h req ans su tv cs ct bd
  have ad := requestAdmissible (zf h) tmp
  obtain ⟨m,σ,e,c,p,gs,rest⟩ := childRequest dh h req ans su tv cs ct ad.2.2.2
  exact ⟨m,σ,e,c,p,⟨γ,ad.1.2.1,bg,gs⟩,rest⟩

theorem requestWitness (h : assumptions W P A) (sup : supported W P H k s t κ b) :
    ∃ f η, height W P H k s t κ b f η := by
  obtain ⟨hk,q,U,B,sq,mu,hB,w⟩ := sup.2
  obtain ⟨_,_,uf,_⟩ := ((filters h).2 _ hk _ sq.2.2.1 _ mu).1
  obtain ⟨f,hf⟩ := uf.1.2 _ hB
  exact ⟨f,(w f hf).2⟩

theorem emptySection (h : assumptions W P A) (init : start W P H L L₁ κ b)
    (req : request W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b r) :
    sectionTest W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b := by
  have F := zf h
  obtain ⟨_,_,ht⟩ := requestWitness h req.2.2.1
  obtain ⟨q,sq,p,hp,gp,_⟩ := ht.1.2.2
  have ep : p = W.num 0 := by
    apply setExt F
    intro i
    refine iff_of_false (fun hi => ?_) (W.zero i)
    obtain ⟨j,hj,_⟩ := gp.2 i hi
    exact W.zero _ hj
  subst p
  have vk := ordinalInV F init.1.1
    (TypeArchive.inaccDomain F (requestAdmissible F req).2.1 (numNat F 0)).2
  let z := W.num 0
  let mem (a b : M) := W.pair (W.num 2) (W.pair a b)
  let c := mem (W.pair (W.num 3) z) (W.pair z z)
  have zn := numMem W (show 0 < 2 by decide)
  have low : W.r c b := by
    apply Internal.Realizes.mem_iff init |>.mpr
    constructor
    · unfold Internal.legal Internal.rename
      exact deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,.inr (.inl rfl),rfl,
        baseTerm (.inr (.inr (.inr ⟨_,vk,rfl,rfl⟩))),
        baseTerm (.inl ⟨_,zn,rfl,_,rfl,rfl⟩),rfl⟩))
    · unfold Internal.truth
      dsimp only
      refine deriveAtom fun _ => .inl ⟨mem z P.S,?_,.inl ⟨rfl,
        .inl ⟨_,_,_,rfl,.inr (.inl ⟨rfl,hp⟩)⟩⟩⟩
      exact .inr (.inl ⟨_,_,_,_,_,.inr (.inl rfl),rfl,
        baseTerm (.inr (.inr (.inr ⟨vk,rfl⟩))),
        baseTerm (.inl ⟨_,zn,rfl,vectorGet F (![P.S,L] : Fin 2 → M) 0⟩),rfl⟩)
  intro η x rx
  obtain ⟨S,gs,_⟩ := rx.2.2.2.1.2.2 _ zn
  have hs : Internal.holds W (H.val η) (mem z S) := by
    refine (trueAtom F (η := η) (s := z) (c := c)
      (dValue F _ _ _ _) (valueUnique F _ _ _ _) ?_).mp (rx.mem_iff.mp low).2
    exact .inr (.inl ⟨_,_,_,_,_,.inr (.inl rfl),rfl,
      baseTerm (.inr (.inr (.inr ⟨vk,rfl⟩))),baseTerm (.inl ⟨_,zn,rfl,gs⟩),rfl⟩)
  have hz : W.r z S := by simpa [Internal.holds,mem,pairEq,numEq] using hs
  exact ⟨S,z,q,gs,gp,sq,⟨z,hz,gp,fun i hi => (W.zero i hi).elim⟩,
    fun i hi => (W.zero i hi).elim⟩

theorem packSmall (h : assumptions W P A) (ad : admissible W P n κ b) :
    inV W (Internal.pack W n κ b) P.δ := by
  have Z := zfc h
  have idel := (WoodinSize.size W.r Z _ h.1).1
  exact (ranks W Z n κ b ad.1).2 _ (TypeArchive.inaccDomain (zf h) idel ad.1.1).1 ad.2.2.2

/-- Ambient sets for separation of the tree and the request graph. -/
theorem historySpaces (h : assumptions W P A) :
    ∃ V Y Q G, (∀ x, W.r x V ↔ inV W x P.δ) ∧ isProduct W.r P.X V Y ∧
      (∀ q, W.r q Q ↔ Homogeneity.word W.r P.ω Y q) ∧ isProduct W.r Q V G := by
  have F := zf h
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 P.δ h.1.1.1).exists
  obtain ⟨Y,hY⟩ := (existsProduct W.r F P.X K).exists
  obtain ⟨Q,hQ⟩ := (finiteSequences W.r F P.ω (D01_09e1.omega h) Y).1.exists
  obtain ⟨G,hG⟩ := (existsProduct W.r F Q K).exists
  exact ⟨K,Y,Q,G,fun x => (inVIff F V hK x).symm,hY,hQ,hG⟩

def readsSection (W : World M) (P : Data M) (k s t l x : M) : Prop :=
  ∃ S f q, Internal.Get W x (W.num 0) S ∧ graphOn W.r f k ∧
    sync W P k s t q ∧ Homogeneity.node W.r S k q f ∧
    ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ W.r j l ∧
      graphValue W.r f i a ∧ Internal.Get W x j (W.pair i a)

theorem sectionRealization (h : assumptions W P A) (req : request W P H k s t l n κ b r) :
    ∃ η x, Internal.Realizes W H.val η P.δ n x κ b ∧ readsSection W P k s t l x := by
  have F := zf h
  obtain ⟨f,η,ht⟩ := requestWitness h req.2.2.1
  obtain ⟨hk,hf,q,sq,node⟩ := ht.1
  obtain ⟨i,j,d,p,x,a,ds,ij,ip,mt,_,_,_,rx⟩ := ht.2.1
  obtain rfl := succEq F req.1 ds.2.2.1
  obtain rfl := succEq F req.2.1 ij
  refine ⟨η,x,rx,P.S,f,q,atZero F req.1 ds ip mt,hf.1,sq,node,?_⟩
  intro i hi
  obtain ⟨j,y,ij,gy,gj⟩ := ds.2.2.2.2.2 i hi
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  obtain ⟨j',_,ij',gap⟩ := (fac.2 i (fac.1 k hk i hi)).2.2.2.2
  obtain rfl := succEq F ij ij'
  have jl := (req.1 j).mpr (((gap k hk).mp hi).symm)
  obtain ⟨v,w,gv,gw,gx⟩ := mt j jl
  obtain rfl := getUnique F (ip.2 j jl) gv
  obtain rfl := getUnique F gj gw
  exact ⟨j,y,ij,jl,gy,gx⟩

open TypeArchive Arithmetic

theorem digitTable (h : assumptions W P A) : ∃ p, Table W p P.ω := by
  have F := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r F _ ho
  have oi : isInitial W.r P.ω := by
    refine ⟨ordOfTransitiveMembers F fac.1 (fun i hi => (fac.2 i hi).1),?_⟩
    intro t ht e
    obtain ⟨s,hs,ns⟩ := ho.1.2 t ht
    obtain ⟨q,hq,_⟩ := existsProduct W.r F s s
    apply finiteSquare F ho hs hq
    exact injectionTrans F (sizeInjections F e).1 (tag F t fun x y hx hy =>
      (hq y).mpr ⟨t,(ns t).mpr (.inr rfl),x,(ns x).mpr (.inl hx),hy⟩)
  obtain ⟨_,p,_,L⟩ := TypeArchive.listing (W := W) F oi.1
  exact ⟨p,L.table F (zfc h _ (.inl rfl)) oi ho (fun _ => id)⟩

variable {p i j a z x y f g : M}

theorem decode (h : assumptions W P A) (tab : Table W p P.ω)
    (hi : W.r i P.ω) (ne : ¬ Omega.voidSet W.r i) :
    ∃ z j a, Internal.Succ W z i ∧ Index W p j a z ∧ W.r j i ∧ W.r a P.ω := by
  rcases ((omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 i hi).2.2.1 with e|⟨z,hz,zi⟩
  · exact (ne e).elim
  have dom := tab.dominate (zf h)
  obtain ⟨C,r⟩ := tab
  obtain ⟨j,a,e⟩ := C.onto ⟨z,hz⟩
  have idx : Index W p j.val a.val z := (r _ _ _).mpr
    ⟨j.property,a.property,congrArg Subtype.val e⟩
  exact ⟨z,_,_,zi,idx,(zi _).mpr (dom _ _ _ idx).1,a.property⟩

def appendStep (W : World M) (p f y : M) : Prop :=
  ∃ i z j a x k, (∀ u, W.r u i ↔ ∃ v, graphValue W.r f u v) ∧
    Internal.Succ W z i ∧ Index W p j a z ∧ graphValue W.r f j x ∧ graphOn W.r x k ∧
    ∀ u, W.r u y ↔ W.r u x ∨ u = W.pair k a

theorem dAppendStep (F : modelsZF W.r) (p : M) : Def₂ W.r (appendStep W p) := by
  intro α i j
  unfold appendStep
  repeat' first | refine dIndex F p _ _ _ | refine dSucc _ _ | refine dGraph _ _
                | refine graphD _ _ _ _ | refine dpair F _ _ _ | refine D.mem _ _ _
                | apply D.all | apply D.ex | apply D.and | apply diff | apply dor

theorem totalHistory (h : assumptions W P A) (R : M → M → Prop) (dr : Def₂ W.r R) :
    ∃ T, graphOn W.r T P.ω ∧ ∀ i, W.r i P.ω → ∃ y, graphValue W.r T i y ∧
      ∃ f, isRestriction W.r T i f ∧
        ((Omega.voidSet W.r i ∧ y = W.num 0) ∨ (¬ Omega.voidSet W.r i ∧ ((∃! z, R f z) → R f y))) := by
  let B (f y : M) := (R f y ∧ ∀ z, R f z → z = y)
  let S (f y : M) := B f y ∨ ((¬ ∃ z, B f z) ∧ y = W.num 0)
  have ds : D W.r (fun v : Bool → M => S (v true) (v false)) := by
    unfold S B
    repeat' first | refine dr _ _ | refine deq _ _ _ | refine dzero _ _
                  | apply D.all | apply D.ex | apply D.neg | apply D.imp | apply D.and | apply dor
  obtain ⟨_,φ,v,e⟩ := D.binary (R := S) ds
  have tot (f : M) : ∃! y, instanceRel W.r φ v f y := by
    simp only [e]
    by_cases b : ∃ z, B f z
    · obtain ⟨z,hz⟩ := b
      exact ⟨z,.inl hz,fun y hy => hy.elim (fun t => hz.2 _ t.1) (fun t => (t.1 ⟨_,hz⟩).elim)⟩
    exact ⟨_,.inr ⟨b,rfl⟩,fun y hy => hy.elim (fun t => (b ⟨_,t⟩).elim) And.right⟩
  obtain ⟨T,gt,recT⟩ := (omegaRecursion W.r (zf h) _ (D01_09e1.omega h) φ v (W.num 0)
    (fun _ _ _ f _ => tot f)).2.1.exists
  refine ⟨T,gt,fun i hi => ?_⟩
  obtain ⟨y,gy,f,rf,u⟩ := recT i hi
  refine ⟨y,gy,f,rf,u.imp_right fun ⟨ne,r⟩ => ⟨ne,?_⟩⟩
  rintro ⟨z,hz,uz⟩
  exact ((e _ _).mp r).elim And.left (fun t => (t.1 ⟨z,hz,uz⟩).elim)

theorem graphDomain (F : modelsZF W.r) (xg : graphOn W.r x i) (yg : graphOn W.r x j) :
    i = j := setExt F fun u => (xg.1.1 u).trans (yg.1.1 u).symm

theorem restrictionValue (F : modelsZF W.r) (rf : isRestriction W.r g i f) :
    graphValue W.r f j x ↔ W.r j i ∧ graphValue W.r g j x := by
  constructor
  · rintro ⟨z,hz,pz⟩
    obtain ⟨zg,a,ai,b,pb⟩ := (rf z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r F j x a b z z pz pb).mp rfl
    exact ⟨ai,z,zg,pz⟩
  · rintro ⟨ji,z,zg,pz⟩
    exact ⟨z,(rf _).mpr ⟨zg,j,ji,x,pz⟩,pz⟩

structure WordRec (W : World M) (P : Data M) (p T : M) : Prop where
  graph : graphOn W.r T P.ω
  root : graphValue W.r T (W.num 0) (W.num 0)
  step : ∀ i z j a x k, W.r i P.ω → Internal.Succ W z i → Index W p j a z →
    graphValue W.r T j x → W.r k P.ω → Omega.finiteSeq W.r P.ω k x →
    ∃ l y, Internal.Succ W k l ∧ graphValue W.r T i y ∧ Omega.finiteSeq W.r P.ω l y ∧
      Homogeneity.cut W.r y k x ∧ graphValue W.r y k a

theorem zeroNat (h : assumptions W P A) : W.r (W.num 0) P.ω := by
  obtain ⟨z,hz,ez⟩ := (D01_09e1.omega h).1.1
  rwa [← show z = W.num 0 from setExt (zf h) fun i => iff_of_false (ez i) (W.zero i)]

theorem wordsExist (h : assumptions W P A) (tab : Table W p P.ω) :
    ∃ T, WordRec W P p T := by
  have F := zf h
  have ho := D01_09e1.omega h
  obtain ⟨T,gt,rt⟩ := totalHistory h _ (dAppendStep F p)
  refine ⟨T,gt,?_,?_⟩
  · obtain ⟨y,gy,_,_,u⟩ := rt _ (zeroNat h)
    rcases u with ⟨_,rfl⟩|⟨e,_⟩
    · exact gy
    · exact (e W.zero).elim
  intro i z j a x k hi zi idx gx hk sx
  obtain ⟨y,gy,f,rf,u⟩ := rt _ hi
  rcases u with ⟨e,_⟩|⟨_,u⟩
  · exact (e z ((zi z).mpr (.inr rfl))).elim
  have ji := (zi j).mpr (tab.dominate F _ _ _ idx).1
  have ha : W.r a P.ω := by
    obtain ⟨C,c⟩ := tab
    exact ((c _ _ _).mp idx).choose_spec.choose
  obtain ⟨l,hl,kl⟩ := ho.1.2 k hk
  obtain ⟨w,aw,sw⟩ := ((finiteSequences W.r F _ ho P.ω).2 _ hk).2 _ sx |>.2.2 a ha l kl |>.exists
  have dom (t) : W.r t i ↔ ∃ v, graphValue W.r f t v := by
    constructor
    · intro ti
      obtain ⟨v,gv⟩ := (gt.1.1 t).mp ((omegaOrder W.r F _ ho).1 _ hi _ ti)
      exact ⟨v,(restrictionValue F rf).mpr ⟨ti,gv⟩⟩
    · rintro ⟨v,gv⟩
      exact ((restrictionValue F rf).mp gv).1
  have step : appendStep W p f w := by
    refine ⟨i,z,j,a,x,k,dom,zi,idx,(restrictionValue F rf).mpr ⟨ji,gx⟩,sx.1,fun t => ?_⟩
    exact (aw t).trans (or_congr_right ⟨fun e => (pairExists W.r F _ _).unique e
      (W.pairs _ _),fun e => e.symm ▸ W.pairs _ _⟩)
  have uniq (v) (hv : appendStep W p f v) : v = w := by
    obtain ⟨i',z',j',a',x',k',dm,sz,ix,gx',gk',ap⟩ := hv
    have ei : i = i' := setExt F fun t => (dom t).trans (dm t).symm
    subst i'
    obtain rfl := uniquePred F zi sz
    obtain ⟨rfl,rfl⟩ := tab.inj idx ix
    obtain rfl := vals gt gx ((restrictionValue F rf).mp gx').2
    obtain rfl := graphDomain F sx.1 gk'
    apply setExt F
    intro t
    rw [ap,aw]
    exact or_congr_right ⟨fun e => e.symm ▸ W.pairs _ _,
      fun e => (pairExists W.r F _ _).unique e (W.pairs _ _)⟩
  obtain rfl := uniq y (u ⟨w,step,uniq⟩)
  exact ⟨l,y,kl,gy,sw,⟨sx.1,fun t ht => (aw t).mpr (.inl ht)⟩,
    _,(aw _).mpr (.inr (W.pairs k a)),W.pairs _ _⟩

variable {T : M}
open Homogeneity
def indexed (W : World M) (P : Data M) (T i : M) :=
  ∃ k t, W.r k P.ω ∧ graphValue W.r T i t ∧ Omega.finiteSeq W.r P.ω k t ∧
    (k = i ∨ W.r k i) ∧ ∀ j u, W.r j k → cut W.r t j u →
      ∃ a, W.r a i ∧ graphValue W.r T a u

theorem indexedAll (h : assumptions W P A) (tab : Table W p P.ω) (recT : WordRec W P p T) :
    ∀ i, W.r i P.ω → indexed W P T i := by
  have F := zf h
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  refine setInduction F ?_ ?_
  · unfold indexed Omega.finiteSeq cut setIncl
    repeat' first | refine dparam _ _ | refine dGraph _ _ | refine dgraph _ _ _
                  | refine graphD _ _ _ _ | refine D.mem _ _ _ | refine deq _ _ _
                  | apply D.all | apply D.imp | apply D.ex | apply D.and | apply dor
  intro i ih hi
  by_cases e : Omega.voidSet W.r i
  · have eq : i = W.num 0 := setExt F fun j => iff_of_false (e j) (W.zero j)
    subst i
    exact ⟨_,_,hi,recT.root,emptySeq _,.inl rfl,fun j _ hj => (W.zero j hj).elim⟩
  obtain ⟨z,j,a,zi,ix,ji,_⟩ := decode h tab hi e
  obtain ⟨k,x,hk,gx,sx,kj,old⟩ := ih j ji (fac.1 _ hi _ ji)
  obtain ⟨l,y,kl,gy,sy,cy,_⟩ := recT.step i z j a x k hi zi ix gx hk sx
  have ki := kj.elim (fun v => v.symm ▸ ji : k = j → W.r k i) ((fac.2 i hi).1 j ji k)
  obtain ⟨l',_,kl',gap⟩ := (fac.2 k hk).2.2.2.2
  obtain rfl := succEq F kl kl'
  refine ⟨l,y,succNat h hk kl,gy,sy,(gap _ hi).mp ki,?_⟩
  intro b u bl cu
  rcases (kl b).mp bl with bk|rfl
  · have cx : cut W.r x b u := by
      refine ⟨cu.1,graphSub F cu.1 ?_⟩
      intro c cb w gw
      obtain ⟨v,gv⟩ := (sx.1.1.1 c).mp ((fac.2 k hk).1 _ bk _ cb)
      rwa [vals sy.1 (gvSub cu.2 gw) (gvSub cy.2 gv)]
    obtain ⟨m,mj,gm⟩ := old b u bk cx
    exact ⟨m,(fac.2 i hi).1 _ ji _ mj,gm⟩
  · exact ⟨j,ji,cutEq F sy.1 cy cu ▸ gx⟩

theorem parentInfo (h : assumptions W P A) (tab : Table W p P.ω) (recT : WordRec W P p T)
    (g : graphValue W.r T i t) (st : Omega.finiteSeq W.r P.ω k t)
    (ne : i ≠ W.num 0) :
    ∃ z j a l x, Internal.Succ W z i ∧ Index W p j a z ∧ W.r j i ∧
      Internal.Succ W l k ∧ graphValue W.r T j x ∧ cut W.r t l x ∧ graphValue W.r t l a := by
  have F := zf h
  have hi := (recT.graph.1.1 i).mpr ⟨t,g⟩
  obtain ⟨z,j,a,zi,ix,ji,_⟩ := decode h tab hi
    (fun v => ne (setExt F fun b => iff_of_false (v b) (W.zero b)))
  obtain ⟨l,x,hl,gx,sx,_⟩ := indexedAll h tab recT j
    ((omegaOrder W.r F _ (D01_09e1.omega h)).1 _ hi _ ji)
  obtain ⟨k',y,lk,gy,sy,cy,ga⟩ := recT.step i z j a x l hi zi ix gx hl sx
  obtain rfl := vals recT.graph g gy
  obtain rfl := graphDomain F st.1 sy.1
  exact ⟨z,j,a,l,x,zi,ix,ji,lk,gx,cy,ga⟩

theorem wordUnique (h : assumptions W P A) (tab : Table W p P.ω) (recT : WordRec W P p T) :
    ∀ k, W.r k P.ω → ∀ t, Omega.finiteSeq W.r P.ω k t → ∃! i, graphValue W.r T i t := by
  have F := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r F _ ho
  refine setInduction F ?_ ?_
  · unfold Omega.finiteSeq ExistsUnique
    dsimp only
    repeat' first | refine dparam _ _ | refine dGraph _ _ | refine dgraph _ _ _
                  | refine graphD _ _ _ _ | refine deq _ _ _
                  | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk t st
  rcases (fac.2 k hk).2.2.1 with e|⟨l,hl,lk⟩
  · have eq : t = W.num 0 := by
      apply setExt F
      intro z
      exact iff_of_false (fun hz => by
        obtain ⟨j,hj,_⟩ := st.1.2 z hz
        exact e j hj) (W.zero z)
    subst t
    refine ⟨_,recT.root,fun i gi => ?_⟩
    by_contra ne
    obtain ⟨_,_,_,l,_,_,_,_,lk,_⟩ := parentInfo h tab recT gi st ne
    exact e l ((lk l).mpr (.inr rfl))
  have ll := (lk l).mpr (.inr rfl)
  obtain ⟨x,rx,sx⟩ := (((finiteSequences W.r F _ ho P.ω).2 k hk).2 t st).2.1 l
    (fun u hu => (lk u).mpr (.inl hu)) hl |>.exists
  have cx : cut W.r t l x := ⟨sx.1,fun u hu => ((rx u).mp hu).1⟩
  obtain ⟨j,gj,uj⟩ := ih l ll hl x sx
  obtain ⟨a,ga⟩ := (st.1.1.1 l).mp ll
  obtain ⟨z,ix,hz⟩ := tab.total ((recT.graph.1.1 j).mpr ⟨_,gj⟩) (st.2 _ _ ga)
  obtain ⟨i,hi,zi⟩ := ho.1.2 z hz
  obtain ⟨k',y,lk',gy,sy,cy,ay⟩ := recT.step i z j a x l hi zi ix gj hl sx
  obtain rfl := succEq F lk lk'
  have eq : y = t := by
    have sub {v w} (sv : graphOn W.r v k) (cv : cut W.r v l x) (cw : cut W.r w l x)
        (av : graphValue W.r v l a) (aw : graphValue W.r w l a) : setIncl W.r v w := by
      apply graphSub F sv
      intro m hm b gb
      rcases (lk m).mp hm with ml|rfl
      · obtain ⟨c,gc⟩ := (sx.1.1.1 m).mp ml
        rw [vals sv gb (gvSub cv.2 gc)]
        exact gvSub cw.2 gc
      rwa [vals sv gb av]
    exact setExt F fun u => ⟨sub sy.1 cy cx ay ga u,sub st.1 cx cy ga ay u⟩
  subst y
  refine ⟨i,gy,fun m gm => ?_⟩
  have ne : m ≠ W.num 0 := by
    intro eq
    subst m
    obtain rfl := vals recT.graph gm recT.root
    obtain ⟨u,hu,_⟩ := ga
    exact W.zero _ hu
  obtain ⟨z',j',a',l',x',zm,ix',_,lk',gj',cx',ga'⟩ := parentInfo h tab recT gm st ne
  obtain rfl := uniquePred F lk lk'
  obtain rfl := cutEq F st.1 cx cx'
  obtain rfl := uj j' gj'
  obtain rfl := vals st.1 ga ga'
  obtain rfl := tab.unique ix ix'
  exact succEq F zm zi

theorem enumerateWords (h : assumptions W P A) : ∃ T, listing W P T := by
  obtain ⟨p,tab⟩ := digitTable h
  obtain ⟨T,recT⟩ := wordsExist h tab
  refine ⟨T,recT.graph,recT.root,?_,?_⟩
  · rintro t ⟨k,hk,st⟩
    exact wordUnique h tab recT k hk t st
  intro i t g
  obtain ⟨k,x,hk,gx,sx,ki,pref⟩ := indexedAll h tab recT i ((recT.graph.1.1 i).mpr ⟨_,g⟩)
  obtain rfl := vals recT.graph g gx
  refine ⟨k,hk,sx,ki,pref,fun ne => ?_⟩
  obtain ⟨_,j,_,l,u,_,_,ji,lk,gu,cu,_⟩ := parentInfo h tab recT g sx ne
  exact ⟨l,u,j,lk,cu,ji,gu⟩

/-- One selector for all nonempty subfamilies of the record space. -/
def Selector (W : World M) (V C : M) : Prop :=
  ∃ D, graphOn W.r C D ∧ (∀ B, W.r B D ↔ setIncl W.r B V ∧ ∃ y, W.r y B) ∧
    ∀ B y, graphValue W.r C B y → W.r y B

theorem selectorExists (h : assumptions W P A) (V : M) : ∃ C, Selector W V C := by
  have F := zf h
  obtain ⟨U,pow⟩ := (powerSetSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) V
  obtain ⟨B,hB⟩ := cutSet F U (P := fun x => ∃ y, W.r y x) (D.ex (D.mem W.r none (some ())))
  obtain ⟨C,g,c⟩ := Factor.Tree.select F (zfc h _ (.inl rfl)) B (fun x y => W.r y x)
    (fun i j => D.mem _ j i) (fun x hx => ((hB x).mp hx).2)
  exact ⟨C,B,g,fun x => (hB x).trans (and_congr_left' (pow x)),c⟩

def selected (W : World M) (V C : M) (R : M → Prop) (y : M) : Prop :=
  ∃ B, (∀ x, W.r x B ↔ W.r x V ∧ R x) ∧ graphValue W.r C B y

variable {V C : M}

theorem selectUnique (F : modelsZF W.r) (sc : Selector W V C) {R : M → Prop}
    (dR : D W.r (fun s : Unit → M => R (s ()))) (ex : ∃ y, W.r y V ∧ R y) :
    ∃! y, selected W V C R y := by
  obtain ⟨D,g,dom,_⟩ := sc
  obtain ⟨B,e⟩ := cutSet F V dR
  obtain ⟨y,vy,ry⟩ := ex
  have bd := (dom B).mpr ⟨fun x hx => ((e x).mp hx).1,y,(e y).mpr ⟨vy,ry⟩⟩
  obtain ⟨x,gx⟩ := (g.1.2 B bd).exists
  refine ⟨x,⟨B,e,gx⟩,?_⟩
  rintro z ⟨B',e',gz⟩
  obtain rfl := setExt F (a := B) (b := B') (fun u => (e u).trans (e' u).symm)
  exact vals g gz gx

omit [Nonempty M] in
theorem selectedSpec {R : M → Prop} (sc : Selector W V C) (s : selected W V C R y) :
    W.r y V ∧ R y := by
  obtain ⟨B,e,g⟩ := s
  exact (e y).mp (sc.choose_spec.2.2 _ _ g)

theorem dSelected {R : M → M → Prop} (dr : Def₂ W.r R) (V C : M) :
    Def₂ W.r (fun x y => selected W V C (R x) y) := by
  intro α i j
  unfold selected
  repeat' first | refine dgraph _ _ _ | refine dr _ _ | refine dparam _ _
                | refine D.mem _ _ _ | apply D.all | apply D.ex | apply D.and | apply diff

/-- On any parameter set, separate the domain of nonempty candidate families
and collect the selected values in one graph. -/
theorem selectionGraph (F : modelsZF W.r) (sc : Selector W V C) {R : M → M → Prop}
    (dr : Def₂ W.r R) (Q : M) :
    ∃ B G, graphOn W.r G B ∧ (∀ q, W.r q B ↔ W.r q Q ∧ ∃ x, W.r x V ∧ R q x) ∧
      ∀ q x, graphValue W.r G q x ↔ W.r q Q ∧ selected W V C (R q) x := by
  obtain ⟨B,hB⟩ := cutSet F Q (P := fun q => ∃ x, W.r x V ∧ R q x)
    (D.ex ((dparam none V).and (dr (some ()) none)))
  obtain ⟨_,φ,v,e⟩ := D.binary (R := fun q x => selected W V C (R q) x)
    (dSelected dr V C true false)
  obtain ⟨G,g,eq⟩ := (exactGraph W.r F φ v B (by
    intro q hq
    simp only [e]
    exact selectUnique F sc ((dr true false).sub
      (fun i => if i then .inr q else .inl ())) ((hB q).mp hq).2)).exists
  refine ⟨B,G,g,hB,fun q x => ?_⟩
  rw [eq,hB,e]
  exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,x,selectedSpec sc u.2⟩,u.2⟩⟩

/-- All requests at proper prefixes are bounded by the immediately
preceding request. The matching responses have smaller domains. -/
def priorBound (W : World M) (Γ q i β : M) : Prop :=
  ∀ j v a x m τ d σ e, W.r j i → cut W.r q j v →
    graphValue W.r Γ v (Internal.pack W m τ d) →
    graphValue W.r q j (W.pair x (Internal.pack W a σ e)) →
    (W.r τ β ∨ τ = β) ∧ W.r σ β

variable {Γ q v m σ e β : M}

theorem priorBoundStep (F : modelsZF W.r) (oj : isOrdSet W.r j)
    (req : request W P H k s t l n κ b r) (gq : graphOn W.r q i)
    (gv : graphOn W.r Γ V) (ji : Internal.Succ W j i) (cv : cut W.r q j v)
    (gr : graphValue W.r Γ v (Internal.pack W n κ b))
    (ga : graphValue W.r q j (W.pair x (Internal.pack W n τ d)))
    (ans : response W P H l n κ r τ d)
    (old : j ≠ W.num 0 → transition W P H T Γ v j k s t l n κ b) :
    priorBound W Γ q i κ := by
  intro u w a y m ρ c σ e ui cw gc ge
  rcases (ji u).mp ui with uj|rfl
  · have tr := old (fun eq => W.zero u (eq ▸ uj))
    have uw : cut W.r v u w := by
      refine ⟨cw.1,graphSub F cw.1 ?_⟩
      intro z zu b gb
      have zj := oj.1 u uj z zu
      obtain ⟨c,hc⟩ := (cv.1.1.1 z).mp zj
      rw [vals gq (gvSub cw.2 gb) (gvSub cv.2 hc)]
      exact hc
    have val : graphValue W.r v u (W.pair y (Internal.pack W a σ e)) := by
      obtain ⟨c,hc⟩ := (cv.1.1.1 u).mp uj
      rwa [vals gq ge (gvSub cv.2 hc)]
    obtain ⟨⟨_,_,rt,tk⟩,⟨_,_,st,sk⟩⟩ := tr.1 _ _ _ _ _ _ _ _ _ uj uw gc val
    have ok := (requestAdmissible F req).1.2.1.1
    exact ⟨.inl (transOrd ok rt tk),transOrd ok st sk⟩
  · obtain rfl := cutEq F gq cv cw
    have dom := (W.pair_injective (vals gv gc gr)).1
    have dom' := (W.pair_injective (W.pair_injective (vals gq ge ga)).2).1
    obtain ⟨_,_,lt,_⟩ := ans.2.2.1
    exact ⟨.inr dom,dom'.symm ▸ lt⟩

theorem transitionExists {u : M} (dh : Defined W H) (h : assumptions W P A)
    (bound : priorBound W Γ q i β) (bd : W.r β P.δ)
    (ji : W.r j i) (gt : graphValue W.r T j t)
    (ga : graphValue W.r q j (W.pair x (Internal.pack W n τ d)))
    (req : request W P H k s t l n κ b r) (ans : response W P H l n κ r τ d)
    (su : Omega.finiteSeq W.r P.X l u) (tv : Omega.finiteSeq W.r P.ω l v)
    (cs : cut W.r u k s) (ct : cut W.r v k t) :
    ∃ m σ e c, request W P H l u v n m σ e c ∧ transition W P H T Γ q i l u v n m σ e := by
  obtain ⟨m,σ,e,c,p,⟨γ,og,bg,gs⟩,rq,pr,ip,ex⟩ := childWithGap dh h req ans su tv cs ct bd
  refine ⟨m,σ,e,c,rq,?_,j,k,s,t,x,τ,d,p,ji,gt,req.1,ct,cs,ga,pr,ip,ex⟩
  intro a w z y b' ρ d' ξ f ai cw gρ gξ
  obtain ⟨rb,xb⟩ := bound _ _ _ _ _ _ _ _ _ ai cw gρ gξ
  exact ⟨⟨γ,og,rb.elim (fun lt => transOrd og.1 lt bg) (fun e => e.symm ▸ bg),gs⟩,
    γ,og,transOrd og.1 xb bg,gs⟩

theorem initialData (h : assumptions W P A) :
    ∃ (H : {B // Hierarchy W B}) (T L L₁ V C κ b r : M),
      Defined W H ∧ listing W P T ∧ indiscernibles W P H L L₁ ∧
      (∀ x, W.r x V ↔ inV W x P.δ) ∧ Selector W V C ∧
      W.r (Internal.pack W (W.num 2) κ b) V ∧ start W P H L L₁ κ b ∧
      request W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b r ∧
      sectionTest W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b := by
  obtain ⟨H,dh⟩ := available W (zfc h)
  obtain ⟨T,lt⟩ := enumerateWords h
  obtain ⟨L,L₁,tops⟩ := chooseTops dh h
  obtain ⟨V,_,_,_,hv,_⟩ := historySpaces h
  obtain ⟨C,sc⟩ := selectorExists h V
  obtain ⟨κ,b,r,init,rq⟩ := rootRequest dh h tops
  exact ⟨H,T,L,L₁,V,C,κ,b,r,dh,lt,tops,hv,sc,
    (hv _).mpr (packSmall h (requestAdmissible (zf h) rq)),init,rq,emptySection h init rq⟩


set_option maxHeartbeats 1800000

section Definability
variable {α : Type} (Z : SetTheory.models W.r Core.ZFC) (dh : Defined W H)

theorem dDom (Z : SetTheory.models W.r Core.ZFC) (i : α) :
    D W.r (fun s => Domain W (s i)) := by
  obtain ⟨p,hp⟩ := Uniform.domain.{u} ()
  exact ⟨Unit,inferInstance,p,fun _ => .inl i,fun _ => hp W Z _⟩

theorem dOrdinal (i : α) : D W.r (fun s => IsOrdinal W.r (s i)) :=
  ⟨Unit,inferInstance,Core.ordinal (),fun _ => .inl i,fun _ => Iff.rfl⟩

theorem dKur (i j k : α) : D W.r (fun s => kuratowski W.r (s i) (s j) (s k)) :=
  ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl i,.inl j,.inl k],fun s =>
    (graphFormulas W.r ![s i,s j,s k] 0 1 2).1⟩

theorem dTermValue (i j : α) {f : (α → M) → M} (df : DefTerm W f) :
    D W.r (fun s => graphValue W.r (s i) (s j) (f s)) := by
  have d : D W.r (fun s => ∃ x, x = f s ∧ graphValue W.r (s i) (s j) x) := by
    apply D.ex
    exact (df some none).and (graphD _ (some i) (some j) none)
  exact d.cong fun _ => by simp

theorem dSeq (Y : M) (k x : α) :
    D W.r (fun s => Omega.finiteSeq W.r Y (s k) (s x)) := by
  unfold Omega.finiteSeq
  repeat' first | refine dGraph _ _ | refine graphD _ _ _ _ | refine dparam _ _
                | apply D.all | apply D.imp | apply D.and

theorem dCut (x k u : α) : D W.r (fun s => cut W.r (s x) (s k) (s u)) := by
  unfold cut setIncl
  repeat' first | refine dGraph _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.and

local macro "basicD" F:ident : tactic => `(tactic| first
  | refine dSucc _ _
  | refine dGraph _ _
  | refine dCut _ _ _
  | refine dSeq _ _ _
  | refine graphD _ _ _ _
  | refine dgraph _ _ _
  | refine dGet $F _ _ _
  | refine dVec $F _ _
  | refine dInV $F _ _
  | refine dInj $F _ _ _
  | refine dNat _ _
  | refine dOrdinal _
  | refine dInacc _
  | refine deq _ _ _
  | refine D.mem _ _ _
  | refine dparam _ _
  | apply D.ex | apply D.all | apply D.and | apply dor | apply diff | apply D.neg | apply D.imp
  | refine teq _ ?_ | refine tmem _ ?_ | refine dTermValue _ _ ?_
  | refine tvar _ | refine tconst _ | apply tpair $F
  | dsimp only [Function.comp_apply])

theorem dSlotTerm (F : modelsZF W.r) (n κ p t v y : α) : D W.r (fun s =>
    Internal.term W false (Internal.free W (s n) (s κ) (some (s p)) none)
      (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  simp only [Option.elim, Bool.false_eq_true, ite_false]
  repeat' basicD F

theorem dSlotAtom (F : modelsZF W.r) (n κ p t c b : α) : D W.r (fun s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s κ) (some (s p)) none) (s t))
      (s c) (s b)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine dSlotTerm F _ _ _ _ _ _ | basicD F

theorem dSlotRename (F : modelsZF W.r) (n κ p c b : α) : D W.r (fun s =>
    Internal.rename W (s n) (s κ) (some (s p)) none (s c) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine dSlotAtom F _ _ _ _ _ _ | basicD F

include Z
theorem dFlat (n κ b l r : α) : D W.r (fun s => flat W (s n) (s κ) (s b) (s l) (s r)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold flat Internal.slots
  simp only [Set.ext_iff,Set.mem_ofPred_eq]
  repeat' first | refine dSlotRename F _ _ _ _ _ | refine dInitial Z _ _ _ | basicD F

theorem dAdmissible (P : Data M) (n κ b : α) : D W.r (fun s =>
    admissible W P (s n) (s κ) (s b)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have th : D W.r (fun s : α → M => W.r P.θ (s κ)) :=
    (D.mem W.r true false).sub (fun i => if i then .inr P.θ else .inl κ)
  unfold admissible Internal.Record
  repeat' first | exact th | refine dDom Z _ | refine dLegal F _ _ _ | basicD F

theorem dElastic (n b : α) : D W.r (fun s => Internal.Elastic W (s n) (s b)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold Internal.Elastic Internal.labels
  repeat' basicD F

theorem dLower (m τ d n κ b : α) :
    D W.r (fun s => bareLower W (s m) (s τ) (s d) (s n) (s κ) (s b)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold bareLower Internal.Lower Internal.labels Internal.pack
  repeat' first | refine dInitial Z _ _ _ | basicD F


theorem dSync (P : Data M) (k s t q : α) : D W.r (fun v =>
    sync W P (v k) (v s) (v t) (v q)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold sync
  repeat' basicD F

theorem dSection (P : Data M) (k s t f : α) : D W.r (fun v =>
    sectionMem W P (v k) (v s) (v t) (v f)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold sectionMem node
  repeat' first | refine dSync Z P _ _ _ _ | refine dKur _ _ _ | basicD F

theorem dHead (x a : α) : D W.r (fun s => Internal.Get W (s x) (W.num 0) (s a)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  exact (dGet F (0 : Fin 3) 1 2).sub ![.inl x,.inr (W.num 0),.inl a]

omit Z in
theorem dLeft (u : M) (i : α) : D W.r (fun s => W.r u (s i)) :=
  (D.mem W.r true false).sub (fun j => if j then .inr u else .inl i)

include dh
theorem dRealP (P : Data M) (η n x κ b : α) : D W.r (fun s =>
    Internal.Realizes W H.val (s η) P.δ (s n) (s x) (s κ) (s b)) :=
  (dReal Z dh (0 : Fin 6) 1 2 3 4 5).sub ![.inl η,.inr P.δ,.inl n,.inl x,.inl κ,.inl b]

theorem dWit (P : Data M) (k i j u v : α) :
    D W.r (fun s => witness W P H (s k) (s i) (s u) (s v) (s j)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have da {β : Type} (k f l d : β) : D W.r (fun s => dataSlots W P.S (s k) (s f) (s l) (s d)) :=
    (dData Z (0 : Fin 5) 1 2 3 4).sub ![.inr P.S,.inl k,.inl f,.inl l,.inl d]
  have dv {β : Type} (a : β) : D W.r (fun s => inV W P.S (s a)) :=
    (dInV F true false).sub (fun i => if i then .inr P.S else .inl a)
  unfold LiftData.witness Internal.Match
  repeat' first | refine da _ _ _ _ | refine dv _ | refine dInitial Z _ _ _
                | refine dRealP Z dh P _ _ _ _ _ | refine dLeft _ _ | basicD F

theorem dHeight (P : Data M) (k s t κ b f η : α) : D W.r (fun v =>
    height W P H (v k) (v s) (v t) (v κ) (v b) (v f) (v η)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold height
  repeat' first | refine dSection Z P _ _ _ _ | refine dWit Z dh P _ _ _ _ _ | basicD F

theorem dSupported (P : Data M) (k s t κ b : α) : D W.r (fun v =>
    supported W P H (v k) (v s) (v t) (v κ) (v b)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold supported almost
  repeat' first | refine dAdmissible Z P _ _ _ | refine dSync Z P _ _ _ _
                | refine dSection Z P _ _ _ _ | refine dHeight Z dh P _ _ _ _ _ _ _ | basicD F

theorem dPrec (P : Data M) (k s t κ b j u w τ d : α) : D W.r (fun v =>
    prec W P H (v k) (v s) (v t) (v κ) (v b) (v j) (v u) (v w) (v τ) (v d)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold prec almost
  repeat' first | refine dSupported Z dh P _ _ _ _ _ | refine dSync Z P _ _ _ _
                | refine dSection Z P _ _ _ _ | refine dHeight Z dh P _ _ _ _ _ _ _ | basicD F

theorem dRequest (P : Data M) (k s t l n κ b r : α) : D W.r (fun v =>
    request W P H (v k) (v s) (v t) (v l) (v n) (v κ) (v b) (v r)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold request declares
  repeat' first | refine dSupported Z dh P _ _ _ _ _ | refine dFlat Z _ _ _ _ _
                | refine dElastic Z _ _ | refine dRealP Z dh P _ _ _ _ _ | refine dHead Z _ _ | basicD F

theorem dResponse (P : Data M) (l n κ r τ d : α) : D W.r (fun v =>
    response W P H (v l) (v n) (v κ) (v r) (v τ) (v d)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold response declares twoBelow
  repeat' first | refine dAdmissible Z P _ _ _ | refine dLower Z _ _ _ _ _ _
                | refine dElastic Z _ _ | refine dRealP Z dh P _ _ _ _ _ | refine dHead Z _ _
                | refine dLeft _ _ | basicD F

theorem dTransition (P : Data M) (T : M) (G q i k s t l n κ b : α) : D W.r (fun v =>
    transition W P H T (v G) (v q) (v i) (v k) (v s) (v t) (v l) (v n) (v κ) (v b)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold transition aboveOmega Internal.pack Internal.Exceeds Internal.Match insertBeforeLast
  repeat' first | refine dPrec Z dh P _ _ _ _ _ _ _ _ _ _ | refine dDom Z _
                | refine dRealP Z dh P _ _ _ _ _ | basicD F

end Definability
end PC2D1.FND06.ResponseTree
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.ResponseTree
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 D01_09c5 Homogeneity TypeArchive
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {H : {B // Hierarchy W B}} {A k s t l n κ b r τ d L L₁ : M}
  {T V C Y U Q R G R' G' q i y j v x w m σ e z : M}
set_option maxHeartbeats 1200000

section
variable (W : World M) (P : Data M) (H : {B // Hierarchy W B})

def inputAt (q k s : M) : Prop :=
  Omega.finiteSeq W.r P.X k s ∧
    ∀ j, W.r j k → ∃ x w, graphValue W.r q j (W.pair x w) ∧ graphValue W.r s j x

def offer (T U G q i y : M) : Prop :=
  ∃ k s t l n κ b r, graphValue W.r T i t ∧ Omega.finiteSeq W.r P.ω k t ∧
    inputAt W P q k s ∧ y = Internal.pack W n κ b ∧ request W P H k s t l n κ b r ∧
    (i = W.num 0 → y = U) ∧ (i ≠ W.num 0 → transition W P H T G q i k s t l n κ b)

def answers (y w : M) : Prop :=
  ∃ n κ b l r τ d, y = Internal.pack W n κ b ∧ flat W n κ b l r ∧
    w = Internal.pack W n τ d ∧ response W P H l n κ r τ d

def past (G q i : M) : Prop :=
  ∀ j v, W.r j i → cut W.r q j v → ∃ x w y, graphValue W.r q j (W.pair x w) ∧
    graphValue W.r G v y ∧ answers W P H y w

/-- A partial solution need only contain the predecessors of its nodes. -/
def solution (T U V C Y R G : M) : Prop :=
  graphOn W.r G R ∧ ∀ q, W.r q R → ∃ i y, W.r i P.ω ∧ Omega.finiteSeq W.r Y i q ∧
    graphValue W.r G q y ∧ past W P H G q i ∧ selected W V C (offer W P H T U G q i) y

end

section
variable {α : Type} (Z : SetTheory.models W.r Core.ZFC) (dh : Defined W H)
include Z

local macro "basicD" F:ident : tactic => `(tactic| first
  | refine dSucc _ _
  | refine dGraph _ _
  | refine dCut _ _ _
  | refine dSeq _ _ _
  | refine graphD _ _ _ _
  | refine dgraph _ _ _
  | refine dGet $F _ _ _
  | refine dVec $F _ _
  | refine dInV $F _ _
  | refine dInj $F _ _ _
  | refine dNat _ _
  | refine dOrdinal _
  | refine dInacc _
  | refine deq _ _ _
  | refine D.mem _ _ _
  | refine dparam _ _
  | apply D.ex | apply D.all | apply D.and | apply dor | apply diff | apply D.neg | apply D.imp
  | refine teq _ ?_ | refine tmem _ ?_ | refine dTermValue _ _ ?_
  | refine tvar _ | refine tconst _ | apply tpair $F
  | dsimp only [Function.comp_apply])

theorem dInput (P : Data M) (q k s : α) : D W.r (fun f => inputAt W P (f q) (f k) (f s)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold inputAt
  repeat' basicD F

include dh

theorem dOffer (P : Data M) (T U : M) (G q i y : α) :
    D W.r (fun f => offer W P H T U (f G) (f q) (f i) (f y)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold offer Internal.pack Ne
  repeat' first | refine dInput Z P _ _ _ | refine dRequest Z dh P _ _ _ _ _ _ _ _
                | refine dTransition Z dh P T _ _ _ _ _ _ _ _ _ _ | basicD F

theorem dAnswers (P : Data M) (y w : α) : D W.r (fun f => answers W P H (f y) (f w)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold answers Internal.pack
  repeat' first | refine dFlat Z _ _ _ _ _ | refine dResponse Z dh P _ _ _ _ _ _ | basicD F

theorem dSolution (P : Data M) (T U V C Y : M) (R G : α) :
    D W.r (fun f => solution W P H T U V C Y (f R) (f G)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold solution past selected
  repeat' first | refine dAnswers Z dh P _ _ | refine dOffer Z dh P T U _ _ _ _ | basicD F

end


def agrees (W : World M) (G G' q i : M) :=
  ∀ j v, W.r j i → cut W.r q j v → ∀ y, graphValue W.r G v y ↔ graphValue W.r G' v y

omit [Nonempty M] in
theorem agrees.symm (a : agrees W G G' q i) : agrees W G' G q i :=
  fun j v ji cv y => (a j v ji cv y).symm

omit [Nonempty M] in
theorem carryOffer (a : agrees W G G' q i) (o : offer W P H T U G q i y) :
    offer W P H T U G' q i y := by
  obtain ⟨k,s,t,l,n,κ,b,r,gt,st,inp,e,req,init,tr⟩ := o
  refine ⟨k,s,t,l,n,κ,b,r,gt,st,inp,e,req,init,fun ne => ⟨?_,(tr ne).2⟩⟩
  intro j v u x m τ d σ e ji cv gy
  exact (tr ne).1 _ _ _ _ _ _ _ _ _ ji cv ((a j v ji cv _).mpr gy)

theorem carryNode (a : agrees W G G' q i) (pa : past W P H G q i)
    (sel : selected W V C (offer W P H T U G q i) y) :
    past W P H G' q i ∧ selected W V C (offer W P H T U G' q i) y := by
  constructor
  · intro j v ji cv
    obtain ⟨x,w,z,gx,gz,ans⟩ := pa j v ji cv
    exact ⟨x,w,z,gx,(a _ _ ji cv _).mp gz,ans⟩
  obtain ⟨B,hB,g⟩ := sel
  exact ⟨B,fun u => (hB u).trans (and_congr_right' ⟨carryOffer a,carryOffer a.symm⟩),g⟩

theorem solution.atNode (F : modelsZF W.r) (sol : solution W P H T U V C Y R G)
    (qr : W.r q R) (gq : graphOn W.r q i) :
    W.r i P.ω ∧ Omega.finiteSeq W.r Y i q ∧ past W P H G q i ∧
      ∃ y, graphValue W.r G q y ∧ selected W V C (offer W P H T U G q i) y := by
  obtain ⟨m,y,hm,sm,gy,pa,sel⟩ := sol.2 q qr
  obtain rfl := graphDomain F gq sm.1
  exact ⟨hm,sm,pa,y,gy,sel⟩

theorem solution.compatible (F : modelsZF W.r) (sc : Selector W V C)
    (sol : solution W P H T U V C Y R G) (sol' : solution W P H T U V C Y R' G') :
    ∀ i q y z, graphOn W.r q i → graphValue W.r G q y → graphValue W.r G' q z → y = z := by
  refine setInduction F ?_ ?_
  · repeat' first | refine dGraph _ _ | refine dgraph _ _ _ | refine deq _ _ _
                  | apply D.all | apply D.imp
  intro i ih q y z gq gy gz
  obtain ⟨_,_,pa,u,gu,su⟩ := sol.atNode F ((sol.1.1.1 q).mpr ⟨_,gy⟩) gq
  obtain ⟨_,_,pa',v,gv,sv⟩ := sol'.atNode F ((sol'.1.1.1 q).mpr ⟨_,gz⟩) gq
  obtain rfl := vals sol.1 gy gu
  obtain rfl := vals sol'.1 gz gv
  have ag : agrees W G G' q i := by
    intro j w ji cw t
    obtain ⟨_,_,b,_,gb,_⟩ := pa j w ji cw
    obtain ⟨_,_,c,_,gc,_⟩ := pa' j w ji cw
    exact ⟨fun gt => (ih _ ji w t c cw.1 gt gc).symm ▸ gc,
      fun gt => (ih _ ji w b t cw.1 gb gt) ▸ gb⟩
  obtain ⟨B,e,g⟩ := (carryNode ag pa su).2
  obtain ⟨B',e',g'⟩ := sv
  have eq : B = B' := setExt F fun x => (e x).trans (e' x).symm
  subst B'
  exact vals sc.choose_spec.1 g g'

def occurs (W : World M) (P : Data M) (H : {B // Hierarchy W B})
    (T U V C Y q y : M) :=
  ∃ R G, solution W P H T U V C Y R G ∧ graphValue W.r G q y

/-- Collect all compatible partial solutions by separation on the word space. -/
theorem greatest (dh : Defined W H) (h : assumptions W P A) (sc : Selector W V C)
    (T U : M) (words : ∀ q, W.r q Q ↔ word W.r P.ω Y q) :
    ∃ R G, solution W P H T U V C Y R G ∧
      ∀ q y, occurs W P H T U V C Y q y → graphValue W.r G q y := by
  have F := zf h
  let Rel := occurs W P H T U V C Y
  have dr : Def₂ W.r Rel := by
    intro α i j
    unfold Rel occurs
    repeat' first | refine dSolution (zfc h) dh P T U V C Y _ _ | refine graphD _ _ _ _
                  | apply D.ex | apply D.and
  obtain ⟨R,hr⟩ := cutSet F Q (P := fun q => ∃ y, Rel q y) (D.ex (dr (some ()) none))
  obtain ⟨_,φ,v,e⟩ := D.binary (R := Rel) (dr true false)
  obtain ⟨G,g,eg⟩ := (exactGraph W.r F φ v R (by
    intro q qr
    simp only [e]
    obtain ⟨y,D,B,s,gy⟩ := ((hr q).mp qr).2
    refine ⟨y,⟨D,B,s,gy⟩,?_⟩
    rintro z Deduced
    obtain ⟨E,J,t,gz⟩ := Deduced
    obtain ⟨i,_,_,sq,_⟩ := s.2 q ((s.1.1.1 q).mpr ⟨_,gy⟩)
    exact t.compatible F sc s i q z y sq.1 gz gy)).exists
  have add (q y) (hy : Rel q y) : graphValue W.r G q y := by
    obtain ⟨D,B,s,gy⟩ := hy
    obtain ⟨i,_,hi,sq,_⟩ := s.2 q ((s.1.1.1 q).mpr ⟨_,gy⟩)
    exact (eg _ _).mpr ⟨(hr _).mpr ⟨(words q).mpr ⟨i,hi,sq⟩,y,D,B,s,gy⟩,
      (e q y).mpr ⟨D,B,s,gy⟩⟩
  refine ⟨R,G,⟨g,?_⟩,add⟩
  intro q qr
  obtain ⟨_,D,B,s,gy⟩ := ((hr q).mp qr).2
  obtain ⟨i,y,hi,sq,gb,pa,sel⟩ := s.2 q ((s.1.1.1 q).mpr ⟨_,gy⟩)
  refine ⟨i,y,hi,sq,add _ _ ⟨D,B,s,gb⟩,carryNode ?_ pa sel⟩
  intro j x ji cx z
  obtain ⟨_,_,b,_,val,_⟩ := pa j x ji cx
  exact ⟨fun gz => add _ _ ⟨D,B,s,gz⟩,fun gz =>
    vals g (add _ _ ⟨D,B,s,val⟩) gz ▸ val⟩


/-- Adjoining a single node preserves the decisions at every older node. -/
theorem closedUnderOffers (dh : Defined W H) (h : assumptions W P A) (sc : Selector W V C)
    (words : ∀ q, W.r q Q ↔ word W.r P.ω Y q)
    (sol : solution W P H T U V C Y R G)
    (great : ∀ q y, occurs W P H T U V C Y q y → graphValue W.r G q y)
    (hi : W.r i P.ω) (sq : Omega.finiteSeq W.r Y i q)
    (pa : past W P H G q i) (ex : ∃ y, W.r y V ∧ offer W P H T U G q i y) : W.r q R := by
  by_contra miss
  have F := zf h
  have ds : D W.r (fun f : Unit → M => offer W P H T U G q i (f ())) :=
    (dOffer (zfc h) dh P T U (0 : Fin 4) 1 2 3).sub ![.inr G,.inr q,.inr i,.inl ()]
  obtain ⟨y,sel,_⟩ := selectUnique F sc ds ex
  have dq {α : Type} (b : M) (j : α) : D W.r (fun f => f j = b) :=
    (deq W.r true false).sub (fun a => if a then .inl j else .inr b)
  obtain ⟨B,hB⟩ := cutSet F Q (P := fun v => W.r v R ∨ v = q)
    (dor (dparam () R) (dq q ()))
  let rel (v z : M) := graphValue W.r G v z ∨ v = q ∧ z = y
  have dr : D W.r (fun f : Bool → M => rel (f true) (f false)) :=
    dor (dgraph G true false) ((dq q true).and (dq y false))
  obtain ⟨_,φ,v,e⟩ := D.binary (R := rel) dr
  obtain ⟨J,g,eq⟩ := (exactGraph W.r F φ v B (by
    intro x hx
    simp only [e]
    rcases ((hB x).mp hx).2 with xr|rfl
    · obtain ⟨z,gz⟩ := (sol.1.1.2 x xr).exists
      exact ⟨z,.inl gz,fun w hw => hw.elim (fun gw => vals sol.1 gw gz)
        (fun a => (miss (a.1 ▸ xr)).elim)⟩
    · exact ⟨y,.inr ⟨rfl,rfl⟩,fun w hw => hw.elim
        (fun gw => (miss ((sol.1.1.1 _).mpr ⟨_,gw⟩)).elim) And.right⟩)).exists
  have add {x z} (gx : graphValue W.r G x z) : graphValue W.r J x z := by
    have xr := (sol.1.1.1 x).mpr ⟨_,gx⟩
    obtain ⟨m,_,hm,sx,_⟩ := sol.2 x xr
    exact (eq _ _).mpr ⟨(hB x).mpr ⟨(words x).mpr ⟨m,hm,sx⟩,.inl xr⟩,(e x z).mpr (.inl gx)⟩
  have gy := (eq q y).mpr ⟨(hB q).mpr ⟨(words q).mpr ⟨i,hi,sq⟩,.inr rfl⟩,
    (e q y).mpr (.inr ⟨rfl,rfl⟩)⟩
  have ag {x k} (p : past W P H G x k) : agrees W G J x k := by
    intro j u jk cu z
    obtain ⟨_,_,b,_,gb,_⟩ := p _ _ jk cu
    exact ⟨add,fun gz => vals g (add gb) gz ▸ gb⟩
  apply miss
  refine (sol.1.1.1 _).mpr ⟨y,great q y ⟨B,J,⟨g,?_⟩,gy⟩⟩
  intro x hx
  rcases ((hB x).mp hx).2 with xr|rfl
  · obtain ⟨m,z,hm,sx,gx,p,c⟩ := sol.2 x xr
    exact ⟨m,z,hm,sx,add gx,carryNode (ag p) p c⟩
  exact ⟨i,y,hi,sq,gy,carryNode (ag pa) pa sel⟩

theorem flatUnique (F : modelsZF W.r) (fl : flat W n κ b l r)
    (fl' : flat W n κ b m e) : l = m ∧ r = e := by
  obtain ⟨ln,p,ip,hp⟩ := fl
  obtain ⟨mn,q,iq,hq⟩ := fl'
  obtain rfl := uniquePred F ln mn
  have eq : p = q := vecExt F ip.1.1 ip.1.2.2.1 iq.1.2.2.1
    (fun i hi => ⟨i,ip.2 i hi,iq.2 i hi⟩)
  subst q
  exact ⟨rfl,setExt F fun i => Set.ext_iff.mp (hp.trans hq.symm) i⟩

theorem readAnswer (F : modelsZF W.r) (fl : flat W n κ b l r)
    (a : answers W P H (Internal.pack W n κ b) w) :
    ∃ τ d, w = Internal.pack W n τ d ∧ response W P H l n κ r τ d := by
  obtain ⟨m,σ,c,j,e,τ,d,h,fl',eq,ans⟩ := a
  obtain ⟨rfl,h'⟩ := W.pair_injective h
  obtain ⟨rfl,rfl⟩ := W.pair_injective h'
  obtain ⟨rfl,rfl⟩ := flatUnique F fl fl'
  exact ⟨_,_,eq,ans⟩


theorem inputExists (h : assumptions W P A) (prod : isProduct W.r P.X V Y)
    (sq : Omega.finiteSeq W.r Y i q) (ki : setIncl W.r k i) :
    ∃ s, inputAt W P q k s := by
  have F := zf h
  let rel (j x : M) := ∃ w, graphValue W.r q j (W.pair x w)
  have dr : D W.r (fun f : Bool → M => rel (f true) (f false)) := by
    have d : D W.r (fun f : Fin 3 → M => ∃ w, graphValue W.r (f 0) (f 1) (W.pair (f 2) w)) := by
      apply D.ex
      refine dTermValue _ _ ?_
      apply tpair F <;> refine tvar _
    exact d.sub ![.inr q,.inl true,.inl false]
  obtain ⟨_,φ,v,e⟩ := D.binary (R := rel) dr
  have entry (j) (jk : W.r j k) : ∃ x, W.r x P.X ∧ rel j x := by
    obtain ⟨a,ga⟩ := (sq.1.1.1 j).mp (ki j jk)
    obtain ⟨x,hx,w,_,pair⟩ := (prod _).mp (sq.2 _ _ ga)
    obtain rfl := (pairExists W.r F _ _).unique pair (W.pairs x w)
    exact ⟨x,hx,w,ga⟩
  have uq {j x y} (r : rel j x) (s : rel j y) : x = y := by
    obtain ⟨_,gx⟩ := r
    obtain ⟨_,gy⟩ := s
    exact (W.pair_injective (vals sq.1 gx gy)).1
  obtain ⟨s,gs,eq⟩ := (exactGraph W.r F φ v k (by
    intro j jk
    obtain ⟨x,_,r⟩ := entry _ jk
    exact ⟨x,(e _ _).mpr r,fun y hy => uq ((e _ _).mp hy) r⟩)).exists
  refine ⟨s,⟨gs,?_⟩,?_⟩
  · intro j x gx
    obtain ⟨jk,r⟩ := (eq _ _).mp gx
    obtain ⟨y,hy,ry⟩ := entry _ jk
    exact uq ry ((e _ _).mp r) ▸ hy
  intro j jk
  obtain ⟨x,_,w,gw⟩ := entry _ jk
  exact ⟨x,w,gw,(eq _ _).mpr ⟨jk,(e _ _).mpr ⟨w,gw⟩⟩⟩

theorem getCut (h : assumptions W P A) (hi : W.r i P.ω)
    (sq : Omega.finiteSeq W.r Y i q) (ji : W.r j i) : ∃ v, cut W.r q j v := by
  have F := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r F _ ho
  obtain ⟨v,rv,sv⟩ := (((finiteSequences W.r F _ ho Y).2 i hi).2 q sq).2.1 j
    ((fac.2 _ hi).1 j ji) (fac.1 _ hi j ji) |>.exists
  exact ⟨v,sv.1,fun t ht => ((rv t).mp ht).1⟩

theorem inputCut (F : modelsZF W.r) {u : M} (gq : graphOn W.r q i)
    (cv : cut W.r q j v) (a : inputAt W P v k s) (b : inputAt W P q l u)
    (kl : Internal.Succ W k l) : cut W.r u k s := by
  refine ⟨a.1.1,graphSub F a.1.1 ?_⟩
  intro m mk x gx
  obtain ⟨y,_,gy,sy⟩ := a.2 _ mk
  obtain ⟨z,_,gz,uz⟩ := b.2 _ ((kl m).mpr (.inl mk))
  obtain rfl := (W.pair_injective (vals gq (gvSub cv.2 gy) gz)).1
  rwa [vals a.1.1 gx sy]

theorem pastRequest (F : modelsZF W.r) (sc : Selector W V C)
    (sol : solution W P H T U V C Y R G) (pa : past W P H G q i)
    (ji : W.r j i) (cv : cut W.r q j v) :
    ∃ k s t l n κ b r x τ d, graphValue W.r T j t ∧ Omega.finiteSeq W.r P.ω k t ∧
      inputAt W P v k s ∧ graphValue W.r G v (Internal.pack W n κ b) ∧
      request W P H k s t l n κ b r ∧
      (j ≠ W.num 0 → transition W P H T G v j k s t l n κ b) ∧
      graphValue W.r q j (W.pair x (Internal.pack W n τ d)) ∧ response W P H l n κ r τ d := by
  obtain ⟨x,w,y,gx,gy,ans⟩ := pa _ _ ji cv
  obtain ⟨_,_,_,z,gz,sel⟩ := sol.atNode F ((sol.1.1.1 v).mpr ⟨_,gy⟩) cv.1
  obtain rfl := vals sol.1 gy gz
  obtain ⟨k,s,t,l,n,κ,b,r,gt,st,inp,rfl,rq,_,tr⟩ := (selectedSpec sc sel).2
  obtain ⟨τ,d,rfl,rsp⟩ := readAnswer F rq.2.2.2.1 ans
  exact ⟨k,s,t,l,n,κ,b,r,x,τ,d,gt,st,inp,gy,rq,tr,gx,rsp⟩

theorem laterOffer (dh : Defined W H) (h : assumptions W P A)
    (hv : ∀ x, W.r x V ↔ inV W x P.δ) (sc : Selector W V C)
    (prod : isProduct W.r P.X V Y) (lt : listing W P T)
    (sol : solution W P H T U V C Y R G)
    (hi : W.r i P.ω) (sq : Omega.finiteSeq W.r Y i q) (pa : past W P H G q i)
    (ne : i ≠ W.num 0) : ∃ y, W.r y V ∧ offer W P H T U G q i y := by
  have F := zf h
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  rcases (fac.2 i hi).2.2.1 with void|⟨m,hm,mi⟩
  · exact (ne (setExt F fun z => iff_of_false (void z) (W.zero z))).elim
  have ml := (mi m).mpr (.inr rfl)
  obtain ⟨p,cp⟩ := getCut h hi sq ml
  obtain ⟨_,_,_,_,_,β,_,_,_,_,_,_,_,_,gb,rb,tr,ga,ans⟩ := pastRequest F sc sol pa ml cp
  have bd := priorBoundStep F (ordMember (ordOfTransitiveMembers F fac.1
    (fun x hx => (fac.2 x hx).1)) hm) rb sq.1 sol.1 mi cp gb ga ans tr
  obtain ⟨t,gt⟩ := (lt.1.1.1 i).mp hi
  obtain ⟨k,hk,st,ki,_,par⟩ := lt.2.2.2 i t gt
  obtain ⟨l,u,j,lk,ct,ji,gu⟩ := par ne
  obtain ⟨v,cv⟩ := getCut h hi sq ji
  obtain ⟨l',s',u',n,m',κ,b,r,x,τ,d,gu',su,inp,_,rq,_,gx,rsp⟩ :=
    pastRequest F sc sol pa ji cv
  obtain rfl := vals lt.1 gu gu'
  obtain rfl := graphDomain F ct.1 su.1
  obtain rfl := succEq F lk rq.1
  obtain ⟨s,ins⟩ := inputExists h prod sq
    (ki.elim (fun e => e ▸ fun _ => id) (fun e => (fac.2 i hi).1 k e))
  obtain ⟨N,σ,e,c,req,tr'⟩ := transitionExists dh h bd
    (requestAdmissible F rb).2.2.2 ji gu gx rq rsp ins.1 st (inputCut F sq.1 cv inp ins lk) ct
  exact ⟨_,(hv _).mpr (packSmall h (requestAdmissible F req)),k,s,t,_,_,_,_,c,
    gt,st,ins,rfl,req,fun eq => (ne eq).elim,fun _ => tr'⟩


theorem extendPast (F : modelsZF W.r) (oi : isOrdSet W.r i)
    (sq : Omega.finiteSeq W.r Y i q) (pa : past W P H G q i)
    (gy : graphValue W.r G q y) (ax : W.r x P.X) (vw : W.r w V)
    (ans : answers W P H y w) (prod : isProduct W.r P.X V Y)
    (ij : Internal.Succ W i j) (cq : cut W.r v i q) (gv : graphOn W.r v j)
    (gx : graphValue W.r v i (W.pair x w)) :
    Omega.finiteSeq W.r Y j v ∧ past W P H G v j := by
  constructor
  · refine ⟨gv,?_⟩
    intro m u gu
    rcases (ij m).mp ((gv.1.1 m).mpr ⟨_,gu⟩) with mi|rfl
    · obtain ⟨a,ga⟩ := (sq.1.1.1 m).mp mi
      rw [vals gv gu (gvSub cq.2 ga)]
      exact sq.2 _ _ ga
    rw [vals gv gu gx]
    exact (prod _).mpr ⟨x,ax,w,vw,W.pairs x w⟩
  intro m u mj cu
  rcases (ij m).mp mj with mi|rfl
  · have sub : cut W.r q m u := by
      refine ⟨cu.1,graphSub F cu.1 ?_⟩
      intro a am b gb
      obtain ⟨c,gc⟩ := (sq.1.1.1 a).mp (oi.1 m mi _ am)
      rwa [vals gv (gvSub cu.2 gb) (gvSub cq.2 gc)]
    obtain ⟨x',w',y',value,gu,rr⟩ := pa m u mi sub
    exact ⟨_,_,_,gvSub cq.2 value,gu,rr⟩
  obtain rfl := cutEq F gv cq cu
  exact ⟨_,_,_,gx,gy,ans⟩

theorem extensionLaw (dh : Defined W H) (h : assumptions W P A)
    (hv : ∀ x, W.r x V ↔ inV W x P.δ) (sc : Selector W V C)
    (prod : isProduct W.r P.X V Y) (lt : listing W P T)
    (words : ∀ q, W.r q Q ↔ word W.r P.ω Y q)
    (sol : solution W P H T U V C Y R G)
    (great : ∀ q y, occurs W P H T U V C Y q y → graphValue W.r G q y)
    (qr : W.r q R) (gq : graphOn W.r q i)
    (gy : graphValue W.r G q (Internal.pack W n κ b)) (fl : flat W n κ b l r)
    (ij : Internal.Succ W i j) (cq : cut W.r v i q) (gv : graphOn W.r v j)
    (gx : graphValue W.r v i (W.pair x w)) :
    W.r v R ↔ W.r x P.X ∧ ∃ τ d, w = Internal.pack W n τ d ∧ response W P H l n κ r τ d := by
  have F := zf h
  have ii := (ij i).mpr (.inr rfl)
  constructor
  · intro vr
    obtain ⟨_,sv,pv,_⟩ := sol.atNode F vr gv
    obtain ⟨a,ha,c,_,eq⟩ := (prod _).mp (sv.2 _ _ gx)
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r F x w a c _ _ (W.pairs x w) eq).mp rfl
    obtain ⟨x',w',y',gx',gy',ans⟩ := pv i q ii cq
    obtain ⟨rfl,rfl⟩ := W.pair_injective (vals gv gx gx')
    obtain rfl := vals sol.1 gy gy'
    exact ⟨ha,readAnswer F fl ans⟩
  rintro ⟨ax,τ,d,rfl,ans⟩
  obtain ⟨hi,sq,pa,_⟩ := sol.atNode F qr gq
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  have oi := ordMember (ordOfTransitiveMembers F fac.1 (fun a ha => (fac.2 a ha).1)) hi
  obtain ⟨sv,pv⟩ := extendPast F oi sq pa gy ax ((hv _).mpr (packSmall h ans.1))
    ⟨_,_,_,_,_,_,_,rfl,fl,rfl,ans⟩ prod ij cq gv gx
  have hj := succNat h hi ij
  exact closedUnderOffers dh h sc words sol great hj sv pv
    (laterOffer dh h hv sc prod lt sol hj sv pv (fun e => W.zero _ (e ▸ ii)))

theorem solutionTree (F : modelsZF W.r) (prod : isProduct W.r P.X V Y)
    (sol : solution W P H T U V C Y R G) : tree W.r P.ω P.X V R := by
  constructor
  · intro q qr
    obtain ⟨i,_,hi,sq,_⟩ := sol.2 q qr
    refine ⟨i,hi,sq.1,?_⟩
    intro j c gc
    obtain ⟨x,hx,y,hy,p⟩ := (prod c).mp (sq.2 j c gc)
    exact ⟨x,y,hx,hy,p⟩
  intro q qr i gq j ji v cv
  obtain ⟨_,_,pa,_⟩ := sol.atNode F qr gq
  obtain ⟨_,_,y,_,gy,_⟩ := pa j v ji cv
  exact (sol.1.1.1 v).mpr ⟨y,gy⟩

theorem assemble (dh : Defined W H) (h : assumptions W P A)
    (lt : listing W P T) (init : start W P H L L₁ κ b)
    (rq : request W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b r)
    (test : ∀ k s t l n κ b r, request W P H k s t l n κ b r → sectionTest W P H k s t l n κ b) :
    ∃ R G, construction W P H T L L₁ R G := by
  have F := zf h
  obtain ⟨V,Y,Q,_,hv,prod,words,_⟩ := historySpaces h
  obtain ⟨C,sc⟩ := selectorExists h V
  let u := Internal.pack W (W.num 2) κ b
  obtain ⟨R,G,sol,great⟩ := greatest dh h sc T u words
  have root : W.r (W.num 0) R := by
    refine closedUnderOffers dh h sc words sol great (zeroNat h) (emptySeq Y)
      (fun j _ hj => (W.zero j hj).elim) ⟨u,(hv _).mpr (packSmall h (requestAdmissible F rq)),?_⟩
    exact ⟨_,_,_,_,_,_,_,r,lt.2.1,emptySeq _,⟨emptySeq _,fun j hj => (W.zero j hj).elim⟩,
      rfl,rq,fun _ => rfl,fun ne => (ne rfl).elim⟩
  refine ⟨R,G,V,hv,solutionTree F prod sol,root,sol.1,?_⟩
  intro q i qr gq
  obtain ⟨_,_,_,y,gy,sy⟩ := sol.atNode F qr gq
  obtain ⟨k,s,t,l,n,ρ,c,p,gt,st,inp,rfl,req,base,tr⟩ := (selectedSpec sc sy).2
  refine ⟨k,s,t,l,n,ρ,c,p,gt,st,inp.1,inp.2,gy,req,test _ _ _ _ _ _ _ _ req,?_,tr,
    fun _ _ => responseDrop dh h req,fun _ _ _ _ => extensionLaw dh h hv sc prod lt words
      sol great qr gq gy req.2.2.2.1⟩
  intro eq
  obtain ⟨rfl,ep⟩ := W.pair_injective (base eq)
  obtain ⟨_,rfl⟩ := W.pair_injective ep
  exact init

end PC2D1.FND06.ResponseTree

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.ResponseTree
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 D01_09c5 Homogeneity TypeArchive
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {H : {B // Hierarchy W B}} {A k s t l n κ b r τ d L L₁ : M}
  {T V C Y U Q R G R' G' q i y j v x w m σ e z : M}
set_option maxHeartbeats 1200000

namespace Test

/- The section assertion quantifies one node in slot zero. Its two finite
parts require every labelled entry to occur and forbid extra entries. We
construct their codes simultaneously in two realizations, so the induction
over the internal length uses only fixed satisfaction relations. -/

structure Env (W : World M) where
  n : M
  κ : M
  δ : M
  x : M
  η : M
  st : Stage M
  ord : IsOrdinal W.r η

variable {E : Env W} {a c f u : M} {B D : Prop}

def valid (E : Env W) (s t a x : M) : Prop :=
  Internal.term W false (Internal.free W E.n E.κ none none) s a a ∧
  Internal.term W true (Internal.value W E.n E.κ E.δ E.x) t a x ∧ inV W x E.η

def showsAt (E : Env W) (s t c : M) (B : Prop) : Prop :=
  Ren W (Internal.free W E.n E.κ none none) s c c ∧
  ∃ i, Eval W (Internal.value W E.n E.κ E.δ E.x) E.st E.η t c i ∧ (i = W.num 1 ↔ B)

def up (W : World M) (x : M) := W.pair (W.num 1) x
def push (W : World M) (x : M) := W.pair (W.num 0) x
def atom (W : World M) (i : ℕ) (x y : M) := W.pair (W.num i) (W.pair x y)
def impl (W : World M) := atom W 6
def neg (W : World M) (a : M) := impl W a (W.num 0)
def conj (W : World M) (a b : M) := neg W (impl W a (neg W b))
def disj (W : World M) (a b : M) := impl W (neg W a) b
def univ (W : World M) (a : M) := W.pair (W.num 7) a
def someV (W : World M) (a : M) := neg W (univ W (neg W a))

omit [Nonempty M] in
theorem valid.head (s t : M) (hx : inV W x E.η) :
    valid E (push W s) (W.pair x t) (W.num 0) x :=
  ⟨deriveAtom fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩,
   deriveAtom fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩,hx⟩

theorem valid.lift (p : valid E s t a x) (F : modelsZF W.r) (y : M) :
    valid E (push W s) (W.pair y t) (up W a) x :=
  ⟨termPush F _ p.1,termPush F _ p.2.1,p.2.2⟩

omit [Nonempty M] in
theorem showsAt.congr (h : showsAt E s t a B) (e : B ↔ D) : showsAt E s t a D := by
  obtain ⟨r,i,g,q⟩ := h
  exact ⟨r,i,g,q.trans e⟩

theorem true_iff (F : modelsZF W.r) (h : showsAt E s t a B) :
    Eval W (Internal.value W E.n E.κ E.δ E.x) E.st E.η t a (W.num 1) ↔ B := by
  obtain ⟨_,i,g,q⟩ := h
  exact ⟨fun v => q.mp (evalUnique F (dValue F _ _ _ _) (valueUnique F _ _ _ _) a t _ _ g v),
    fun b => q.mpr b ▸ g⟩

omit [Nonempty M] in
theorem signed (W : World M) (B : Prop) : ∃ i, Sign W i B ∧ (i = W.num 1 ↔ B) := by
  by_cases b : B
  · exact ⟨_,.inl ⟨rfl,b⟩,iff_of_true rfl b⟩
  exact ⟨_,.inr ⟨rfl,b⟩,iff_of_false (fun e => by cases W.num_injective e) b⟩

omit [Nonempty M] in
theorem falsity (E : Env W) (s t : M) : showsAt E s t (W.num 0) False := by
  refine ⟨deriveAtom fun _ => .inl (.inl ⟨rfl,rfl⟩),W.num 0,?_,?_⟩
  · refine deriveAtom fun _ => .inl ⟨_,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,?_⟩⟩
    simp [Internal.holds,zero_ne_pair]
  simp [numEq]

omit [Nonempty M] in
theorem atomic {i : ℕ} (tag : i = 1 ∨ i = 2) (p : valid E s t a x) (q : valid E s t b y)
    (eq : Internal.holds W E.st (atom W i x y) ↔ B) :
    showsAt E s t (atom W i a b) B := by
  have tg : W.num i = W.num 1 ∨ W.num i = W.num 2 ∨ W.num i = W.num 3 :=
    tag.elim (fun e => .inl (congrArg _ e)) (fun e => .inr (.inl (congrArg _ e)))
  obtain ⟨j,hj,g⟩ := signed W (Internal.holds W E.st (atom W i x y))
  exact ⟨deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,tg,rfl,p.1,q.1,rfl⟩)),j,
    deriveAtom fun _ => .inl ⟨_,.inr (.inl ⟨_,_,_,_,_,tg,rfl,p.2.1,q.2.1,rfl⟩),hj⟩,g.trans eq⟩

omit [Nonempty M] in
theorem eqTest (p : valid E s t a x) (q : valid E s t b y) :
    showsAt E s t (atom W 1 a b) (x = y) :=
  atomic (.inl rfl) p q (by simp [Internal.holds,atom,pairEq,numEq])

omit [Nonempty M] in
theorem memTest (p : valid E s t a x) (q : valid E s t b y) :
    showsAt E s t (atom W 2 a b) (W.r x y) :=
  atomic (.inr rfl) p q (by simp [Internal.holds,atom,pairEq,numEq])

section
variable (F : modelsZF W.r)
include F

theorem impTest (p : showsAt E s t a B) (q : showsAt E s t b D) :
    showsAt E s t (impl W a b) (B → D) := by
  obtain ⟨r,i,gi,ei⟩ := p
  obtain ⟨u,j,gj,ej⟩ := q
  obtain ⟨z,hz,e⟩ := signed W (i = W.num 1 → j = W.num 1)
  refine ⟨(renEq F).mpr (.inr (.inl ⟨_,_,_,_,rfl,rfl,r,u⟩)),z,?_,e.trans (imp_congr ei ej)⟩
  exact (evalEq F (dValue F _ _ _ _) (valueUnique F _ _ _ _) E.ord).mpr
    (stepAtImp.mpr ⟨i,j,gi,gj,hz⟩)

theorem negTest (p : showsAt E s t a B) : showsAt E s t (neg W a) (¬B) :=
  impTest F p (falsity _ _ _)

theorem andTest (p : showsAt E s t a B) (q : showsAt E s t b D) :
    showsAt E s t (conj W a b) (B ∧ D) :=
  (negTest F (impTest F p (negTest F q))).congr (by tauto)

theorem orTest (p : showsAt E s t a B) (q : showsAt E s t b D) :
    showsAt E s t (disj W a b) (B ∨ D) :=
  (impTest F (negTest F p) q).congr (by tauto)

theorem allTest {P : M → Prop} (p : ∀ y, inV W y E.η →
    showsAt E (push W s) (W.pair y t) a (P y)) (v : ∃ y, inV W y E.η) :
    showsAt E s t (univ W a) (∀ y, inV W y E.η → P y) := by
  obtain ⟨y,hy⟩ := v
  obtain ⟨z,hz,e⟩ := signed W (∀ y, inV W y E.η →
    Eval W (Internal.value W E.n E.κ E.δ E.x) E.st E.η (W.pair y t) a (W.num 1))
  refine ⟨(renEq F).mpr (.inr (.inr ⟨_,_,rfl,rfl,(p y hy).1⟩)),z,?_,e.trans ?_⟩
  · apply (evalEq F (dValue F _ _ _ _) (valueUnique F _ _ _ _) E.ord).mpr
    refine stepAtAll.mpr ⟨?_,hz⟩
    intro u hu
    obtain ⟨i,g,_⟩ := (p u hu).2
    exact ⟨i,g⟩
  exact forall_congr' fun u => forall_congr' fun hu => true_iff F (p u hu)

theorem exTest {P : M → Prop} (p : ∀ y, inV W y E.η →
    showsAt E (push W s) (W.pair y t) a (P y)) (v : ∃ y, inV W y E.η) :
    showsAt E s t (someV W a) (∃ y, inV W y E.η ∧ P y) :=
  (negTest F (allTest F (P := fun y => ¬P y) (fun y hy => negTest F (p y hy)) v)).congr
    (by simp)
end


def two (W : World M) (a b c : M) :=
  conj W (atom W 2 a c) (conj W (atom W 2 b c) (univ W
    (impl W (atom W 2 (W.num 0) (up W c))
      (disj W (atom W 1 (W.num 0) (up W a)) (atom W 1 (W.num 0) (up W b))))))

def pairF (W : World M) (a b c : M) :=
  someV W (conj W (two W (up W a) (up W a) (W.num 0))
    (someV W (conj W (two W (up W (up W a)) (up W (up W b)) (W.num 0))
      (two W (up W (W.num 0)) (W.num 0) (up W (up W c))))))

section
variable (F : modelsZF W.r)
include F

theorem twoTest (p : valid E s t a x) (q : valid E s t b y) (r : valid E s t c z) :
    showsAt E s t (two W a b c) (twoSet W.r x y z) := by
  have h := allTest F (s := s) (t := t) (E := E) (P := fun u => W.r u z → u = x ∨ u = y)
    (fun u hu => impTest F (memTest (valid.head _ _ hu) (r.lift F u))
      (orTest F (eqTest (valid.head _ _ hu) (p.lift F u))
        (eqTest (valid.head _ _ hu) (q.lift F u)))) ⟨z,r.2.2⟩
  apply (andTest F (memTest p r) (andTest F (memTest q r) h)).congr
  constructor
  · rintro ⟨xz,yz,cond⟩ u
    exact ⟨fun uz => cond u (down F r.2.2 uz) uz,fun e =>
      e.elim (fun eq => eq.symm ▸ xz) (fun eq => eq.symm ▸ yz)⟩
  · intro g
    exact ⟨(g x).mpr (.inl rfl),(g y).mpr (.inr rfl),fun u _ => (g u).mp⟩

theorem pairTest (p : valid E s t a x) (q : valid E s t b y) (r : valid E s t c z) :
    showsAt E s t (pairF W a b c) (z = W.pair x y) := by
  let R (u v : M) := twoSet W.r x y v ∧ twoSet W.r u v z
  have h := exTest F (E := E) (s := s) (t := t) (P := fun u =>
    twoSet W.r x x u ∧ ∃ v, inV W v E.η ∧ R u v)
    (fun u hu => andTest F (twoTest F (p.lift F u) (p.lift F u) (valid.head _ _ hu))
      (exTest F (P := R u) (fun v hv => andTest F
        (twoTest F ((p.lift F u).lift F v) ((q.lift F u).lift F v) (valid.head _ _ hv))
        (twoTest F ((valid.head (E := E) s t hu).lift F v) (valid.head _ _ hv)
          ((r.lift F u).lift F v))) ⟨z,r.2.2⟩)) ⟨z,r.2.2⟩
  apply h.congr
  constructor
  · rintro ⟨u,_,hu,v,_,hv,hz⟩
    exact (pairExists W.r F _ _).unique ⟨u,hu,v,hv,hz⟩ (W.pairs _ _)
  · rintro rfl
    obtain ⟨u,hu,v,hv,hz⟩ := W.pairs x y
    exact ⟨u,down F r.2.2 ((hz _).mpr (.inl rfl)),hu,
      v,down F r.2.2 ((hz _).mpr (.inr rfl)),hv,hz⟩
end

def link (W : World M) (i key entry z : M) :=
  someV W (conj W (pairF W (up W i) (W.num 0) (up W entry))
    (someV W (conj W (pairF W (up W (up W key)) (up W (W.num 0)) (W.num 0))
      (pairF W (up W (up W i)) (W.num 0) (up W (up W z))))))

def connects (W : World M) (i key entry z : M) :=
  ∃ a, entry = W.pair i a ∧ z = W.pair i (W.pair key a)

theorem rightIn (F : modelsZF W.r) {η : M} (p : inV W (W.pair x y) η) : inV W y η := by
  obtain ⟨_,_,t,ht,hp⟩ := W.pairs x y
  exact down F (down F p ((hp t).mpr (.inr rfl))) ((ht y).mpr (.inr rfl))

theorem linkTest (F : modelsZF W.r) (pi : valid E s t a i) (pk : valid E s t b x)
    (pe : valid E s t c y) (pz : valid E s t f z) :
    showsAt E s t (link W a b c f) (connects W i x y z) := by
  let R (d v : M) := v = W.pair x d ∧ z = W.pair i v
  have h := exTest F (E := E) (s := s) (t := t) (P := fun d =>
    y = W.pair i d ∧ ∃ v, inV W v E.η ∧ R d v)
    (fun d hd => andTest F (pairTest F (pi.lift F d) (valid.head _ _ hd) (pe.lift F d))
      (exTest F (P := R d) (fun v hv => andTest F
        (pairTest F ((pk.lift F d).lift F v) ((valid.head (E := E) s t hd).lift F v)
          (valid.head _ _ hv))
        (pairTest F ((pi.lift F d).lift F v) (valid.head _ _ hv)
          ((pz.lift F d).lift F v))) ⟨z,pz.2.2⟩)) ⟨z,pz.2.2⟩
  apply h.congr
  constructor
  · rintro ⟨d,_,e,v,_,rfl,g⟩
    exact ⟨d,e,g⟩
  · rintro ⟨d,rfl,rfl⟩
    exact ⟨d,rightIn F pe.2.2,rfl,_,rightIn F pz.2.2,rfl,rfl⟩

def clause (E : Env W) (q i z : M) :=
  ∃ j key entry, Internal.Succ W i j ∧ graphValue W.r q i key ∧
    Internal.Get W E.x j entry ∧ connects W i key entry z

def covered (E : Env W) (q m p : M) :=
  ∀ i, W.r i m → ∃ z, W.r z p ∧ clause E q i z

def listed (E : Env W) (q m z : M) := ∃ i, W.r i m ∧ clause E q i z

def reads (E : Env W) (q m c d : M) :=
  ∀ p, inV W p E.η →
    showsAt E (push W (W.num 0)) (W.pair p (W.num 0)) c (covered E q m p) ∧
    ∀ z, inV W z E.η → showsAt E (push W (push W (W.num 0)))
      (W.pair z (W.pair p (W.num 0))) d (listed E q m z)

section
variable (F : modelsZF W.r) {α : Type}
include F

theorem dClause (E : Env W) (q : M) (i z : α) :
    Reflection.D W.r (fun s => clause E q (s i) (s z)) := by
  have get {β : Type} (a b : β) : Reflection.D W.r (fun s => Internal.Get W E.x (s a) (s b)) :=
    (dGet F (0 : Fin 3) 1 2).sub ![.inr E.x,.inl a,.inl b]
  unfold clause connects
  repeat' first | refine get _ _ | refine dgraph _ _ _ | refine dSucc _ _
                | apply D.ex | apply D.and | refine teq _ ?_ | refine tvar _ | apply tpair F

theorem dShows (E : Env W) (s : M) (c : α) {f : (α → M) → M} {R : (α → M) → Prop}
    (df : DefTerm W f) (dr : Reflection.D W.r R) :
    Reflection.D W.r (fun v => showsAt E s (f v) (v c) (R v)) := by
  have legal : Reflection.D W.r (fun v : α → M =>
      Ren W (Internal.free W E.n E.κ none none) s (v c) (v c)) :=
    (dRen F (dFree F E.n E.κ none none) true false false).sub
      (fun i => if i then .inr s else .inl c)
  have ev : Reflection.D W.r (fun v : α → M => ∃ i, Eval W
      (Internal.value W E.n E.κ E.δ E.x) E.st E.η (f v) (v c) i ∧ (i = W.num 1 ↔ R v)) := by
    apply D.ex
    apply D.and
    · have e : Reflection.D W.r (fun v : Option α → M => ∃ t, t = f (v ∘ some) ∧ Eval W
          (Internal.value W E.n E.κ E.δ E.x) E.st E.η t (v (some c)) (v none)) := by
        apply D.ex
        exact (df (some ∘ some) none).and
          (dEval F (dValue F _ _ _ _) E.st E.η none (some (some c)) (some none))
      exact e.cong fun v => by simp
    exact diff (teq none (tconst _)) (dr.sub (fun i => .inl (some i)))
  exact legal.and ev

theorem dReads (E : Env W) (q : M) (m c d : α) :
    Reflection.D W.r (fun v => reads E q (v m) (v c) (v d)) := by
  unfold reads covered listed
  repeat' first | refine dShows F E _ _ ?_ ?_ | refine dClause F E q _ _
                | refine dFixedV F _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp
                | apply D.ex | apply D.and | refine tvar _ | refine tconst _ | apply tpair F
end

def param (W : World M) (x : M) := W.pair (W.num 3) x

def usable (E : Env W) (i key j : M) :=
  valid E (W.num 0) (W.num 0) (param W i) i ∧
  valid E (W.num 0) (W.num 0) (param W key) key ∧
  ∃ y, valid E (W.num 0) (W.num 0) (push W j) y ∧ Internal.Get W E.x j y

def digit (W : World M) (i key j : M) :=
  link W (up W (up W (param W i))) (up W (up W (param W key)))
    (up W (up W (push W j))) (W.num 0)

def meets (W : World M) (d : M) :=
  someV W (conj W (atom W 2 (W.num 0) (up W (W.num 0))) d)

section
variable (F : modelsZF W.r)
include F

theorem digitTest {key p : M} (gq : graphOn W.r q k)
    (ij : Internal.Succ W i j) (g : graphValue W.r q i key)
    (u : usable E i key j) (hz : inV W z E.η) :
    showsAt E (push W (push W (W.num 0))) (W.pair z (W.pair p (W.num 0)))
      (digit W i key j) (clause E q i z) := by
  obtain ⟨vi,vk,y,vy,gy⟩ := u
  apply (linkTest F ((vi.lift F p).lift F z) ((vk.lift F p).lift F z)
    ((vy.lift F p).lift F z) (valid.head _ _ hz)).congr
  constructor
  · exact fun c => ⟨j,key,y,ij,g,gy,c⟩
  rintro ⟨j',k',y',ij',g',gy',c⟩
  obtain rfl := succEq F ij ij'
  obtain rfl := vals gq g g'
  obtain rfl := getUnique F gy gy'
  exact c

theorem stepReads {key : M} (gq : graphOn W.r q k)
    (ij : Internal.Succ W i j) (g : graphValue W.r q i key)
    (u : usable E i key j) (prev : reads E q i c d) :
    reads E q j (conj W c (meets W (digit W i key j))) (disj W d (digit W i key j)) := by
  intro p hp
  obtain ⟨hc,hd⟩ := prev p hp
  have ep := valid.head (E := E) (W.num 0) (W.num 0) hp
  constructor
  · have ex := exTest F (E := E) (s := push W (W.num 0)) (t := W.pair p (W.num 0))
      (P := fun z => W.r z p ∧ clause E q i z) (fun z hz =>
        andTest F (memTest (valid.head _ _ hz) (ep.lift F z)) (digitTest F gq ij g u hz)) ⟨p,hp⟩
    apply (andTest F hc ex).congr
    constructor
    · rintro ⟨old,z,_,zp,cl⟩ a aj
      rcases (ij a).mp aj with ai|rfl
      · exact old a ai
      exact ⟨_,zp,cl⟩
    · intro all
      obtain ⟨z,zp,cl⟩ := all i ((ij i).mpr (.inr rfl))
      exact ⟨fun a ai => all a ((ij a).mpr (.inl ai)),z,down F hp zp,zp,cl⟩
  intro z hz
  apply (orTest F (hd z hz) (digitTest F gq ij g u hz)).congr
  constructor
  · rintro (⟨a,ai,cl⟩|cl)
    · exact ⟨a,(ij a).mpr (.inl ai),cl⟩
    exact ⟨i,(ij i).mpr (.inr rfl),cl⟩
  rintro ⟨a,aj,cl⟩
  rcases (ij a).mp aj with ai|rfl
  · exact .inl ⟨a,ai,cl⟩
  exact .inr cl

theorem zeroReads (E : Env W) (q : M) :
    reads E q (W.num 0) (neg W (W.num 0)) (W.num 0) := by
  intro p hp
  refine ⟨(negTest F (falsity _ _ _)).congr ?_,fun z hz => (falsity _ _ _).congr ?_⟩
  · exact iff_of_true id (fun i hi => (W.zero i hi).elim)
  exact iff_of_false id (fun ⟨i,hi,_⟩ => W.zero i hi)

/-- The same pair of formula codes works for both assignments. -/
theorem buildTests {E' : Env W} (gq : graphOn W.r q k) (hk : Internal.NatCode W k)
    (ok : ∀ i, W.r i k → ∃ j key, Internal.Succ W i j ∧ graphValue W.r q i key ∧
      usable E i key j ∧ usable E' i key j) :
    ∃ c d, reads E q k c d ∧ reads E' q k c d := by
  obtain ⟨o,ho,ko⟩ := natFacts F hk
  have fac := omegaOrder W.r F _ ho
  suffices ∀ m, W.r m o → (W.r m k ∨ m = k) → ∃ c d, reads E q m c d ∧ reads E' q m c d from
    this k ko (.inr rfl)
  refine setInduction F ?_ ?_
  · have eq {α : Type} (i : α) : Reflection.D W.r (fun s => s i = k) :=
      (deq W.r true false).sub (fun j => if j then .inl i else .inr k)
    repeat' first | refine dReads F _ _ _ _ _ | refine dparam _ _ | refine eq _
                  | apply D.imp | apply dor | apply D.ex | apply D.and
  intro m ih hm mk
  rcases (fac.2 m hm).2.2.1 with v|⟨i,hi,im⟩
  · have ez : m = W.num 0 := setExt F fun j => iff_of_false (v j) (W.zero j)
    subst m
    exact ⟨_,_,zeroReads F E q,zeroReads F E' q⟩
  have lt := (im i).mpr (.inr rfl)
  have ik : W.r i k := mk.elim (fun t => (fac.2 k ko).1 _ t _ lt) (fun e => e ▸ lt)
  obtain ⟨c,d,hc,hd⟩ := ih i lt hi (.inl ik)
  obtain ⟨j,key,ij,g,u,u'⟩ := ok i ik
  obtain rfl := succEq F im ij
  exact ⟨_,_,stepReads F gq im g u hc,stepReads F gq im g u' hd⟩
end


def assertion (W : World M) (c d : M) :=
  someV W (conj W (atom W 2 (W.num 0) (up W (push W (W.num 0))))
    (conj W c (univ W (impl W (atom W 2 (W.num 0) (up W (W.num 0))) d))))

def asserts (E : Env W) (q k S : M) :=
  ∃ p, W.r p S ∧ covered E q k p ∧ ∀ z, W.r z p → listed E q k z

theorem assertionTest (F : modelsZF W.r) {S : M} (a : reads E q k c d)
    (v : valid E (W.num 0) (W.num 0) (push W (W.num 0)) S) :
    showsAt E (W.num 0) (W.num 0) (assertion W c d) (asserts E q k S) := by
  let R (p : M) := W.r p S ∧ covered E q k p ∧ ∀ z, inV W z E.η → W.r z p → listed E q k z
  have h (p) (hp : inV W p E.η) : showsAt E (push W (W.num 0)) (W.pair p (W.num 0))
      (conj W (atom W 2 (W.num 0) (up W (push W (W.num 0))))
        (conj W c (univ W (impl W (atom W 2 (W.num 0) (up W (W.num 0))) d)))) (R p) := by
    have ep := valid.head (E := E) (W.num 0) (W.num 0) hp
    exact andTest F (memTest ep (v.lift F p)) (andTest F (a p hp).1
      (allTest F (P := fun z => W.r z p → listed E q k z)
        (fun z hz => impTest F (memTest (valid.head _ _ hz) (ep.lift F z))
          ((a p hp).2 z hz)) ⟨p,hp⟩))
  apply (exTest F h ⟨S,v.2.2⟩).congr
  constructor
  · rintro ⟨p,hp,m,cv,r⟩
    exact ⟨p,m,cv,fun z hz => r z (down F hp hz) hz⟩
  rintro ⟨p,m,cv,r⟩
  exact ⟨p,down F v.2.2 m,m,cv,fun z _ => r z⟩

def envOf {η : M} (h : Internal.Realizes W H.val η P.δ n x κ b) : Env W :=
  ⟨n,κ,P.δ,x,η,H.val η,h.2.2.1.1⟩

theorem validParam {η : M} (F : modelsZF W.r) (h : Internal.Realizes W H.val η P.δ n x κ b)
    (v : inV W y κ) : valid (envOf h) (W.num 0) (W.num 0) (param W y) y :=
  ⟨baseTerm (.inr (.inr (.inr ⟨_,v,rfl,rfl⟩))),
    baseTerm (.inr (.inr (.inr ⟨v,rfl⟩))),inVMono F h.2.2.1.1 h.2.1 v⟩

theorem validSlot {η : M} (F : modelsZF W.r) (h : Internal.Realizes W H.val η P.δ n x κ b)
    (hi : W.r i n) (g : Internal.Get W x i y) :
    valid (envOf h) (W.num 0) (W.num 0) (push W i) y := by
  obtain ⟨u,gu,hu⟩ := h.2.2.2.1.2.2 i hi
  obtain rfl := getUnique F g gu
  exact ⟨baseTerm (.inl ⟨_,hi,rfl,_,rfl,rfl⟩),baseTerm (.inl ⟨_,hi,rfl,g⟩),hu⟩

theorem keyBound (h : assumptions W P A) (ad : admissible W P n κ b)
    (sq : sync W P k s t q) (ik : W.r i k) (g : graphValue W.r q i y) :
    inV W y κ := by
  have F := zf h
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨u,ut,xu,_⟩ := bd.2.2.2.2.2.2
  have xk := inVMono F ad.1.2.1.1 ad.2.2.1 (inVMono F bd.2.2.1 ut xu)
  obtain ⟨K,c⟩ := closedLevel F ad.1.2.1
  obtain ⟨a,b,ga,gb,gp⟩ := sq.2.2.2 _ ik
  obtain rfl := vals sq.2.2.1.1 g gp
  exact (c.level _).mpr (c.pair ((c.level _).mp (down F xk (sq.1.2 _ _ ga)))
    (c.nat (natural h (sq.2.1.2 _ _ gb))))

theorem indexNext (h : assumptions W P A) (hk : W.r k P.ω)
    (kl : Internal.Succ W k l) (hi : W.r i k) (ij : Internal.Succ W i j) : W.r j l := by
  have fac := omegaOrder W.r (zf h) _ (D01_09e1.omega h)
  obtain ⟨j',_,ij',gap⟩ := (fac.2 i (fac.1 k hk i hi)).2.2.2.2
  obtain rfl := succEq (zf h) ij ij'
  exact (kl j).mpr (((gap k hk).mp hi).symm)

theorem makeUsable {η : M} (h : assumptions W P A)
    (real : Internal.Realizes W H.val η P.δ n x κ b)
    (vi : inV W i κ) (vy : inV W y κ) (jn : W.r j n) :
    usable (envOf real) i y j := by
  have F := zf h
  obtain ⟨z,gz,_⟩ := real.2.2.2.1.2.2 j jn
  exact ⟨validParam F real vi,validParam F real vy,z,validSlot F real jn gz,gz⟩

theorem transfer {η ν S S' : M} (h : assumptions W P A) (hk : W.r k P.ω)
    (kl : Internal.Succ W k l) (ln : Internal.Succ W l n)
    (ad : admissible W P n κ b) (sq : sync W P k s t q)
    (rx : Internal.Realizes W H.val η P.δ n x κ b)
    (ry : Internal.Realizes W H.val ν P.δ n y κ b)
    (gs : Internal.Get W x (W.num 0) S) (gs' : Internal.Get W y (W.num 0) S')
    (a : asserts (envOf rx) q k S) : asserts (envOf ry) q k S' := by
  have F := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r F _ ho
  have zn : W.r (W.num 0) n := by
    have hl := succNat h hk kl
    have zx := zeroNat h
    rcases (fac.2 l hl).2.2.2.1 _ zx with e|e|e
    · exact (ln _).mpr (.inl e)
    · exact (ln _).mpr (.inr e)
    · exact (W.zero _ e).elim
  obtain ⟨c,d,rd,rd'⟩ := buildTests (E := envOf rx) (E' := envOf ry) F
    sq.2.2.1.1 (natural h hk) (by
      intro i hi
      have io := fac.1 k hk i hi
      obtain ⟨j,_,ij⟩ := ho.1.2 i io
      have jn := (ln j).mpr (.inl (indexNext h hk kl hi ij))
      obtain ⟨key,g⟩ := (sq.2.2.1.1.1.1 i).mp hi
      obtain ⟨K,cK⟩ := closedLevel F ad.1.2.1
      have vi := (cK.level i).mpr (cK.nat (natural h io))
      have vk := keyBound h ad sq hi g
      exact ⟨j,key,ij,g,makeUsable h rx vi vk jn,makeUsable h ry vi vk jn⟩)
  have tx := assertionTest F rd (validSlot F rx zn gs)
  have ty := assertionTest F rd' (validSlot F ry zn gs')
  have mem : W.r (assertion W c d) b := rx.mem_iff.mpr ⟨tx.1,(true_iff F tx).mpr a⟩
  exact (true_iff F ty).mp (ry.mem_iff.mp mem).2


theorem encode {S : M} (F : modelsZF W.r) (_gq : graphOn W.r q k) (gf : graphOn W.r f k)
    (nd : node W.r S k q f)
    (slots : ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ W.r j l ∧
      graphValue W.r f i a ∧ Internal.Get W E.x j (W.pair i a)) :
    asserts E q k S := by
  obtain ⟨p,ps,gp,hp⟩ := nd
  have entry (i) (hi : W.r i k) : ∃ v, graphValue W.r p i v ∧ clause E q i (W.pair i v) := by
    obtain ⟨j,a,ij,_,ga,slot⟩ := slots i hi
    obtain ⟨key,b,c,gkey,gb,gc,pair⟩ := hp i hi
    obtain rfl := vals gf ga gb
    obtain rfl := (pairExists W.r F _ _).unique pair (W.pairs key a)
    exact ⟨_,gc,j,key,_,ij,gkey,slot,a,rfl,rfl⟩
  refine ⟨p,ps,?_,?_⟩
  · intro i hi
    obtain ⟨v,⟨u,hu,pu⟩,cl⟩ := entry i hi
    obtain rfl := (pairExists W.r F _ _).unique pu (W.pairs i v)
    exact ⟨_,hu,cl⟩
  intro z hz
  obtain ⟨i,hi,v,pz⟩ := gp.2 _ hz
  obtain ⟨w,gw,cl⟩ := entry i hi
  obtain rfl := vals gp (show graphValue W.r p i v from ⟨z,hz,pz⟩) gw
  obtain rfl := (pairExists W.r F _ _).unique pz (W.pairs i v)
  exact ⟨_,hi,cl⟩

def field (E : Env W) (i a : M) :=
  ∃ j, Internal.Succ W i j ∧ Internal.Get W E.x j (W.pair i a)

theorem fieldUnique (F : modelsZF W.r) (p : field E i a) (q : field E i b) : a = b := by
  obtain ⟨j,ij,gj⟩ := p
  obtain ⟨m,im,gm⟩ := q
  obtain rfl := succEq F ij im
  exact (W.pair_injective (getUnique F gj gm)).2

theorem giveGraph (F : modelsZF W.r) (E : Env W) {p : M} (cv : covered E q k p) :
    ∃ f, graphOn W.r f k ∧ ∀ i a, graphValue W.r f i a ↔ W.r i k ∧ field E i a := by
  have df : Reflection.D W.r (fun s : Bool → M => field E (s true) (s false)) := by
    have d : Reflection.D W.r (fun s : Fin 3 → M => ∃ j, Internal.Succ W (s 1) j ∧
        ∃ z, z = W.pair (s 1) (s 2) ∧ Internal.Get W (s 0) j z) := by
      repeat' first | refine dSucc _ _ | refine dpair F _ _ _ | refine dGet F _ _ _
                    | apply D.ex | apply D.and
    apply (d.sub ![.inr E.x,.inl true,.inl false]).cong
    intro s
    change (∃ j, Internal.Succ W (s true) j ∧ ∃ z, z = W.pair (s true) (s false) ∧
      Internal.Get W E.x j z) ↔ _
    simp [field]
  obtain ⟨_,φ,v,e⟩ := D.binary (R := field E) df
  obtain ⟨f,g,hf⟩ := (exactGraph W.r F φ v k (by
    intro i hi
    obtain ⟨_,_,j,key,y,ij,_,gy,a,rfl,_⟩ := cv i hi
    have fa : field E i a := ⟨j,ij,gy⟩
    exact ⟨a,(e i a).mpr fa,fun b hb => fieldUnique F ((e _ _).mp hb) fa⟩)).exists
  exact ⟨f,g,fun i a => (hf i a).trans (and_congr_right' (e i a))⟩

theorem decodeNode {S : M} (h : assumptions W P A) (hk : W.r k P.ω)
    (kl : Internal.Succ W k l) (sq : sync W P k s t q) (read : asserts E q k S) :
    ∃ f, graphOn W.r f k ∧ node W.r S k q f ∧
      ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ W.r j l ∧
        graphValue W.r f i a ∧ Internal.Get W E.x j (W.pair i a) := by
  have F := zf h
  obtain ⟨p,ps,cv,ls⟩ := read
  obtain ⟨f,gf,hf⟩ := giveGraph F E cv
  have entry (i) (hi : W.r i k) :
      ∃ key a, graphValue W.r q i key ∧ graphValue W.r f i a ∧
        graphValue W.r p i (W.pair key a) := by
    obtain ⟨z,hz,j,key,y,ij,gkey,gy,a,rfl,rfl⟩ := cv i hi
    exact ⟨key,a,gkey,(hf _ _).mpr ⟨hi,j,ij,gy⟩,_,hz,W.pairs _ _⟩
  have decode (i v) (g : graphValue W.r p i v) : W.r i k ∧
      ∃ key a, graphValue W.r q i key ∧ graphValue W.r f i a ∧ v = W.pair key a := by
    obtain ⟨z,hz,kz⟩ := g
    obtain ⟨u,hu,j,key,y,uj,gkey,gy,a,rfl,rfl⟩ := ls _ hz
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r F i v u _ _ _ kz (W.pairs u (W.pair key a))).mp rfl
    exact ⟨hu,key,a,gkey,(hf _ _).mpr ⟨hu,j,uj,gy⟩,rfl⟩
  have total (i) (hi : W.r i k) : ∃! v, graphValue W.r p i v := by
    obtain ⟨key,a,gk,ga,g⟩ := entry i hi
    refine ⟨_,g,?_⟩
    intro v hv
    obtain ⟨_,key',a',gk',ga',rfl⟩ := decode _ _ hv
    rw [vals sq.2.2.1.1 gk' gk,vals gf ga' ga]
  have gp : graphOn W.r p k := by
    refine ⟨⟨fun i => ⟨fun hi => (total i hi).exists,fun ⟨v,g⟩ => (decode i v g).1⟩,total⟩,?_⟩
    intro z hz
    obtain ⟨i,hi,_,key,_,_,_,_,a,_,rfl⟩ := ls z hz
    exact ⟨i,hi,_,W.pairs _ _⟩
  refine ⟨f,gf,⟨p,ps,gp,?_⟩,?_⟩
  · intro i hi
    obtain ⟨key,a,gk,ga,g⟩ := entry i hi
    exact ⟨key,a,_,gk,ga,g,W.pairs _ _⟩
  intro i hi
  obtain ⟨a,ga⟩ := (gf.1.1 i).mp hi
  obtain ⟨j,ij,gj⟩ := ((hf _ _).mp ga).2
  exact ⟨j,a,ij,indexNext h hk kl hi ij,ga,gj⟩

end Test

theorem requestSection (h : assumptions W P A) (req : request W P H k s t l n κ b r) :
    sectionTest W P H k s t l n κ b := by
  have F := zf h
  have hk := req.2.2.1.2.1
  obtain ⟨η,x,rx,S,f,q,gs,gf,sq,nd,slots⟩ := sectionRealization h req
  have ax := Test.encode (E := Test.envOf rx) F sq.2.2.1.1 gf nd slots
  intro ν y ry
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  have hl := succNat h hk req.1
  have zn : W.r (W.num 0) n := by
    rcases (fac.2 l hl).2.2.2.1 _ (zeroNat h) with e|e|e
    · exact (req.2.1 _).mpr (.inl e)
    · exact (req.2.1 _).mpr (.inr e)
    · exact (W.zero _ e).elim
  obtain ⟨S',gs',_⟩ := ry.2.2.2.1.2.2 _ zn
  have ay := Test.transfer h hk req.1 req.2.1 (requestAdmissible F req) sq rx ry gs gs' ax
  obtain ⟨f',gf',nd',slots'⟩ := Test.decodeNode h hk req.1 sq ay
  exact ⟨S',f',q,gs',gf',sq,nd',slots'⟩

theorem existsTree : Expected.existsTree.{u} := by
  intro M _ W P A h
  obtain ⟨H,dh⟩ := available W (zfc h)
  obtain ⟨T,lt⟩ := enumerateWords h
  obtain ⟨L,L₁,tops⟩ := chooseTops dh h
  obtain ⟨κ,b,r,init,rq⟩ := rootRequest dh h tops
  obtain ⟨R,G,tree⟩ := assemble dh h lt init rq (fun _ _ _ _ _ _ _ _ => requestSection h)
  exact ⟨H,T,L,L₁,R,G,dh,lt,tops,tree⟩

end PC2D1.FND06.ResponseTree

