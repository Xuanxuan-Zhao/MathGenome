import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOneStep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalRecordTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOneStep
open PreExtender TypeRecords ExtenderTruth DomainCopy D01_09c2 D01_09c4 InternalRecordTests
universe u v
variable {M : Type u} [Nonempty M] {W : World M} {n m p τ d κ b t l : M}
  {A : M → Stage M} {η ζ δ x : M} {e : Over W}
set_option maxHeartbeats 1200000

theorem realizedRecord (r : Internal.Realizes W A η δ n x κ b) : Internal.Record W n κ b :=
  ⟨r.2.2.2.1.1,r.1,fun c h => ((Set.ext_iff.mp r.2.2.2.2 c).mp h).1⟩

theorem slotArgs {P : M → M → Prop} (a : Internal.labels W n t)
    (v : Internal.Vec W n x)
    (g : ∀ i, W.r i n → ∃ y, Internal.Get W x i y ∧ P (W.pair (W.num 0) i) y) :
    Internal.args W P n t x := by
  refine ⟨a.1,v,?_⟩
  intro i hi
  obtain ⟨y,h,r⟩ := g i hi
  exact ⟨_,y,a.2 i hi,h,r⟩

theorem lowerRen (inj : Internal.Inj W n m p) (lab : Internal.labels W n t)
    (v : inV W (Internal.pack W m τ d) l) :
    Internal.rename W n l none (some l) (lowerCode W n m p τ d t) (lowerCode W n m p τ d t) := by
  unfold Internal.rename lowerCode
  refine deriveAtom fun _ => .inl (.inr (.inr (.inl
    ⟨_,_,_,_,_,_,_,_,_,inj,rfl,?_,?_,slotArgs lab lab.1 ?_,rfl⟩)))
  · exact baseTerm (.inr (.inr (.inr ⟨_,v,rfl,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  exact fun i hi => ⟨_,lab.2 i hi,baseTerm (.inl ⟨_,hi,rfl,i,rfl,rfl⟩)⟩

variable (H : modelsZF W.r)
include H

theorem fixedTest (inj : Internal.Inj W n m p) (lab : Internal.labels W n t)
    (v : inV W (Internal.pack W m τ d) l) {c}
    (r : Internal.rename W n l none (some l) (lowerCode W n m p τ d t) c) :
    lowerCode W n m p τ d t = c := by
  let P := Internal.free W n l none (some l)
  let R := Internal.term W false P (W.num 0)
  have read : ∀ a b, R a b → P a b := by
    intro a b h
    rcases termStep H h with ⟨_,h⟩|⟨i,j,h,_⟩
    · exact h
    exact (zero_ne_pair W i j h).elim
  have det : Functional R := by
    intro a b c f g
    have h := read _ _ f
    have k := read _ _ g
    simp [P,Internal.free,Option.elim] at h k
    rcases h with ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩ <;>
      simp [pairEq,numEq] at k <;> grind
  have atom : ∀ z, Internal.rename W n l none (some l) (lowerCode W n m p τ d t) z →
      Internal.atom W R (lowerCode W n m p τ d t) z := by
    intro z h
    rcases (renEq H).mp h with q|⟨_,_,_,_,eq,_⟩|⟨_,_,eq,_⟩
    · exact q
    all_goals cases W.num_injective (W.pair_injective eq).1
  exact atomUnique H det _ _ _ (atom _ (lowerRen inj lab v)) (atom _ r)

theorem testTrue (inj : Internal.Inj W n m p) (lab : Internal.labels W n t)
    (v : inV W (Internal.pack W m τ d) l) (tu : Internal.Tuple W η n x)
    (h : Internal.L W (A η) n m p (Internal.pack W m τ d) δ x) :
    lowerCode W n m p τ d t ∈ Internal.completeType W A η n l δ x := by
  refine ⟨lowerLegal H inj lab v,?_⟩
  unfold Internal.truth lowerCode
  dsimp only
  refine deriveAtom fun _ => .inl ⟨W.pair (W.num 4) (W.pair n
    (W.pair m (W.pair p (W.pair (Internal.pack W m τ d) (W.pair δ x))))),
    .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,inj,rfl,?_,?_,slotArgs lab tu.2.1 ?_,rfl⟩)),
    .inl ⟨rfl,.inr (.inl ⟨_,rfl,h⟩)⟩⟩
  · exact baseTerm (.inr (.inr (.inr ⟨v,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  intro i hi
  obtain ⟨y,hg,_⟩ := tu.2.2 i hi
  exact ⟨_,hg,baseTerm (.inl ⟨_,hi,rfl,hg⟩)⟩



/-- Projection is set-sized even without a global target satisfaction predicate. -/
theorem cutBody (hn : Internal.NatCode W n) (hl : Domain W l) {k y} (lt : W.r l k) :
    ∃ s, Internal.Record W n l s ∧ {c | W.r c s} = Internal.pr W l n k y := by
  have valid : Renaming W.r (Internal.free W n l none none)
      (Internal.free W n l none (some l)) Eq := by
    refine ⟨dFree H _ _ _ _,dFree H _ _ _ _,?_,?_,?_⟩
    · exact fun a b => deq _ a b
    · rintro a b (⟨i,h,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,h,rfl,_⟩)
      · exact ⟨_,.inl ⟨i,h,rfl,i,rfl,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨_,h,rfl,rfl⟩))⟩
    intro a b r
    refine ⟨?_,rfl⟩
    rcases r with ⟨i,h,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,h,rfl,_⟩
    · exact .inl ⟨_,h,rfl,i,rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    exact .inr (.inr (.inr ⟨_,h,rfl,rfl⟩))
  obtain ⟨s,m,r⟩ := body H hn hl none (some l) y fun c ⟨z,h,_⟩ => (renValid H valid c _ z h).1
  refine ⟨s,r,Set.ext fun c => ?_⟩
  have ne : l ≠ k := fun h => irreflSet H k (h ▸ lt)
  simp only [Set.mem_setOf_eq,Internal.pr,hl,ne,lt,false_and,false_or,true_and,m]

theorem raiseL (ha : Hierarchy W A) (oz : IsOrdinal W.r ζ) (o : IsOrdinal W.r η)
    (lt : W.r ζ η) {i j q c a u} (h : Internal.L W (A ζ) i j q c a u) :
    Internal.L W (A η) i j q c a u := by
  obtain ⟨vc,va,⟨ni,vu,entries⟩,inj,vec,ν,k,r,z,vν,eq,real,mat⟩ :=
    ((ha ζ oz).1 _ _ _ _ _ _).mp h
  refine ((ha η o).1 _ _ _ _ _ _).mpr ⟨inVMono H o lt vc,inVMono H o lt va,
    ⟨ni,vu,?_⟩,inj,vec,ν,k,r,z,(ord o).1 _ lt _ vν,eq,real,mat⟩
  intro i hi
  obtain ⟨y,g,v⟩ := entries i hi
  exact ⟨y,g,inVMono H o lt v⟩

/-- Persist the entire tag-4 portion. The tuple and injection in an arbitrary
representative need not be standard, or even constant on the index set. -/
theorem raiseTag (ha : Hierarchy W A) (r : Internal.Realizes W A ζ δ n x κ d)
    (s : Internal.Realizes W A η δ n x κ b) (lt : W.r ζ η) {a}
    (mem : W.r (W.pair (W.num 4) a) d) : W.r (W.pair (W.num 4) a) b := by
  obtain ⟨legal,g,hg,step⟩ := (Set.ext_iff.mp r.2.2.2.2 _).mp mem
  apply (Set.ext_iff.mp s.2.2.2.2 _).mpr
  refine ⟨legal,?_⟩
  rcases step _ _ _ hg with ⟨z,atom,sign⟩|⟨_,_,_,_,eq,_⟩|⟨_,eq,_⟩
  case inr.inl => cases W.num_injective (W.pair_injective eq).1
  case inr.inr => cases W.num_injective (W.pair_injective eq).1
  have pos := sign.elim And.right (fun h => by cases W.num_injective h.1)
  unfold Internal.truth
  dsimp only
  refine deriveAtom fun _ => .inl ⟨z,atom,.inl ⟨rfl,?_⟩⟩
  rcases atom with ⟨eq,_⟩|⟨_,_,_,_,_,tag,eq,_⟩|⟨i,j,q,_,_,_,c,t,u,_,_,_,_,_,rfl⟩|
    ⟨_,_,_,_,_,_,_,_,eq,_⟩
  · exact (pair_ne_zero W _ _ eq).elim
  · rcases tag with rfl|rfl|rfl <;> cases W.num_injective (W.pair_injective eq).1
  · simp [Internal.holds,pairEq,numEq] at pos ⊢
    exact raiseL H ha r.2.2.1.1 s.2.2.1.1 lt (i := i) (j := j) (q := q)
      (c := c) (a := t) (u := u) pos
  cases W.num_injective (W.pair_injective eq).1


omit H in
theorem coverParameters {a C} (r : Internal.Realizes W A ζ δ n x κ d)
    (cv : Cover W e a C d) {y} (v : inV W y κ) : W.r y a := by
  -- The reflexive equality with parameter y occurs in every complete type.
  let z := W.pair (W.num 3) y
  let c := W.pair (W.num 1) (W.pair z z)
  have h : c ∈ Internal.completeType W A ζ n κ δ x := by
    constructor
    · unfold Internal.legal Internal.rename
      have term : Internal.term W false (Internal.free W n κ none none) (W.num 0) z z :=
        baseTerm (.inr (.inr (.inr ⟨y,v,rfl,rfl⟩)))
      exact deriveAtom fun _ => .inl (.inr (.inl ⟨_,z,z,z,z,.inl rfl,rfl,term,term,rfl⟩))
    · unfold Internal.truth
      dsimp only
      have term : Internal.term W true (Internal.value W n κ δ x) (W.num 0) z y :=
        baseTerm (.inr (.inr (.inr ⟨v,rfl⟩)))
      exact deriveAtom fun _ => .inl ⟨_,.inr (.inl ⟨_,z,z,y,y,.inl rfl,rfl,term,term,rfl⟩),
        .inl ⟨rfl,.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩
  have down := cv.2.1
  have snd {i j} (ij : W.r (W.pair i j) a) : W.r j a := by
    obtain ⟨_,_,u,hu,pair⟩ := W.pairs i j
    exact down u (down _ ij u ((pair u).mpr (.inr rfl))) j ((hu j).mpr (.inr rfl))
  have hc : W.r c d := (Set.ext_iff.mp r.2.2.2.2 c).mpr h
  exact snd (i := W.num 3) (snd (i := z) (snd (i := W.num 1) (down _ cv.1 c hc)))

/-- The diagram fixes the outer tag. Łoś then permits pointwise use of
raiseTag without making any uniformity assertion about the payload. -/
theorem liftTag (Z : SetTheory.models W.r Core.ZFC) (fr : Fragment e.B)
    (ha : Hierarchy W A) (r : Internal.Realizes W A ζ δ n x κ d)
    (s : Internal.Realizes W A η δ n x κ b) (lt : W.r ζ η)
    {c a} (im : Image W e d c) (mem : W.r (W.pair (W.num 4) a) c) :
    ∃ y, Image W e b y ∧ W.r (W.pair (W.num 4) a) y := by
  let σ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  have law := ultrapower fr e.E.toShort σ
  obtain ⟨f,j,hf,hj,_⟩ := law.embedding
  obtain ⟨U,C,cv,D,root⟩ := imageDiagram H fr σ f j hf hj im
  obtain ⟨⟨_,q,rfl⟩,rel⟩ := D.right root _ mem
  change links e σ U C (name e.E.toShort σ q) (W.pair (W.num 4) a) at rel
  obtain ⟨i,z,hi,_,pair⟩ := pairBig H fr D q rel
  have tag := numeralBig H fr D 4 i hi
  have edgeD := (D.mem rel root).mpr mem
  rw [hj d q.2,law.member,memIff fr] at edgeD
  have small := (ranks W Z _ _ _ (realizedRecord s)).1
  refine adjoinImage Z fr σ f hf cv (fun w h => coverParameters r cv (small w h)) q.2 ?_
  apply (predEdge fr σ ..).mpr
  refine ⟨_,?_,rel⟩
  rw [law.member,memIff fr]
  apply ((edgeD.meet pair).meet tag).mono
  rintro w ⟨⟨hd,hp⟩,ht⟩
  rw [ht] at hp
  rw [hp,e.ground,show atWorld (B := e.B) (f d,q.2) w = d from hf d _] at hd
  rw [hp,e.ground,show atWorld (B := e.B) (f b,q.2) w = b from hf b _]
  exact raiseTag H ha r s lt hd

theorem liftMember (fr : Fragment e.B) {Q : Type v} {B : Base M Q} {F : Short B}
    {ρ : ExtenderTruth.Rep B → Ordinal.{0}} {σ : ExtenderTruth.Rep e.B → Ordinal.{0}}
    {D : Ult F ρ → Ult e.E.toShort σ → Prop} (cmp : Diagram (edge F ρ) (edge e.E.toShort σ) D)
    {g : M → Fn e.B} {k : M → Ult e.E.toShort σ}
    (hg : ∀ q i, value (g q) i = q) (hk : ∀ q i, k q = name e.E.toShort σ (g q,i))
    {u z y a} (rel : D u (k z)) (im : Image W e z y) (mem : W.r a y) :
    Transported W (edge F ρ) e σ D u (k z) z y a := by
  obtain ⟨V,C,cv,diag,root⟩ := imageDiagram H fr σ g k hg hk im
  obtain ⟨q,hq⟩ := diag.right root a mem
  have h := (diag.mem hq root).mpr mem
  obtain ⟨w,hw⟩ := cmp.right rel q h
  exact ⟨V,C,cv,diag,root,w,q,(cmp.mem hw rel).mpr h,hw,hq⟩

theorem changeParent (fr : Fragment e.B) (crit : e.B.κ = κ)
    (small : ∀ z, W.r z b → inV W z κ) {K y c}
    (ik : Image W e κ K) (ib : Image W e b y) (ht : W.r τ K) (hc : W.r c y) :
    Changed.{u,v} W e κ b K y τ c := by
  intro Q B F R S f V U T P G base
  have h : Sub e.B.s b (U 0) := fun z hz => (base z).mpr (small z (e.ground ▸ hz))
  have hb := P.power 0 b h
  obtain ⟨b₀,rb⟩ := S.common.right (G 1).related b hb
  refine ⟨b₀,rb,?_⟩
  intro ρ σ d g j k hd hj hg hk
  obtain ⟨D,cmp,_,_,maps,rep⟩ :=
    (compareRanks S f fr ρ σ d g j k hd hj hg hk).2.1 V U T P G 1
  have rk := maps _ _ S.cut (T.power 0 _ T.start)
  rw [e.cut,crit] at rk
  have ry := maps _ _ rb ((S.common.mem rb (G 1).related).mpr hb)
  exact ⟨D,cmp,rk,ry,liftMember H fr cmp hg hk rk ik ht,liftMember H fr cmp hg hk ry ib hc,rep⟩


omit H in
theorem oneStep : Expected.oneStep.{u,v} := by
  intro M _ W Z A δ n m p τ d κ b elastic exceeds td a ad
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨kt,inj,η,ν,ξ,x,z,nx,xe,r,w,matchxz⟩ := exceeds
  obtain ⟨idelta,_,_,ζ,succ,dz,tu,choose⟩ :=
    (elasticIff F A.property r.2.2.1.1 r).mp elastic
  have nz : W.r ν ζ := by
    rcases (succ ξ).mp xe with h|h
    · exact (ord dz.1).1 _ h _ nx
    rwa [← h]
  have od := (TypeArchive.inaccDomain F idelta inj.1).1.1
  have dz' := D01_09e1.ordLt F od dz
  -- Ask for a limit strictly above l, so projection always renames the domain.
  obtain ⟨l,L₀,hl,h₀,t₀,_,d₀⟩ := bounds Z idelta w.1 td ad
  have ld : W.r l δ := by
    exact (hl.2.2 L₀ h₀ t₀).elim (fun h => h.symm ▸ d₀) ((ord od).1 _ d₀ _)
  obtain ⟨_,L,_,hL,lL,aL,Ld⟩ := bounds Z idelta hl.1 ld ad
  have kl := (ord hl.1.1).1 _ hl.2.1 _ kt
  have tL := (ord hL.1).1 _ lL _ hl.2.1
  obtain ⟨e,ge,crit,Ls,hs,str,b',r',stretch⟩ :=
    choose L hL ((ord hL.1).1 _ lL _ kl) Ld
  obtain ⟨_,_,_,k,c,ik,ic,Lk,eq⟩ := stretch
  have fr : Fragment e.B := (classUltrapower.{u,0} (ub e)
    (by rw [e.ambient]; exact Z) e.E.toShort e.E.graph e.E.codes).1
  have tr := imageTrans F fr (e := e) (k := k) (by rw [crit]; exact ik)
  have lk : W.r l k := Lk.elim (fun h => tr _ h _ lL) (fun h => h ▸ lL)
  have rankw := (ranks W Z _ _ _ (realizedRecord w)).2
  have hw := rankw L hL tL
  obtain ⟨t,lab,_⟩ := uniqueLabels F inj.1
  have low : Internal.L W (A.val ζ) n m p (Internal.pack W m τ d) δ x :=
    ((A.property ζ dz.1).1 _ _ _ _ _ _).mpr
      ⟨inVMono F dz.1 ((ord dz.1).1 _ dz' _ Ld) hw,dz,tu,inj,tu.2.1,
        ν,τ,d,z,nz,rfl,w,matchxz⟩
  have atC : W.r (lowerCode W n m p τ d t) c := by
    have h := testTrue F inj lab hw tu (A := A.val) low
    rw [eq] at h
    rcases h.2 with ⟨_,h⟩|⟨_,q,ren,h⟩
    · exact h
    rwa [fixedTest F inj lab hw ren]
  obtain ⟨y,iy,hy⟩ := liftTag F Z fr A.property r' r ((succ ζ).mpr (.inr rfl)) ic atC
  obtain ⟨s,rs,es⟩ := cutBody F inj.1 hl.1 (y := y) lk
  have atS : W.r (lowerCode W n m p τ d t) s :=
    (Set.ext_iff.mp es _).mpr ⟨hl.1,.inr ⟨lk,_,lowerRen inj lab (rankw l hl.1 hl.2.1),hy⟩⟩
  have tk := tr _ lk _ hl.2.1
  have rb := ranks W Z _ _ _ (realizedRecord r)
  have below := (ord str.1).1 L Ls
  exact ⟨l,hl,rb.2 l hl.1 kl,e,ge,crit,below a aL,below l lL,hs,str,k,y,ik,iy,.inl lk,
    ⟨tk,inj,t,lab,hy⟩,s,rs,es,⟨crit.symm,kl,hl.1,k,y,ik,iy,.inl lk,es⟩,
    ⟨hl.2.1,inj,t,lab,atS⟩,t,lab,hy,atS,changeParent F fr crit rb.1 ik iy tk hy⟩

end PC2D1.FND06.InternalOneStep
