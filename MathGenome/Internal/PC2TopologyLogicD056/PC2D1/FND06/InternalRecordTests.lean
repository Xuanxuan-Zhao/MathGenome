import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalRecordTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e1

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalRecordTests
open PreExtender TypeRecords LiftData D01_09c2 TypeArchive
universe u v
set_option maxHeartbeats 1500000
variable {M : Type u} [Nonempty M] {W : World M} {n m κ b τ d p t l x y z : M}
  (F : modelsZF W.r)
include F

theorem uniqueLabels (hn : Internal.NatCode W n) : ∃! t, Internal.labels W n t := by
  obtain ⟨a,h⟩ := D01_09e1.labels F hn
  exact ⟨a,h,fun t ht => vecExt F hn ht.1 h.1 fun i hi => ⟨_,ht.2 i hi,h.2 i hi⟩⟩

theorem elasticLegal (hn : Internal.NatCode W n) (a : Internal.labels W n t) :
    Internal.legal W n κ (elasticCode W n t) := by
  unfold Internal.legal Internal.rename elasticCode
  refine deriveAtom fun _ => .inl (.inr (.inr (.inr ⟨_,_,_,_,_,_,_,hn,rfl,?_,?_,?_,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  exact ⟨a.1,a.1,fun i hi => ⟨_,_,a.2 i hi,a.2 i hi,baseTerm (.inl ⟨_,hi,rfl,_,rfl,rfl⟩)⟩⟩

theorem lowerLegal (hp : Internal.Inj W n m p) (a : Internal.labels W n t)
    (v : inV W (Internal.pack W m τ d) κ) :
    Internal.legal W n κ (lowerCode W n m p τ d t) := by
  unfold Internal.legal Internal.rename lowerCode
  refine deriveAtom fun _ => .inl (.inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,hp,rfl,?_,?_,?_,rfl⟩)))
  · exact baseTerm (.inr (.inr (.inr ⟨_,v,rfl,rfl⟩)))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  exact ⟨a.1,a.1,fun i hi => ⟨_,_,a.2 i hi,a.2 i hi,baseTerm (.inl ⟨_,hi,rfl,_,rfl,rfl⟩)⟩⟩

theorem elasticIff {A : M → Stage M} (ha : Hierarchy W A) {η δ} (o : IsOrdinal W.r η)
    (r : Internal.Realizes W A η δ n x κ b) :
    Internal.Elastic W n b ↔ Internal.ElasticClause W A η δ κ n x := by
  have tu := r.2.2.2.1
  have law := (ha η o).2 n δ κ x
  constructor
  · rintro ⟨_,a,lab,h⟩
    obtain ⟨u,args,hd⟩ := readElastic (r.mem_iff.mp h).2
    have e : u = x := by
      refine vecExt F tu.1 args.2.1 tu.2.1 ?_
      intro i hi
      obtain ⟨v,y,hv,hy,ev⟩ := args.2.2 i hi
      have eq := getUnique F hv (lab.2 i hi)
      subst v
      have val := evalFree ev
      simp [Internal.value,pairEq,numEq] at val
      exact ⟨y,hy,val.2⟩
    subst u
    exact (law.mp hd).2.2.2
  intro h
  have hd := law.mpr ⟨r.2.2.1,ordinalInV F o r.2.1,tu,h⟩
  obtain ⟨a,lab⟩ := D01_09e1.labels F tu.1
  refine ⟨tu.1,a,lab,r.mem_iff.mpr ⟨elasticLegal F tu.1 lab,?_⟩⟩
  unfold Internal.truth
  dsimp only
  refine deriveAtom fun _ => .inl ⟨W.pair (W.num 5) (W.pair n (W.pair δ (W.pair κ x))),
    ?_,.inl ⟨rfl,.inr (.inr ⟨_,rfl,hd⟩)⟩⟩
  refine .inr (.inr (.inr ⟨_,_,_,_,_,_,_,tu.1,rfl,?_,?_,?_,rfl⟩))
  · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  refine ⟨lab.1,tu.2.1,fun i hi => ?_⟩
  obtain ⟨y,g,_⟩ := tu.2.2 i hi
  exact ⟨_,_,lab.2 i hi,g,baseTerm (.inl ⟨_,hi,rfl,g⟩)⟩

theorem slotLegal (hp : Internal.Inj W n m p) (h : x ∈ Internal.slots W n m p κ b) :
    Internal.legal W n κ x := by
  obtain ⟨_,y,r,_⟩ := h
  have rn : Renaming W.r (Internal.free W n κ none none)
      (Internal.free W n κ (some p) none) (Internal.free W m κ none none) := by
    refine ⟨dFree F _ _ _ _,dFree F _ _ _ _,dFree F _ _ _ _,?_,?_⟩
    · rintro a b (⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,hu,rfl,_⟩)
      · obtain ⟨j,hj,_⟩ := hp.2.2.2.1 i hi
        exact ⟨_,.inl ⟨_,hi,rfl,j,hj,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))⟩
    · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
      · obtain ⟨k,hk,km⟩ := hp.2.2.2.1 i hi
        have e := getUnique F (i := i) (t := p) (y := j) hj hk
        subst j
        exact ⟨.inl ⟨_,hi,rfl,_,rfl,rfl⟩,.inl ⟨_,km,rfl,_,rfl,rfl⟩⟩
      · constructor <;> exact .inr (.inl ⟨rfl,rfl⟩)
      · constructor <;> exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · constructor <;> exact .inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))
  exact (renValid F rn x _ y r).1

theorem prLegal (hb : Internal.Record W m κ b) (h : x ∈ Internal.pr W l m κ b) :
    Internal.legal W m l x := by
  rcases h with ⟨_,⟨rfl,h⟩|⟨lt,y,r,_⟩⟩
  · exact hb.2.2 _ h
  have rn : Renaming W.r (Internal.free W m l none none)
      (Internal.free W m l none (some l)) (Internal.free W m κ none none) := by
    refine ⟨dFree F _ _ _ _,dFree F _ _ _ _,dFree F _ _ _ _,?_,?_⟩
    · rintro a b (⟨i,hi,rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨u,hu,rfl,_⟩)
      · exact ⟨_,.inl ⟨_,hi,rfl,i,rfl,rfl⟩⟩
      · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨_,.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩))⟩
    · rintro a b (⟨i,hi,rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
      · change j = i at hj
        subst j
        constructor <;> exact .inl ⟨_,hi,rfl,_,rfl,rfl⟩
      · constructor <;> exact .inr (.inl ⟨rfl,rfl⟩)
      · exact ⟨.inr (.inr (.inl ⟨rfl,rfl⟩)),.inr (.inr (.inr ⟨_,ordinalInV F hb.2.1.1 lt,rfl,rfl⟩))⟩
      · exact ⟨.inr (.inr (.inr ⟨_,hu,rfl,rfl⟩)),
          .inr (.inr (.inr ⟨_,inVMono F hb.2.1.1 lt hu,rfl,rfl⟩))⟩
  exact (renValid F rn x _ y r).1

theorem body (hn : Internal.NatCode W n) (hk : Domain W κ) (p l : Option M) (b : M)
    (ok : ∀ c, (∃ d, Internal.rename W n κ p l c d ∧ W.r d b) → Internal.legal W n κ c) :
    ∃ a, (∀ c, W.r c a ↔ ∃ d, Internal.rename W n κ p l c d ∧ W.r d b) ∧ Internal.Record W n κ a := by
  obtain ⟨K,C⟩ := closedLevel F hk
  obtain ⟨a,ha⟩ := cutSet F K (P := fun c => ∃ d, Internal.rename W n κ p l c d ∧ W.r d b) (by
    apply D.ex
    apply D.and
    · exact (dRen F (dFree F n κ p l) (0 : Fin 3) 1 2).sub ![.inr (W.num 0),.inl (some ()),.inl none]
    exact dparam _ _)
  refine ⟨a,fun c => (ha c).trans ⟨And.right,fun h => ⟨legalBound F C hn (ok c h),h⟩⟩,
    hn,hk,fun c h => ok c ((ha c).mp h).2⟩

omit F in
theorem localTests (Z : SetTheory.models W.r Core.ZFC) : LocalTests W := by
  have H : modelsZF W.r := fun _ h => Z _ (.inr h)
  refine ⟨fun _ => uniqueLabels H,?_,fun _ h _ _ _ _ _ _ => elasticIff H h,?_⟩
  · intro n κ t hn hk lab
    obtain ⟨K,C⟩ := closedLevel H hk
    have idx (i) (hi : W.r i n) : W.r i K := C.trans n (C.nat hn) i hi
    have e := elasticLegal H (κ := κ) hn lab
    refine ⟨(C.level _).mpr (vecBound H C hn lab.1 fun i hi =>
      ⟨_,lab.2 i hi,C.pair (C.nat (numNat H 0)) (idx i hi)⟩),e,(C.level _).mpr (legalBound H C hn e),?_⟩
    intro m p τ d hp hd lt
    have v := (ranks W Z m τ d hd).2 κ hk lt
    have a := lowerLegal H hp lab v
    refine ⟨(C.level _).mpr (vecBound H C hn hp.2.2.1 ?_),v,a,(C.level _).mpr (legalBound H C hn a),?_⟩
    · intro i hi
      obtain ⟨j,g,hj⟩ := hp.2.2.2.1 i hi
      exact ⟨j,g,C.trans m (C.nat hd.1) j hj⟩
    intro b
    refine ⟨?_,fun h => ⟨lt,hp,t,lab,h⟩⟩
    rintro ⟨_,_,u,hu,h⟩
    obtain rfl := (uniqueLabels H hn).unique hu lab
    exact h
  intro m κ b hb
  constructor
  · intro n p hp
    obtain ⟨a,h,r⟩ := body H hp.1 hb.2.1 (some p) none b fun _ u => slotLegal H hp ⟨hp,u⟩
    exact ⟨a,Set.ext fun c => (h c).trans ⟨fun w => ⟨hp,w⟩,And.right⟩,r⟩
  rintro l hl (lt|rfl)
  · obtain ⟨a,h,r⟩ := body H hb.1 hl none (some l) b fun _ u => prLegal H hb ⟨hl,.inr ⟨lt,u⟩⟩
    refine ⟨a,Set.ext fun c => (h c).trans ⟨fun w => ⟨hl,.inr ⟨lt,w⟩⟩,?_⟩,r⟩
    rintro ⟨_,⟨rfl,_⟩|⟨_,w⟩⟩
    · exact (irreflSet H _ lt).elim
    exact w
  refine ⟨b,Set.ext fun c => ⟨fun h => ⟨hl,.inl ⟨rfl,h⟩⟩,?_⟩,hb⟩
  rintro ⟨_,⟨_,w⟩|⟨lt,_⟩⟩
  · exact w
  exact (irreflSet H _ lt).elim

omit F
variable {N : Type v} [Nonempty N] {U : World N} {j : M ↪ N} (J : Inclusion W U j)
include J

theorem succ (a b : M) : Internal.Succ W a b ↔ Internal.Succ U (j a) (j b) := by
  constructor
  · intro h z
    rw [J.members,J.members]
    simp only [h _,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]
  intro h z
  simpa only [J.mem,EmbeddingLike.apply_eq_iff_eq] using h (j z)

theorem num (i) : j (W.num i) = U.num i := by
  induction i with
  | zero =>
    apply setExt J.outer
    intro z
    rw [J.members]
    simp [W.zero,U.zero]
  | succ i ih =>
    have h := (succ J _ _).mp (W.succ i)
    rw [ih] at h
    exact D01_09e1.succEq J.outer h (U.succ i)

theorem tr (a : M) : Core.transSet W.r a ↔ Core.transSet U.r (j a) := by
  constructor
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hx
    obtain ⟨k,hk,rfl⟩ := (J.members _ _).mp hy
    exact (J.mem _ _).mpr (h i hi k hk)
  exact fun h i hi k hk => (J.mem _ _).mp (h _ ((J.mem _ _).mpr hi) _ ((J.mem _ _).mpr hk))

theorem ordinal (a : M) : IsOrdinal W.r a ↔ IsOrdinal U.r (j a) := by
  rw [show IsOrdinal W.r a ↔ isOrdSet W.r a from (ordinalRealize W.r (fun _ => a) ()).2.1,
      show IsOrdinal U.r (j a) ↔ isOrdSet U.r (j a) from (ordinalRealize U.r (fun _ => j a) ()).2.1]
  constructor
  · intro h
    apply ordOfTransitiveMembers J.outer ((tr J _).mp h.1)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hz
    exact (tr J _).mp (ordMember h hi).1
  intro h
  exact ordOfTransitiveMembers J.ground ((tr J _).mpr h.1)
    fun i hi => (tr J _).mpr (ordMember h ((J.mem _ _).mpr hi)).1

theorem omegaUp {o} (ho : Omega.leastInductive W.r o) : Omega.leastInductive U.r (j o) := by
  obtain ⟨z,hz,e⟩ := ho.1.1
  have empty : Omega.voidSet U.r (j z) := by
    intro x h
    obtain ⟨i,hi,_⟩ := (J.members _ _).mp h
    exact e i hi
  refine ⟨⟨⟨_,(J.mem _ _).mpr hz,empty⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hx
    obtain ⟨s,hs,k⟩ := ho.1.2 i hi
    exact ⟨_,(J.mem _ _).mpr hs,(succ J _ _).mp k⟩
  intro a ha
  refine setInduction J.outer ?_ ?_
  · exact (dparam () (j o)).imp (dparam () a)
  intro x ih hx
  obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hx
  rcases ((omegaOrder W.r J.ground o ho).2 i hi).2.2.1 with h|⟨b,hb,k⟩
  · obtain ⟨w,hw,ew⟩ := ha.1
    have eq : j i = w := by
      apply setExt J.outer
      intro t
      rw [J.members]
      exact iff_of_false (fun ⟨u,hu,_⟩ => h u hu) (ew t)
    rwa [eq]
  have s := (succ J _ _).mp k
  obtain ⟨w,hw,sw⟩ := ha.2 (j b) (ih _ ((s _).mpr (.inr rfl)) ((J.mem _ _).mpr hb))
  rwa [D01_09e1.succEq J.outer s sw]

theorem nat (a : M) : Internal.NatCode W a ↔ Internal.NatCode U (j a) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists W.r J.ground
  constructor
  · intro h
    obtain ⟨w,hw,aw⟩ := natFacts J.ground h
    exact ⟨_,(UP.omegaReal _).mpr (omegaUp J hw),(J.mem _ _).mpr aw⟩
  intro h
  obtain ⟨w,hw,aw⟩ := natFacts J.outer h
  exact ⟨o,(UP.omegaReal _).mpr ho,(J.mem _ _).mp (hw.2 _ (omegaUp J ho).1 _ aw)⟩

theorem domain (a : M) : Domain W a ↔ Domain U (j a) := by
  constructor
  · rintro ⟨o,⟨w,h,m⟩,l⟩
    refine ⟨(ordinal J _).mp o,⟨_,(UP.omegaReal _).mpr (omegaUp J ((UP.omegaReal _).mp h)),
      (J.mem _ _).mpr m⟩,?_⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨y,u,v⟩ := l _ hx
    exact ⟨_,(J.mem _ _).mpr u,(J.mem _ _).mpr v⟩
  rintro ⟨o,⟨w,h,m⟩,l⟩
  obtain ⟨q,⟨hq,_⟩,_⟩ := omegaExists W.r J.ground
  have r := omegaUp J hq
  have s := (UP.omegaReal _).mp h
  have e : w = j q := setExt J.outer fun t => ⟨s.2 _ r.1 t,r.2 _ s.1 t⟩
  subst w
  refine ⟨(ordinal J _).mpr o,⟨_,(UP.omegaReal _).mpr hq,(J.mem _ _).mp m⟩,?_⟩
  intro i hi
  obtain ⟨y,u,v⟩ := l _ ((J.mem _ _).mpr hi)
  obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp v
  exact ⟨_,(J.mem _ _).mp u,hx⟩

theorem rank (a k : M) : inV W a k ↔ inV U (j a) (j k) := by
  by_cases ok : IsOrdinal W.r k
  · obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
    obtain ⟨s,p,V⟩ := cumulativeHierarchy.{v}
    have A := hier W.r J.ground Fin.elim0
    have B := V U.r J.outer Fin.elim0
    obtain ⟨K,hK⟩ := (A.2.2.1 k (D01_09e1.ord ok)).exists
    obtain ⟨L,hL⟩ := (B.2.2.1 _ (D01_09e1.ord ((ordinal J _).mp ok))).exists
    obtain ⟨_,b,_,_,t,ab,_⟩ := singletonClosure W.r J.ground a
    obtain ⟨g,⟨_,hg⟩,_⟩ := exactGraph W.r J.ground r Fin.elim0 b (fun y _ => A.1.1 y)
    have agree : ∀ y z, graphValue U.r (j g) y z → instanceRel U.r s Fin.elim0 y z := by
      refine setInduction J.outer ?_ ?_
      · apply D.all
        exact (dgraph (j g) (some ()) none).imp (drel s (some ()) none)
      intro y ih z hz
      obtain ⟨i,rfl⟩ := J.valuePreimage hz
      obtain ⟨x,rfl⟩ : ∃ x, j x = y := by
        obtain ⟨_,e,_,_,w,hw,h⟩ := hz
        obtain ⟨_,_,rfl⟩ := (J.members _ _).mp e
        obtain ⟨_,_,rfl⟩ := (J.members _ _).mp ((h w).mpr (.inr rfl))
        obtain ⟨x,_,eq⟩ := (J.members _ _).mp ((hw _).mpr (.inl rfl))
        exact ⟨_,eq⟩
      obtain ⟨xb,rx⟩ := (hg x i).mp ((J.gv _ _ _).mp hz)
      obtain ⟨w,hw⟩ := (B.1.1 (j x)).exists
      suffices j i = w by rwa [this]
      apply setExt J.outer
      intro u
      rw [J.members,(B.1.2 _ _ hw).2.1]
      have down (y) (hy : W.r y x) (d) (hd : instanceRel W.r r Fin.elim0 y d) :=
        ih (j y) ((J.mem _ _).mpr hy) (j d) ((J.gv _ _ _).mpr ((hg _ _).mpr ⟨t _ xb _ hy,hd⟩))
      constructor
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨y,hy,d,hd,lt⟩ := ((A.1.2 _ _ rx).2.1 u).mp hu
        exact ⟨_,(J.mem _ _).mpr hy,_,down y hy d hd,lt.imp (J.mem _ _).mpr (congrArg j)⟩
      rintro ⟨y,hy,d,hd,lt⟩
      obtain ⟨y,hyW,rfl⟩ := (J.members _ _).mp hy
      obtain ⟨v,hv⟩ := (A.1.1 y).exists
      obtain rfl := (B.1.1 _).unique hd (down y hyW v hv)
      rcases lt with l|rfl
      · obtain ⟨u,hu,rfl⟩ := (J.members _ _).mp l
        exact ⟨_,((A.1.2 _ _ rx).2.1 _).mpr ⟨_,hyW,_,hv,.inl hu⟩,rfl⟩
      exact ⟨_,((A.1.2 _ _ rx).2.1 _).mpr ⟨_,hyW,_,hv,.inr rfl⟩,rfl⟩
    obtain ⟨i,hi⟩ := (A.1.1 a).exists
    have h := agree _ _ ((J.gv _ _ _).mpr ((hg a i).mpr ⟨ab,hi⟩))
    rw [inVIff J.ground A hK,inVIff J.outer B hL,(A.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hi,
      (B.2.2.2.1 _ _ hL).2.2.2.2.2 _ _ h,J.mem]
  exact iff_of_false (fun h => ok h.1) fun h => ok ((ordinal J _).mpr h.1)

theorem unpair {a : M} {b c : N} (e : j a = U.pair b c) :
    ∃ x y, a = W.pair x y ∧ j x = b ∧ j y = c := by
  obtain ⟨_,_,w,hw,h⟩ := U.pairs b c
  rw [← e] at h
  obtain ⟨u,_,rfl⟩ := (J.members _ _).mp ((h _).mpr (.inr rfl))
  obtain ⟨x,_,rfl⟩ := (J.members _ _).mp ((hw _).mpr (.inl rfl))
  obtain ⟨y,_,rfl⟩ := (J.members _ _).mp ((hw _).mpr (.inr rfl))
  exact ⟨_,_,j.injective (e.trans (J.pair _ _).symm),rfl,rfl⟩

omit J in
theorem box (F : modelsZF W.r) (a b c : M) :
    ∃ k K, ClosedLevel W k K ∧ W.r a K ∧ W.r b K ∧ W.r c K := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨i,hi⟩ := (V.1.1 (W.pair a (W.pair b c))).exists
  obtain ⟨k,hk,lt⟩ := Uniform.largerDomain F ((ordinalRealize W.r (fun _ => i) ()).2.1.mpr (V.1.2 _ _ hi).1)
  obtain ⟨K,C⟩ := closedLevel F hk
  obtain ⟨L,hL⟩ := (V.2.2.1 k (D01_09e1.ord hk.1)).exists
  have mem := (C.level _).mp ((inVIff F V hL _).mpr (((V.2.2.2.1 _ _ hL).2.2.2.2.2 _ _ hi).mpr lt))
  have parts {x y} (h : W.r (W.pair x y) K) : W.r x K ∧ W.r y K := by
    obtain ⟨_,_,t,ht,e⟩ := W.pairs x y
    have tr := C.trans _ (C.trans _ h _ ((e t).mpr (.inr rfl)))
    exact ⟨tr _ ((ht _).mpr (.inl rfl)),tr _ ((ht _).mpr (.inr rfl))⟩
  exact ⟨_,_,C,(parts mem).1,parts (parts mem).2⟩

omit J in
theorem parts {k K a b} (C : ClosedLevel W k K) (h : W.r (W.pair a b) K) :
    W.r a K ∧ W.r b K := by
  obtain ⟨_,_,t,ht,e⟩ := W.pairs a b
  have r := C.trans _ (C.trans _ h _ ((e t).mpr (.inr rfl)))
  exact ⟨r _ ((ht _).mpr (.inl rfl)),r _ ((ht _).mpr (.inr rfl))⟩

def Def3 {A : Type*} [Nonempty A] (E : A → A → Prop) (P : A → A → A → Prop) :=
  ∀ {α : Type} (i k l : α), D E (fun s => P (s i) (s k) (s l))

def At (W : World M) (j : M ↪ N) (P : M → M → M → Prop) (Q : N → N → N → Prop)
    (K a : M) := ∀ b c, W.r a K → W.r b K → W.r c K → (P a b c ↔ Q (j a) (j b) (j c))

/-- Code the smaller model's answers by separation before doing induction
in the outer model. In particular the induction predicate uses no class map. -/
theorem compare3 {P : M → M → M → Prop} {Q : N → N → N → Prop}
    (d : Def3 W.r P) (e : Def3 U.r Q)
    (step : ∀ k K, ClosedLevel W k K → ∀ a,
      (∀ i l, a = W.pair i l → At W j P Q K l ∧
        ∀ x y, l = W.pair x y → At W j P Q K x ∧ At W j P Q K y) → At W j P Q K a)
    (a b c) : P a b c ↔ Q (j a) (j b) (j c) := by
  obtain ⟨k,K,C,ha,hb,hc⟩ := box J.ground a b c
  obtain ⟨g,hg⟩ := cutSet J.ground K (P := fun z => ∃ i l m, z = W.pair i (W.pair l m) ∧ P i l m) (by
    apply D.ex
    apply D.ex
    apply D.ex
    apply D.and
    · repeat' first | refine teq _ ?_ | refine tvar _ | apply tpair J.ground | dsimp only [Function.comp_apply]
    exact d (some (some none)) (some none) none)
  let R (x : N) := ∀ y z, U.r x (j K) → U.r y (j K) → U.r z (j K) →
    (tab U (j g) x y z ↔ Q x y z)
  have iffR (i) : R (j i) ↔ At W j P Q K i := by
    have table (l m) (u : W.r i K) (v : W.r l K) (w : W.r m K) :
        tab U (j g) (j i) (j l) (j m) ↔ P i l m := by
      unfold tab
      rw [← J.pair,← J.pair,J.mem,hg]
      simp only [pairEq,C.pair u (C.pair v w),true_and]
      constructor
      · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
        exact h
      exact fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
    constructor
    · intro h l m u v w
      exact (table l m u v w).symm.trans (h _ _ ((J.mem _ _).mpr u) ((J.mem _ _).mpr v) ((J.mem _ _).mpr w))
    intro h y z u v w
    obtain ⟨l,vl,rfl⟩ := (J.members _ _).mp v
    obtain ⟨m,wm,rfl⟩ := (J.members _ _).mp w
    exact (table _ _ ((J.mem _ _).mp u) vl wm).trans (h _ _ ((J.mem _ _).mp u) vl wm)
  suffices ∀ x, R x from (iffR a).mp (this _) b c ha hb hc
  refine pairInduction J.outer ?_ ?_
  · intro α i
    unfold R
    repeat' first | refine dparam _ _ | refine dTab J.outer _ _ _ _ | refine e _ _ _ | dsimp only [Function.comp_apply]
                  | apply D.all | apply D.imp | apply diff
  intro x ih
  by_cases h : U.r x (j K)
  · obtain ⟨i,_,rfl⟩ := (J.members _ _).mp h
    apply (iffR i).mpr
    apply step k K C i
    rintro u v rfl
    obtain ⟨rv,r⟩ := ih _ _ (J.pair u v)
    refine ⟨(iffR v).mp rv,?_⟩
    rintro s t rfl
    have H := r _ _ (J.pair s t)
    exact ⟨(iffR _).mp H.1,(iffR _).mp H.2⟩
  exact fun _ _ u => (h u).elim

theorem pred {a : N} {i} (s : Internal.Succ U a (j i)) :
    ∃ x, j x = a ∧ Internal.Succ W x i := by
  obtain ⟨x,_,rfl⟩ := (J.members _ _).mp ((s a).mpr (.inr rfl))
  exact ⟨_,rfl,(succ J _ _).mpr s⟩

theorem vec (n t) : Internal.Vec W n t ↔ Internal.Vec U (j n) (j t) := by
  refine compare3 J (P := fun a b _ => Internal.Vec W b a) (Q := fun a b _ => Internal.Vec U b a)
    (fun i k _ => dVec J.ground k i) (fun i k _ => dVec J.outer k i) ?_ t n n
  intro k K C a ih b c ha hb hc
  constructor
  · rintro ⟨g,h,s⟩
    rcases s _ _ _ h with ⟨rfl,rfl⟩ | ⟨i,x,y,si,rfl,r⟩
    · rw [num J]
      exact deriveAtom fun _ => .inl ⟨rfl,rfl⟩
    rw [J.pair]
    have hi := C.trans _ hb _ ((si i).mpr (.inr rfl))
    exact vecCons J.outer ((succ J _ _).mp si) _ (((ih _ _ rfl).1 i c (parts C ha).2 hi hc).mp ⟨g,r,s⟩)
  rintro ⟨g,h,s⟩
  rcases s _ _ _ h with ⟨e,f⟩|⟨i,x,y,si,e,r⟩
  · exact deriveAtom fun _ => .inl ⟨j.injective (e.trans (num J 0).symm),j.injective (f.trans (num J 0).symm)⟩
  obtain ⟨i,rfl,si'⟩ := pred J si
  obtain ⟨x,y,rfl,rfl,rfl⟩ := unpair J e
  have hi := C.trans _ hb _ ((si' i).mpr (.inr rfl))
  exact vecCons J.ground si' _ (((ih _ _ rfl).1 i c (parts C ha).2 hi hc).mpr ⟨g,r,s⟩)

theorem get (x i y) : Internal.Get W x i y ↔ Internal.Get U (j x) (j i) (j y) := by
  refine compare3 J (P := Internal.Get W) (Q := Internal.Get U) (dGet J.ground) (dGet J.outer) ?_ x i y
  intro k K C a ih b c ha hb hc
  constructor
  · rintro ⟨g,h,s⟩
    obtain ⟨x,y,rfl,r⟩ := s _ _ _ h
    rw [J.pair]
    rcases r with ⟨rfl,rfl⟩|⟨i,si,r⟩
    · rw [num J]
      exact deriveAtom fun _ => ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    have hi := C.trans _ hb _ ((si i).mpr (.inr rfl))
    exact getCons J.outer ((succ J _ _).mp si) _ (((ih _ _ rfl).1 i c (parts C ha).2 hi hc).mp ⟨g,r,s⟩)
  rintro ⟨g,h,s⟩
  obtain ⟨x,y,e,r⟩ := s _ _ _ h
  obtain ⟨x,y,rfl,rfl,rfl⟩ := unpair J e
  rcases r with ⟨u,v⟩|⟨i,si,r⟩
  · exact deriveAtom fun _ => ⟨_,_,rfl,.inl ⟨j.injective (u.trans (num J 0).symm),j.injective v⟩⟩
  obtain ⟨i,rfl,si'⟩ := pred J si
  have hi := C.trans _ hb _ ((si' i).mpr (.inr rfl))
  exact getCons J.ground si' _ (((ih _ _ rfl).1 i c (parts C ha).2 hi hc).mpr ⟨g,r,s⟩)

theorem getPre {i y : N} (h : Internal.Get U (j x) i y) : ∃ z, j z = y := by
  obtain ⟨_,K,_,_,t,hx,_⟩ := singletonClosure W.r J.ground x
  have trK := (tr J K).mp t
  have aux : ∀ a b c, U.r a (j K) → Internal.Get U a b c → U.r c (j K) := by
    refine pairInduction J.outer ?_ ?_
    · intro α i
      repeat' first | refine dparam _ _ | refine dGet J.outer _ _ _ | apply D.all | apply D.imp
    rintro a ih b c ha ⟨g,u,s⟩
    obtain ⟨v,w,rfl,r⟩ := s _ _ _ u
    obtain ⟨_,_,z,hz,e⟩ := U.pairs v w
    have d := trK _ (trK _ ha _ ((e z).mpr (.inr rfl)))
    rcases r with ⟨_,rfl⟩|⟨i,_,r⟩
    · exact d _ ((hz _).mpr (.inl rfl))
    exact (ih _ _ rfl).1 i _ (d _ ((hz _).mpr (.inr rfl))) ⟨g,r,s⟩
  obtain ⟨z,_,e⟩ := (J.members _ _).mp (aux _ _ _ ((J.mem _ _).mpr hx) h)
  exact ⟨_,e⟩

theorem inj (n m p) : Internal.Inj W n m p ↔ Internal.Inj U (j n) (j m) (j p) := by
  unfold Internal.Inj
  rw [nat J,nat J,vec J]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i hi
      obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
      obtain ⟨y,r,s⟩ := h x hx
      exact ⟨_,(get J _ _ _).mp r,(J.mem _ _).mpr s⟩
    intro h i hi
    obtain ⟨y,r,s⟩ := h _ ((J.mem _ _).mpr hi)
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp s
    exact ⟨_,(get J _ _ _).mpr r,hx⟩
  constructor
  · intro h a b c ha hb r s
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hb
    obtain ⟨z,rfl⟩ := getPre J r
    exact congrArg j (h x y z hx hy ((get J _ _ _).mpr r) ((get J _ _ _).mpr s))
  exact fun h a b c ha hb r s => j.injective (h _ _ _ ((J.mem _ _).mpr ha)
    ((J.mem _ _).mpr hb) ((get J _ _ _).mp r) ((get J _ _ _).mp s))

theorem matching (n p x z) : Internal.Match W n p x z ↔ Internal.Match U (j n) (j p) (j x) (j z) := by
  constructor
  · intro h i hi
    obtain ⟨a,ha,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨b,c,u,v,w⟩ := h _ ha
    exact ⟨_,_,(get J _ _ _).mp u,(get J _ _ _).mp v,(get J _ _ _).mp w⟩
  intro h i hi
  obtain ⟨b,c,u,v,w⟩ := h _ ((J.mem _ _).mpr hi)
  obtain ⟨b,rfl⟩ := getPre J u
  obtain ⟨c,rfl⟩ := getPre J v
  exact ⟨_,_,(get J _ _ _).mpr u,(get J _ _ _).mpr v,(get J _ _ _).mpr w⟩

theorem labs (n t) : Internal.labels W n t ↔ Internal.labels U (j n) (j t) := by
  unfold Internal.labels
  rw [vec J]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    obtain ⟨a,ha,rfl⟩ := (J.members _ _).mp hi
    simpa only [J.pair,num J] using (get J _ _ _).mp (h _ ha)
  intro h i hi
  apply (get J _ _ _).mpr
  rw [J.pair,num J]
  exact h _ ((J.mem _ _).mpr hi)

theorem elastic (n b) : Internal.Elastic W n b ↔ Internal.Elastic U (j n) (j b) := by
  unfold Internal.Elastic
  rw [← nat J]
  apply and_congr_right
  intro hn
  obtain ⟨a,ha⟩ := D01_09e1.labels J.ground hn
  constructor
  · rintro ⟨t,h,r⟩
    exact ⟨_,(labs J _ _).mp h,by simpa only [J.pair,num J] using (J.mem _ _).mpr r⟩
  rintro ⟨t,h,r⟩
  obtain rfl := (uniqueLabels J.outer ((nat J _).mp hn)).unique h ((labs J _ _).mp ha)
  exact ⟨a,ha,by apply (J.mem _ _).mp; simpa only [J.pair,num J] using r⟩

theorem lowerTest (n m p τ d κ b) : Internal.Lower W n m p τ d κ b ↔
    Internal.Lower U (j n) (j m) (j p) (j τ) (j d) (j κ) (j b) := by
  unfold Internal.Lower
  rw [J.mem,← inj J]
  refine and_congr_right fun _ => and_congr_right fun hp => ?_
  constructor
  · rintro ⟨t,h,r⟩
    exact ⟨_,(labs J _ _).mp h,by simpa only [Internal.pack,J.pair,num J] using (J.mem _ _).mpr r⟩
  rintro ⟨t,h,r⟩
  obtain ⟨a,ha⟩ := D01_09e1.labels J.ground hp.1
  obtain rfl := (uniqueLabels J.outer ((nat J _).mp hp.1)).unique h ((labs J _ _).mp ha)
  exact ⟨a,ha,by apply (J.mem _ _).mp; simpa only [Internal.pack,J.pair,num J] using r⟩

theorem tag {i : ℕ} {a : M} {y : N} (h : j a = U.pair (U.num i) y) :
    ∃ x, a = W.pair (W.num i) x ∧ j x = y := by
  obtain ⟨u,x,rfl,e,rfl⟩ := unpair J h
  obtain rfl := j.injective (e.trans (num J i).symm)
  exact ⟨_,rfl,rfl⟩

theorem free (n κ : M) (p l : Option M) (a b) : Internal.free W n κ p l a b ↔
    Internal.free U (j n) (j κ) (p.map j) (l.map j) (j a) (j b) := by
  unfold Internal.free
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨i,h,rfl,v,r,rfl⟩
      refine ⟨_,(J.mem _ _).mpr h,by rw [J.pair,num J],j v,?_,by rw [J.pair,num J]⟩
      cases p with
      | none => exact congrArg j r
      | some f => exact (get J _ _ _).mp r
    rintro ⟨i,h,e,v,r,s⟩
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp h
    obtain ⟨y,rfl,rfl⟩ := tag J s
    refine ⟨_,hx,j.injective (by rw [e,J.pair,num J]),y,?_,rfl⟩
    cases p with
    | none => exact j.injective r
    | some f => exact (get J _ _ _).mpr r
  · simp only [← num J,← J.pair,EmbeddingLike.apply_eq_iff_eq]
  · cases l <;> simp only [Option.map,Option.elim,← num J,← J.pair,EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨u,h,rfl,rfl⟩
    exact ⟨_,(rank J _ _).mp h,by rw [J.pair,num J],rfl⟩
  rintro ⟨u,h,e,r⟩
  obtain ⟨x,rfl,rfl⟩ := tag J e
  exact ⟨_,(rank J _ _).mpr h,rfl,j.injective r⟩

variable {P : M → M → Prop} {Q : N → N → Prop}

theorem term (d : Def₂ W.r P) (e : Def₂ U.r Q)
    (eq : ∀ a b, P a b ↔ Q (j a) (j b)) (s a b) :
    Internal.term W false P s a b ↔ Internal.term U false Q (j s) (j a) (j b) := by
  refine compare3 J (P := fun v x y => Internal.term W false P x v y)
    (Q := fun v x y => Internal.term U false Q x v y)
    (fun i k l => dTerm J.ground false d k i l) (fun i k l => dTerm J.outer false e k i l) ?_ a s b
  intro k K C a ih s b ha hs hb
  constructor
  · intro h
    rcases termStep J.ground h with ⟨rfl,r⟩|⟨x,y,rfl,⟨rfl,w⟩|⟨i,l,rfl,r,w⟩⟩
    · rw [num J]
      exact baseTerm ((eq _ _).mp r)
    · change b = W.num 0 at w
      subst b
      rw [J.pair,num J]
      exact deriveAtom fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    change b = W.pair (W.num 1) l at w
    subst b
    simp only [J.pair,num J]
    exact termPush J.outer _ (((ih _ _ rfl).1 _ _ (parts C ha).2 (parts C hs).2 (parts C hb).2).mp r)
  intro h
  rcases termStep J.outer h with ⟨u,r⟩|⟨x,y,u,r⟩
  · obtain rfl := j.injective (u.trans (num J 0).symm)
    exact baseTerm ((eq _ _).mpr r)
  obtain ⟨x,y,rfl,rfl,rfl⟩ := unpair J u
  rcases r with ⟨v,w⟩|⟨i,l,v,r,w⟩
  · exact deriveAtom fun _ => .inr ⟨_,_,rfl,.inl
      ⟨j.injective (v.trans (num J 0).symm),j.injective (w.trans (num J 0).symm)⟩⟩
  obtain ⟨i,rfl,rfl⟩ := tag J v
  obtain ⟨l,rfl,rfl⟩ := tag J (show j b = U.pair (U.num 1) l from w)
  exact termPush J.ground _ (((ih _ _ rfl).1 _ _ (parts C ha).2 (parts C hs).2 (parts C hb).2).mpr r)

theorem args (eq : ∀ a b, P a b ↔ Q (j a) (j b)) (n a b) :
    Internal.args W P n a b ↔ Internal.args U Q (j n) (j a) (j b) := by
  unfold Internal.args
  rw [vec J,vec J]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨y,z,u,v,w⟩ := h _ hx
    exact ⟨_,_,(get J _ _ _).mp u,(get J _ _ _).mp v,(eq _ _).mp w⟩
  intro h i hi
  obtain ⟨y,z,u,v,w⟩ := h _ ((J.mem _ _).mpr hi)
  obtain ⟨y,rfl⟩ := getPre J u
  obtain ⟨z,rfl⟩ := getPre J v
  exact ⟨_,_,(get J _ _ _).mpr u,(get J _ _ _).mpr v,(eq _ _).mpr w⟩

theorem tailPair {a b} {c : N} (h : j a = U.pair (j b) c) :
    ∃ x, a = W.pair b x ∧ j x = c := by
  obtain ⟨u,x,rfl,e,rfl⟩ := unpair J h
  obtain rfl := j.injective e
  exact ⟨_,rfl,rfl⟩

theorem atom (eq : ∀ a b, P a b ↔ Q (j a) (j b)) (a b) :
    Internal.atom W P a b ↔ Internal.atom U Q (j a) (j b) := by
  unfold Internal.atom
  refine or_congr (by simp only [← num J,EmbeddingLike.apply_eq_iff_eq]) (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨t,v,w,y,z,h,rfl,r,s,rfl⟩
      refine ⟨j t,_,_,_,_,?_,by simp only [J.pair],(eq _ _).mp r,(eq _ _).mp s,by simp only [J.pair]⟩
      simpa only [← num J,EmbeddingLike.apply_eq_iff_eq] using h
    rintro ⟨t,v,w,y,z,h,e,r,s,f⟩
    obtain ⟨t,c,rfl,rfl,u⟩ := unpair J e
    obtain ⟨v,w,rfl,rfl,rfl⟩ := unpair J u
    obtain ⟨d,rfl,l⟩ := tailPair J f
    obtain ⟨y,z,rfl,rfl,rfl⟩ := unpair J l
    exact ⟨_,_,_,_,_,by simpa only [← num J,EmbeddingLike.apply_eq_iff_eq] using h,
      rfl,(eq _ _).mpr r,(eq _ _).mpr s,rfl⟩
  · constructor
    · rintro ⟨i,k,p,v,w,x,y,z,u,h,rfl,r,s,g,rfl⟩
      exact ⟨_,_,_,_,_,_,_,_,_,(inj J _ _ _).mp h,by simp only [J.pair,num J],
        (eq _ _).mp r,(eq _ _).mp s,(args J eq _ _ _).mp g,by simp only [J.pair,num J]⟩
    rintro ⟨i,k,p,v,w,x,y,z,u,h,e,r,s,g,f⟩
    obtain ⟨c,rfl,e651⟩ := tag J e
    obtain ⟨i,c,rfl,rfl,e652⟩ := unpair J e651
    obtain ⟨k,c,rfl,rfl,e653⟩ := unpair J e652
    obtain ⟨p,c,rfl,rfl,e654⟩ := unpair J e653
    obtain ⟨v,c,rfl,rfl,e655⟩ := unpair J e654
    obtain ⟨w,x,rfl,rfl,rfl⟩ := unpair J e655
    obtain ⟨d,rfl,f657⟩ := tag J f
    obtain ⟨d,rfl,f658⟩ := tailPair J f657
    obtain ⟨d,rfl,f659⟩ := tailPair J f658
    obtain ⟨d,rfl,f660⟩ := tailPair J f659
    obtain ⟨y,d,rfl,rfl,f661⟩ := unpair J f660
    obtain ⟨z,u,rfl,rfl,rfl⟩ := unpair J f661
    exact ⟨_,_,_,_,_,_,_,_,_,(inj J _ _ _).mpr h,rfl,(eq _ _).mpr r,
      (eq _ _).mpr s,(args J eq _ _ _).mpr g,rfl⟩
  constructor
  · rintro ⟨i,v,w,x,y,z,u,h,rfl,r,s,g,rfl⟩
    exact ⟨_,_,_,_,_,_,_,(nat J _).mp h,by simp only [J.pair,num J],
      (eq _ _).mp r,(eq _ _).mp s,(args J eq _ _ _).mp g,by simp only [J.pair,num J]⟩
  rintro ⟨i,v,w,x,y,z,u,h,e,r,s,g,f⟩
  obtain ⟨c,rfl,e670⟩ := tag J e
  obtain ⟨i,c,rfl,rfl,e671⟩ := unpair J e670
  obtain ⟨v,c,rfl,rfl,e672⟩ := unpair J e671
  obtain ⟨w,x,rfl,rfl,rfl⟩ := unpair J e672
  obtain ⟨d,rfl,f674⟩ := tag J f
  obtain ⟨d,rfl,f675⟩ := tailPair J f674
  obtain ⟨y,d,rfl,rfl,f676⟩ := unpair J f675
  obtain ⟨z,u,rfl,rfl,rfl⟩ := unpair J f676
  exact ⟨_,_,_,_,_,_,_,(nat J _).mpr h,rfl,(eq _ _).mpr r,(eq _ _).mpr s,(args J eq _ _ _).mpr g,rfl⟩

theorem ren (d : Def₂ W.r P) (e : Def₂ U.r Q)
    (eq : ∀ a b, P a b ↔ Q (j a) (j b)) (s a b) :
    Ren W P s a b ↔ Ren U Q (j s) (j a) (j b) := by
  refine compare3 J (P := fun a s b => Ren W P s a b) (Q := fun a s b => Ren U Q s a b)
    (fun i k l => dRen J.ground d k i l) (fun i k l => dRen J.outer e k i l) ?_ a s b
  intro k K C a ih s b ha hs hb
  change Ren W P s a b ↔ Ren U Q (j s) (j a) (j b)
  rw [renEq J.ground,renEq J.outer]
  unfold RenStep
  refine or_congr (atom J (term J d e eq s) _ _) (or_congr ?_ ?_)
  · constructor
    · rintro ⟨x,y,z,w,rfl,rfl,u,v⟩
      obtain ⟨l,r⟩ := (ih _ _ rfl).2 _ _ rfl
      obtain ⟨hx,hy⟩ := parts C (parts C ha).2
      obtain ⟨hz,hw⟩ := parts C (parts C hb).2
      exact ⟨_,_,_,_,by simp only [J.pair,num J],by simp only [J.pair,num J],
        (l _ _ hx hs hz).mp u,(r _ _ hy hs hw).mp v⟩
    rintro ⟨x,y,z,w,h,g,u,v⟩
    obtain ⟨a,rfl,h1⟩ := tag J h
    obtain ⟨x,y,rfl,rfl,rfl⟩ := unpair J h1
    obtain ⟨b,rfl,g1⟩ := tag J g
    obtain ⟨z,w,rfl,rfl,rfl⟩ := unpair J g1
    obtain ⟨l,r⟩ := (ih _ _ rfl).2 _ _ rfl
    obtain ⟨hx,hy⟩ := parts C (parts C ha).2
    obtain ⟨hz,hw⟩ := parts C (parts C hb).2
    exact ⟨_,_,_,_,rfl,rfl,(l _ _ hx hs hz).mpr u,(r _ _ hy hs hw).mpr v⟩
  have stack := C.pair (C.nat (numNat J.ground 0)) hs
  constructor
  · rintro ⟨x,y,rfl,rfl,u⟩
    refine ⟨j x,j y,by rw [J.pair,num J],by rw [J.pair,num J],?_⟩
    simpa only [J.pair,num J] using ((ih _ _ rfl).1 _ _ (parts C ha).2 stack (parts C hb).2).mp u
  rintro ⟨x,y,h,g,u⟩
  obtain ⟨x,rfl,rfl⟩ := tag J h
  obtain ⟨y,rfl,rfl⟩ := tag J g
  exact ⟨_,_,rfl,rfl,((ih _ _ rfl).1 _ _ (parts C ha).2 stack (parts C hb).2).mpr
    (by rw [J.pair,num J]; exact u)⟩

theorem rename (n κ : M) (p l : Option M) (c d) :
    Internal.rename W n κ p l c d ↔ Internal.rename U (j n) (j κ) (p.map j) (l.map j) (j c) (j d) := by
  have h := ren J (dFree J.ground _ _ _ _) (dFree J.outer _ _ _ _)
    (free J n κ p l) (W.num 0) c d
  rw [num J] at h
  exact h

theorem record (n κ b) : Internal.Record W n κ b ↔ Internal.Record U (j n) (j κ) (j b) := by
  unfold Internal.Record
  rw [nat J,domain J]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hy
    exact (rename J _ _ none none _ _).mp (h x hx)
  exact fun h x hx => (rename J _ _ none none _ _).mpr (h _ ((J.mem _ _).mpr hx))

theorem renMem (n κ : M) (p l : Option M) (c b) :
    (∃ d, Internal.rename W n κ p l c d ∧ W.r d b) ↔
    ∃ d, Internal.rename U (j n) (j κ) (p.map j) (l.map j) (j c) d ∧ U.r d (j b) := by
  constructor
  · rintro ⟨d,r,h⟩
    exact ⟨_,(rename J _ _ _ _ _ _).mp r,(J.mem _ _).mpr h⟩
  rintro ⟨y,r,h⟩
  obtain ⟨d,hd,rfl⟩ := (J.members _ _).mp h
  exact ⟨_,(rename J _ _ _ _ _ _).mpr r,hd⟩

theorem compareSet {S : Set M} {T : Set N} (eq : ∀ c, c ∈ S ↔ j c ∈ T)
    (common : ∀ y, inV U y (j κ) → ∃ x, j x = y) (hk : Domain W κ)
    (hn : Internal.NatCode W n) (ok : ∀ y, y ∈ T → Internal.legal U (j n) (j κ) y) :
    j '' S = T := by
  ext y
  constructor
  · rintro ⟨c,h,rfl⟩
    exact (eq _).mp h
  intro h
  obtain ⟨K,C⟩ := closedLevel J.outer ((domain J _).mp hk)
  obtain ⟨x,rfl⟩ := common y ((C.level _).mpr (legalBound J.outer C ((nat J _).mp hn) (ok y h)))
  exact ⟨_,(eq _).mpr h,rfl⟩

theorem slots (hb : Internal.Record W m κ b) (common : ∀ y, inV U y (j κ) → ∃ x, j x = y)
    (hp : Internal.Inj W n m p) :
    j '' Internal.slots W n m p κ b = Internal.slots U (j n) (j m) (j p) (j κ) (j b) := by
  refine compareSet J ?_ common hb.2.1 hp.1 fun _ h => slotLegal J.outer ((inj J _ _ _).mp hp) h
  intro c
  exact and_congr (inj J _ _ _) (renMem J n κ (some p) none c b)

theorem project (hb : Internal.Record W m κ b) (common : ∀ y, inV U y (j κ) → ∃ x, j x = y)
    (hl : Domain W l) (lt : W.r l κ ∨ l = κ) :
    j '' Internal.pr W l m κ b = Internal.pr U (j l) (j m) (j κ) (j b) := by
  have sub : ∀ y, inV U y (j l) → ∃ x, j x = y := by
    intro y h
    apply common
    rcases lt with t|rfl
    · exact inVMono J.outer ((domain J _).mp hb.2.1).1 ((J.mem _ _).mpr t) h
    exact h
  refine compareSet J ?_ sub hl hb.1 fun _ h => prLegal J.outer ((record J _ _ _).mp hb) h
  intro c
  exact and_congr (domain J _) (or_congr (and_congr j.injective.eq_iff.symm (J.mem _ _).symm)
    (and_congr (J.mem _ _).symm (renMem J m l none (some l) c b)))

theorem initial (n m p) : initialSlots W n m p ↔ initialSlots U (j n) (j m) (j p) := by
  refine and_congr (inj J _ _ _) ⟨?_,?_⟩
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hy
    exact (get J _ _ _).mp (h _ hx)
  exact fun h x hx => (get J _ _ _).mpr (h _ ((J.mem _ _).mpr hx))

theorem flatIff (hb : Internal.Record W m κ b) (common : ∀ y, inV U y (j κ) → ∃ x, j x = y)
    (n d) : flat W m κ b n d ↔ flat U (j m) (j κ) (j b) (j n) (j d) := by
  have image : j '' {c | W.r c d} = {c | U.r c (j d)} := Set.ext fun _ => (J.members _ _).symm
  constructor
  · rintro ⟨s,p,hp,e⟩
    refine ⟨(succ J _ _).mp s,_,(initial J _ _ _).mp hp,?_⟩
    rw [← image,e,slots J hb common hp.1]
  rintro ⟨s,p,hp,e⟩
  obtain ⟨K,C⟩ := closedLevel J.outer ((domain J _).mp hb.2.1)
  have small : U.r p K := by
    refine vecBound J.outer C hp.1.1 hp.1.2.2.1 ?_
    intro i hi
    exact ⟨_,hp.2 _ hi,C.trans _ (C.nat hp.1.1) _ hi⟩
  obtain ⟨q,rfl⟩ := common p ((C.level _).mpr small)
  have hq := (initial J _ _ _).mpr hp
  refine ⟨(succ J _ _).mpr s,q,hq,?_⟩
  rw [← image,← slots J hb common hq.1] at e
  ext c
  have h := Set.ext_iff.mp e (j c)
  simpa only [Set.mem_image,EmbeddingLike.apply_eq_iff_eq,exists_eq_right] using h

theorem transfer : Transfer W U j where
  nat := nat J
  vec := vec J
  get := get J
  inj := inj J
  labels := labs J
  matching := matching J
  rank := rank J
  domain := domain J
  pack := by intros; simp only [Internal.pack,J.pair]
  rename := rename J
  record := record J
  elastic := elastic J
  lower := lowerTest J
  common := fun _ _ _ hb h => ⟨fun _ _ => slots J hb h,fun _ => project J hb h,flatIff J hb h⟩

omit J in
theorem tests : Expected.tests.{u,v} := by
  refine ⟨D01_09e1.available,D01_09c2.ranks,D01_09c2.lowerInternal,D01_09c2.subtuple,
    D01_09c2.projection,?_⟩
  intro M _ W Z
  refine ⟨localTests Z,?_⟩
  intro N _ U Y j h
  exact transfer ⟨fun _ r => Z _ (.inr r),fun _ r => Y _ (.inr r),h⟩

end PC2D1.FND06.InternalRecordTests
