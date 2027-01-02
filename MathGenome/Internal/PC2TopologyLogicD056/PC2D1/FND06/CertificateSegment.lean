import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CertificateSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CertificateCollapse

namespace PC2D1.FND06.CertificateSegment
open LevelCertificates LevelCertificates.Birth LevelCertificates.Certificate
open LevelCertificates.TruthBits CertificateCollapse JointFoundations.FND02

variable {w r : RealCode} {f : ℕ → V} {R : V → V → Prop} {T : Answers}
  {n x y c : ℕ} {v : Env}

private theorem legalEq (C : Copy w f) (hn : dom w n) :
    legal w n c v ↔ admissible (dom w) f (f n) c v :=
  and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    imp_congr_right fun _ => and_congr_right fun hb => edge_iff C hb hn))

private theorem secEq (C : Copy w f) (sec : sections w T)
    (tr : ∀ i, dom w i → ∀ a u k h, T i a u k h ↔ setTruth (dom w) f r (f i) a u k h)
    (hn : dom w n) (hy : dom w y) (k u) :
    sectionBit w n y k u ↔ admissible (dom w) f (f n) k u ∧
      definedSet (dom w) f r (f n) k u = f y := by
  rw [sec _ _ _ _ hn hy, ← legalEq C hn]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
  suffices h : (∀ a, dom w a → (edge w a y ↔ edge w a n ∧ T n a u k [])) ↔
      definedSet (dom w) f r (f n) k u = f y by
    simp only [h, and_assoc, member]
  constructor
  · intro h
    apply ZFSet.ext
    intro X
    rw [definedSet,ZFSet.mem_range,C.image _ hy]
    constructor
    · rintro ⟨⟨a,ha,e,t⟩,rfl⟩
      exact ⟨a,⟨ha,(h a ha).mpr ⟨(edge_iff C ha hn).mpr e,(tr n hn _ _ _ _).mpr t⟩⟩,rfl⟩
    · rintro ⟨a,⟨ha,e⟩,rfl⟩
      obtain ⟨m,t⟩ := (h a ha).mp e
      exact ⟨⟨a,ha,(edge_iff C ha hn).mp m,(tr n hn _ _ _ _).mp t⟩,rfl⟩
  intro h a ha
  rw [edge_iff C ha hy,← h,definedSet,ZFSet.mem_range,edge_iff C ha hn,tr n hn]
  constructor
  · rintro ⟨⟨b,hb,m,t⟩,e⟩
    have : b = a := C.inj hb ha e
    subst b
    exact ⟨m,t⟩
  · exact fun h => ⟨⟨a,ha,h⟩,rfl⟩

private theorem preEq (C : Copy w f)
    (ord : ∀ a b, dom w a → dom w b → (lt w a b ↔ R (f a) (f b)))
    (hn : dom w n) {k l u} (hv : admissible (dom w) f (f n) k v)
    (hu : admissible (dom w) f (f n) l u) :
    precedes (below w n) k v l u ↔
    precedes (fun a b => f a ∈ f n ∧ f b ∈ f n ∧ R (f a) (f b)) k v l u := by
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun i => exists_congr fun hi => exists_congr fun hj => and_congr Iff.rfl ?_))))
  have a := (hv.2.2 _ (List.getElem_mem hi)).1
  have b := (hu.2.2 _ (List.getElem_mem hj)).1
  exact and_congr (edge_iff C a hn) (and_congr (edge_iff C b hn) (ord _ _ a b))

theorem segmentSound : Expected.sound := by
  intro r z hz
  obtain ⟨f,C,pred,tr⟩ := collapseTruth r z hz
  obtain ⟨_,recL,_,chk,_,sec⟩ := hz.1
  let w := page z 0
  let R : V → V → Prop := fun X Y => ∃ a b, dom w a ∧ dom w b ∧ f a = X ∧ f b = Y ∧ lt w a b
  have ord (a b) (ha : dom w a) (hb : dom w b) : lt w a b ↔ R (f a) (f b) := by
    refine ⟨fun t => ⟨a,b,ha,hb,rfl,rfl,t⟩,?_⟩
    rintro ⟨i,j,hi,hj,e,g,t⟩
    rwa [C.inj hi ha e,C.inj hj hb g] at t
  refine ⟨f,R,C,⟨?_,?_⟩,ord,pred,tr⟩
  · intro j n hn lim X
    rw [C.image _ hn.2.1]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨k,s,t,hs,m⟩ := (recL.1 j n hn lim x).mp hx
      exact ⟨k,s,t,hs,(edge_iff C m.1 hs.2.1).mp m.2⟩
    · rintro ⟨k,s,t,hs,h⟩
      obtain ⟨x,hx,rfl⟩ := (C.image _ hs.2.1 _).mp h
      exact ⟨x,(recL.1 j n hn lim x).mpr ⟨k,s,t,hs,hx⟩,rfl⟩
  intro j l n d hn hd nxt
  obtain ⟨allY,allC⟩ := recL.2 _ _ _ _ hn hd nxt
  have se := fun {a} (ha : dom w a) => secEq C sec tr hn.2.1 ha
  constructor
  · intro Y
    rw [C.image _ hd.2.1]
    constructor
    · rintro ⟨a,⟨ha,e⟩,rfl⟩
      obtain ⟨k,u,h⟩ := (allY a ha).mp e
      exact ⟨k,u,(se ha k u).mp h⟩
    · rintro ⟨k,u,h,rfl⟩
      obtain ⟨a,m,s⟩ := allC k u ((legalEq C hn.2.1).mpr h)
      exact ⟨a,m,((se m.1 k u).mp s).2.symm⟩
  intro X Y hX hY
  obtain ⟨x,⟨hx,ex⟩,rfl⟩ := (C.image _ hd.2.1 _).mp hX
  obtain ⟨y,⟨hy,ey⟩,rfl⟩ := (C.image _ hd.2.1 _).mp hY
  have mi {a} (ha : dom w a) (k u) : minimal w n a k u ↔
      leastData (dom w) f r R (f n) (f a) k u := by
    unfold minimal leastData
    rw [se ha, and_assoc]
    refine and_congr_right fun h => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun v => ?_
    rw [se ha, and_imp]
    exact imp_congr_right fun g => imp_congr_right fun _ => not_congr (preEq C ord hn.2.1 g h)
  have b := chk j l n d hn.1.1 hd.1.1 hn.2.1 hd.2.1 hn.1.2 hd.1.2 nxt hn.2.2 hd.2.2
    x y hx hy ex ey
  have eq : x = y ↔ f x = f y := ⟨congrArg f,fun h => C.inj hx hy h⟩
  refine ((ord x y hx hy).symm.trans b).trans ?_
  unfold advance compareNew
  rw [edge_iff C hx hn.2.1, edge_iff C hy hn.2.1,ord x y hx hy,eq]
  refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun k => exists_congr fun v => exists_congr fun i => exists_congr fun u => ?_))))
  rw [mi hx, mi hy]
  exact and_congr_right fun a => and_congr_right fun b => preEq C ord hn.2.1 a.1 b.1

private def memCode := Codes.node 1 (Nat.pair 0 0) (Nat.pair 0 1)

private theorem memValid : Codes.valid true 0 memCode ∧
    ¬ 2 < Codes.run .width 0 0 memCode := by
  unfold Codes.valid
  exact ⟨⟨by decide +kernel, by decide +kernel, .inl rfl⟩, by decide +kernel⟩

private theorem memEval (a b : ℕ) (ha : dom w a) (hb : dom w b) (N : V) :
    setTruth (dom w) f r N a [b] memCode [] ↔ f a ∈ f b := by
  have lk (i d : ℕ) : lookup a [b] [] (Nat.pair 0 i) d ↔
      [a,b].getD i a = d := by
    simp [lookup,Nat.pair_eq_pair]
  rw [setTruth]
  constructor
  · rintro ⟨_,t,x,y,e,h⟩
    simp only [memCode,Codes.node,Nat.succ.injEq,Nat.pair_eq_pair] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    unfold setClause at h
    simp only [lk, List.getD, List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some, Nat.reduceEqDiff, false_and,or_false,true_and] at h
    obtain ⟨i,j,_,_,rfl,rfl,m⟩ := h
    exact m.resolve_left id
  · exact fun m => ⟨memValid.1,1,Nat.pair 0 0,Nat.pair 0 1,rfl,
      .inl ⟨a,b,ha,hb,(lk 0 a).mpr rfl,(lk 1 b).mpr rfl,.inr ⟨rfl,m⟩⟩⟩

private def TransitiveSet (N : V) := ∀ X ∈ N, ∀ Y ∈ X, Y ∈ N

private theorem old (C : Copy w f) (hn : dom w n) (ht : TransitiveSet (f n))
    {X : V} (hx : X ∈ f n) :
    ∃ k v, admissible (dom w) f (f n) k v ∧ definedSet (dom w) f r (f n) k v = X := by
  obtain ⟨b,hb,rfl⟩ := (C.image _ hn _).mp hx
  refine ⟨memCode,[b],⟨memValid.1,memValid.2,?_⟩,?_⟩
  · simpa using And.intro hb.1 hx
  apply ZFSet.ext
  intro Y
  rw [definedSet,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,ha,_,m⟩,rfl⟩
    exact (memEval _ _ ha hb.1 _).mp m
  · intro m
    obtain ⟨a,ha,rfl⟩ := (C.image _ hb.1 _).mp m
    exact ⟨⟨a,ha.1,ht _ hx _ m,(memEval _ _ ha.1 hb.1 _).mpr m⟩,rfl⟩

private theorem diffCons {S : Rel} {a b : ℕ} {u : Env} :
    FirstDifference S (a::v) (b::u) ↔ S a b ∨ a = b ∧ FirstDifference S v u := by
  constructor
  · rintro ⟨i,hi,hj,h,e⟩
    cases i with
    | zero => exact .inl e
    | succ i =>
      exact .inr ⟨h 0 (Nat.zero_lt_succ _),i,Nat.lt_of_succ_lt_succ hi,
        Nat.lt_of_succ_lt_succ hj,fun j l => h (j+1) (Nat.succ_lt_succ l),e⟩
  · rintro (e|⟨rfl,i,hi,hj,h,e⟩)
    · exact ⟨0,by simp,by simp,fun j l => False.elim (Nat.not_lt_zero j l),e⟩
    · refine ⟨i+1,Nat.succ_lt_succ hi,Nat.succ_lt_succ hj,?_,e⟩
      rintro (_|j) l
      · rfl
      · exact h j (Nat.lt_of_succ_lt_succ l)

private theorem vectors {D : ℕ → Prop} {S : Rel} (hs : Ordered D S) (m : ℕ) :
    Ordered (fun v : Env => v.length = m ∧ ∀ a ∈ v, D a) (FirstDifference S) := by
  induction m with
  | zero =>
    rintro P ⟨v,⟨h,hv⟩,p⟩
    obtain rfl := List.length_eq_zero_iff.mp h
    refine ⟨[],⟨rfl,hv⟩,p,?_⟩
    rintro u ⟨hu,_⟩ _
    obtain rfl := List.length_eq_zero_iff.mp hu
    simp [FirstDifference]
  | succ m ih =>
    rintro P ⟨_|⟨a,v⟩,⟨h,hv⟩,p⟩
    · simp at h
    let Q := fun b => ∃ u : Env, (u.length = m ∧ ∀ i ∈ u, D i) ∧ P (b::u)
    obtain ⟨b,hb,q,first⟩ := hs Q ⟨a,hv a (by simp),v,
      ⟨Nat.succ.inj h,fun i hi => hv i (List.mem_cons_of_mem _ hi)⟩,p⟩
    obtain ⟨u,⟨hu,du⟩,pu,tail⟩ := ih (fun t => P (b::t)) q
    refine ⟨b::u,⟨by simp [hu],by simpa [hb] using du⟩,pu,?_⟩
    rintro (_|⟨d,t⟩) ⟨ht,dt⟩ pt
    · simp at ht
    have g : t.length = m ∧ ∀ i ∈ t, D i :=
      ⟨Nat.succ.inj ht,fun i hi => dt i (List.mem_cons_of_mem _ hi)⟩
    obtain ⟨no,yes⟩ := first d (dt d (by simp)) ⟨t,g,pt⟩
    rw [diffCons,diffCons]
    by_cases e : b = d
    · subst d
      obtain ⟨nt,yt⟩ := tail t g pt
      exact ⟨fun h => h.elim no (fun j => nt j.2),
        fun ne => .inr ⟨rfl,yt (fun he => ne (congrArg _ he))⟩⟩
    exact ⟨fun h => h.elim no (fun j => e j.1.symm),fun _ => .inl (yes e)⟩

private abbrev relAt (f : ℕ → V) (R : V → V → Prop) (N : V) : Rel :=
  fun a b => f a ∈ N ∧ f b ∈ N ∧ R (f a) (f b)

private theorem dataMin (C : Copy w f) {N : V} (o : Ordered (fun X : V => X ∈ N) R)
    (P : ℕ → Env → Prop) (ex : ∃ k v, admissible (dom w) f N k v ∧ P k v) :
    ∃ k v, admissible (dom w) f N k v ∧ P k v ∧
      ∀ l u, admissible (dom w) f N l u → P l u →
        ¬ precedes (relAt f R N) l u k v ∧ (k ≠ l ∨ v ≠ u → precedes (relAt f R N) k v l u) := by
  classical
  let D := fun a => dom w a ∧ f a ∈ N
  have base : Ordered D (relAt f R N) := by
    rintro Q ⟨a,ha,p⟩
    obtain ⟨_,_,⟨b,hb,q,rfl⟩,h⟩ := o (fun X => ∃ b, D b ∧ Q b ∧ f b = X)
      ⟨f a,ha.2,a,ha,p,rfl⟩
    refine ⟨b,hb,q,fun d hd t => ?_⟩
    obtain ⟨no,yes⟩ := h (f d) hd.2 ⟨d,hd,t,rfl⟩
    exact ⟨fun e => no e.2.2,fun e => ⟨hb.2,hd.2,yes (fun g => e (C.inj hb.1 hd.1 g))⟩⟩
  let k := Nat.find ex
  obtain ⟨v,hv,pv⟩ := Nat.find_spec ex
  have em : ∃ m, ∃ u : Env, u.length = m ∧ admissible (dom w) f N k u ∧ P k u :=
    ⟨v.length,v,rfl,hv,pv⟩
  obtain ⟨u,h,hu,pu⟩ := Nat.find_spec em
  obtain ⟨s,⟨hs,_⟩,⟨g,p⟩,first⟩ := vectors base (Nat.find em)
    (fun t => admissible (dom w) f N k t ∧ P k t) ⟨u,⟨h,hu.2.2⟩,hu,pu⟩
  refine ⟨k,s,g,p,fun l t ht pt => ?_⟩
  have kl : k ≤ l := Nat.find_min' ex ⟨t,ht,pt⟩
  unfold precedes
  rcases kl.eq_or_lt with rfl|lt
  · have ml := Nat.find_min' em (show ∃ u : Env, u.length = t.length ∧
        admissible (dom w) f N k u ∧ P k u from ⟨t,rfl,ht,pt⟩)
    rcases ml.eq_or_lt with e|lt
    · obtain ⟨no,yes⟩ := first t ⟨e.symm,ht.2.2⟩ ⟨ht,pt⟩
      simpa [hs,e,no] using yes
    · simp [hs,lt,lt.ne,lt.ne',not_lt_of_ge lt.le]
  · simp [lt,lt.ne,lt.ne',not_lt_of_ge lt.le]

private def Initial (R : V → V → Prop) (A B : V) :=
  ∀ X ∈ A, X ∈ B ∧ ∀ Y ∈ B, Y ∉ A → R X Y ∧ ¬ R Y X

private theorem Initial.comp {A B F : V} (h : Initial R A B) (g : Initial R B F) :
    Initial R A F := by
  intro X hx
  obtain ⟨m,p⟩ := h X hx
  refine ⟨(g X m).1,fun Y hy e => ?_⟩
  by_cases t : Y ∈ B
  · exact p Y t e
  · exact (g X m).2 Y hy t

private def Good (R : V → V → Prop) (N : V) :=
  TransitiveSet N ∧ Ordered (fun X : V => X ∈ N) R

private theorem successor (C : Copy w f) (s : Certificate.Segment (dom w) f r w R)
    {j l d} (hn : stage w j n) (hd : stage w l d) (nxt : Birth.next w j l)
    (g : Good R (f n)) :
    Initial R (f n) (f d) ∧ Good R (f d) ∧
    ∀ X ∈ f d, ∃ c v, leastData (dom w) f r R (f n) X c v := by
  classical
  obtain ⟨sets,cmp⟩ := s.2 j l n d hn hd nxt
  have ini : Initial R (f n) (f d) := by
    intro X hx
    have h := (sets X).mpr (old C hn.2.1 g.1 hx)
    refine ⟨h,fun Y hy e => ⟨(cmp X Y h hy).mpr (.inl ⟨hx,.inl e⟩),?_⟩⟩
    intro t
    exact ((cmp Y X hy h).mp t).elim (fun a => e a.1) (fun a => a.2.1 hx)
  have least (X) (hx : X ∈ f d) : ∃ c v, leastData (dom w) f r R (f n) X c v := by
    obtain ⟨c,v,a,b,t⟩ := dataMin C g.2
      (fun k u => definedSet (dom w) f r (f n) k u = X) ((sets X).mp hx)
    exact ⟨c,v,a,b,fun i u h e => (t i u h e).1⟩
  refine ⟨ini,⟨?_,?_⟩,least⟩
  · intro X hx Y hy
    obtain ⟨c,v,_,rfl⟩ := (sets X).mp hx
    rw [definedSet,ZFSet.mem_range] at hy
    obtain ⟨⟨b,_,m,_⟩,rfl⟩ := hy
    exact (ini _ m).1
  intro P ex
  by_cases older : ∃ X ∈ f n, P X
  · obtain ⟨X,hx,p,h⟩ := g.2 P older
    refine ⟨X,(ini X hx).1,p,fun Y hy q => ?_⟩
    by_cases e : Y ∈ f n
    · exact h Y e q
    obtain ⟨a,b⟩ := (ini X hx).2 Y hy e
    exact ⟨b,fun _ => a⟩
  have fresh {X} (p : P X) : X ∉ f n := fun m => older ⟨X,m,p⟩
  let F := definedSet (dom w) f r (f n)
  obtain ⟨Z,hz,pz⟩ := ex
  obtain ⟨i,t,a,e⟩ := (sets Z).mp hz
  obtain ⟨k,v,hk,p,h⟩ := dataMin C g.2 (fun c u => P (F c u))
    ⟨i,t,a,show P (F i t) from Eq.mpr (congrArg P e) pz⟩
  have hx := (sets (F k v)).mpr ⟨k,v,hk,rfl⟩
  have lx : leastData (dom w) f r R (f n) (F k v) k v :=
    ⟨hk,rfl,fun c u hc eq => (h c u hc (Eq.mpr (congrArg P eq) p)).1⟩
  refine ⟨F k v,hx,p,fun Y hy q => ⟨?_,?_⟩⟩
  · intro t
    rcases (cmp Y _ hy hx).mp t with oldY|⟨_,_,_,b,u,c,s',ly,ls,before⟩
    · exact fresh q oldY.1
    have m := h c s' ls.1 (Eq.mpr (congrArg P ls.2.1) p)
    by_cases diff : k ≠ c ∨ v ≠ s'
    · exact ls.2.2 k v hk rfl (m.2 diff)
    push Not at diff
    obtain ⟨rfl,rfl⟩ := diff
    exact (h b u ly.1 (Eq.mpr (congrArg P ly.2.1) q)).1 before
  · intro ne
    obtain ⟨b,u,ly⟩ := least Y hy
    refine (cmp _ _ hx hy).mpr (.inr ⟨fresh p,fresh q,ne,k,v,b,u,lx,ly,
      (h b u ly.1 (Eq.mpr (congrArg P ly.2.1) q)).2 ?_⟩)
    by_contra! eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ne ly.2.1

private def Coherent (w : RealCode) (f : ℕ → V) (R : V → V → Prop) (j n : ℕ) :=
  Good R (f n) ∧ ∀ k s, time w k j → stage w k s → Initial R (f s) (f n)

private theorem unionOrder (sh : shape w) (J : ℕ → Prop) (D : V → Prop)
    (cover : ∀ X, D X ↔ ∃ j n, J j ∧ stage w j n ∧ X ∈ f n)
    (levels : ∀ j n, J j → stage w j n → Coherent w f R j n) :
    Ordered D R ∧ ∀ j n, J j → stage w j n → ∀ X ∈ f n,
      D X ∧ ∀ Y, D Y → Y ∉ f n → R X Y ∧ ¬ R Y X := by
  obtain ⟨_,_,tri,_,_,_,uniq,_⟩ := sh
  have ini (j n) (hj : J j) (hn : stage w j n) (X) (hx : X ∈ f n) :
      D X ∧ ∀ Y, D Y → Y ∉ f n → R X Y ∧ ¬ R Y X := by
    refine ⟨(cover X).mpr ⟨j,n,hj,hn,hx⟩,fun Y hy e => ?_⟩
    obtain ⟨l,d,hl,hd,m⟩ := (cover Y).mp hy
    rcases tri j l hn.1 hd.1 with rfl|a|a
    · obtain rfl := uniq j n d hn hd
      exact (e m).elim
    · exact ((levels l d hl hd).2 j n ⟨hn.1,hd.1,a⟩ hn X hx).2 Y m e
    · exact (e (((levels j n hj hn).2 l d ⟨hd.1,hn.1,a⟩ hd Y m).1)).elim
  refine ⟨?_,ini⟩
  rintro P ⟨Z,hz,pz⟩
  obtain ⟨j,n,hj,hn,m⟩ := (cover Z).mp hz
  obtain ⟨X,hx,p,h⟩ := (levels j n hj hn).1.2 P ⟨Z,m,pz⟩
  obtain ⟨t,g⟩ := ini j n hj hn X hx
  refine ⟨X,t,p,fun Y hy q => ?_⟩
  by_cases b : Y ∈ f n
  · exact h Y b q
  · exact ⟨(g Y hy b).2,fun _ => (g Y hy b).1⟩

theorem hierarchy : Expected.hierarchy := by
  intro w r f R sh wf C seg
  have ord := indexOrdinal w f sh C
  have ⟨existsLevel,unique,cover⟩ := sh.2.2.2.2.2
  have exhaust (X : V) : (∃ x, dom w x ∧ f x = X) ↔ ∃ j n, stage w j n ∧ X ∈ f n := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,n,hn,e⟩ := cover x hx
      exact ⟨j,n,hn,(edge_iff C hx hn.2.1).mp e⟩
    · rintro ⟨j,n,hn,h⟩
      obtain ⟨x,hx,e⟩ := (C.image n hn.2.1 _).mp h
      exact ⟨x,hx.1,e⟩
  have levels (j) : ∀ n, stage w j n → Coherent w f R j n := by
    induction j using wf.induction with
    | h j ih =>
      intro n hn
      by_cases succ : ∃ k, index w k ∧ Birth.next w k j
      · obtain ⟨k,hk,nxt⟩ := succ
        obtain ⟨d,hd⟩ := existsLevel k hk
        have t : time w k j := ⟨hk,hn.1,(nxt k hk.1).mpr (.inr rfl)⟩
        have g := ih k t d hd
        obtain ⟨ini,good,_⟩ := successor C seg hd hn nxt g.1
        refine ⟨good,fun l s lt hs => ?_⟩
        rcases (nxt l hs.1.1).mp lt.2.2 with e|rfl
        · exact Initial.comp (g.2 l s ⟨hs.1,hk,e⟩ hs) ini
        · obtain rfl := unique _ _ _ hd hs
          exact ini
      · have lim := seg.1 j n hn succ
        obtain ⟨o,ini⟩ := unionOrder sh (fun k => time w k j) (fun X => X ∈ f n)
          lim (fun k d t => ih k t d)
        refine ⟨⟨?_,o⟩,ini⟩
        intro X hx Y hy
        obtain ⟨k,d,t,hd,m⟩ := (lim X).mp hx
        exact (lim Y).mpr ⟨k,d,t,hd,(ih k t d hd).1.1 X m Y hy⟩
  refine ⟨ord,exhaust,fun j n hn => ?_,?_,?_⟩
  · exact ⟨(levels j n hn).1.1,(levels j n hn).1.2,(levels j n hn).2⟩
  · exact (unionOrder sh (fun _ => True) (fun X => ∃ x, dom w x ∧ f x = X)
      (fun X => by simpa using exhaust X) (fun j n _ => levels j n)).1
  · intro j l n d hn hd nxt X hx _
    exact (successor C seg hn hd nxt (levels j n hn).1).2.2 X hx

theorem Ordered.isWellOrder {α : Type*} {D : α → Prop} {S : α → α → Prop}
    (h : Ordered D S) : IsWellOrder (Subtype D) (fun a b => S a.val b.val) := by
  refine { trichotomous := ?_, wf := WellFounded.wellFounded_iff_has_min.mpr ?_ }
  · intro a b ab ba
    obtain ⟨x,_,e,m⟩ := h (fun x => x = a.val ∨ x = b.val) ⟨a.val,a.property,.inl rfl⟩
    apply Subtype.ext
    by_contra ne
    rcases e with rfl | rfl
    · exact ab ((m b.val b.property (.inr rfl)).2 ne)
    · exact ba ((m a.val a.property (.inl rfl)).2 (Ne.symm ne))
  · rintro s ⟨a,ha⟩
    obtain ⟨_,_,⟨b,hb,rfl⟩,m⟩ := h (fun x => ∃ b ∈ s, Subtype.val b = x)
      ⟨a.val,a.property,a,ha,rfl⟩
    exact ⟨b,hb,fun c hc => (m _ c.property ⟨c,hc,rfl⟩).1⟩

end PC2D1.FND06.CertificateSegment
