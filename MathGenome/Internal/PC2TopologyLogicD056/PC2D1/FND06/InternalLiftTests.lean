import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalRecordTests

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalLiftTests
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 D01_09c5 ResponseTree ResponseTree.Test TypeArchive
universe u v w
set_option maxHeartbeats 1800000
variable {M : Type u} [Nonempty M] {N : Type v} [Nonempty N] {B : Type w} [Nonempty B]
  {W : World M} {U : World N} {V : World B} {j : M ↪ B} {e : N ↪ B}
  {P : Data M} {H : {C // Hierarchy W C}} {A k s t l n κ b r η x a S q i y z c d : M}
  {E : Env W}

omit [Nonempty M] [Nonempty B] in
theorem ops : operations W V := by
  intro _ _ Z Z' j h
  have J : Inclusion W V j := ⟨fun _ p => Z _ (.inr p),fun _ p => Z' _ (.inr p),h⟩
  refine ⟨InternalRecordTests.transfer J,?_,InternalRecordTests.initial J⟩
  intro k l n p
  refine and_congr (InternalRecordTests.inj J _ _ _) (and_congr ?_ (InternalRecordTests.get J _ _ _))
  constructor
  · intro f z hz
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hz
    exact (InternalRecordTests.get J _ _ _).mp (f i hi)
  exact fun f i hi => (InternalRecordTests.get J _ _ _).mpr (f _ ((J.mem _ _).mpr hi))

def room (W : World M) (η : M) : ℕ → M → Prop
  | 0, _ => True
  | m+1, a => ∃ y, inV W y η ∧ inV W a y ∧ room W η m y

def probe (W : World M) : ℕ → M → M
  | 0, _ => neg W (W.num 0)
  | m+1, t => someV W (conj W (atom W 3 (up W t) (W.num 0)) (probe W m (W.num 0)))

def exactCode (W : World M) (m : ℕ) (l : M) :=
  conj W (atom W 3 (up W (W.num 0)) (push W l))
    (conj W (probe W m (push W l)) (neg W (probe W (m+1) (push W l))))

theorem rankTest (p : valid E s t c x) (q : valid E s t d y) :
    showsAt E s t (atom W 3 c d) (inV W x y) := by
  obtain ⟨i,hi,h⟩ := signed W (Internal.holds W E.st (atom W 3 x y))
  exact ⟨deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,p.1,q.1,rfl⟩)),i,
    deriveAtom fun _ => .inl ⟨_,.inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,p.2.1,q.2.1,rfl⟩),hi⟩,
    h.trans rankHolds⟩

section
variable (F : modelsZF W.r)
include F

theorem probeTest (m : ℕ) (p : valid E s t c x) :
    showsAt E s t (probe W m c) (room W E.η m x) := by
  induction m generalizing s t c x with
  | zero => exact (negTest F (falsity _ _ _)).congr (iff_of_true id trivial)
  | succ m ih =>
    exact exTest F (P := fun y => inV W x y ∧ room W E.η m y)
      (fun y hy => andTest F (rankTest (p.lift F y) (valid.head _ _ hy))
        (ih (valid.head _ _ hy))) ⟨_,p.2.2⟩

theorem roomStep (m : ℕ) (oa : IsOrdinal W.r a) (ot : IsOrdinal W.r η)
    (sy : Internal.Succ W a y) (oy : IsOrdinal W.r y) :
    room W η (m+1) a ↔ W.r y η ∧ room W η m y := by
  constructor
  · rintro ⟨z,vz,az,r⟩
    have hz := ordLt F az.1 vz
    have sub : setIncl W.r y z := by
      intro i hi
      exact ((sy i).mp hi).elim ((ord az.1).1 _ (ordLt F oa az) _) (fun e => e.symm ▸ ordLt F oa az)
    rcases (ordinalComparison W.r F y z (ord oy) (ord az.1)).2.2.2.1.mp sub with lt|rfl
    · refine ⟨(ord ot).1 _ hz _ lt,?_⟩
      cases m with
      | zero => trivial
      | succ m =>
        obtain ⟨u,hu,zu,r⟩ := r
        exact ⟨u,hu,ordinalInV F zu.1 ((ord zu.1).1 _ (ordLt F az.1 zu) _ lt),r⟩
    exact ⟨hz,r⟩
  · rintro ⟨hy,r⟩
    exact ⟨y,ordinalInV F ot hy,ordinalInV F oy ((sy a).mpr (.inr rfl)),r⟩

theorem noRoom (oa : IsOrdinal W.r a) (ot : IsOrdinal W.r η) (lt : W.r a η) :
    (room W η 0 a ∧ ¬ room W η 1 a) ↔ Internal.Succ W a η := by
  constructor
  · rintro ⟨_,h⟩ i
    refine ⟨fun hi => ?_,fun p => p.elim ((ord ot).1 _ lt _) (fun e => e.symm ▸ lt)⟩
    rcases (ord ot).2.2.2.1 i hi a lt with e|e|e
    · exact .inr e
    · exact .inl e
    exact (h ⟨i,ordinalInV F ot hi,ordinalInV F (asOrd.mpr (ordMember (ord ot) hi)) e,trivial⟩).elim
  intro s
  refine ⟨trivial,?_⟩
  rintro ⟨y,hy,ay,_⟩
  have l := ordLt F oa ay
  rcases (s y).mp (ordLt F ay.1 hy) with u|rfl
  · exact irreflSet F a ((ord oa).1 _ u _ l)
  exact irreflSet F _ l

theorem twoRoom (oa : IsOrdinal W.r a) (ot : IsOrdinal W.r η) :
    (room W η 2 a ∧ ¬ room W η 3 a) ↔ twoBelow W η a := by
  obtain ⟨i,oi,si,ai⟩ := nextOrd F oa
  obtain ⟨z,oz,sz,iz⟩ := nextOrd F oi
  rw [roomStep F 1 oa ot si oi,roomStep F 2 oa ot si oi,
    roomStep F 0 oi ot sz oz,roomStep F 1 oi ot sz oz]
  constructor
  · rintro ⟨⟨hi,hz,r⟩,h⟩
    exact ⟨oa,i,z,si,sz,(noRoom F oz ot hz).mp ⟨r,fun p => h ⟨hi,hz,p⟩⟩⟩
  rintro ⟨_,i',z',si',sz',st⟩
  obtain rfl := succEq F si si'
  obtain rfl := succEq F sz sz'
  have hz := (st z).mpr (.inr rfl)
  have a' := (noRoom F oz ot hz).mpr st
  exact ⟨⟨(st i).mpr (.inl iz),hz,a'.1⟩,fun p => a'.2 p.2.2⟩

theorem exactTest (m : ℕ) (rx : Internal.Realizes W H.val η P.δ n x κ b)
    (ln : W.r l n) (ga : Internal.Get W x l a) :
    W.r (exactCode W m l) b ↔ inV W P.δ a ∧ room W η m a ∧ ¬ room W η (m+1) a := by
  have v := validSlot F rx ln ga
  have vd : valid (envOf rx) (W.num 0) (W.num 0) (up W (W.num 0)) P.δ :=
    ⟨baseTerm (.inr (.inl ⟨rfl,rfl⟩)),baseTerm (.inr (.inl ⟨rfl,rfl⟩)),rx.2.2.1⟩
  have h := andTest F (rankTest vd v) (andTest F (probeTest F m v) (negTest F (probeTest F (m+1) v)))
  exact rx.mem_iff.trans ⟨fun p => (true_iff F h).mp p.2,fun p => ⟨h.1,(true_iff F h).mpr p⟩⟩

theorem treeTest (rx : Internal.Realizes W H.val η P.δ n x κ b)
    (ln : W.r l n) (ga : Internal.Get W x l a) (zn : W.r (W.num 0) n)
    (gs : Internal.Get W x (W.num 0) S) :
    W.r (atom W 3 (push W (W.num 0)) (push W l)) b ↔ inV W S a := by
  have h := rankTest (validSlot F rx zn gs) (validSlot F rx ln ga)
  exact rx.mem_iff.trans ⟨fun p => (true_iff F h).mp p.2,fun p => ⟨h.1,(true_iff F h).mpr p⟩⟩
end

section
variable (J : Inclusion W V j)
include J

theorem mapProbe (m : ℕ) (t : M) : j (probe W m t) = probe V m (j t) := by
  induction m generalizing t with
  | zero => simp only [probe,neg,impl,atom,J.pair,InternalRecordTests.num J]
  | succ m ih =>
    simp only [probe,someV,conj,neg,impl,atom,Test.univ,up,J.pair,InternalRecordTests.num J,ih]

theorem mapExact (m : ℕ) (l : M) : j (exactCode W m l) = exactCode V m (j l) := by
  simp only [exactCode,conj,neg,impl,atom,up,push,J.pair,InternalRecordTests.num J,mapProbe J]

theorem move (D : Inclusion U V e) {b' c' : N} (eb : j b = e b') (ec : j c = e c')
    (h : W.r c b) : U.r c' b' := by
  rw [← D.mem,← eb,← ec,J.mem]
  exact h
end

theorem zeroIndex (F : modelsZF W.r) (hk : Internal.NatCode W k)
    (kl : Internal.Succ W k l) (ln : Internal.Succ W l n) : W.r (W.num 0) n := by
  obtain ⟨o,ho,ko⟩ := natFacts F hk
  obtain ⟨z,hz,v⟩ := ho.1.1
  obtain rfl : z = W.num 0 := setExt F fun i => iff_of_false (v i) (W.zero i)
  apply (ln _).mpr
  apply Or.inl
  apply (kl _).mpr
  rcases ((omegaOrder W.r F _ ho).2 k ko).2.2.2.1 _ hz with h|h|h
  · exact .inl h
  · exact .inr h
  exact (W.zero _ h).elim

theorem answerTransfer (h : assumptions W P A) : responses.{u,v,w} W P H := by
  intro k l n κ b η x L S C hk kl ln rx gl gs top dl sc cl
  intro N _ U B _ V Z Z' j e hj he P' G l' n' κ' b' ed el en ek eb ν y ry a T ga gt
  have F := zf h
  have J : Inclusion W V j := ⟨F,fun _ p => Z' _ (.inr p),hj⟩
  have D : Inclusion U V e := ⟨fun _ p => Z _ (.inr p),J.outer,he⟩
  have zn := zeroIndex F hk kl ln
  have il := (ln l).mpr (.inr rfl)
  have il' : U.r l' n' := by rwa [← D.mem,← el,← en,J.mem]
  have zn' : U.r (U.num 0) n' := by
    rwa [← D.mem,InternalRecordTests.num D,← en,← InternalRecordTests.num J,J.mem]
  have heightCode := (exactTest F 2 (P := P) rx il gl).mpr
    ⟨ordinalInV F top.1 dl,(twoRoom F top.1 rx.2.2.1.1).mpr top⟩
  have treeCode := (treeTest F (P := P) rx il gl zn gs).mpr (inVMono F top.1 cl sc)
  obtain ⟨da,r⟩ := (exactTest D.ground 2 (P := P') ry il' ga).mp
    (move J D eb (by rw [mapExact J,mapExact D,el]) heightCode)
  have sa := (treeTest D.ground (P := P') ry il' ga zn' gt).mp
    (move J D eb (by simp only [atom,push,J.pair,D.pair,InternalRecordTests.num J,
      InternalRecordTests.num D,el]) treeCode)
  have od := (InternalRecordTests.ordinal D P'.δ).mpr (ed ▸
    (InternalRecordTests.ordinal J P.δ).mp (asOrd.mpr h.1.1.1))
  exact ⟨ordLt D.ground od da,sa,(twoRoom D.ground da.1 ry.2.2.1.1).mp r⟩

section
variable (J : Inclusion W V j)
include J

theorem mapDigit (i y z : M) : j (digit W i y z) = digit V (j i) (j y) (j z) := by
  simp only [digit,Test.link,pairF,Test.two,someV,conj,disj,neg,impl,atom,Test.univ,up,push,
    Test.param,J.pair,InternalRecordTests.num J]

theorem mapAssertion (c d : M) :
    j (assertion W c d) = assertion V (j c) (j d) := by
  simp only [assertion,someV,conj,neg,impl,atom,Test.univ,up,push,J.pair,InternalRecordTests.num J]

theorem mapLeft (c d : M) :
    j (conj W c (meets W d)) = conj V (j c) (meets V (j d)) := by
  simp only [meets,someV,conj,neg,impl,atom,Test.univ,up,J.pair,InternalRecordTests.num J]

theorem mapRight (c d : M) :
    j (disj W c d) = disj V (j c) (j d) := by
  simp only [disj,neg,impl,atom,J.pair,InternalRecordTests.num J]

/-- Separate the readings in the stage before doing induction in the ambient model. -/
theorem readingTable (rx : Internal.Realizes W H.val η P.δ n x κ b) (q : M) :
    ∃ g, ∀ (i : M) (u v : B), Internal.NatCode W i →
      (tab V (j g) (j i) u v ↔ ∃ c d, j c = u ∧ j d = v ∧ reads (envOf rx) q i c d) := by
  have F := J.ground
  obtain ⟨K,C⟩ := closedLevel F rx.1
  obtain ⟨g,hg⟩ := cutSet F K (P := fun z =>
      ∃ i c d, z = W.pair i (W.pair c d) ∧ reads (envOf rx) q i c d) (by
    apply D.ex
    apply D.ex
    apply D.ex
    apply D.and
    · repeat' first | refine teq _ ?_ | refine tvar _ | apply tpair F | dsimp only [Function.comp_apply]
    exact dReads F _ _ (some (some none)) (some none) none)
  refine ⟨g,?_⟩
  intro i u v hi
  constructor
  · intro h
    obtain ⟨z,hz,ez⟩ := (J.members _ _).mp h
    obtain ⟨_,a,c,d,rfl,r⟩ := (hg z).mp hz
    rw [J.pair,J.pair,pairEq,pairEq] at ez
    obtain ⟨ea,rfl,rfl⟩ := ez
    obtain rfl := j.injective ea
    exact ⟨c,d,rfl,rfl,r⟩
  rintro ⟨c,d,rfl,rfl,r⟩
  unfold tab
  rw [← J.pair,← J.pair,J.mem,hg]
  have hd := rx.2.2.1
  obtain ⟨rc,rd⟩ := r P.δ hd
  have lc : Internal.legal W n κ (Test.univ W c) :=
    (renEq F).mpr (.inr (.inr ⟨_,_,rfl,rfl,rc.1⟩))
  have ld : Internal.legal W n κ (Test.univ W (Test.univ W d)) :=
    (renEq F).mpr (.inr (.inr ⟨_,_,rfl,rfl,(renEq F).mpr
      (.inr (.inr ⟨_,_,rfl,rfl,(rd P.δ hd).1⟩))⟩))
  have small {c} := legalBound (c := c) F C rx.2.2.2.1.1
  exact ⟨C.pair (C.nat hi) (C.pair (InternalRecordTests.parts C (small lc)).2
    (InternalRecordTests.parts C (InternalRecordTests.parts C (small ld)).2).2),i,c,d,rfl,r⟩
end

def both (V : World B) (g h m : B) := ∃ c d, tab V g m c d ∧ tab V h m c d

theorem jointInduct (J : Inclusion W V j) (g h : B) (hk : Internal.NatCode W k)
    (base : both V g h (j (W.num 0)))
    (step : ∀ i m, W.r i k → Internal.Succ W i m → Internal.NatCode W m →
      (W.r m k ∨ m = k) → both V g h (j i) → both V g h (j m)) : both V g h (j k) := by
  obtain ⟨o,ho,ko⟩ := natFacts J.ground hk
  have fac := omegaOrder W.r J.ground _ ho
  suffices ∀ z, (V.r z (j k) ∨ z = j k) → both V g h z from this _ (.inr rfl)
  refine setInduction J.outer ?_ ?_
  · have eq {α : Type} (i : α) : Reflection.D V.r (fun s => s i = j k) :=
      (deq V.r true false).sub (fun a => if a then .inl i else .inr (j k))
    unfold both
    repeat' first | refine dTab J.outer _ _ _ _ | refine dparam _ _ | refine eq _
                  | apply D.imp | apply dor | apply D.ex | apply D.and
  intro z ih hz
  obtain ⟨m,mk,rfl⟩ : ∃ m, (W.r m k ∨ m = k) ∧ j m = z := by
    rcases hz with h|rfl
    · obtain ⟨m,u,rfl⟩ := (J.members _ _).mp h
      exact ⟨m,.inl u,rfl⟩
    exact ⟨k,.inr rfl,rfl⟩
  have mo := mk.elim (fac.1 k ko _) (fun e => e.symm ▸ ko)
  rcases (fac.2 m mo).2.2.1 with v|⟨i,_,im⟩
  · have ez : m = W.num 0 := setExt J.ground fun a => iff_of_false (v a) (W.zero a)
    rwa [ez]
  have lt := (im i).mpr (.inr rfl)
  have ik := mk.elim (fun t => (fac.2 k ko).1 _ t _ lt) (fun e => e ▸ lt)
  exact step i m ik im ⟨o,(UP.omegaReal _).mpr ho,mo⟩ mk
    (ih _ ((J.mem _ _).mpr lt) (.inl ((J.mem _ _).mpr ik)))

theorem graphBack (J : Inclusion W V j) (g : graphOn V.r (j q) (j k)) :
    graphOn W.r q k := by
  have total (i) (hi : W.r i k) : ∃! y, graphValue W.r q i y := by
    obtain ⟨u,hu⟩ := (g.1.1 _).mp ((J.mem _ _).mpr hi)
    obtain ⟨y,rfl⟩ := J.valuePreimage hu
    exact ⟨y,(J.gv _ _ _).mp hu,fun z hz => j.injective (vals g ((J.gv _ _ _).mpr hz) hu)⟩
  refine ⟨⟨fun i => ⟨fun hi => (total i hi).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨y,gy⟩
    exact (J.mem _ _).mp ((g.1.1 _).mpr ⟨_,(J.gv _ _ _).mpr gy⟩)
  intro z hz
  obtain ⟨a,ha,b,hb⟩ := g.2 _ ((J.mem _ _).mpr hz)
  obtain ⟨i,y,rfl,rfl,rfl⟩ := InternalRecordTests.unpair J
    ((pairExists V.r J.outer _ _).unique hb (V.pairs _ _))
  exact ⟨i,(J.mem _ _).mp ha,y,W.pairs _ _⟩

variable {P' : Data N} {G : {C // Hierarchy U C}} {k' l' n' κ' b' q' ν x' : N}

theorem usableOf (F : modelsZF W.r) (rx : Internal.Realizes W H.val η P.δ n x κ b)
    (vi : inV W i κ) (vy : inV W y κ) (zn : W.r z n) :
    usable (envOf rx) i y z := by
  obtain ⟨a,g,_⟩ := rx.2.2.2.1.2.2 z zn
  exact ⟨validParam F rx vi,validParam F rx vy,a,validSlot F rx zn g,g⟩

theorem commonReadings (J : Inclusion W V j) (D : Inclusion U V e)
    (hk : Internal.NatCode W k) (gq : graphOn W.r q k)
    (ek : j k = e k') (en : j n = e n') (ed : j κ = e κ') (eq : j q = e q')
    (bounds : ∀ i y, W.r i k → graphValue W.r q i y → inV W i κ ∧ inV W y κ)
    (indices : ∀ i m, W.r i k → Internal.Succ W i m → W.r m n)
    (rx : Internal.Realizes W H.val η P.δ n x κ b)
    (ry : Internal.Realizes U G.val ν P'.δ n' x' κ' b') :
    ∃ c d c' d', j c = e c' ∧ j d = e d' ∧ reads (envOf rx) q k c d ∧
      reads (envOf ry) q' k' c' d' := by
  obtain ⟨g,hg⟩ := readingTable J rx q
  obtain ⟨f,hf⟩ := readingTable D ry q'
  have gq' := graphBack D (q := q') (k := k') (by rw [← eq,← ek]; exact J.graph gq)
  have nt {m m'} (em : j m = e m') (hm : Internal.NatCode W m) : Internal.NatCode U m' := by
    rwa [InternalRecordTests.nat D,← em,← InternalRecordTests.nat J]
  have rank' {a a'} (ea : j a = e a') (ha : inV W a κ) : inV U a' κ' := by
    rwa [InternalRecordTests.rank D,← ea,← ed,← InternalRecordTests.rank J]
  suffices both V (j g) (e f) (j k) by
    obtain ⟨u,v,r,r'⟩ := this
    rw [ek] at r'
    obtain ⟨c,d,rfl,rfl,rc⟩ := (hg _ _ _ hk).mp r
    obtain ⟨c',d',hc,hd,rd⟩ := (hf _ _ _ (nt ek hk)).mp r'
    exact ⟨c,d,c',d',hc.symm,hd.symm,rc,rd⟩
  apply jointInduct J _ _ hk
  · refine ⟨_,_,(hg _ _ _ (numNat J.ground 0)).mpr ⟨_,_,rfl,rfl,zeroReads J.ground _ _⟩,?_⟩
    rw [InternalRecordTests.num J,← InternalRecordTests.num D]
    refine (hf _ _ _ (numNat D.ground 0)).mpr ⟨_,_,?_,?_,zeroReads D.ground _ _⟩ <;>
      simp only [neg,impl,atom,J.pair,D.pair,InternalRecordTests.num J,InternalRecordTests.num D]
  intro i m ik im hm mk ih
  obtain ⟨o,ho,ko⟩ := natFacts J.ground hk
  have hi : Internal.NatCode W i :=
    ⟨o,(UP.omegaReal _).mpr ho,(omegaOrder W.r J.ground _ ho).1 _ ko _ ik⟩
  obtain ⟨i',_,ei⟩ := (D.members k' (j i)).mp (by rwa [← ek,J.mem])
  obtain ⟨m',em⟩ : ∃ m', e m' = j m := by
    rcases mk with lt|rfl
    · obtain ⟨a,_,ea⟩ := (D.members k' (j m)).mp (by rwa [← ek,J.mem])
      exact ⟨_,ea⟩
    exact ⟨_,ek.symm⟩
  have im' : Internal.Succ U i' m' := by
    rwa [InternalRecordTests.succ D,ei,em,← InternalRecordTests.succ J]
  obtain ⟨y,gy⟩ := (gq.1.1 _).mp ik
  have gv : graphValue V.r (e q') (e i') (j y) := by rwa [← eq,ei,J.gv]
  obtain ⟨y',ey⟩ := D.valuePreimage gv
  have gy' : graphValue U.r q' i' y' := by rwa [← D.gv,ey]
  obtain ⟨vi,vy⟩ := bounds i y ik gy
  have mn := indices i m ik im
  have mn' : U.r m' n' := by rwa [← D.mem,em,← en,J.mem]
  obtain ⟨u,v,r,r'⟩ := ih
  rw [← ei] at r'
  obtain ⟨c,d,rfl,rfl,rc⟩ := (hg _ _ _ hi).mp r
  obtain ⟨c',d',hc,hd,rd⟩ := (hf _ _ _ (nt ei.symm hi)).mp r'
  have left := stepReads J.ground gq im gy (usableOf J.ground rx vi vy mn) rc
  have right := stepReads D.ground gq' im' gy'
    (usableOf D.ground ry (rank' ei.symm vi) (rank' ey.symm vy) mn') rd
  refine ⟨_,_,(hg _ _ _ hm).mpr ⟨_,_,rfl,rfl,left⟩,?_⟩
  rw [← em]
  refine (hf _ _ _ (nt em.symm hm)).mpr ⟨_,_,?_,?_,right⟩ <;>
    simp only [mapLeft D,mapLeft J,mapRight D,mapRight J,mapDigit D,mapDigit J,hc,hd,ei,ey,em]

/-- Reconstruct the node from the truth of the section assertion using
only ZF in the receiving stage. -/
theorem readNode (F : modelsZF W.r) (hk : Internal.NatCode W k)
    (kl : Internal.Succ W k l) (gq : graphOn W.r q k) (a : asserts E q k S) :
    ∃ f, graphOn W.r f k ∧ Homogeneity.node W.r S k q f ∧
      ∀ i, W.r i k → ∃ h y, Internal.Succ W i h ∧ W.r h l ∧
        graphValue W.r f i y ∧ Internal.Get W E.x h (W.pair i y) := by
  obtain ⟨p,ps,cv,all⟩ := a
  obtain ⟨f,gf,hf⟩ := giveGraph F E cv
  have specs {i v} (g : graphValue W.r p i v) :
      W.r i k ∧ ∃ a b, graphValue W.r q i a ∧ graphValue W.r f i b ∧ W.pair a b = v := by
    have mem := (readGraphValue F _ _ _).mp g
    obtain ⟨u,hu,j,key,y,uj,gkey,gy,b,ey,ez⟩ := all _ mem
    obtain ⟨rfl,rfl⟩ := W.pair_injective ez
    exact ⟨hu,key,b,gkey,(hf _ _).mpr ⟨hu,j,uj,ey ▸ gy⟩,rfl⟩
  have total (i) (hi : W.r i k) : ∃! v, graphValue W.r p i v := by
    obtain ⟨z,hz,j,key,y,ij,gkey,gy,b,rfl,rfl⟩ := cv i hi
    refine ⟨W.pair key b,(readGraphValue F _ _ _).mpr hz,?_⟩
    intro v hv
    obtain ⟨_,a',b',g',h',rfl⟩ := specs hv
    exact congrArg₂ W.pair (vals gq g' gkey) (vals gf h' ((hf _ _).mpr ⟨hi,j,ij,gy⟩))
  refine ⟨f,gf,⟨p,ps,⟨⟨fun i => ⟨fun hi => (total i hi).exists,fun ⟨_,g⟩ => (specs g).1⟩,
    total⟩,?_⟩,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,_,key,_,_,_,_,b,_,rfl⟩ := all _ hz
    exact ⟨i,hi,_,W.pairs _ _⟩
  · intro i hi
    obtain ⟨v,hv⟩ := (total i hi).exists
    obtain ⟨_,a,b,ga,gb,rfl⟩ := specs hv
    exact ⟨a,b,_,ga,gb,hv,W.pairs _ _⟩
  intro i hi
  obtain ⟨y,gy⟩ := (gf.1.1 i).mp hi
  obtain ⟨h,ih,gh⟩ := ((hf i y).mp gy).2
  obtain ⟨o,ho,ko⟩ := natFacts F hk
  have fac := omegaOrder W.r F _ ho
  obtain ⟨a,_,ia,gap⟩ := (fac.2 i (fac.1 k ko i hi)).2.2.2.2
  obtain rfl := succEq F ih ia
  exact ⟨h,y,ih,(kl h).mpr (((gap k ko).mp hi).symm),gy,gh⟩

theorem requestTransfer (h : assumptions W P A) : requests.{u,v,w} W P H := by
  intro k s t l n κ b r req
  have F := zf h
  have ad := requestAdmissible F req
  have hk := req.2.2.1.2.1
  have nk := natural h hk
  have zn := zeroIndex F nk req.1 req.2.1
  have ln := (req.2.1 l).mpr (.inr rfl)
  obtain ⟨f,η,ht⟩ := requestWitness h req.2.2.1
  refine ⟨⟨f,η,ht⟩,?_⟩
  obtain ⟨l₀,n₀,d,p,x,a,ds,sn,ip,mt,ga,da,_,rx⟩ := ht.2.1
  obtain rfl := succEq F req.1 ds.2.2.1
  obtain rfl := succEq F req.2.1 sn
  obtain ⟨S,g,q,gs,gg,sq,node,slots⟩ := requestSection h req η x rx
  obtain ⟨oa,sa⟩ := req.2.2.2.2.2 η x rx a S ga gs
  have code := (exactTest F 0 (P := P) rx ln ga).mpr
    ⟨ordinalInV F oa da,(noRoom F oa rx.2.2.1.1 ((sa _).mpr (.inr rfl))).mpr sa⟩
  have gq := sq.2.2.1.1
  obtain ⟨K,C⟩ := closedLevel F ad.1.2.1
  have bd (i y) (hi : W.r i k) (gy : graphValue W.r q i y) : inV W i κ ∧ inV W y κ :=
    ⟨(C.level _).mpr (C.trans _ (C.nat nk) _ hi),keyBound h ad sq hi gy⟩
  refine ⟨q,sq,bd,?_,?_⟩
  · intro ρ hρ lt
    apply buildV F hρ.1 lt
    intro z hz
    obtain ⟨i,hi,y,ky⟩ := gq.2 _ hz
    obtain ⟨vi,vy⟩ := bd i y hi ⟨z,hz,ky⟩
    rw [(pairExists W.r F _ _).unique ky (W.pairs _ _)]
    exact (C.level _).mpr (C.pair ((C.level _).mp vi) ((C.level _).mp vy))
  intro N _ U B _ V Z Z' j e hj he P' G k' l' n' κ' b' q' ed ek el en eu eb eq ν y ry
  have J : Inclusion W V j := ⟨F,fun _ p => Z' _ (.inr p),hj⟩
  have D : Inclusion U V e := ⟨fun _ p => Z _ (.inr p),J.outer,he⟩
  have ln' : U.r l' n' := by rwa [← D.mem,← el,← en,J.mem]
  have zn' : U.r (U.num 0) n' := by
    rwa [← D.mem,InternalRecordTests.num D,← en,← InternalRecordTests.num J,J.mem]
  obtain ⟨a',ga',va'⟩ := ry.2.2.2.1.2.2 _ ln'
  obtain ⟨T,gt,_⟩ := ry.2.2.2.1.2.2 _ zn'
  obtain ⟨v,r⟩ := (exactTest D.ground 0 (P := P') ry ln' ga').mp
    (move J D eb (by rw [mapExact J,mapExact D,el]) code)
  have top := (noRoom D.ground v.1 ry.2.2.1.1 (ordLt D.ground v.1 va')).mp r
  obtain ⟨c,d,c',d',ec,ed',rd,rd'⟩ :=
    commonReadings (P := P) (P' := P') J D nk gq ek en eu eq bd
      (fun i m hi im => (req.2.1 _).mpr (.inl (indexNext h hk req.1 hi im))) rx ry
  have src := assertionTest F rd (validSlot F rx zn gs)
  have tgt := assertionTest D.ground rd' (validSlot D.ground ry zn' gt)
  have mem : W.r (assertion W c d) b := rx.mem_iff.mpr
    ⟨src.1,(true_iff F src).mpr (encode F gq gg node slots)⟩
  have mem' : U.r (assertion U c' d') b' :=
    move J D eb (by rw [mapAssertion J,mapAssertion D,ec,ed']) mem
  have aT := (true_iff D.ground tgt).mp (ry.mem_iff.mp mem').2
  have nk' : Internal.NatCode U k' := by rwa [InternalRecordTests.nat D,← ek,← InternalRecordTests.nat J]
  have kl' : Internal.Succ U k' l' := by
    rw [InternalRecordTests.succ D,← ek,← el,← InternalRecordTests.succ J]
    exact req.1
  have gq' := graphBack D (q := q') (k := k') (by rw [← eq,← ek]; exact J.graph gq)
  obtain ⟨f',gf',nd',sl'⟩ := readNode D.ground nk' kl' gq' aT
  exact ⟨a',T,f',ga',v.1,top,gt,gf',nd',sl'⟩

theorem transfer : Expected.transfer.{u,v,w} := by
  refine ⟨InternalRecordTests.tests,fun _ _ => ops,?_⟩
  intro M _ W P A H T L L₁ R Γ h _ _ _ _
  exact ⟨requestTransfer h,answerTransfer h⟩

theorem flatAcross : Expected.flatAcross.{u,v,w} := by
  intro M _ N _ B _ W U V Z₁ Z₂ Z j e hj he n κ b l d ρ n' κ' b' l' hb fl
    hρ lt forward back en ek eb el
  have J : Inclusion W V j := ⟨fun _ p => Z₁ _ (.inr p),fun _ p => Z _ (.inr p),hj⟩
  have D : Inclusion U V e := ⟨fun _ p => Z₂ _ (.inr p),J.outer,he⟩
  obtain ⟨ln,p,hp,body⟩ := fl
  obtain ⟨K,C⟩ := closedLevel J.ground hb.2.1
  have small : W.r p K := by
    refine vecBound J.ground C hp.1.1 hp.1.2.2.1 ?_
    intro i hi
    exact ⟨i,hp.2 i hi,C.trans _ (C.nat hp.1.1) _ hi⟩
  obtain ⟨p',ep⟩ := forward p (inVMono J.ground hρ.1 lt ((C.level _).mpr small))
  have hd : inV W d ρ := by
    apply buildV J.ground hρ.1 lt
    intro c hc
    exact (C.level _).mpr (legalBound J.ground C hp.1.1
      (InternalRecordTests.slotLegal J.ground hp.1 ((Set.ext_iff.mp body c).mp hc)))
  obtain ⟨d',ed⟩ := forward _ hd
  have hp' : initialSlots U l' n' p' := by
    rwa [InternalRecordTests.initial D,← el,← en,← ep,← InternalRecordTests.initial J]
  have ln' : Internal.Succ U l' n' := by
    rwa [InternalRecordTests.succ D,← el,← en,← InternalRecordTests.succ J]
  refine ⟨d',ed,ln',p',hp',Set.ext fun y => ?_⟩
  have compare (x) (ex : j x = e y) :
      U.r y d' ↔ y ∈ Internal.slots U l' n' p' κ' b' := by
    rw [← D.mem,← ed,← ex,J.mem]
    refine (Set.ext_iff.mp body x).trans (and_congr (iff_of_true hp.1 hp'.1) ?_)
    rw [InternalRecordTests.renMem J,InternalRecordTests.renMem D]
    simp only [Option.map_some,Option.map_none,el,ep,ek,eb,ex]
  constructor
  · intro hy
    obtain ⟨x,_,ex⟩ := (J.members d (e y)).mp (by rwa [ed,D.mem])
    exact (compare x ex).mp hy
  intro hy
  have dom : Domain U κ' := by
    rw [InternalRecordTests.domain D,← ek,← InternalRecordTests.domain J]
    exact hb.2.1
  obtain ⟨L,C'⟩ := closedLevel D.ground dom
  obtain ⟨x,ex⟩ := back y ((C'.level _).mpr (legalBound D.ground C' hp'.1.1
    (InternalRecordTests.slotLegal D.ground hp'.1 hy)))
  exact (compare x ex).mpr hy

end PC2D1.FND06.InternalLiftTests
