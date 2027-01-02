import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenDescent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a3

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenDescent
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration ExtenderTruth EvenRound
open DomainCopy ChangeBase Factor ExtenderTruth.Codes D01_09a1
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
universe u
set_option maxHeartbeats 1000000
variable {M V Q : Type u} [Nonempty M] [Nonempty V] {W : World M} {B : Base V Q}
  {s : V → M} {p : Q → M} {o h : V}

structure Setup (W : World M) (B : Base V Q) (s : V → M) (p : Q → M) (o h : V) : Prop where
  z : modelsZF W.r
  ac : Core.satisfies W.r Core.choiceAx default
  zs : modelsZF B.r
  ds : Diagram B.r W.r (fun x y => s x = y)
  dp : Diagram B.s W.r (fun x y => p x = y)
  coord : ∀ i : B.K, p (ground i) = s i.val
  wo : Omega.leastInductive B.r o
  wm : Omega.leastInductive W.r (s o)
  close : ∀ t, graphOn W.r t (s o) → ∀ f : Below B.r o → V,
    (∀ i, graphValue W.r t (s i.val) (s (f i))) →
    ∃ g, graphOn B.r g o ∧ ∀ i, graphValue B.r g i.val (f i)
  hc : ∀ x y z, Codes.join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z

variable (C : Setup W B s p o h)
include C
theorem sm {x y} : B.r x y ↔ W.r (s x) (s y) := C.ds.mem rfl rfl
theorem si {x y} (e : s x = s y) : x = y := (C.ds.eq rfl rfl).mpr e
theorem sv {f i y} (g : graphValue B.r f i y) : graphValue W.r (s f) (s i) (s y) := by
  obtain ⟨_,_,rfl,rfl,v⟩ := C.ds.val rfl g
  exact v
theorem sn {i j} (n : Omega.nextSet B.r i j) : Omega.nextSet W.r (s i) (s j) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := C.ds.right rfl z hz
    exact ((n a).mp ((sm C).mpr hz)).imp (sm C).mp (congrArg s)
  · rintro (hz|rfl)
    · obtain ⟨a,rfl⟩ := C.ds.right rfl z hz
      exact (sm C).mp ((n a).mpr (.inl ((sm C).mpr hz)))
    · exact (sm C).mp ((n i).mpr (.inr rfl))

theorem sj (a b : B.Lg) (z : M) :
    Codes.join W.r (s h) (s a.val) (s b.val) z ↔ s (B.large.pair a b).val = z := by
  constructor
  · rintro ⟨q,k,v⟩
    obtain ⟨x,y,ex,ey,g⟩ := C.ds.rev.val rfl v
    obtain ⟨u,w,eu,ew,l⟩ := C.ds.rev.pair ex k
    have ea : u = a.val := si C eu
    have eb : w = b.val := si C ew
    subst u w
    exact (congrArg s ((joinExact (B := supplier B) C.hc a b y).mp ⟨_,l,g⟩)).trans ey
  · rintro rfl
    obtain ⟨q,k,v⟩ := (joinExact (B := supplier B) C.hc a b _).mpr rfl
    obtain ⟨_,_,rfl,rfl,l⟩ := C.ds.pair rfl k
    exact ⟨_,l,sv C v⟩

theorem sk (a b : B.K) (z : M) :
    Codes.join W.r (s h) (s a.val) (s b.val) z ↔ s (B.small.pair a b).val = z := by
  rw [B.restrictPair]
  exact sj C (B.lift a) (B.lift b) z

theorem pv (f : Fn B) (a : B.K) (m : M) :
    graphValue W.r (p f.val) (s a.val) m ↔ p (value f a) = m := by
  obtain ⟨_,_,rfl,rfl,v⟩ := C.dp.val rfl (readVal f a)
  rw [C.coord] at v
  exact ⟨fun g => ((C.dp.graph rfl rfl f.property).1.2 _ (by
    rw [← C.coord]; exact (C.dp.mem rfl rfl).mp (B.identify a).property)).unique v g,
    fun e => e ▸ v⟩
omit C

def raw (W : World M) (s : V → M) (p : Q → M) (x : Rep B) :=
  W.pair (p x.1.val) (s x.2.val)

def edgeCode (W : World M) (s : V → M) (p : Q → M) (F : Short B) (x y : M) :=
  ∃ a b : Rep B, raw W s p a = x ∧ raw W s p b = y ∧ atom F B.s a b

def readAt (W : World M) (t i f a d : M) :=
  ∃ z q, graphValue W.r t i z ∧ kuratowski W.r q d z ∧ kuratowski W.r f a q

theorem uniqueRead {t m i f a d g b e : M} (z : modelsZF W.r) (gt : graphOn W.r t m)
    (u : readAt W t i f a d) (v : readAt W t i g b e) : f = g ∧ a = b ∧ d = e := by
  obtain ⟨x,q,hx,k,l⟩ := u
  obtain ⟨y,r,hy,j,n⟩ := v
  have eq := (gt.1.2 _ ((gt.1.1 _).mpr ⟨_,hx⟩)).unique hx hy
  obtain ⟨eq',ed⟩ := (pairEquality _ z _ _ _ _ _ _ k j).mp eq
  exact ⟨((pairEquality _ z _ _ _ _ _ _ l n).mp eq').1,
    ((pairEquality _ z _ _ _ _ _ _ l n).mp eq').2,ed⟩

structure Run (W : World M) (s : V → M) (p : Q → M) (F : Short B) (o : V) where
  t : M
  x : Below B.r o → Rep B
  d : Below B.r o → B.Lg
  gt : graphOn W.r t (s o)
  read : ∀ i, readAt W t (s i.val) (p (x i).1.val) (s (x i).2.val) (s (d i).val)
  step : ∀ i k, Omega.nextSet B.r i.val k.val →
    atom F B.s (x k) (x i) ∧ d k = B.large.pair (d i) (x i).2

variable {F : Short B}
include C
theorem rawInj {a b : Rep B} (e : raw W s p a = raw W s p b) : a = b := by
  obtain ⟨u,v⟩ := (pairEquality _ C.z _ _ _ _ _ _ (W.pairs _ _) (W.pairs _ _)).mp e
  exact Prod.ext (Subtype.ext ((C.dp.eq rfl rfl).mpr u)) (Subtype.ext (si C v))

theorem runExists (de : Def₂ W.r (edgeCode W s p F)) (L : M)
    (dom : ∀ x, W.r x L → ∃ a : Rep B, raw W s p a = x)
    (ne : ∃ x, W.r x L) (bad : ∀ x, W.r x L → ∃ y, W.r y L ∧ edgeCode W s p F y x) :
    Nonempty (Run W s p F o) := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨U,hu⟩ := (existsProduct _ C.z L (s B.support)).exists
  let R := fun x y => W.r y U ∧ ∃ q d f b r e, kuratowski W.r q d x ∧
    kuratowski W.r f b q ∧ kuratowski W.r r e y ∧ edgeCode W s p F r q ∧
    Codes.join W.r (s h) d b e
  have dr : Def₂ W.r R := by
    intro α i j
    unfold R
    repeat' first | apply de | apply memC | apply pairD | apply joinD | apply D.and | apply D.ex
  obtain ⟨f,gf,ef⟩ := Tree.select C.z C.ac U R dr (by
    intro x hx
    obtain ⟨q,hq,d,hd,k⟩ := (hu x).mp hx
    obtain ⟨b,rfl⟩ := dom q hq
    obtain ⟨v,rfl⟩ := C.ds.right rfl d hd
    let w : B.Lg := ⟨v,(sm C).mpr hd⟩
    obtain ⟨r,hr,l⟩ := bad _ hq
    let e := B.large.pair w b.2
    exact ⟨_,(hu _).mpr ⟨r,hr,_,(sm C).mp e.property,W.pairs _ _⟩,_,_,_,_,_,_,k,
      W.pairs _ _,W.pairs _ _,l,(sj C w b.2 _).mpr rfl⟩)
  obtain ⟨t,gt,et⟩ := iterate C.z C.wm gf (fun _ _ g => (ef _ _ g).1)
    ((hu _).mpr ⟨a,ha,_,(sm C).mp B.lt,W.pairs _ _⟩)
  have get (i : Below B.r o) : ∃ (x : Rep B) (d : B.Lg),
      graphValue W.r t (s i.val) (W.pair (raw W s p x) (s d.val)) := by
    obtain ⟨z,g⟩ := (gt.1.1 _).mp ((sm C).mp i.property)
    obtain ⟨q,hq,d,hd,k⟩ := (hu z).mp (et _ _ g).1
    obtain ⟨x,rfl⟩ := dom q hq
    obtain ⟨v,rfl⟩ := C.ds.right rfl d hd
    exact ⟨x,⟨v,(sm C).mpr hd⟩,(pairExists _ C.z _ _).unique k (W.pairs _ _) ▸ g⟩
  choose x d g using get
  refine ⟨t,x,d,gt,fun i => ⟨_,_,g i,W.pairs _ _,W.pairs _ _⟩,?_⟩
  intro i j n
  obtain ⟨_,q,v,m,b,r,e,k,l,u,⟨y,z,ey,ez,at'⟩,join⟩ :=
    ef _ _ ((et _ _ (g j)).2.2 _ (sn C n) _ (g i))
  obtain ⟨rfl,rfl⟩ := (pairEquality _ C.z _ _ _ _ _ _ k (W.pairs _ _)).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality _ C.z _ _ _ _ _ _ u (W.pairs _ _)).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality _ C.z _ _ _ _ _ _ l (W.pairs _ _)).mp rfl
  rw [rawInj C ey, rawInj C ez] at at'
  exact ⟨at',Subtype.ext (si C ((sj C (d i) (x i).2 _).mp join).symm)⟩

theorem internalList (f : Below B.r o → V) (R : M → M → Prop) (dr : Def₂ W.r R)
    (ev : ∀ i z, R (s i.val) z ↔ s (f i) = z) :
    ∃ g, graphOn B.r g o ∧ ∀ i, graphValue B.r g i.val (f i) := by
  obtain ⟨t,gt,et⟩ := Tree.select C.z C.ac (s o) R dr (by
    intro x hx
    obtain ⟨i,rfl⟩ := C.ds.right rfl x hx
    exact ⟨_,(ev ⟨i,(sm C).mpr hx⟩ _).mpr rfl⟩)
  apply C.close t gt
  intro i
  obtain ⟨z,gz⟩ := (gt.1.1 _).mp ((sm C).mp i.property)
  rw [(ev i z).mp (et _ _ gz)]
  exact gz

variable (A : Run W s p F o)
include A
theorem largePath (P : V → B.Lg → Prop)
    (hit : ∀ i, P i.val (B.large.pair (A.d i) (A.x i).2)) :
    Branch B.large o P := by
  classical
  let c := fun i => B.large.pair (A.d i) (A.x i).2
  let R := fun i z => ∃ f a d, readAt W A.t i f a d ∧ Codes.join W.r (s h) d a z
  have dr : Def₂ W.r R := by
    intro α i z
    unfold R readAt
    repeat' first | apply graphC | apply pairD | apply joinD | apply D.ex | apply D.and
  have ev (i : Below B.r o) (z) : R (s i.val) z ↔ s (c i).val = z := by
    constructor
    · rintro ⟨_,_,_,e,q⟩
      obtain ⟨rfl,rfl,rfl⟩ := uniqueRead C.z A.gt e (A.read i)
      exact (sj C _ _ _).mp q
    · exact fun e => ⟨_,_,_,A.read i,(sj C _ _ _).mpr e⟩
  obtain ⟨g,gg,eg⟩ := internalList C (fun i => (c i).val) R dr ev
  let b := fun i : Below B.r o => if Omega.voidSet W.r (s i.val) then c i else (A.x i).2
  let T := fun i z => (Omega.voidSet W.r i → R i z) ∧
    (¬ Omega.voidSet W.r i → ∃ f d, readAt W A.t i f z d)
  have dt : Def₂ W.r T := by
    intro α i z
    unfold T readAt
    repeat' first | apply dr | apply graphC | apply pairD | apply Tree.voidD |
      apply D.neg | apply D.imp | apply D.and | apply D.ex
  obtain ⟨l,gl,el⟩ := internalList C (fun i => (b i).val) T dt (by
    intro i z
    unfold b
    split
    · next v => exact ⟨fun e => (ev i z).mp (e.1 v),fun e =>
        ⟨fun _ => (ev i z).mpr e,fun n => (n v).elim⟩⟩
    · next n =>
        constructor
        · intro e
          obtain ⟨_,_,q⟩ := e.2 n
          exact (uniqueRead C.z A.gt (A.read i) q).2.1
        · rintro rfl
          exact ⟨fun v => (n v).elim,fun _ => ⟨_,_,A.read i⟩⟩)
  refine ⟨l,g,gl,gg,?_⟩
  intro i hi
  let k : Below B.r o := ⟨i,hi⟩
  refine ⟨b k,c k,el k,eg k,hit k,?_,?_⟩
  · intro v
    have z : Omega.voidSet W.r (s i) := by
      intro x hx
      obtain ⟨j,rfl⟩ := C.ds.right rfl x hx
      exact v j ((sm C).mpr hx)
    exact (if_pos z).symm
  · intro j n
    let u : Below B.r o := ⟨j,(omegaOrder _ C.zs _ C.wo).1 i hi j ((n j).mpr (.inr rfl))⟩
    have nz : ¬ Omega.voidSet W.r (s i) :=
      fun v => v _ ((sm C).mp ((n j).mpr (.inr rfl)))
    refine ⟨c u,eg u,?_⟩
    change c k = B.large.pair (c u) (if Omega.voidSet W.r (s i) then c k else (A.x k).2)
    rw [if_neg nz]
    exact congrArg (fun w => B.large.pair w (A.x k).2) (A.step u k n).2


omit C A in
def testAt (W : World M) (h t κ i z : M) :=
  ∀ j, Omega.nextSet W.r j i → ∃ f a b g d e w u v l m n,
    readAt W t j f a b ∧ readAt W t i g d e ∧
    W.r w κ ∧ W.r u κ ∧ W.r v κ ∧
    Codes.join W.r h w u l ∧ Codes.join W.r h l v z ∧
    graphValue W.r f u m ∧ graphValue W.r g v n ∧ W.r n m

omit C A in
theorem testDef (W : World M) (h t κ : M) : Def₂ W.r (testAt W h t κ) := by
  intro α i z
  unfold testAt readAt
  repeat' first | apply Tree.nextD | apply graphC | apply graphD | apply pairD | apply joinD | apply memC | apply D.mem | apply D.and | apply D.ex | apply D.all | apply D.imp

theorem testStep (j i : Below B.r o) (nj : Omega.nextSet B.r j.val i.val)
    (w u v : B.K) :
    testAt W (s h) A.t (s B.κ) (s i.val) (s (B.small.pair (B.small.pair w u) v).val) ↔
    B.s (value (A.x i).1 v) (value (A.x j).1 u) := by
  constructor
  · intro test
    obtain ⟨_,_,_,_,_,_,x,y,z,l,m,n,e₁,e₂,hx,hy,hz,k₁,k₂,gf,gg,lt⟩ := test _ (sn C nj)
    obtain ⟨rfl,rfl,rfl⟩ := uniqueRead C.z A.gt e₁ (A.read j)
    obtain ⟨rfl,rfl,rfl⟩ := uniqueRead C.z A.gt e₂ (A.read i)
    obtain ⟨a,rfl⟩ := C.ds.right rfl x hx
    obtain ⟨b,rfl⟩ := C.ds.right rfl y hy
    obtain ⟨c,rfl⟩ := C.ds.right rfl z hz
    let X : B.K := ⟨a,(sm C).mpr hx⟩
    let Y : B.K := ⟨b,(sm C).mpr hy⟩
    let Z : B.K := ⟨c,(sm C).mpr hz⟩
    obtain rfl := (sk C X Y l).mp k₁
    have eq : B.small.pair (B.small.pair X Y) Z = B.small.pair (B.small.pair w u) v :=
      Subtype.ext (si C ((sk C (B.small.pair X Y) Z _).mp k₂))
    obtain ⟨e,d⟩ := B.small.inj _ _ _ _ eq
    rw [← d,← (B.small.inj _ _ _ _ e).2]
    exact (C.dp.mem ((pv C _ Z _).mp gg) ((pv C _ Y _).mp gf)).mpr lt
  · intro lt k nk
    obtain rfl := Tree.prevUnique C.z C.wm ((sm C).mp i.property) (sn C nj) nk
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,A.read j,A.read i,(sm C).mp w.property,
      (sm C).mp u.property,(sm C).mp v.property,(sk C w u _).mpr rfl,
      (sk C (B.small.pair w u) v _).mpr rfl,(pv C _ u _).mpr rfl,
      (pv C _ v _).mpr rfl,(C.dp.mem rfl rfl).mp lt⟩

theorem hitInput (i : Below B.r o) :
    ∃ X : B.Input, B.large.pair (A.d i) (A.x i).2 ∈ F.image X ∧
      ∀ z : B.K, z ∈ X.val ↔ testAt W (s h) A.t (s B.κ) (s i.val) (s z.val) := by
  rcases ((omegaOrder _ C.zs _ C.wo).2 i.val i.property).2.2.1 with zero|⟨j,hj,n⟩
  · obtain ⟨X,ex,ey⟩ := F.laws.top 1
    refine ⟨X,(ey (fun _ => B.large.pair (A.d i) (A.x i).2)).mp trivial,fun z => ⟨?_,?_⟩⟩
    · intro _ k nk
      have hk := (nk k).mpr (.inr rfl)
      obtain ⟨a,rfl⟩ := C.ds.right rfl k hk
      exact (zero a ((sm C).mpr hk)).elim
    · exact fun _ => (ex (fun _ => z)).mp trivial
  · let k : Below B.r o := ⟨j,hj⟩
    obtain ⟨⟨D,md,hd⟩,eq⟩ := A.step k i n
    obtain ⟨X,ex,ey⟩ := F.laws.subst md (![2,1] : Fin 2 → Fin 3)
    refine ⟨X,?_,?_⟩
    · rw [eq]
      apply (ey ![A.d k,(A.x k).2,(A.x i).2]).mp
      have e : (![A.d k,(A.x k).2,(A.x i).2] ∘ (![2,1] : Fin 2 → Fin 3)) =
          ![(A.x i).2,(A.x k).2] := by funext l; fin_cases l <;> rfl
      rw [e]
      exact hd
    · intro z
      obtain ⟨l,v,rfl⟩ := B.small.onto z
      obtain ⟨w,u,rfl⟩ := B.small.onto l
      exact (ex ![w,u,v]).symm.trans (testStep C A k i n w u v).symm


theorem smallPath (E : Extender (supplier B)) (uses : Uses E.toShort F)
    (agree : Agree B)
    (complete : ∀ g, graphOn B.r g o →
      (∀ i, B.r i o → ∃ a, graphValue B.r g i a ∧ ∃ X : (supplier B).Input, Names a X.val) →
      Branch B.large o (fun i y => ∃ a, graphValue B.r g i a ∧
        ∃ X : (supplier B).Input, Names a X.val ∧ y ∈ E.image X) →
      Branch B.small o (fun i y => ∃ a, graphValue B.r g i a ∧ B.r y.val a)) :
    Branch B.small o (fun i y => testAt W (s h) A.t (s B.κ) (s i) (s y.val)) := by
  choose X hx ex using hitInput C A
  let Y := fun i => (⟨(X i).val,(agree _).mp (X i).property⟩ : (supplier B).Input)
  have names (i) : ∃ a, Names a (Y i).val := by
    obtain ⟨a,sub,eq⟩ := (Y i).property
    exact ⟨a,sub,fun z => (eq z).symm⟩
  choose a ha using names
  let R := fun i b => ∀ z, W.r z b ↔ W.r z (s B.κ) ∧ testAt W (s h) A.t (s B.κ) i z
  have dr : Def₂ W.r R := by
    intro α i b
    unfold R
    repeat' first | apply testDef | apply memC | apply D.mem | apply iffD | apply D.and | apply D.all
  have real (i) : R (s i.val) (s (a i)) := by
    intro z
    constructor
    · intro hz
      obtain ⟨x,rfl⟩ := C.ds.right rfl z hz
      have m := (sm C).mpr hz
      have q := (ha i).1 x m
      exact ⟨(sm C).mp q,(ex i ⟨x,q⟩).mp (((ha i).2 ⟨x,q⟩).mp m)⟩
    · rintro ⟨hz,t⟩
      obtain ⟨x,rfl⟩ := C.ds.right rfl z hz
      let u : B.K := ⟨x,(sm C).mpr hz⟩
      exact (sm C).mp (((ha i).2 u).mpr ((ex i u).mpr t))
  obtain ⟨g,gg,eg⟩ := internalList C a R dr (by
    intro i b
    exact ⟨fun hb => extSet C.z fun z => ((real i) z).trans (hb z).symm,
      fun e => e ▸ real i⟩)
  obtain ⟨b,c,gb,gc,path⟩ := complete g gg (fun i hi =>
    ⟨_,eg ⟨i,hi⟩,_,ha ⟨i,hi⟩⟩) (largePath C A _ (by
      intro i
      refine ⟨_,eg i,Y i,ha i,?_⟩
      rw [← uses (X i) (Y i) rfl]
      exact hx i))
  refine ⟨b,c,gb,gc,?_⟩
  intro i hi
  obtain ⟨x,y,gx,gy,⟨v,gv,m⟩,rest⟩ := path i hi
  obtain rfl := (gg.1.2 i hi).unique gv (eg ⟨i,hi⟩)
  exact ⟨x,y,gx,gy,((real ⟨i,hi⟩) _ |>.mp ((sm C).mp m)).2,rest⟩


theorem noPath (br : Branch B.small o
    (fun i y => testAt W (s h) A.t (s B.κ) (s i) (s y.val))) : False := by
  obtain ⟨b,c,_,gc,path⟩ := br
  let R := fun i m => ∃ f a d z w u, readAt W A.t i f a d ∧ graphValue W.r (s c) i z ∧
    W.r w (s B.κ) ∧ W.r u (s B.κ) ∧ Codes.join W.r (s h) w u z ∧ graphValue W.r f u m
  have dr : Def₂ W.r R := by
    intro α i m
    unfold R readAt
    repeat' first | apply graphC | apply graphD | apply pairD | apply joinD | apply memC | apply D.and | apply D.ex
  obtain ⟨f,gf,ef⟩ := Tree.select C.z C.ac (s o) R dr (by
    intro j hj
    obtain ⟨i,rfl⟩ := C.ds.right rfl j hj
    let I : Below B.r o := ⟨i,(sm C).mpr hj⟩
    obtain ⟨_,y,_,gy,_⟩ := path i I.property
    obtain ⟨w,u,rfl⟩ := B.small.onto y
    exact ⟨_,_,_,_,_,_,_,A.read I,sv C gy,(sm C).mp w.property,(sm C).mp u.property,
      (sk C w u _).mpr rfl,(pv C _ u _).mpr rfl⟩)
  have eval (i : Below B.r o) {m} (gm : graphValue W.r f (s i.val) m)
      (w u : B.K) (v : graphValue B.r c i.val (B.small.pair w u).val) :
      p (value (A.x i).1 u) = m := by
    obtain ⟨_,_,_,z,x,y,e,gz,hx,hy,k,g⟩ := ef _ _ gm
    obtain ⟨rfl,rfl,rfl⟩ := uniqueRead C.z A.gt e (A.read i)
    obtain ⟨a,rfl⟩ := C.ds.right rfl x hx
    obtain ⟨d,rfl⟩ := C.ds.right rfl y hy
    let X : B.K := ⟨a,(sm C).mpr hx⟩
    let Y : B.K := ⟨d,(sm C).mpr hy⟩
    have eq : B.small.pair X Y = B.small.pair w u := by
      apply Subtype.ext
      apply si C
      exact ((sk C X Y z).mp k).trans
        (((C.ds.graph rfl rfl gc).1.2 _ ((sm C).mp i.property)).unique gz (sv C v))
    rw [← (B.small.inj _ _ _ _ eq).2]
    exact (pv C _ Y _).mp g
  obtain ⟨L,rL,_⟩ := existsRange _ C.z f
  obtain ⟨z,hz,_⟩ := C.wm.1.1
  obtain ⟨m,gm⟩ := (gf.1.1 z).mp hz
  obtain ⟨v,hv,mn⟩ := minimalMember C.z L ⟨m,(rL _).mpr ⟨_,gm⟩⟩
  obtain ⟨j,gj⟩ := (rL _).mp hv
  have hj := (gf.1.1 j).mpr ⟨_,gj⟩
  obtain ⟨i,rfl⟩ := C.ds.right rfl j hj
  have hi := (sm C).mpr hj
  obtain ⟨k,hk,nk⟩ := C.wo.1.2 i hi
  obtain ⟨m',gm'⟩ := (gf.1.1 _).mp ((sm C).mp hk)
  apply mn m' ((rL _).mpr ⟨_,gm'⟩)
  obtain ⟨a,y,_,gy,t,_,step⟩ := path k hk
  obtain ⟨l,gl,rfl⟩ := step i nk
  obtain ⟨w,u,rfl⟩ := B.small.onto l
  let I : Below B.r o := ⟨i,hi⟩
  let K : Below B.r o := ⟨k,hk⟩
  exact (C.dp.mem (eval K gm' _ a gy) (eval I gj w u gl)).mp
    ((testStep C A I K nk w u a).mp t)

omit A C
theorem diagram {T : Iteration.Stage.{u}} {f : T.X → M} (v : View (base W) T f) :
    Diagram T.r W.r (fun x y => f x = y) := by
  constructor
  · rintro x _ y _ rfl rfl
    exact v.inj.eq_iff.symm
  · rintro x _ y _ rfl rfl
    exact ⟨fun m => (v.members _ _).mpr ⟨x,m,rfl⟩,fun m => by
      obtain ⟨z,hz,e⟩ := (v.members _ _).mp m
      exact v.inj e ▸ hz⟩
  · exact fun _ x _ => ⟨f x,rfl⟩
  · rintro x _ rfl y hy
    obtain ⟨z,_,e⟩ := (v.members _ _).mp hy
    exact ⟨z,e⟩

theorem minimal : minimalExpected.{u} := by
  intro M inst W S P Y e s p Z zs vs vp coord close
  have ds : Diagram e.B.r W.r (fun x y => s x = y) := by
    rw [e.supply]
    exact diagram vs
  have dp : Diagram e.B.s W.r (fun x y => p x = y) := by
    rw [e.parent]
    exact diagram vp
  rw [← e.supply] at close zs
  obtain ⟨o,hw,complete⟩ := e.E.complete
  have wo : Omega.leastInductive e.B.r o := (UP.omegaReal _).mp hw
  obtain ⟨wm,cl⟩ := close o wo
  obtain ⟨h,hc⟩ := coding (B := e.B) zs
  have C : Setup W e.B s p o h :=
    ⟨fun σ h => Z σ (.inr h),Z _ (.inl rfl),zs,ds,dp,coord,wo,wm,cl,hc⟩
  change Def₂ W.r (edgeCode W s p e.F) → _
  intro de L dom ne
  by_contra bad
  push Not at bad
  obtain ⟨A⟩ := runExists C de L dom ne bad
  exact noPath C A (smallPath C A e.E e.uses e.agree complete)

end PC2D1.FND06.EvenDescent
