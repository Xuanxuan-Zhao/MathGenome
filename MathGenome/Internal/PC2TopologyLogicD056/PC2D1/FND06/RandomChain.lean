import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomChain
import Batteries.Tactic.OpenPrivate

universe u
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
open Core.Recursion Arithmetic
open private cut restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphOf relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private initialOmega from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open private zfc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
open private tableReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundSandwich
open private insideReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
namespace PC2D1.FND06.BorelForcing
open GroundSandwich GroundDyadic GroundOpenLimit GroundCodes.Coin
namespace Random
variable {W : Set ZFSet.{u}} [Nonempty W] {o a n k s t x : W} {B : Data W}
local notation "E" => rel W
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "s2" i:max => some (some i)
local notation "s3" i:max => some (some (some i))
local notation "s4" i:max => some (some (some (some i)))
local notation "s5" i:max => some (s4 i)
variable {α : Type}

private def mixF (n s x i b : α) :=
  ((Core.mem i n).imp (Core.eval s i b)) ⊓ ((Core.mem i n).not.imp (Core.eval x i b))

private def mix (n s x i b : W) :=
  (E i n → graphValue E s i b) ∧ (¬ E i n → graphValue E x i b)

private theorem splice (Z : modelsZF E) (hs : finiteSeq E a n s) (hx : finiteSeq E a k x) :
    ∃ y, finiteSeq E a k y ∧ ∀ i b, graphValue E y i b → mix n s x i b := by
  obtain ⟨y,g,r⟩ := graphOf Z k (mix n s x) (k := 3)
    (mixF (s2 0) (s2 1) (s2 2) v1 v0) ![n,s,x] (by
      intro i b
      simp only [instanceRel,mixF,sat_inf,sat_imp,memClause,sat_eval,sat_not,Option.elim,mix]
      rfl) (by
      intro i hi
      by_cases h : E i n
      · simpa [mix,h] using hs.1.1.2 i h
      · simpa [mix,h] using hx.1.1.2 i hi)
  refine ⟨y,⟨g,?_⟩,fun i b v => ((r i b).mp v).2⟩
  intro i b v
  have m := ((r i b).mp v).2
  by_cases h : E i n
  · exact hs.2 _ _ (m.1 h)
  exact hx.2 _ _ (m.2 h)

private theorem agree (Z : modelsZF E) {y d : W} (hx : graphOn E x k) (hy : graphOn E y d)
    (p : ∀ i b, graphValue E x i b → graphValue E y i b) : incl E x y := by
  intro z hz
  obtain ⟨i,_,b,l⟩ := hx.2 z hz
  obtain ⟨w,hw,r⟩ := p i b ⟨z,hz,l⟩
  rwa [(pairExists _ Z i b).unique l r]

private theorem part (Z : modelsZF E) (ho : leastInductive E o) (hx : finiteSeq E a o x)
    (hk : E k o) : ∃ y, finiteSeq E a k y ∧ incl E y x := by
  obtain ⟨y,r,_⟩ := existsRestriction _ Z x k
  have l : incl E y x := fun z hz => ((r z).mp hz).1
  exact ⟨y,⟨restrOn Z hx.1 ((omegaOrder _ Z o ho).1 _ hk) r,
    fun i b v => hx.2 _ _ (valSub l v)⟩,l⟩


private def spliceF (n s x y : α) :=
  Core.univ (Core.univ ((Core.eval (s2 y) v1 v0).imp
    (mixF (s2 n) (s2 s) (s2 x) v1 v0)))

private theorem spliceReal (v : α → W) (n s x y : α) :
    Core.satisfies E (spliceF n s x y) v ↔
    ∀ i b, graphValue E (v y) i b → mix (v n) (v s) (v x) i b := by
  simp only [spliceF,mixF,sat_all,sat_imp,sat_inf,sat_eval,memClause,sat_not,Option.elim,mix]

/-- Exchange the common initial segment of x and s. The first output
remembers the lost bits and the second agrees with s on their overlap. -/
private theorem exchange (Z : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) (hs : finiteSeq E a n s) (hk : E k o) {U : W}
    (u : ∀ t, E t U ↔ finiteSeq E a n t ∧ t ≠ s) :
    Fits E (finiteSeq E a k) (Copies E a n (fun y => finiteSeq E a k y ∧ ¬ Inside E U y)) := by
  obtain ⟨X,hX,_⟩ := ((finiteSequences _ Z o ho a).2 k hk).1
  obtain ⟨N,hN,_⟩ := ((finiteSequences _ Z o ho a).2 n hn).1
  obtain ⟨P,hP,_⟩ := existsProduct _ Z N X
  let R := fun x p => ∃ r y, kuratowski E r y p ∧ finiteSeq E a n r ∧ finiteSeq E a k y ∧
    (∀ i b, graphValue E r i b → mix k x s i b) ∧
    (∀ i b, graphValue E y i b → mix n s x i b)
  obtain ⟨f,_,g⟩ := relationOf Z X P R (k := 4)
    (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
      (seqForm (s4 0) (s4 1) v1 ⊓ (seqForm (s4 0) (s4 2) v0 ⊓
      (spliceF (s4 2) v3 (s4 3) v1 ⊓ spliceF (s4 1) (s4 3) v3 v0))))))
    ![a,n,k,s] (by
      intro x p
      simp only [instanceRel,sat_ex,sat_inf,sat_pair,seqSpec,spliceReal,Option.elim,R]
      rfl)
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,m⟩ := splice Z hx hs
    obtain ⟨y,hy,l⟩ := splice Z hs hx
    obtain ⟨p,hp,_⟩ := pairExists _ Z r y
    refine ⟨p,⟨r,hr,y,⟨hy,?_⟩,hp⟩,(g x p).mpr ⟨(hX _).mpr hx,
      (hP _).mpr ⟨r,(hN _).mpr hr,y,(hX _).mpr hy,hp⟩,r,y,hp,hr,hy,m,l⟩⟩
    rintro ⟨t,ht,ty⟩
    obtain ⟨ft,ne⟩ := (u t).mp ht
    apply ne
    apply graphExt Z ft.1 hs.1
    intro i b
    have sub (d) (v : graphValue E t i d) :=
      (l i d (valSub ty v)).1 ((ft.1.1.1 i).mpr ⟨d,v⟩)
    refine ⟨sub b,fun v => ?_⟩
    have hi := (hs.1.1.1 i).mpr ⟨b,v⟩
    obtain ⟨d,w⟩ := (ft.1.1.1 i).mp hi
    rwa [(hs.1.1.2 i hi).unique v (sub d w)]
  intro x z p hx hz v w
  obtain ⟨_,_,r,y,b,hr,hy,m,l⟩ := (g x p).mp v
  obtain ⟨_,_,r',y',b',_,_,m',l'⟩ := (g z p).mp w
  obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ b b').mp rfl
  apply graphExt Z hx.1 hz.1
  intro i d
  by_cases hi : E i k
  · obtain ⟨j,u,v⟩ : ∃ j, graphValue E x i j ∧ graphValue E z i j := by
      by_cases h : E i n
      · obtain ⟨j,t⟩ := (hr.1.1.1 i).mp h
        exact ⟨j,(m i j t).1 hi,(m' i j t).1 hi⟩
      obtain ⟨j,t⟩ := (hy.1.1.1 i).mp hi
      exact ⟨j,(l i j t).2 h,(l' i j t).2 h⟩
    exact ⟨fun e => (hx.1.1.2 i hi).unique u e ▸ v,
      fun e => (hz.1.1.2 i hi).unique v e ▸ u⟩
  exact iff_of_false (fun e => hi ((hx.1.1.1 i).mpr ⟨d,e⟩))
    (fun e => hi ((hz.1.1.1 i).mpr ⟨d,e⟩))

private theorem escape (h : ground W) (ho : leastInductive E o) (ha : Two E a)
    {f : W} (hf : GroundCodes.Cover E o a .null f) (hs : Word E o a s) :
    ∃ x, finiteSeq E a o x ∧ incl E s x ∧ ¬ Covered E o .null f x := by
  have Z := (groundZF W h).2
  obtain ⟨n,hn,fs⟩ := hs
  obtain ⟨N,hN,_⟩ := ((finiteSequences _ Z o ho a).2 n hn).1
  obtain ⟨U,u⟩ := cut Z N (fun t => t ≠ s) (k := 1)
    (Core.eq v0 (some 0)).not ![s] (by
      intro t
      simp only [sat_not,sat_eq,Option.elim]
      rfl)
  simp only [hN] at u
  have hu : OpenTable E o a U := fun t ht => ⟨n,hn,((u t).mp ht).1⟩
  obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
  obtain ⟨V,v⟩ := (hf.1.1.1 m).mp hm
  obtain ⟨hv,b⟩ := hf.2 m hm V v
  by_contra bad
  apply obstruct (zfc h) ho ha hu hv hn nm (fun _ hk => exchange Z ho hn fs hk u) b
  intro x hx
  obtain ⟨t,ft,l⟩ := part Z ho hx hn
  by_cases e : t = s
  · subst t
    exact .inr ((show Covered E o .null f x from
      not_not.mp fun no => bad ⟨x,hx,l,no⟩) m hm V v)
  exact .inl ⟨t,(u t).mpr ⟨ft,e⟩,l⟩

private theorem reflect (h : ground W) (ho : leastInductive E o) (ha : Two E a)
    {f : W} (hf : GroundCodes.Cover E o a .null f) (hs : Word E o a s) (ht : Word E o a t)
    (le : ∀ x, finiteSeq E a o x → incl E s x → ¬ Covered E o .null f x → incl E t x) :
    incl E t s := by
  have Z := (groundZF W h).2
  obtain ⟨n,hn,fs⟩ := hs
  obtain ⟨m,hm,ft⟩ := ht
  have ord := (omegaOrder _ Z o ho).2
  have no (hnm : E n m) : False := by
    obtain ⟨j,v⟩ := (ft.1.1.1 n).mp hnm
    obtain ⟨k,hk,nk⟩ := ho.1.2 n hn
    have same (b) (hb : E b a) : j = b := by
      obtain ⟨r,⟨ap,fr⟩,_⟩ := ((finiteSequences _ Z o ho a).2 n hn).2 s fs |>.2.2 b hb k nk
      obtain ⟨x,hx,rx,out⟩ := escape h ho ha hf (s := r) ⟨k,hk,fr⟩
      have tx := le x hx (fun z hz => rx z ((ap z).mpr (.inl hz))) out
      obtain ⟨p,hp,_⟩ := pairExists _ Z n b
      exact (hx.1.1.2 n hn).unique (valSub tx v) ⟨p,rx p ((ap p).mpr (.inr hp)),hp⟩
    obtain ⟨z,hz,b,hb,ba⟩ := ha
    have zb := (hb z).mpr (.inr rfl)
    have e := (same z ((ba z).mpr (.inl zb))).symm.trans (same b ((ba b).mpr (.inr rfl)))
    exact hz z (e.symm ▸ zb)
  have mn : incl E m n := by
    rcases (ord n hn).2.2.2.1 m hm with l|rfl|l
    · exact (ord n hn).1 m l
    · exact fun _ v => v
    exact (no l).elim
  obtain ⟨x,hx,sx,out⟩ := escape h ho ha hf (s := s) ⟨n,hn,fs⟩
  apply agree Z ft.1 fs.1
  intro i b v
  have hi := mn i ((ft.1.1.1 i).mpr ⟨b,v⟩)
  obtain ⟨d,w⟩ := (fs.1.1.1 i).mp hi
  rwa [(hx.1.1.2 i ((omegaOrder _ Z o ho).1 n hn i hi)).unique
    (valSub (le x hx sx out) v) (valSub sx w)]

theorem cylinders (h : ground W) (ho : leastInductive E o) (ha : Two E a)
    (pres : Presentation E o a .null B) : Cylinders E o a .null B := by
  have words := wordClass h ho ha pres
  obtain ⟨po,_,_,pos,ord,_,_,_,ran,_,le,zero⟩ := pres
  have live {s p} (c : Cylinder E o a B s p) : E p B.P := by
    obtain ⟨hs,b,v,e⟩ := c
    obtain ⟨m,d,den⟩ := ran b p v
    refine (pos p).mpr ⟨m,fun eq => ?_⟩
    obtain ⟨f,hf,l⟩ := (zero d p ⟨b,den,v⟩).mp eq
    obtain ⟨x,hx,sx,out⟩ := escape h ho ha hf hs
    exact out (l x hx (((den.2 x).mp ((e x).mpr ⟨hx,sx⟩)).2))
  refine ⟨fun s hs => ?_,?_,by intro e; cases e⟩
  · obtain ⟨p,c⟩ := words s hs
    exact ⟨p,live c,c⟩
  intro s t p q c d
  apply (ord p q (live c) (live d)).trans
  obtain ⟨hs,b,v,e⟩ := c
  obtain ⟨ht,r,w,g⟩ := d
  apply (le b r p q v w).trans
  constructor
  · rintro ⟨f,hf,l⟩
    apply reflect h ho ha hf hs ht
    intro x hx sx out
    exact ((g x).mp (not_not.mp fun miss => out (l x ((e x).mpr ⟨hx,sx⟩) miss))).2
  intro ts
  obtain ⟨f,hf,_⟩ := (le b b p p v v).mp (po.1.1.2.2.1 p (ran b p v).1)
  refine ⟨f,hf,fun x xb miss => ?_⟩
  obtain ⟨hx,sx⟩ := (e x).mp xb
  exact (miss ((g x).mpr ⟨hx,fun i hi => sx i (ts i hi)⟩)).elim

private def Marks (F D i : W) := ∃ y, E y D ∧ graphValue E F y i
private def marksF (F D i : α) := Core.bex D (Core.eval (some F) v0 (some i))

private def Decode (F b w D : W) :=
  ∀ y, E y D ↔ ∃ i, graphValue E F y i ∧ graphValue E w i b

private def decodeF (F b w D : α) :=
  Core.univ ((Core.mem v0 (some D)).iff (Core.exist
    (Core.eval (s2 F) v1 v0 ⊓ Core.eval (s2 w) v0 (s2 b))))

private theorem decodeReal (v : α → W) (F b w D : α) :
    Core.satisfies E (decodeF F b w D) v ↔ Decode (v F) (v b) (v w) (v D) := by
  simp only [decodeF,sat_all,sat_iff,memClause,sat_ex,sat_inf,sat_eval,Option.elim,Decode]

/-- A table drawn from one level can be encoded by a single finite binary word.
Bound the indices of the entire level before taking the characteristic function. -/
private theorem encode (Z : modelsZF E) (ho : leastInductive E o) (ha : Two E a)
    {S F b z D : W} (hb : E b a) (hz : E z a) (ne : z ≠ b)
    (hs : ∀ y, E y S ↔ Word E o a y) (hf : graphOn E F S)
    (ran : ∀ y i, graphValue E F y i → E i o)
    (inj : ∀ y t i, graphValue E F y i → graphValue E F t i → y = t)
    (hk : E k o) (level : ∀ y, E y D → finiteSeq E a k y) :
    ∃ w, E w S ∧ Decode F b w D := by
  have dom (y) (fy : finiteSeq E a k y) := (hs y).mpr ⟨k,hk,fy⟩
  obtain ⟨m,hm,bound⟩ := levelBound Z ho ha k hk F
    (fun y fy _ _ v _ _ u => (hf.1.2 y (dom y fy)).unique v u)
  let test := fun i d => (Marks F D i → d = b) ∧ (¬ Marks F D i → d = z)
  obtain ⟨w,g,r⟩ := graphOf Z m test (k := 4)
    (((marksF (s2 0) (s2 1) v1).imp (Core.eq v0 (s2 2))) ⊓
      ((marksF (s2 0) (s2 1) v1).not.imp (Core.eq v0 (s2 3)))) ![F,D,b,z] (by
      intro i d
      simp only [instanceRel,marksF,sat_bex,sat_inf,sat_imp,sat_eval,sat_eq,sat_not,
        Option.elim,test,Marks]
      rfl) (by
      intro i _
      by_cases e : Marks F D i <;> simp [test,e])
  refine ⟨w,(hs w).mpr ⟨m,hm,g,?_⟩,?_⟩
  · intro i d v
    have t := ((r i d).mp v).2
    by_cases e : Marks F D i
    · rwa [t.1 e]
    rwa [t.2 e]
  intro y
  constructor
  · intro hy
    have fy := level y hy
    obtain ⟨i,v⟩ := (hf.1.1 y).mp (dom y fy)
    exact ⟨i,v,(r i b).mpr ⟨bound y fy i (ran y i v) v,fun _ => rfl,
      fun no => (no ⟨y,hy,v⟩).elim⟩⟩
  rintro ⟨i,v,u⟩
  have mark : Marks F D i := not_not.mp fun no => ne (((r i b).mp u).2.2 no).symm
  obtain ⟨t,ht,p⟩ := mark
  rwa [inj y t i v p]

private def Thin (o a n U : W) := OpenTable E o a U ∧ MassBound E o a U n
private def thinF (o a n U : α) := tableF o a U ⊓ massForm o a U n

private theorem thinReal (v : α → W) (o a n U : α) :
    Core.satisfies E (thinF o a n U) v ↔ Thin (v o) (v a) (v n) (v U) := by
  simp only [thinF,sat_inf,tableReal,massReal,Thin]

private def Large (o a n D : W) :=
  ∀ U V T, Thin o a n U → Thin o a n V → Thin o a n T →
    ¬ ∀ x, finiteSeq E a o x → Inside E D x → Inside E U x ∨ Inside E V x ∨ Inside E T x

private def largeF (o a n D : α) :=
  Core.univ (Core.univ (Core.univ
    ((thinF (s3 o) (s3 a) (s3 n) v2).imp
    ((thinF (s3 o) (s3 a) (s3 n) v1).imp
    ((thinF (s3 o) (s3 a) (s3 n) v0).imp
    (Core.univ ((seqForm (s4 a) (s4 o) v0).imp
      ((insideF (s4 D) v0).imp (insideF v3 v0 ⊔ (insideF v2 v0 ⊔ insideF v1 v0))))).not)))))

private theorem largeReal (v : α → W) (o a n D : α) :
    Core.satisfies E (largeF o a n D) v ↔ Large (v o) (v a) (v n) (v D) := by
  simp only [largeF,sat_all,sat_imp,thinReal,sat_not,seqSpec,insideReal,sat_or,Option.elim,Large]

private def Approximation (o a Q p n D : W) :=
  Large o a n D ∧ ∃ d G, graphValue E Q d p ∧ Thin o a n G ∧
    ∀ x, finiteSeq E a o x → Inside E D x → ¬ E x d → Inside E G x

private def approxF (o a Q p n D : α) :=
  largeF o a n D ⊓ Core.exist (Core.exist
    (Core.eval (s2 Q) v1 (s2 p) ⊓ (thinF (s2 o) (s2 a) (s2 n) v0 ⊓
      Core.univ ((seqForm (s3 a) (s3 o) v0).imp
        ((insideF (s3 D) v0).imp ((Core.mem v0 v2).not.imp (insideF v1 v0)))))))

private theorem approxReal (v : α → W) (o a Q p n D : α) :
    Core.satisfies E (approxF o a Q p n D) v ↔
      Approximation (v o) (v a) (v Q) (v p) (v n) (v D) := by
  simp only [approxF,sat_inf,largeReal,sat_ex,sat_eval,thinReal,sat_all,sat_imp,seqSpec,
    insideReal,sat_not,memClause,Option.elim,Approximation]

/-- Sandwich a positive compact witness between a clopen set and an open
approximation. Three error tables still cannot cover the compact witness. -/
private theorem approximate (h : ground W) (ho : leastInductive E o) (ha : Two E a)
    (pres : Presentation E o a .null B) {p : W} (hp : E p B.P) :
    ∃ n, E n o ∧ ∃ D, Approximation o a B.Q p n D ∧
      ∃ k, E k o ∧ ∀ y, E y D → finiteSeq E a k y := by
  have Z := (groundZF W h).2
  have H := zfc h
  obtain ⟨_,_,_,pos,_,_,_,_,ran,onto,_,zero⟩ := pres
  obtain ⟨pb,ne⟩ := (pos p).mp hp
  obtain ⟨d,dp⟩ := onto p pb
  obtain ⟨_,c,hc,den⟩ := ran d p dp
  obtain ⟨C,hC,⟨i,hi,big⟩,inc⟩ := compactOfNotSmall H ho ha hc
    (mt (zero c p ⟨d,⟨hc,den⟩,dp⟩).mpr ne)
  obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
  obtain ⟨m,hm,jm⟩ := ho.1.2 j hj
  obtain ⟨n,hn,mn⟩ := ho.1.2 m hm
  obtain ⟨X,r,eq⟩ := regularSets H ho ha hc c.root hc.1
  change ∀ x, finiteSeq E a o x → (E x X ↔ Holds E o c x) at eq
  obtain ⟨U,hU,V,G,_,hG,small,gap⟩ := r n hn
  obtain ⟨k,hk,cover⟩ := levelCover H ho ha hC hU (by
    intro x hx
    exact or_iff_not_imp_left.mpr fun miss =>
      (gap x hx).1 ((eq x hx).mpr (inc x hx miss)))
  obtain ⟨Y,hY,_⟩ := ((finiteSequences _ Z o ho a).2 k hk).1
  obtain ⟨D,hd⟩ := cut Z Y (Inside E U) (k := 1) (insideF (some 0) v0) ![U] (by
    intro y
    simp only [insideReal,Option.elim]
    rfl)
  refine ⟨n,hn,D,⟨?_,d,G,dp,⟨hG,small⟩,?_⟩,k,hk,fun y hy => (hY y).mp ((hd y).mp hy).1⟩
  · intro A L T u v t all
    obtain ⟨R,hR,bR,cR⟩ := unionBound H ho ha hm mn u.1 v.1 u.2 v.2
    obtain ⟨S,hS,bS,cS⟩ := unionBound H ho ha hm mn t.1 t.1 t.2 t.2
    obtain ⟨J,hJ,bJ,cJ⟩ := unionBound H ho ha hj jm hR hS bR bS
    apply obstruct H ho ha hC hJ hi ij big bJ
    intro x hx
    obtain ⟨y,fy,yx⟩ := part Z ho hx hk
    rcases cover y fy with ⟨s,hs,sy⟩|uy
    · exact .inl ⟨s,hs,fun z hz => yx z (sy z hz)⟩
    apply Or.inr
    apply cJ x hx
    rcases all x hx ⟨y,(hd y).mpr ⟨(hY y).mpr fy,uy⟩,yx⟩ with l|l|l
    · exact .inl (cR x hx (.inl l))
    · exact .inl (cR x hx (.inr l))
    exact .inr (cS x hx (.inl l))
  rintro x hx ⟨y,hy,yx⟩ miss
  obtain ⟨s,hs,sy⟩ := ((hd y).mp hy).2
  apply (gap x hx).2.2 ⟨s,hs,fun z hz => yx z (sy z hz)⟩
  exact (gap x hx).2.1 fun e => miss ((den x).mpr ⟨hx,(eq x hx).mp e⟩)

/-- Sharing a code forces a positive intersection. -/
private theorem compatible (h : ground W) (ho : leastInductive E o)
    (pres : Presentation E o a .null B) {p q D : W} (hp : E p B.P) (hq : E q B.P)
    (hn : E n o) (u : Approximation o a B.Q p n D) (v : Approximation o a B.Q q n D) :
    ∃ r, E r B.P ∧ graphValue E B.R r p ∧ graphValue E B.R r q := by
  obtain ⟨large,b,U,bp,hu,l⟩ := u
  obtain ⟨_,d,V,dq,hv,t⟩ := v
  obtain ⟨e,_,g,m⟩ := Quotient.difference h ho pres bp dq
  obtain ⟨f,r,w,j⟩ := Quotient.difference h ho pres bp g
  have meet (x) : E x f ↔ E x b ∧ E x d := by
    rw [j,m]
    tauto
  obtain ⟨po,_,_,pos,ord,_,_,_,ran,_,le,zero⟩ := pres
  obtain ⟨rb,c,hc,den⟩ := ran _ _ w
  have hr : E r B.P := by
    refine (pos r).mpr ⟨rb,fun eq => ?_⟩
    obtain ⟨F,hF,sub⟩ := (zero c r ⟨f,⟨hc,den⟩,w⟩).mp eq
    obtain ⟨T,y⟩ := (hF.1.1.1 n).mp hn
    apply large U V T hu hv (hF.2 n hn T y)
    intro x hx dx
    by_cases xb : E x b
    · by_cases xd : E x d
      · exact .inr (.inr (sub x hx (((den x).mp ((meet x).mpr ⟨xb,xd⟩)).2) n hn T y))
      exact .inr (.inl (t x hx dx xd))
    exact .inl (l x hx dx xb)
  obtain ⟨F,hF,_⟩ := (le f f r r w w).mp (po.1.1.2.2.1 r rb)
  refine ⟨r,hr,(ord r p hr hp).mpr ((le f b r p w bp).mpr ⟨F,hF,?_⟩),
    (ord r q hr hq).mpr ((le f d r q w dq).mpr ⟨F,hF,?_⟩)⟩
  · exact fun x xf no => (no (((meet x).mp xf).1)).elim
  exact fun x xf no => (no (((meet x).mp xf).2)).elim

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def pickF (o a Q F b p y : α) :=
  Core.bex o (Core.exist (Core.exist (Core.exist
    (Core.pair v3 v2 (s4 y) ⊓ (Core.eval (s4 F) v1 v2 ⊓
      (decodeF (s4 F) (s4 b) v1 v0 ⊓ approxF (s4 o) (s4 a) (s4 Q) (s4 p) v3 v0))))))

theorem chain (h : ground W) (ho : leastInductive E o) (ha : Two E a)
    (pres : Presentation E o a .null B) : Core.Forcing.ccc E B.P B.R := by
  intro A ant
  have Z := (groundZF W h).2
  obtain ⟨S,hs,F,hf,ran,inj⟩ := binaryWords h ho ha
  obtain ⟨P,hP,_,⟨K,g,r,l⟩,_⟩ := infiniteSquare _ Z (choiceGround h) o o
    (initialOmega Z ho) ho (fun _ e => e)
  obtain ⟨z,hz,b,hb,ba⟩ := id ha
  have zb := (hb z).mpr (.inr rfl)
  have ne : z ≠ b := fun e => hz z (e.symm ▸ zb)
  let test := fun p y => ∃ n, E n o ∧ ∃ i w D, kuratowski E n i y ∧
    graphValue E F w i ∧ Decode F b w D ∧ Approximation o a B.Q p n D
  obtain ⟨f,funF,spec⟩ := uniform Z (choiceGround h) A P test (n := 5)
    (pickF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) v1 v0) ![o,a,B.Q,F,b] (by
      intro p y
      simp only [instanceRel,pickF,sat_bex,sat_ex,sat_inf,sat_pair,sat_eval,
        decodeReal,approxReal,Option.elim,test]
      rfl) (by
      intro p hp
      obtain ⟨n,hn,D,d,k,hk,t⟩ := approximate h ho ha pres (ant.1 p hp)
      obtain ⟨w,hw,read⟩ := encode Z ho ha ((ba b).mpr (.inr rfl)) ((ba z).mpr (.inl zb))
        ne hs hf ran inj hk t
      obtain ⟨i,v⟩ := (hf.1.1 w).mp hw
      obtain ⟨y,u,_⟩ := pairExists _ Z n i
      exact ⟨y,(hP y).mpr ⟨n,hn,i,ran w i v,u⟩,n,hn,i,w,D,u,v,read,d⟩)
  have small : injectsInto E P o := ⟨K,g,fun x i v => (r i).mpr ⟨x,v⟩,l⟩
  refine ⟨o,ho,injectionTrans Z ⟨f,funF,fun p y v => (spec p y v).1,?_⟩ small⟩
  intro p q y u v
  obtain ⟨_,n,hn,i,w,D,c,d,e,t⟩ := spec p y u
  obtain ⟨_,m,_,j,w',D',c',d',e',t'⟩ := spec q y v
  obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ c c').mp rfl
  have eq := inj w w' i d d'
  subst w'
  have ee : D = D' := extSet Z fun x => (e x).trans (e' x).symm
  subst D'
  have hp := (funF.1.1 p).mpr ⟨y,u⟩
  have hq := (funF.1.1 q).mpr ⟨y,v⟩
  by_contra apart
  exact ant.2 p q hp hq apart (compatible h ho pres (ant.1 p hp) (ant.1 q hq) hn t t')

end Random

theorem randomChain {W : Set ZFSet.{u}} {o a : W} {B : Data W} (h : ground W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .null B) :
    Core.Forcing.ccc (rel W) B.P B.R ∧ Cylinders (rel W) o a .null B := by
  letI : Nonempty W := ⟨o⟩
  exact ⟨Random.chain h ho ha pres, Random.cylinders h ho ha pres⟩

end PC2D1.FND06.BorelForcing
