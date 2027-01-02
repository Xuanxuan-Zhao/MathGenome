import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddRound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPrefixes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvenRound
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalPrefixes
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
universe u

def Interface.Family_conditional : Expected.FamilyType.{u} := Expected.FamilyValue.{u}

variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ J D U B V A : M}

/-- Internal membership in D tests the entire prefix invariant, including
its semantic clauses. This is useful when applying internal induction. -/
structure Choices (W : World M) (P : Data M) (T L R Γ J D U B V : M) : Prop where
  odd : graphOn W.r U D
  even : graphOn W.r V B
  valid : ∀ n s c a q G, W.r (key W n s c a q G) D ↔ Prefix W P T L R Γ n s c a q G
  step : ∀ n s c a q G, W.r (key W n s c a q G) D →
    ∃ d o g u κ r c' e w,
      graphValue W.r U (key W n s c a q G) (output W d o g u κ r) ∧
      graphValue W.r V (W.pair (key W n s c a q G) (output W d o g u κ r))
        (W.pair c' (W.pair e w)) ∧
      Extension W P T L Γ n s c a q G d o g u κ r ∧
      InternalEvenRound.Completion W P T L J R Γ n s a q G d o g u κ r c' e w


set_option maxHeartbeats 1500000 in
theorem choices (even : InternalEvenRound.Expected.extend.{u})
    (odd : InternalOddRound.Expected.extend.{u}) (h : assumptions W P A)
    {H : {C // Hierarchy W C}} {L₁ : M}
    (dh : Defined W H) (lt : listing W P T) (ind : indiscernibles W P H L L₁)
    (con : construction W P H T L L₁ R Γ) :
    ∃ J D U B V, Choices W P T L R Γ J D U B V ∧
      (let z := W.num 0
       W.r (key W z z z z z z) D) := by
  obtain ⟨start,ot,_,_,_,D,U,_,_,gu,du,su⟩ := odd W P A H T L L₁ R Γ h dh lt ind con
  obtain ⟨_,_,J,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et,_,B,V,gv,dv,sv⟩ :=
    even W P A H T L L₁ R Γ h dh lt ind con
  have valid : ∀ n s c a q G, W.r (key W n s c a q G) D ↔ Prefix W P T L R Γ n s c a q G := by
    intro n s c a q G
    rw [du]
    constructor
    · rintro ⟨_,n',s',c',a',q',G',_,_,_,_,_,_,eq,_,pr,_⟩
      simp only [key,D01_09c2.pairEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
      exact pr
    intro pr
    obtain ⟨d,o,g,u,k,r,ex⟩ := ot _ _ _ _ _ _ pr
    exact ⟨_,n,s,c,a,q,G,d,o,g,u,k,r,rfl,rfl,pr,ex⟩
  refine ⟨J,D,U,B,V,⟨gu,gv,valid,?_⟩,(valid _ _ _ _ _ _).mpr start⟩
  intro n s c a q G hd
  obtain ⟨y,hy⟩ := (gu.1.2 _ hd).exists
  obtain ⟨n',s',c',a',q',G',d,o,g,u,k,r,eq,rfl,pr,ex⟩ := (su _ _ hy).1
  simp only [key,D01_09c2.pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨t,e,w,done⟩ := et _ _ _ _ _ _ _ _ _ _ _ _ pr ex
  have mb := (dv (W.pair (key W n' s' c' a' q' G') (output W d o g u k r))).mpr
    ⟨_,n',s',c',a',q',G',d,o,g,u,k,r,t,e,w,rfl,rfl,pr,ex,done⟩
  obtain ⟨z,hz⟩ := (gv.1.2 _ mb).exists
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,t',e',w',eq,rfl,_,_,done'⟩ := sv _ _ hz
  simp only [key,output,D01_09c2.pairEq] at eq
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨_,_,_,_,_,_,_,_,_,hy,hz,ex,done'⟩


open JointFoundations.FND02.Reflection D01_09c2

theorem Choices.definable (ch : Choices W P T L R Γ J D U B V)
    (Z : modelsZF W.r) {α : Type} (n s c a q G : α) :
    Reflection.D W.r (fun v => Prefix W P T L R Γ (v n) (v s) (v c) (v a) (v q) (v G)) := by
  have t : DefTerm W (fun v => key W (v n) (v s) (v c) (v a) (v q) (v G)) := by
    unfold key
    repeat' first | apply tpair Z | apply tvar
  have h : Reflection.D W.r (fun v => ∃ x,
      x = key W (v n) (v s) (v c) (v a) (v q) (v G) ∧ W.r x D) := by
    apply Reflection.D.ex
    exact (t some none).and (dparam none D)
  exact h.cong fun v => by simp only [exists_eq_left, ch.valid]

/-- A transition expressed entirely with graphs, with no stage semantics. -/
def Advance (W : World M) (U V x y z : M) : Prop :=
  ∃ n s c a q G d o g u k r t e w m v p H,
    y = key W n s c a q G ∧ z = key W m v t e p H ∧
    graphValue W.r U y (output W d o g u k r) ∧
    graphValue W.r V (W.pair y (output W d o g u k r)) (W.pair t (W.pair e w)) ∧
    Next W.r n m ∧ InternalEvenRound.Append W n m s x v ∧
    InternalEvenRound.Append W n m q (W.pair x w) p ∧ InternalEvenRound.Append W n m G g H

omit [Nonempty M] in
theorem Choices.advance (ch : Choices W P T L R Γ J D U B V)
    {n s c a q G x : M} (hd : W.r (key W n s c a q G) D) (hx : W.r x P.X) :
    ∃ z, W.r z D ∧ Advance W U V x (key W n s c a q G) z := by
  obtain ⟨d,o,g,u,k,r,t,e,w,hu,hv,_,_,_,_,_,_,_,_,_,_,_,m,H,_,_,_,_,_,_,nm,ag,all⟩ :=
    ch.step _ _ _ _ _ _ hd
  obtain ⟨v,p,av,ap,pr⟩ := all x hx
  exact ⟨_,(ch.valid _ _ _ _ _ _).mpr pr,n,s,c,a,q,G,d,o,g,u,k,r,t,e,w,m,v,p,H,
    rfl,rfl,hu,hv,nm,av,ap,ag⟩

omit [Nonempty M] in
private theorem single {F a i x y : M} (h : graphOn W.r F a)
    (p : graphValue W.r F i x) (q : graphValue W.r F i y) : x = y :=
  (h.1.2 i ((h.1.1 i).mpr ⟨_,p⟩)).unique p q

private theorem appendUnique (Z : modelsZF W.r) {n m s x v v' : M} (nm : Next W.r n m)
    (a : InternalEvenRound.Append W n m s x v) (b : InternalEvenRound.Append W n m s x v') :
    v = v' := by
  have sub {v v' : M} (a : InternalEvenRound.Append W n m s x v)
      (b : InternalEvenRound.Append W n m s x v') : setIncl W.r v v' := by
    intro z hz
    obtain ⟨i,hi,y,py⟩ := a.2.1.2 _ hz
    have p : graphValue W.r v i y := ⟨z,hz,py⟩
    have q : graphValue W.r v' i y := by
      rcases (nm i).mp hi with h|rfl
      · obtain ⟨l,t,ht,pt⟩ := (a.1.1.1.2 i h).exists
        rw [single a.2.1 p (show graphValue W.r v i l from ⟨t,a.1.2 _ ht,pt⟩)]
        exact ⟨t,b.1.2 _ ht,pt⟩
      rw [single a.2.1 p a.2.2]
      exact b.2.2
    obtain ⟨t,ht,pt⟩ := q
    rwa [(pairExists W.r Z _ _).unique py pt]
  exact setExt Z fun _ => ⟨sub a b _,sub b a _⟩

theorem Choices.unique (ch : Choices W P T L R Γ J D U B V)
    (Z : modelsZF W.r) {x y z z' : M}
    (p : Advance W U V x y z) (q : Advance W U V x y z') : z = z' := by
  obtain ⟨n,s,c,a,f,G,d,o,g,u,k,r,t,e,w,m,v,b,H,rfl,rfl,hu,hv,nm,av,ab,ag⟩ := p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_,_,_,eq,rfl,hu',hv',nl,av',ab',ag'⟩ := q
  simp only [key,pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  have eq := single ch.odd hu hu'
  simp only [output,pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  have eq := single ch.even hv hv'
  simp only [pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  obtain rfl : m = l := setExt Z fun i => (nm i).trans (nl i).symm
  rw [appendUnique Z nm av av',appendUnique Z nm ab ab',appendUnique Z nm ag ag']


section Formulas
variable {ι : Type} (Z : modelsZF W.r)
include Z

private theorem dValue {a b : (ι → M) → M} (F : M)
    (da : DefTerm W a) (db : DefTerm W b) :
    Reflection.D W.r (fun s => graphValue W.r F (a s) (b s)) := by
  have t : DefTerm W (fun s => W.pair (a s) (b s)) := by apply tpair Z <;> assumption
  have h : Reflection.D W.r (fun s => ∃ z, z = W.pair (a s) (b s) ∧ W.r z F) := by
    apply Reflection.D.ex
    exact (t some none).and (dparam none F)
  apply h.cong
  intro s
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact ⟨_,hz,W.pairs _ _⟩
  rintro ⟨z,hz,p⟩
  exact ⟨z,(pairExists W.r Z _ _).unique p (W.pairs _ _),hz⟩

omit Z in
private theorem dLetter (f i : ι) {a : (ι → M) → M} (da : DefTerm W a) :
    Reflection.D W.r (fun s => graphValue W.r (s f) (s i) (a s)) := by
  have h : Reflection.D W.r (fun s => ∃ z, z = a s ∧ graphValue W.r (s f) (s i) z) := by
    apply Reflection.D.ex
    exact (da some none).and (graphD _ (some f) (some i) none)
  exact h.cong fun _ => by simp

set_option maxHeartbeats 2000000 in
theorem dAdvance (U V : M) (x y z : ι) :
    Reflection.D W.r (fun s => Advance W U V (s x) (s y) (s z)) := by
  unfold Advance key output InternalEvenRound.Append cut setIncl
  repeat' first
    | refine dGraph _ _
    | refine Reflection.D.mem _ _ _
    | refine dSucc _ _
    | apply teq
    | apply dValue Z
    | apply dLetter
    | apply tpair Z
    | apply tvar
    | apply Reflection.D.ex
    | apply Reflection.D.and
    | apply Reflection.D.all
    | apply Reflection.D.imp
end Formulas


/-- Inductive closure in the ambient model, restricted to the selector domain. -/
def Closed (W : World M) (X D U V root C : M) : Prop :=
  W.r root C ∧ ∀ x y z, W.r x X → W.r y C → W.r z D → Advance W U V x y z → W.r z C

def Least (W : World M) (X D U V root K : M) : Prop :=
  setIncl W.r K D ∧ Closed W X D U V root K ∧
    ∀ C, Closed W X D U V root C → setIncl W.r K C

variable {X root K : M}

private theorem separate (Z : modelsZF W.r) (B : M) (Q : M → Prop)
    (d : Reflection.D W.r (fun s : Unit → M => Q (s ()))) :
    ∃ C, ∀ z, W.r z C ↔ W.r z B ∧ Q z := by
  obtain ⟨_,p,v,hp⟩ := one (P := Q) d
  obtain ⟨c,hc,_⟩ := exactSubset W.r Z p v B
  simp_rw [hp] at hc
  exact ⟨c,hc⟩

private theorem dContains {ι : Type} (a : M) (i : ι) :
    Reflection.D W.r (fun s => W.r a (s i)) :=
  (Reflection.D.mem W.r true false).sub (fun k => if k then .inr a else .inl i)

theorem reachable (Z : modelsZF W.r) (X U V : M) (start : W.r root D) :
    ∃ K, Least W X D U V root K := by
  obtain ⟨C,hc⟩ := separate Z D (fun y => ∀ A, Closed W X D U V root A → W.r y A) (by
    unfold Closed
    repeat' first | refine dAdvance Z _ _ _ _ _ | refine dparam _ _
                  | refine dContains _ _ | refine Reflection.D.mem _ _ _
                  | apply Reflection.D.and | apply Reflection.D.all | apply Reflection.D.imp)
  refine ⟨C,fun y hy => ((hc y).mp hy).1,⟨(hc root).mpr ⟨start,fun _ a => a.1⟩,?_⟩,
    fun A a y hy => ((hc y).mp hy).2 A a⟩
  intro x y z hx hy hz adv
  exact (hc z).mpr ⟨hz,fun A a => a.2 x y z hx (((hc y).mp hy).2 A a) hz adv⟩

theorem Least.induct (least : Least W X D U V root K) (Z : modelsZF W.r)
    (Q : M → Prop) (d : Reflection.D W.r (fun s : Unit → M => Q (s ())))
    (base : Q root)
    (step : ∀ x y z, W.r x X → W.r y K → Q y → W.r z D → Advance W U V x y z → Q z)
    {z : M} (hz : W.r z K) : Q z := by
  obtain ⟨C,hc⟩ := separate Z K Q d
  have cl : Closed W X D U V root C := by
    refine ⟨(hc _).mpr ⟨least.2.1.1,base⟩,?_⟩
    intro x y w hx hy hw a
    obtain ⟨yk,q⟩ := (hc _).mp hy
    exact (hc _).mpr ⟨least.2.1.2 x y w hx yk hw a,step x y w hx yk q hw a⟩
  exact ((hc _).mp (least.2.2 C cl z hz)).2

theorem Least.cases (least : Least W X D U V root K) (Z : modelsZF W.r)
    {z : M} (hz : W.r z K) :
    z = root ∨ ∃ x y, W.r x X ∧ W.r y K ∧ Advance W U V x y z := by
  refine least.induct Z (fun w => w = root ∨ ∃ x y, W.r x X ∧ W.r y K ∧ Advance W U V x y w)
    ?_ (.inl rfl) (fun x y _ hx hy _ _ ad => .inr ⟨x,y,hx,hy,ad⟩) hz
  apply dor
  · exact teq () (tconst root)
  repeat' first | refine dAdvance Z _ _ _ _ _ | refine dparam _ _
                | apply Reflection.D.and | apply Reflection.D.ex


def initial (W : World M) : M :=
  let z := W.num 0
  key W z z z z z z

def AtWord (W : World M) (K n s y : M) : Prop :=
  W.r y K ∧ ∃ c a q G, y = key W n s c a q G

theorem dAtWord (Z : modelsZF W.r) {ι : Type} (K : M) (n s y : ι) :
    Reflection.D W.r (fun v => AtWord W K (v n) (v s) (v y)) := by
  unfold AtWord key
  repeat' first | refine dparam _ _ | apply teq | apply tpair Z | apply tvar
                | apply Reflection.D.and | apply Reflection.D.ex

omit [Nonempty M] in
theorem advanceWord {n s y z x : M} (a : AtWord W K n s y)
    (ad : Advance W U V x y z) (hz : W.r z K) :
    ∃ m v, Next W.r n m ∧ InternalEvenRound.Append W n m s x v ∧ AtWord W K m v z := by
  obtain ⟨_,_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m,v,_,_,eq,ez,_,_,nm,av,_⟩ := ad
  simp only [key,pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨m,v,nm,av,hz,_,_,_,_,ez⟩

theorem readWord (least : Least W P.X D U V (initial W) K) (Z : modelsZF W.r)
    {n s z : M} (a : AtWord W K n s z) :
    (n = W.num 0 ∧ z = initial W) ∨
    ∃ i t y x, Next W.r i n ∧ InternalEvenRound.Append W i n t x s ∧
      AtWord W K i t y ∧ Advance W U V x y z := by
  obtain ⟨hz,_,_,_,_,rfl⟩ := a
  rcases least.cases Z hz with eq|⟨x,y,_,hy,ad⟩
  · refine .inl ⟨?_,eq⟩
    exact (W.pair_injective eq).1
  right
  obtain ⟨i,t,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ey,ez,_,_,nm,av,_⟩ := id ad
  simp only [key,pairEq] at ez
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ez
  exact ⟨i,t,y,x,nm,av,⟨hy,_,_,_,_,ey⟩,ad⟩

set_option maxHeartbeats 1400000 in
theorem allWords (h : assumptions W P A) (ch : Choices W P T L R Γ J D U B V)
    (least : Least W P.X D U V (initial W) K) :
    ∀ n, W.r n P.ω → ∀ s, Omega.finiteSeq W.r P.X n s → ∃! y, AtWord W K n s y := by
  have Z := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r Z _ ho
  refine setInduction Z ?_ ?_
  · unfold Omega.finiteSeq ExistsUnique
    repeat' first | refine dAtWord Z _ _ _ _ | refine dparam _ _ | refine dGraph _ _
                  | refine graphD _ _ _ _ | refine deq _ _ _
                  | apply Reflection.D.imp | apply Reflection.D.all | apply Reflection.D.ex
                  | apply Reflection.D.and
  intro n ih hn s hs
  rcases (fac.2 n hn).2.2.1 with e|⟨i,hi,ni⟩
  · have en : n = W.num 0 := setExt Z fun u => iff_of_false (e u) (W.zero u)
    have es : s = W.num 0 := by
      apply setExt Z
      intro u
      refine iff_of_false (fun hu => ?_) (W.zero u)
      obtain ⟨j,hj,_⟩ := hs.1.2 u hu
      exact e j hj
    subst s n
    refine ⟨initial W,⟨least.2.1.1,_,_,_,_,rfl⟩,?_⟩
    intro y a
    rcases readWord least Z a with b|⟨i,_,_,_,ni,_⟩
    · exact b.2
    exact (W.zero i ((ni i).mpr (.inr rfl))).elim
  have lt : W.r i n := (ni i).mpr (.inr rfl)
  obtain ⟨t,rt,st⟩ := (((finiteSequences W.r Z _ ho P.X).2 n hn).2 s hs).2.1 i
    ((fac.2 _ hn).1 i lt) (fac.1 _ hn i lt) |>.exists
  have ct : cut W.r s i t := ⟨st.1,fun j hj => ((rt j).mp hj).1⟩
  obtain ⟨x,hx⟩ := (hs.1.1.2 i lt).exists
  obtain ⟨y,ay,uy⟩ := ih i lt hi t st
  obtain ⟨z,hz,ad⟩ : ∃ z, W.r z D ∧ Advance W U V x y z := by
    obtain ⟨hy,c,a,q,G,rfl⟩ := ay
    exact ch.advance (least.1 _ hy) (hs.2 _ _ hx)
  obtain ⟨m,v,nm,av,az⟩ := advanceWord ay ad
    (least.2.1.2 x y z (hs.2 _ _ hx) ay.1 hz ad)
  have em : m = n := setExt Z fun j => (nm j).trans (ni j).symm
  subst m
  have ev : v = s := appendUnique Z ni av ⟨ct,hs.1,hx⟩
  subst v
  refine ⟨z,az,?_⟩
  intro z' az'
  rcases readWord least Z az' with ⟨e,_⟩|⟨l,t',y',x',nl,av',ay',ad'⟩
  · exact (W.zero i (e ▸ lt)).elim
  obtain rfl := uniquePred Z ni nl
  obtain rfl := cutEq Z hs.1 ct av'.1
  obtain rfl := single hs.1 hx av'.2.2
  obtain rfl := uy y' ay'
  exact ch.unique Z ad' ad


structure Collected (W : World M) (P : Data M) (K F : M) : Prop where
  graph : ∃ d, graphOn W.r F d ∧ ∀ s, W.r s d ↔ word W.r P.ω P.X s
  entry : ∀ s n c a q G, Entry W F s n c a q G ↔ W.r (key W n s c a q G) K

theorem collect (h : assumptions W P A) (ch : Choices W P T L R Γ J D U B V)
    (least : Least W P.X D U V (initial W) K) : ∃ F, Collected W P K F := by
  have Z := zf h
  obtain ⟨d,hd⟩ := (finiteSequences W.r Z _ (D01_09e1.omega h) P.X).1.exists
  let Q (s y : M) := ∃ n, graphOn W.r s n ∧ AtWord W K n s y
  obtain ⟨_,φ,v,e⟩ := Reflection.D.binary (R := Q) (E := W.r) (by
    unfold Q
    apply Reflection.D.ex
    exact (dGraph _ _).and (dAtWord Z K _ _ _))
  obtain ⟨F,g,eq⟩ := (exactGraph W.r Z φ v d (by
    intro s hs
    simp only [e]
    obtain ⟨n,hn,sn⟩ := (hd s).mp hs
    obtain ⟨y,ay,uy⟩ := allWords h ch least n hn s sn
    refine ⟨y,⟨n,sn.1,ay⟩,?_⟩
    rintro z ⟨m,sm,az⟩
    obtain rfl : n = m := setExt Z fun j => (sn.1.1.1 j).trans (sm.1.1 j).symm
    exact uy z az)).exists
  refine ⟨F,⟨d,g,hd⟩,?_⟩
  intro s n c a q G
  unfold Entry
  rw [eq,e]
  constructor
  · rintro ⟨_,_,_,hk,_⟩
    exact hk
  intro hk
  have pr := (ch.valid _ _ _ _ _ _).mp (least.1 _ hk)
  exact ⟨(hd s).mpr ⟨n,pr.1,pr.2.1⟩,n,pr.2.1.1,hk,c,a,q,G,rfl⟩

variable {F : M}

omit [Nonempty M] in
theorem runChoices (ch : Choices W P T L R Γ J D U B V)
    (least : Least W P.X D U V (initial W) K) (col : Collected W P K F) :
    Recurs W P T L R Γ F := by
  refine ⟨J,D,U,B,V,ch.odd,ch.even,?_⟩
  intro s n c a q G en
  have hk := (col.entry _ _ _ _ _ _).mp en
  obtain ⟨d,o,g,u,k,r,t,e,w,hu,hv,ex,comp⟩ := ch.step _ _ _ _ _ _ (least.1 _ hk)
  refine ⟨d,o,g,u,k,r,t,e,w,hu,hv,ex,comp,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,H,_,_,_,_,_,_,nm,ag,all⟩ := comp
  intro x hx
  obtain ⟨v,p,av,ap,pr⟩ := all x hx
  exact ⟨m,v,p,H,nm,av,ap,ag,(col.entry _ _ _ _ _ _).mpr
    (least.2.1.2 x _ _ hx hk ((ch.valid _ _ _ _ _ _).mpr pr)
      ⟨n,s,c,a,q,G,d,o,g,u,k,r,t,e,w,m,v,p,H,rfl,rfl,hu,hv,nm,av,ap,ag⟩)⟩


omit [Nonempty M] in
theorem previousEdge (ch : Choices W P T L R Γ J D U B V)
    {n s c a q G m v t e p H x : M}
    (hd : W.r (key W n s c a q G) D)
    (ad : Advance W U V x (key W n s c a q G) (key W m v t e p H)) :
    Next W.r n m ∧ cut W.r v n s ∧ cut W.r p n q ∧ cut W.r H n G ∧
      InternalEvaluation.Same W.r c t a ∧ Ancestor W.r P.ω t a e := by
  obtain ⟨d,o,g,u,k,r,t',e',w,hu,hv,ex,comp⟩ := ch.step _ _ _ _ _ _ hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ey,ez,hu',hv',nm,av,ap,ag⟩ := ad
  simp only [key,pairEq] at ey ez
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ey
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ez
  have eq := single ch.odd hu hu'
  simp only [output,pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  have eq := single ch.even hv hv'
  simp only [pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  refine ⟨nm,av.1,ap.1,ag.1,?_,?_⟩
  · exact fun i hi y => (ex.2.1 i hi y).trans
      (comp.2.1 i ((ex.1 i).mpr (.inl hi)) y)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,edge,_⟩ := comp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,_⟩ := edge
  exact map.1

private theorem nodeOf (h : assumptions W P A) {c a i : M}
    (fin : InternalIteration.Finite W.r P.ω c a) (le : Le W.r i a) :
    Node W.r P.ω c i := by
  have fac := omegaOrder W.r (zf h) _ (D01_09e1.omega h)
  have hi := le.elim (fac.1 _ fin.1 i) (fun eq => eq.symm ▸ fin.1)
  refine ⟨hi,?_⟩
  rcases (fac.2 i hi).2.2.1 with z|⟨j,_,ji⟩
  · exact .inl z
  have lt := (ji j).mpr (.inr rfl)
  have ja := le.elim (fun ia => (fac.2 _ fin.1).1 i ia j lt) (fun eq => eq ▸ lt)
  obtain ⟨x,hx⟩ := (fin.2.2.1.1.2 _ ja).exists
  exact .inr ⟨j,x,ji,hx⟩

private theorem dAncestor {ι : Type} (o : M) (t i j : ι) :
    Reflection.D W.r (fun s => Ancestor W.r o (s t) (s i) (s j)) := by
  unfold Ancestor Node Link Parent Pad Active InternalIteration.Zero InternalIteration.Le
  repeat' first | refine ExtenderTruth.Codes.pairD _ _ _ _
                | refine dparam _ _ | refine dSucc _ _ | refine graphD _ _ _ _
                | apply Reflection.D.neg
                | refine Reflection.D.mem _ _ _ | refine deq _ _ _
                | apply Reflection.D.imp | apply Reflection.D.all | apply Reflection.D.ex
                | apply Reflection.D.and | apply dor


theorem stagesOf (st : InternalStages.Expected.stages.{u}) (h : assumptions W P A)
    {c a : M} (fin : InternalIteration.Finite W.r P.ω c a) :
    InternalStages.Result W.r P.ω c a :=
  st W.r (zfc h) _ (D01_09e1.omega h) c a (.inl fin.1) fin.2

private theorem sameCut {c t a b : M} (_Z : modelsZF W.r) (ct : cut W.r t a c)
    (gt : graphOn W.r t b) : InternalEvaluation.Same W.r c t a := by
  intro i hi y
  refine ⟨gvSub ct.2,fun gy => ?_⟩
  obtain ⟨x,hx⟩ := (ct.1.1.2 _ hi).exists
  rwa [vals gt gy (gvSub ct.2 hx)]

private theorem dKey (Z : modelsZF W.r) {ι : Type} (K : M) (n s c a q G : ι) :
    Reflection.D W.r (fun v => W.r (key W (v n) (v s) (v c) (v a) (v q) (v G)) K) := by
  have h : Reflection.D W.r (fun v => ∃ x,
      x = key W (v n) (v s) (v c) (v a) (v q) (v G) ∧ W.r x K) := by
    unfold key
    repeat' first | refine dparam _ _ | apply teq | apply tpair Z | apply tvar
                  | apply Reflection.D.and | apply Reflection.D.ex
  exact h.cong fun _ => by simp

set_option maxHeartbeats 2000000 in
theorem compareWords (st : InternalStages.Expected.stages.{u}) (h : assumptions W P A)
    (ch : Choices W P T L R Γ J D U B V)
    (least : Least W P.X D U V (initial W) K) (col : Collected W P K F) :
    ∀ n t d b p H, W.r (key W n t d b p H) K →
    ∀ m s c a q G, W.r (key W m s c a q G) K → setIncl W.r s t →
      Le W.r m n ∧ cut W.r d a c ∧ cut W.r p m q ∧ cut W.r H m G ∧ Ancestor W.r P.ω d a b := by
  have Z := zf h
  have fac := omegaOrder W.r Z _ (D01_09e1.omega h)
  obtain ⟨_,gf,_⟩ := col.graph
  refine setInduction Z ?_ ?_
  · unfold cut setIncl InternalIteration.Le
    repeat' first | refine dKey Z _ _ _ _ _ _ _ | refine dAncestor _ _ _ _
                  | refine dGraph _ _ | refine Reflection.D.mem _ _ _ | refine deq _ _ _
                  | apply Reflection.D.imp | apply Reflection.D.all | apply Reflection.D.and | apply dor
  intro n ih t d b p H ht m s c a q G hs inc
  have pt := (ch.valid _ _ _ _ _ _).mp (least.1 _ ht)
  have ps := (ch.valid _ _ _ _ _ _).mp (least.1 _ hs)
  have ft := pt.2.2.2.1
  have fs := ps.2.2.2.1
  have hb := nodeOf h ft (.inr rfl)
  have mn : Le W.r m n := by
    rcases (fac.2 n pt.1).2.2.2.1 m ps.1 with l|e|l
    · exact .inl l
    · exact .inr e
    obtain ⟨x,hx⟩ := (ps.2.1.1.1.2 _ l).exists
    exact ((fac.2 _ pt.1).2.1 ((pt.2.1.1.1.1 n).mpr ⟨_,gvSub inc hx⟩)).elim
  refine ⟨mn,?_⟩
  rcases mn with l|rfl
  · have atT : AtWord W K n t (key W n t d b p H) := ⟨ht,d,b,p,H,rfl⟩
    rcases readWord least Z atT with ⟨e,_⟩|⟨i,v,y,x,ni,av,ay,ad⟩
    · exact (W.zero m (e ▸ l)).elim
    obtain ⟨hy,r,f,w,Y,rfl⟩ := ay
    obtain ⟨_,_,cw,cy,same,anc⟩ := previousEdge ch (least.1 _ hy) ad
    have pv := (ch.valid _ _ _ _ _ _).mp (least.1 _ hy)
    have fv := pv.2.2.2.1
    have sv : setIncl W.r s v := by
      apply graphSub Z ps.2.1.1
      intro j jm z gz
      have ji : W.r j i := by
        rcases (ni m).mp l with mi|rfl
        · exact (fac.2 i pv.1).1 m mi j jm
        exact jm
      exact (sameCut Z av.1 pt.2.1.1 j ji z).mpr (gvSub inc gz)
    obtain ⟨_,cc,cq,cg,aa⟩ := ih i ((ni i).mpr (.inr rfl)) v r f w Y hy m s c a q G hs sv
    have sub : setIncl W.r r d := graphSub Z fv.2.2.1 fun j hj z => (same j hj z).mp
    have stab := ((stagesOf st h fv).stable f (nodeOf h fv (.inr rfl)) d same).1
    have ab := ((stab.1 f (.inr rfl)).2.2 a aa.2.2.1).1.mp aa
    refine ⟨⟨cc.1,fun j hj => sub _ (cc.2 j hj)⟩,⟨cq.1,fun j hj => cw.2 _ (cq.2 j hj)⟩,
      ⟨cg.1,fun j hj => cy.2 _ (cg.2 j hj)⟩,ab.1,hb,?_,?_⟩
    · rcases ab.2.2.1 with af|rfl
      · rcases anc.2.2.1 with fb|rfl
        · exact .inl ((fac.2 b ft.1).1 f fb a af)
        exact .inl af
      exact anc.2.2.1
    intro C bc closed
    apply ab.2.2.2 C (anc.2.2.2 C bc closed)
    intro j k kc kf link
    apply closed j k kc _ link
    rcases kf with kf|rfl
    · rcases anc.2.2.1 with fb|rfl
      · exact .inl ((fac.2 b ft.1).1 f fb k kf)
      exact .inl kf
    exact anc.2.2.1
  have eq : s = t := cutEq Z pt.2.1.1 ⟨ps.2.1.1,inc⟩ ⟨pt.2.1.1,fun _ => id⟩
  subst t
  have eq := vals gf ((col.entry _ _ _ _ _ _).mpr hs) ((col.entry _ _ _ _ _ _).mpr ht)
  simp only [key,pairEq] at eq
  obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨⟨fs.2.2.1,fun _ => id⟩,⟨ps.2.2.2.2.2.1,fun _ => id⟩,
    ⟨ps.2.2.2.2.2.2.1,fun _ => id⟩,hb,hb,.inr rfl,fun _ hc _ => hc⟩


section MapFormulas
variable {ι : Type}
local macro "deriveFormula" : tactic => `(tactic|
  repeat' first
    | refine ExtenderTruth.Codes.pairD _ _ _ _
    | refine dparam _ _
    | refine dSucc _ _
    | refine graphD _ _ _ _
    | refine dGraph _ _
    | refine Reflection.D.mem _ _ _
    | refine Reflection.D.ord _ _
    | refine deq _ _ _
    | apply Reflection.D.neg
    | apply Reflection.D.imp
    | apply Reflection.D.all
    | apply Reflection.D.ex
    | apply Reflection.D.and
    | apply dor
    | apply diff)

set_option maxHeartbeats 800000 in
private theorem dCoding (p a : ι) :
    Reflection.D W.r (fun s => Coding W.r (s p) (s a)) := by
  unfold Coding ExistsUnique Pair PreExtender.PairBefore PreExtender.Maximum
  deriveFormula

private theorem dBound (v : ι) : Reflection.D W.r (fun s => Bound W.r (s v)) := by
  unfold InternalIteration.Bound InternalIteration.Zero setIncl
  deriveFormula

set_option maxHeartbeats 1200000 in
private theorem dCollapse (p k r g c : ι) :
    Reflection.D W.r (fun s => Collapse W.r (s p) (s k) (s r) (s g) (s c)) := by
  unfold Collapse InternalIteration.Rep InternalIteration.Name Atom Binary Pair
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact dCoding _ _
  apply Reflection.D.and
  · exact dCoding _ _
  deriveFormula

private theorem dStep (t v d i a c : ι) :
    Reflection.D W.r (fun s => InternalIteration.Step W.r (s t) (s v) (s d) (s i) (s a) (s c)) := by
  unfold InternalIteration.Step Pad Active InternalIteration.Zero InternalIteration.Le InternalIteration.Name
  repeat' first | refine dCollapse _ _ _ _ _ | refine ExtenderTruth.Codes.pairD _ _ _ _
                | refine graphD _ _ _ _ | refine Reflection.D.mem _ _ _ | refine deq _ _ _
                | apply Reflection.D.neg | apply Reflection.D.all
                | apply Reflection.D.ex | apply Reflection.D.and | apply dor | apply diff

private theorem dCalculation (t j v d u : ι) :
    Reflection.D W.r (fun s => Calculation W.r (s t) (s j) (s v) (s d) (s u)) := by
  unfold Calculation InternalIteration.Zero
  repeat' first | refine dStep _ _ _ _ _ _ | refine dBound _ | refine dSucc _ _
                | refine graphD _ _ _ _ | refine dGraph _ _ | refine Reflection.D.mem _ _ _
                | apply Reflection.D.neg | apply Reflection.D.imp | apply Reflection.D.all
                | apply Reflection.D.ex | apply Reflection.D.and

private theorem dNode (o : M) (t j : ι) :
    Reflection.D W.r (fun s => Node W.r o (s t) (s j)) := by
  unfold Node InternalIteration.Zero
  deriveFormula

theorem dDomain (o : M) (t j x : ι) :
    Reflection.D W.r (fun s => InternalIteration.Domain W.r o (s t) (s j) (s x)) := by
  unfold InternalIteration.Domain
  repeat' first | refine dNode _ _ _ | refine dCalculation _ _ _ _ _
                | refine graphD _ _ _ _ | refine Reflection.D.mem _ _ _
                | apply Reflection.D.ex | apply Reflection.D.and

private theorem dEdge (o : M) (t b n x y : ι) :
    Reflection.D W.r (fun s => Edge W.r o (s t) (s b) (s n) (s x) (s y)) := by
  unfold Edge QuotientName InternalIteration.Name Active Pad InternalIteration.Zero
  repeat' first | refine dNode _ _ _ | refine dCalculation _ _ _ _ _
                | refine ExtenderTruth.Codes.pairD _ _ _ _ | refine dSucc _ _ | refine dGraph _ _
                | refine graphD _ _ _ _ | refine Reflection.D.mem _ _ _ | refine deq _ _ _
                | apply Reflection.D.neg | apply Reflection.D.imp | apply Reflection.D.all
                | apply Reflection.D.ex | apply Reflection.D.and | apply dor

theorem dMap (o : M) (t i j x y : ι) :
    Reflection.D W.r (fun s => Map W.r o (s t) (s i) (s j) (s x) (s y)) := by
  unfold Map Link Parent Active Pad InternalIteration.Zero
  repeat' first | refine dAncestor _ _ _ _ | refine dDomain _ _ _ _ | refine dEdge _ _ _ _ _ _
                | refine ExtenderTruth.Codes.pairD _ _ _ _ | refine dSucc _ _ | refine dGraph _ _
                | refine graphD _ _ _ _ | refine Reflection.D.mem _ _ _ | refine deq _ _ _
                | apply Reflection.D.neg | apply Reflection.D.imp | apply Reflection.D.all
                | apply Reflection.D.ex | apply Reflection.D.and | apply dor | apply diff
end MapFormulas

private theorem collectPartial (Z : modelsZF W.r) (L : M) (Q : M → M → Prop)
    (d : Def₂ W.r Q) (bound : ∀ z y, Q z y → W.r z L)
    (uniq : ∀ z x y, Q z x → Q z y → x = y) :
    ∃ a f, graphOn W.r f a ∧ ∀ z y, graphValue W.r f z y ↔ Q z y := by
  obtain ⟨a,ha⟩ := separate Z L (fun z => ∃ y, Q z y)
    (Reflection.D.ex (d (some ()) none))
  obtain ⟨_,φ,v,e⟩ := Reflection.D.binary (R := Q) (d true false)
  obtain ⟨f,g,hf⟩ := (exactGraph W.r Z φ v a (by
    intro z hz
    simp only [e]
    obtain ⟨y,hy⟩ := ((ha z).mp hz).2
    exact ⟨y,hy,fun x hx => uniq z x y hx hy⟩)).exists
  refine ⟨a,f,g,fun z y => ?_⟩
  rw [hf,e,ha]
  exact ⟨And.right,fun q => ⟨⟨bound _ _ q,_,q⟩,q⟩⟩

omit [Nonempty M] in
private theorem prodMem {a b r x y : M} (h : isProduct W.r a b r) (hx : W.r x a)
    (hy : W.r y b) : W.r (W.pair x y) r :=
  (h _).mpr ⟨_,hx,_,hy,W.pairs _ _⟩

private theorem dEntry (Z : modelsZF W.r) {ι : Type} (F : M) (s n c a q G : ι) :
    Reflection.D W.r (fun v => Entry W F (v s) (v n) (v c) (v a) (v q) (v G)) := by
  unfold Entry key
  apply dValue Z
  all_goals repeat' first | apply tpair Z | apply tvar

structure Diagram (W : World M) (P : Data M) (T L R Γ F : M) : Prop where
  graph : ∃ D, graphOn W.r F D ∧ ∀ s, W.r s D ↔ word W.r P.ω P.X s
  start : let z := W.num 0
          Entry W F z z z z z z
  total : ∀ s n, W.r n P.ω → Omega.finiteSeq W.r P.X n s → ∃ c a q G, Entry W F s n c a q G
  valid : ∀ s n c a q G, Entry W F s n c a q G → Prefix W P T L R Γ n s c a q G
  stages : ∀ s n c a q G, Entry W F s n c a q G → InternalStages.Result W.r P.ω c a
  recursion : Recurs W P T L R Γ F
  compare : ∀ s m c a q G t n d b p H, Entry W F s m c a q G → Entry W F t n d b p H →
    setIncl W.r s t → Le W.r m n ∧ cut W.r d a c ∧ cut W.r p m q ∧
      cut W.r H m G ∧ InternalEvaluation.Stable W.r P.ω c d a ∧ Ancestor W.r P.ω d a b

theorem diagram (even : InternalEvenRound.Expected.extend.{u})
    (odd : InternalOddRound.Expected.extend.{u}) (st : InternalStages.Expected.stages.{u})
    (h : assumptions W P A) {H : {C // Hierarchy W C}} {L₁ : M}
    (dh : Defined W H) (lt : listing W P T) (ind : indiscernibles W P H L L₁)
    (con : construction W P H T L L₁ R Γ) : ∃ F, Diagram W P T L R Γ F := by
  obtain ⟨J,D,U,B,V,ch,start⟩ := choices even odd h dh lt ind con
  obtain ⟨K,least⟩ := reachable (root := initial W) (zf h) P.X U V start
  obtain ⟨F,col⟩ := collect h ch least
  have valid := fun s n c a q G (en : Entry W F s n c a q G) =>
    (ch.valid _ _ _ _ _ _).mp (least.1 _ ((col.entry _ _ _ _ _ _).mp en))
  refine ⟨F,col.graph,(col.entry _ _ _ _ _ _).mpr least.2.1.1,?_,valid,?_,
    runChoices ch least col,?_⟩
  · intro s n hn sn
    obtain ⟨_,⟨hy,c,a,q,G,rfl⟩,_⟩ := allWords h ch least n hn s sn
    exact ⟨c,a,q,G,(col.entry _ _ _ _ _ _).mpr hy⟩
  · intro s n c a q G en
    exact stagesOf st h (valid _ _ _ _ _ _ en).2.2.2.1
  intro s m c a q G t n d b p Y es et inc
  obtain ⟨mn,cc,cq,cg,anc⟩ := compareWords st h ch least col _ _ _ _ _ _
    ((col.entry _ _ _ _ _ _).mp et) _ _ _ _ _ _ ((col.entry _ _ _ _ _ _).mp es) inc
  have fs := (valid _ _ _ _ _ _ es).2.2.2.1
  have ft := (valid _ _ _ _ _ _ et).2.2.2.1
  exact ⟨mn,cc,cq,cg,((stagesOf st h fs).stable _ (nodeOf h fs (.inr rfl)) _
    (sameCut (zf h) cc ft.2.2.1)).1,anc⟩

variable (diag : Diagram W P T L R Γ F)
include diag

theorem Diagram.tables (Z : modelsZF W.r) : Tables W P F := by
  intro b
  obtain ⟨D,gf,hd⟩ := diag.graph
  obtain ⟨a,ha⟩ := (existsProduct W.r Z P.ω b).exists
  obtain ⟨r,hr⟩ := (existsProduct W.r Z P.ω a).exists
  obtain ⟨l,hl⟩ := (existsProduct W.r Z D r).exists
  apply collectPartial Z l
  · intro ι z y
    unfold InternalIteration.Le
    repeat' first | refine dEntry Z _ _ _ _ _ _ _ | refine dMap _ _ _ _ _ _
                  | refine dparam _ _ | refine deq _ _ _ | refine Reflection.D.mem _ _ _
                  | apply teq | apply tpair Z | apply tvar
                  | apply Reflection.D.ex | apply Reflection.D.and | apply dor
  · rintro _ _ ⟨s,n,c,e,q,G,i,j,x,en,_,xb,rfl,mp⟩
    exact prodMem hl ((gf.1.1 s).mpr ⟨_,en⟩)
      (prodMem hr mp.1.1.1 (prodMem ha mp.1.2.1.1 xb))
  rintro _ y y' ⟨s,n,c,e,q,G,i,j,x,en,le,_,rfl,mp⟩
    ⟨_,_,_,_,_,_,_,_,_,en',_,_,eq,mp'⟩
  simp only [pairEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have eq := vals gf en en'
  simp only [key,pairEq] at eq
  obtain ⟨rfl,_,rfl,rfl,rfl,rfl⟩ := eq
  have ev := (diag.stages _ _ _ _ _ _ en).evaluated _ mp.1.2.1
  have dom : InternalIteration.Domain W.r P.ω c i x := by
    obtain ⟨_,_,_,_,_,hi,_,all,_⟩ := id mp
    exact all _ _ hi
  exact (ev.total _ _ (.inr rfl) mp.1 _ dom).unique mp mp'


omit diag in
def Last (W : World M) (P : Data M) (F s : M) : Set M :=
  {x | ∃ n c a q G, Entry W F s n c a q G ∧ InternalIteration.Domain W.r P.ω c a x}

omit diag in
def Cross (W : World M) (P : Data M) (F s t x y : M) :=
  ∃ m c a q G n d b p H, Entry W F s m c a q G ∧ Entry W F t n d b p H ∧
    setIncl W.r s t ∧ Map W.r P.ω d a b x y

omit [Nonempty M] in
theorem Diagram.last {s n c a q G : M} (en : Entry W F s n c a q G) :
    Last W P F s = InternalIteration.Domain W.r P.ω c a := by
  obtain ⟨_,gf,_⟩ := diag.graph
  ext x
  refine ⟨?_,fun dx => ⟨_,_,_,_,_,en,dx⟩⟩
  rintro ⟨_,_,_,_,_,en',dx⟩
  have eq := vals gf en en'
  simp only [key,pairEq] at eq
  obtain ⟨rfl,_,rfl,rfl,rfl,rfl⟩ := eq
  exact dx

omit [Nonempty M] in
theorem Diagram.cross {s m c a q G t n d b p H x y : M}
    (es : Entry W F s m c a q G) (et : Entry W F t n d b p H) (inc : setIncl W.r s t) :
    Cross W P F s t x y ↔ Map W.r P.ω d a b x y := by
  obtain ⟨_,gf,_⟩ := diag.graph
  refine ⟨?_,fun mp => ⟨_,_,_,_,_,_,_,_,_,_,es,et,inc,mp⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,es',et',_,mp⟩
  have e := vals gf es es'
  have f := vals gf et et'
  simp only [key,pairEq] at e f
  obtain ⟨rfl,_,rfl,rfl,rfl,rfl⟩ := e
  obtain ⟨rfl,_,rfl,rfl,rfl,rfl⟩ := f
  exact mp

omit [Nonempty M] in
theorem Diagram.read {s m c a q G t n d b p H x : M}
    (es : Entry W F s m c a q G) (et : Entry W F t n d b p H) (inc : setIncl W.r s t) :
    (x ∈ Last W P F s ↔ InternalIteration.Domain W.r P.ω d a x) ∧
    (x ∈ Last W P F s → ∃! y, Cross W P F s t x y) := by
  obtain ⟨_,_,_,_,stable,anc⟩ := diag.compare _ _ _ _ _ _ _ _ _ _ _ _ es et inc
  have eq : x ∈ Last W P F s ↔ InternalIteration.Domain W.r P.ω d a x := by
    rw [diag.last es]
    exact (stable.1 _ (.inr rfl)).1 x
  refine ⟨eq,fun hx => ?_⟩
  have ev := (diag.stages _ _ _ _ _ _ et).evaluated _ anc.2.1
  simp only [diag.cross es et inc]
  exact ev.total _ _ (.inr rfl) anc x (eq.mp hx)

omit diag in
omit [Nonempty M] in
private theorem mapSource {c i j x y : M} (mp : Map W.r P.ω c i j x y) :
    InternalIteration.Domain W.r P.ω c i x := by
  obtain ⟨_,_,_,_,_,hi,_,all,_⟩ := mp
  exact all _ _ hi

theorem Diagram.functionGraph (Z : modelsZF W.r) (b : M) :
    ∃ a f, graphOn W.r f a ∧ ∀ z y, graphValue W.r f z y ↔
      ∃ s t x, z = W.pair (W.pair s t) x ∧ W.r x b ∧ Cross W P F s t x y := by
  obtain ⟨D,gf,_⟩ := diag.graph
  obtain ⟨r,hr⟩ := (existsProduct W.r Z D D).exists
  obtain ⟨l,hl⟩ := (existsProduct W.r Z r b).exists
  apply collectPartial Z l
  · intro ι z y
    unfold Cross setIncl
    repeat' first | refine dEntry Z _ _ _ _ _ _ _ | refine dMap _ _ _ _ _ _
                  | refine dparam _ _ | refine Reflection.D.mem _ _ _
                  | apply teq | apply tpair Z | apply tvar
                  | apply Reflection.D.ex | apply Reflection.D.and
                  | apply Reflection.D.all | apply Reflection.D.imp
  · rintro _ _ ⟨s,t,x,rfl,xb,_,_,_,_,_,_,_,_,_,_,es,et,_⟩
    exact prodMem hl (prodMem hr ((gf.1.1 _).mpr ⟨_,es⟩) ((gf.1.1 _).mpr ⟨_,et⟩)) xb
  rintro _ y y' ⟨s,t,x,rfl,_,cr⟩ ⟨_,_,_,eq,_,cr'⟩
  simp only [pairEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,es,et,inc,mp⟩ := id cr
  have rd := diag.read (x := x) es et inc
  exact (rd.2 (rd.1.mpr (mapSource mp))).unique cr cr'

theorem Diagram.evenMaps (Z : modelsZF W.r) :
    ∃ j, Homogeneity.restrictions W.r P.ω P.X (Last W P F) j ∧
      ∀ s t x y, Cross W P F s t x y → j s t x = y := by
  classical
  let j (s t x : M) := if h : ∃ y, Cross W P F s t x y then h.choose else W.num 0
  have eval (s t x y : M) (cr : Cross W P F s t x y) : j s t x = y := by
    have h := Exists.intro y cr
    rw [show j s t x = h.choose by simp [j,h]]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,es,et,inc,mp⟩ := id cr
    have rd := diag.read (x := x) es et inc
    exact (rd.2 (rd.1.mpr (mapSource mp))).unique h.choose_spec cr
  refine ⟨j,?_,eval⟩
  intro b
  obtain ⟨a,f,g,eq⟩ := diag.functionGraph Z b
  refine ⟨f,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨z,_,y,py⟩ := g.2 p hp
    obtain ⟨s,t,x,rfl,xb,cr⟩ := (eq z y).mp ⟨p,hp,py⟩
    rw [← eval s t x y cr] at py
    obtain ⟨m,_,_,_,_,n,_,_,_,_,es,et,inc,mp⟩ := cr
    have ps := diag.valid _ _ _ _ _ _ es
    have pt := diag.valid _ _ _ _ _ _ et
    exact ⟨s,t,x,_,_,⟨m,ps.1,ps.2.1⟩,⟨n,pt.1,pt.2.1⟩,inc,xb,
      (diag.read es et inc).1.mpr (mapSource mp),W.pairs _ _,W.pairs _ _,py⟩
  rintro ⟨s,t,x,r,k,⟨m,hm,sm⟩,⟨n,hn,tn⟩,inc,xb,dx,pr,pk,pp⟩
  obtain rfl := (pairExists W.r Z _ _).unique pr (W.pairs _ _)
  obtain rfl := (pairExists W.r Z _ _).unique pk (W.pairs _ _)
  obtain ⟨_,_,_,_,es⟩ := diag.total _ _ hm sm
  obtain ⟨_,_,_,_,et⟩ := diag.total _ _ hn tn
  obtain ⟨y,cr,_⟩ := (diag.read es et inc).2 dx
  rw [eval _ _ _ _ cr] at pp
  obtain ⟨z,hz,pz⟩ := (eq _ y).mpr ⟨s,t,x,rfl,xb,cr⟩
  rwa [(pairExists W.r Z _ _).unique pp pz]


omit diag
open FixedDelta InternalEvaluation D01_09c1
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

private theorem dNameAt {ι : Type} (o : M) (t i f a x : ι) :
    Reflection.D W.r (fun s => QuotientName W.r o (s t) (s i) (s f) (s a) (s x)) := by
  unfold QuotientName InternalIteration.Name
  repeat' first | refine dNode _ _ _ | refine dCalculation _ _ _ _ _
                | refine ExtenderTruth.Codes.pairD _ _ _ _ | refine dSucc _ _
                | refine graphD _ _ _ _ | apply Reflection.D.ex | apply Reflection.D.and

private theorem noEnumeration (h : assumptions W P A) {t i k r a : M}
    (func : ∀ f b x y, QuotientName W.r P.ω t i f b x → QuotientName W.r P.ω t i f b y → x = y)
    (kd : W.r k P.δ) (rd : W.r r P.δ) (ad : W.r a P.δ)
    (cover : ∀ x, W.r x P.δ → ∃ f b, QuotientName W.r P.ω t i f b x ∧
      W.r b r ∧ graphOn W.r f k ∧ ∀ j z, graphValue W.r f j z → W.r z a) : False := by
  have Z := zf h
  let E : Iteration.Stage := ⟨M,inferInstance,W.r⟩
  obtain ⟨K,F⟩ := FixedDelta.facts (P := E) (zfc h) h.1
  obtain ⟨Y,hy,pack⟩ := envelope Z F.closed (F.incl _ kd) (F.incl _ ad)
  obtain ⟨B,hb⟩ := power Z Y
  obtain ⟨C,hc,put⟩ := envelope Z F.closed (F.closed.pow hy hb) (F.incl _ rd)
  let hit (x z : M) := W.r z C ∧ ∃ f b, kuratowski W.r f b z ∧ QuotientName W.r P.ω t i f b x
  have dh : Def₂ W.r hit := by
    intro α x z
    unfold hit
    refine (dparam _ _).and ?_
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact ExtenderTruth.Codes.pairD _ _ _ _
    exact (dNameAt (W := W) P.ω (none : Option (Option (Option (Option α))))
      (some none) (some (some (some none))) (some (some none)) (some (some (some (some x))))).sub
        (fun j => j.elim (.inr t) fun l => l.elim (.inr i) Sum.inl)
  have tot (x) (hx : W.r x P.δ) : ∃ z, hit x z := by
    obtain ⟨f,b,name,br,g,into⟩ := cover _ hx
    have fb : W.r f B := (hb f).mpr (by
      intro z hz
      obtain ⟨j,hj,y,p⟩ := g.2 z hz
      exact pack _ _ _ hj (into j y ⟨z,hz,p⟩) p)
    exact ⟨_,put _ _ _ fb br (W.pairs f b),f,b,W.pairs f b,name⟩
  obtain ⟨f,g,eq⟩ := Factor.Tree.select Z (zfc h _ (.inl rfl)) _ hit dh tot
  refine noCover Z h.1.1 F hc ⟨f,g,fun x y hy => (eq x y hy).1,?_⟩
  intro x y z hx hy
  obtain ⟨_,l,b,p,n⟩ := eq _ _ hx
  obtain ⟨_,_,_,p',n'⟩ := eq _ _ hy
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p p'
  exact func _ _ _ _ n n'

open FirstOrder.Language
private theorem regular (h : assumptions W P A) {k f : M} (kd : W.r k P.δ)
    (g : graphOn W.r f k) (into : ∀ i y, graphValue W.r f i y → W.r y P.δ) :
    ∃ a, W.r a P.δ ∧ ∀ i y, graphValue W.r f i y → W.r y a := by
  have hi := (WoodinSize.size _ (zfc h) _ h.1).1
  let _ := Core.interpret W.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize W.r (fun _ => P.δ) () ()).2.2.mp hi.1.1
  obtain ⟨ini,o,ho,so⟩ := (sizeRealize W.r (fun _ => P.δ) () ()).2.2.2.mp inf
  exact shortSequenceBound W.r (zf h) (zfc h _ (.inl rfl)) P.δ o ini ho so reg k f kd g into

private def ambient (W : World M) : Iteration.Stage := ⟨M,inferInstance,W.r⟩

private theorem stageView {S : Set M} (n : S.Nonempty) (tr : Core.transitiveClass W.r S) :
    View (ambient W) (stage W.r S n) Subtype.val := by
  refine ⟨Subtype.val_injective,?_⟩
  intro x y
  exact ⟨fun hy => ⟨⟨y,tr _ _ hy x.property⟩,hy,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact hz⟩

omit [Nonempty M] in
private theorem stageOrd {S : Set M} (n : S.Nonempty)
    (model : SetTheory.transitiveModel W.r S Core.ZFC) (x : S) (ox : isOrdSet W.r x.val) :
    isOrdSet (stage W.r S n).r x := by
  have Z : modelsZF (stage W.r S n).r := fun p hp => model.2.2 p (.inr hp)
  exact ordOfTransitiveMembers Z (fun y hy z hz => ox.1 _ hy _ hz)
    (fun y hy z hz u hu => (ordMember ox hy).1 _ hz _ hu)


open PreExtender ExtenderTruth

private theorem imageBound {S Q T : Iteration.Stage.{u}} (E : Iteration.Active S Q T)
    (f : Fn E.B) (b : E.B.Lg) (a : Q.X) (into : ∀ i, Q.r (value f i) a) :
    T.r (E.repr (name E.F E.rank (f,b))) (E.map a) := by
  let c : E.B.Lg := ⟨E.B.κ,E.B.lt⟩
  apply (E.iso (Core.mem (0 : Fin 2) 1) ![name E.F E.rank (f,b),
    name E.F E.rank (E.const a,c)]).mp
  apply ((laws E.fragment E.F E.rank).member _ _).mpr
  apply (memIff E.fragment E.F _ _).mpr
  apply (bigTrue E.F).mono
  intro w _
  change E.B.s (value f (w b)) (value (E.const a) (w c))
  rw [E.parent,E.constant]
  exact into _

private theorem notDown (Z : modelsZF W.r) (o t b j : M)
    (mono : ∀ x y v w, Map W.r o t b j x y → Map W.r o t b j v w → W.r x v → W.r y w)
    (tot : ∀ x y, Map W.r o t b j x y → ∀ z, W.r z x → ∃ w, Map W.r o t b j z w) :
    ∀ x y, Map W.r o t b j x y → ¬ W.r y x := by
  refine setInduction Z ?_ ?_
  · have d : Reflection.D W.r (fun s : Fin 5 → M =>
        ∀ y, Map W.r o (s 0) (s 1) (s 2) (s 3) y → ¬ W.r y (s 3)) := by
      apply Reflection.D.all
      exact (dMap _ _ _ _ _ _).imp (Reflection.D.mem _ _ _).neg
    exact d.sub ![.inr t,.inr b,.inr j,.inl (),.inl ()]
  intro x ih y mp lt
  obtain ⟨w,mw⟩ := tot x y mp y lt
  exact ih y lt w mw (mono y w x y mw mp lt)

set_option maxHeartbeats 2000000 in
theorem activeDelta (h : assumptions W P A) {t e i j b k r g : M}
    (res : InternalStages.Result W.r P.ω t e)
    (suc : InternalStages.Success W.r P.ω t i j b k r g)
    (lt : W.r i e) (endNode : Node W.r P.ω t e)
    (rd : W.r r P.δ) : Map W.r P.ω t b j P.δ P.δ := by
  have Z := zf h
  have anc := suc.realizes.extended.2.1
  have pm := res.models _ anc.1
  have tm := res.models _ anc.2.1
  have ev := res.evaluated _ endNode
  obtain ⟨s,q,w,E,_,ek,ec,er,_,_,repr,mp,el⟩ := suc.presentation
  let Q := stage W.r (InternalIteration.Domain W.r P.ω t b) q
  let T' := stage W.r (InternalIteration.Domain W.r P.ω t j) w
  let d : Q.X := ⟨P.δ,res.ordinals _ anc.1 _ h.1.1.1⟩
  have pv := stageView q pm.2.1
  have tv := stageView w tm.2.1
  have od := stageOrd q pm d h.1.1.1
  have oj := tv.ord Z ((ordinalRealize T'.r (fun _ => E.map d) ()).2.1.mp
    ((el (Core.ordinal (0 : Fin 1)) (fun _ => d)).mp
      ((ordinalRealize Q.r (fun _ => d) ()).2.1.mpr od)))
  have md : Map W.r P.ω t b j P.δ (E.map d).val := (mp d _).mpr rfl
  have kd : W.r k P.δ := by
    rw [← ek]
    apply h.1.1.1.1 _ rd
    rw [← er]
    exact (show (stage W.r (InternalIteration.Domain W.r P.ω t i) s).r E.B.κ E.B.support by
      rw [← E.supply]; exact E.B.lt)
  have lift (f : Fn E.B) (l : E.B.Lg) (a : Q.X) (range : ∀ v, Q.r (value f v) a) :
      graphOn W.r f.val.val k ∧ ∀ v y, graphValue W.r f.val.val v y → W.r y a.val := by
    have gr := (suc.realizes.legalNames _ _ _ (repr f l)).2.1
    refine ⟨gr,?_⟩
    intro v y gy
    have vk := (gr.1.1 v).mpr ⟨_,gy⟩
    rw [← ec] at vk
    let z : Q.X := ⟨v,pm.2.1 _ _ vk E.B.cut.property⟩
    obtain ⟨u,eu⟩ := coord E z vk
    have gu := pv.graph (parentVal E f u)
    rw [eu] at gu
    rw [vals gr gy gu]
    exact range u
  rcases (ordinalComparison W.r Z _ _ oj h.1.1.1).1 with down|eq|up
  · have repMap (x y) (m : Map W.r P.ω t b j x y) :
        ∃ z : Q.X, z.val = x ∧ (E.map z).val = y := by
      have hy : InternalIteration.Domain W.r P.ω t j y := by
        obtain ⟨_,_,_,_,_,_,gy,all,_⟩ := id m
        exact all _ _ gy
      exact ⟨⟨x,mapSource m⟩,rfl,congrArg Subtype.val ((mp _ ⟨y,hy⟩).mp m)⟩
    apply False.elim
    refine notDown Z _ _ _ _ ?_ ?_ _ _ md down
    · intro x y v u m n hv
      obtain ⟨x',rfl,rfl⟩ := repMap _ _ m
      obtain ⟨v',rfl,rfl⟩ := repMap _ _ n
      exact (memMap E _ _).mp hv
    intro x y m z hz
    let z' : Q.X := ⟨z,pm.2.1 _ _ hz (mapSource m)⟩
    exact ⟨_,(mp z' _).mpr rfl⟩
  · exact eq ▸ md
  obtain ⟨x,hx,ex⟩ := (tv.members _ _).mp up
  obtain ⟨f,l,rfl,hf⟩ := bounded E d x hx E.B.cut (show Q.r E.B.cut d by
    change W.r E.B.cut.val P.δ
    rwa [ec])
  obtain ⟨gr,into⟩ := lift f l d hf
  obtain ⟨a,ad,bd⟩ := regular h kd gr into
  let a' : Q.X := ⟨a,pm.2.1 _ _ ad d.property⟩
  have small (v) : Q.r (value f v) a' := bd _ _ (pv.graph (parentVal E f v))
  have da : W.r P.δ (E.map a').val := by
    have m : W.r (E.repr (name E.F E.rank (f,l))).val (E.map a').val := imageBound E f l a' small
    rwa [ex] at m
  have oa := tv.ord Z ((ordinalRealize T'.r (fun _ => E.map a') ()).2.1.mp
    ((el (Core.ordinal (0 : Fin 1)) (fun _ => a')).mp
      ((ordinalRealize Q.r (fun _ => a') ()).2.1.mpr (ordMember od ad))))
  obtain ⟨u,_⟩ := (bigTrue E.F).point
  apply False.elim
  refine noEnumeration (t := t) (i := i) h (ev.functional _ lt) kd rd ad ?_
  intro y hy
  obtain ⟨v,hv,rfl⟩ := (tv.members _ _).mp (oa.1 _ da y hy)
  obtain ⟨f',l',rfl,hf'⟩ := bounded E a' v hv _ (small (u l))
  have nm := repr f' l'
  exact ⟨_,_,nm,(suc.realizes.legalNames _ _ _ nm).2.2,lift f' l' a' hf'⟩


theorem fixAll (h : assumptions W P A) {t e : M}
    (fin : InternalIteration.Finite W.r P.ω t e) (bounds : Bounds W P t e)
    (res : InternalStages.Result W.r P.ω t e) :
    ∀ i j, Ancestor W.r P.ω t i j → Map W.r P.ω t i j P.δ P.δ := by
  have Z := zf h
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r Z _ ho
  have en := nodeOf h fin (.inr rfl)
  have all : ∀ j, Node W.r P.ω t j → Map W.r P.ω t (W.num 0) j P.δ P.δ := by
    refine setInduction Z ?_ ?_
    · have form : Reflection.D W.r (fun s : Fin 4 → M => Node W.r P.ω (s 0) (s 1) →
          Map W.r P.ω (s 0) (s 2) (s 1) (s 3) (s 3)) :=
        (dNode P.ω _ _).imp (dMap P.ω _ _ _ _ _)
      exact form.sub ![.inr t,.inl (),.inr (W.num 0),.inr P.δ]
    intro j ih nj
    have ev := res.evaluated j nj
    rcases nj.2 with z|⟨i,x,ij,gx⟩
    · obtain rfl : j = W.num 0 := setExt Z fun u => iff_of_false (z u) (W.zero u)
      exact (ev.identity _ (.inr rfl) _ _).mpr ⟨res.root _ W.zero _,rfl⟩
    have ie := (fin.2.2.1.1.1 i).mpr ⟨x,gx⟩
    have step : ∃ b, W.r b j ∧ Map W.r P.ω t b j P.δ P.δ := by
      rcases fin.2.2.2 i ie with pad|⟨b,k,r,g,act,bi,_⟩
      · refine ⟨i,(ij _).mpr (.inr rfl),?_⟩
        exact ((res.pads i j ie ij pad).2.2 _ _).mpr
          ⟨res.ordinals i (nodeOf h fin (.inl ie)) P.δ h.1.1.1,rfl⟩
      exact ⟨b,(ij b).mpr bi,activeDelta h res (res.active i j b k r g ie ij act) ie en
        (bounds _ _ _ _ _ ie act).2⟩
    obtain ⟨b,bj,mb⟩ := step
    have root := ih b bj mb.1.1
    exact (ev.compose _ _ _ (.inr rfl) root.1 mb.1 _ _).mpr ⟨_,root,mb⟩
  intro i j anc
  have ei := res.evaluated _ anc.1
  have ej := res.evaluated _ anc.2.1
  have ri := all i anc.1
  obtain ⟨y,hy,my⟩ := (ej.compose _ _ _ (.inr rfl) ri.1 anc _ _).mp (all j anc.2.1)
  obtain rfl := (ei.total _ _ (.inr rfl) ri.1 _ (mapSource ri)).unique ri hy
  exact my

theorem coherent_conditional (even : InternalEvenRound.Expected.extend.{u})
    : Expected.coherent.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh lt ind con
  obtain ⟨F,d⟩ := diagram even InternalOddRound.extend InternalStages.stages h dh lt ind con
  obtain ⟨j,restr,ev⟩ := d.evenMaps (zf h)
  refine ⟨F,Last W P F,j,d.graph,d.start,d.total,d.valid,d.stages,?_,d.recursion,?_,
    d.tables (zf h),fun _ _ _ _ _ _ en => d.last en,?_,restr⟩
  · intro s n c a q G en
    have pr := d.valid _ _ _ _ _ _ en
    exact fixAll h pr.2.2.2.1 pr.2.2.2.2.1 (d.stages _ _ _ _ _ _ en)
  · intro s m c a q G t n f b p Y es et inc
    obtain ⟨mn,cc,cq,cg,stab,anc⟩ := d.compare _ _ _ _ _ _ _ _ _ _ _ _ es et inc
    exact ⟨mn,anc.2.2.1,cc,cq,cg,stab⟩
  intro s m c a q G t n f b p Y es et inc
  refine ⟨(d.compare _ _ _ _ _ _ _ _ _ _ _ _ es et inc).2.2.2.2.2,?_⟩
  intro x hx
  obtain ⟨y,cr,_⟩ := (d.read es et inc).2 hx
  rw [ev _ _ _ _ cr]
  exact (d.cross es et inc).mp cr

end PC2D1.FND06.InternalPrefixes

universe v8_closure_dfa4a217593c7434_u0
def _root_.«PC2D1».«FND06».«InternalPrefixes».«Interface».«Family» : _root_.«PC2D1».«FND06».«InternalPrefixes».«Expected».«FamilyType».{v8_closure_dfa4a217593c7434_u0} :=
  @_root_.«PC2D1».«FND06».«InternalPrefixes».«Interface».«Family_conditional».{v8_closure_dfa4a217593c7434_u0}
theorem _root_.«PC2D1».«FND06».«InternalPrefixes».«coherent» : _root_.«PC2D1».«FND06».«InternalPrefixes».«Expected».«coherent».{v8_closure_dfa4a217593c7434_u0} :=
  @_root_.«PC2D1».«FND06».«InternalPrefixes».«coherent_conditional».{v8_closure_dfa4a217593c7434_u0} (@_root_.«PC2D1».«FND06».«InternalEvenRound».«extend».{v8_closure_dfa4a217593c7434_u0})
