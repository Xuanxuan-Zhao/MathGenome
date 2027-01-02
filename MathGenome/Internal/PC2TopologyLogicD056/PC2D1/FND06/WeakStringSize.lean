import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakStringSize
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakStringSize
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakCodes
open JointFoundations.FND02.Core (kuratowski graphValue)
open private satAnd satAll satEx satBall satBex satImp satOr satNeg satEq satIff satEval
  satMem satK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
variable {α : Type} {M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

def T (E : M → M → Prop) (r a b i : M) :=
  ∃ p, kuratowski E a b p ∧ graphValue E r p i

def tri (r a b i : α) : Form α :=
  Core.exist (boundedPair (u1 a) (u1 b) v0 ⊓ bEval (u1 r) v0 (u1 i))

theorem satT (r a b i : α) (s : α → M) :
    Core.satisfies E (tri r a b i) s ↔ T E (s r) (s a) (s b) (s i) := by
  simp only [tri,satEx,satAnd,satPair,satBEval,Option.elim,T]

theorem satS (a b : α) (s : α → M) :
    Core.satisfies E (Core.successor a b) s ↔ Succ E (s a) (s b) := by
  simp only [Core.successor,satAll,satIff,satOr,satMem,satEq,Option.elim,Succ]

theorem satZ (a : α) (s : α → M) :
    Core.satisfies E (Core.empty a) s ↔ WeakRanks.Empty E (s a) := by
  simp only [Core.empty,satAll,satNeg,satMem,Option.elim,WeakRanks.Empty]

abbrev Three (α : Type) := Option (Option (Option α))
def env (v : α → M) (a b i : M) : Three α → M :=
  fun x => x.elim i (fun y => y.elim b (fun z => z.elim a v))

theorem tabulate (H : Weak E) [Fintype α] (d w : M) (p : Form (Three α)) (v : α → M)
    (P : M → M → M → Prop)
    (hp : ∀ a b i, Core.satisfies E p (env v a b i) ↔ P a b i) :
    ∃ r, ∀ a b i, T E r a b i ↔ E a d ∧ E b w ∧ E i w ∧ P a b i := by
  obtain ⟨c,hc⟩ := productWeak H d w
  obtain ⟨u,hu⟩ := productWeak H c w
  let q : Form (Option α) := Core.exist (Core.exist (Core.exist (Core.exist
    (boundedPair v3 v2 v0 ⊓ boundedPair v0 v1 v4 ⊓
     Formula.relabel (fun x : Three α => x.elim v1 (fun y => y.elim v2
       (fun z => z.elim v3 (fun j => u5 j)))) p))))
  obtain ⟨r,hr⟩ := subsetWeak H q v u
    (fun z => ∃ a b i t, kuratowski E a b t ∧ kuratowski E t i z ∧ P a b i) (by
      intro z
      simp only [q,satEx,satAnd,satPair,Option.elim,and_assoc,← hp]
      let _ := Core.interpret E
      simp only [Core.satisfies,Formula.realize_relabel]
      apply exists_congr
      intro a
      apply exists_congr
      intro b
      apply exists_congr
      intro i
      apply exists_congr
      intro t
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply iff_of_eq
      congr 1
      funext x
      rcases x with _|(_|(_|j)) <;> rfl)
  refine ⟨r,fun a b i => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,z,hz,k⟩
    obtain ⟨hz',x,y,j,s,hs,l,h⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := pairCoords k l
    obtain ⟨rfl,rfl⟩ := pairCoords ht hs
    obtain ⟨p,hp',m,hm,km⟩ := (hu z).mp hz'
    obtain ⟨rfl,rfl⟩ := pairCoords k km
    obtain ⟨x,hx,y,hy,kx⟩ := (hc t).mp hp'
    obtain ⟨rfl,rfl⟩ := pairCoords ht kx
    exact ⟨hx,hy,hm,h⟩
  · rintro ⟨ha,hb,hi,h⟩
    obtain ⟨t,ht,_⟩ := pairWeak H a b
    obtain ⟨z,hz,_⟩ := pairWeak H t i
    exact ⟨t,ht,z,(hr z).mpr ⟨(hu z).mpr ⟨t,(hc t).mpr ⟨a,ha,b,hb,ht⟩,i,hi,hz⟩,
      a,b,i,t,ht,hz,h⟩,hz⟩

def Below (E : M → M → Prop) (r s : M) :=
  ∀ a b i, T E r a b i → T E s a b i

def Closed (E : M → M → Prop) (d w : M) (F : M → M → M → M → Prop) (r : M) :=
  ∀ a, E a d → ∀ b, E b w → ∀ i, E i w → F r a b i → T E r a b i

/-- Intersect the internally closed tables by Separation. Monotonicity makes the
image of this intersection closed too, giving the reverse inclusion. -/
theorem least (H : Weak E) [Fintype α] (d w : M)
    (p : Form (Three (Option α))) (v : α → M) (F : M → M → M → M → Prop)
    (hp : ∀ r a b i, Core.satisfies E p (env (fun j => j.elim r v) a b i) ↔ F r a b i)
    (mono : ∀ r s, Below E r s → ∀ a b i, F r a b i → F s a b i) :
    ∃ r, (∀ a b i, T E r a b i ↔ E a d ∧ E b w ∧ E i w ∧ F r a b i) ∧
      ∀ s, Closed E d w F s → Below E r s := by
  let q : Form (Three (Option (Option α))) := Core.univ
    ((Core.ball v5 (Core.ball v5 (Core.ball v6
      ((Formula.relabel (fun x : Three (Option α) => x.elim v0 (fun y => y.elim v1
        (fun z => z.elim v2 (fun t => t.elim v3 (fun j => some (some (some (u6 j)))))))) p).imp
          (tri v3 v2 v1 v0))))).imp (tri v0 v3 v2 v1))
  let u : Option (Option α) → M := fun x => x.elim w (fun y => y.elim d v)
  obtain ⟨r,hr⟩ := tabulate H d w q u (fun a b i => ∀ s, Closed E d w F s → T E s a b i)
    (by
      intro a b i
      simp only [q,satAll,satImp,satBall,satT,env,u,Option.elim,Closed,← hp]
      let _ := Core.interpret E
      simp only [Core.satisfies,Formula.realize_relabel]
      apply forall_congr'
      intro s
      apply imp_congr_left
      iterate 3 (apply forall_congr'; intro; apply imp_congr_right; intro)
      apply imp_congr_left
      apply iff_of_eq
      congr 1
      funext x
      rcases x with _|(_|(_|(_|j))) <;> rfl)
  have low (s : M) (hs : Closed E d w F s) : Below E r s :=
    fun a b i h => ((hr a b i).mp h).2.2.2 s hs
  have cl : Closed E d w F r := fun a ha b hb i hi h =>
    (hr a b i).mpr ⟨ha,hb,hi,fun s hs => hs a ha b hb i hi (mono r s (low s hs) a b i h)⟩
  obtain ⟨s,hs⟩ := tabulate H d w p (fun j => j.elim r v) (F r) (hp r)
  have sub : Below E s r := by
    intro a b i h
    obtain ⟨ha,hb,hi,k⟩ := (hs a b i).mp h
    exact cl a ha b hb i hi k
  have cs : Closed E d w F s := fun a ha b hb i hi h =>
    (hs a b i).mpr ⟨ha,hb,hi,mono s r sub a b i h⟩
  exact ⟨r,fun a b i => (Iff.intro (low s cs a b i) (sub a b i)).trans (hs a b i),low⟩


local notation "ZeroE" => WeakRanks.Empty

theorem zeroEq (H : Weak E) {a b : M} (ha : ZeroE E a) (hb : ZeroE E b) : a = b :=
  extWeak H fun x => iff_of_false (ha x) (hb x)

theorem notSucc {a b : M} (h : ZeroE E b) (s : Succ E a b) : False :=
  h a ((s a).mpr (.inr rfl))

theorem succEq (H : Weak E) {a b c : M} (s : Succ E a b) (t : Succ E a c) : b = c :=
  extWeak H fun x => (s x).trans (t x).symm

theorem predEq (H : Weak E) {a b c : M} (s : Succ E a c) (t : Succ E b c) : a = b := by
  rcases (t a).mp ((s a).mpr (.inr rfl)) with h|h
  · rcases (s b).mp ((t b).mpr (.inr rfl)) with k|k
    · exact (noCycle H a b h k).elim
    · exact k.symm
  · exact h

theorem succMem (H : Weak E) {w a b : M} (hw : Omega E w) (ha : E a w) (s : Succ E a b) :
    E b w := by
  obtain ⟨c,hc,t⟩ := hw.1.2 a ha
  exact succEq H t s ▸ hc

theorem zeroMem (H : Weak E) {w a : M} (hw : Omega E w) (ha : ZeroE E a) : E a w := by
  obtain ⟨z,hz,e⟩ := hw.1.1
  exact zeroEq H e ha ▸ hz

/-- Enumerate diagonals by moving (x+1,y) to (x,y+1) and (0,y) to (y+1,0). -/
def Diag (E : M → M → Prop) (r a b i : M) :=
  (ZeroE E a ∧ ZeroE E b ∧ ZeroE E i) ∨
  ∃ x y j, T E r x y j ∧ Succ E j i ∧
    ((ZeroE E x ∧ Succ E y a ∧ ZeroE E b) ∨ (Succ E a x ∧ Succ E y b))

theorem diagonal (H : Weak E) (w : M) :
    ∃ r, (∀ a b i, T E r a b i ↔ E a w ∧ E b w ∧ E i w ∧ Diag E r a b i) ∧
      ∀ s, Closed E w w (Diag E) s → Below E r s := by
  apply least H w w ((Core.empty v2 ⊓ (Core.empty v1 ⊓ Core.empty v0)) ⊔
    Core.exist (Core.exist (Core.exist
      (tri v6 v2 v1 v0 ⊓ (Core.successor v0 v3 ⊓
        ((Core.empty v2 ⊓ (Core.successor v1 v5 ⊓ Core.empty v4)) ⊔
          (Core.successor v5 v2 ⊓ Core.successor v1 v4))))))) (fun _ : Fin 1 => w)
  · intro r a b i
    simp only [satOr,satAnd,satZ,satEx,satT,satS,env,Option.elim,Diag]
  · rintro r s h a b i (k|⟨x,y,j,t,u⟩)
    · exact .inl k
    · exact .inr ⟨x,y,j,h x y j t,u⟩

def PairTable (E : M → M → Prop) (w r : M) :=
  ∀ a b i, T E r a b i ↔ E a w ∧ E b w ∧ E i w ∧ Diag E r a b i

theorem advance {w r a b x y : M} (hw : Omega E w) (hr : PairTable E w r)
    (ha : E a w) (hb : E b w) (h : ∃ j, T E r x y j)
    (k : (ZeroE E x ∧ Succ E y a ∧ ZeroE E b) ∨ (Succ E a x ∧ Succ E y b)) :
    ∃ i, T E r a b i := by
  obtain ⟨j,t⟩ := h
  obtain ⟨i,hi,s⟩ := hw.1.2 j ((hr x y j).mp t).2.2.1
  exact ⟨i,(hr a b i).mpr ⟨ha,hb,hi,.inr ⟨x,y,j,t,s,k⟩⟩⟩


/-- The triples whose rightward neighbor has a code form a closed table.
Minimality therefore gives the horizontal step, even for nonstandard coordinates. -/
theorem pairTotal (H : Weak E) {w r : M} (hw : Omega E w) (hr : PairTable E w r)
    (low : ∀ s, Closed E w w (Diag E) s → Below E r s) :
    ∀ b, E b w → ∀ a, E a w → ∃ i, T E r a b i := by
  obtain ⟨s,hs⟩ := tabulate H w w
    (Core.exist (Core.successor v3 v0 ⊓ Core.exist (tri (u5 (0 : Fin 1)) v1 v3 v0)))
    (fun _ => r) (fun a b _ => ∃ c, Succ E a c ∧ ∃ j, T E r c b j)
    (by intro a b i; simp only [env,satEx,satAnd,satS,satT,Option.elim])
  have cl : Closed E w w (Diag E) s := by
    intro a ha b hb i hi h
    obtain ⟨c,hc,ac⟩ := hw.1.2 a ha
    refine (hs a b i).mpr ⟨ha,hb,hi,c,ac,?_⟩
    rcases h with ⟨za,zb,zi⟩|⟨x,y,j,t,_,k⟩
    · have u := (hr a a a).mpr ⟨ha,ha,ha,.inl ⟨za,za,za⟩⟩
      exact advance hw hr hc hb ⟨a,u⟩ (.inl ⟨za,ac,zb⟩)
    obtain ⟨hx,hy,_,d,xd,hd⟩ := (hs x y j).mp t
    rcases k with ⟨zx,ya,zb⟩|⟨ax,yb⟩
    · have u := advance hw hr hx ha hd (.inr ⟨xd,ya⟩)
      exact advance hw hr hc hb u (.inl ⟨zx,ac,zb⟩)
    · obtain rfl := succEq H ac ax
      exact advance hw hr hc hb hd (.inr ⟨xd,yb⟩)
  apply inductionWeak H hw (Core.ball (u1 (0 : Fin 2))
    (Core.exist (tri (u3 1) v1 v2 v0))) ![w,r] (fun b => ∀ a, E a w → ∃ i, T E r a b i)
    (by intro b; simp only [satBall,satEx,satT,Option.elim]; rfl)
  · intro b zb
    apply inductionWeak H hw (Core.exist (tri (u2 (0 : Fin 2)) v1 (u2 1) v0)) ![r,b]
      (fun a => ∃ i, T E r a b i) (by intro a; simp only [satEx,satT,Option.elim]; rfl)
    · intro a za
      have ha := zeroMem H hw za
      exact ⟨a,(hr a b a).mpr ⟨ha,zeroMem H hw zb,ha,.inl ⟨za,zb,za⟩⟩⟩
    · rintro a c _ ac ⟨i,t⟩
      obtain ⟨_,_,_,d,ad,h⟩ := (hs a b i).mp (low s cl a b i t)
      exact succEq H ad ac ▸ h
  · intro b k hb bk ih a ha
    obtain ⟨c,hc,ac⟩ := hw.1.2 a ha
    exact advance hw hr ha (succMem H hw hb bk) (ih c hc) (.inr ⟨ac,bk⟩)


theorem pairDecode (H : Weak E) {w r : M} (hw : Omega E w) (hr : PairTable E w r) :
    ∀ i, E i w → ∀ a b c d, T E r a b i → T E r c d i → a = c ∧ b = d := by
  apply inductionWeak H hw (Core.univ (Core.univ (Core.univ (Core.univ
    ((tri (u5 (0 : Fin 1)) v3 v2 v4).imp ((tri (u5 0) v1 v0 v4).imp
      (Core.eq v3 v1 ⊓ Core.eq v2 v0))))))) (fun _ => r)
    (fun i => ∀ a b c d, T E r a b i → T E r c d i → a = c ∧ b = d)
    (by intro i; simp only [satAll,satImp,satT,satAnd,satEq,Option.elim])
  · intro i zi a b c d t u
    rcases ((hr _ _ _).mp t).2.2.2 with ⟨za,zb,_⟩|⟨_,_,_,_,s,_⟩
    · rcases ((hr _ _ _).mp u).2.2.2 with ⟨zc,zd,_⟩|⟨_,_,_,_,s,_⟩
      · exact ⟨zeroEq H za zc,zeroEq H zb zd⟩
      · exact (notSucc zi s).elim
    · exact (notSucc zi s).elim
  · intro i k _ ik ih a b c d t u
    rcases ((hr _ _ _).mp t).2.2.2 with ⟨_,_,z⟩|⟨x,y,j,h,s,l⟩
    · exact (notSucc z ik).elim
    rcases ((hr _ _ _).mp u).2.2.2 with ⟨_,_,z⟩|⟨x',y',j',h',s',l'⟩
    · exact (notSucc z ik).elim
    obtain rfl := predEq H ik s
    obtain rfl := predEq H ik s'
    obtain ⟨rfl,rfl⟩ := ih _ _ _ _ h h'
    rcases l with ⟨zx,ya,zb⟩|⟨ax,yb⟩ <;> rcases l' with ⟨zx',yc,zd⟩|⟨cx,yd⟩
    · exact ⟨succEq H ya yc,zeroEq H zb zd⟩
    · exact (notSucc zx cx).elim
    · exact (notSucc zx' ax).elim
    · exact ⟨predEq H ax cx,succEq H yb yd⟩


/-- Code the empty graph by zero. Appending an entry takes the successor of a
diagonal code for the previous code and the new value. -/
def Encode (E : M → M → Prop) (p r f n i : M) :=
  (ZeroE E f ∧ ZeroE E n ∧ ZeroE E i) ∨
  ∃ g m j, T E r g m j ∧ Succ E m n ∧
    ∃ y l, Added E g m y f ∧ T E p j y l ∧ Succ E l i

def Codes (E : M → M → Prop) (d w p r : M) :=
  ∀ f n i, T E r f n i ↔ E f d ∧ E n w ∧ E i w ∧ Encode E p r f n i

theorem codeTable (H : Weak E) (d w p : M) : ∃ r, Codes E d w p r := by
  obtain ⟨r,hr,_⟩ := least H d w
    ((Core.empty v2 ⊓ (Core.empty v1 ⊓ Core.empty v0)) ⊔
      Core.exist (Core.exist (Core.exist
        (tri v6 v2 v1 v0 ⊓ (Core.successor v1 v4 ⊓
          Core.exist (Core.exist (addCheck v4 v3 v1 (u1 v6) ⊓
            (tri (some (some (some (u6 (0 : Fin 1))))) v2 v1 v0 ⊓ Core.successor v0 v5))))))))
    (fun _ => p) (Encode E p)
    (by
      intro r a b i
      simp only [satOr,satAnd,satZ,satEx,satT,satS,satAdd H,env,Option.elim,Encode])
    (by
      rintro r s h a b i (k|⟨x,y,j,t,u⟩)
      · exact .inl k
      · exact .inr ⟨x,y,j,h x y j t,u⟩)
  exact ⟨r,hr⟩

theorem codeTotal (H : Weak E) {d w p r : M} (hw : Omega E w)
    (hd : ∀ f, E f d ↔ ∃ n, E n w ∧ Seq E w n f)
    (hp : PairTable E w p) (total : ∀ b, E b w → ∀ a, E a w → ∃ i, T E p a b i)
    (hr : Codes E d w p r) :
    ∀ n, E n w → ∀ f, Seq E w n f → ∃ i, T E r f n i := by
  apply inductionWeak H hw (Core.univ ((seqCheck (u2 (0 : Fin 2)) v1 v0).imp
    (Core.exist (tri (u3 1) v1 v2 v0)))) ![w,r]
    (fun n => ∀ f, Seq E w n f → ∃ i, T E r f n i)
    (by intro n; simp only [satAll,satImp,satSeq,satEx,satT,Option.elim]; rfl)
  · intro n zn f hf
    have hn := zeroMem H hw zn
    have zf : ZeroE E f := by
      intro z hz
      obtain ⟨j,hj,_⟩ := hf.1 z hz
      exact zn j hj
    exact ⟨n,(hr _ _ _).mpr ⟨(hd f).mpr ⟨n,hn,hf⟩,hn,hn,.inl ⟨zf,zn,zn⟩⟩⟩
  · intro m n hm mn ih f hf
    have hn := succMem H hw hm mn
    obtain ⟨g,hg,y,hy,k⟩ := splitSeq H mn hf
    obtain ⟨j,t⟩ := ih g hg
    obtain ⟨l,u⟩ := total y hy j ((hr _ _ _).mp t).2.2.1
    obtain ⟨i,hi,s⟩ := hw.1.2 l ((hp _ _ _).mp u).2.2.1
    exact ⟨i,(hr _ _ _).mpr ⟨(hd f).mpr ⟨n,hn,hf⟩,hn,hi,
      .inr ⟨g,m,j,t,mn,y,l,k,u,s⟩⟩⟩


theorem codeDecode (H : Weak E) {d w p r : M} (hw : Omega E w) (hp : PairTable E w p)
    (hr : Codes E d w p r) :
    ∀ n, E n w → ∀ f g m i, T E r f n i → T E r g m i → f = g ∧ n = m := by
  apply inductionWeak H hw (Core.univ (Core.univ (Core.univ (Core.univ
    ((tri (u5 (0 : Fin 1)) v3 v4 v0).imp ((tri (u5 0) v2 v1 v0).imp
      (Core.eq v3 v2 ⊓ Core.eq v4 v1))))))) (fun _ => r)
    (fun n => ∀ f g m i, T E r f n i → T E r g m i → f = g ∧ n = m)
    (by intro n; simp only [satAll,satImp,satT,satAnd,satEq,Option.elim])
  · intro n zn f g m i t u
    rcases ((hr _ _ _).mp t).2.2.2 with ⟨zf,_,zi⟩|⟨_,_,_,_,s,_⟩
    · rcases ((hr _ _ _).mp u).2.2.2 with ⟨zg,zm,_⟩|⟨_,_,_,_,_,_,_,_,_,s⟩
      · exact ⟨zeroEq H zf zg,zeroEq H zn zm⟩
      · exact (notSucc zi s).elim
    · exact (notSucc zn s).elim
  · intro k n _ kn ih f g m i t u
    rcases ((hr _ _ _).mp t).2.2.2 with ⟨_,z,_⟩|⟨a,b,j,h,s,y,l,af,q,li⟩
    · exact (notSucc z kn).elim
    rcases ((hr _ _ _).mp u).2.2.2 with ⟨_,_,z⟩|⟨c,e,j',h',s',y',l',cg,q',li'⟩
    · exact (notSucc z li).elim
    obtain rfl := predEq H kn s
    obtain rfl := predEq H li li'
    obtain ⟨rfl,rfl⟩ := pairDecode H hw hp l ((hp _ _ _).mp q).2.2.1 _ _ _ _ q q'
    obtain ⟨rfl,rfl⟩ := ih _ _ _ _ h h'
    exact ⟨(addWeak H _ _ _).unique af cg,succEq H kn s'⟩


def HasCode (E : M → M → Prop) (r f i : M) := ∃ n, T E r f n i

def hasCodeForm (r f i : α) : Form α := Core.exist (tri (u1 r) (u1 f) v0 (u1 i))

theorem satCode (r f i : α) (s : α → M) :
    Core.satisfies E (hasCodeForm r f i) s ↔ HasCode E (s r) (s f) (s i) := by
  simp only [hasCodeForm,satEx,satT,Option.elim,HasCode]

def FirstCode (E : M → M → Prop) (r f i : M) :=
  HasCode E r f i ∧ ∀ j, E j i → ¬ HasCode E r f j

theorem firstUnique (H : Weak E) {w r f : M} (hw : Omega E w)
    (h : ∃ i, E i w ∧ HasCode E r f i) :
    ∃! i, E i w ∧ FirstCode E r f i := by
  obtain ⟨a,ha⟩ := subsetWeak H (hasCodeForm (u1 (0 : Fin 2)) (u1 1) v0) ![r,f] w
    (HasCode E r f) (fun _ => satCode ..)
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,small⟩ := minimalWeak H a ⟨k,(ha k).mpr hk⟩
  obtain ⟨iw,ci⟩ := (ha i).mp hi
  have leastI : ∀ j, E j i → ¬ HasCode E r f j :=
    fun j ji cj => small j ((ha j).mpr ⟨(natFacts H hw i iw).2 j ji,cj⟩) ji
  refine ⟨i,⟨iw,ci,leastI⟩,?_⟩
  rintro j ⟨jw,cj,leastJ⟩
  rcases ordCompare H (natFacts H hw j jw).1 (natFacts H hw i iw).1 with e|ji|ij
  · exact e
  · exact (leastI j ji cj).elim
  · exact (leastJ i ij ci).elim

/-- Only uniqueness of decoding is needed. Separation and Foundation let us
choose the least code of each node to make the graph single-valued. -/
theorem treeInjection (H : Weak E) {w d : M} (hw : Omega E w) (ht : Tree E w w d) :
    ∃ g, Seq E w d g ∧ ∀ f, E f d → ∀ b, E b d → ∀ i, E i w →
      graphValue E g f i ∧ graphValue E g b i → f = b := by
  obtain ⟨p,hp,low⟩ := diagonal H w
  obtain ⟨a,ha⟩ := stringsWeak H hw w
  obtain ⟨r,hr⟩ := codeTable H a w p
  have total := codeTotal H hw ha hp (pairTotal H hw hp low) hr
  have unique (f : M) (hf : E f d) : ∃! i, E i w ∧ FirstCode E r f i := by
    obtain ⟨n,hn,s,_⟩ := ht f hf
    obtain ⟨i,t⟩ := total n hn f s
    exact firstUnique H hw ⟨i,((hr _ _ _).mp t).2.2.1,n,t⟩
  obtain ⟨g,hg,pick⟩ := graphWeak H
    (hasCodeForm (u2 (0 : Fin 1)) v1 v0 ⊓
      Core.ball v0 (hasCodeForm (u3 0) v2 v0).not) (fun _ => r) d w (FirstCode E r)
    (by intro f i; simp only [satAnd,satCode,satBall,satNeg,Option.elim,FirstCode]) unique
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨f,hf,i,k⟩ := hg.2 z hz
    obtain ⟨j,hj,v,_⟩ := pick f hf
    have e := (hg.1.2 f hf).unique v ⟨z,hz,k⟩
    exact ⟨f,hf,i,e ▸ hj,k⟩
  · intro f hf
    obtain ⟨j,hj,v,_⟩ := pick f hf
    exact ⟨j,⟨hj,v⟩,fun _ k => (hg.1.2 f hf).unique k.2 v⟩
  · rintro f hf b hb i _ ⟨u,v⟩
    obtain ⟨j,_,uj,⟨n,t⟩,_⟩ := pick f hf
    obtain ⟨k,_,vk,⟨m,s⟩,_⟩ := pick b hb
    obtain rfl := (hg.1.2 f hf).unique u uj
    obtain rfl := (hg.1.2 b hb).unique v vk
    exact (codeDecode H hw hp hr n ((hr _ _ _).mp t).2.1 f b m i t s).1

theorem result : WeakTheory.provable sizeSentence := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [sizeSentence,syntaxTree,countable,injects,satAll,satImp,satAnd,satOmega,
    satTree,satEx,satSequence,satBall,satEval,satEq,Option.elim]
  intro w d h
  exact treeInjection H h.1 h.2.1.1

end PC2D1.FND06.WeakStringSize

