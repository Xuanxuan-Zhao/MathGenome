import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PrefixArguments
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.PrefixArguments
open Core Core.Inf Truth Specs.JointFoundations.FND02.PrefixArguments
open private memReal eqReal graphExt extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Truth.tagNe from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b d e f h i k l m n o p q r s t v x y z : M}
variable {A B F K N O P Q S V X Y Z : M}

def Bij (E : M → M → Prop) (q h s : M) :=
  graphOn E q h ∧ (∀ y, E y s ↔ ∃ i, E i h ∧ graphValue E q i y) ∧
  ∀ y, E y s → ∀ i, E i h → ∀ j, E j h →
    graphValue E q i y ∧ graphValue E q j y → i = j

def Atom (E : M → M → Prop) (f n l x s b : M) :=
  ∃ u h q, graphValue E n x u ∧ graphValue E f u h ∧ Sargs E l x h q ∧
    Bij E q h s ∧ setIncl E s b

def Shape (E : M → M → Prop) (f p v o l n b x s : M) :=
  (Sop0 E o x ∧ E x b ∧ (∀ y, ¬ E y s) ∧ ∃ u, graphValue E n x u ∧ E u v) ∨
  (Sop1 E o x ∧ E x b ∧ Atom E f n l x s b) ∨
  (¬ E x b ∧ ((Sop2 E o x ∧ Atom E p n l x s b) ∨
    (Sop3 E o x ∧ setIncl E s b ∧ ∃ y z, Sargs E l x y z ∧ y ≠ z ∧ twoSet E y z s) ∨
    ((∀ y, E y s → ¬ E y b) ∧ ((Sop4 E o x ∧ ∃ y, twoSet E y y s) ∨
      Sop5 E o x ∨ Sop6 E o x ∨ ((Sop7 E o x ∨ Sop8 E o x) ∧
      (∃ y, twoSet E y y s) ∧ ∃ u, graphValue E n x u ∧ setIncl E u v)))))

theorem realShape (f p v o l n b x s : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (Inf.node f p v o l n b x s) env ↔
    Shape E (env f) (env p) (env v) (env o) (env l) (env n) (env b) (env x) (env s) := by
  let _ := interpret E
  simp only [Inf.node,atomicNode,Core.bijectionOn,Core.subset,Core.ball,
    Core.bex,oneChild,Core.unordered,Core.empty,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_not,existClause,univClause,
    rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,rargs,realEval,realGraph,memReal,
    eqReal,Option.elim,Shape,Atom,Bij,setIncl,twoSet,and_assoc,or_assoc,ne_eq]

theorem extract (he : Rexpression E k f p a r t v o l n b e) :
    Ssignature E k f p ∧ graphOn E o a ∧ graphOn E l a ∧ graphOn E n a ∧
    ∀ x, E x a → ∃ s, Skids E a r x s ∧ Shape E f p v o l n b x s := by
  let _ := interpret E
  simp only [Rexpression,Core.satisfies,expression,Formula.realize_inf,Formula.realize_imp,
    existClause,univClause,rsignature,rkids,realGraph,realShape,memReal,Option.elim,and_assoc] at he
  obtain ⟨sig,_,_,_,_,_,_,ho,hl,hn,_,_,all⟩ := he
  refine ⟨sig,ho,hl,hn,?_⟩
  intro x hx
  obtain ⟨s,_,hs,nd,_⟩ := all x hx
  exact ⟨s,hs,nd⟩

local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "v1" => some none
local notation "v2" => some (some none)

def Listed (E : M → M → Prop) (d q Q : M) :=
  ∀ i Y, graphValue E Q i Y ↔ ∃ y, graphValue E q i y ∧ graphValue E d y Y

def compF (q d i Y : α) : Form α :=
  exist (Core.eval (some q) (some i) none ⊓ Core.eval (some d) none (some Y))

theorem compose (H : modelsZF E) (hd : SisoMap E d a A) (g : graphOn E q h)
    (into : ∀ i y, graphValue E q i y → E y a) :
    ∃ Q, graphOn E Q h ∧ Listed E d q Q := by
  let R := fun i Y => ∃ y, graphValue E q i y ∧ graphValue E d y Y
  let rule : Form (Option (Option (Fin 2))) := compF (↑₂ 0) (↑₂ 1) v1 none
  have spec (i Y) : instanceRel E rule ![q,d] i Y ↔ R i Y := by
    let _ := interpret E
    simp only [instanceRel,rule,Core.satisfies,compF,existClause,Formula.realize_inf,realEval,Option.elim]
    exact Iff.rfl
  have total (i) (hi : E i h) : ∃! Y, instanceRel E rule ![q,d] i Y := by
    obtain ⟨y,hy,_⟩ := g.1.2 i hi
    obtain ⟨Y,hY,_⟩ := hd.1.1.2 y (into _ _ hy)
    refine ⟨Y,(spec i Y).mpr ⟨y,hy,hY⟩,?_⟩
    intro Z hz
    obtain ⟨z,hz,hZ⟩ := (spec i Z).mp hz
    cases uniq g hy hz
    exact uniq hd.1 hZ hY
  obtain ⟨Q,⟨gQ,val⟩,_⟩ := exactGraph E H rule ![q,d] h total
  refine ⟨Q,gQ,fun i Y => (val i Y).trans ?_⟩
  exact ⟨fun u => (spec i Y).mp u.2,fun u =>
    ⟨dom g u.choose_spec.1,(spec i Y).mpr u⟩⟩

def Active (E : M → M → Prop) (o x : M) := Sop1 E o x ∨ Sop2 E o x

def Slot (E : M → M → Prop) (d A o l x u : M) :=
  (Active E o x ∧ ∃ h q Q, Sargs E l x h q ∧ graphOn E Q h ∧
    Listed E d q Q ∧ kuratowski E h Q u) ∨
  (Sop3 E o x ∧ ∃ y z Y Z, Sargs E l x y z ∧ graphValue E d y Y ∧
    graphValue E d z Z ∧ kuratowski E Y Z u) ∨
  (¬ (Active E o x ∨ Sop3 E o x) ∧ u = A)

def listedF (d q Q : α) : Form α :=
  univ (univ ((Core.eval (↑₂ Q) v1 none).iff (compF (↑₂ q) (↑₂ d) v1 none)))

def slotF (d A o l x u : α) : Form α :=
  let act := op1 o x ⊔ op2 o x
  (act ⊓ exist (exist (exist (args (↑₃ l) (↑₃ x) v2 v1 ⊓
    functionGraph none v2 ⊓ listedF (↑₃ d) v1 none ⊓ pair v2 none (↑₃ u))))) ⊔
  (op3 o x ⊓ exist (exist (exist (exist (args (some (↑₃ l)) (some (↑₃ x)) (some v2) v2 ⊓
    Core.eval (some (↑₃ d)) (some v2) v1 ⊓ Core.eval (some (↑₃ d)) v2 none ⊓
    pair v1 none (some (↑₃ u))))))) ⊔
  ((act ⊔ op3 o x).not ⊓ Core.eq u A)

theorem realSlot (d A o l x u : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (slotF d A o l x u) env ↔
    Slot E (env d) (env A) (env o) (env l) (env x) (env u) := by
  let _ := interpret E
  simp only [slotF,listedF,compF,Slot,Active,Listed,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iff,Formula.realize_not,existClause,univClause,
    rop1,rop2,rop3,rargs,realEval,realGraph,Hartogs.rp,eqReal,Option.elim,and_assoc,or_assoc]

theorem argEq (H : modelsZF E) (hl : graphOn E l a)
    (h₁ : Sargs E l x y z) (h₂ : Sargs E l x Y Z) : y = Y ∧ z = Z := by
  obtain ⟨u,hu,pu⟩ := h₁
  obtain ⟨v,hv,pv⟩ := h₂
  exact (pairEquality E H _ _ _ _ _ _ pu pv).mp (uniq hl hu hv)

theorem clash (H : modelsZF E) (ho : graphOn E o a)
    (act : Active E o x) (eq : Sop3 E o x) : False := by
  rcases act with h|h
  · exact Truth.tagNe H ho (x := x) (k := 1) (j := 3) (by decide) h eq
  · exact Truth.tagNe H ho (x := x) (k := 2) (j := 3) (by decide) h eq

theorem slotUnique (H : modelsZF E) (hd : SisoMap E d a A) (ho : graphOn E o a)
    (hl : graphOn E l a) (hu : Slot E d A o l x y) (hv : Slot E d A o l x z) : y = z := by
  rcases hu with ⟨act,h,q,Q,ar,g,c,pr⟩|⟨eq,i,j,I,J,ar,hi,hj,pr⟩|⟨no,rfl⟩
  · rcases hv with ⟨_,h',q',Q',ar',g',c',pr'⟩|⟨eq,_⟩|⟨no,_⟩
    · obtain ⟨rfl,rfl⟩ := argEq H hl ar ar'
      cases graphExt H g g' (fun i Y => (c i Y).trans (c' i Y).symm)
      exact (pairExists E H _ _).unique pr pr'
    · exact (clash H ho act eq).elim
    · exact (no (.inl act)).elim
  · rcases hv with ⟨act,_⟩|⟨_,i',j',I',J',ar',hi',hj',pr'⟩|⟨no,_⟩
    · exact (clash H ho act eq).elim
    · obtain ⟨rfl,rfl⟩ := argEq H hl ar ar'
      cases uniq hd.1 hi hi'
      cases uniq hd.1 hj hj'
      exact (pairExists E H _ _).unique pr pr'
    · exact (no (.inr eq)).elim
  · rcases hv with ⟨act,_⟩|⟨eq,_⟩|⟨_,rfl⟩
    · exact (no (.inl act)).elim
    · exact (no (.inr eq)).elim
    · rfl

def Valid (E : M → M → Prop) (k a o l x : M) :=
  (Active E o x → ∃ h q, Sargs E l x h q ∧ E h k ∧ graphOn E q h ∧
    ∀ i y, graphValue E q i y → E y a) ∧
  (Sop3 E o x → ∃ y z, Sargs E l x y z ∧ E y a ∧ E z a)

theorem validOf (H : modelsZF E) (ho : graphOn E o a) (sig : Ssignature E k f p)
    (kids : Skids E a r x s) (nd : Shape E f p v o l n b x s) : Valid E k a o l x := by
  have atom {g} (sg : SarityMap E k g) (act : Active E o x) (atx : Atom E g n l x s b) :
      Valid E k a o l x := by
    obtain ⟨u,h,q,_,hu,ar,bij,_⟩ := atx
    obtain ⟨_,_,bound⟩ := sg
    exact ⟨fun _ => ⟨h,q,ar,bound _ _ hu,bij.1,fun i y hy =>
      ((kids y).mp ((bij.2.1 y).mpr ⟨i,dom bij.1 hy,hy⟩)).1⟩,
      fun eq => (clash H ho act eq).elim⟩
  have high {j : ℕ} (lt : 3 < j) (tag : ∃ u, Num E j u ∧ Stag E o x u) :
      Valid E k a o l x := by
    constructor
    · rintro (h|h)
      · exact (Truth.tagNe H ho (x := x) (k := 1) (j := j) (by omega) h tag).elim
      · exact (Truth.tagNe H ho (x := x) (k := 2) (j := j) (by omega) h tag).elim
    · exact fun h => (Truth.tagNe H ho (x := x) (k := 3) lt h tag).elim
  rcases nd with ⟨tag,_⟩|⟨tag,_,atx⟩|⟨_,⟨tag,atx⟩|⟨tag,_,y,z,ar,_,pr⟩|⟨_,rest⟩⟩
  · constructor
    · rintro (h|h)
      · exact (Truth.tagNe H ho (x := x) (k := 0) (j := 1) (by decide) tag h).elim
      · exact (Truth.tagNe H ho (x := x) (k := 0) (j := 2) (by decide) tag h).elim
    · exact fun h => (Truth.tagNe H ho (x := x) (k := 0) (j := 3) (by decide) tag h).elim
  · exact atom sig.1 (.inl tag) atx
  · exact atom sig.2 (.inr tag) atx
  · exact ⟨fun h => (clash H ho h tag).elim, fun _ => ⟨y,z,ar,
      ((kids y).mp ((pr y).mpr (.inl rfl))).1,((kids z).mp ((pr z).mpr (.inr rfl))).1⟩⟩
  · rcases rest with ⟨h,_⟩|h|h|⟨h|h,_⟩
    · exact high (j := 4) (by decide) h
    · exact high (j := 5) (by decide) h
    · exact high (j := 6) (by decide) h
    · exact high (j := 7) (by decide) h
    · exact high (j := 8) (by decide) h

theorem build (H : modelsZF E) (hd : SisoMap E d a A) (ho : graphOn E o a)
    (hl : graphOn E l a) (valid : ∀ x, E x a → Valid E k a o l x)
    (ak : E A k) (sub : setIncl E k K) (tr : transSet E K)
    (pairs : ∀ x y z, E x K → E y K → kuratowski E x y z → E z K)
    (maps : ∀ h g, E h k → graphOn E g h → (∀ i y, graphValue E g i y → E y K) → E g K) :
    ∃ L', graphOn E L' A ∧ E L' K ∧ ∀ x X, graphValue E d x X →
      ∀ u, graphValue E L' X u → Slot E d A o l x u := by
  have small {y Y} (hy : graphValue E d y Y) := tr A (sub A ak) Y (hd.into hy)
  have get (x) (hx : E x a) : ∃ u, Slot E d A o l x u ∧ E u K := by
    by_cases act : Active E o x
    · obtain ⟨h,q,ar,hk,g,into⟩ := (valid x hx).1 act
      obtain ⟨Q,gQ,c⟩ := compose H hd g into
      obtain ⟨u,pr,_⟩ := pairExists E H h Q
      refine ⟨u,.inl ⟨act,h,q,Q,ar,gQ,c,pr⟩,pairs _ _ _ (sub _ hk) (maps h Q hk gQ ?_) pr⟩
      intro i Y hy
      obtain ⟨y,_,dy⟩ := (c i Y).mp hy
      exact small dy
    by_cases eq : Sop3 E o x
    · obtain ⟨y,z,ar,ya,za⟩ := (valid x hx).2 eq
      obtain ⟨Y,dy,_⟩ := hd.1.1.2 y ya
      obtain ⟨Z,dz,_⟩ := hd.1.1.2 z za
      obtain ⟨u,pr,_⟩ := pairExists E H Y Z
      exact ⟨u,.inr (.inl ⟨eq,y,z,Y,Z,ar,dy,dz,pr⟩),pairs _ _ _ (small dy) (small dz) pr⟩
    exact ⟨A,.inr (.inr ⟨fun h => h.elim act eq,rfl⟩),sub A ak⟩
  let rule : Form (Option (Option (Fin 4))) :=
    exist (Core.eval (↑₃ 0) none v2 ⊓ slotF (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) none v1)
  let env := ![d,A,o,l]
  have spec (X u) : instanceRel E rule env X u ↔ ∃ x, graphValue E d x X ∧ Slot E d A o l x u := by
    let _ := interpret E
    simp only [instanceRel,rule,Core.satisfies,existClause,Formula.realize_inf,realEval,realSlot,Option.elim]
    exact Iff.rfl
  have total (X) (hX : E X A) : ∃! u, instanceRel E rule env X u := by
    obtain ⟨x,dx⟩ := (hd.2.1 X).mp hX
    obtain ⟨u,hu,_⟩ := get x (dom hd.1 dx)
    refine ⟨u,(spec X u).mpr ⟨x,dx,hu⟩,?_⟩
    intro v hv
    obtain ⟨y,dy,hy⟩ := (spec X v).mp hv
    cases hd.left dx dy
    exact slotUnique H hd ho hl hy hu
  obtain ⟨L',⟨g,val⟩,_⟩ := exactGraph E H rule env A total
  refine ⟨L',g,maps A L' ak g ?_,?_⟩
  · intro X u hu
    obtain ⟨x,dx,hx⟩ := (spec X u).mp ((val X u).mp hu).2
    obtain ⟨v,hv,vk⟩ := get x (dom hd.1 dx)
    exact slotUnique H hd ho hl hv hx ▸ vk
  · intro x X dx u hu
    obtain ⟨y,dy,hy⟩ := (spec X u).mp ((val X u).mp hu).2
    cases hd.left dx dy
    exact hy

omit [Nonempty M] in
theorem moveBij (hd : SisoMap E d a A) (im : Prefix.image E d s S)
    (bij : Bij E q h s) (g : graphOn E Q h) (c : Listed E d q Q) : Bij E Q h S := by
  refine ⟨g,?_,?_⟩
  · intro Y
    rw [im Y]
    constructor
    · rintro ⟨y,hy,dy⟩
      obtain ⟨i,hi,qi⟩ := (bij.2.1 y).mp hy
      exact ⟨i,hi,(c i Y).mpr ⟨y,qi,dy⟩⟩
    · rintro ⟨i,hi,qi⟩
      obtain ⟨y,hy,dy⟩ := (c i Y).mp qi
      exact ⟨y,(bij.2.1 y).mpr ⟨i,hi,hy⟩,dy⟩
  · rintro Y _ i hi j hj ⟨qi,qj⟩
    obtain ⟨y,hy,dy⟩ := (c i Y).mp qi
    obtain ⟨z,hz,dz⟩ := (c j Y).mp qj
    cases hd.left dy dz
    exact bij.2.2 y ((bij.2.1 y).mpr ⟨i,hi,hy⟩) i hi j hj ⟨hy,hz⟩

omit [Nonempty M] in
theorem movePair (hd : SisoMap E d a A) (im : Prefix.image E d s S)
    (pr : twoSet E y z s) (dy : graphValue E d y Y) (dz : graphValue E d z Z) :
    twoSet E Y Z S := by
  intro u
  rw [im u]
  constructor
  · rintro ⟨i,hi,di⟩
    rcases (pr i).mp hi with rfl|rfl
    · exact .inl (uniq hd.1 di dy)
    · exact .inr (uniq hd.1 di dz)
  · rintro (rfl|rfl)
    · exact ⟨y,(pr y).mpr (.inl rfl),dy⟩
    · exact ⟨z,(pr z).mpr (.inr rfl),dz⟩

variable {w L' : M}

def Match (E : M → M → Prop) (o n N w m V x X : M) :=
  ∀ s S, graphValue E n x s → graphValue E N X S →
    (Sop0 E o x → graphValue E w s S) ∧
    (Active E o x → graphValue E m s S) ∧
    (Sop7 E o x ∨ Sop8 E o x → setIncl E S V)

def AtomicData (E : M → M → Prop) (d a o l L' x X : M) :=
  Active E o x → ∃ h q Q, Sargs E l x h q ∧ Sargs E L' X h Q ∧
    graphOn E Q h ∧ Listed E d q Q ∧ ∀ i y, graphValue E q i y → E y a

def EqualData (E : M → M → Prop) (d o l L' x X : M) :=
  Sop3 E o x → ∃ y z Y Z, Sargs E l x y z ∧ Sargs E L' X Y Z ∧
    graphValue E d y Y ∧ graphValue E d z Z

theorem readSlot (H : modelsZF E) (ho : graphOn E o a) (hl : graphOn E l a)
    (valid : Valid E k a o l x) {u} (val : graphValue E L' X u)
    (sl : Slot E d A o l x u) : AtomicData E d a o l L' x X ∧ EqualData E d o l L' x X := by
  constructor
  · intro act
    obtain ⟨h,q,ar,_,_,into⟩ := valid.1 act
    rcases sl with ⟨_,h',q',Q,ar',g,c,pr⟩|⟨eq,_⟩|⟨no,_⟩
    · obtain ⟨rfl,rfl⟩ := argEq H hl ar ar'
      exact ⟨h,q,Q,ar,⟨u,val,pr⟩,g,c,into⟩
    · exact (clash H ho act eq).elim
    · exact (no (.inl act)).elim
  · intro eq
    rcases sl with ⟨act,_⟩|⟨_,y,z,Y,Z,ar,dy,dz,pr⟩|⟨no,_⟩
    · exact (clash H ho act eq).elim
    · exact ⟨y,z,Y,Z,ar,⟨u,val,pr⟩,dy,dz⟩
    · exact (no (.inr eq)).elim

theorem moveShape (H : modelsZF E) (hd : SisoMap E d a A) (hw : SisoMap E w v V)
    (hl : graphOn E l a) (gN : graphOn E N A)
    (sf : Same E m f F) (sp : Same E m p P) (so : Same E d o O)
    (ib : Prefix.image E d b B) (dx : graphValue E d x X)
    (names : Match E o n N w m V x X) (atomic : AtomicData E d a o l L' x X)
    (equal : EqualData E d o l L' x X) (kids : Skids E a r x s)
    (im : Prefix.image E d s S) (nd : Shape E f p v o l n b x s) :
    Shape E F P V O L' N B X S := by
  obtain ⟨U,hU,_⟩ := gN.1.2 X (hd.into dx)
  have tag {j : ℕ} (ht : ∃ u, Num E j u ∧ Stag E o x u) :
      ∃ u, Num E j u ∧ Stag E O X u := by
    obtain ⟨u,hu,tu⟩ := ht
    exact ⟨u,hu,(so x X dx u).mp tu⟩
  have sub (st : setIncl E s b) : setIncl E S B := by
    intro Y hY
    obtain ⟨y,hy,dy⟩ := (im Y).mp hY
    exact (ib Y).mpr ⟨y,st y hy,dy⟩
  have atom {g G} (sg : Same E m g G) (act : Active E o x) (atx : Atom E g n l x s b) :
      Atom E G N L' X S B := by
    obtain ⟨u,h,q,nu,gu,ar,bij,st⟩ := atx
    obtain ⟨h',q',Q,ar',arQ,gQ,c,_⟩ := atomic act
    obtain ⟨rfl,rfl⟩ := argEq H hl ar ar'
    exact ⟨U,h,Q,hU,(sg u U ((names u U nu hU).2.1 act) h).mp gu,arQ,
      moveBij hd im bij gQ c,sub st⟩
  have one (old : ∃ y, twoSet E y y s) : ∃ Y, twoSet E Y Y S := by
    obtain ⟨y,pr⟩ := old
    obtain ⟨Y,dy,_⟩ := hd.1.1.2 y ((kids y).mp ((pr y).mpr (.inl rfl))).1
    exact ⟨Y,movePair hd im pr dy dy⟩
  rcases nd with ⟨ht,xb,void,u,nu,_⟩|⟨ht,xb,atx⟩|⟨nb,rest⟩
  · refine .inl ⟨tag (j := 0) ht,(ib X).mpr ⟨x,xb,dx⟩,?_,U,hU,
      hw.into ((names u U nu hU).1 ht)⟩
    intro Y hy
    obtain ⟨y,hy,_⟩ := (im Y).mp hy
    exact void y hy
  · exact .inr (.inl ⟨tag (j := 1) ht,(ib X).mpr ⟨x,xb,dx⟩,atom sf (.inl ht) atx⟩)
  refine .inr (.inr ⟨?_,?_⟩)
  · intro h
    obtain ⟨y,hy,dy⟩ := (ib X).mp h
    cases hd.left dx dy
    exact nb hy
  rcases rest with ⟨ht,atx⟩|⟨ht,st,y,z,ar,ne,pr⟩|⟨dis,rest⟩
  · exact .inl ⟨tag (j := 2) ht,atom sp (.inr ht) atx⟩
  · obtain ⟨y',z',Y,Z,ar',arY,dy,dz⟩ := equal ht
    obtain ⟨rfl,rfl⟩ := argEq H hl ar ar'
    exact .inr (.inl ⟨tag (j := 3) ht,sub st,Y,Z,arY,fun e => ne (hd.left dy (e.symm ▸ dz)),
      movePair hd im pr dy dz⟩)
  refine .inr (.inr ⟨?_,?_⟩)
  · intro Y hy hb
    obtain ⟨y,ys,dy⟩ := (im Y).mp hy
    obtain ⟨z,zb,dz⟩ := (ib Y).mp hb
    cases hd.left dy dz
    exact dis y ys zb
  rcases rest with ⟨ht,pr⟩|ht|ht|⟨ht,pr,u,nu,_⟩
  · exact .inl ⟨tag (j := 4) ht,one pr⟩
  · exact .inr (.inl (tag (j := 5) ht))
  · exact .inr (.inr (.inl (tag (j := 6) ht)))
  · exact .inr (.inr (.inr ⟨ht.imp (tag (j := 7)) (tag (j := 8)),one pr,U,hU,
      (names u U nu hU).2.2 ht⟩))

theorem transfer : transfer_type.{w} := by
  intro M _ E H _ k f p a r t v o l n b e d A w V m D C F P O N B K
    he hd hw _ _ _ sf sp _ gN so ib names ak sub tr pairs maps
  obtain ⟨sig,ho,hl,_,all⟩ := extract he
  simp only [RisoMap,Core.satisfies,risoMap] at hd hw
  change SisoMap E d a A at hd
  change SisoMap E w v V at hw
  simp only [Rop0,Rop1,Rop2,Rop3,Rop7,Rop8,Rkids,Rnode,Rargs,Core.satisfies,
    rop0,rop1,rop2,rop3,rop7,rop8,rkids,realShape,rargs] at names ⊢
  have valid (x) (hx : E x a) : Valid E k a o l x := by
    obtain ⟨s,ks,nd⟩ := all x hx
    exact validOf H ho sig ks nd
  obtain ⟨L',g,bound,slots⟩ := build H hd ho hl valid ak sub tr pairs maps
  refine ⟨L',g,bound,?_⟩
  intro x X dx
  obtain ⟨u,hu,_⟩ := g.1.2 X (hd.into dx)
  obtain ⟨atx,eqx⟩ := readSlot H ho hl (valid x (dom hd.1 dx)) hu (slots x X dx u hu)
  refine ⟨?_,?_,eqx⟩
  · intro s S ks im
    change Skids E a r x s at ks
    obtain ⟨s',ks',nd⟩ := all x (dom hd.1 dx)
    have es : s = s' := extSet H fun y => (ks y).trans (ks' y).symm
    subst s'
    exact moveShape H hd hw hl gN sf sp so ib dx (names x X dx) atx eqx ks im nd
  · intro act
    obtain ⟨h,q,Q,ar,arQ,_,c,into⟩ := atx act
    exact ⟨h,q,Q,ar,arQ,c,into⟩

end JointFoundations.FND02.PrefixArguments
