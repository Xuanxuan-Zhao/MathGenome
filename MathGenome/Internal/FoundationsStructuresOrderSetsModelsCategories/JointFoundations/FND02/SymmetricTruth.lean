import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import Batteries.Tactic.OpenPrivate

universe w u
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.SymmetricTruth
open Core Core.Names Core.Forcing Core.Atomic Core.Reduction Core.Symmetry Core.ForcingSyntax
open Core.ClassRec NameProof SyntaxProof Symmetry Reduction ExtensionProof TruthProof FormulaTruth
open Specs.JointFoundations.FND02.SymmetricTruth
open private buildMap childName namedF namedReal mapF mapReal agrees agreeCode agreeReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open AtomicProof
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private mkGood from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private inductionOn graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private src dst from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
open private defines witnesses guardSet separate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private facts supp suppReal hit hitE hitM hitS monoM monoS smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

local notation "B" M:max => inner (fun x y : ZFSet => x ∈ y) M
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up4" x:max => some (some (some (some x)))
local notation "up5" x:max => some (some (some (some (some x))))
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R D F f x y a b p r o : A} {α : Type} {c : Rel 1} {C : Atomic.Codes} {n : ℕ}
set_option maxHeartbeats 1500000

private def guard (c : Rel 1) {β : Type} : Form (Option (Slots β)) :=
  hsF c v2 v4 (up5 none) none

private theorem guard_eq {β : Type} (s : Slots β → A) :
    guardSet E (guard c) s = HS E c (s v1) (s v3) (s v4) := by
  ext z
  exact hsReal (E := E) c v2 v4 (up5 none) none (fun i => i.elim z s)

theorem codeExists (C : Atomic.Codes) (c : Rel 1) (φ : Form α) :
    ∃ code, computes.{w} C c φ code := by
  obtain ⟨k,h⟩ := defines.{w} C (parse φ) (β := Slots α) v1 v2 none
    (guard c) (fun i => up5 i) Fin.elim0
  refine ⟨k,?_⟩
  intro M _ e P R D F p v
  have t := h e (args P R D F p v)
  rw [guard_eq,Subsingleton.elim (args P R D F p v ∘ (Fin.elim0 : Fin 0 → Slots α))
    (Fin.elim0 : Fin 0 → M)] at t
  exact t

section
variable (j : Auto E P R f)
include j
omit [Nonempty A] in
private theorem allP {U V : A → Prop} (h : ∀ x y, graphValue E f x y → (U x ↔ V y)) :
    (∀ x, E x P → U x) ↔ ∀ y, E y P → V y := by
  constructor
  · intro k y hy
    obtain ⟨x,d⟩ := (j.onto y).mp hy
    exact (h x y d).mp (k x (src j d))
  intro k x hx
  obtain ⟨y,d⟩ := (j.fn.1.1 x).mp hx
  exact (h x y d).mpr (k y (dst j d))

omit [Nonempty A] in
private theorem density (l : graphValue E f p a) {U V : A → Prop}
    (h : ∀ x y, graphValue E f x y → (U x ↔ V y)) :
    denseAt E P R U p ↔ denseAt E P R V a := by
  apply allP j
  intro q b m
  apply imp_congr (j.order m l)
  constructor
  · rintro ⟨r,hr,d,k⟩
    obtain ⟨z,t⟩ := (j.fn.1.1 r).mp hr
    exact ⟨z,dst j t,(j.order t m).mp d,(h r z t).mp k⟩
  rintro ⟨z,hz,d,k⟩
  obtain ⟨r,t⟩ := (j.onto z).mp hz
  exact ⟨r,src j t,(j.order t m).mpr d,(h r z t).mpr k⟩

variable (H : modelsZF E) (T : translates E P P (graphValue E f) (trName E c f))
  (Lw : clauses E C P R) {u v : A}
include H T
private theorem pairAll (nx : isName E P x) (l : trName E c f x u)
    {U V : A → A → Prop}
    (h : ∀ s q b z, graphValue E x s q → trName E c f s b → graphValue E f q z →
      (U s q ↔ V b z)) :
    (∀ s q, graphValue E x s q → U s q) ↔ ∀ b z, graphValue E u b z → V b z := by
  constructor
  · intro k b z d
    obtain ⟨s,q,r,m,n⟩ := ((T.2 _ _ nx l).2 _ _).mp d
    exact (h s q b z r m n).mp (k s q r)
  intro k s q r
  obtain ⟨b,m,_⟩ := T.1 s
  obtain ⟨z,n⟩ := (j.fn.1.1 q).mp (childName H nx r).2
  exact (h s q b z r m n).mpr (k b z (((T.2 _ _ nx l).2 _ _).mpr ⟨s,q,r,m,n⟩))

include Lw
private theorem memMove (ny : isName E P y) (ly : trName E c f y v)
    (ih : ∀ s t, subname E s y → trName E c f s t → agrees E C.equal P R P R f x s u t) :
    agrees E C.member P R P R f x y u v := by
  intro p a l
  rw [Lw.1,Lw.1]
  apply density j l
  intro r z m
  rw [← not_iff_not]
  simp only [not_exists,not_and]
  apply pairAll j H T ny ly
  intro s q b d hs g t
  exact imp_congr (j.order m t) (not_congr (ih s b ⟨q,hs⟩ g r z m))

private theorem subMove (nx : isName E P x) (ny : isName E P y)
    (lx : trName E c f x u) (ly : trName E c f y v)
    (ih : ∀ s t b d, subname E s x → subname E t y → trName E c f s b →
      trName E c f t d → agrees E C.equal P R P R f s t b d) :
    agrees E C.inclusion P R P R f x y u v := by
  intro p a l
  rw [Lw.2.1,Lw.2.1]
  apply pairAll j H T nx lx
  intro s q b z k n m
  apply allP j
  intro r d t
  exact imp_congr (j.order t l) (imp_congr (j.order t m)
    (memMove j H T Lw ny ly (fun i e hi h => ih s i b e ⟨q,k⟩ hi n h) r d t))

private theorem equalityMove (x) : isName E P x → ∀ y u v, isName E P y →
    trName E c f x u → trName E c f y v → agrees E C.equal P R P R f x y u v := by
  let code : Dom 3 := (namedF (some 0) v0).imp (univ (univ (univ (
    (namedF (up4 0) v2).imp ((mapF c (up4 2) v3 v1).imp ((mapF c (up4 2) v2 v0).imp
      (agreeCode C.equal (up4 0) (up4 1) (up4 0) (up4 1) (up4 2) v3 v2 v1 v0)))))))
  refine inductionOn H (fun z => isName E P z → ∀ y u v, isName E P y →
    trName E c f z u → trName E c f y v → agrees E C.equal P R P R f z y u v)
    code ![P,R,f] ?_ ?_ x
  · intro z
    let _ := interpret E
    simp only [point,Core.satisfies,code,Formula.realize_imp,univClause,namedReal,mapReal,
      agreeReal,Option.elim]
    rfl
  intro z ih nz y u v ny l m p a d
  have aux (s t b e) (hs : subname E s z) (ht : subname E t y) :=
    ih s (.inr hs) (childName H nz hs.choose_spec).1 t b e (childName H ny ht.choose_spec).1
  rw [Lw.2.2 _ _ _ (src j d),Lw.2.2 _ _ _ (dst j d)]
  refine and_congr (subMove j H T Lw nz ny l m aux p a d)
    (subMove j H T Lw ny nz m l ?_ p a d)
  intro t s e b ht hs g k r q h
  have i := aux s t b e hs ht k g r q h
  rw [Lw.2.2 _ _ _ (src j h),Lw.2.2 _ _ _ (dst j h)] at i ⊢
  exact and_comm.trans (i.trans and_comm)
end

def action (E : A → A → Prop) (c : Rel 1) (P D : A) :=
  ∀ f, E f D → translates E P P (graphValue E f) (trName E c f)

theorem preActionExists : ∃ c : Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → ∀ P R o D F, PreSystem E P R o D F → action E c P D := by
  obtain ⟨c,h⟩ := buildMap.{w} false
  exact ⟨c,fun E H P R o D F S f hf => h E H P P f (fun _ _ k => dst (S.auto f hf) k)⟩

theorem preEquivariant (H : modelsZF E) (S : PreSystem E P R o D F) (T : action E c P D)
    (Lw : clauses E C P R) (hf : E f D) (v w : α → A)
    (vw : ∀ i, isName E P (v i) ∧ trName E c f (v i) (w i))
    (t : Tree α n) (b e : Fin n → A)
    (be : ∀ i, isName E P (b i) ∧ trName E c f (b i) (e i))
    (p a) (l : graphValue E f p a) :
    forces E C P R (HS E c P D F) v t b p ↔ forces E C P R (HS E c P D F) w t e a := by
  have j := S.auto f hf
  have m := T f hf
  have slotH {k} (b e : Fin k → A)
      (h : ∀ i, isName E P (b i) ∧ trName E c f (b i) (e i)) (i) :
      isName E P (Sum.elim v b i) ∧ trName E c f (Sum.elim v b i) (Sum.elim w e i) := by
    cases i with
    | inl i => exact vw i
    | inr i => exact h i
  induction t generalizing p a with
  | bot => rfl
  | equal i k =>
    have x := slotH b e be i
    have y := slotH b e be k
    exact equalityMove j H m Lw _ x.1 _ _ _ y.1 x.2 y.2 p a l
  | member i k =>
    have x := slotH b e be i
    have y := slotH b e be k
    refine memMove j H m Lw y.1 y.2 ?_ p a l
    rintro s t ⟨q,d⟩ g
    exact equalityMove j H m Lw _ x.1 _ _ _ (childName H y.1 d).1 x.2 g
  | neg t ih =>
    apply allP j
    exact fun r z h => imp_congr (j.order h l) (not_congr (ih b e be r z h))
  | conj t u i k => exact and_congr (i b e be p a l) (k b e be p a l)
  | ex t ih =>
    apply density j l
    intro r z h
    have step (x y : A) (nx : isName E P x) (d : trName E c f x y) :=
      ih (Fin.snoc b x) (Fin.snoc e y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx d
        | cast i => simpa only [Fin.snoc_castSucc] using be i) r z h
    constructor
    · rintro ⟨x,nx,s,k⟩
      obtain ⟨y,d,_⟩ := m.1 x
      exact ⟨y,(m.2 _ _ nx d).1,preMoveHS H S T hf x s y d,(step x y nx d).mp k⟩
    rintro ⟨y,ny,s,k⟩
    obtain ⟨g,hg,iv⟩ := S.group.2.1 f hf
    obtain ⟨x,d,_⟩ := (T g hg).1 y
    have nx := ((T g hg).2 _ _ ny d).1
    have rev : inv E g f := by
      intro q r u
      obtain ⟨z,i⟩ := ((S.auto f hf).onto q).mp (src (S.auto g hg) u)
      have eq := ((S.auto g hg).fn.1.2 q (src (S.auto g hg) u)).unique (iv z q i) u
      exact eq ▸ i
    exact ⟨x,nx,preMoveHS H S T hg y s x d,(step x y nx (preUndo H S T hg hf rev ny d)).mpr k⟩

theorem preSymmetry : preSymmetry_type.{w} := by
  obtain ⟨C,_,_,hC⟩ := atomicForcing.{w}
  obtain ⟨c,hc⟩ := preActionExists.{w}
  refine ⟨C,c,fun φ => codeExists C c φ,?_⟩
  intro A _ E H P R o D F S
  have T := hc E H P R o D F S
  obtain ⟨_,l,k⟩ := hC E H P R
  obtain ⟨m,_,e⟩ := k S.pos.1
  refine ⟨l,T,?_⟩
  intro α φ v
  obtain ⟨code,h⟩ := codeExists.{w} C c φ
  refine ⟨forcingLaws E P R S.pos.1 C m e _ v _ _,?_,?_⟩
  · exact separate H P (fun i => args P R D F P v (some i)) code _ (fun p => h E P R D F p v)
  intro f hf w vw
  exact ⟨fun i => preMoveHS H S T hf _ (vw i).1 _ (vw i).2,
    preEquivariant H S T l hf v w (fun i => ⟨(vw i).1.1,(vw i).2⟩)
      (parse φ) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)⟩

theorem actionExists : ∃ c : Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → ∀ P R o D F, System E P R o D F → action E c P D := by
  obtain ⟨c,h⟩ := preActionExists.{w}
  exact ⟨c,fun E H P R o D F S => h E H P R o D F (toPreSystem S)⟩

theorem equivariant (H : modelsZF E) (S : System E P R o D F) (T : action E c P D)
    (Lw : clauses E C P R) (hf : E f D) (v w : α → A)
    (vw : ∀ i, isName E P (v i) ∧ trName E c f (v i) (w i))
    (t : Tree α n) (b e : Fin n → A)
    (be : ∀ i, isName E P (b i) ∧ trName E c f (b i) (e i))
    (p a) (l : graphValue E f p a) :
    forces E C P R (HS E c P D F) v t b p ↔ forces E C P R (HS E c P D F) w t e a :=
  preEquivariant H (toPreSystem S) T Lw hf v w vw t b e be p a l

theorem symmetry : symmetry_type.{w} := by
  obtain ⟨C,c,h,k⟩ := preSymmetry.{w}
  exact ⟨C,c,h,fun E H P R o D F S => k E H P R o D F (toPreSystem S)⟩

variable (C : Atomic.Codes) (c : Rel 1)

private def prepared (M : ZFSet.{u}) [Nonempty ↥M] : ∀ {n}, Tree α n → Prop
  | _, .neg t => prepared M t ∧ ∀ P R D F v b, Decided (B M) P R
      (forces (B M) C P R (HS (B M) c P D F) v t b)
  | _, .ex t => prepared M t ∧ ∀ P R D F v b, Decided (B M) P R
      (fun q => ∃ x, isName (B M) P x ∧ HS (B M) c P D F x ∧
        forces (B M) C P R (HS (B M) c P D F) v t (Fin.snoc b x) q)
  | _, .conj t r => prepared M t ∧ prepared M r
  | _, _ => True

private theorem prepareTree (t : Tree α n) :
    Supported.{u} fun M _ => prepared C c M t := by
  induction t with
  | @neg m t ih =>
    obtain ⟨f,hf⟩ := defines.{u+1} C t (β := Slots (α ⊕ Fin m)) v1 v2 none
      (guard c) (fun i => up5 (.inl i)) (fun i => up5 (.inr i))
    apply FormulaTruth.join ih
    apply weaken (decisionSupport.{u} f none v1)
    intro M _ _ h P R D F v b
    apply h (fun i => args P R D F P (Sum.elim v b) (some i))
    intro p
    have k := hf (B M) (args P R D F p (Sum.elim v b))
    rw [guard_eq] at k
    exact k
  | @ex m t ih =>
    obtain ⟨f,hf⟩ := witnesses (defines.{u+1} C t) (β := Slots (α ⊕ Fin m)) v1 v2 none
      (guard c) (fun i => up5 (.inl i)) (fun i => up5 (.inr i))
    apply FormulaTruth.join ih
    apply weaken (decisionSupport.{u} f none v1)
    intro M _ _ h P R D F v b
    apply h (fun i => args P R D F P (Sum.elim v b) (some i))
    intro p
    have k := hf (B M) (args P R D F p (Sum.elim v b))
    rw [guard_eq] at k
    exact k
  | conj _ _ i j => exact FormulaTruth.join i j
  | _ => exact ⟨∅,by simp,fun _ _ _ _ => trivial⟩


variable {C c} {M : ZFSet.{u}} [Nonempty ↥M] {N : Names.Codes}

private theorem uniformLaws (tr : transSet Vmem M) (P R : ↥M)
    (h : isPreorder (B M) P R) (l : clauses (B M) C P R)
    (m : ∀ x y, represented (B M) P (test (B M) C.member P R x y))
    (e : ∀ x y, represented (B M) P (test (B M) C.equal P R x y)) :
    ∀ (X : Set ↥M) {α : Type} {n} (v : α → ↥M) (t : Tree α n) b,
      good (B M) P R (forces (B M) C P R X v t b) := by
  have refl := h.2.2.1
  have trans := h.2.2.2
  have mem (x y : ↥M) := mkGood h (test (B M) C.member P R x y)
    (fun _ _ hp hq d => monoM l h.2.2 hp hq d) (by
      intro p _ dense
      apply (l.1 x y p).mpr
      intro q hq qp
      obtain ⟨r,hr,rq,k⟩ := dense q hq qp
      obtain ⟨z,hz,zr,t⟩ := (l.1 x y r).mp k r hr (refl r hr)
      exact ⟨z,hz,trans z r q hz hr hq zr rq,t⟩)
  have inc (x y : ↥M) := mkGood h (test (B M) C.inclusion P R x y)
    (fun _ _ hp hq d => monoS l h.2.2 hp hq d) (by
      intro p hp dense
      apply (l.2.1 x y p).mpr
      intro a s ha q hq qp qs
      obtain ⟨i,hi,k⟩ := qs
      obtain ⟨b,_,c,hc,j⟩ := h.2.1 i hi
      have pair := ExternalGround.groundPair M tr
      have cs : c = s := Subtype.ext (ZFSet.pair_inj.mp
        (((pair b c i).mp j).symm.trans ((pair q s i).mp k))).2
      subst c
      apply ((mem a y).2.1 q hq).mp
      intro r hr rq
      obtain ⟨z,hz,zr,t⟩ := dense r hr (trans r q p hr hq hp rq qp)
      exact ⟨z,hz,zr,(l.2.1 x y z).mp t a s ha z hz (refl z hz)
        (trans z q s hz hq hc (trans z r q hz hr hq zr rq) (show stronger (B M) R q s from ⟨i,hi,k⟩))⟩)
  apply forcingLaws _ P R h C (fun x y => ⟨m x y,(mem x y).1,(mem x y).2.1⟩)
  intro x y
  refine ⟨e x y,?_⟩
  suffices g : good (B M) P R (test (B M) C.equal P R x y) from ⟨g.1,g.2.1⟩
  apply mkGood h
  · intro p q hp hq qp k
    obtain ⟨a,b⟩ := (l.2.2 x y p hp).mp k
    exact (l.2.2 x y q hq).mpr ⟨(inc x y).1 p q hp hq qp a,(inc y x).1 p q hp hq qp b⟩
  intro p hp d
  apply (l.2.2 x y p hp).mpr
  refine ⟨((inc x y).2.1 p hp).mp ?_,((inc y x).2.1 p hp).mp ?_⟩
  · intro q hq qp
    obtain ⟨r,hr,rq,t⟩ := d q hq qp
    exact ⟨r,hr,rq,((l.2.2 x y r hr).mp t).1⟩
  intro q hq qp
  obtain ⟨r,hr,rq,t⟩ := d q hq qp
  exact ⟨r,hr,rq,((l.2.2 x y r hr).mp t).2⟩

section
variable {G : Set A} {U V : A → Prop} (ord : isPreorder E P R) (g : genericOver E P R G)
include g
omit [Nonempty A] in
private theorem common (u : good E P R U) (v : good E P R V) :
    ((∃ p ∈ G, U p) ∧ ∃ p ∈ G, V p) ↔ ∃ p ∈ G, U p ∧ V p := by
  constructor
  · rintro ⟨⟨p,hp,k⟩,q,hq,l⟩
    obtain ⟨r,hr,a,b⟩ := g.1.2.2.2 p hp q hq
    have s := g.1.1
    exact ⟨r,hr,u.1 p r (s p hp) (s r hr) a k,v.1 q r (s q hq) (s r hr) b l⟩
  rintro ⟨p,hp,k,l⟩
  exact ⟨⟨p,hp,k⟩,p,hp,l⟩

include ord
omit [Nonempty A] in
private theorem negMeet (u : good E P R U) (d : Decided E P R U) :
    (¬ ∃ p ∈ G, U p) ↔ ∃ p ∈ G, negative E P R U p := by
  constructor
  · intro k
    obtain ⟨p,h,l⟩ := meet ord g d
    exact ⟨p,h,l.resolve_left fun z => k ⟨p,h,z⟩⟩
  rintro ⟨p,h,n⟩ ⟨q,k,t⟩
  obtain ⟨r,m,a,b⟩ := g.1.2.2.2 p h q k
  exact n r (g.1.1 r m) a (u.1 q r (g.1.1 q k) (g.1.1 r m) b t)

omit [Nonempty A] in
private theorem denseMeet (d : Decided E P R U)
    (h : ∃ p ∈ G, denseAt E P R U p) : ∃ q ∈ G, U q := by
  obtain ⟨p,hp,l⟩ := h
  obtain ⟨q,hq,k⟩ := meet ord g d
  refine ⟨q,hq,k.resolve_right ?_⟩
  intro no
  obtain ⟨r,hr,a,b⟩ := g.1.2.2.2 p hp q hq
  obtain ⟨s,hs,i,t⟩ := l r (g.1.1 r hr) a
  exact no s hs (ord.2.2.2 s r q hs (g.1.1 r hr) (g.1.1 q hq) i b) t
end


theorem preGenericThrough : preGenericThrough_type.{u} := by
  intro M _ tr P R p h hp
  let members (d : ↥M) := {x : ↥M | (B M) x d}
  have hc := (Set.to_countable {d | dense (B M) P R d}).image members
  obtain ⟨A,sub,pg,up,dir,meetD⟩ := Forcing.countableDenseFilter (members P)
    (stronger (B M) R) h.2.2.1 (fun x hx y hy z hz => h.2.2.2 x y z hx hy hz) _ hc
    (by
      rintro _ ⟨d,hd,rfl⟩
      exact ⟨fun {_} hx => hd.1 _ hx,hd.2⟩) p hp
  let G := ZFSet.sep (fun z => ∃ hz : z ∈ M, (⟨z,hz⟩ : ↥M) ∈ A) P.val
  have eq : {x : ↥M | x.val ∈ G} = A := by
    ext x
    exact ZFSet.mem_sep.trans ⟨fun h => h.2.choose_spec,fun a => ⟨sub a,x.property,a⟩⟩
  refine ⟨G,(ExternalGround.groundGeneric M tr P R G (fun _ a => (ZFSet.mem_sep.mp a).1)).mp ?_,
    ZFSet.mem_sep.mpr ⟨hp,p.property,pg⟩⟩
  rw [eq]
  exact ⟨⟨fun _ a => sub a,⟨p,pg⟩,up,dir⟩,fun d hd => meetD _ ⟨d,hd,rfl⟩⟩

omit [Nonempty ↥M] in
private theorem internalGeneric (tr : transSet Vmem M) (P R : ↥M) (G : ZFSet.{u})
    (g : isGeneric Vmem M P.val R.val G) : genericOver (B M) P R {p | p.val ∈ G} :=
  (ExternalGround.groundGeneric M tr P R G (fun _ a => g.1.1 _ a)).mpr g

omit [Nonempty ↥M] in
private theorem preAllGenerics [Countable ↥M] (tr : transSet Vmem M) (P R : ↥M)
    (pos : isPreorder (B M) P R) (U : ↥M → Prop) (h : good (B M) P R U)
    (T : ZFSet.{u} → Prop) (eq : ∀ G, isGeneric Vmem M P.val R.val G →
      (T G ↔ ∃ p : ↥M, p.val ∈ G ∧ U p)) (p : ↥M) (hp : (B M) p P) :
    U p ↔ ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → T G := by
  refine ⟨fun u G g pg => (eq G g).mpr ⟨p,pg,u⟩,fun t => (h.2.1 p hp).mp ?_⟩
  intro q hq qp
  obtain ⟨G,g,qg⟩ := preGenericThrough M tr P R q pos hq
  have f := (internalGeneric tr P R G g).1
  obtain ⟨r,rg,u⟩ := (eq G g).mp (t G g (f.2.2.1 q qg p hp qp))
  obtain ⟨s,sg,sq,sr⟩ := f.2.2.2 q qg r rg
  exact ⟨s,f.1 s sg,sq,h.1 r s (f.1 r rg) (f.1 s sg) sr u⟩

-- Read the atomic clauses as relations on active children.  The equality
-- induction descends on one name, reversing the comparison for the other inclusion.
private theorem atomicValues (tr : transSet Vmem M) (l : laws (M := ZFSet.{u}) Vmem N)
    (P R : ↥M) (G : ZFSet.{u}) (h : isPreorder (B M) P R)
    (fa : facts (B M) C P R) (g : genericOver (B M) P R {p | p.val ∈ G}) :
    ∀ (x y : ↥M) (a b : ZFSet.{u}), name Vmem N P.val x.val → name Vmem N P.val y.val →
    val Vmem N G x.val a → val Vmem N G y.val b →
    (a ∈ b ↔ hit (B M) P R {p | p.val ∈ G} C.member x y) ∧
    (a = b ↔ hit (B M) P R {p | p.val ∈ G} C.equal x y) := by
  let H : Set ↥M := {p | p.val ∈ G}
  let named (x : ↥M) := name Vmem N P.val x.val
  let V (x : ↥M) := ((l.2.2.2.2.1 G).1 x.val).exists.choose
  have vt := l.2.2.2.2.1 G
  have ev (x : ↥M) : val Vmem N G x.val (V x) := (vt.1 x.val).exists.choose_spec
  have child {x t p : ↥M} (nx : named x) (k : graphValue (B M) x t p) :
      named t ∧ (B M) p P := by
    obtain ⟨z,hz,j⟩ := graphUp tr k
    obtain ⟨u,nu,q,hq,b⟩ := (l.2.1 _ _).mp nx z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality Vmem ambient t.val p.val u q z z j b).mp rfl
    exact ⟨nu,hq⟩
  have active (x : ↥M) (a : ZFSet.{u}) :
      a ∈ V x ↔ ∃ t p, graphValue (B M) x t p ∧ p ∈ H ∧ a = V t := by
    refine (vt.2 _ _ (ev x) a).trans ?_
    constructor
    · rintro ⟨u,⟨q,qg,k⟩,v⟩
      obtain ⟨hu,hq,j⟩ := graphDown tr (x := x) k
      exact ⟨⟨u,hu⟩,⟨q,hq⟩,j,qg,(vt.1 u).unique v (ev ⟨u,hu⟩)⟩
    rintro ⟨t,p,k,hp,rfl⟩
    exact ⟨t.val,⟨p.val,hp,graphUp tr k⟩,ev t⟩
  let eqAt (x y : ↥M) := V x = V y ↔ hit (B M) P R H C.equal x y
  have membership (x y : ↥M) (ny : named y)
      (ih : ∀ u q, graphValue (B M) y u q → eqAt x u) :
      V x ∈ V y ↔ hit (B M) P R H C.member x y := by
    rw [active,hitM fa h.2.2 g x y (fun _ _ k => (child ny k).2)]
    exact exists_congr fun u => exists_congr fun q =>
      and_congr_right fun k => and_congr_right' (ih u q k)
  have subset (x y : ↥M) (nx : named x) (ny : named y)
      (ih : ∀ t p, graphValue (B M) x t p → ∀ u q, graphValue (B M) y u q → eqAt t u) :
      V x ⊆ V y ↔ hit (B M) P R H C.inclusion x y := by
    rw [hitS fa h.2.2 g x y (fun _ _ k => (child nx k).2)]
    constructor
    · intro sub t p k pg
      exact (membership t y ny (ih t p k)).mp (sub ((active x _).mpr ⟨t,p,k,pg,rfl⟩))
    intro sub a ha
    obtain ⟨t,p,k,pg,rfl⟩ := (active x a).mp ha
    exact (membership t y ny (ih t p k)).mpr (sub t p k pg)
  have he := hitE fa.1 h.2.2 g
  have reverse (x y : ↥M) (d : eqAt x y) : eqAt y x := by
    unfold eqAt at *
    exact eq_comm.trans (d.trans ((he x y).trans (and_comm.trans (he y x).symm)))
  have eqAll (x : ↥M) : named x → ∀ y, named y → eqAt x y := by
    induction x using (InvImage.wf (fun z : ↥M => z.val.rank) wellFounded_lt).induction with
    | h x ih =>
      intro nx y ny
      have step t p (k : graphValue (B M) x t p) u q (j : graphValue (B M) y u q) :=
        ih t (smaller tr k) (child nx k).1 u (child ny j).1
      exact le_antisymm_iff.trans ((and_congr (subset x y nx ny step)
        (subset y x ny nx (fun u q j t p k => reverse t u (step t p k u q j)))).trans
          (he x y).symm)
  intro x y a b nx ny va vb
  rw [(vt.1 _).unique va (ev x),(vt.1 _).unique vb (ev y)]
  exact ⟨membership x y ny (fun t _ k => eqAll x nx t (child ny k).1),eqAll x nx y ny⟩

private theorem treeTruth (tr : transSet Vmem M) (atom : ∀ P R, facts (B M) C P R)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (P R D F : ↥M) (G W : ZFSet.{u})
    (pos : isPreorder (B M) P R) (gen : isGeneric Vmem M P.val R.val G)
    (abs : ∀ x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (ext : ∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z)
    (v : α → ↥M) (w : α → ↥W) (vw : Matches N P.val G v w)
    (law : ∀ {n} (t : Tree α n) b, good (B M) P R (forces (B M) C P R (HS (B M) c P D F) v t b))
    (t : Tree α n) (ready : prepared C c M t)
    (b : Fin n → ↥M) (e : Fin n → ↥W) (be : Matches N P.val G b e) :
    ForcingSyntax.truth (B W) w t e ↔
      ∃ p : ↥M, p.val ∈ G ∧ forces (B M) C P R (HS (B M) c P D F) v t b p := by
  have ord := pos
  have g := internalGeneric tr P R G gen
  have atomic {m} (b : Fin m → ↥M) (e : Fin m → ↥W) (h : Matches N P.val G b e)
      (i j : α ⊕ Fin m) := by
    have k : Matches N P.val G (Sum.elim v b) (Sum.elim w e) := by
      rintro (x|x)
      · exact vw x
      · exact h x
    exact atomicValues tr Lw P R G pos (atom P R) g _ _ _ _ (k i).1 (k j).1 (k i).2 (k j).2
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | equal i j => exact Subtype.ext_iff.trans (atomic b e be i j).2
  | member i j => exact (atomic b e be i j).1
  | neg t ih =>
    exact (not_congr (ih ready.1 b e be)).trans
      (negMeet ord g (law t b) (ready.2 P R D F v b))
  | conj t s i j =>
    exact (and_congr (i ready.1 b e be) (j ready.2 b e be)).trans
      (common g (law t b) (law s b))
  | ex t ih =>
    have step (x : ↥M) (y : ↥W) (hx : HS (B M) c P D F x)
        (ev : val Vmem N G x.val y.val) :=
      ih ready.1 (Fin.snoc b x) (Fin.snoc e y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro ((abs x).mp hx.1) ev
        | cast i => simpa only [Fin.snoc_castSucc] using be i)
    constructor
    · rintro ⟨y,k⟩
      obtain ⟨x,hx,ev⟩ := (ext _).mp y.property
      obtain ⟨p,hp,u⟩ := (step x y hx ev).mp k
      refine ⟨p,hp,?_⟩
      intro q hq d
      exact ⟨q,hq,ord.2.2.1 q hq,x,hx.1,hx,
        (law t (Fin.snoc b x)).1 p q (g.1.1 p hp) hq d u⟩
    intro k
    obtain ⟨q,hq,x,_,hx,u⟩ := denseMeet ord g (ready.2 P R D F v b) k
    obtain ⟨z,ev,_⟩ := (Lw.2.2.2.2.1 G).1 x.val
    let y : ↥W := ⟨z,(ext z).mpr ⟨x,hx,ev⟩⟩
    exact ⟨y,(step x y hx ev).mpr ⟨q,hq,u⟩⟩

private theorem formulaTruth (tr : transSet Vmem M) (atom : ∀ P R, facts (B M) C P R)
    (Lw : laws (M := ZFSet.{u}) Vmem N)
    (P R D F : ↥M) (G : ZFSet.{u})
    (pos : isPreorder (B M) P R) (gen : isGeneric Vmem M P.val R.val G)
    (abs : ∀ x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (v : α → ↥M) (hv : ∀ i, HS (B M) c P D F (v i))
    (law : ∀ {n} (t : Tree α n) b, good (B M) P R (forces (B M) C P R (HS (B M) c P D F) v t b))
    (φ : Form α) (d : prepared C c M (parse φ)) :
    holds N c M P D F G v φ ↔
      ∃ p : ↥M, p.val ∈ G ∧ forces (B M) C P R (HS (B M) c P D F) v (parse φ) Fin.elim0 p := by
  let sym := fun z => ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z
  have test (W : ZFSet.{u}) (hw : ∀ z, z ∈ W ↔ sym z)
      (w : α → ↥W) (ev : ∀ i, val Vmem N G (v i).val (w i).val) :=
    (parseCorrect (B W) φ w Fin.elim0).symm.trans
      (treeTruth tr atom Lw P R D F G W pos gen abs hw v w
        (fun i => ⟨(abs _).mp (hv i).1,ev i⟩) law (parse φ) d Fin.elim0 Fin.elim0
        (fun i => Fin.elim0 i))
  constructor
  · rintro ⟨W,hw,w,ev,k⟩
    exact (test W hw w ev).mp k
  intro k
  let value (x : ↥M) := ((Lw.2.2.2.2.1 G).1 x.val).exists.choose
  let W := ZFSet.sep sym (ZFSet.range value)
  have hw (z) : z ∈ W ↔ sym z := by
    refine ZFSet.mem_sep.trans (and_iff_right_of_imp ?_)
    rintro ⟨x,_,t⟩
    have h := (Lw.2.2.2.2.1 G).1 x.val
    exact ZFSet.mem_range.mpr ⟨x,h.unique h.exists.choose_spec t⟩
  have ev (i : α) : ∃ y : ↥W, val Vmem N G (v i).val y.val := by
    obtain ⟨z,hz,_⟩ := (Lw.2.2.2.2.1 G).1 (v i).val
    exact ⟨⟨z,(hw z).mpr ⟨_,hv i,hz⟩⟩,hz⟩
  choose w h using ev
  exact ⟨W,hw,w,h,(test W hw w h).mpr k⟩


theorem preTruth : preTruth_type.{u} := by
  obtain ⟨C,_,_,h⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R := fun E H P R => (h E H P R).2.1
  obtain ⟨c₀,act⟩ := preActionExists.{u+1}
  obtain ⟨N,s,k⟩ := names.{u+1}
  obtain ⟨Lw,_,ab⟩ := (k (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  refine ⟨Reduction.localTests,C,N,c₀,Lw,act,?_⟩
  intro c α φ
  obtain ⟨code,comp⟩ := codeExists.{u+1} C c φ
  have atomic := sentence.{u} (supp C) (fun E H => (suppReal C).mpr fun P R =>
    ⟨cl E H P R,conditionSet H _ P R,conditionSet H _ P R⟩)
  have nm := FormulaTruth.sentence.{u} s (fun E H =>
    (k E).1.mpr ⟨((k E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  obtain ⟨S,sub,sup⟩ := FormulaTruth.join (FormulaTruth.join nm atomic)
    (FormulaTruth.join (FormulaTruth.join (testSupport C.member) (testSupport C.equal)) (prepareTree C c (parse φ)))
  refine ⟨code,S,comp,sub,?_⟩
  intro M _ tr sat P R pos
  obtain ⟨⟨sm,atEq⟩,law,d⟩ := sup M tr sat
  have fa := (suppReal C).mp atEq
  have cla := (fa P R).1
  have reg := uniformLaws tr P R pos cla (law.1 P R) (law.2 P R)
  refine ⟨cla,?_⟩
  intro D F v hv
  have m := ((k _).1.mp sm).1
  have abs := ab M tr sm
  have na (x : ↥M) := (m.1 P x).symm.trans (abs.1 P x)
  have g := reg (HS (B M) c P D F) v (parse φ) Fin.elim0
  have eq := fun G gen => formulaTruth tr fa Lw P R D F G pos gen na v hv
    (fun t b => reg _ v t b) φ d
  refine ⟨g,eq,?_⟩
  intro count
  exact preAllGenerics tr P R pos _ g _ eq

theorem truth : truth_type.{u} := by
  obtain ⟨tests,C,N,c,l,act,h⟩ := preTruth.{u}
  refine ⟨tests,C,N,c,l,fun E H P R o D F S => act E H P R o D F (toPreSystem S),?_⟩
  intro d α φ
  obtain ⟨code,T,k,t,b⟩ := h d φ
  exact ⟨code,T,k,t,fun M _ tr sat P R o pos =>
    b M tr sat P R (preorder tr P R o pos)⟩

/-- Transfer the computation along the inverse collapse, retaining the system parameters. -/
theorem transportCode {φ : Form α} {code : Form (Slots α)}
    (h : computes.{w} C c φ code) {Y : Type w} [Nonempty Y] (J : Y → Y → Prop)
    (j : A → Y) (el : ∀ s, Core.satisfies E code s ↔ Core.satisfies J code (j ∘ s))
    (P R D F p : A) (v : α → A) :
    forces E C P R (HS E c P D F) v (parse φ) Fin.elim0 p ↔
    forces J C (j P) (j R) (HS J c (j P) (j D) (j F)) (j ∘ v) (parse φ) Fin.elim0 (j p) := by
  rw [← h,← h,el]
  have eq : j ∘ args P R D F p v = args (j P) (j R) (j D) (j F) (j p) (j ∘ v) := by
    funext i
    rcases i with _|(_|(_|(_|(_|i)))) <;> rfl
  rw [eq]


open Specs.JointFoundations.FND02.LocalTest (Ground)

/-- Fixed formulas can be tested through conditions in countable collapses.
The finite fragment may be enlarged to include the other sentences of the test. -/
theorem preLocalTesting : preLocalTesting_type.{u} := by
  intro α c φ
  obtain ⟨tests,C,N,_,lw,_,h⟩ := preTruth.{u}
  obtain ⟨code,T,k,sub,sup⟩ := h c φ
  refine ⟨C,N,code,T,lw,k,sub,?_⟩
  intro S ts n ψ test
  apply tests.2.2 S ψ
  intro M g
  let _ := g.1
  apply test M g
  intro P R o D F sys v hv p hp
  have a := sup M g.2.1 (fun σ ht => g.2.2.2.1 σ (ts ht)) P R sys.pos.1
  exact (k (B M) P R D F p v).trans ((a.2 D F v hv).2.2 g.2.2.1 p hp)

theorem localTesting (c : Rel 1) (φ : Form α) :
    ∃ (C : Atomic.Codes) (N : Names.Codes) (code : Form (Slots α)) (T : Finset L.Sentence),
      laws (M := ZFSet.{u}) Vmem N ∧ computes.{u+1} C c φ code ∧ (T : L.Theory) ⊆ Core.ZF ∧
      ∀ S : Finset L.Sentence, T ⊆ S → ∀ {n} (ψ : TupleForm n),
      (∀ M : ZFSet.{u}, Ground S M → ∀ [Nonempty ↥M],
        (∀ P R o D F : ↥M, System (B M) P R o D F →
          ∀ v : α → ↥M, (∀ i, HS (B M) c P D F (v i)) →
          ∀ p : ↥M, (B M) p P →
            (Core.satisfies (B M) code (args P R D F p v) ↔
              ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G → holds N c M P D F G v φ)) →
        ∀ v, Core.truth (B M) ψ v) →
      (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (∀ σ ∈ S, Core.truth (B M) σ default) → ∀ v, Core.truth (B M) ψ v) ∧
      ((∀ σ ∈ S, Core.truth (M := ZFSet.{u}) Vmem σ default) →
        ∀ v : Fin n → ZFSet.{u}, Core.truth Vmem ψ v) := by
  obtain ⟨tests,C,N,_,lw,_,h⟩ := truth.{u}
  obtain ⟨code,T,k,sub,sup⟩ := h c φ
  refine ⟨C,N,code,T,lw,k,sub,?_⟩
  intro S ts n ψ test
  apply tests.2.2 S ψ
  intro M g
  let _ := g.1
  apply test M g
  intro P R o D F sys v hv p hp
  have pos := (ExternalGround.groundPoset M g.2.1 P R o).mp sys.pos
  have a := sup M g.2.1 (fun σ ht => g.2.2.2.1 σ (ts ht)) P R o.val pos
  exact (k (B M) P R D F p v).trans ((a.2 D F v hv).2.2 g.2.2.1 p hp)

end JointFoundations.FND02.SymmetricTruth

