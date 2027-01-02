import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.NoDescentRank
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02
namespace PC2D1.FND06.NoDescentRank
open Iteration PadCompression BranchTables Core FiniteClosure Cardinal
universe u
noncomputable section
variable {t : OmegaTree.{u}} {i j k : ℕ}

theorem along (p : Branch t) {n f} (r : Route t n (p.b j) f) :
    ∃ i, ∃ e : p.b i = n, ∃ h : i ≤ j,
      ∀ x : (t.M (p.b i)).X, f (tr (congrArg t.M e) x) = p.move h x := by
  have one {a b c g l} (u : t.Link a c g) (v : t.Link b c l) :
      ∃ e : b = a, ∀ x, g (tr (congrArg t.M e) x) = l x := by
    cases u
    cases v
    exact ⟨rfl,fun _ => rfl⟩
  let aux (n m : ℕ) (f : (t.M n).X → (t.M m).X) := ∀ e : p.b j = m,
    ∃ i, ∃ d : p.b i = n, ∃ h : i ≤ j, ∀ x, f (tr (congrArg t.M d) x) =
      tr (congrArg t.M e) (p.move h x)
  suffices aux n (p.b j) f from this rfl
  generalize p.b j = m at f r ⊢
  induction r with
  | nil m =>
    intro hj
    subst m
    exact ⟨j,rfl,le_rfl,fun x => by rw [p.move_self]; rfl⟩
  | @cons a b c g l u v ih =>
    intro hj
    subst c
    obtain ⟨i,e,h,w⟩ := ih rfl
    subst b
    cases i with
    | zero => have z := linkLt u; rw [p.root] at z; omega
    | succ i =>
      obtain ⟨d,hd⟩ := one u (p.link i)
      refine ⟨i,d,(Nat.le_succ i).trans h,fun x => ?_⟩
      rw [Function.comp_apply,hd,← p.move_comp (Nat.le_succ i) h,
        p.move_next (le_refl i),p.move_self]
      exact w (p.f i x)

theorem common (n : ℕ → ℕ) (a : ∀ i, Anc t (n i) (n (i+1))) :
    ∃ p : Branch t, ∀ i, ∃ k, p.b k = n i := by
  obtain ⟨f,hf⟩ := reachable t (n 1)
  choose g hg using fun i => (a i).2
  let A : Schedule t := {
    a := fun i => Nat.casesOn i 0 (fun i => n (i+1))
    root := rfl
    inc := strictMono_nat_of_lt_succ (by
      intro i
      cases i with
      | zero => exact Nat.zero_lt_of_lt (a 0).1
      | succ i => exact (a (i+1)).1)
    g := by intro i; cases i with
            | zero => exact f
            | succ i => exact g (i+1)
    path := by intro i; cases i with
               | zero => exact hf
               | succ i => exact hg (i+1) }
  refine ⟨A.branch,fun i => ?_⟩
  cases i with
  | succ i => exact ⟨_,A.pos (i+1)⟩
  | zero =>
    have e : A.branch.b (A.m 1) = n 1 := A.pos 1
    have r := (a 0).2
    generalize n 1 = k at e r
    subst k
    obtain ⟨_,r⟩ := r
    obtain ⟨i,h,_⟩ := along A.branch r
    exact ⟨i,h⟩

theorem founded : foundedExpected.{u} := by
  intro t θ
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨x,h⟩
  obtain ⟨p,hp⟩ := common (fun i => (x i).1) (fun i => (h i).1)
  apply (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := Set.Iio θ))).false
  refine ⟨fun i => (x i).2 ⟨p,hp i⟩,fun i => ?_⟩
  exact ((h i).2 ⟨p,hp (i+1)⟩).choose_spec

theorem numInj : Function.Injective num.{u} :=
  fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h)

theorem branchInj : Function.Injective (Branch.b (t := t)) := by
  rintro ⟨b,r,i,c,f,l⟩ ⟨b',r',i',c',g,h⟩ e
  change b = b' at e
  subst b'
  have both {a b c f g} (u : t.Link a c f) (v : t.Link b c g) :
      ∃ d : a = b, ∀ x, f x = g (tr (congrArg t.M d) x) := by
    cases u; cases v; exact ⟨rfl,fun _ => rfl⟩
  have uniq {a b f g} (u : t.Link a b f) (v : t.Link a b g) : f = g :=
    funext (both u v).choose_spec
  obtain rfl : f = g := funext fun j => uniq (l j) (h j)
  rfl

theorem realInj : Function.Injective (real (t := t)) := by
  intro p q e
  apply branchInj
  funext i
  have h : ZFSet.pair (num i) (num (p.b i)) ∈ real q := e ▸ ZFSet.mem_range.mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp h
  obtain ⟨u,v⟩ := ZFSet.pair_inj.mp hj
  obtain rfl := numInj u
  exact numInj v.symm

theorem branchSize (t : OmegaTree.{u}) : #(Branch t) ≤ 𝔠 := by
  have h := lift_mk_le'.mpr ⟨⟨_,branchInj (t := t)⟩⟩
  simpa [mk_arrow,aleph0_power_aleph0] using h

variable {S T : Stage.{u}}
structure Model (S : Stage.{u}) (c : S.X → ZFSet.{u}) : Prop where
  Z : modelsZF S.r
  good : Good S
  cont : ThroughContinuum S
  im : Mostowski.Images S.r c
  inj : Function.Injective c

open PreExtender
variable {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}} {J : S.X → T.X}
open private evalCollapse from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

theorem Model.mem (H : Model S c) {x y} : c x ∈ c y ↔ S.r x y := memCollapse H.im H.inj
theorem Model.pair (H : Model S c) {x y z} :
    kuratowski S.r x y z ↔ c z = ZFSet.pair (c x) (c y) := pairCollapse H.im H.inj
theorem Model.ev (H : Model S c) {x y z} :
    graphValue S.r x y z ↔ ZFSet.pair (c y) (c z) ∈ c x := evalCollapse H.im H.inj

theorem Model.list (H : Model S c) {I : Type u} (sz : #I ≤ 𝔠) (f : I → S.X) :
    ∃ a g, c a = (#I).ord.toZFSet ∧ graphOn S.r g a ∧
      ∃ e : Below S.r a ≃ I, ∀ i, graphValue S.r g i.val (f (e i)) := by
  obtain ⟨a,ha,L⟩ := H.cont c H.im _ (ord_le_ord.mpr sz)
  let l : Below S.r a → (c a : ZFSet) := fun i => ⟨c i.val,H.mem.mpr i.property⟩
  have bij : Function.Bijective l := by
    refine ⟨fun _ _ e => Subtype.ext (H.inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,rfl⟩ := (H.im _ _).mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  have eqn := lift_mk_eq.{u,u+1,0}.mpr ⟨Equiv.ofBijective l bij⟩
  rw [ZFSet.cardinalMk_coe_sort,ha,Ordinal.card_toZFSet,card_ord,lift_lift] at eqn
  obtain ⟨e⟩ := Cardinal.eq.mp (lift_inj.mp eqn)
  obtain ⟨g,hg,q⟩ := L (f ∘ e)
  exact ⟨a,g,ha,hg,e,q⟩

open FirstOrder.Language
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
theorem mapGraph (el : SetTheory.elementary S.r T.r J) {g a} (h : graphOn S.r g a) :
    graphOn T.r (J g) (J a) :=
  (graphFormulas T.r (J ∘ ![g,a]) 0 1 0).2.2.1.mp
    ((el (Core.functionGraph (0 : Fin 2) 1) ![g,a]).mp ((graphFormulas S.r ![g,a] 0 1 0).2.2.1.mpr h))

theorem mapEval (el : SetTheory.elementary S.r T.r J) {g a y} (h : graphValue S.r g a y) :
    graphValue T.r (J g) (J a) (J y) :=
  (graphFormulas T.r (J ∘ ![g,a,y]) 0 1 2).2.1.mp
    ((el (Core.eval (0 : Fin 3) 1 2) ![g,a,y]).mp ((graphFormulas S.r ![g,a,y] 0 1 2).2.1.mpr h))

theorem mapPair (el : SetTheory.elementary S.r T.r J) {x y z} (h : kuratowski S.r x y z) :
    kuratowski T.r (J x) (J y) (J z) :=
  (graphFormulas T.r (J ∘ ![x,y,z]) 0 1 2).1.mp
    ((el (Core.pair (0 : Fin 3) 1 2) ![x,y,z]).mp ((graphFormulas S.r ![x,y,z] 0 1 2).1.mpr h))

def Fixed (c : S.X → ZFSet.{u}) (d : T.X → ZFSet.{u}) (J : S.X → T.X) :=
  ∀ x (α : Ordinal.{u}), α ≤ (𝔠 : Cardinal.{u}).ord → c x = α.toZFSet → d (J x) = c x

theorem Model.small (H : Model S c) {I : Type u} (sz : #I ≤ 𝔠) (f : I → S.X) :
    ∃ b, (∀ z, z ∈ c b ↔ ∃ i, c (f i) = z) ∧
      ∀ {T : Stage.{u}} {d : T.X → ZFSet.{u}} {J : S.X → T.X}, Model T d →
        SetTheory.elementary S.r T.r J → Fixed (S := S) (T := T) c d J →
        ∀ z, z ∈ d (J b) ↔ ∃ i, d (J (f i)) = z := by
  obtain ⟨a,g,ha,hg,e,he⟩ := H.list sz f
  obtain ⟨b,hb⟩ := (existsRange S.r H.Z g).exists
  have aux {U : Stage.{u}} {p : U.X → ZFSet.{u}} {j : S.X → U.X}
      (K : Model U p) (el : SetTheory.elementary S.r U.r j)
      (fix : Fixed (S := S) (T := U) c p j) (z) :
      z ∈ p (j b) ↔ ∃ i, p (j (f i)) = z := by
    let q : TupleForm 2 := Core.univ ((Core.mem none (some 0)).iff
      (Core.exist (Core.eval (some (some 1)) none (some none))))
    have h := el q ![b,g]
    simp only [q,Core.satisfies,univClause,Formula.realize_iff,memReal,
      existClause,realEval,Option.elim,Function.comp_apply] at h
    have r : isRange U.r (j g) (j b) := h.mp hb
    have G := mapGraph el hg
    rw [K.im]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx⟩ := (r _).mp hy
      have u := (G.1.1 x).mpr ⟨y,hx⟩
      have v := K.mem.mpr u
      rw [fix a _ (ord_le_ord.mpr sz) ha] at v
      obtain ⟨i,hi,ei⟩ := (H.im _ _).mp v
      obtain ⟨β,lt,eb⟩ := Ordinal.mem_toZFSet_iff.mp (ha ▸ H.mem.mpr hi : c i ∈ (#I).ord.toZFSet)
      have ex := K.inj ((fix i β (lt.le.trans (ord_le_ord.mpr sz)) eb.symm).trans ei)
      subst x
      exact ⟨e ⟨i,hi⟩,congrArg p ((G.1.2 _ u).unique (mapEval el (he ⟨i,hi⟩)) hx)⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨l,rfl⟩ := e.surjective i
      exact ⟨_,(r _).mpr ⟨_,mapEval el (he l)⟩,rfl⟩
  exact ⟨b,aux (j := id) H (fun _ _ => Iff.rfl) (fun _ _ _ _ => rfl),
    fun K el fix => aux K el fix⟩

def Stable (S : Stage.{u}) (c : S.X → ZFSet.{u}) (z : ZFSet.{u}) :=
  (∃ x, c x = z) ∧ ∀ {T : Stage.{u}} {d : T.X → ZFSet.{u}} {J : S.X → T.X}, Model T d →
    SetTheory.elementary S.r T.r J → Fixed (S := S) (T := T) c d J →
    ∀ x, c x = z → d (J x) = z

namespace Model
variable (H : Model S c)
include H

theorem stablePair {x y} (hx : Stable S c x) (hy : Stable S c y) :
    Stable S c (ZFSet.pair x y) := by
  obtain ⟨a,rfl⟩ := hx.1
  obtain ⟨b,rfl⟩ := hy.1
  obtain ⟨p,hp⟩ := (pairExists S.r H.Z a b).exists
  refine ⟨⟨p,H.pair.mp hp⟩,?_⟩
  intro T d J K el fix z hz
  rw [K.pair.mp (mapPair el (H.pair.mpr hz)),hx.2 K el fix a rfl,hy.2 K el fix b rfl]

theorem stableRange {I : Type u} (sz : #I ≤ 𝔠) (f : I → ZFSet.{u})
    (hf : ∀ i, Stable S c (f i)) : Stable S c (ZFSet.range f) := by
  choose g hg using fun i => (hf i).1
  obtain ⟨b,hb,mb⟩ := H.small sz g
  have e : c b = ZFSet.range f := by ext z; simp only [hb,ZFSet.mem_range,hg]
  refine ⟨⟨b,e⟩,?_⟩
  intro T d J K el fix x hx
  obtain rfl := H.inj (hx.trans e.symm)
  ext z
  rw [mb K el fix,ZFSet.mem_range]
  exact exists_congr fun i => by rw [(hf i).2 K el fix _ (hg i)]

theorem stableCountable {I : Type} [Countable I] (f : I → ZFSet.{u})
    (hf : ∀ i, Stable S c (f i)) : Stable S c (ZFSet.range f) := by
  have e : ZFSet.range f = ZFSet.range (fun i : ULift.{u} I => f i.down) := by
    ext z
    simp only [ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩,fun ⟨i,h⟩ => ⟨i.down,h⟩⟩
  rw [e]
  exact H.stableRange (mk_le_aleph0.trans aleph0_le_continuum) _ fun i => hf _

theorem stableNum (n : ℕ) : Stable S c (num n) := by
  have h : (n : Ordinal.{u}) ≤ (𝔠 : Cardinal.{u}).ord := by
    apply (Ordinal.natCast_lt_omega0 n).le.trans
    rw [← ord_aleph0,ord_le_ord]
    exact aleph0_le_continuum
  obtain ⟨a,ha,_⟩ := H.cont c H.im _ h
  exact ⟨⟨_,ha⟩,fun _ _ fix x e => (fix x _ h e).trans e⟩

theorem stableReal (p : Branch t) : Stable S c (real p) :=
  H.stableCountable _ fun i => H.stablePair (H.stableNum _) (H.stableNum _)

theorem stableDom (t : OmegaTree.{u}) (n : ℕ) : Stable S c (domain t n) :=
  H.stableRange (I := Through t n) ((mk_subtype_le _).trans (branchSize t)) _
    fun p => H.stableReal p.val
end Model

def treeCode (t : OmegaTree.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : {i : ℕ × ℕ // Anc t i.1 i.2} => ZFSet.pair (num i.val.1) (num i.val.2)
def domCode (t : OmegaTree.{u}) : ZFSet.{u} :=
  ZFSet.range fun i => ZFSet.pair (num i) (domain t i)

theorem Model.stableTree (H : Model S c) (t : OmegaTree.{u}) : Stable S c (treeCode t) :=
  H.stableCountable _ fun _ => H.stablePair (H.stableNum _) (H.stableNum _)
theorem Model.stableD (H : Model S c) (t : OmegaTree.{u}) : Stable S c (domCode t) :=
  H.stableCountable _ fun _ => H.stablePair (H.stableNum _) (H.stableDom t _)

structure Codes (t : OmegaTree.{u}) (S : Stage.{u}) (c : S.X → ZFSet.{u}) (R D : S.X)
    : Prop extends Model S c where
  tree : c R = treeCode t
  dom : c D = domCode t

variable {R D : S.X}
theorem Codes.treeVal (H : Codes t S c R D) (i j) : graphValue S.r R i j ↔
    ∃ m k, Anc t m k ∧ c i = num m ∧ c j = num k := by
  rw [H.ev,H.tree,treeCode,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨m,k⟩,a⟩,h⟩
    exact ⟨m,k,a,ZFSet.pair_inj.mp h.symm⟩
  · rintro ⟨m,k,a,h,l⟩
    exact ⟨⟨(m,k),a⟩,ZFSet.pair_inj.mpr ⟨h.symm,l.symm⟩⟩

theorem Codes.domVal (H : Codes t S c R D) (i d) : graphValue S.r D i d ↔
    ∃ k, c i = num k ∧ c d = domain t k := by
  rw [H.ev,H.dom,domCode,ZFSet.mem_range]
  exact exists_congr fun _ => eq_comm.trans ZFSet.pair_inj

theorem Codes.wf (H : Codes t S c R D) : WellFounded (Edge S R D) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨x,h⟩
  change ∀ i, Edge S R D (x (i+1)) (x i) at h
  unfold Edge at h
  choose n f m g d e px py r dn dm F G dec using h
  have same (i) := ChangeBase.pairUnique (px i) (py (i+1))
  choose a b anc ha hb using fun i => (H.treeVal _ _).mp (r i)
  have eqn (i) : b i = a (i+1) :=
    numInj ((hb i).symm.trans ((congrArg c (same i).1).trans (ha (i+1))))
  obtain ⟨p,hp⟩ := common a fun i => eqn i ▸ anc i
  obtain ⟨v,hv⟩ := (H.stableReal p).1
  have mem (i) : S.r v (d i) := by
    obtain ⟨k,hk,l⟩ := (H.domVal _ _).mp (dn i)
    obtain rfl := numInj (hk.symm.trans (hb i))
    rw [← H.mem,hv,l,eqn]
    exact ZFSet.mem_range.mpr ⟨⟨p,hp _⟩,rfl⟩
  choose y z fy gz lt using fun i => dec i v (mem i)
  apply (wellFounded_iff_isEmpty_descending_chain.mp H.good.1).false
  refine ⟨z,fun i => ?_⟩
  have q := gz (i+1)
  rw [← (same i).2] at q
  rw [(F i).1.2 v (mem i) |>.unique q (fy i)]
  exact lt i

open private unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
theorem boundPred (Z : modelsZF S.r) (R D x : S.X) :
    ∃ A, ∀ y, Edge S R D y x → S.r y A := by
  by_cases ex : ∃ m g, kuratowski S.r m g x
  · obtain ⟨m,g,hg⟩ := ex
    obtain ⟨w,hw⟩ := (existsDomain S.r Z D).exists
    obtain ⟨ds,hds⟩ := (existsRange S.r Z D).exists
    obtain ⟨B,hB⟩ := unionSet Z ds
    obtain ⟨vs,hvs⟩ := (existsRange S.r Z g).exists
    obtain ⟨C,hC⟩ := unionSet Z vs
    obtain ⟨P,hP⟩ := (existsProduct S.r Z B C).exists
    obtain ⟨U,hU⟩ := power Z P
    obtain ⟨A,hA⟩ := (existsProduct S.r Z w U).exists
    refine ⟨A,?_⟩
    rintro y ⟨n,f,l,k,d,e,py,px,_,dn,_,F,_,dec⟩
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique px hg
    refine (hA _).mpr ⟨n,(hw _).mpr ⟨_,dn⟩,f,(hU _).mpr ?_,py⟩
    intro z hz
    obtain ⟨b,hb,a,p⟩ := F.2 z hz
    obtain ⟨u,v,fu,gv,lt⟩ := dec b hb
    obtain rfl := (F.1.2 b hb).unique fu (show graphValue S.r f b a from ⟨z,hz,p⟩)
    exact (hP _).mpr ⟨b,(hB _).mpr ⟨d,(hds _).mpr ⟨_,dn⟩,hb⟩,
      u,(hC _).mpr ⟨v,(hvs _).mpr ⟨_,gv⟩,lt⟩,p⟩
  · exact ⟨x,fun _ ⟨_,_,m,g,_,_,_,h,_⟩ => (ex ⟨m,g,h⟩).elim⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "s3" x:max => some (some (some x))
local notation "s6" x:max => some (some (some (some (some (some x)))))
def lowerF {α : Type} (f g d : α) : Form α :=
  Core.univ ((Core.mem v0 (some d)).imp (Core.exist (Core.exist
    (Core.eval (s3 f) v2 v1 ⊓ (Core.eval (s3 g) v2 v0 ⊓ Core.mem v1 v0)))))

def edgeF {α : Type} (R D x y : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (Core.pair v5 v4 (s6 x) ⊓ (Core.pair v3 v2 (s6 y) ⊓
    (Core.eval (s6 R) v3 v5 ⊓ (Core.eval (s6 D) v5 v1 ⊓ (Core.eval (s6 D) v3 v0 ⊓
    (Core.functionGraph v4 v1 ⊓ (Core.functionGraph v2 v0 ⊓ lowerF v4 v2 v1))))))))))))

theorem pairReal' {α : Type} (S : Stage.{u}) (x y z : α) (s : α → S.X) :
    @Formula.Realize L S.X (Core.interpret S.r) α (Core.pair x y z) s ↔
      kuratowski S.r (s x) (s y) (s z) := (graphFormulas S.r s x y z).1

theorem edgeReal {α : Type} (S : Stage.{u}) (R D x y : α) (s : α → S.X) :
    Core.satisfies S.r (edgeF R D x y) s ↔ Edge S (s R) (s D) (s x) (s y) := by
  simp only [Core.satisfies,edgeF,lowerF,Edge,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,pairReal',realGraph,realEval,memReal,Option.elim]

open Core.ClassRec Core.Recursion
open private rankStepFormula rankStepReal stepTotal stepOrdinal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Rank

def allNodes : Dom 2 := ⊤
def comparison : Rel 2 := edgeF (some (some 0)) (some (some 1)) v1 v0
def rule : Rule 2 :=
  Formula.relabel (Option.map (Option.map (Option.map (Fin.elim0 : Fin 0 → Fin 2)))) rankStepFormula

theorem ruleReal (v : Fin 2 → S.X) (x g y : S.X) :
    ruleValue S.r rule v x g y ↔ ruleValue S.r rankStepFormula Fin.elim0 x g y := by
  let _ := Core.interpret S.r
  unfold ruleValue rule Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|(_|i))
  · rfl
  · rfl
  · rfl
  · exact Fin.elim0 i

theorem every (v : Fin 2 → S.X) (x : S.X) : point S.r allNodes v x := by
  simp [point,allNodes,Core.satisfies]

theorem edgeIff (R D x y : S.X) :
    edge S.r allNodes comparison ![R,D] x y ↔ Edge S R D x y := by
  rw [edge,and_iff_right (every _ _)]
  exact edgeReal S _ _ _ _ (fun i : Option (Option (Fin 2)) => i.elim y fun j => j.elim x ![R,D])

theorem classRanks (H : Codes t S c R D) {q : Rel 2}
    (sol : solves S.r allNodes comparison ![R,D] rule (instanceRel S.r q ![R,D])) :
    ∃ r, Ranks S R D r ∧ ∀ x y, instanceRel S.r q ![R,D] x y ↔ r x = y := by
  have uniq (x) := (sol.2 x (every _ _)).1
  choose r hr using fun x => (uniq x).exists
  have eq (x y) : instanceRel S.r q ![R,D] x y ↔ r x = y :=
    ⟨fun h => (uniq x).unique (hr x) h,by rintro rfl; exact hr x⟩
  have hist (x) : ∃ g, Core.Rank.step S.r g (r x) ∧
      ∀ i z, graphValue S.r g i z ↔ Edge S R D i x ∧ r i = z := by
    obtain ⟨_,b,hb,g,hg,ag,y,hy,rl⟩ := sol.2 x (every _ _)
    obtain rfl := (eq _ _).mp hy
    refine ⟨g,(rankStepReal _ _ _).mp ((ruleReal _ _ _ _).mp rl),fun i z => ?_⟩
    have dom := (hb i).trans (edgeIff _ _ _ _)
    constructor
    · intro h
      have hi := (hg.1.1 i).mpr ⟨z,h⟩
      exact ⟨dom.mp hi,(eq _ _).mp ((ag i hi z).mp h)⟩
    · rintro ⟨hi,rfl⟩
      exact (ag i (dom.mpr hi) _).mpr (hr i)
  have ord (i) := stepOrdinal H.Z (hist i).choose_spec.1
  refine ⟨r,fun x => ⟨ord x,fun z => ?_⟩,eq⟩
  obtain ⟨g,s,hg⟩ := hist x
  rw [s]
  constructor
  · rintro ⟨_,i,y,h,e⟩
    obtain ⟨hi,rfl⟩ := (hg _ _).mp h
    exact ⟨i,hi,e⟩
  · rintro ⟨i,hi,e⟩
    refine ⟨fun l y h => ?_,i,_,(hg _ _).mpr ⟨hi,rfl⟩,e⟩
    rw [← ((hg l y).mp h).2]
    exact ord l

theorem uniform :
    ∃ q : Rel 2, ∀ {t : OmegaTree.{u}} {S : Stage.{u}} {c : S.X → ZFSet.{u}} {R D : S.X},
      Codes t S c R D → ∃ r, Ranks S R D r ∧ ∀ x y, instanceRel S.r q ![R,D] x y ↔ r x = y := by
  obtain ⟨q,hq⟩ := classRecursion.{u} allNodes comparison rule
  refine ⟨q,?_⟩
  intro t S c R D H
  apply classRanks H
  have sl : setLikeRel S.r allNodes comparison ![R,D] := by
    intro x _
    obtain ⟨A,hA⟩ := boundPred H.Z R D x
    let p : Form (Option (Fin 3)) := edgeF (some 0) (some 1) none (some 2)
    obtain ⟨b,hb⟩ := (exactSubset S.r H.Z p ![R,D,x] A).exists
    refine ⟨b,fun y => ?_⟩
    rw [hb,edgeIff]
    have h := edgeReal S (some (0 : Fin 3)) (some 1) none (some 2)
      (fun i => i.elim y ![R,D,x])
    exact (and_congr_right fun _ => h).trans (and_iff_right_of_imp (hA y))
  have wf : wellFoundedSets S.r allNodes comparison ![R,D] := by
    rintro a _ ⟨x,hx⟩
    obtain ⟨y,hy,m⟩ := H.wf.has_min {z | S.r z a} ⟨x,hx⟩
    exact ⟨_,hy,fun z hz h => m z hz ((edgeIff _ _ _ _).mp h)⟩
  have tot : classTotal S.r allNodes comparison ![R,D] rule := by
    intro x _ b _ g _
    obtain ⟨y,h,uniq⟩ := stepTotal (v := Fin.elim0) H.Z x g
    exact ⟨y,(ruleReal _ _ _ _).mpr h,fun z hz => uniq z ((ruleReal _ _ _ _).mp hz)⟩
  exact (hq S.r H.Z ![R,D] sl wf tot).1

theorem transport (el : SetTheory.elementary S.r T.r J) (q : Rel 2) (R D x y : S.X)
    (h : instanceRel S.r q ![R,D] x y) :
    instanceRel T.r q ![J R,J D] (J x) (J y) := by
  let v := fun i : Option (Option (Fin 2)) => i.elim y fun j => j.elim x ![R,D]
  have e : J ∘ v = fun i : Option (Option (Fin 2)) =>
      i.elim (J y) fun j => j.elim (J x) ![J R,J D] := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  have m := (ChangeBase.elementaryFinite el q v).mp h
  rw [e] at m
  exact m

theorem stepFixed {P : Stage.{u}} {p : P.X → ZFSet.{u}} {n k}
    (a : Step n k S P T) (H : Model S c) (K : Model P p) (L : Model T d) :
    Fixed (S := P) (T := T) p d a.map := by
  cases a with
  | pad M =>
    intro x _ _ _
    exact Mostowski.restriction _ _ K.good.1 id (fun _ _ => by simp) p d K.im L.im x
  | use _ A =>
    intro x α le e
    have oa : PreExtender.IsOrdinal _ A.B.κ := A.B.small.ord
    rw [A.supply] at oa
    have lt := le.trans_lt (criticalBound A H.good K.good H.im H.inj K.cont)
    have m : α.toZFSet ∈ c A.B.κ :=
      (ordinalCollapse oa H.im).toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
    obtain ⟨z,hz,ez⟩ := (H.im _ _).mp m
    let i : A.B.K := ⟨z,by rw [A.supply]; exact hz⟩
    have h := (groundCollapse A H.good H.im K.im).2 i
    have ex := K.inj (e.trans (h.trans ez).symm)
    obtain ⟨seed,hseed,map,_⟩ := activeGenerators A
    change d (A.map x) = p x
    rw [ex,map]
    exact (seedCollapse A seed hseed H.good.1 H.im L.im (A.B.lift i)).trans h.symm

theorem routeMaps {C : Collapse t} (H : ∀ n, Model (t.M n) (C n))
    {m n j} (r : Route t m n j) :
    SetTheory.elementary (t.M m).r (t.M n).r j ∧
      Fixed (S := t.M m) (T := t.M n) (C m) (C n) j := by
  induction r with
  | nil => exact ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩
  | @cons a b l f g u _ ih =>
    have el : SetTheory.elementary (t.M a).r (t.M b).r f := u.elem
    have fix : Fixed (S := t.M a) (T := t.M b) (C a) (C b) f := by
      cases u with
      | step n h => exact stepFixed (t.step n h) (H _) (H _) (H _)
    refine ⟨fun q s => (el q s).trans (ih.1 q (f ∘ s)),fun x α le e => ?_⟩
    have hx := fix x α le e
    exact (ih.2 (f x) α le (hx.trans e)).trans hx

def Entry (C : Collapse t) (a : ∀ p : Branch t, Row p) (n : ℕ) (f : (t.M n).X) :=
  ∀ z, z ∈ C n f ↔ ∃ (p : Branch t) (i : ℕ), p.b i = n ∧
    z = ZFSet.pair (real p) (C (p.b i) (a p i))

variable {C : Collapse t} {a : ∀ p : Branch t, Row p}

theorem entryExists (H : ∀ n, Model (t.M n) (C n)) (a : ∀ p : Branch t, Row p) (n : ℕ) :
    ∃ f, Entry C a n f := by
  have inside (p : Through t n) : ∃ x, C n x = ZFSet.pair (real p.val)
      (C (p.val.b p.property.choose) (a p.val p.property.choose)) := by
    obtain ⟨b,hb⟩ := ((H n).stableReal p.val).1
    have y : ∃ u, C n u = C (p.val.b p.property.choose) (a p.val p.property.choose) := by
      exact (show ∀ (k : ℕ), k = n → ∀ z, ∃ u, C n u = C k z by
        rintro k rfl z; exact ⟨z,rfl⟩) _ p.property.choose_spec _
    obtain ⟨u,hu⟩ := y
    obtain ⟨z,hz⟩ := (pairExists _ (H n).Z b u).exists
    exact ⟨z,by rw [(H n).pair.mp hz,hb,hu]⟩
  choose g hg using inside
  obtain ⟨f,hf,_⟩ := (H n).small ((mk_subtype_le _).trans (branchSize t)) g
  refine ⟨f,fun z => ?_⟩
  rw [hf]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,_,p.property.choose_spec,hg p⟩
  · rintro ⟨p,i,hi,rfl⟩
    let q : Through t n := ⟨p,i,hi⟩
    have e : q.property.choose = i := p.inc.injective (q.property.choose_spec.trans hi.symm)
    exact ⟨q,by rw [hg,e]⟩

theorem entryGraph {n : ℕ} (H : Model (t.M n) (C n)) {f d : (t.M n).X}
    (hf : Entry C a n f) (hd : C n d = domain t n) : graphOn (t.M n).r f d := by
  have part (z) (hz : (t.M n).r z f) :
      ∃ b, (t.M n).r b d ∧ ∃ y, kuratowski (t.M n).r b y z := by
    obtain ⟨p,i,e,h⟩ := (hf _).mp (H.mem.mpr hz)
    subst n
    obtain ⟨b,hb⟩ := (H.stableReal p).1
    refine ⟨b,H.mem.mp ?_,a p i,H.pair.mpr (by rw [h,hb])⟩
    rw [hb,hd]
    exact ZFSet.mem_range.mpr ⟨⟨p,i,rfl⟩,rfl⟩
  have total (b) (hb : (t.M n).r b d) : ∃! y, graphValue (t.M n).r f b y := by
    rw [← H.mem,hd,domain,ZFSet.mem_range] at hb
    obtain ⟨⟨p,i,e⟩,u⟩ := hb
    change real p = C n b at u
    subst n
    refine ⟨a p i,H.ev.mpr ((hf _).mpr ⟨p,i,rfl,by rw [u]⟩),fun y hy => ?_⟩
    obtain ⟨q,l,h,w⟩ := (hf _).mp (H.ev.mp hy)
    obtain ⟨e,v⟩ := ZFSet.pair_inj.mp w
    obtain rfl := realInj (u.trans e)
    obtain rfl := p.inc.injective h
    exact H.inj v
  refine ⟨⟨fun b => ⟨fun hb => (total b hb).exists,?_⟩,total⟩,part⟩
  rintro ⟨y,z,hz,h⟩
  obtain ⟨b',hb,_,k⟩ := part z hz
  exact (ChangeBase.pairUnique h k).1.symm ▸ hb

theorem lowerEntry (H : ∀ n, Model (t.M n) (C n)) (dec : ∀ p, Decreasing p (a p))
    {m n j} (route : Route t m n j) (lt : m < n)
    {f : (t.M n).X} {g : (t.M m).X} (hf : Entry C a n f) (hg : Entry C a m g)
    {b : (t.M n).X} (hb : C n b ∈ domain t n) :
    ∃ u v, graphValue (t.M n).r f b u ∧ graphValue (t.M n).r (j g) b v ∧ (t.M n).r u v := by
  obtain ⟨⟨p,k,ek⟩,e⟩ := ZFSet.mem_range.mp hb
  change real p = C n b at e
  subst n
  obtain ⟨i,ei,h,move⟩ := along p route
  subst m
  have ik := p.inc.lt_iff_lt.mp lt
  obtain ⟨l,hl⟩ := ((H (p.b i)).stableReal p).1
  obtain ⟨el,fix⟩ := routeMaps H route
  have eb : j l = b := (H _).inj ((((H _).stableReal p).2 (H _) el fix _ hl).trans e)
  have gl : graphValue (t.M (p.b i)).r g l (a p i) :=
    (H _).ev.mpr ((hg _).mpr ⟨p,i,rfl,by rw [hl]⟩)
  refine ⟨a p k,j (a p i),(H _).ev.mpr ((hf _).mpr ⟨p,k,rfl,by rw [e]⟩),
    eb ▸ mapEval el gl,?_⟩
  have w : j (a p i) = p.move h (a p i) := move _
  rw [w]
  exact (dec p).2 _ _ ik

theorem compareEntries (H : ∀ n, Model (t.M n) (C n)) (dec : ∀ p, Decreasing p (a p))
    {m n j} (route : Route t m n j) (lt : m < n)
    {f x R D : (t.M n).X} {g y : (t.M m).X} (K : Codes t (t.M n) (C n) R D)
    (hf : Entry C a n f) (hg : Entry C a m g)
    (hx : C n x = ZFSet.pair (num n) (C n f)) (hy : C m y = ZFSet.pair (num m) (C m g)) :
    Edge (t.M n) R D x (j y) := by
  obtain ⟨el,fix⟩ := routeMaps H route
  obtain ⟨i,hi⟩ := (K.stableNum n).1
  obtain ⟨k,hk⟩ := ((H m).stableNum m).1
  obtain ⟨d,hd⟩ := (K.stableDom t n).1
  obtain ⟨e,he⟩ := ((H m).stableDom t m).1
  have jk := ((H m).stableNum m).2 (H n) el fix k hk
  have je := ((H m).stableDom t m).2 (H n) el fix e he
  refine ⟨i,f,j k,j g,d,j e,K.pair.mpr (by rw [hx,hi]),
    mapPair el ((H m).pair.mpr (by rw [hy,hk])),
    (K.treeVal _ _).mpr ⟨m,n,⟨lt,j,route⟩,jk,hi⟩,
    (K.domVal _ _).mpr ⟨n,hi,hd⟩,(K.domVal _ _).mpr ⟨m,jk,je⟩,
    entryGraph (H n) hf hd,mapGraph el (entryGraph (H m) hg he),fun b hb => ?_⟩
  apply lowerEntry H dec route lt hf hg
  rw [← hd]
  exact K.mem.mpr hb

theorem descent : expected.{u} := by
  intro t nice marked Z wf small C θ a hc ha
  have H (n) : Model (t.M n) (C n) := by
    obtain ⟨z,g,l⟩ := D01_09b1.stages t nice marked Z wf small n (fun _ _ => trivial)
    exact ⟨fun σ h => z σ (.inr h),g,l,(hc n).1,(hc n).2⟩
  choose R hR using fun n => ((H n).stableTree t).1
  choose D hD using fun n => ((H n).stableD t).1
  have K (n) : Codes t (t.M n) (C n) (R n) (D n) := ⟨H n,hR n,hD n⟩
  choose F hF using entryExists H a
  have ex (n) : ∃ x, C n x = ZFSet.pair (num n) (C n (F n)) := by
    obtain ⟨i,hi⟩ := ((H n).stableNum n).1
    obtain ⟨x,hx⟩ := (pairExists _ (H n).Z i (F n)).exists
    exact ⟨x,by rw [(H n).pair.mp hx,hi]⟩
  choose X hX using ex
  obtain ⟨q,hq⟩ := uniform.{u}
  choose r hr read using fun n => hq (K n)
  have maps (m n j) (route : Route t m n j) :
      j (R m) = R n ∧ j (D m) = D n ∧ ∀ x, j (r m x) = r n (j x) := by
    obtain ⟨el,fix⟩ := routeMaps H route
    have u := (H n).inj ((((H m).stableTree t).2 (H n) el fix _ (hR m)).trans (hR n).symm)
    have v := (H n).inj ((((H m).stableD t).2 (H n) el fix _ (hD m)).trans (hD n).symm)
    refine ⟨u,v,fun x => ?_⟩
    have w := transport el q _ _ _ _ ((read m x _).mpr rfl)
    rw [u,v] at w
    exact ((read n _ _).mp w).symm
  refine ⟨R,D,F,X,r,fun n => ⟨(K n).treeVal,(K n).domVal,hF n,hX n,hr n⟩,
    maps,fun n => (hr n _).1,fun m n j route lt => ?_⟩
  rw [(maps m n j route).2.2]
  exact ((hr n _).2 _).mpr ⟨X n,compareEntries H (fun p => (ha p).1) route lt (K n)
    (hF n) (hF m) (hX n) (hX m),.inr rfl⟩

end
end PC2D1.FND06.NoDescentRank
