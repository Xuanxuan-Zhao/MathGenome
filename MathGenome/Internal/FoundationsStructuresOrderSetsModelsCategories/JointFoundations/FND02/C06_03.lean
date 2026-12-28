import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing FormulaTruth BasicProof NameProof ExtensionProof TruthProof
open Specs.JointFoundations.FND02
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private graphDown pairUp useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Enumeration.fromChoice Enumeration.enumerate Enumeration.eligible from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
namespace Preservation
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
variable {N D : Names.Codes}

theorem changeVal (a : laws (M := ZFSet.{u}) Vmem N) (b : laws (M := ZFSet.{u}) Vmem D)
    (G y : ZFSet.{u}) : ∀ x, val Vmem N G x y → val Vmem D G x y := by
  induction y using ZFSet.inductionOn with
  | _ y ih =>
    intro x h
    obtain ⟨z,k,_⟩ := (b.2.2.2.2.1 G).1 x
    suffices y = z by rwa [this]
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨s,p,v⟩ := ((a.2.2.2.2.1 G).2 x y h t).mp ht
      exact ((b.2.2.2.2.1 G).2 x z k t).mpr ⟨s,p,ih t ht s v⟩
    intro ht
    obtain ⟨s,p,v⟩ := ((b.2.2.2.2.1 G).2 x z k t).mp ht
    obtain ⟨u,l,_⟩ := (a.2.2.2.2.1 G).1 s
    have hu := ((a.2.2.2.2.1 G).2 x y h u).mpr ⟨s,p,l⟩
    exact ((b.2.2.2.2.1 G).1 s).unique (ih u hu s l) v ▸ hu

def Ext (N : Names.Codes) (M P G W : ZFSet.{u}) :=
  ∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P x ∧ val Vmem N G x y

theorem changeExt (a : laws (M := ZFSet.{u}) Vmem N) (b : laws (M := ZFSet.{u}) Vmem D)
    {M P G W : ZFSet.{u}} (h : Ext N M P G W) : Ext D M P G W := by
  intro y
  exact (h y).trans (exists_congr fun x => and_congr_right'
    (and_congr ((a.1 P x).trans (b.1 P x).symm)
      ⟨changeVal a b G y x,changeVal b a G y x⟩))

def overExt (N : Names.Codes) (Q : Property.{u}) : Property.{u} :=
  fun M _ => ∀ (P R : ↥M) (o G : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G → ∀ (W : ZFSet.{u}) [Nonempty ↥W],
      Ext N M P.val G W → Q W

def ax (σ : L.Sentence) : Property.{u} :=
  fun M _ => Core.satisfies (B M) σ default

theorem single (a : laws (M := ZFSet.{u}) Vmem N) (σ : L.Sentence) (hσ : σ ∈ Core.ZF) :
    Supported.{u} (overExt N (ax σ)) := by
  have basic {n} (φ : Form (Option (Fin n))) (s : L.Sentence)
      (hs : s ∈ ({extensionalityAx, emptySetAx, foundationAx, infinityAx, pairingAx,
        unionAx, powerSetAx, Core.separation φ} : L.Theory)) :
      Supported.{u} (overExt N (ax s)) := by
    obtain ⟨_,D,b,k⟩ := extensionBasic.{u}
    obtain ⟨_,S,sz,l⟩ := k φ
    refine ⟨S,sz,?_⟩
    intro M _ tr H P R o G pos gen W _ hw
    exact (((l M tr).2 H).2.2 P R o G pos gen W (changeExt a b hw)).2 s hs
  rcases hσ with (h|⟨n,φ,rfl⟩)|⟨n,φ,rfl⟩
  · apply basic memberTest
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
    tauto
  · exact basic φ _ (by simp)
  obtain ⟨D,b,k⟩ := extensionReplacement.{u}
  obtain ⟨S,sz,l⟩ := k φ
  refine ⟨S,sz,?_⟩
  intro M _ tr H P R o G pos gen W _ hw
  exact (((l M tr).2 H).2 P R o G pos gen W (changeExt a b hw)).1

theorem liftSupport (a : laws (M := ZFSet.{u}) Vmem N) {Q : Property.{u}}
    (h : Supported Q) : Supported (overExt N Q) := by
  classical
  have all (T : Finset L.Sentence) (hz : (T : L.Theory) ⊆ Core.ZF) :
      Supported.{u} (overExt N fun W _ => ∀ σ ∈ T, ax σ W) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨∅,by simp,by intro M _ _ _ P R o G _ _ W _ _ σ hs; simp at hs⟩
    | @insert s T _ ih =>
      apply weaken (FormulaTruth.join (single a s (hz (by simp)))
        (ih (fun _ ht => hz (Finset.mem_insert_of_mem ht))))
      intro M _ _ k P R o G pos gen W _ hw σ hs
      rcases Finset.mem_insert.mp hs with rfl|ht
      · exact k.1 P R o G pos gen W hw
      exact k.2 P R o G pos gen W hw σ ht
  obtain ⟨T,hz,k⟩ := h
  obtain ⟨D,S,b,sz,l⟩ := forcingExtension.{u}
  have e : Supported.{u} fun M _ => extensionFacts D M :=
    ⟨S,sz,fun M _ tr => (l M tr).2⟩
  apply weaken (FormulaTruth.join e (all T hz))
  intro M _ _ H P R o G pos gen W _ hw
  obtain ⟨U,hu,tu,_⟩ := H.1 _ _ o G P.property R.property pos gen.1
  obtain rfl : U = W := ZFSet.ext fun y => (hu y).trans (changeExt a b hw y).symm
  exact k U tu (H.2 P R o G pos gen U hw)


def lists : L.Sentence := Core.choiceAx.imp (univ (exist (exist
  (Core.ordinal v1 ⊓ functionGraph v0 v1 ⊓ Core.ball v2 (exist (Core.eval v2 v0 v1))))))

def Lists {A : Type w} [Nonempty A] (E : A → A → Prop) :=
  Core.satisfies E Core.choiceAx default → ∀ a, ∃ t g, isOrdSet E t ∧ graphOn E g t ∧
    ∀ y, E y a → ∃ i, graphValue E g i y

theorem listsReal {A : Type w} [Nonempty A] (E : A → A → Prop) :
    Core.satisfies E lists default ↔ Lists E := by
  let _ := interpret E
  simp only [Core.satisfies,lists,Lists,Formula.realize_imp,univClause,existClause,
    Formula.realize_inf,Hartogs.ro,realGraph,Core.ball,memReal,realEval,Option.elim,and_assoc]

theorem listsSupport : Supported.{u} fun M _ => Lists (B M) := by
  apply weaken (sentence lists ?_)
  · exact fun M _ _ h => (listsReal _).mp h
  intro A _ E H
  apply (listsReal E).mpr
  intro ac a
  obtain ⟨c,sel⟩ := Enumeration.fromChoice H a ac
  obtain ⟨r,hr,_⟩ := existsProduct E H a a
  obtain ⟨t,g,ot,hg,into,_,stop⟩ := Enumeration.enumerate H sel r
  refine ⟨t,g,ot,hg,?_⟩
  intro y hy
  by_contra n
  apply stop y hy
  intro i x v
  obtain ⟨p,k,_⟩ := pairExists E H x y
  exact ⟨into i x v,fun e => n ⟨i,e ▸ v⟩,p,(hr p).mpr ⟨x,into i x v,y,hy,k⟩,k⟩

-- A candidate at index j evaluates to x in the family member y.
def hit {α : Type} (D : Names.Codes) (g G y j x : α) : Form α :=
  Core.mem x y ⊓ exist (Core.eval (some g) (some j) v0 ⊓
    useOne D.valF (some G) v0 (some x))

def selectCode (D : Names.Codes) : Form (Option (Option (Fin 4))) :=
  let p := fun i : Fin 4 => some (some i)
  let q := fun i => some (some (p i))
  Core.mem v1 (p 0) ⊓ exist (Core.eval (some (p 1)) v2 v0 ⊓ exist
    (hit D (q 2) (q 3) v1 v0 v2 ⊓
      Core.ball v0 (exist (hit D (some (some (q 2))) (some (some (q 3))) v3 v1 v0)).not))

variable {W M : ZFSet.{u}} [Nonempty ↥W] [Nonempty ↥M]

def Hit (D : Names.Codes) (g G y j x : ↥W) :=
  (B W) x y ∧ ∃ s, graphValue (B W) g j s ∧ val (B W) D G s x

def Select (D : Names.Codes) (I A g G i x : ↥W) :=
  (B W) i I ∧ ∃ y, graphValue (B W) A i y ∧ ∃ j, Hit D g G y j x ∧
    ∀ k, (B W) k j → ¬ ∃ z, Hit D g G y k z

theorem selectReal (D : Names.Codes) (I A g G i x : ↥W) :
    Core.satisfies (B W) (selectCode D)
      (fun l => l.elim x (fun m => m.elim i ![I,A,g,G])) ↔ Select D I A g G i x := by
  let _ := interpret (B W)
  simp only [Core.satisfies,selectCode,hit,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,memReal,realEval,oneReal,Option.elim]
  rfl

omit [Nonempty ↥W] [Nonempty ↥M] in
theorem compareIndices (tr : transSet Vmem M) (tw : transSet Vmem W)
    {g t : ↥M} {f : ↥W} (e : f.val = g.val) (ot : isOrdSet (B M) t)
    (hg : graphOn (B M) g t) {i j x y : ↥W}
    (a : graphValue (B W) f i x) (b : graphValue (B W) f j y) :
    (i = j ∧ x = y) ∨ (B W) i j ∨ (B W) j i := by
  have av := (graphIff tw f i x).mp a
  have bv := (graphIff tw f j y).mp b
  rw [e] at av bv
  obtain ⟨im,xm,ai⟩ := graphDown tr (x := g) av
  obtain ⟨jm,ym,bj⟩ := graphDown tr (x := g) bv
  have it := (hg.1.1 _).mpr ⟨_,ai⟩
  have jt := (hg.1.1 _).mpr ⟨_,bj⟩
  rcases ot.2.2.2.1 _ it _ jt with eq|lt|gt
  · rw [← eq] at bj
    exact .inl ⟨Subtype.ext (congrArg (fun z : ↥M => z.val) eq),
      Subtype.ext (congrArg (fun z : ↥M => z.val) ((hg.1.2 _ it).unique ai bj))⟩
  · exact .inr (.inl lt)
  exact .inr (.inr gt)

theorem familyBound (cl : Closed W) (A : ↥W) :
    ∃ b, ∀ i y x, graphValue (B W) A i y → (B W) x y → (B W) x b := by
  obtain ⟨a,ha⟩ := cl.union A
  obtain ⟨b,hb⟩ := cl.union a
  obtain ⟨c,hc⟩ := cl.union b
  refine ⟨c,?_⟩
  rintro i y x ⟨z,hz,s,_,p,hp,k⟩ hx
  exact (hc x).mpr ⟨y,(hb y).mpr ⟨p,(ha p).mpr ⟨z,hz,(k p).mpr (.inr rfl)⟩,
    (hp y).mpr (.inr rfl)⟩,hx⟩

theorem graphOfSelection (tw : transSet Vmem W) (cl : Closed W)
    (build : CanBuild W (selectCode D)) (I A g G : ↥W)
    (sel : ∀ i, (B W) i I → ∃! x, Select D I A g G i x)
    (fam : graphOn (B W) A I) :
    ∃ f, graphOn (B W) f I ∧ ∀ i, (B W) i I → ∀ y, graphValue (B W) A i y →
      ∃ x, (B W) x y ∧ graphValue (B W) f i x := by
  obtain ⟨b,hb⟩ := familyBound cl A
  obtain ⟨f,hf⟩ := build ![I,A,g,G] (Select D I A g G) (selectReal D I A g G) I b (by
    rintro i x ⟨hi,y,v,j,h,_⟩
    exact ⟨hi,hb i y x v h.1⟩)
  have valf (i x : ↥W) : graphValue (B W) f i x ↔ Select D I A g G i x := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨j,y,l,m⟩ := (hf z).mp hz
      obtain ⟨e,d⟩ := (pairEquality Vmem ambient _ _ _ _ _ _
        (pairUp tw k) (pairUp tw l)).mp rfl
      obtain rfl : i = j := Subtype.ext e
      obtain rfl : x = y := Subtype.ext d
      exact m
    intro h
    obtain ⟨z,k⟩ := cl.pairEx i x
    exact ⟨z,(hf z).mpr ⟨i,x,k,h⟩,k⟩
  refine ⟨f,⟨⟨fun i => ?_,?_⟩,?_⟩,?_⟩
  · simp_rw [valf]
    exact ⟨fun h => (sel i h).exists,fun ⟨_,h⟩ => h.1⟩
  · intro i hi
    simp_rw [valf]
    exact sel i hi
  · intro z hz
    obtain ⟨i,x,k,h⟩ := (hf z).mp hz
    exact ⟨i,h.1,x,k⟩
  intro i hi y v
  obtain ⟨x,h,_⟩ := sel i hi
  refine ⟨x,?_,(valf i x).mpr h⟩
  obtain ⟨_,t,w,j,k,_⟩ := h
  exact (fam.1.2 i hi).unique w v ▸ k.1

theorem extendChoice {P R : ↥M} {o G : ZFSet.{u}} (h : Context N M P R o G W)
    (gw : G ∈ W) (cl : Closed W) (build : CanBuild W (selectCode D))
    (absVal : ∀ x y : ↥W, val (B W) D ⟨G,gw⟩ x y ↔ val Vmem N G x.val y.val)
    (ls : Lists (B M)) (ac : Core.satisfies (B M) Core.choiceAx default) :
    Core.satisfies (B W) Core.choiceAx default := by
  apply (choiceSemantics _).mpr
  rintro I A ⟨fam,ne⟩
  obtain ⟨b,hb⟩ := familyBound cl A
  obtain ⟨τ,_,v⟩ := h.liftName b
  obtain ⟨d,hd⟩ := h.cl.dom τ
  obtain ⟨t,g,ot,hg,sur⟩ := ls ac d
  let f : ↥W := ⟨g.val,h.inc g.property⟩
  let U : ↥W := ⟨G,gw⟩
  refine graphOfSelection h.tw cl build I A f U ?_ fam
  intro i hi
  obtain ⟨y,hy,uy⟩ := fam.1.2 i hi
  let S : Set ↥W := {j | ∃ x, Hit D f U y j x}
  have existsIndex : S.Nonempty := by
    obtain ⟨x,hx⟩ := ne i hi y hy
    obtain ⟨s,p,k,_,ev⟩ := (h.members v x).mp (hb i y x hy hx)
    obtain ⟨j,hj⟩ := sur s (hd s p k)
    let j' : ↥W := ⟨j.val,h.inc j.property⟩
    let s' : ↥W := ⟨s.val,h.inc s.property⟩
    exact ⟨j',x,hx,s',(graphIff h.tw f j' s').mpr ((graphIff h.tr g j s).mp hj),
      (absVal s' x).mpr ev⟩
  have wf : WellFounded (B W) := InvImage.wf (fun z : ↥W => z.val) ZFSet.mem_wf
  obtain ⟨j,⟨x,hx⟩,least⟩ := wf.has_min S existsIndex
  refine ⟨x,⟨hi,y,hy,j,hx,fun k kj z => least k z kj⟩,?_⟩
  rintro z ⟨_,y',hy',k,hz,m⟩
  obtain rfl := uy y' hy'
  obtain ⟨xy,s,js,vx⟩ := hx
  obtain ⟨zy,r,kr,vz⟩ := hz
  rcases compareIndices h.tr h.tw (f := f) rfl ot hg js kr with ⟨_,rfl⟩|jk|kj
  · exact Subtype.ext (((h.law.2.2.2.2.1 G).1 s.val).unique
      ((absVal s z).mp vz) ((absVal s x).mp vx))
  · exact (m j jk ⟨x,xy,s,js,vx⟩).elim
  exact (least k ⟨z,zy,r,kr,vz⟩ kj).elim

theorem finitePreserves (a : laws (M := ZFSet.{u}) Vmem N)
    (ex : Supported.{u} fun M _ => extensionFacts N M)
    (T : Finset L.Sentence) (tz : (T : L.Theory) ⊆ Core.ZF) :
    Supported.{u} fun M _ => preserves N T M := by
  obtain ⟨D,s,k⟩ := names.{u+1}
  have sup : Supported.{u} (ax s) := by
    apply sentence
    intro A _ E H
    exact (k E).1.mpr ⟨((k E).2 H).1,fun x y => (pairExists E H x y).exists⟩
  have target : Supported.{u} fun W _ => ∀ σ ∈ (T : L.Theory), ax σ W :=
    ⟨T,tz,fun _ _ _ h => h⟩
  apply weaken (FormulaTruth.join ex (FormulaTruth.join closedSupport
    (FormulaTruth.join listsSupport (liftSupport a (FormulaTruth.join target
      (FormulaTruth.join sup (FormulaTruth.join closedSupport (buildSupport (selectCode D)))))))))
  rintro M _ tr ⟨facts,cl,ls,ext⟩
  refine ⟨facts,?_⟩
  intro P R o G pos gen W _ hw
  obtain ⟨U,hu,tu,inc,gw,_⟩ := facts _ _ o G P.property R.property pos gen.1
  have e : U = W := ZFSet.ext fun y => (hu y).trans (hw y).symm
  subst U
  obtain ⟨ht,hs,cw,bw⟩ := ext P R o G pos gen W hw
  refine ⟨ht,extendChoice (N := N) (P := P) (R := R) (o := o)
    ⟨tr,cl,a,pos,gen,hw,tu,inc⟩ gw cw bw ?_ ls⟩
  obtain ⟨b,_,ab⟩ := (k Vmem).2 (ambient.{u})
  intro x y
  exact ((ab W tu hs).2.2.2.1 ⟨G,gw⟩ x y).trans
    ⟨changeVal b a G _ _,changeVal a b G _ _⟩

end Preservation
open Preservation
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem extensionTheorem : Specs.JointFoundations.FND02.extensionTheorem_type.{u} := by
  obtain ⟨N,S,a,sz,k⟩ := forcingExtension.{u}
  have ex : Supported.{u} fun M _ => extensionFacts N M :=
    ⟨S,sz,fun M _ tr => (k M tr).2⟩
  refine ⟨N,a,?_,finitePreserves a ex⟩
  intro M _ tr H
  have all (T : Finset L.Sentence) (tz : (T : L.Theory) ⊆ Core.ZF) : preserves N T M := by
    obtain ⟨U,uz,l⟩ := finitePreserves a ex T tz
    exact l M tr fun σ hσ => H σ (uz hσ)
  have empty := all ∅ (by simp)
  refine ⟨empty.1,?_⟩
  intro P R o G pos gen W _ hw
  refine ⟨?_,(empty.2 P R o G pos gen W hw).2⟩
  intro σ hσ
  exact ((all {σ} (by simpa using hσ)).2 P R o G pos gen W hw).1 σ (by simp)

end JointFoundations.FND02
