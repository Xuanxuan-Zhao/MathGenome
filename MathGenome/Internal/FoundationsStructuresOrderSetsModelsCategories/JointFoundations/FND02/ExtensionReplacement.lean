import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExtensionReplacement
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionBasic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Names Core.Forcing Core.ForcingSyntax
open FormulaTruth BasicProof NameProof HierarchyProof
open Specs.JointFoundations.FND02
open private app appReal closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameCode nameReal pairUp pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace ReplacementProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" i:max => some (some (some (some i)))
variable {n : ℕ} {A : Type w} [Nonempty A]

def Collect (E : A → A → Prop) (φ : Rel n) :=
  ∀ (a : A) (v : Fin n → A), ∃ b, ∀ x, E x a →
    (∃ y, instanceRel E φ v x y) → ∃ y, E y b ∧ instanceRel E φ v x y

def collectAx (φ : Rel n) : L.Sentence :=
  closeInput (n := n) (exist (ball v1 (
    (exist (app φ (fun i => up4 i) v1 v0)).imp
    (bex v1 (app φ (fun i => up4 i) v1 v0)))))

theorem collectReal (E : A → A → Prop) (φ : Rel n) :
    Core.satisfies E (collectAx φ) default ↔ Collect E φ := by
  let _ := interpret E
  unfold collectAx Collect
  refine (closeInputSemantics E _).trans ?_
  unfold JointFoundations.FND02.satisfies
  simp only [Core.satisfies,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_imp,Formula.realize_inf,memReal,appReal,Function.comp_def,Option.elim]

-- The ground Collection theorem bounds least ranks on the domain of the relation.
theorem collectSupport (φ : Rel n) : Supported.{u} fun M _ => Collect (B M) φ := by
  apply weaken (sentence (collectAx φ) ?_)
  · exact fun _ _ _ h => (collectReal _ φ).mp h
  intro A _ E H
  apply (collectReal E φ).mpr
  intro a v
  obtain ⟨d,hd⟩ := cut H a (fun x => ∃ y, instanceRel E φ v x y) (exist φ) v (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies, existClause, instanceRel])
  obtain ⟨b,hb⟩ := collectionScheme E H φ v d (fun x hx => ((hd x).mp hx).2)
  exact ⟨b,fun x hx h => hb x ((hd x).mpr ⟨hx,h⟩)⟩

abbrev Args₂ (n : ℕ) := Option (Option (Fin n))
abbrev Code (n : ℕ) := Form (Params (Args₂ n))
def assign {T : Type w} (v : Fin n → T) (s y : T) : Args₂ n → T :=
  fun i => i.elim y (fun j => j.elim s v)

def slots {T : Type w} (P R p : T) (v : Args₂ n → T) : Params (Args₂ n) → T :=
  fun i => i.elim p (fun j => j.elim P (fun k => k.elim R v))

-- Inside the two existential quantifiers the slots are p, s, y, z, P, R, parameters.
private def witness (f : Code n) : Rel (n+2) :=
  exist (exist (Core.pair v1 v0 v3 ⊓
    (closedApp nameCode (up4 (0 : Fin (n+2))) v2 ⊓
      Formula.relabel (slots (up4 (0 : Fin (n+2))) (up4 (1 : Fin (n+2))) v0
        (assign (fun i : Fin n => up4 i.succ.succ) v1 v2)) f)))

private theorem witnessReal (E : A → A → Prop) (f : Code n) (P R : A)
    (v : Fin n → A) (z y : A) :
    instanceRel E (witness f) (Fin.cons P (Fin.cons R v)) z y ↔
      ∃ s p, kuratowski E s p z ∧ isName E P y ∧
        Core.satisfies E f (slots P R p (assign v s y)) := by
  let _ := interpret E
  unfold instanceRel
  simp only [witness,Core.satisfies,existClause,Formula.realize_inf,pairReal,closedReal,
    nameReal,Formula.realize_relabel,Option.elim,Fin.cons_zero]
  refine exists_congr fun s => exists_congr fun p => and_congr_right' (and_congr_right' ?_)
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|(_|(_|(_|i)))) <;>
    simp only [Function.comp_apply,slots,assign,Option.elim,Fin.cons_succ, Fin.cons_zero]
  rfl

private def validName : Form (Option (Option Empty)) := closedApp nameCode v1 v0

def FilterNames (E : A → A → Prop) :=
  ∀ a P, represented E a (isName E P)

theorem filterSupport : Supported.{u} fun M _ => FilterNames (B M) := by
  apply weaken (cutSupport validName)
  intro M _ _ h a P
  let _ := interpret (B M)
  apply h a (fun i => i.elim P Empty.elim)
  intro x
  simp only [validName,Core.satisfies,closedReal,nameReal,Option.elim]

def rangeTest (φ : Rel n) : Dom (n+1) :=
  bex (some 0) (app φ (fun i => some (some i.succ)) v0 v1)

theorem rangeReal (E : A → A → Prop) (φ : Rel n) (v : Fin n → A) (a y : A) :
    Core.satisfies E (rangeTest φ) (fun i => i.elim y (Fin.cons a v)) ↔
    ∃ x, E x a ∧ instanceRel E φ v x y := by
  let _ := interpret E
  simp only [rangeTest,Core.satisfies,Core.bex,existClause,Formula.realize_inf,
    memReal,appReal,Function.comp_def,Option.elim,Fin.cons_zero,Fin.cons_succ]

theorem replaceOfCollect (E : A → A → Prop) (φ : Rel n)
    (sep : Core.satisfies E (Core.separation (rangeTest φ)) default)
    (coll : ∀ (v : Fin n → A) a, (∀ x, E x a → ∃ y, instanceRel E φ v x y) →
      ∃ b, ∀ x, E x a → ∃ y, E y b ∧ instanceRel E φ v x y) :
    Core.satisfies E (Core.replacement φ) default := by
  apply (replacementSemantics E φ).mpr
  intro a v hu
  obtain ⟨b,hb⟩ := coll v a fun x hx => (hu x hx).exists
  obtain ⟨c,hc⟩ := (separationSemantics E _).mp sep b (Fin.cons a v)
  refine ⟨c,fun y => (hc y).trans ((and_congr_right' (rangeReal E φ v a y)).trans
    ⟨And.right,fun h => ⟨?_,h⟩⟩)⟩
  obtain ⟨x,hx,hy⟩ := h
  obtain ⟨t,ht,kt⟩ := hb x hx
  exact (hu x hx).unique kt hy ▸ ht

variable {M W G o : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W] {P R : ↥M}
  {C : Atomic.Codes} {N : Names.Codes} {φ : Rel n} {f : Code n}

private theorem collectExtension (h : Context N M P R o G W)
    (ab : ∀ x : ↥M, isName (B M) P x ↔ Nm N P x)
    (fc : forcingConclusion C N φ f M)
    (coll : Collect (B M) (witness f)) (filter : FilterNames (B M))
    (top : CanBuild M topCode)
    (w : Fin n → ↥W) (a : ↥W)
    (total : ∀ x, (B W) x a → ∃ y, instanceRel (B W) φ w x y) :
    ∃ b, ∀ x, (B W) x a → ∃ y, (B W) y b ∧ instanceRel (B W) φ w x y := by
  obtain ⟨τ,nt,va⟩ := h.liftName a
  choose v nv vw using fun i => h.liftName (w i)
  obtain ⟨d,hd⟩ := h.cl.dom τ
  obtain ⟨e,he⟩ := h.cl.bound d P
  obtain ⟨b,hb⟩ := coll e (Fin.cons P (Fin.cons R v))
  obtain ⟨c,hc⟩ := filter b P
  obtain ⟨u,hu⟩ := h.topImage top c (fun s hs => (ab s).mp ((hc s).mp hs).2)
  refine ⟨u,?_⟩
  intro x hx
  obtain ⟨s,q,k,_,vx⟩ := (h.members va x).mp hx
  have ns := (h.child nt k).1
  have truthAt (r : ↥M) (y : ↥W) (nr : Nm N P r) (vy : Ev N G r y) :
      instanceRel (B W) φ w x y ↔ ∃ p : ↥M, p.val ∈ G ∧
        Core.satisfies (B M) f (slots P R p (assign v s r)) := by
    have na : ∀ i, Nm N P (assign v s r i) := by
      rintro (_|(_|i))
      · exact nr
      · exact ns
      · exact nv i
    refine (h.truth fc (assign v s r) (assign w x y) na ?_).trans ?_
    · rintro (_|(_|i))
      · exact vy
      · exact vx
      · exact vw i
    exact exists_congr fun p => and_congr_right' ((fc P R o h.pos _ na).1 p).symm
  obtain ⟨y,hy⟩ := total x hx
  obtain ⟨r,nr,vy⟩ := h.liftName y
  obtain ⟨p,pg,hp⟩ := (truthAt r y nr vy).mp hy
  obtain ⟨z,hz⟩ := h.cl.pairEx s p
  have ze := he s p z (hd s q k) (h.gen.1.1 p.val pg) hz
  obtain ⟨t,tb,ht⟩ := hb z ze ⟨r,(witnessReal _ f P R v z r).mpr
    ⟨s,p,hz,(ab r).mpr nr,hp⟩⟩
  obtain ⟨i,j,hij,tn,tf⟩ := (witnessReal _ f P R v z t).mp ht
  obtain ⟨ei,ej⟩ := (pairEquality Vmem ambient _ _ _ _ _ _
    (pairUp h.tr hij) (pairUp h.tr hz)).mp rfl
  obtain rfl : i = s := Subtype.ext ei
  obtain rfl : j = p := Subtype.ext ej
  obtain ⟨y',vy'⟩ := h.value ((ab t).mp tn)
  exact ⟨y',(hu y').mpr ⟨t,(hc t).mpr ⟨tb,tn⟩,vy'⟩,
    (truthAt t y' ((ab t).mp tn) vy').mpr ⟨_,pg,tf⟩⟩

end ReplacementProof
open ReplacementProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

theorem extensionReplacement :
    Specs.JointFoundations.FND02.extensionReplacement_type.{u} := by
  obtain ⟨C,N,law,ft⟩ := forcingTheorem.{u}
  refine ⟨N,law,?_⟩
  intro n φ
  obtain ⟨f,S,sz,hs⟩ := ft φ
  obtain ⟨g,T,tz,ht⟩ := ft (rangeTest φ)
  have a : Supported.{u} fun M _ =>
      (∀ P x : ↥M, isName (B M) P x ↔ Nm N P x) ∧
      extensionFacts N M ∧ forcingConclusion C N φ f M := by
    exact ⟨S,sz,fun M _ tr H => ((hs M tr).2 H).2⟩
  have b : Supported.{u} fun M _ => forcingConclusion C N (rangeTest φ) g M := by
    exact ⟨T,tz,fun M _ tr H => ((ht M tr).2 H).2.2.2⟩
  obtain ⟨U,uz,k⟩ := FormulaTruth.join a (FormulaTruth.join b
    (FormulaTruth.join closedSupport (FormulaTruth.join (buildSupport topCode)
      (FormulaTruth.join (buildSupport (cutCode g))
        (FormulaTruth.join filterSupport (collectSupport (witness f)))))))
  refine ⟨U,uz,?_⟩
  intro M _ tr
  have result (H : ∀ σ ∈ U, Core.satisfies (B M) σ default) : replacementResult N φ M := by
    obtain ⟨⟨ab,ex,fc⟩,gc,cl,top,bc,fil,col⟩ := k M tr H
    refine ⟨ex,?_⟩
    intro P R o G pos gen W _ hw
    obtain ⟨D,hd,td,inc,_⟩ := ex _ _ o G P.property R.property pos gen.1
    have e : D = W := ZFSet.ext fun y => (hd y).trans (hw y).symm
    subst D
    have h : Context N M P R o G W := ⟨tr,cl,law,pos,gen,hw,td,inc⟩
    have c := collectExtension h (ab P) fc col fil top
    exact ⟨replaceOfCollect _ φ (h.sep (h.cut gc bc)) c,c⟩
  exact ⟨fun H => result fun σ hσ => H σ (uz hσ),result⟩

end JointFoundations.FND02
