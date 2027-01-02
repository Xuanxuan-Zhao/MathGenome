import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SolovayDecisions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.NewGround
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
import Batteries.Tactic.OpenPrivate

universe u
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.GroundCodes PC2D1.FND06.BorelForcing
open private sepIn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

namespace PC2D1.FND06.SolovayDecisions
set_option maxHeartbeats 800000

variable {M V : Set ZFSet.{u}} {κ δ G : ZFSet.{u}}

theorem tailForcing [Nonempty M] (h : context M κ) (d : δ ∈ κ) :
    forcing M (tail κ δ) (order (tail κ δ)) top := by
  obtain ⟨tr,z⟩ := groundZF M h.1
  obtain ⟨hi,pos⟩ := Collapse.orders M κ h
  let D : M := ⟨δ,tr _ _ d h.2.choose⟩
  let _ := Core.interpret (rel M)
  have ha : above κ δ ∈ M := sepIn tr z ⟨_,hi⟩ (fun x => x ∉ δ)
    (Core.mem none (some 0)).not ![D] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]; rfl)
  exact pos _ ha fun _ hx => (ZFSet.mem_sep.mp hx).1

/-- The assertion about the top of the collapse evaluated over a new ground. -/
def AtTop (X : Set ZFSet.{u}) [Nonempty X] (κ : ZFSet.{u}) (C : Atomic.Codes)
    {α : Type} (φ : Form α) (v : α → ZFSet.{u}) : Prop :=
  ∃ (P R t : X) (τ : α → X), P.val = full κ ∧ R.val = order P.val ∧ t.val = top ∧
    (∀ j, checkName t.val (v j) (τ j).val) ∧
    FormulaTruth.F C (rel X) P R τ (ForcingSyntax.parse φ) Fin.elim0 t

theorem topTruth [Nonempty M] (h : context M κ)
    (possible : Absorption.possible M (full κ) (order (full κ)) V)
    (C : Atomic.Codes) (hc : Programs.{u} C) {α : Type} (φ : Form α)
    (v : α → V) (hv : ∀ j, (v j).val ∈ M) [Nonempty V] :
    Core.satisfies (rel V) φ v ↔ AtTop M κ C φ (Subtype.val ∘ v) := by
  obtain ⟨G,g,rfl⟩ := possible
  obtain ⟨hi,pos⟩ := Collapse.orders M κ h
  have f : forcing M (full κ) (order (full κ)) top := pos _ hi fun _ hx => hx
  obtain ⟨tr,z⟩ := groundZF M h.1
  let P : M := ⟨_,f.2.1⟩
  let R : M := ⟨_,f.2.2.1⟩
  let t : M := ⟨top,tr _ _ f.2.2.2.2.1 f.2.1⟩
  let x : α → M := fun j => ⟨_,hv j⟩
  have truth (τ : α → M) (checks : ∀ j, checkName t.val (x j).val (τ j).val) :
      Core.satisfies (rel (extension M (full κ) G)) φ v ↔
        ∃ p : M, p.val ∈ G ∧ FormulaTruth.F C (rel M) P R τ (ForcingSyntax.parse φ) Fin.elim0 p := by
    apply ForceTruth.truth M P R t.val G f g C hc φ τ v
    intro j
    exact ⟨(ForceData.API.nameLaws.1 ..).mp
      (evaluations.1 _ _ f.2.2.2.2.1 _ _ (checks j)),
      (evaluations.2.2.1 _ _ _ _ f.2.2.2 g.1).1 _ _ (checks j)⟩
  constructor
  · intro yes
    obtain ⟨N,laws⟩ := recognition.{u}
    have l := (laws (rel M) z).1
    have eq := (namesAgree (rel M) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
      (fun y a ha => ⟨⟨a,tr _ _ ha y.property⟩,rfl⟩) z N l).2.1
    choose τ hτ using fun j => ((l.2.2.1 t).1 (x j)).exists
    have checks := fun j => (eq _ _ _).mp (hτ j)
    refine ⟨P,R,t,τ,rfl,rfl,rfl,checks,?_⟩
    obtain ⟨p,hp,fp⟩ := (truth τ checks).mp yes
    have mem := g.1.1 _ hp
    exact (Collapse.decision M (indices κ) P R t h.1 rfl rfl rfl C hc φ x τ checks).resolve_right
      fun neg => neg p mem (((inclLift tr).graph ..).mpr (f.2.2.2.2.2 _ mem)) fp
  · rintro ⟨P',R',t',τ,e,r,b,checks,yes⟩
    have ep : P' = P := Subtype.ext e
    have er : R' = R := Subtype.ext (r.trans (congrArg order e))
    have et : t' = t := Subtype.ext b
    subst P' R' t'
    obtain ⟨p,hp⟩ := g.1.2.1
    exact (truth τ checks).mpr ⟨t,g.1.2.2.1 _ hp _ f.2.2.2.2.1
      (f.2.2.2.2.2 _ (g.1.1 _ hp)),yes⟩

/-- Join the whole ground set of positive decisions. This avoids choosing a
maximal antichain, using the ground join clause of Correspondence directly. -/
theorem joinDecisions [Nonempty M] {o a : M} {I : Ideal} {B : Data M}
    (pres : Presentation (rel M) o a I B) (comp : Complete (rel M) o a B)
    (corr : Correspondence I M o a B) (pos : forcing M B.P.val B.R.val B.one.val)
    (C : Atomic.Codes) (hc : Programs.{u} C) {α : Type} (ψ : Form α) (τ : α → M) :
    ∃ c : Code M, Valid (rel M) o c ∧
      ∀ U x, generic M B.P.val B.R.val U → Reads M o a B U x →
      ∀ w : α → extension M B.P.val U,
        (∀ j, name B.P.val (τ j).val ∧ valuation U (τ j).val (w j).val) →
        (@FirstOrder.Language.Formula.Realize L _ (Core.interpret (rel (extension M B.P.val U)))
          α ψ w ↔ Holds Vmem o.val (liftCode c) x) := by
  obtain ⟨A,hA⟩ := (ForceTruth.laws (rel M) (groundZF M pos.1).2 C hc B.P B.R
    (preorder M B.P B.R _ pos) τ (ForcingSyntax.parse ψ) Fin.elim0).2.1
  have sub : incl (rel M) A B.B := fun p hp =>
    ((pres.2.2.2.1 p).mp ((hA p).mp hp).1).1
  obtain ⟨j,hj,_⟩ := comp.2.1 A sub
  obtain ⟨d,hd⟩ := pres.2.2.2.2.2.2.2.2.2.1 j hj.1
  obtain ⟨c,dc⟩ := (pres.2.2.2.2.2.2.2.2.1 d j hd).2
  refine ⟨c,dc.1,?_⟩
  intro U x g read w hw
  have e := read.1 c j ⟨d,dc,hd⟩
  rw [← e,(corr.2 U g).1 A j sub hj,ForceTruth.truth M B.P B.R _ U pos g C hc ψ τ w hw]
  exact ⟨fun ⟨p,hp,k⟩ => ⟨p,(hA p).mpr ⟨g.1.1 _ hp,k⟩,hp⟩,
    fun ⟨p,k,hp⟩ => ⟨p,hp,((hA p).mp k).2⟩⟩

open Core.Absolute
open private groundModel from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing

private theorem ambientModels : SetTheory.models Vmem.{u} Core.ZFC := by
  let _ := Core.interpret Vmem.{u}
  let _ : ZFSet.{u} ⊨ Core.ZFC := ambientZFC
  intro σ hs
  exact Theory.realize_sentence_of_mem Core.ZFC hs (M := ZFSet.{u})

private theorem omegaAmbient [Nonempty M] (m : SetTheory.transitiveModel Vmem M Core.ZFC)
    {o : M} (ho : leastInductive (rel M) o) : leastInductive Vmem o.val := by
  have z : modelsZF (rel M) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  have h : modelsZF Vmem.{u} := fun σ hs => ambientModels σ (Set.mem_insert_of_mem _ hs)
  exact omegaUp h m.2.1 ho (fun n hn => ((omegaOrder _ z o ho).2 n hn).2.2.1)

private theorem omegaLift [Nonempty M] (h : ground M) (m : SetTheory.transitiveModel Vmem V Core.ZFC)
    (i : M ⊆ V) {o : M} (ho : leastInductive (rel M) o) :
    leastInductive (rel V) (Set.inclusion i o) := by
  let _ : Nonempty V := ⟨Set.inclusion i o⟩
  have z : modelsZF (rel V) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ z
  have a := omegaAmbient (M := M) ⟨⟨o.val,o.property⟩,groundModel M h⟩ ho
  have b := omegaAmbient m hw
  have e : Set.inclusion i o = w := Subtype.ext (ZFSet.ext fun t =>
    ⟨a.2 _ b.1 t,b.2 _ a.1 t⟩)
  rwa [e]

theorem promoteInterpretation [Nonempty M] (h : ground M)
    (m : SetTheory.transitiveModel Vmem V Core.ZFC) (i : M ⊆ V)
    {o : M} (ho : leastInductive (rel M) o) {c : Code M} (hc : Valid (rel M) o c) :
    Valid (rel V) (Set.inclusion i o) (promote i c) ∧
    ∀ x : V, Holds (rel V) (Set.inclusion i o) (promote i c) x ↔
      Holds Vmem o.val (liftCode c) x.val := by
  let _ : Nonempty V := ⟨Set.inclusion i o⟩
  have base : SetTheory.transitiveModel Vmem M Core.ZFC := ⟨⟨o.val,o.property⟩,groundModel M h⟩
  have hv := omegaLift h m i ho
  have read := interpretation Vmem ambientModels V m _ hv (promote i c)
  have valid := read.1.mpr ((interpretation Vmem ambientModels M base _ ho c).1.mp hc)
  exact ⟨valid,read.2 valid⟩

/-- Evaluate a formula at the generic filter and ground parameters. -/
def filterTruth (M : Set ZFSet.{u}) (B : Data M) (U : ZFSet.{u})
    {α : Type} (ψ : Form (Option α)) (v : α → M) : Prop :=
  let X := extension M B.P.val U
  ∃ w : Option α → X, (w none).val = U ∧ (∀ j, (w (some j)).val = (v j).val) ∧
    @FirstOrder.Language.Formula.Realize L _ (Core.interpret (rel X)) _ ψ w

theorem filterDecisions [Nonempty M] {o a : M} {I : Ideal} {B : Data M}
    (pres : Presentation (rel M) o a I B) (comp : Complete (rel M) o a B)
    (corr : Correspondence I M o a B) (pos : forcing M B.P.val B.R.val B.one.val)
    {α : Type} (ψ : Form (Option α)) (v : α → M) :
    ∃ c : Code M, Valid (rel M) o c ∧
      ∀ U x, generic M B.P.val B.R.val U → Reads M o a B U x →
      (filterTruth M B U ψ v ↔ Holds Vmem o.val (liftCode c) x) := by
  obtain ⟨C,hc⟩ := programs.{u}
  obtain ⟨tr,z⟩ := groundZF M pos.1
  obtain ⟨N,laws⟩ := recognition.{u}
  have l := (laws (rel M) z).1
  have eq := namesAgree (rel M) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y a ha => ⟨⟨a,tr _ _ ha y.property⟩,rfl⟩) z N l
  obtain ⟨u,hu,_⟩ := (l.2.2.2.1 B.one).1 B.P
  have gen := (eq.2.2.1 ..).mp hu
  choose τ hτ using fun j => ((l.2.2.1 B.one).1 (v j)).exists
  have check := fun j => (eq.2.1 ..).mp (hτ j)
  let names : Option α → M := fun j => j.elim u τ
  obtain ⟨c,hc,read⟩ := joinDecisions pres comp corr pos C hc ψ names
  refine ⟨c,hc,?_⟩
  intro U x g r
  let X := extension M B.P.val U
  obtain ⟨_,i,hU,_⟩ := Forcing.preservation _ _ _ _ _ pos g
  let w : Option α → X := fun j => j.elim ⟨U,hU⟩ (Set.inclusion i ∘ v)
  have ev := evaluations.2.2.1 _ _ _ _ pos.2.2.2 g.1
  have hw : ∀ j, name B.P.val (names j).val ∧ valuation U (names j).val (w j).val := by
    rintro (_|j)
    · exact ⟨(ForceData.API.nameLaws.1 ..).mp (evaluations.2.1 _ _ pos.2.2.2.2.1 _ gen),
        ev.2 _ gen⟩
    exact ⟨(ForceData.API.nameLaws.1 ..).mp (evaluations.1 _ _ pos.2.2.2.2.1 _ _ (check j)),
      ev.1 _ _ (check j)⟩
  rw [← read U x g r w hw]
  refine ⟨?_,fun h => ⟨w,rfl,fun _ => rfl,h⟩⟩
  rintro ⟨y,hy,ey,t⟩
  have e : y = w := by
    funext j
    cases j with
    | none => exact Subtype.ext hy
    | some j => exact Subtype.ext (ey j)
  exact e ▸ t
open private digitPrefix pointSpace from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open private relation from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s3" i:max => some (some (some i))
local notation "s4" i:max => some (some (some (some i)))

def UnionRead {A : Type (u+1)} (E : A → A → Prop) (T U x : A) :=
  ∀ z, E z x ↔ ∃ s, E z s ∧ ∃ p, E p U ∧ graphValue E T s p

theorem cylinderTable [Nonempty M] (h : ground M) {o a : M}
    (ho : leastInductive (rel M) o) {I : Ideal} {B : Data M}
    (cyl : Cylinders (rel M) o a I B) :
    ∃ T : M, ∀ U x, Avoids I M o a x → Reads M o a B U x →
      UnionRead Vmem T.val U x := by
  obtain ⟨tr,z⟩ := groundZF M h
  obtain ⟨w,⟨hw,_⟩,stock⟩ := basicsSpec.mp (basicsZF z)
  have e : w = o := extSet z fun i => ⟨hw.2 o ho.1 i,ho.2 w hw.1 i⟩
  subst w
  obtain ⟨A,hA⟩ := (stock a).1
  obtain ⟨Y,hY⟩ := pointSpace z o a
  let _ := Core.interpret (rel M)
  obtain ⟨T,_,ht⟩ := relation z A B.P (fun s p => ∃ b, graphValue (rel M) B.Q b p ∧
      ∀ y, rel M y b ↔ rel M y Y ∧ incl (rel M) s y)
    (k := 2) (Core.exist (Core.eval (s3 0) none v1 ⊓
      Core.univ ((Core.mem none v1).iff (Core.mem none (s4 1) ⊓ Core.subset v3 none))))
    ![B.Q,Y] (by
      intro s p
      simp only [Core.satisfies,Core.subset,Core.ball,univClause,existClause,
        Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,realEval,memReal,Option.elim]
      rfl)
  have tab (s p : M) : graphValue (rel M) T s p ↔
      rel M p B.P ∧ Cylinder (rel M) o a B s p := by
    rw [ht,hA]
    simp only [Cylinder,Word,hY,and_left_comm]
  have Z : modelsZF Vmem.{u} := fun σ hs => ambientModels σ (Set.mem_insert_of_mem _ hs)
  have wo := omegaAmbient (M := M) ⟨⟨o.val,o.property⟩,groundModel M h⟩ ho
  refine ⟨T,?_⟩
  intro U x av read t
  constructor
  · intro ht
    obtain ⟨i,hi,j,pair⟩ := av.1.1.2 t ht
    obtain ⟨s,hs,sub,r,hr',q⟩ := digitPrefix Z wo av.1 hi ⟨t,ht,pair⟩
    let b : M := ⟨s,wordMem Z tr z ho (a := a) hs⟩
    obtain ⟨p,hp,c⟩ := cyl.1 b ((wordIff tr o a b).mpr hs)
    have eq : t = r := (pairExists Vmem Z i j).unique pair q
    exact ⟨s,eq.symm ▸ hr',p.val,(read.2 b p c).mpr sub,
      (valueIff tr T b p).mp ((tab b p).mpr ⟨hp,c⟩)⟩
  rintro ⟨s,hs,p,hp,v⟩
  obtain ⟨sm,pm⟩ := valueMem tr (f := T) v
  let b : M := ⟨s,sm⟩
  let d : M := ⟨p,pm⟩
  have c := ((tab b d).mp ((valueIff tr T b d).mpr v)).2
  exact (read.2 b d c).mp hp hs

open Specs.JointFoundations.FND02 (Params inputs)

private def unionForm {α : Type} (T U x : α) : Form α :=
  Core.univ ((Core.mem none (some x)).iff (Core.exist (Core.mem v1 none ⊓
    Core.bex (some (some U)) (Core.eval (s3 T) v1 none))))

private theorem unionReal {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
    {α : Type} (v : α → A) (T U x : α) :
    @Formula.Realize L A (Core.interpret E) _ (unionForm T U x) v ↔
      UnionRead E (v T) (v U) (v x) := by
  let _ := Core.interpret E
  simp only [unionForm,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_iff,memReal,realEval,Option.elim,UnionRead]

private abbrev Vars (α : Type) := Option (Option (Params α))

/-- Free variables are the filter, the cylinder table, the collapse data,
and the already checked fixed parameters. Bind x and its check name. -/
private def translate {α : Type} (N : Names.Codes) (f : Form (Params (Option α))) :
    Form (Vars α) :=
  let r : Option (Option (Fin 1)) → Option (Option (Vars α)) :=
    fun j => j.elim none (fun k => k.elim v1 (fun _ => s4 none))
  let s : Params (Option α) → Option (Option (Vars α)) :=
    fun j => j.elim (s4 none) (fun i => i.elim (s4 v1) (fun k =>
      k.elim (s4 v2) (fun b => b.elim none (fun a => s4 (s3 a)))))
  Core.exist (unionForm v2 v1 none ⊓ Core.exist
    (Formula.relabel r N.checkF ⊓ Formula.relabel s f))

private def env {A : Type (u+1)} {α : Type} (U T P R t : A) (v : α → A) : Vars α → A :=
  fun j => j.elim U (fun k => k.elim T (inputs P R t v))

private theorem translateReal {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
    {α : Type} (N : Names.Codes) (f : Form (Params (Option α)))
    (U T P R t : A) (v : α → A) :
    Core.satisfies E (translate N f) (env U T P R t v) ↔
    ∃ x, UnionRead E T U x ∧ ∃ y, Names.check E N t x y ∧
      Core.satisfies E f (inputs P R t (fun j => j.elim y v)) := by
  let _ := Core.interpret E
  simp only [Core.satisfies,translate,existClause,Formula.realize_inf,unionReal,
    Formula.realize_relabel,Option.elim,env]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => ?_
  apply and_congr
  · unfold Names.check instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|j) <;> rfl
  apply iff_of_eq
  congr 1
  funext j
  rcases j with _|(_|(_|(_|j))) <;> rfl

private theorem unionAbsolute (tr : Core.transitiveClass Vmem V) (T U x : V) :
    UnionRead (rel V) T U x ↔ UnionRead Vmem T.val U.val x.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨s,hs,p,hp,v⟩ := (h ⟨z,tr _ _ hz x.property⟩).mp hz
      exact ⟨s.val,hs,p.val,hp,(valueIff tr T s p).mp v⟩
    rintro ⟨s,hs,p,hp,v⟩
    obtain ⟨sm,pm⟩ := valueMem tr (f := T) v
    exact (h ⟨z,tr _ _ hs sm⟩).mpr ⟨⟨s,sm⟩,hs,⟨p,pm⟩,hp,(valueIff tr T _ _).mpr v⟩
  intro h z
  constructor
  · intro hz
    obtain ⟨s,hs,p,hp,v⟩ := (h z.val).mp hz
    obtain ⟨sm,pm⟩ := valueMem tr (f := T) v
    exact ⟨⟨s,sm⟩,hs,⟨p,pm⟩,hp,(valueIff tr T _ _).mpr v⟩
  rintro ⟨s,hs,p,hp,v⟩
  exact (h z.val).mpr ⟨s.val,hs,p.val,hp,(valueIff tr T s p).mp v⟩

private theorem translatedTop [Nonempty V] (h : ground V) (N : Names.Codes)
    (l : Names.laws (rel V) N) (C : Atomic.Codes)
    {α : Type} (φ : Form (Option α)) (f : Form (Params (Option α)))
    (code : ∀ P R t : V, ∀ v, Core.satisfies (rel V) f (inputs P R t v) ↔
      FormulaTruth.F C (rel V) P R v (ForcingSyntax.parse φ) Fin.elim0 t)
    (U T P R t : V) (ep : P.val = full κ) (er : R.val = order P.val) (et : t.val = top)
    (v : α → ZFSet.{u}) (τ : α → V) (chk : ∀ j, checkName t.val (v j) (τ j).val)
    (x : V) (read : UnionRead Vmem T.val U.val x.val) :
    Core.satisfies (rel V) (translate N f) (env U T P R t τ) ↔
      AtTop V κ C φ (fun j => j.elim x.val v) := by
  obtain ⟨tr,z⟩ := groundZF V h
  have eq := (namesAgree (rel V) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y a ha => ⟨⟨a,tr _ _ ha y.property⟩,rfl⟩) z N l).2.1
  rw [translateReal]
  constructor
  · rintro ⟨b,hb,y,hy,yes⟩
    have e : b = x := Subtype.ext (ZFSet.ext fun i =>
      (((unionAbsolute tr T U b).mp hb) i).trans (read i).symm)
    subst b
    refine ⟨P,R,t,(fun j => j.elim y τ),ep,er,et,?_,(code ..).mp yes⟩
    rintro (_|j)
    · exact (eq ..).mp hy
    exact chk j
  rintro ⟨A,B,o,w,pa,rb,hto,cw,yes⟩
  have ea : A = P := Subtype.ext (pa.trans ep.symm)
  have eb : B = R := Subtype.ext (rb.trans ((congrArg order (congrArg Subtype.val ea)).trans er.symm))
  have eo : o = t := Subtype.ext (hto.trans et.symm)
  subst A B o
  refine ⟨x,(unionAbsolute tr T U x).mpr read,w none,(eq ..).mpr (cw none),?_⟩
  apply (code ..).mpr
  have ew : (fun j : Option α => j.elim (w none) τ) = w := by
    funext j
    cases j with
    | none => rfl
    | some j =>
      exact Subtype.ext (((ForceData.API.nameLaws.2.2.1 t.val).1 (v j)).unique (chk j) (cw (some j)))
  rw [ew]
  exact yes

private theorem filterTruth_iff {B : Data M} {U : ZFSet.{u}}
    (i : M ⊆ extension M B.P.val U) (hu : U ∈ extension M B.P.val U)
    {α : Type} (ψ : Form (Option α)) (v : α → M) :
    let X := extension M B.P.val U
    let _ : Nonempty X := ⟨⟨U,hu⟩⟩
    filterTruth M B U ψ v ↔
      Core.satisfies (rel X) ψ (fun j => j.elim ⟨U,hu⟩ (Set.inclusion i ∘ v)) := by
  intro X _
  refine ⟨?_,fun h => ⟨_,rfl,fun _ => rfl,h⟩⟩
  rintro ⟨w,e,h,t⟩
  have eq : w = fun j => j.elim (⟨U,hu⟩ : X) (Set.inclusion i ∘ v) := by
    funext j
    cases j with
    | none => exact Subtype.ext e
    | some j => exact Subtype.ext (h j)
  subst w
  exact t

/-- On every avoiding real the code of the joined affirmative conditions
agrees with the formula in the final model. -/
theorem agreement (ng : NewGround.Expected.newGround.{u}) [Nonempty M]
    (h : context M κ) (d : δ ∈ κ) (g : generic M (tail κ δ) (order (tail κ δ)) G)
    (i : M ⊆ extension M (tail κ δ) G) {o a : M}
    (ho : leastInductive (rel M) o) (ha : Two (rel M) a) {I : Ideal} {B : Data M}
    (pres : Presentation (rel M) o a I B) (comp : Complete (rel M) o a B)
    (cyl : Cylinders (rel M) o a I B)
    (corr : Correspondence I M o a B) (pos : forcing M B.P.val B.R.val B.one.val)
    {α : Type} (φ : Form (Option α)) (v : α → M) :
    let V := extension M (tail κ δ) G
    let _ : Nonempty V := ⟨Set.inclusion i o⟩
    ∃ c : Code M, Valid (rel M) o c ∧ Valid (rel V) (Set.inclusion i o) (promote i c) ∧
      ∀ x : V, Avoids I M o a x.val →
        (Core.satisfies (rel V) φ (fun j => j.elim x (Set.inclusion i ∘ v)) ↔
          Holds (rel V) (Set.inclusion i o) (promote i c) x) := by
  intro V _
  obtain ⟨tr,z⟩ := groundZF M h.1
  obtain ⟨hi,orders⟩ := Collapse.orders M κ h
  have fullPos : forcing M (full κ) (order (full κ)) top := orders _ hi fun _ hx => hx
  let P : M := ⟨_,fullPos.2.1⟩
  let R : M := ⟨_,fullPos.2.2.1⟩
  let t : M := ⟨top,tr _ _ fullPos.2.2.2.2.1 P.property⟩
  obtain ⟨N,laws⟩ := recognition.{u}
  have l := (laws (rel M) z).1
  have eq := (namesAgree (rel M) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y a ha => ⟨⟨a,tr _ _ ha y.property⟩,rfl⟩) z N l).2.1
  choose τ hτ using fun j => ((l.2.2.1 t).1 (v j)).exists
  have check := fun j => (eq ..).mp (hτ j)
  obtain ⟨C,hc⟩ := programs.{u}
  obtain ⟨f,code⟩ := ForceTruth.definability.{u} C φ
  obtain ⟨T,tab⟩ := cylinderTable h.1 ho cyl
  let args : Option (Params α) → M := fun j => j.elim T (inputs P R t τ)
  obtain ⟨c,valid,dec⟩ := filterDecisions pres comp corr pos (translate N f) args
  have m := (Forcing.preservation _ _ _ _ _ (tailForcing h d) g).1
  obtain ⟨vc,interpret⟩ := promoteInterpretation h.1 m i ho valid
  refine ⟨c,valid,vc,?_⟩
  intro x av
  obtain ⟨U,gu,rd,hx,ctx,possible⟩ := ng M κ δ G h d g o a ho ha I B pres comp corr pos x.val x.property av
  let X := extension M B.P.val U
  let _ : Nonempty X := ⟨⟨x.val,hx⟩⟩
  obtain ⟨_,j,hu,_⟩ := Forcing.preservation _ _ _ _ _ pos gu
  let up := Set.inclusion j
  let u : X := ⟨U,hu⟩
  let b : X := ⟨x.val,hx⟩
  have lift : (fun k : Vars α => k.elim u (up ∘ args)) =
      env u (up T) (up P) (up R) (up t) (up ∘ τ) := by
    funext k
    rcases k with _|(_|(_|(_|(_|k)))) <;> rfl
  have ft := filterTruth_iff (B := B) j hu (translate N f) args
  dsimp only at ft
  rw [interpret x,← dec U x.val gu rd,ft]
  rw [lift]
  have hz := (groundZF X ctx.1).2
  rw [translatedTop ctx.1 N (laws (rel X) hz).1 C φ f (code (rel X))
    u (up T) (up P) (up R) (up t) (κ := κ) rfl rfl rfl (Subtype.val ∘ v)
    (up ∘ τ) check b (tab U x.val av rd)]
  let w : Option α → V := fun k => k.elim x (Set.inclusion i ∘ v)
  have hw : ∀ k, (w k).val ∈ X := by
    rintro (_|k)
    · exact hx
    exact j (v k).property
  have same : (Subtype.val ∘ w) = fun k => k.elim b.val (Subtype.val ∘ v) := by
    funext k
    cases k <;> rfl
  exact (topTruth ctx possible C hc φ w hw).trans (by rw [same])

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private powerBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private omegaEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse

section Size
variable [Nonempty M] {k : M}
local notation "E" => rel M

private theorem powerStep (D : ChainCondition.Data M k) {A : M}
    (s : ChainCondition.Sm k A) (tr : ∀ x ∈ A.val, x ⊆ A.val) :
    ∃ B : M, ChainCondition.Sm k B ∧ A.val ⊆ B.val ∧
      (∀ x ∈ B.val, x ⊆ B.val) ∧ ∀ x : M, x.val ⊆ A.val → E x B := by
  obtain ⟨B,hB⟩ := power D.zf A
  have sub : A.val ⊆ B.val := fun x hx =>
    (hB ⟨x,D.down hx⟩).mpr fun _ h => tr x hx h
  refine ⟨B,powerBound D.zf D.ac (v := fun _ => k) (i := ()) D.lim s hB,sub,?_,
    fun x h => (hB x).mpr fun _ hy => h hy⟩
  intro x hx y hy
  exact sub ((hB ⟨x,D.down hx⟩).mp hx ⟨y,D.tr _ _ hy (D.down hx)⟩ hy)

/-- Even when the original circuits contain irrelevant unbounded junk,
their elementary covers all belong to a single small ground set. -/
theorem coverBound (D : ChainCondition.Data M k) {o a : M}
    (ho : leastInductive E o) (ha : Two E a) :
    ∃ A : M, ChainCondition.Sm k A ∧ (∀ U, OpenTable E o a U → E U A) ∧
      ∀ I f, GroundCodes.Cover E o a I f → E f A := by
  have eo : o = D.o := extSet D.zf fun i => ⟨ho.2 _ D.ho.1 i,D.ho.2 _ ho.1 i⟩
  subst o
  have small := D.belowSmall D.ok
  have tr : ∀ x ∈ D.o.val, x ⊆ D.o.val := fun x hx y hy =>
    (ordMember D.init.1 D.ok).1 ⟨x,D.down hx⟩ hx ⟨y,D.tr _ _ hy (D.down hx)⟩ hy
  obtain ⟨z,hz,b,hb,h⟩ := ha
  have az := closeZero D.zf ho.1 hz
  have aa := closeNext D.zf ho.1 (closeNext D.zf ho.1 az hb) h
  obtain ⟨B,sB,ob,tB,p⟩ := D.pairsSmall small tr
  obtain ⟨C,sC,bc,tC,c⟩ := powerStep D sB tB
  obtain ⟨L,sL,cl,tL,l⟩ := powerStep D sC tC
  have opens (U : M) (op : OpenTable E D.o a U) : E U L := by
    apply l
    intro x hx
    let X : M := ⟨x,D.down hx⟩
    obtain ⟨m,hm,seq⟩ := op X hx
    apply c X
    intro t ht
    let T : M := ⟨t,D.down (a := X) ht⟩
    obtain ⟨i,hi,j,e⟩ := seq.1.2 T ht
    have hj := seq.2 i j ⟨T,ht,e⟩
    have et : t = ZFSet.pair i.val j.val :=
      (ExternalGround.pairs ..).mp (((inclLift D.tr).pair ..).mp e)
    rw [et]
    exact p _ (tr _ hm hi) _ (tr _ aa hj)
  obtain ⟨R,sR,lr,trR,r⟩ := D.pairsSmall sL tL
  obtain ⟨A,sA,ra,_,mem⟩ := powerStep D sR trR
  refine ⟨A,sA,fun U op => ra (lr (opens U op)),?_⟩
  intro I f hf
  apply mem
  intro y hy
  let Y : M := ⟨y,D.down hy⟩
  obtain ⟨n,hn,U,pair⟩ := hf.1.2 Y hy
  have op := (hf.2 n hn U ⟨Y,hy,pair⟩).1
  have eq : y = ZFSet.pair n.val U.val :=
    (ExternalGround.pairs ..).mp (((inclLift D.tr).pair ..).mp pair)
  rw [eq]
  exact r _ (cl (bc (ob hn))) _ (opens U op)

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

theorem collapsedSmall (h : context M k.val) (d : δ ∈ k.val)
    (g : generic M (tail k.val δ) (order (tail k.val δ)) G)
    (i : M ⊆ extension M (tail k.val δ) G) {A : M} (small : ChainCondition.Sm k A) :
    Core.Forcing.atMostCountable (rel (extension M (tail k.val δ) G)) (Set.inclusion i A) := by
  obtain ⟨D⟩ := ChainCondition.getData (k := k) h
  obtain ⟨l,c,hl⟩ := small
  let cut : M := ⟨δ,D.down (a := k) d⟩
  obtain ⟨b,hb,lb,ob⟩ := D.larger hl D.ok
  obtain ⟨r,hr,br,dr⟩ := D.larger hb (b := cut) d
  have trans (a : M) (ha : isOrdSet E a) : a.val.IsTransitive :=
    fun x hx y hy => ha.1 ⟨x,D.down hx⟩ hx ⟨y,D.tr _ _ hy (D.down hx)⟩ hy
  have ord := ordMember D.init.1 hr
  have ro : r.val.IsOrdinal :=
    ⟨trans r ord,fun {_ _ w} h g l => trans ⟨w,D.down l⟩ (ordMember ord l) _ g h⟩
  have mem : r.val ∈ above k.val δ := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_sep.mpr ⟨hr,ro,fun _ e => br (ob (D.omegaSub e))⟩,
      fun e => ZFSet.mem_irrefl _ (dr e)⟩
  let _ := Core.interpret E
  have ha : above k.val δ ∈ M := sepIn D.tr D.zf ⟨_,(Collapse.orders M _ h).1⟩
    (fun x => x ∉ δ) (Core.mem none (some 0)).not ![cut] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]; rfl)
  obtain ⟨f,hf,fg,onto,_⟩ := Collapse.surjections M _ _ _ h ha
    (fun _ e => (ZFSet.mem_sep.mp e).1) g _ mem
  obtain ⟨j,gj,range,inj⟩ := (sizeInjections D.zf c.2.1).1
  let X := extension M (tail k.val δ) G
  let up := Set.inclusion i
  let _ : Nonempty X := ⟨up A⟩
  have m := (Forcing.preservation _ _ _ _ _ (tailForcing h d) g).1
  have z : modelsZF (rel X) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  let F : X := ⟨f,hf⟩
  have ex (x : X) (hx : rel X x (up A)) :
      ∃ n, rel X n (up D.o) ∧ ∃ y, graphValue (rel X) (up j) x y ∧ graphValue (rel X) F n y := by
    let a : M := ⟨x.val,D.down (a := A) hx⟩
    obtain ⟨y,hy⟩ := (gj.1.1 a).mp hx
    obtain ⟨n,hn⟩ := (onto y.val).mp (br (lb (range a y hy)))
    have no := D.omegaSub ((fg.1.1 n).mpr ⟨y.val,hn⟩)
    exact ⟨up ⟨n,D.down no⟩,no,up y,
      (valueIff m.2.1 (up j) x (up y)).mpr ((valueIff D.tr j a y).mp hy),
      (valueIff m.2.1 F _ _).mpr hn⟩
  let _ := Core.interpret (rel X)
  obtain ⟨q,hq,vq⟩ := Arithmetic.uniform z (m.2.2 _ (Set.mem_insert _ _)) (up A) (up D.o)
    (fun x n => ∃ y, graphValue (rel X) (up j) x y ∧ graphValue (rel X) F n y)
    (n := 2) (Core.exist (Core.eval (s3 0) v2 none ⊓ Core.eval (s3 1) v1 none)) ![up j,F]
    (by
      intro x n
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl) ex
  refine ⟨up D.o,omegaLift h.1 m i D.ho,q,hq,fun x n v => (vq x n v).1,?_⟩
  intro x y n vx vy
  obtain ⟨s,xs,ns⟩ := (vq x n vx).2
  obtain ⟨t,yt,nt⟩ := (vq y n vy).2
  have a := (valueIff m.2.1 F n s).mp ns
  have b := (valueIff m.2.1 F n t).mp nt
  have e : s = t := Subtype.ext ((fg.1.2 _ ((fg.1.1 _).mpr ⟨_,a⟩)).unique a b)
  subst t
  have ax := (valueIff m.2.1 (up j) x s).mp xs
  have ay := (valueIff m.2.1 (up j) y s).mp yt
  obtain ⟨xm,sm⟩ := valueMem D.tr (f := j) ax
  have ym := (valueMem D.tr (f := j) ay).1
  exact Subtype.ext (congrArg (fun t : M => t.val) (inj ⟨_,xm⟩ ⟨_,ym⟩ ⟨_,sm⟩
    ((valueIff D.tr j _ _).mpr ax) ((valueIff D.tr j _ _).mpr ay)))
end Size

open GroundSandwich GroundDyadic Core.Truth
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid
open private schedule restStart Pick Schedule tableReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundSandwich
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private subReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
open private insideReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
section Covers
variable {A : Type u} [Nonempty A] {E : A → A → Prop} {o a F : A}
local notation "s2" i:max => some (some i)
local notation "s5" i:max => some (s4 i)

omit [Nonempty A] in
private theorem emptyMass {z : A} (hz : voidSet E z) (o a n : A) :
    MassBound E o a z n := by
  intro k _
  have no : ∀ p, ¬ Copies E a n (fun t => finiteSeq E a k t ∧ Inside E z t) p := by
    rintro p ⟨_,_,_,⟨_,s,h,_⟩,_⟩
    exact hz s h
  exact ⟨z,fun x h => (no x h).elim,fun x _ _ h => (no x h).elim⟩

private theorem nullSum (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (ha : Two E a) (n : A) (hn : E n o) {p g b z : A} (nb : nextSet E n b)
    (hp : graphOn E p o) (s : Schedule E o p) (hz : voidSet E z)
    (start : graphValue E p z b) (hg : graphOn E g o)
    (bound : ∀ i U, graphValue E g i U → OpenTable E o a U ∧
      ∃ d, graphValue E p i d ∧ ∃ e, nextSet E d e ∧ MassBound E o a U e) :
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → (∃ i, E i o ∧ ∃ U, graphValue E g i U ∧ Inside E U x) →
        Inside E W x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have hb := closeNext Z ho.1 hn nb
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨f,hf,vf⟩ := graphOf Z o (fun _ y => y = z)
    (Core.eq none (s2 0)) ![z] (fun _ _ => by
      simp only [instanceRel,sat_eq,Option.elim]; rfl) (fun _ _ => ⟨z,rfl,fun _ h => h⟩)
  have pick : ∀ i U, graphValue E g i U → Pick E o a f p i U := by
    intro i U u
    obtain ⟨op,d,v,e,t,m⟩ := bound i U u
    have hi := (hg.1.1 i).mpr ⟨_,u⟩
    refine ⟨z,(vf i z).mpr ⟨hi,rfl⟩,d,v,e,t,op,D,U,fun x hx => (hD x).mp hx,op,m,?_⟩
    intro x hx
    refine ⟨fun h => (hz _ h).elim,?_,fun l _ => l⟩
    intro _
    obtain ⟨j,hj,_⟩ := ho.1.1
    obtain ⟨k,hk⟩ := (hx.1.1.1 j).mp hj
    obtain ⟨t,ht,l,_⟩ := digitPrefix Z ho hx hj hk
    exact ⟨t,(hD t).mpr ht,l⟩
  obtain ⟨k,hk,T,hT,t,tail⟩ := GroundOpenLimit.tailBound H ho ha hg
    (fun i _ U u => (bound i U u).1) hb
  obtain ⟨d,w,V,G,hV,hG,m,c⟩ := restStart H ho ha hp s hg pick
    (X := z) (by
      intro x _ i _ B v
      rw [((vf i B).mp v).2]
      exact id) hk hz
  have db := (hp.1.2 z (closeZero Z ho.1 hz)).unique w start
  subst d
  obtain ⟨W,hW,l,cov⟩ := unionBound H ho ha hn nb hT hG t m
  refine ⟨W,hW,l,?_⟩
  intro x hx hit
  apply cov x hx
  by_cases early : ∃ j, E j k ∧ ∃ U, graphValue E g j U ∧ Inside E U x
  · exact .inr ((c x hx).2 early (by rintro ⟨i,hi,_⟩; exact hz i hi) ((c x hx).1 (hz x)))
  exact .inl (tail x hx hit early)

private def nullForm {α : Type} (o a f : α) :=
  Core.functionGraph f o ⊓ Core.ball o (Core.univ
    ((Core.eval (s2 f) v1 none).imp
      (tableF (s2 o) (s2 a) none ⊓ massForm (s2 o) (s2 a) none v1)))

private theorem nullReal {α : Type} (v : α → A) (o a f : α) :
    Core.satisfies E (nullForm o a f) v ↔ GroundCodes.Cover E (v o) (v a) .null (v f) := by
  rw [nullForm,sat_inf]
  apply and_congr (graphFormulas E v f o o).2.2.1
  simp only [Core.ball,sat_all,sat_imp,memClause,sat_eval,sat_inf,tableReal,massReal,Option.elim]

private def nullRow (E : A → A → Prop) (o a F j p i U : A) :=
  OpenTable E o a U ∧ ∃ d, graphValue E p i d ∧ ∃ e, nextSet E d e ∧ MassBound E o a U e ∧
    ∀ f, E f F → graphValue E j f i → GroundCodes.Cover E o a .null f → graphValue E f e U

private theorem nullAt (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (ha : Two E a) {j : A} (inj : ∀ x y n, graphValue E j x n → graphValue E j y n → x = y)
    (n : A) (hn : E n o) :
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → (∃ f, E f F ∧ GroundCodes.Cover E o a .null f ∧
        (∃ i, E i o ∧ graphValue E j f i) ∧ Covered E o .null f x) → Inside E W x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨B,hB⟩ := power Z D
  obtain ⟨b,hb,nb⟩ := ho.1.2 n hn
  obtain ⟨p,hp,s,z,hz,start⟩ := schedule H ho hb
  obtain ⟨g,hg,v⟩ := Arithmetic.uniform Z (H _ (Set.mem_insert _ _)) o B (nullRow E o a F j p)
    (n := 5) (tableF (s2 0) (s2 1) none ⊓ Core.exist (Core.eval (s3 4) v2 none ⊓
      Core.exist (Core.successor v1 none ⊓ (massForm (s4 0) (s4 1) v2 none ⊓
        Core.ball (s4 2) ((Core.eval (s5 3) none (s4 none)).imp
          ((nullForm (s5 0) (s5 1) none).imp (Core.eval none v1 v3)))))))
    ![o,a,F,j,p] (by
      intro i U
      simp only [instanceRel,sat_inf,tableReal,sat_ex,sat_eval,Compiler.sat_succ,massReal,
        Core.ball,sat_all,sat_imp,memClause,nullReal,Option.elim,nullRow]
      rfl) (by
      intro i hi
      obtain ⟨d,hd,u,_⟩ := s i hi
      obtain ⟨e,he,t⟩ := ho.1.2 d hd
      by_cases h : ∃ f, E f F ∧ graphValue E j f i ∧ GroundCodes.Cover E o a .null f
      · obtain ⟨f,_,fi,cf⟩ := h
        obtain ⟨U,fu⟩ := (cf.1.1.1 e).mp he
        obtain ⟨op,m⟩ := cf.2 e he U fu
        refine ⟨U,(hB U).mpr (fun x hx => (hD x).mpr (op x hx)),op,d,u,e,t,m,?_⟩
        intro f' _ fi' _
        rwa [inj f' f i fi' fi]
      exact ⟨z,(hB z).mpr (fun x hx => (hz x hx).elim),fun x hx => (hz x hx).elim,
        d,u,e,t,emptyMass hz _ _ _,fun f hf fi cf => (h ⟨f,hf,fi,cf⟩).elim⟩)
  obtain ⟨W,op,m,cover⟩ := nullSum H ho ha n hn nb hp s hz start hg (by
    intro i U u
    obtain ⟨op,d,w,e,t,m,_⟩ := (v i U u).2
    exact ⟨op,d,w,e,t,m⟩)
  refine ⟨W,op,m,?_⟩
  rintro x hx ⟨f,hf,cf,⟨i,hi,fi⟩,hit⟩
  obtain ⟨U,u⟩ := (hg.1.1 i).mp hi
  obtain ⟨_,d,w,e,t,_,q⟩ := (v i U u).2
  obtain ⟨d',hd',w',_⟩ := s i hi
  have eq := (hp.1.2 _ hi).unique w' w
  subst d'
  exact cover x hx ⟨i,hi,U,u,hit e (closeNext Z ho.1 hd' t) U (q f hf fi cf)⟩

private def captures (E : A → A → Prop) (o a F j U : A) :=
  ∀ x, finiteSeq E a o x → (∃ f, E f F ∧ GroundCodes.Cover E o a .null f ∧
    (∃ i, E i o ∧ graphValue E j f i) ∧ Covered E o .null f x) → Inside E U x

private def capturesF {α : Type} (o a F j U : α) :=
  Core.univ ((seqForm (some a) (some o) none).imp
    ((Core.bex (some F) (nullForm (s2 o) (s2 a) none ⊓
      (Core.bex (s2 o) (Core.eval (s3 j) v1 none) ⊓
        Core.ball (s2 o) (Core.univ ((Core.eval v2 v1 none).imp (insideF none v3)))))).imp
      (insideF (some U) none)))

private theorem capturesReal {α : Type} (v : α → A) (o a F j U : α) :
    Core.satisfies E (capturesF o a F j U) v ↔ captures E (v o) (v a) (v F) (v j) (v U) := by
  simp only [capturesF,captures,sat_all,sat_imp,seqSpec,sat_bex,nullReal,sat_inf,
    sat_eval,Core.ball,memClause,insideReal,Option.elim,Covered]

private theorem nullAll (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (ha : Two E a) (cnt : injectsInto E F o) :
    ∃ g, GroundCodes.Cover E o a .null g ∧ ∀ x, finiteSeq E a o x →
      ∀ f, E f F → GroundCodes.Cover E o a .null f → Covered E o .null f x →
        Covered E o .null g x := by
  obtain ⟨j,hj,r,inj⟩ := cnt
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨B,hB⟩ := power Z D
  obtain ⟨g,hg,v⟩ := Arithmetic.uniform Z (H _ (Set.mem_insert _ _)) o B
    (fun n U => (OpenTable E o a U ∧ MassBound E o a U n) ∧ captures E o a F j U)
    (n := 4) ((tableF (s2 0) (s2 1) none ⊓ massForm (s2 0) (s2 1) none v1) ⊓
      capturesF (s2 0) (s2 1) (s2 2) (s2 3) none) ![o,a,F,j] (by
      intro n U
      simp only [instanceRel,sat_inf,tableReal,massReal,capturesReal,Option.elim]
      rfl) (by
      intro n hn
      obtain ⟨W,op,m,c⟩ := nullAt (F := F) H ho ha inj n hn
      exact ⟨W,(hB W).mpr (fun x hx => (hD x).mpr (op x hx)),⟨op,m⟩,c⟩)
  refine ⟨g,⟨hg,fun n _ U u => (v n U u).2.1⟩,?_⟩
  intro x hx f hf cf hit n _ U u
  obtain ⟨i,fi⟩ := (hj.1.1 _).mp hf
  exact (v n U u).2.2 x hx ⟨f,hf,cf,⟨i,r _ _ fi,fi⟩,hit⟩

private def denseForm {α : Type} (D U : α) :=
  Core.ball D (Core.bex (some D) (Core.subset v1 none ⊓ insideF (s2 U) none))

private theorem meagerAll (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (a : A) (cnt : injectsInto E F o) :
    ∃ g, GroundCodes.Cover E o a .meager g ∧ ∀ U, E U F → OpenTable E o a U →
      DenseTable E o a U → ∀ x, ¬ Inside E U x → Covered E o .meager g x := by
  obtain ⟨j,hj,r,inj⟩ := cnt
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨B,hB⟩ := power Z D
  have good : OpenTable E o a D ∧ DenseTable E o a D :=
    ⟨fun _ h => (hD _).mp h,fun t ht =>
      ⟨t,ht,fun _ h => h,t,(hD _).mpr ht,fun _ h => h⟩⟩
  obtain ⟨g,hg,v⟩ := Arithmetic.uniform Z (H _ (Set.mem_insert _ _)) o B
    (fun i U => (OpenTable E o a U ∧ DenseTable E o a U) ∧
      ∀ W, E W F → graphValue E j W i → OpenTable E o a W → DenseTable E o a W → W = U)
    (n := 5) ((tableF (s2 0) (s2 1) none ⊓ denseForm (s2 2) none) ⊓
      Core.ball (s2 3) ((Core.eval (s3 4) none v2).imp ((tableF (s3 0) (s3 1) none).imp
        ((denseForm (s3 2) none).imp (Core.eq none v1))))) ![o,a,D,F,j] (by
      intro i U
      simp only [instanceRel,sat_inf,tableReal,Core.ball,sat_all,sat_imp,memClause,
        sat_eval,sat_eq,Option.elim,denseForm,sat_bex,subReal,insideReal]
      change (OpenTable E o a U ∧ (∀ x, E x D → ∃ y, E y D ∧ incl E x y ∧ Inside E U y)) ∧
        (∀ W, E W F → graphValue E j W i → OpenTable E o a W →
          (∀ x, E x D → ∃ y, E y D ∧ incl E x y ∧ Inside E W y) → W = U) ↔ _
      simp only [hD,DenseTable,Word]) (by
      intro i _
      by_cases h : ∃ W, E W F ∧ graphValue E j W i ∧ OpenTable E o a W ∧ DenseTable E o a W
      · obtain ⟨W,_,wi,op,den⟩ := h
        exact ⟨W,(hB W).mpr (fun x hx => (hD x).mpr (op x hx)),⟨op,den⟩,
          fun U _ ui _ _ => inj U W i ui wi⟩
      exact ⟨D,(hB D).mpr (fun _ hx => hx),good,
        fun W hw wi op den => (h ⟨W,hw,wi,op,den⟩).elim⟩)
  refine ⟨g,⟨hg,fun i _ U u => (v i U u).2.1⟩,?_⟩
  intro U hu op den x miss
  obtain ⟨i,ui⟩ := (hj.1.1 _).mp hu
  have hi := r _ _ ui
  obtain ⟨W,w⟩ := (hg.1.1 _).mp hi
  have e := (v i W w).2.2 U hu ui op den
  subst W
  exact ⟨i,hi,U,w,miss⟩
end Covers

private theorem twoLift (tr : Core.transitiveClass Vmem M)
    (i : M ⊆ V) {a : M} (ha : Two (rel M) a) : Two (rel V) (Set.inclusion i a) := by
  obtain ⟨z,hz,b,hb,h⟩ := ha
  let up := Set.inclusion i
  have step (x y : M) (s : nextSet (rel M) x y) : nextSet (rel V) (up x) (up y) := by
    have n := nextUp tr s
    intro w
    exact (n w.val).trans (or_congr Iff.rfl ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)
  exact ⟨up z,fun w hw => voidUp tr hz w.val hw,up b,step _ _ hb,step _ _ h⟩

theorem exceptions [Nonempty M] (h : context M κ) (d : δ ∈ κ)
    (g : generic M (tail κ δ) (order (tail κ δ)) G)
    (i : M ⊆ extension M (tail κ δ) G) {o a : M}
    (ho : leastInductive (rel M) o) (ha : Two (rel M) a) (I : Ideal) :
    let V := extension M (tail κ δ) G
    let w := Set.inclusion i o
    let b := Set.inclusion i a
    ∃ f : V, GroundCodes.Cover (rel V) w b I f ∧
      ∀ x : V, finiteSeq (rel V) b w x → ¬ Avoids I M o a x.val → Covered (rel V) w I f x := by
  intro V w b
  let k : M := ⟨κ,h.2.choose⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) h
  obtain ⟨A,small,opens,all⟩ := coverBound D ho ha
  let _ : Nonempty V := ⟨w⟩
  let up := Set.inclusion i
  have base : SetTheory.transitiveModel Vmem M Core.ZFC := ⟨⟨o.val,o.property⟩,groundModel M h.1⟩
  have m := (Forcing.preservation _ _ _ _ _ (tailForcing h d) g).1
  have H : SetTheory.models (rel V) Core.ZFC := m.2.2
  have Z : modelsZF (rel V) := fun σ hs => H σ (Set.mem_insert_of_mem _ hs)
  have az : modelsZF Vmem.{u} := fun σ hs => ambientModels σ (Set.mem_insert_of_mem _ hs)
  have hw := omegaLift h.1 m i ho
  have hb := twoLift D.tr i ha
  obtain ⟨w',hw',inj⟩ := collapsedSmall (k := k) h d g i small
  have ew : w' = w := extSet Z fun j => ⟨hw'.2 _ hw.1 j,hw.2 _ hw'.1 j⟩
  subst w'
  have miss (x : V) (hx : finiteSeq (rel V) b w x) (bad : ¬ Avoids I M o a x.val) :
      ∃ f : M, GroundCodes.Cover (rel M) o a I f ∧ Covered Vmem o.val I f.val x.val := by
    have real : finiteSeq Vmem a.val o.val x.val := (finiteIff m.2.1 b w x).mp hx
    have notall := fun test => bad ⟨real,test⟩
    change ¬ ∀ c : Code M, Valid (rel M) o c → Small (rel M) o a I c →
      ¬ Holds Vmem o.val (liftCode c) x.val at notall
    push Not at notall
    obtain ⟨c,hc,⟨f,cf,contain⟩,hit⟩ := notall
    exact ⟨f,cf,(coverContainment ambientModels base ho hc cf).mp contain _ real hit⟩
  cases I with
  | null =>
    obtain ⟨f,cf,cover⟩ := nullAll H hw hb inj
    refine ⟨f,cf,?_⟩
    intro x hx bad
    obtain ⟨q,cq,hit⟩ := miss x hx bad
    have outer := (coverIff az D.tr D.zf ho ha .null q).mp cq
    exact cover x hx (up q) (all _ _ cq) ((coverIff az m.2.1 Z hw hb .null (up q)).mpr outer)
      ((coveredIff m.2.1 w .null (up q) x).mpr hit)
  | meager =>
    obtain ⟨f,cf,cover⟩ := meagerAll H hw b inj
    refine ⟨f,cf,?_⟩
    intro x hx bad
    obtain ⟨q,cq,n,hn,U,u,missed⟩ := miss x hx bad
    obtain ⟨nm,um⟩ := valueMem D.tr (f := q) u
    let N : M := ⟨n,nm⟩
    let T : M := ⟨U,um⟩
    have step := cq.2 N hn T ((valueIff D.tr q N T).mpr u)
    have outer := (coverIff az D.tr D.zf ho ha .meager q).mp cq
    have inner := (coverIff az m.2.1 Z hw hb .meager (up q)).mpr outer
    have den := inner.2 (up N) hn (up T) ((valueIff m.2.1 (up q) (up N) (up T)).mpr u)
    exact cover (up T) (opens _ step.1) den.1 den.2 x (mt (insideIff m.2.1 (up T) x).mp missed)

/-- For a fixed quotient, a single cover works for all formulas and all
ground parameter tuples. It covers both the nongeneric points and the
symmetric difference of each definable set with its Borel approximant. -/
theorem uniformRegularity (ng : NewGround.Expected.newGround.{u}) [Nonempty M]
    (h : context M κ) (d : δ ∈ κ) (g : generic M (tail κ δ) (order (tail κ δ)) G)
    (i : M ⊆ extension M (tail κ δ) G) {o a : M}
    (ho : leastInductive (rel M) o) (ha : Two (rel M) a) {I : Ideal} {B : Data M}
    (pres : Presentation (rel M) o a I B) (comp : Complete (rel M) o a B)
    (cyl : Cylinders (rel M) o a I B)
    (corr : Correspondence I M o a B) (pos : forcing M B.P.val B.R.val B.one.val) :
    let V := extension M (tail κ δ) G
    let w := Set.inclusion i o
    let b := Set.inclusion i a
    let _ : Nonempty V := ⟨w⟩
    ∃ f : V, GroundCodes.Cover (rel V) w b I f ∧
      (∀ x : V, finiteSeq (rel V) b w x → ¬ Avoids I M o a x.val → Covered (rel V) w I f x) ∧
      ∀ {α : Type} (φ : Form (Option α)) (v : α → M),
        ∃ c : Code M, Valid (rel M) o c ∧ Valid (rel V) w (promote i c) ∧
          ∀ x : V, finiteSeq (rel V) b w x →
            let agrees := Core.satisfies (rel V) φ (fun j => j.elim x (Set.inclusion i ∘ v)) ↔
              Holds (rel V) w (promote i c) x
            (Avoids I M o a x.val → agrees) ∧ (¬ agrees → Covered (rel V) w I f x) := by
  intro V w b _
  obtain ⟨f,hf,exc⟩ := exceptions h d g i ho ha I
  refine ⟨f,hf,exc,?_⟩
  intro α φ v
  obtain ⟨c,hc,vc,agree⟩ := agreement ng h d g i ho ha pres comp cyl corr pos φ v
  exact ⟨c,hc,vc,fun x hx => ⟨agree x,fun miss => exc x hx (mt (agree x) miss)⟩⟩

/-- Assembly for use when the quotient construction is available. -/
theorem decisionsOfBorelForcing (ng : NewGround.Expected.newGround.{u})
    (bf : BorelForcing.Expected.borelForcing.{u}) : Expected.decisions.{u} := by
  intro M _ κ δ G h d g V
  have i := (Forcing.preservation _ _ _ _ _ (tailForcing h d) g).2.1
  refine ⟨i,?_⟩
  intro o a ho ha n φ v I w b
  obtain ⟨B,p,pos,_,comp,cyl,corr⟩ := bf M h.1 o a ho ha I
  obtain ⟨f,hf,exc,approx⟩ := uniformRegularity ng h d g i ho ha p comp cyl corr pos
  obtain ⟨c,hc,vc,agree⟩ := approx φ v
  exact ⟨c,hc,vc,f,hf,fun x hx => ⟨exc x hx,(agree x hx).1⟩⟩

/-- Regularity in the tail extension for both the null and meager ideals. -/
theorem decisions : Expected.decisions.{u} :=
  decisionsOfBorelForcing NewGround.newGround BorelForcing.borelForcing

end PC2D1.FND06.SolovayDecisions
