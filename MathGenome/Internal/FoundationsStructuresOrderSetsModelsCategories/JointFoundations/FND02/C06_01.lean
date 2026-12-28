import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExternalGround
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Generics
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem genericThrough : Specs.JointFoundations.FND02.genericThrough_type.{u} := by
  intro M inst P R o p _ h hp
  let D := {d : ↥M | dense Vmem P R d.val}
  have hc := (Set.to_countable D).image (fun d : ↥M => d.val.toSet)
  obtain ⟨A, sub, pg, up, dir, meet⟩ := Forcing.countableDenseFilter P.toSet
    (stronger Vmem R) h.1.1.2.2.1 (fun x hx y hy z hz => h.1.1.2.2.2 x y z hx hy hz)
    _ hc (by
      rintro _ ⟨d, hd, rfl⟩
      exact ⟨fun {x} hx => hd.1 x hx, hd.2⟩) p hp
  obtain ⟨G, _, rfl⟩ := (ExternalGround.subsets P A).mp sub
  exact ⟨G, ⟨⟨fun _ hx => sub hx, ⟨p,pg⟩, up, dir⟩,
    fun d dm hd => meet _ ⟨⟨d,dm⟩,hd,rfl⟩⟩, pg⟩

namespace ExtensionProof
open private graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

private theorem ambient : modelsZF (M := ZFSet.{u}) Vmem := by
  let _ := Core.interpret (fun x y : ZFSet.{u} => x ∈ y)
  let _ : ZFSet.{u} ⊨ Core.ZFC := ambientZFC
  intro σ hσ
  exact Theory.realize_sentence_of_mem Core.ZFC (Set.mem_insert_of_mem _ hσ)
    (M := ZFSet.{u})

-- A countermodel can be taken in the universe used by the name codes.
private theorem consequence (s : L.Sentence)
    (h : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      modelsZF E → Core.satisfies E s default) : Core.entails Core.ZF s := by
  apply (Theory.models_iff_not_satisfiable s).mpr
  intro bad
  obtain ⟨A⟩ := (con_iff_model.{u+1} _).mp ((con_iff_satisfiable _).mpr bad)
  let I : L.Structure A := inferInstance
  let E := fun x y : A => I.RelMap symbol ![x,y]
  have e : Core.interpret E = I := by
    apply Structure.ext
    · funext n f
      exact nomatch f
    · funext n r v
      obtain ⟨rfl⟩ := r
      change I.RelMap symbol ![v 0,v 1] = I.RelMap symbol v
      congr 1
      funext i
      fin_cases i <;> rfl
  have eqv (q : L.Sentence) : Core.satisfies E q default ↔ A ⊨ q := by
    unfold Core.satisfies
    rw [e]
    rfl
  have hm : A ⊨ s := (eqv s).mp (h E fun q hq => (eqv q).mpr
    (Theory.realize_sentence_of_mem (Core.ZF ∪ {s.not}) (Set.mem_union_left _ hq)))
  exact (Sentence.realize_not A).mp
    (Theory.realize_sentence_of_mem (Core.ZF ∪ {s.not})
      (Set.mem_union_right _ (Set.mem_singleton _))) hm

variable {C : Core.Names.Codes}

-- Bound ordinal values directly by absolute name ranks.
private theorem ordBound (l : laws (M := ZFSet.{u}) Vmem C) (G y : ZFSet.{u}) :
    isOrdSet Vmem y → ∀ x r, val Vmem C G x y → nameRank Vmem C x r →
      y ∈ r ∨ y = r := by
  induction y using ZFSet.inductionOn with
  | _ y ih =>
    intro hy x r hv hr
    have rk := l.2.2.2.2.2
    have rr := rk.2 x r hr
    apply (ordinalComparison Vmem ambient y r hy rr.1).2.2.2.1.mp
    intro t ht
    obtain ⟨s,⟨p,_,k⟩,v⟩ := ((l.2.2.2.2.1 G).2 x y hv t).mp ht
    obtain ⟨b,hb,_⟩ := rk.1 s
    exact (rr.2 t).mpr ⟨s,⟨p,k⟩,b,hb,ih t ht (ordMember hy ht) s b v hb⟩

private theorem buildExtension (l : laws (M := ZFSet.{u}) Vmem C)
    (ev : evaluations (M := ZFSet.{u}) Vmem C)
    (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M)
    (m : laws (inner Vmem M) C) (abs : absolute Vmem C M) :
    Specs.JointFoundations.FND02.extensionFacts C M := by
  intro P R o G pm _ pos filt
  let i : ↥M := ⟨o,tr P pm o pos.2.1⟩
  let T := {x : ↥M // name Vmem C P x.val}
  have vt := (l.2.2.2.2.1 G).1
  let f := fun x : T => (vt x.val.val).exists.choose
  have vf (x : T) : val Vmem C G x.val.val (f x) := (vt x.val.val).exists.choose_spec
  let N := ZFSet.range f
  have memN (y : ZFSet.{u}) : y ∈ N ↔ ∃ x ∈ M, name Vmem C P x ∧ val Vmem C G x y := by
    rw [show N = ZFSet.range f from rfl, ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.val.property,x.property,vf x⟩
    · rintro ⟨x,hx,n,v⟩
      let t : T := ⟨⟨x,hx⟩,n⟩
      exact ⟨t,(vt x).unique (vf t) v⟩
  have evals := ev.2.2.1 P R o G pos filt
  have sub : M ⊆ N := by
    intro x hx
    let a : ↥M := ⟨x,hx⟩
    obtain ⟨y,h,_⟩ := (m.2.2.1 i).1 a
    have ck := (abs.2.1 i a y).mp h
    exact (memN x).mpr ⟨_,y.property,ev.1 P o pos.2.1 x y.val ck,evals.1 x y.val ck⟩
  refine ⟨N,memN,?_,sub,?_,?_⟩
  · intro y hy t ht
    obtain ⟨x,xm,n,v⟩ := (memN y).mp hy
    obtain ⟨s,⟨p,_,k⟩,vs⟩ := ((l.2.2.2.2.1 G).2 x y v t).mp ht
    obtain ⟨sm,_⟩ := graphDown tr (x := ⟨x,xm⟩) k
    obtain ⟨z,hz,kz⟩ := k
    obtain ⟨a,na,b,_,ka⟩ := (l.2.1 P x).mp n z hz
    have e := ((pairEquality Vmem ambient s p a b z z kz ka).mp rfl).1
    exact (memN t).mpr ⟨s,sm,e.symm ▸ na,vs⟩
  · let a : ↥M := ⟨P,pm⟩
    obtain ⟨y,h,_⟩ := (m.2.2.2.1 i).1 a
    have g := (abs.2.2.1 i a y).mp h
    exact (memN G).mpr ⟨_,y.property,ev.2.1 P o pos.2.1 y.val g,evals.2 y.val g⟩
  · intro y hy
    refine ⟨fun hn => ?_,fun hm => sub hm⟩
    obtain ⟨x,xm,_,v⟩ := (memN y).mp hn
    let a : ↥M := ⟨x,xm⟩
    obtain ⟨r,h,_⟩ := m.2.2.2.2.2.1 a
    have hr := (abs.2.2.2.2 a r).mp h
    exact (ordBound l G y hy x r.val v hr).elim (tr _ r.property y)
      (fun e => e.symm ▸ r.property)

end ExtensionProof
open ExtensionProof

theorem forcingExtension : Specs.JointFoundations.FND02.forcingExtension_type.{u} := by
  obtain ⟨C,s,h⟩ := names.{u+1}
  have hs : Core.entails Core.ZF s := by
    apply consequence.{u}
    intro A _ E H
    exact (h E).1.mpr ⟨((h E).2 H).1,fun a b => (pairExists E H a b).exists⟩
  obtain ⟨S,sz,ss⟩ := finite_consequence Core.ZF s hs
  obtain ⟨l,ev,transfer⟩ := (h (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  refine ⟨C,S,l,sz,?_⟩
  intro M _ tr
  suffices k : (∀ σ ∈ S, Core.satisfies (inner Vmem M) σ default) →
      Specs.JointFoundations.FND02.extensionFacts C M from
    ⟨fun H => k fun σ hσ => H σ (sz hσ),k⟩
  intro H
  let _ := Core.interpret (inner Vmem M)
  let _ : ↥M ⊨ (S : L.Theory) := Theory.Model.mk fun σ hσ => H σ hσ
  have sm : Core.satisfies (inner Vmem M) s default :=
    entailsAt (S : L.Theory) s (default : Empty → ↥M) ss
  exact buildExtension l ev M tr (((h _).1.mp sm).1) (transfer M tr sm)

end JointFoundations.FND02
