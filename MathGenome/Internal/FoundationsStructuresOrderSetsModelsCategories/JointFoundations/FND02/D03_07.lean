import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_07
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CohenSymmetry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CountableChoiceInjection
import Batteries.Tactic.OpenPrivate

universe w u
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.D03_07
open Core Core.Names Core.Forcing Core.Reduction Core.Symmetry Core.CohenSymmetry
open Specs.JointFoundations.FND02.D03_07
open private nameExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
open private childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private hull collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

private theorem failures {A : Type w} [Nonempty A] {E : A → A → Prop}
    (H : modelsZF E) {o Y} (r : result E o Y) :
    (¬ Core.satisfies E Core.countableChoiceAx default) ∧ (¬ Core.satisfies E Core.choiceAx default) := by
  have inf : infiniteSet E o Y := by
    rintro ⟨n,hn,f,⟨⟨g,_⟩,j⟩,rg⟩
    have h := sizeInjections H (a := n) (b := Y) ⟨f,g,rg,j⟩
    exact r.2.2.1 ⟨n,hn,cantorBernstein E H Y n h.2 h.1⟩
  have no : ¬ Core.satisfies E Core.countableChoiceAx default := by
    intro cc
    obtain ⟨f,⟨g,v⟩,j⟩ := countableChoiceInjection E H cc o r.1 Y inf
    exact r.2.2.2 ⟨f,g,v,j⟩
  exact ⟨no,fun ac => no (dcImpliesCountableChoice E H (acImpliesDC E H ac))⟩

-- Compare both actions on the same tree. No agreement is needed off the names.
private theorem hsAgree {A : Type w} [Nonempty A] {E : A → A → Prop}
    (H : modelsZF E) (wf : WellFounded E) {N : Names.Codes} (law : laws E N)
    {P D : A} (F : A) {c d : ClassRec.Rel 1}
    (l : ∀ f, E f D → translates E P P (graphValue E f) (trName E c f))
    (r : ∀ f, E f D → translates E P P (graphValue E f) (trName E d f))
    (x : A) : HS E c P D F x ↔ HS E d P D F x := by
  have rk := law.2.2.2.2.2
  have aux (a : A) : ∀ t, nameRank E N t a → isName E P t →
      (∀ f, E f D → ∀ y, trName E c f t y ↔ trName E d f t y) ∧
      (HS E c P D F t ↔ HS E d P D F t) := by
    induction a using wf.induction with
    | h a ih =>
      intro t ht nt
      have child (s p) (i : graphValue E t s p) :=
        ih _ ((rk.2 t a ht).2 _ |>.mpr ⟨s,⟨p,i⟩,_,(rk.1 s).exists.choose_spec,.inr rfl⟩)
          s (rk.1 s).exists.choose_spec (childName H nt i).1
      have act (f) (hf : E f D) (y) : trName E c f t y ↔ trName E d f t y := by
        obtain ⟨u,hu,_⟩ := (l f hf).1 t
        obtain ⟨v,hv,_⟩ := (r f hf).1 t
        obtain ⟨nu,lu⟩ := (l f hf).2 t u nt hu
        obtain ⟨nv,lv⟩ := (r f hf).2 t v nt hv
        have eq : u = v := by
          apply nameExt H nu nv
          intro z b
          rw [lu,lv]
          exact exists_congr fun s => exists_congr fun p => and_congr_right fun i =>
            and_congr ((child s p i).1 f hf z) Iff.rfl
        subst v
        exact ⟨fun k => ((l f hf).1 t).unique hu k ▸ hv,
          fun k => ((r f hf).1 t).unique hv k ▸ hu⟩
      refine ⟨act,?_⟩
      rw [Symmetry.unfoldHS H c,Symmetry.unfoldHS H d]
      refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun s =>
        forall_congr' fun p => forall_congr' fun i => (child s p i).2))
      exact exists_congr fun U => and_congr Iff.rfl (forall_congr' fun f =>
        iff_congr Iff.rfl (and_congr_right fun hf => act f hf t))
  have eq (n : isName E P x) := (aux _ x (rk.1 x).exists.choose_spec n).2
  exact ⟨fun h => (eq h.1).mp h, fun h => (eq h.1).mpr h⟩

set_option maxHeartbeats 1200000 in
theorem symmetricExtensions : symmetricExtensions_type.{u} := by
  have actual := SymmetricModel.actual.{u}
  refine ⟨actual,?_⟩
  obtain ⟨_,C,c,J,N,ln,h⟩ := actual
  obtain ⟨_,K,d,_,_,S,lk,sub,_,_,k⟩ := CohenSymmetry.forcing.{u}
  refine ⟨K,d,lk,?_⟩
  intro M ne tr H ac
  have sat : ∀ σ ∈ S, Core.satisfies (B M) σ default := by
    intro σ hs
    rcases sub hs with e|m
    · subst σ
      exact ac
    exact H σ m
  obtain ⟨law,ex,test⟩ := k M tr sat
  refine ⟨ex,?_⟩
  intro o z a b X B' P R setupM
  obtain ⟨pos,_,D,F,y,w,builtM,_,_,_,gen⟩ := test o z a b X B' P R setupM
  refine ⟨pos,D,F,y,builtM,law,?_⟩
  intro G g
  obtain ⟨facts,ext⟩ := h M tr H P R z D F builtM.2.2.1
  obtain ⟨V,U,sv,su,tv,inc,subV,ords,nv,zf⟩ := ext G g
  obtain ⟨W,sw,i,Y,io,ev,res,cols,_⟩ := gen G g
  have wf : WellFounded (B M) := InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf
  have e : V = W := by
    apply ZFSet.ext
    intro t
    rw [sv,sw]
    exact exists_congr fun x => and_congr
      (hsAgree H wf law F facts.2.2.1 builtM.2.2.2.2.1 x)
      ⟨Preservation.changeVal ln lk G t x.val,Preservation.changeVal lk ln G t x.val⟩
  subst V
  have fail := failures zf res
  exact ⟨W,U,sw,Preservation.changeExt ln lk su,tv,inc,subV,ords,nv,zf,
    fail.1,fail.2,i,Y,io,ev,res,cols⟩

-- Lean's ambient ZFSet satisfies ZFC. Collapse a countable elementary
-- substructure of that structure, so every standard instance transfers.
private theorem groundExists :
    ∃ M : ZFSet.{0}, ∃ _ : Nonempty ↥M, Countable ↥M ∧ transSet Vmem M ∧
      modelsZF (B M) ∧ Core.satisfies (B M) Core.choiceAx default := by
  let := Core.interpret (fun x y : ZFSet.{0} => x ∈ y)
  let : ZFSet.{0} ⊨ Core.ZFC := ambientZFC
  obtain ⟨H,hc,hn,_⟩ := hull (fun _ : Unit => (∅ : ZFSet.{0}))
  let r : H → H → Prop := fun x y => x.val ∈ y.val
  have ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    apply (extensionalitySemantics r).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    apply (extensionalitySemantics Vmem).mpr
    intro x y h
    exact ZFSet.ext h
  obtain ⟨M,tr,e,he⟩ := collapse r (InvImage.wf (fun x : H => x.val) ZFSet.mem_wf) ext
  let : Nonempty ↥M := hn.map e
  let := Core.interpret (B M)
  let iso : H ≃[L] ↥M := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := fun R v => he (v (Fin.cast R.down.symm 0)) (v (Fin.cast R.down.symm 1)) }
  have sat (σ : L.Sentence) (hσ : σ ∈ Core.ZFC) : Core.satisfies (B M) σ default := by
    apply (StrongHomClass.realize_formula iso.symm σ (v := default)).mp
    apply (H.subtype.map_formula σ (e.symm ∘ (default : Empty → ↥M))).mp
    rw [Unique.eq_default (H.subtype ∘ (e.symm ∘ (default : Empty → ↥M)))]
    exact Theory.realize_sentence_of_mem Core.ZFC hσ (M := ZFSet.{0})
  exact ⟨M,inferInstance,e.symm.injective.countable,tr,
    fun σ hσ => sat σ (.inr hσ),sat _ (.inl rfl)⟩

theorem consistency : consistency_type := by
  intro _
  obtain ⟨M,ne,ct,tr,H,ac⟩ := groundExists
  obtain ⟨_,_,_,go⟩ := symmetricExtensions.{0}.2
  obtain ⟨⟨o,z,a,b,X,B',P,R,s⟩,ex⟩ := go M tr H ac
  obtain ⟨pos,D,F,y,_,_,gen⟩ := ex o z a b X B' P R s
  obtain ⟨G,g,_⟩ := genericThrough M P.val R.val z.val z.val P.property pos pos.2.1
  obtain ⟨W,_,_,_,_,_,_,_,nw,zf,no,_⟩ := gen G g
  let := Core.interpret (B W)
  apply (con_iff_satisfiable _).mpr
  have : ↥W ⊨ (insert Core.countableChoiceAx.not Core.ZF : L.Theory) := by
    constructor
    intro σ hσ
    rcases hσ with rfl|h
    · exact Formula.realize_not.mpr no
    exact zf σ h
  exact Theory.Model.isSatisfiable ↥W

end JointFoundations.FND02.D03_07
