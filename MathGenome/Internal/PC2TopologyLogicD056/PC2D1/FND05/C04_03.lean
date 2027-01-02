import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NoComputableModel
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_03
open EffectiveSyntax Enumeration Presentation Computable C04_01
noncomputable section

def lang : Language.{0,0} where
  Functions _ := Empty
  Relations n := PLift (n = 2)

def sig : Signature lang where
  fn := {
    num := fun _ => 0
    inj := by intro n a; cases a
    test := fun _ => 0
    comp := .const _
    exactArity := by
      intro c n
      change _ ↔ ∃ _ : Empty, 0 = c
      simp }
  rel := {
    num := fun _ => 0
    inj := by rintro n ⟨h⟩ ⟨k⟩ _; rfl
    test := fun c => bif c == 0 then 3 else 0
    comp := cond (Primrec.beq.to_comp.comp .id (.const 0)) (.const 3) (.const 0)
    exactArity := by
      intro c n
      change _ ↔ ∃ _ : PLift (n = 2), 0 = c
      cases c <;> simp }

def model : Presentation.Model lang where
  test := fun _ => true
  inhabited := ⟨0,rfl⟩
  interp := {
    funMap := fun g => nomatch g
    RelMap := fun g a =>
      let b := a ∘ Fin.cast g.down.symm
      (b 0).val ∈ WStage (b 0).val (b 1).val }

set_option maxHeartbeats 800000 in
theorem computableModel : isComputable sig model := by
  classical
  have ht : Computable model.test := .const true
  refine ⟨ht, (ordinary _).mp ?_⟩
  apply (diagrams sig (fun _ : Unit => ∅) (fun _ => model) ((ordinary _).mpr ht)).mpr
  let x : Args → ℕ := fun a => a.2.getD 0 0
  let y : Args → ℕ := fun a => a.2.getD 1 0
  have hx : Computable x := (Primrec.list_getD 0).to_comp.comp snd (const 0)
  have hy : Computable y := (Primrec.list_getD 0).to_comp.comp snd (const 1)
  let r : Args → Bool := fun a => decide (x a ∈ WStage (x a) (y a))
  have hr : Computable r :=
    EnumConversions.stagesProof.1.decide.to_comp.comp (hx.pair (hy.pair hx))
  refine ⟨fun _ _ => 0, fun _ => r, (ordinary _).mpr (.const 0),
    (ordinary _).mpr hr, fun _ => ⟨?_,?_⟩⟩
  · intro n g; cases g
  · rintro n ⟨rfl⟩ a
    unfold r
    rw [decide_eq_true_eq]
    simp only [x,y,args,List.ofFn_succ,List.ofFn_zero]
    exact Iff.rfl

def body (e : ℕ) : lang.BoundedFormula model.domain 1 :=
  .rel (l := 2) ⟨rfl⟩ ![.var (.inl ⟨e,rfl⟩), .var (.inr 0)]

def query (e : ℕ) := fc sig Subtype.val (body e).ex

theorem query_correct (e : ℕ) : query e ∈ elementary sig model ↔ e ∈ K := by
  let := model.interp
  have h : query e ∈ elementary sig model ↔ Formula.Realize (body e).ex id := by
    constructor
    · rintro ⟨p,hp,_,hr⟩
      have he : p = (body e).ex := fc_inj sig Subtype.val_injective hp
      exact he ▸ hr
    · intro hr
      exact ⟨_, rfl, by simp, hr⟩
  rw [h, Formula.Realize, BoundedFormula.realize_ex]
  change _ ↔ e ∈ W e
  rw [← (EnumConversions.stagesProof.2 e).2.2, Set.mem_iUnion]
  have hb (a : model.domain) :
      (body e).Realize id (Fin.snoc default a) ↔ e ∈ WStage e a.val := by
    change e ∈ WStage e ((Fin.snoc (α := fun _ : Fin 1 => model.domain) (default : Fin 0 → model.domain) a) (Fin.last 0)).val ↔ _
    rw [Fin.snoc_last]
  exact ⟨fun ⟨a,ha⟩ => ⟨_,(hb a).mp ha⟩, fun ⟨s,hs⟩ => ⟨⟨s,rfl⟩,(hb _).mpr hs⟩⟩

theorem query_computable : Computable query := by
  have mk (k : ℕ) {a b : ℕ → ℕ} (ha : Computable a) (hb : Computable b) :
      Computable (fun e => node k (a e) (b e)) :=
    node_pr.to_comp.comp ((const k).pair (ha.pair hb))
  change Computable (fun e => node 7 (node 8 0
    (node 7 (node 6 0 (node 0 (free e) (pack [bound 0]))) (node 4 0 0))) (node 4 0 0))
  exact mk 7 (mk 8 (const 0) (mk 7 (mk 6 (const 0)
    (mk 0 (mk 1 Computable.id (const 0)) (const _))) (const _))) (const _)

theorem failures : Spec.failures := by
  refine ⟨NoComputableModel.exampleTheory, lang, sig, model, computableModel, ?_⟩
  rintro ⟨b,hb,h⟩
  apply C02_02.diagonal.2.1
  refine ⟨b ∘ query,hb.comp query_computable,fun e => ?_⟩
  rw [← query_correct e]
  exact h (query e)

end
end PC2D1.FND05.C04_03
