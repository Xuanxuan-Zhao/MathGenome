import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_01
import Batteries.Tactic.OpenPrivate
import Mathlib.ModelTheory.Skolem

universe u
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.LocalTest
open Core Core.Names Core.Forcing
open Specs.JointFoundations.FND02.LocalTest
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

private theorem collapse {A : Type (u+1)} [Countable A] (r : A → A → Prop)
    (wf : WellFounded r) (ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    ∃ N : ZFSet.{u}, transSet Vmem N ∧ ∃ e : A ≃ ↥N, ∀ x y, (e x).val ∈ (e y).val ↔ r x y := by
  let f : A → ZFSet.{u} := wf.fix fun x g =>
    ZFSet.range (fun z : {z // r z x} => g z.val z.property)
  have law (x : A) (a : ZFSet.{u}) : a ∈ f x ↔ ∃ y, r y x ∧ f y = a := by
    conv_lhs => unfold f; rw [WellFounded.fix_eq]
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩, fun ⟨y,h,k⟩ => ⟨⟨y,h⟩,k⟩⟩
  have inj : Function.Injective f := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro y eq
      apply ext
      intro z
      constructor
      · intro hz
        have h := (law x (f z)).mpr ⟨z,hz,rfl⟩
        rw [eq] at h
        obtain ⟨w,hw,k⟩ := (law y _).mp h
        exact (ih z hz k.symm).symm ▸ hw
      · intro hz
        have h := (law y (f z)).mpr ⟨z,hz,rfl⟩
        rw [← eq] at h
        obtain ⟨w,hw,k⟩ := (law x _).mp h
        exact ih w hw k ▸ hw
  let g : A → ↥(ZFSet.range f) := fun x => ⟨f x,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩
  have sur : Function.Surjective g := by
    intro a
    obtain ⟨x,h⟩ := ZFSet.mem_range.mp a.property
    exact ⟨x,Subtype.ext h⟩
  refine ⟨ZFSet.range f,?_,Equiv.ofBijective g ⟨fun _ _ h => inj (congrArg Subtype.val h),sur⟩,?_⟩
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp ha
    obtain ⟨y,_,h⟩ := (law x b).mp hb
    exact ZFSet.mem_range.mpr ⟨y,h⟩
  · intro x y
    change f x ∈ f y ↔ _
    rw [law]
    exact ⟨fun ⟨z,h,k⟩ => inj k ▸ h, fun h => ⟨x,h,rfl⟩⟩

private theorem hull {M : Type (u+1)} [Nonempty M] [L.Structure M]
    {α : Type} [Countable α] (a : α → M) :
    ∃ H : L.ElementarySubstructure M, Countable H ∧ Nonempty H ∧ ∀ i, a i ∈ H := by
  let : Countable L.Symbols := by
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, PLift (n = 2)))
    infer_instance
  let : Countable (Σ n, (L.sum L.skolem₁).Functions n) :=
    Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
      (max_le le_rfl Cardinal.mk_le_aleph0))
  let x := Classical.arbitrary M
  let s := insert x (Set.range a)
  let D := Substructure.closure (L.sum L.skolem₁) s
  have sub : s ⊆ D := Substructure.subset_closure
  exact ⟨D.elementarySkolem₁Reduct, (Set.countable_range a |>.insert x).substructure_closure _,
    ⟨⟨x,sub (Set.mem_insert x _)⟩⟩, fun i => sub (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩

theorem setTransfer : setTransfer_type.{u} := by
  intro M ne tr S hs α ct a
  let := Core.interpret (B M)
  obtain ⟨H,hc,hn,ha⟩ := hull a
  let r : H → H → Prop := fun x y => x.val.val ∈ y.val.val
  have ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    apply (extensionalitySemantics r).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    apply (extensionalitySemantics (B M)).mpr
    intro x y h
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => (h ⟨z,tr _ x.property z hz⟩).mp hz,
      fun hz => (h ⟨z,tr _ y.property z hz⟩).mpr hz⟩
  obtain ⟨N,tn,e,he⟩ := collapse r (InvImage.wf (fun x : H => x.val.val) ZFSet.mem_wf) ext
  let := Core.interpret (B N)
  let iso : H ≃[L] ↥N := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := fun R v => he (v (Fin.cast R.down.symm 0)) (v (Fin.cast R.down.symm 1)) }
  let j : ↥N → ↥M := H.subtype ∘ e.symm
  have agr {β : Type} (φ : Form β) (v : β → ↥N) :
      Core.truth (B N) φ v ↔ Core.truth (B M) φ (j ∘ v) :=
    (StrongHomClass.realize_formula iso.symm φ (v := v)).symm.trans
      (H.subtype.map_formula φ (e.symm ∘ v)).symm
  have : Countable ↥N := e.symm.injective.countable
  refine ⟨N,⟨hn.map e,tn,inferInstance,?_,genericThrough N⟩,j,
    fun i => e ⟨a i,ha i⟩,H.subtype.injective.comp e.symm.injective,?_,@agr⟩
  · intro σ hσ
    apply (agr σ default).mpr
    rw [Unique.eq_default (j ∘ (default : Empty → ↥N))]
    exact hs σ hσ
  · funext i
    change (e.symm (e (⟨a i,ha i⟩ : H))).val = _
    rw [e.symm_apply_apply]

private def asTuple (σ : L.Sentence) : Σ n, TupleForm n :=
  ⟨0, Formula.relabel Empty.elim σ⟩

private theorem sentence {A : Type*} (r : A → A → Prop) (σ : L.Sentence) (v : Fin 0 → A) :
    Core.truth r (asTuple σ).2 v ↔ Core.truth r σ default := by
  let := Core.interpret r
  unfold Core.truth asTuple
  exact Formula.realize_relabel.trans (by rw [Unique.eq_default (v ∘ (Empty.elim : Empty → Fin 0))])

open ExtensionProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

theorem classTransfer : classTransfer_type.{u} := by
  classical
  intro S hs Φ α ct a
  obtain ⟨r,q,h⟩ := finiteReflection.{u+1}.2
  obtain ⟨hier,refl⟩ := h Vmem ambient Fin.elim0
  let A := ZFSet.range a
  obtain ⟨γ,d,hd,_⟩ := hier.2.2.2.2 A
  obtain ⟨η,M,_,_,stage,ne,sub,agree,_⟩ :=
    refl (Φ ++ S.toList.map asTuple) γ ((Reflection.ordIff Vmem γ).mpr (hier.2.1 _ _ hd)) A
  have : Nonempty ↥M := by
    by_contra hn
    exact ne fun x hx => hn ⟨⟨x,hx⟩⟩
  have facts (σ) (hσ : σ ∈ S) : Core.truth (B M) σ default := by
    have hh : asTuple σ ∈ Φ ++ S.toList.map asTuple :=
      List.mem_append_right _ (List.mem_map.mpr ⟨σ,Finset.mem_toList.mpr hσ,rfl⟩)
    apply (sentence (B M) σ Fin.elim0).mp
    apply (agree 0 (asTuple σ).2 hh Fin.elim0).mp
    apply (sentence Vmem σ _).mpr
    exact (show ∀ v, Core.truth Vmem σ (v : Empty → ZFSet.{u}) from fun v =>
      (Subsingleton.elim (default : Empty → ZFSet.{u}) v) ▸ hs σ hσ) _
  let c : α → ↥M := fun i => ⟨a i,sub _ (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩
  obtain ⟨N,g,j,b,inj,e,k⟩ := setTransfer M (hier.2.2.2.1 _ _ stage).1 S facts c
  refine ⟨N,g,Subtype.val ∘ j,b,Subtype.val_injective.comp inj,?_,?_,?_⟩
  · rw [Function.comp_assoc,e]
    rfl
  · intro x y
    exact k (Core.mem true false) (fun i => if i then x else y)
  · intro n φ hφ v
    exact (k φ v).trans (agree n φ (List.mem_append_left _ hφ) (j ∘ v)).symm

theorem liftTest : liftTest_type.{u} := by
  intro S n φ test
  constructor
  · intro M ne tr hs v
    obtain ⟨N,g,j,b,_,e,k⟩ := setTransfer M tr S hs v
    rw [← e]
    exact (k φ b).mp (test N g b)
  · intro hs v
    obtain ⟨N,g,j,b,_,e,_,k⟩ := classTransfer S hs [⟨n,φ⟩] v
    rw [← e]
    exact (k n φ (by simp) b).mp (test N g b)

end JointFoundations.FND02.LocalTest
