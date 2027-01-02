import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_08
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_05
namespace PC2D1.FND06.C06_08
open GameRules C06_01
open PC2D1.FND05.SequenceTrees (Baire body initial length_initial)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree
open private open_by_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01

private theorem retract (S : PlayTree ℕ) (r : [] ∈ S.val) (h : Pruned S) :
    ∃ f : Baire → body S, (∀ x : body S, f x = x) ∧ Continuous f := by
  obtain ⟨x,hx,_⟩ := C06_01.extend h r
  have closed : IsClosed (body S) := by
    apply isOpen_compl_iff.mp
    apply open_by_initial
    intro y hy
    change ¬ ∀ n, initial y n ∈ S.val at hy
    obtain ⟨n,hn⟩ := not_forall.mp hy
    exact ⟨n,fun z e hz => hn (e ▸ hz n)⟩
  obtain ⟨f,hf,_,hc⟩ := PiNat.exists_retraction_subtype_of_isClosed closed ⟨x,hx⟩
  exact ⟨f,hf,hc⟩

private theorem respond {A : Set Baire} {p : Player} {S : PlayTree ℕ}
    (hs : Strategy (full A) p S) :
    ∃ f : Baire → Baire, Continuous f ∧ ∀ x, f x ∈ body S ∧
      ∀ n, turn (initial (f x) n) ≠ p → f x n = x (n / 2) := by
  have play (x : Baire) : ∃ z ∈ body S,
      ∀ n, turn (initial z n) ≠ p → z n = x (n / 2) := by
    let g := fun s : List ℕ => x (s.length / 2)
    have ex : ∃ z ∈ body S, z ∈ body (follows (other p) g) := by
      cases p with
      | I =>
        obtain ⟨z,⟨a,b⟩,_⟩ := interaction _ _ _ hs (follows_strategy A .II g)
        exact ⟨z,a,b⟩
      | II =>
        obtain ⟨z,⟨a,b⟩,_⟩ := interaction _ _ _ (follows_strategy A .I g) hs
        exact ⟨z,b,a⟩
    obtain ⟨z,hz,hg⟩ := ex
    refine ⟨z,hz,fun n hn => ?_⟩
    have he : turn (initial z n) = other p := by
      cases p <;> cases e : turn (initial z n) <;> simp_all only [other, ne_eq, not_true_eq_false]
    have H := hg (n+1)
    rw [snoc] at H
    simpa [g] using H _ _ (List.prefix_refl _) he
  choose f hf hm using play
  refine ⟨f,?_,fun x => ⟨hf x,hm x⟩⟩
  have dep (x y : Baire) (n : ℕ) (e : initial y (n+1) = initial x (n+1)) :
      f y n = f x n := by
    unfold initial at e
    rw [List.ofFn_inj] at e
    suffices ∀ i ≤ n, f y i = f x i from this n le_rfl
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have eq : initial (f y) i = initial (f x) i :=
        congrArg List.ofFn (funext fun j : Fin i => ih j.val j.isLt (by omega))
      by_cases hp : turn (initial (f x) i) = p
      · have a := hf x (i+1)
        have b := hf y (i+1)
        rw [snoc] at a
        rw [snoc,eq] at b
        exact (hs.2 _ (hf x i) List.nil_prefix hp).unique b a
      · rw [hm x i hp, hm y i (by rwa [eq])]
        exact congrFun e ⟨i / 2, by omega⟩
  apply continuous_pi
  intro n
  refine continuous_def.mpr fun U _ => open_by_initial _ ?_
  intro x hx
  exact ⟨n+1, fun y e => show f y n ∈ U from (dep x y n e).symm ▸ (show f x n ∈ U from hx)⟩

/-- Both players write on every turn. The retractions interpret arbitrary
digit streams as branches, fixing every input already on the given tree. -/
theorem dichotomy_conditional (det : C06_05.Expected.determined.{0}) :
    Expected.dichotomy := by
  intro S T s hs t ht A B ha hb
  obtain ⟨r,hr,cr⟩ := retract S s hs
  obtain ⟨q,hq,cq⟩ := retract T t ht
  let X : Baire → body S := fun z => r (fun i => z (2*i))
  let Y : Baire → body T := fun z => q (fun i => z (2*i+1))
  have cx : Continuous X := cr.comp (continuous_pi fun i => continuous_apply (2*i))
  have cy : Continuous Y := cq.comp (continuous_pi fun i => continuous_apply (2*i+1))
  let D : Set Baire := (X ⁻¹' A \ Y ⁻¹' B) ∪ (Y ⁻¹' B \ X ⁻¹' A)
  have md : @MeasurableSet _ (borel Baire) D := by
    have a := cx.borel_measurable ha
    have b := cy.borel_measurable hb
    exact (a.diff b).union (b.diff a)
  have test (z : Baire) : z ∈ D ↔ ¬ (X z ∈ A ↔ Y z ∈ B) := by
    simp only [D, Set.mem_union, Set.mem_sdiff, Set.mem_preimage]
    tauto
  obtain ⟨p,U,h,w⟩ := det (full D) (continuous_subtype_val.borel_measurable md)
  obtain ⟨f,cf,hf⟩ := respond h
  cases p with
  | I =>
    right
    refine ⟨fun y => X (f y), cx.comp (cf.comp continuous_subtype_val), ?_⟩
    ext y
    have mis := (test (f y)).mp (w _ (hf y).1)
    have e : Y (f y) = y := by
      apply Eq.trans _ (hq y)
      apply congrArg q
      funext i
      rw [(hf y).2 _ (by simp [turn, Nat.add_mod])]
      exact congrArg y.val (show (2*i+1) / 2 = i by omega)
    rw [e] at mis
    change y ∈ B ↔ X (f y) ∉ A
    tauto
  | II =>
    left
    refine ⟨fun x => Y (f x), cy.comp (cf.comp continuous_subtype_val), ?_⟩
    ext x
    have ok : f x ∉ D := w _ (hf x).1
    rw [test, not_not] at ok
    have e : X (f x) = x := by
      apply Eq.trans _ (hr x)
      apply congrArg r
      funext i
      rw [(hf x).2 _ (by simp [turn])]
      exact congrArg x.val (show (2*i) / 2 = i by omega)
    rw [e] at ok
    exact ok

end PC2D1.FND06.C06_08

theorem _root_.«PC2D1».«FND06».«C06_08».«dichotomy» : _root_.«PC2D1».«FND06».«C06_08».«Expected».«dichotomy» :=
  @_root_.«PC2D1».«FND06».«C06_08».«dichotomy_conditional» (@_root_.«PC2D1».«FND06».«C06_05».«determined».{0})
