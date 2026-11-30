import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras
import Batteries.Tactic.OpenPrivate

universe s w

open private ordinalLabel_injective from MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

namespace UniversalAlgebra.SetAlg

open SetAlgebraSpec

/-- A pair belongs to the graph exactly when it is the pair at some index. -/
theorem setGraph_pair_mem (I : ZFSet.{w}) (f : SetElements I → ZFSet.{w})
    (a b : ZFSet.{w}) :
    ZFSet.pair a b ∈ setGraph I f ↔
      ∃ i : SetElements I, (elementsEquiv I i).val = a ∧ f i = b := by
  unfold setGraph
  simp only [ZFSet.mem_range, ZFSet.pair_inj]

private theorem elements_val_injective (I : ZFSet.{w}) :
    Function.Injective (fun i : SetElements I => (elementsEquiv I i).val) :=
  (Subtype.val_injective : Function.Injective (Subtype.val : ↥I → ZFSet.{w})).comp
    (elementsEquiv I).injective

theorem setGraph_pair_mem_at (I : ZFSet.{w}) (f : SetElements I → ZFSet.{w})
    (i : SetElements I) (b : ZFSet.{w}) :
    ZFSet.pair (elementsEquiv I i).val b ∈ setGraph I f ↔ f i = b := by
  rw [setGraph_pair_mem]
  constructor
  · rintro ⟨j, hj, hb⟩
    obtain rfl := elements_val_injective I hj
    exact hb
  · intro hb
    exact ⟨i, rfl, hb⟩

theorem setGraph_injective (I : ZFSet.{w}) : Function.Injective (setGraph I) := by
  intro f g h
  funext i
  have hi := (setGraph_pair_mem_at I f i (f i)).2 rfl
  rw [h] at hi
  exact ((setGraph_pair_mem_at I g i (f i)).1 hi).symm

theorem setGraph_total (I : ZFSet.{w}) (f : SetElements I → ZFSet.{w}) (a : ZFSet.{w})
    (ha : a ∈ I) : ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ setGraph I f := by
  rw [← show (elementsEquiv I ((elementsEquiv I).symm ⟨a, ha⟩)).val = a from
    congrArg Subtype.val ((elementsEquiv I).apply_symm_apply ⟨a, ha⟩)]
  simp only [setGraph_pair_mem_at]
  exact ⟨_, rfl, fun _ h => h.symm⟩

/-- A total single-valued graph on a set determines a unique family. -/
theorem existsUnique_setGraph (I G : ZFSet.{w})
    (pairs : ∀ p ∈ G, ∃ a ∈ I, ∃ b : ZFSet.{w}, p = ZFSet.pair a b)
    (total : ∀ a ∈ I, ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ G) :
    ∃! f : SetElements I → ZFSet.{w}, setGraph I f = G := by
  let atIndex (i : SetElements I) := total (elementsEquiv I i).val (elementsEquiv I i).property
  let f (i : SetElements I) : ZFSet.{w} := (atIndex i).exists.choose
  have hf (i : SetElements I) : ZFSet.pair (elementsEquiv I i).val (f i) ∈ G :=
    (atIndex i).exists.choose_spec
  have hG : setGraph I f = G := by
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hp
      exact hf i
    · intro hp
      obtain ⟨a, ha, b, rfl⟩ := pairs p hp
      let i := (elementsEquiv I).symm ⟨a, ha⟩
      have hi : (elementsEquiv I i).val = a :=
        congrArg Subtype.val ((elementsEquiv I).apply_symm_apply ⟨a, ha⟩)
      have hb : f i = b := (total a ha).unique (hi ▸ hf i) hp
      exact (setGraph_pair_mem I f a b).2 ⟨i, hi, hb⟩
  exact ⟨f, hG, fun g hg => setGraph_injective I (hg.trans hG.symm)⟩

/-- Finite tuples are recovered from their graph by reading each argument place. -/
theorem tupleCode_injective {C : ZFSet.{w}} {n : Nat} :
    Function.Injective (tupleCode : (Fin n → SetElements C) → ZFSet.{w}) := by
  intro t u h
  funext i
  have hi : ZFSet.pair (ordinalLabel.{w} (Fin n) i) (elementsEquiv C (t i)).val ∈
      tupleCode t := by
    unfold tupleCode
    exact ZFSet.mem_range.2 ⟨i, rfl⟩
  rw [h] at hi
  obtain ⟨j, hj⟩ := ZFSet.mem_range.1 hi
  obtain ⟨hindex, hvalue⟩ := ZFSet.pair_inj.1 hj
  obtain rfl := ordinalLabel_injective (Fin n) hindex
  exact (elements_val_injective C hvalue).symm

theorem operationGraph_pair_mem {S : Signature.{s}} (A : SetAlg.{s,w} S) (σ : S.Symbol)
    (t : Fin (S.arity σ) → A.Carrier) (b : ZFSet.{w}) :
    ZFSet.pair (tupleCode t) b ∈ operationGraph A σ ↔
      (elementsEquiv A.carrierSet (A.algebra.op σ t)).val = b := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := ZFSet.mem_range.1 h
    obtain ⟨ht, hb⟩ := ZFSet.pair_inj.1 hu
    obtain rfl := tupleCode_injective ht
    exact hb
  · rintro rfl
    exact ZFSet.mem_range_self t

theorem isOperationGraph_operationGraph {S : Signature.{s}} (A : SetAlg.{s,w} S)
    (σ : S.Symbol) : IsOperationGraph A.carrierSet (S.arity σ) (operationGraph A σ) := by
  constructor
  · intro p hp
    obtain ⟨t, rfl⟩ := ZFSet.mem_range.1 hp
    exact ⟨t, _, (elementsEquiv _ (A.algebra.op σ t)).property, rfl⟩
  · intro t
    let b := elementsEquiv A.carrierSet (A.algebra.op σ t)
    exact ⟨b.val, ⟨b.property, (operationGraph_pair_mem A σ t _).2 rfl⟩,
      fun _ hy => ((operationGraph_pair_mem A σ t _).1 hy.2).symm⟩

/-- The code determines the actual carrier and all operation values. -/
theorem modelCode_injective {S : Signature.{s}} [Small.{w} S.Symbol] :
    Function.Injective (modelCode (S := S) : SetAlg.{s,w} S → ZFSet.{w}) := by
  intro A B h
  obtain ⟨hC, hG⟩ := ZFSet.pair_inj.1 h
  cases A with
  | mk C M hM =>
    cases B with
    | mk D N hN =>
      change C = D at hC
      subst D
      have hf := setGraph_injective _ hG
      have hop : M.op = N.op := by
        funext σ t
        let i := equivElements.{w} S.Symbol σ
        have hσ : operationGraph (⟨C, M, hM⟩ : SetAlg.{s,w} S) σ =
            operationGraph ⟨C, N, hN⟩ σ := by
          simpa only [i, Equiv.symm_apply_apply] using congrFun hf i
        have ht : ZFSet.pair (tupleCode t) (elementsEquiv C (M.op σ t)).val ∈
            operationGraph (⟨C, N, hN⟩ : SetAlg.{s,w} S) σ :=
          hσ ▸ ZFSet.mem_range_self t
        exact (elements_val_injective C
          ((operationGraph_pair_mem ⟨C, N, hN⟩ σ t _).1 ht)).symm
      cases M
      cases N
      cases hop
      rfl

/-- A valid family of operation graphs on a nonempty carrier determines a unique model. -/
theorem existsUnique_modelCode {S : Signature.{s}} [Small.{w} S.Symbol] (C : ZFSet.{w})
    (hC : Nonempty (SetElements C)) (f : S.Symbol → ZFSet.{w})
    (valid : ∀ σ, IsOperationGraph C (S.arity σ) (f σ)) :
    ∃! A : SetAlg.{s,w} S, modelCode A = ZFSet.pair C
      (setGraph (setOfType.{w} S.Symbol) (fun i => f ((equivElements.{w} S.Symbol).symm i))) := by
  let output (σ : S.Symbol) (t : Fin (S.arity σ) → SetElements C) : ↥C :=
    ⟨((valid σ).2 t).exists.choose, ((valid σ).2 t).exists.choose_spec.1⟩
  let A : SetAlg.{s,w} S := ⟨C, ⟨fun σ t => (elementsEquiv C).symm (output σ t)⟩, hC⟩
  have output_pair (σ : S.Symbol) (t : Fin (S.arity σ) → SetElements C) :
      ZFSet.pair (tupleCode t) (output σ t).val ∈ f σ :=
    ((valid σ).2 t).exists.choose_spec.2
  have eval (σ : S.Symbol) (t : Fin (S.arity σ) → SetElements C) :
      (elementsEquiv C (A.algebra.op σ t)).val = (output σ t).val :=
    congrArg Subtype.val ((elementsEquiv C).apply_symm_apply (output σ t))
  have hop (σ : S.Symbol) : operationGraph A σ = f σ := by
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      obtain ⟨t, rfl⟩ := ZFSet.mem_range.1 hp
      exact (eval σ t).symm ▸ output_pair σ t
    · intro hp
      obtain ⟨t, b, hb, rfl⟩ := (valid σ).1 p hp
      exact (operationGraph_pair_mem A σ t b).2
        ((eval σ t).trans (((valid σ).2 t).unique ⟨(output σ t).property, output_pair σ t⟩
          ⟨hb, hp⟩))
  have hA : modelCode A = ZFSet.pair C
      (setGraph (setOfType.{w} S.Symbol) (fun i => f ((equivElements.{w} S.Symbol).symm i))) := by
    unfold modelCode
    simp only [hop, A]
  exact ⟨A, hA, fun B hB => modelCode_injective (hB.trans hA.symm)⟩

/-- Decode a set graph of named operations directly from its totality and arity conditions. -/
theorem existsUnique_modelCode_of_setGraph {S : Signature.{s}} [Small.{w} S.Symbol]
    (C G : ZFSet.{w}) (hC : Nonempty (SetElements C))
    (pairs : ∀ p ∈ G, ∃ a ∈ setOfType.{w} S.Symbol, ∃ g, p = ZFSet.pair a g)
    (total : ∀ a ∈ setOfType.{w} S.Symbol, ∃! g, ZFSet.pair a g ∈ G)
    (valid : ∀ (i : SetElements (setOfType.{w} S.Symbol)) (g : ZFSet.{w}),
      ZFSet.pair (elementsEquiv _ i).val g ∈ G →
        IsOperationGraph C (S.arity ((equivElements.{w} S.Symbol).symm i)) g) :
    ∃! A : SetAlg.{s,w} S, modelCode A = ZFSet.pair C G := by
  let I := setOfType.{w} S.Symbol
  let e := equivElements.{w} S.Symbol
  obtain ⟨f, hf, _⟩ := existsUnique_setGraph I G pairs total
  have hvalid (σ : S.Symbol) : IsOperationGraph C (S.arity σ) (f (e σ)) := by
    have h := (setGraph_pair_mem_at I f (e σ) (f (e σ))).2 rfl
    rw [hf] at h
    simpa only [e, Equiv.symm_apply_apply] using valid (e σ) _ h
  have he :
      (fun i : SetElements I => f (e (e.symm i))) = f :=
    funext fun i => congrArg f (e.apply_symm_apply i)
  have hG : setGraph I (fun i => f (e (e.symm i))) = G :=
    (congrArg (setGraph I) he).trans hf
  have hA : ∃! A : SetAlg.{s,w} S,
      modelCode A = ZFSet.pair C (setGraph I (fun i => f (e (e.symm i)))) :=
    existsUnique_modelCode C hC (fun σ => f (e σ)) hvalid
  rw [hG] at hA
  exact hA

theorem modelCode_mem_class_iff {S : Signature.{s}} [Small.{w} S.Symbol]
    (K : SetAlgClass.{s,w} S) (A : SetAlg.{s,w} S) :
    modelCode A ∈ (Set.range (modelCode (S := S) ∘ Subtype.val : {B // K B} → ZFSet.{w})) ↔
      K A := by
  constructor
  · rintro ⟨⟨B, hB⟩, h⟩
    exact modelCode_injective h ▸ hB
  · intro hA
    exact ⟨⟨A, hA⟩, rfl⟩

/-- A set of all model codes would bound every set by a fixed iterated union. -/
theorem modelCodes_proper (S : Signature.{s}) [Small.{w} S.Symbol] :
    ¬ ∃ C : ZFSet.{w}, ∀ z : ZFSet.{w}, z ∈ C ↔
      ∃ A : SetAlg.{s,w} S, modelCode A = z := by
  rintro ⟨C, hC⟩
  let D := ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion C))
  let d : SetElements ({D} : ZFSet.{w}) :=
    (elementsEquiv {D}).symm ⟨D, ZFSet.mem_singleton.2 rfl⟩
  let A : SetAlg.{s,w} S := ⟨{D}, ⟨fun _ _ => d⟩, ⟨d⟩⟩
  have hA : modelCode A ∈ C := (hC _).2 ⟨A, rfl⟩
  have hcarrier : ({A.carrierSet} : ZFSet.{w}) ∈ modelCode A := ZFSet.mem_pair.2 (Or.inl rfl)
  exact ZFSet.mem_irrefl D
    (ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
      (ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
        (ZFSet.mem_sUnion_of_mem hcarrier hA)))

/-- A functional graph with model codes as values determines the original family. -/
theorem existsUnique_modelFamily_setGraph {S : Signature.{s}} [Small.{w} S.Symbol]
    (I G : ZFSet.{w})
    (pairs : ∀ p ∈ G, ∃ a ∈ I, ∃ B : SetAlg.{s,w} S, p = ZFSet.pair a (modelCode B))
    (total : ∀ a ∈ I, ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ G) :
    ∃! B : SetElements I → SetAlg.{s,w} S, setGraph I (fun i => modelCode (B i)) = G := by
  obtain ⟨f, hf, _⟩ := existsUnique_setGraph I G (by
    intro p hp
    obtain ⟨a, ha, B, hB⟩ := pairs p hp
    exact ⟨a, ha, modelCode B, hB⟩) total
  have decodes (i : SetElements I) : ∃ B : SetAlg.{s,w} S, modelCode B = f i := by
    have hi := (setGraph_pair_mem_at I f i (f i)).2 rfl
    rw [hf] at hi
    obtain ⟨a, _, B, hB⟩ := pairs _ hi
    exact ⟨B, (ZFSet.pair_inj.1 hB).2.symm⟩
  let B (i : SetElements I) := (decodes i).choose
  have hcodes : (fun i => modelCode (B i)) = f :=
    funext fun i => (decodes i).choose_spec
  have hB : setGraph I (fun i => modelCode (B i)) = G := by
    rw [hcodes, hf]
  refine ⟨B, hB, fun B' hB' => ?_⟩
  have h := setGraph_injective I (hB'.trans hB.symm)
  exact funext fun i => modelCode_injective (congrFun h i)

theorem modelFamily_setGraph_iff {S : Signature.{s}} [Small.{w} S.Symbol]
    (I G : ZFSet.{w}) :
    (∃! B : SetElements I → SetAlg.{s,w} S, setGraph I (fun i => modelCode (B i)) = G) ↔
      (∀ p ∈ G, ∃ a ∈ I, ∃ B : SetAlg.{s,w} S, p = ZFSet.pair a (modelCode B)) ∧
      (∀ a ∈ I, ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ G) := by
  constructor
  · rintro ⟨B, rfl, _⟩
    refine ⟨?_, setGraph_total I (fun i => modelCode (B i))⟩
    intro p hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hp
    exact ⟨_, (elementsEquiv I i).property, B i, rfl⟩
  · rintro ⟨pairs, total⟩
    exact existsUnique_modelFamily_setGraph I G pairs total

end UniversalAlgebra.SetAlg
