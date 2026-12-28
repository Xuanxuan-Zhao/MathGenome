import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CutExtension

universe u v

namespace JointFoundations.FND07

variable {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K]

theorem le_cutSup_iff (e : P ↪o K) (C : (cutClosure P).Closeds) (p : P) :
    e p ≤ sSup (e '' C.val) ↔ p ∈ C.val := by
  constructor
  · intro hp
    have h : p ∈ lowerBounds (upperBounds C.val) := by
      intro q hq
      apply e.le_iff_le.mp
      apply hp.trans
      apply sSup_le
      rintro _ ⟨a, ha, rfl⟩
      exact e.monotone (hq ha)
    exact (show cutClosure P C.val = C.val from C.property.closure_eq) ▸
      (show p ∈ cutClosure P C.val from h)
  · intro hp
    exact le_sSup (Set.mem_image_of_mem e hp)

private theorem closed_below (e : P ↪o K)
    (hm : ∀ x : K, sInf (e '' {q | x ≤ e q}) = x) (x : K) :
    (cutClosure P).IsClosed {p | e p ≤ x} := by
  apply (cutClosure P).isClosed_iff.mpr
  apply (cutClosure_fixed_iff _).mpr
  refine ⟨{q | x ≤ e q}, ?_⟩
  ext p
  constructor
  · intro hp q hq
    exact e.le_iff_le.mp (le_trans hp hq)
  · intro hp
    change e p ≤ x
    apply le_trans _ (hm x).le
    apply le_sInf
    rintro _ ⟨q, hq, rfl⟩
    exact e.monotone (hp hq)

theorem exists_cutExtension (e : P ↪o K) :
    ∃ F : (cutClosure P).Closeds ↪o K,
      (∀ C, F C = sSup (e '' C.val)) ∧
      (∀ p, F ((cutClosure P).toCloseds (principalLower p)) = e p) ∧
      ((∀ x : K, sSup (e '' {p | e p ≤ x}) = x) →
       (∀ x : K, sInf (e '' {q | x ≤ e q}) = x) →
       Function.Surjective F ∧
       ∀ x : K, ∃ C : (cutClosure P).Closeds, C.val = {p | e p ≤ x} ∧ F C = x) := by
  have hle (A B : (cutClosure P).Closeds) :
      sSup (e '' A.val) ≤ sSup (e '' B.val) ↔ A ≤ B := by
    constructor
    · intro h p hp
      exact (le_cutSup_iff e B p).mp (((le_cutSup_iff e A p).mpr hp).trans h)
    · intro h
      exact sSup_le_sSup (Set.image_mono h)
  let F := OrderEmbedding.ofMapLEIff
    (fun C : (cutClosure P).Closeds => sSup (e '' C.val)) hle
  refine ⟨F, fun _ => rfl, ?_, ?_⟩
  · intro p
    change sSup (e '' (cutClosure P (principalLower p))) = e p
    rw [(principalLower_fixed p).2]
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨q, hq, rfl⟩
      exact e.monotone hq
    · exact le_sSup ⟨p, le_rfl, rfl⟩
  · intro hj hm
    let G : K → (cutClosure P).Closeds := fun x => ⟨{p | e p ≤ x}, closed_below e hm x⟩
    have hinv (x : K) : F (G x) = x := hj x
    exact ⟨fun x => ⟨G x, hinv x⟩, fun x => ⟨G x, rfl, hinv x⟩⟩

end JointFoundations.FND07
