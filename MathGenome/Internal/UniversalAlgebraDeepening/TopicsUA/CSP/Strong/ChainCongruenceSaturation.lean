import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Fin.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainCongruenceSaturation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Images
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SingleStepImage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Images
/-! Congruence saturation of strong chains and of individual dividing steps. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open private strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe u v

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

private def appendStep {B H L : Set A} {T : StepType M}
    (c : Chain M () H B) (ht : StepsSpec.isChainType T) (hs : IsStep () T L H) :
    Chain M () L B where
  ambient := c.ambient
  length := c.length + 1
  domain := Fin.snoc c.domain L
  first := (Fin.snoc_castSucc _ _ (0 : Fin (c.length + 1))).trans c.first
  last := Fin.snoc_last _ _
  subalgebra i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hL : StepsSpec.nonemptySubalgebra M L := (IsStep.properSubalgebra hs).1
      simpa only [Fin.snoc_last] using hL
    · simpa only [Fin.snoc_castSucc] using c.subalgebra j
  label := Fin.snoc c.label T
  chainType i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using ht
    · simpa only [Fin.snoc_castSucc] using c.chainType j
  step i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change StepsSpec.isStep () (Fin.snoc (α := fun _ => StepType M) c.label T (Fin.last c.length))
        (Fin.snoc (α := fun _ => Set A) c.domain L (Fin.last (c.length + 1)))
        (Fin.snoc (α := fun _ => Set A) c.domain L (Fin.last c.length).castSucc)
      rwa [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, c.last]
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact c.step j

/-- Keep the domains of a sequence of weak steps, identifying successive equal ones. -/
private theorem compressChain (hM : IsStrongAmbient M ()) {k : ℕ}
    (D : Fin (k + 1) → Set A) (hD : IsNonemptySubalgebra M (D 0))
    (h : ∀ i : Fin k, D i.succ = D i.castSucc ∨
      ∃ T : StepType M, StepsSpec.isChainType T ∧ IsStep () T (D i.succ) (D i.castSucc)) :
    ∃ d : Chain M () (D (Fin.last k)) (D 0),
      ∃ f : Fin (k + 1) → Fin (d.length + 1),
        Monotone f ∧ Function.Surjective f ∧ ∀ i, d.domain (f i) = D i := by
  induction k with
  | zero =>
    refine ⟨{ ambient := hM
              length := 0
              domain := D
              first := rfl
              last := rfl
              subalgebra := fun i => (Fin.fin_one_eq_zero i).symm ▸ hD
              label := Fin.elim0
              chainType := fun i => i.elim0
              step := fun i => i.elim0 }, id, monotone_id, Function.surjective_id, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨d, f, hmono, hsurj, hstage⟩ :=
      ih (fun i => D i.castSucc) hD (fun i => h i.castSucc)
    rcases h (Fin.last k) with he | ⟨T, ht, hs⟩
    · let d' : Chain M () (D (Fin.last (k + 1))) (D 0) :=
        { d with last := d.last.trans he.symm }
      let f' : Fin (k + 2) → Fin (d.length + 1) := Fin.snoc f (f (Fin.last k))
      refine ⟨d', f', ?_, ?_, ?_⟩
      · refine Fin.monotone_iff_le_succ.2 (fun i => Fin.lastCases ?_ (fun j => ?_) i)
        · change f' (Fin.last k).castSucc ≤ f' (Fin.last (k + 1))
          simp [f']
        · simpa only [f', ← Fin.castSucc_succ, Fin.snoc_castSucc] using
            hmono (Fin.castSucc_le_succ j)
      · intro j
        obtain ⟨i, hi⟩ := hsurj j
        exact ⟨i.castSucc, (Fin.snoc_castSucc _ _ i).trans hi⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change d.domain (f' (Fin.last (k + 1))) = _
          rw [show f' (Fin.last (k + 1)) = f (Fin.last k) from Fin.snoc_last _ _]
          exact (hstage _).trans he.symm
        · exact (congrArg d.domain (Fin.snoc_castSucc _ _ j)).trans (hstage j)
    · let d' : Chain M () (D (Fin.last (k + 1))) (D 0) := appendStep d ht hs
      let f' : Fin (k + 2) → Fin (d.length + 2) :=
        Fin.snoc (fun i => (f i).castSucc) (Fin.last (d.length + 1))
      refine ⟨d', f', ?_, ?_, ?_⟩
      · refine Fin.monotone_iff_le_succ.2 (fun i => Fin.lastCases ?_ (fun j => ?_) i)
        · change f' (Fin.last k).castSucc ≤ f' (Fin.last (k + 1))
          rw [show f' (Fin.last (k + 1)) = Fin.last (d.length + 1) from Fin.snoc_last _ _]
          exact Fin.le_last _
        · change f' j.castSucc.castSucc ≤ f' j.succ.castSucc
          simp only [f', Fin.snoc_castSucc]
          exact hmono (Fin.castSucc_le_succ j)
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact ⟨Fin.last (k + 1), Fin.snoc_last _ _⟩
        · obtain ⟨i, hi⟩ := hsurj j
          exact ⟨i.castSucc, (Fin.snoc_castSucc _ _ i).trans (congrArg Fin.castSucc hi)⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [show f' (Fin.last (k + 1)) = Fin.last (d.length + 1) from Fin.snoc_last _ _]
          exact d'.last
        · change Fin.snoc (α := fun _ => Set A) d.domain (D (Fin.last (k + 1)))
            (f' j.castSucc) = _
          rw [show f' j.castSucc = (f j).castSucc from Fin.snoc_castSucc _ _ j, Fin.snoc_castSucc]
          exact hstage j

private theorem imageChainLink {A' : Type v} [Finite A'] {N : Algebra (signature n) A'}
    (f : Hom M N) (hf : Function.Surjective f) {B C : Set A} {T : StepType M}
    (hB : IsStrong M () B) (ht : StepsSpec.isChainType T) (hs : IsStep () T C B) :
    f '' C = f '' B ∨
      ∃ U : StepType N, StepsSpec.isChainType U ∧ IsStep () U (f '' C) (f '' B) := by
  have hindividual (t : DividingType) : T ≠ .multiple t := by
    rintro rfl
    exact ht
  rcases single_step_image f hf hindividual hB hs with he | hS | ⟨hT, _⟩
  · exact Or.inl he
  · exact Or.inr ⟨.S, trivial, hS⟩
  · right
    cases T with
    | BA => exact ⟨.BA, trivial, hT⟩
    | C => exact ⟨.C, trivial, hT⟩
    | S => exact ⟨.S, trivial, hT⟩
    | D σ =>
      obtain ⟨τ, hτ⟩ := hT
      exact ⟨.D τ, trivial, hτ⟩
    | L σ => exact False.elim ht
    | PC σ => exact False.elim ht
    | multiple t => exact False.elim ht

theorem strong_chain_saturation_conditional.{w}
    (_ : ImagesSpec.multipleStepImage.{w, w}) (_ : ImagesSpec.strongChainImage.{w, w}) :
    ChainCongruenceSaturationSpec.strongChainSaturation.{w} := by
  intro n A _ M C B α hB c
  have hM : IsStrongAmbient M () := c.ambient
  have hstrong (i : Fin (c.length + 1)) : IsStrong M () (c.domain i) := by
    induction i using Fin.induction with
    | zero =>
      rw [c.first]
      exact hB
    | succ i ih => exact strongIn_appendWeakStep ih (c.chainType i) (Or.inr (c.step i))
  let f := α.quotientMap
  have hf : Function.Surjective f := α.quotientMap_surjective
  have hstart : IsNonemptySubalgebra M (saturation α (c.domain 0)) :=
    ⟨f.isSubuniverse_preimage (f.isSubuniverse_image (c.subalgebra 0).1),
      f.preimage_nonempty hf ((c.subalgebra 0).2.image f)⟩
  have hlinks (i : Fin c.length) :
      saturation α (c.domain i.succ) = saturation α (c.domain i.castSucc) ∨
      ∃ T : StepType M, StepsSpec.isChainType T ∧
        IsStep () T (saturation α (c.domain i.succ)) (saturation α (c.domain i.castSucc)) := by
    rcases imageChainLink f hf (hstrong i.castSucc) (c.chainType i) (c.step i) with
      he | ⟨T, ht, hs⟩
    · exact Or.inl (congrArg (Set.preimage f) he)
    · refine Or.inr ⟨stepTypeComap f T, ?_, IsStep.preimage f hf hM hs⟩
      cases T <;> exact ht
  obtain ⟨d, index, hmono, hsurj, hdomain⟩ :=
    compressChain hM (fun i => saturation α (c.domain i)) hstart hlinks
  exact ⟨{ d with
      first := d.first.trans (congrArg (saturation α) c.first)
      last := d.last.trans (congrArg (saturation α) c.last) },
    index, hmono, hsurj, hdomain⟩

theorem dividing_step_saturation_conditional.{w}
    (_ : ImagesSpec.multipleStepImage.{w, w}) (_ : ImagesSpec.strongChainImage.{w, w}) :
    ChainCongruenceSaturationSpec.dividingStepSaturation.{w} := by
  intro n A _ M C B α σ t hle h
  obtain ⟨⟨hM, hIrred, hPairs, hB, hNontr, hAbsorber, hCenter⟩, ht, hC, q, hClass⟩ :=
    (show IsDividingStep () t σ C B from h)
  have subset_sat (U : Set A) : U ⊆ saturation α U :=
    fun x hx => (mem_saturation_iff α U x).2 ⟨x, hx, α.refl x⟩
  have hsame (x y : A) (hxy : α x y) : σ.quotientMap x = σ.quotientMap y :=
    (σ.quotientMap_eq_iff x y).2 (hle hxy)
  have hImage : quotientImage σ (saturation α B) = quotientImage σ B := by
    refine Set.Subset.antisymm ?_ (Set.image_mono (subset_sat B))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (mem_saturation_iff α B x).1 hx
    exact ⟨y, hy, hsame y x hyx⟩
  have hBsat : IsSubuniverse M (saturation α B) :=
    α.quotientMap.isSubuniverse_preimage (quotientImage_isSubuniverse α hB)
  have hQuotient : ∀ U : Set (Quotient σ.toSetoid), U = quotientImage σ B →
      ∃ hU : IsSubuniverse σ.quotientAlgebra U, Nontrivial U ∧
        CentersSpec.noProperBinaryAbsorber hU.algebra ∧ CentersSpec.noProperCenter hU.algebra () := by
    intro U rfl
    exact ⟨quotientImage_isSubuniverse σ hB, hNontr, hAbsorber, hCenter⟩
  obtain ⟨_, hNontr', hAbsorber', hCenter'⟩ := hQuotient _ hImage
  refine (show IsDividingStep () t σ (saturation α C) (saturation α B) from ?_)
  refine ⟨⟨hM, hIrred, ?_, hBsat, hNontr', hAbsorber', hCenter'⟩, ht,
    hC.mono (subset_sat C), q, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨a, ha, hax⟩ := (mem_saturation_iff α B x).1 hx
    obtain ⟨b, hb, hby⟩ := (mem_saturation_iff α B y).1 hy
    have hstable : Bridges.IsSaturated σ σ (leastExtension σ) :=
      (leastExtension_isLeast hIrred).1.2.1
    exact hstable (hle hax) (hle hby) (hPairs (show (a, b) ∈ B ×ˢ B from ⟨ha, hb⟩))
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := (mem_saturation_iff α C x).1 hx
      have hy' : y ∈ B ∩ σ.quotientMap ⁻¹' {q} := hClass ▸ hy
      exact ⟨(mem_saturation_iff α B x).2 ⟨y, hy'.1, hyx⟩,
        (hsame y x hyx).symm.trans hy'.2⟩
    · rintro ⟨hx, hqx⟩
      obtain ⟨y, hy, hyx⟩ := (mem_saturation_iff α B x).1 hx
      have hy' : y ∈ B ∩ σ.quotientMap ⁻¹' {q} := ⟨hy, (hsame y x hyx).trans hqx⟩
      exact (mem_saturation_iff α C x).2 ⟨y, hClass.symm ▸ hy', hyx⟩

end TopicsUA.CSP.Strong

universe v8_closure_06ac2b6aa9aebd23_u0
theorem _root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation» : _root_.«TopicsUA».«CSP».«Strong».«ChainCongruenceSaturationSpec».«dividingStepSaturation».{v8_closure_06ac2b6aa9aebd23_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation_conditional».{v8_closure_06ac2b6aa9aebd23_u0} (@_root_.«TopicsUA».«CSP».«Strong».«multiple_step_image».{v8_closure_06ac2b6aa9aebd23_u0, v8_closure_06ac2b6aa9aebd23_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_image».{v8_closure_06ac2b6aa9aebd23_u0, v8_closure_06ac2b6aa9aebd23_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation» : _root_.«TopicsUA».«CSP».«Strong».«ChainCongruenceSaturationSpec».«strongChainSaturation».{v8_closure_06ac2b6aa9aebd23_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation_conditional».{v8_closure_06ac2b6aa9aebd23_u0} (@_root_.«TopicsUA».«CSP».«Strong».«multiple_step_image».{v8_closure_06ac2b6aa9aebd23_u0, v8_closure_06ac2b6aa9aebd23_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_image».{v8_closure_06ac2b6aa9aebd23_u0, v8_closure_06ac2b6aa9aebd23_u0})
