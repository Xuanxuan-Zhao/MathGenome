import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

/-! Strong steps and finite chains in a fixed ambient algebra (SA01). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

abbrev DividingType := StepsSpec.DividingType

abbrev StepType (M : Algebra S A) := StepsSpec.StepType M

abbrev StepType.IsChainType := @StepsSpec.isChainType

abbrev StepType.dividingCongruence := @StepsSpec.dividingCongruence

abbrev Chain := @StepsSpec.Chain

namespace DividingType
export StepsSpec.DividingType (D L PC)
end DividingType

namespace StepType
export StepsSpec.StepType (BA C S D L PC multiple)
end StepType

/-- The fixed algebra is idempotent and its designated symbol acts as a special WNU operation. -/
def IsStrongAmbient (M : Algebra S A) (w : S.Symbol) : Prop :=
  IsIdempotentAlgebra M ∧ IsSpecialWNU (M.op w)

/-- The subset is closed under the ambient operations and has an element. -/
def IsNonemptySubalgebra (M : Algebra S A) (B : Set A) : Prop :=
  IsSubuniverse M B ∧ B.Nonempty

/-- A nonempty ambient subalgebra properly contained in the given parent. -/
def IsProperSubalgebraOf (M : Algebra S A) (C B : Set A) : Prop :=
  IsNonemptySubalgebra M C ∧ C ⊂ B

/-- View the part of a subset in the parent as a set on the parent carrier. -/
def subsetIn (C B : Set A) : Set B := Subtype.val ⁻¹' C

/-- The image of the parent under the ambient quotient map. -/
def quotientImage (σ : Congruence M) (B : Set A) : Set (Quotient σ.toSetoid) :=
  σ.quotientMap '' B

theorem quotientImage_isSubuniverse (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    IsSubuniverse σ.quotientAlgebra (quotientImage σ B) :=
  σ.quotientMap.isSubuniverse_image hB

/-- Restrict the operations of the ambient quotient to the image of the parent. -/
def quotientImageAlgebra (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    Algebra S (quotientImage σ B) :=
  (quotientImage_isSubuniverse σ hB).algebra

/-- The union of the ambient congruence classes meeting the given subset. -/
def saturation (σ : Congruence M) (B : Set A) : Set A :=
  σ.quotientMap ⁻¹' quotientImage σ B

def IsSaturated (σ : Congruence M) (B : Set A) : Prop :=
  saturation σ B = B

/-- On an irreducible congruence, this intersection is its least strict compatible saturated extension. -/
def leastExtension (σ : Congruence M) : Set (A × A) :=
  ⋂₀ Bridges.strictExtensions σ

def HasStrictDiagonalSelfBridge (σ : Congruence M) : Prop :=
  ∃ R : Set ((A × A) × (A × A)),
    Bridges.IsBridge σ σ R ∧ Bridges.congruenceGraph σ ⊂ Bridges.diagonal R

def IsLinear (σ : Congruence M) : Prop :=
  Bridges.IsIrreducible σ ∧ HasStrictDiagonalSelfBridge σ

/-- The polynomial bridge type of a proper irreducible congruence. -/
def IsPolynomialType (σ : Congruence M) : Prop :=
  Bridges.IsIrreducible σ ∧ ¬HasStrictDiagonalSelfBridge σ

def IsOfDividingType (t : DividingType) (σ : Congruence M) : Prop :=
  match t with
  | .D => Bridges.IsIrreducible σ
  | .L => IsLinear σ
  | .PC => IsPolynomialType σ

/-- Binary term absorption evaluated on the algebra carried by the parent. -/
def BinaryAbsorbsIn {B : Set A} (hB : IsSubuniverse M B) (C : Set A) : Prop :=
  C ⊆ B ∧ IsBinaryAbsorber hB.algebra (subsetIn C B)

/-- The full-row center predicate on the parent. This predicate permits empty centers. -/
def CenterIn [Finite A] (w : S.Symbol) {B : Set A} (hB : IsSubuniverse M B)
    (C : Set A) : Prop :=
  C ⊆ B ∧ IsCenter hB.algebra w (subsetIn C B)

/-- The subset is both a nonempty binary absorber and a full-row center of the parent. -/
def IsSimultaneous [Finite A] (w : S.Symbol) {B : Set A} (hB : IsSubuniverse M B)
    (C : Set A) : Prop :=
  BinaryAbsorbsIn hB C ∧ CenterIn w hB C

/-- The dividing test uses the inherited algebra on the image of the parent. -/
def Divides [Finite A] (w : S.Symbol) (σ : Congruence M) (B : Set A) : Prop :=
  IsStrongAmbient M w ∧ Bridges.IsIrreducible σ ∧ B ×ˢ B ⊆ leastExtension σ ∧
    ∃ hB : IsSubuniverse M B,
      Nontrivial (quotientImage σ B) ∧
        HasNoProperBinaryAbsorber (quotientImageAlgebra σ hB) ∧
        HasNoProperCenter (quotientImageAlgebra σ hB) w

/-- The child is the whole intersection of the parent with one ambient congruence class. -/
def IsDividingClass (σ : Congruence M) (C B : Set A) : Prop :=
  ∃ q : Quotient σ.toSetoid, C = B ∩ σ.quotientMap ⁻¹' {q}

def IsDividingStep [Finite A] (w : S.Symbol) (t : DividingType) (σ : Congruence M)
    (C B : Set A) : Prop :=
  Divides w σ B ∧ IsOfDividingType t σ ∧ C.Nonempty ∧ IsDividingClass σ C B

/-- Intersect finitely many single dividing steps of the given type within a common parent. -/
def IsMultipleStep [Finite A] (w : S.Symbol) (t : DividingType) (C B : Set A) : Prop :=
  IsStrongAmbient M w ∧ IsSubuniverse M B ∧ IsProperSubalgebraOf M C B ∧
    ∃ (n : Nat) (σ : Fin n → Congruence M) (U : Fin n → Set A),
      (∀ i, IsDividingStep w t (σ i) (U i) B) ∧ C = B ∩ ⋂ i, U i

def IsBAStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  IsStrongAmbient M w ∧ IsProperSubalgebraOf M C B ∧
    ∃ hB : IsSubuniverse M B, BinaryAbsorbsIn hB C

def IsCenterStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  IsStrongAmbient M w ∧ IsProperSubalgebraOf M C B ∧
    ∃ hB : IsSubuniverse M B, CenterIn w hB C

def IsSStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  IsStrongAmbient M w ∧ IsProperSubalgebraOf M C B ∧
    ∃ hB : IsSubuniverse M B, ∃ G : Set A, G ⊆ C ∧ IsSimultaneous w hB G

def IsStep [Finite A] (w : S.Symbol) (T : StepType M) (C B : Set A) : Prop :=
  match T with
  | .BA => IsBAStep M w C B
  | .C => IsCenterStep M w C B
  | .S => IsSStep M w C B
  | .D σ => IsDividingStep w .D σ C B
  | .L σ => IsDividingStep w .L σ C B
  | .PC σ => IsDividingStep w .PC σ C B
  | .multiple t => IsMultipleStep (M := M) w t C B

def IsWeakStep [Finite A] (w : S.Symbol) (T : StepType M) (C B : Set A) : Prop :=
  (C = B ∧ IsStrongAmbient M w ∧ IsNonemptySubalgebra M B) ∨ IsStep w T C B

/-- There is a finite chain of strong steps from the parent to the child. -/
def IsStrongIn [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  Nonempty (Chain M w C B)

/-- A strong chain with the whole ambient algebra as its first domain. -/
def IsStrong [Finite A] (M : Algebra S A) (w : S.Symbol) (B : Set A) : Prop :=
  IsStrongIn M w B Set.univ

/-- There is no proper nonempty simultaneous binary absorber and center. -/
def IsSFree [Finite A] (w : S.Symbol) {B : Set A}
    (hB : IsSubuniverse M B) : Prop :=
  ∀ G : Set A, G ⊂ B → ¬IsSimultaneous w hB G

/-- The ambient class map restricted to the parent and corestricted to its image. -/
def quotientImageMap (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    Hom hB.algebra (quotientImageAlgebra σ hB) where
  toFun b := ⟨σ.quotientMap b.val, ⟨b.val, b.property, rfl⟩⟩
  map_op' f b := Subtype.ext (σ.quotientMap.map_op f (fun i => (b i).val))

theorem quotientImageMap_surjective (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    Function.Surjective (quotientImageMap σ hB) := by
  rintro ⟨q, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

theorem IsStrongAmbient.subuniverse {w : S.Symbol} (h : IsStrongAmbient M w)
    {B : Set A} (hB : IsSubuniverse M B) : IsStrongAmbient hB.algebra w := by
  have evalException (i : Fin (S.arity w)) (x y : B) :
      (hB.algebra.op w (oneException i x y)).val =
        M.op w (oneException i x.val y.val) := by
    change M.op w (fun j => (oneException i x y j).val) = _
    congr 1
    funext j
    simp only [oneException, apply_ite Subtype.val]
  obtain ⟨hIdem, ⟨hArity, hOpIdem, hWNU⟩, hSpecial⟩ := h
  refine ⟨fun f => ⟨(hIdem f).1, fun b => Subtype.ext ((hIdem f).2 b.val)⟩,
    ⟨hArity, ⟨hOpIdem.1, fun b => Subtype.ext (hOpIdem.2 b.val)⟩, ?_⟩, ?_⟩
  · intro x y i j
    apply Subtype.ext
    simpa only [evalException] using
      hWNU x.val y.val i j
  · intro i x y
    apply Subtype.ext
    simpa only [evalException] using
      hSpecial i x.val y.val

theorem IsStrongAmbient.of_surjective {X : Type*} {N : Algebra S X} {w : S.Symbol}
    (h : IsStrongAmbient M w) (f : Hom M N) (hf : Function.Surjective f) :
    IsStrongAmbient N w := by
  obtain ⟨hIdem, ⟨hArity, _, hWNU⟩, hSpecial⟩ := h
  have hN : IsIdempotentAlgebra N := by
    intro k
    refine ⟨(hIdem k).1, ?_⟩
    intro b
    obtain ⟨a, rfl⟩ := hf b
    exact (f.map_op k (fun _ => a)).symm.trans (congrArg f ((hIdem k).2 a))
  have mapException (i : Fin (S.arity w)) (x y : A) :
      f (M.op w (oneException i x y)) = N.op w (oneException i (f x) (f y)) := by
    rw [f.map_op]
    congr 1
    funext j
    simp only [oneException, apply_ite f]
  refine ⟨hN, ⟨hArity, hN w, ?_⟩, ?_⟩
  · intro x y i j
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    simpa only [mapException] using congrArg f (hWNU a b i j)
  · intro i x y
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    simpa only [mapException] using congrArg f (hSpecial i a b)

theorem IsStrongAmbient.quotientImage {w : S.Symbol} (h : IsStrongAmbient M w)
    (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    IsStrongAmbient (quotientImageAlgebra σ hB) w :=
  (h.subuniverse hB).of_surjective (quotientImageMap σ hB) (quotientImageMap_surjective σ hB)

theorem BinaryAbsorbsIn.isNonemptySubalgebra {B C : Set A} {hB : IsSubuniverse M B}
    (hC : BinaryAbsorbsIn hB C) : IsNonemptySubalgebra M C := by
  obtain ⟨hClosed, ⟨c, hc⟩, _⟩ := hC.2
  refine ⟨?_, ⟨c.val, hc⟩⟩
  intro f a ha
  exact hClosed f (fun i => ⟨a i, hC.1 (ha i)⟩) ha

theorem leastExtension_isLeast {σ : Congruence M} (hσ : Bridges.IsIrreducible σ) :
    Bridges.IsLeastExtension σ (leastExtension σ) := by
  obtain ⟨_, R, hR⟩ := hσ
  obtain ⟨_, heq⟩ := Bridges.isLeastExtension_iff_eq_sInter.mp hR
  change Bridges.IsLeastExtension σ (⋂₀ Bridges.strictExtensions σ)
  rwa [← heq]

theorem isLinear_or_isPolynomialType {σ : Congruence M} (hσ : Bridges.IsIrreducible σ) :
    IsLinear σ ∨ IsPolynomialType σ := by
  classical
  by_cases h : HasStrictDiagonalSelfBridge σ
  · exact Or.inl ⟨hσ, h⟩
  · exact Or.inr ⟨hσ, h⟩

theorem mem_saturation_iff (σ : Congruence M) (B : Set A) (x : A) :
    x ∈ saturation σ B ↔ ∃ y ∈ B, σ y x := by
  change (∃ y ∈ B, σ.quotientMap y = σ.quotientMap x) ↔ ∃ y ∈ B, σ y x
  simp only [σ.quotientMap_eq_iff]

theorem IsDividingStep.properSubalgebra [Finite A] {w : S.Symbol} {t : DividingType}
    {σ : Congruence M} {C B : Set A} (h : IsDividingStep w t σ C B) :
    IsProperSubalgebraOf M C B := by
  obtain ⟨hDiv, _, hne, q, rfl⟩ := h
  obtain ⟨hB, hnt, _, _⟩ := hDiv.2.2.2
  refine ⟨⟨?_, hne⟩, lt_of_le_not_ge Set.inter_subset_left ?_⟩
  · intro f a ha
    refine ⟨hB f a (fun i => (ha i).1), ?_⟩
    change σ.quotientMap (M.op f a) = q
    have heq : (fun i => σ.quotientMap (a i)) = fun _ => q :=
      funext (fun i => (ha i).2)
    rw [σ.quotientMap.map_op, heq]
    obtain ⟨b, _, hb⟩ := hne
    rw [← (show σ.quotientMap b = q from hb), ← σ.quotientMap.map_op, (hDiv.1.1 f).2 b]
  · intro hle
    let _ := hnt
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (quotientImage σ B)
    have hall (z : quotientImage σ B) : z.val = q := by
      obtain ⟨b, hb, hz⟩ := z.property
      exact hz.symm.trans (hle hb).2
    exact hxy (Subtype.ext ((hall x).trans (hall y).symm))

theorem IsStep.properSubalgebra [Finite A] {w : S.Symbol} {T : StepType M}
    {C B : Set A} (h : IsStep w T C B) : IsProperSubalgebraOf M C B := by
  cases T with
  | BA => exact h.2.1
  | C => exact h.2.1
  | S => exact h.2.1
  | D σ => exact IsDividingStep.properSubalgebra h
  | L σ => exact IsDividingStep.properSubalgebra h
  | PC σ => exact IsDividingStep.properSubalgebra h
  | multiple t => exact h.2.2.1

theorem IsStrongIn.refl [Finite A] {w : S.Symbol} {B : Set A}
    (hM : IsStrongAmbient M w) (hB : IsNonemptySubalgebra M B) :
    IsStrongIn M w B B :=
  ⟨{ ambient := hM
     length := 0
     domain := fun _ => B
     first := rfl
     last := rfl
     subalgebra := fun _ => hB
     label := Fin.elim0
     chainType := fun i => Fin.elim0 i
     step := fun i => Fin.elim0 i }⟩

theorem IsStrongIn.subset [Finite A] {w : S.Symbol} {C B : Set A}
    (h : IsStrongIn M w C B) : C ⊆ B := by
  obtain ⟨c⟩ := h
  have hsub : ∀ i, c.domain i ⊆ B := by
    intro i
    induction i using Fin.induction with
    | zero => rw [c.first]
    | succ i hi =>
      have hs : IsStep w (c.label i) (c.domain i.succ) (c.domain i.castSucc) := c.step i
      exact hs.properSubalgebra.2.le.trans hi
  rw [← c.last]
  exact hsub _

end TopicsUA.CSP.Strong
