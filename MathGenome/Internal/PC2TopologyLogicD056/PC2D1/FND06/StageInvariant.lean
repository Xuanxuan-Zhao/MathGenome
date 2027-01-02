import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageInvariant
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.StageInvariant
open InternalIteration InternalEvaluation Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type}

private theorem onD (f a : α) : D E (fun s => graphOn E (s f) (s a)) :=
  FiniteClosure.Local.graphOnD (⟨M,inferInstance,E⟩ : Iteration.Stage) f a

private theorem subsetD (i j : α) : D E (fun s => setIncl E (s i) (s j)) :=
  FiniteClosure.Local.inclD (⟨M,inferInstance,E⟩ : Iteration.Stage) i j

set_option maxHeartbeats 3000000

private theorem PairDef (p x y z : α) :
    D E (fun s => Pair E (s p) (s x) (s y) (s z)) := by
  unfold Pair
  repeat' first
    | apply pairD | apply graphD | apply D.and | apply D.ex

private theorem PairBeforeDef (x y a b : α) :
    D E (fun s => PreExtender.PairBefore E (s x) (s y) (s a) (s b)) := by
  unfold PreExtender.PairBefore PreExtender.Maximum
  repeat' first
    | apply D.mem | apply eqD | apply D.and | apply D.ex
    | apply orD

private theorem CodingDef (p a : α) :
    D E (fun s => Coding E (s p) (s a)) := by
  unfold Coding ExistsUnique
  repeat' first
    | apply PairDef | apply PairBeforeDef | apply D.ord | apply D.mem
    | apply eqD | apply D.and | apply D.imp | apply D.all
    | apply D.ex | apply iffD

private theorem BoundDef (v : α) :
    D E (fun s => InternalIteration.Bound E (s v)) := by
  unfold InternalIteration.Bound InternalIteration.Zero Next
  repeat' first
    | apply onD | apply subsetD | apply D.ord | apply graphD
    | apply D.mem | apply eqD | apply D.and | apply D.neg
    | apply D.imp | apply D.all | apply D.ex | apply iffD
    | apply orD

private theorem NameDef (C f a x : α) :
    D E (fun s => Name E (s C) (s f) (s a) (s x)) := by
  unfold Name
  repeat' first
    | apply pairD | apply graphD | apply D.and | apply D.ex

private theorem AtomEqDef (p k g f a h b : α) :
    D E (fun s => Atom E (s p) (s k) (s g) Eq (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first
    | apply PairDef | apply graphD | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply D.ex
    | apply iffD

private theorem AtomEDef (p k g f a h b : α) :
    D E (fun s => Atom E (s p) (s k) (s g) E (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first
    | apply PairDef | apply graphD | apply D.mem | apply D.and
    | apply D.imp | apply D.all | apply D.ex | apply iffD

private theorem CollapseDef (P k r g C : α) :
    D E (fun s => Collapse E (s P) (s k) (s r) (s g) (s C)) := by
  unfold Collapse Rep
  repeat' first
    | apply CodingDef | apply AtomEqDef | apply AtomEDef | apply NameDef
    | apply pairD | apply onD | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply D.ex
    | apply iffD

private theorem StepDef (t : M) (v G i T C : α) :
    D E (fun s => Step E t (s v) (s G) (s i) (s T) (s C)) := by
  unfold Step Pad Active InternalIteration.Zero Le
  repeat' first
    | apply CollapseDef | apply NameDef | apply graphC | apply pairD
    | apply graphD | apply D.mem | apply eqD | apply D.and
    | apply D.neg | apply D.all | apply D.ex | apply iffD
    | apply orD

private theorem CalculationDef (t : M) (j v G U : α) :
    D E (fun s => Calculation E t (s j) (s v) (s G) (s U)) := by
  unfold Calculation Next InternalIteration.Zero
  repeat' first
    | apply BoundDef | apply StepDef | apply onD | apply graphD
    | apply D.mem | apply eqD | apply D.and | apply D.neg
    | apply D.imp | apply D.all | apply D.ex | apply iffD
    | apply orD

private theorem AncestorDef (o t : M) (i j : α) :
    D E (fun s => Ancestor E o t (s i) (s j)) := by
  unfold Ancestor Node Link Parent Pad Active InternalIteration.Zero Le Next
  repeat' first
    | apply graphC | apply pairD | apply memC | apply D.mem
    | apply eqD | apply D.and | apply D.neg | apply D.imp
    | apply D.all | apply D.ex | apply iffD | apply orD

private theorem PrefixDef (o t : M) (h : α) :
    D E (fun s => Prefix E o t (s h)) := by
  unfold Prefix ExistsUnique
  repeat' first
    | apply graphC | apply memC | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply D.ex

private theorem CoherentDef (h v G U w F H : α) :
    D E (fun s => Coherent E (s h) (s v) (s G) (s U) (s w) (s F) (s H)) := by
  unfold Coherent Le
  repeat' first
    | apply subsetD | apply NameDef | apply graphD | apply D.mem
    | apply eqD | apply D.and | apply D.imp | apply D.all
    | apply orD

section
variable {δ : TupleForm 4} {φ μ : TupleForm 6} (uni : InternalEvaluation.Uniform E δ φ μ)
include uni

private theorem domainD (o t : M) (i x : α) : D E (fun s => Domain E o t (s i) (s x)) := by
  refine ⟨Fin 4,inferInstance,δ,![.inr o,.inr t,.inl i,.inl x],?_⟩
  intro v
  refine Iff.trans ?_ (uni.1 o t (v i) (v x))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

private theorem nameD (o t : M) (i f a x : α) :
    D E (fun s => QuotientName E o t (s i) (s f) (s a) (s x)) := by
  refine ⟨Fin 6,inferInstance,φ,![.inr o,.inr t,.inl i,.inl f,.inl a,.inl x],?_⟩
  intro v
  refine Iff.trans ?_ (uni.2.1 o t (v i) (v f) (v a) (v x))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

private theorem mapD (o t : M) (i j x y : α) :
    D E (fun s => Map E o t (s i) (s j) (s x) (s y)) := by
  refine ⟨Fin 6,inferInstance,μ,![.inr o,.inr t,.inl i,.inl j,.inl x,.inl y],?_⟩
  intro v
  refine Iff.trans ?_ (uni.2.2 o t (v i) (v j) (v x) (v y))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

private theorem CoversDef (o t : M) (h A v G : α) :
    D E (fun s => Covers E o t (s h) (s A) (s v) (s G)) := by
  unfold Covers Le
  repeat' first
    | apply domainD uni | apply graphD | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply orD

private theorem boundsDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ A, ∃ v D U, Calculation E t (s idx) v D U ∧ Covers E o t (s idx) A v D ∧
    ∀ w, InternalIteration.Bound E w → setIncl E v w → ∃ F G, Calculation E t (s idx) w F G) := by
  repeat' first
    | apply CalculationDef | apply BoundDef | apply subsetD | apply CoversDef uni
    | apply D.and | apply D.imp | apply D.all | apply D.ex

omit uni in
private theorem overlapDef (t : M) (idx : α) :
    D E (fun s =>
    ∀ v D U w F G, Calculation E t (s idx) v D U → Calculation E t (s idx) w F G →
    Coherent E (s idx) v D U w F G) := by
  repeat' first
    | apply CalculationDef | apply CoherentDef | apply D.imp | apply D.all

private theorem restrictCutDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ v D U, Calculation E t (s idx) v D U → ∀ j T, Le E j (s idx) →
    graphValue E D j T → ∀ x, E x T → Domain E o t j x) := by
  unfold Le
  repeat' first
    | apply CalculationDef | apply domainD uni | apply graphD | apply D.mem
    | apply eqD | apply D.imp | apply D.all | apply orD

private theorem exactCutDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ v D U, Calculation E t (s idx) v D U → ∀ j T, Le E j (s idx) →
    graphValue E D j T → ∀ x, E x T ↔ E x v ∧ Domain E o t j x) := by
  unfold Le
  repeat' first
    | apply CalculationDef | apply domainD uni | apply graphD | apply D.mem
    | apply eqD | apply D.imp | apply D.all | apply orD | apply iffD | apply D.and

private theorem restrictNameDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ v D U, Calculation E t (s idx) v D U → ∀ i C, E i (s idx) →
    graphValue E U i C → ∀ f a x, Name E C f a x → QuotientName E o t i f a x) := by
  repeat' first
    | apply CalculationDef | apply NameDef | apply nameD uni | apply graphD
    | apply D.mem | apply D.imp | apply D.all

private theorem functionalDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ i, E i (s idx) → ∀ f a x y, QuotientName E o t i f a x → QuotientName E o t i f a y → x = y) := by
  repeat' first
    | apply nameD uni | apply D.mem | apply eqD | apply D.imp
    | apply D.all

private theorem transDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ j, Le E j (s idx) → ∀ x, Domain E o t j x → ∀ y, E y x → Domain E o t j y) := by
  unfold Le
  repeat' first
    | apply domainD uni | apply D.mem | apply eqD | apply D.imp
    | apply D.all | apply orD

private theorem identityDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ j, Le E j (s idx) → ∀ x y, Map E o t j j x y ↔ Domain E o t j x ∧ x = y) := by
  unfold Le
  repeat' first
    | apply domainD uni | apply mapD uni | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply iffD
    | apply orD

private theorem totalDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ i j, Le E j (s idx) → Ancestor E o t i j → ∀ x, Domain E o t i x →
    ∃! y, Map E o t i j x y) := by
  unfold Le ExistsUnique
  repeat' first
    | apply AncestorDef | apply domainD uni | apply mapD uni | apply D.mem
    | apply eqD | apply D.and | apply D.imp | apply D.all
    | apply D.ex | apply orD

private theorem composeDef (o t : M) (idx : α) :
    D E (fun s =>
    ∀ i j l, Le E l (s idx) → Ancestor E o t i j → Ancestor E o t j l →
    ∀ x z, Map E o t i l x z ↔ ∃ y, Map E o t i j x y ∧ Map E o t j l y z) := by
  unfold Le
  repeat' first
    | apply AncestorDef | apply mapD uni | apply D.mem | apply eqD
    | apply D.and | apply D.imp | apply D.all | apply D.ex
    | apply iffD | apply orD
end

/-- The eleven component formulas are combined at the same free stage variable. -/
theorem result_conditional : Expected.result.{u} := by
  intro V inst r _ δ φ μ uni o t α x
  have d := (PrefixDef (E := r) o t x).and (
    (boundsDef uni o t x).and (
    (overlapDef t x).and (
    (restrictCutDef uni o t x).and (
    (exactCutDef uni o t x).and (
    (restrictNameDef uni o t x).and (
    (functionalDef uni o t x).and (
    (transDef uni o t x).and (
    (identityDef uni o t x).and (
    (totalDef uni o t x).and (composeDef uni o t x))))))))))
  apply d.cong
  intro v
  constructor
  · rintro ⟨a,b,c,d,cut,e,f,g,h,i,j⟩
    exact ⟨a,b,c,d,cut,e,f,g,h,i,j⟩
  · intro h
    exact ⟨h.prefixOK,
      h.bounds,
      h.overlap,
      h.restrictCut,
      h.exactCut,
      h.restrictName,
      h.functional,
      h.trans,
      h.identity,
      h.total,
      h.compose⟩

end PC2D1.FND06.StageInvariant

universe v8_closure_9683fcbe3564ed6d_u0
theorem _root_.«PC2D1».«FND06».«StageInvariant».«result» : _root_.«PC2D1».«FND06».«StageInvariant».«Expected».«result».{v8_closure_9683fcbe3564ed6d_u0} :=
  @_root_.«PC2D1».«FND06».«StageInvariant».«result_conditional».{v8_closure_9683fcbe3564ed6d_u0}
