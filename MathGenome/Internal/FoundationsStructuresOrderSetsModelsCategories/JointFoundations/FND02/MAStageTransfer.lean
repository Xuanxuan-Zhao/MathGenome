import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAStageTransfer
import Mathlib.ModelTheory.Skolem
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MAStageTransfer
open Core Core.Names Core.Forcing Core.ForcingSyntax Core.MAIteration Core.MAStageTransfer

variable {α : Type}
abbrev Pred (α : Type) := (M : Type w) → [Nonempty M] → (M → M → Prop) → (α → M) → Prop

/-- A single formula works in every membership structure in this universe. -/
def D (P : Pred.{w} α) := ∃ f : Form α, ∀ (M : Type w) [Nonempty M] E v,
  Core.satisfies E f v ↔ P M E v

variable {P Q : Pred.{w} α}

theorem conjD (h : D P) (k : D Q) :
    D (α := α) (fun M [_] E v => P M E v ∧ Q M E v) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨p ⊓ q, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  exact Formula.realize_inf.trans (and_congr (h M E v) (k M E v))

theorem negD (h : D P) : D (α := α) (fun M [_] E v => ¬ P M E v) := by
  obtain ⟨p,h⟩ := h
  refine ⟨p.not, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  exact Formula.realize_not.trans (not_congr (h M E v))

theorem impD (h : D P) (k : D Q) :
    D (α := α) (fun M [_] E v => P M E v → Q M E v) := by
  obtain ⟨p,h⟩ := negD (conjD h (negD k))
  exact ⟨p, fun M _ E v => (h M E v).trans (by simp)⟩

theorem iffD (h : D P) (k : D Q) :
    D (α := α) (fun M [_] E v => P M E v ↔ Q M E v) := by
  obtain ⟨p,h⟩ := conjD (impD h k) (impD k h)
  exact ⟨p, fun M _ E v => (h M E v).trans iff_iff_implies_and_implies.symm⟩

theorem orD (h : D P) (k : D Q) :
    D (α := α) (fun M [_] E v => P M E v ∨ Q M E v) := by
  obtain ⟨p,h⟩ := impD (negD h) k
  exact ⟨p, fun M _ E v => (h M E v).trans (by tauto)⟩

variable {R : (M : Type w) → [Nonempty M] → (M → M → Prop) → (α → M) → M → Prop}
theorem allD (h : D (α := Option α) (fun M [_] E v => R M E (fun i => v (some i)) (v none))) :
    D (α := α) (fun M [_] E v => ∀ x, R M E v x) := by
  obtain ⟨p,h⟩ := h
  refine ⟨Core.univ p, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  exact (univClause v p).trans (forall_congr' fun x => h M E (fun i => i.elim x v))

theorem exD (h : D (α := Option α) (fun M [_] E v => R M E (fun i => v (some i)) (v none))) :
    D (α := α) (fun M [_] E v => ∃ x, R M E v x) := by
  obtain ⟨p,h⟩ := h
  refine ⟨Core.exist p, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  exact (existClause v p).trans (exists_congr fun x => h M E (fun i => i.elim x v))

theorem memD (x y : α) : D.{w} (α := α) (fun _ [_] E v => E (v x) (v y)) :=
  ⟨Core.mem x y, fun _ _ _ _ => Iff.rfl⟩
theorem eqD (x y : α) : D.{w} (α := α) (fun _ [_] _ v => v x = v y) :=
  ⟨Core.eq x y, fun _ _ _ _ => Iff.rfl⟩

local macro "logicD" : tactic => `(tactic| with_reducible
  first | apply memD | apply eqD | apply conjD | apply iffD | apply orD | apply negD
        | apply impD | apply exD | apply allD)

theorem pairD (x y z : α) : D.{w} (α := α) (fun _ [_] E v => kuratowski E (v x) (v y) (v z)) := by
  unfold kuratowski twoSet
  repeat' logicD

theorem graphD (f x y : α) :
    D.{w} (α := α) (fun _ [_] E v => graphValue E (v f) (v x) (v y)) := by
  unfold graphValue
  repeat' first | logicD | with_reducible apply pairD

theorem fnD (f d : α) :
    D.{w} (α := α) (fun _ [_] E v => graphOn E (v f) (v d)) := by
  unfold graphOn ExistsUnique
  repeat' first | logicD | with_reducible apply graphD | with_reducible apply pairD

theorem nameD (P x : α) :
    D.{w} (α := α) (fun _ [_] E v => isName E (v P) (v x)) := by
  unfold isName
  repeat' first | logicD | with_reducible apply pairD

theorem preD (P R : α) :
    D.{w} (α := α) (fun _ [_] E v => isPreorder E (v P) (v R)) := by
  unfold isPreorder stronger
  repeat' first | logicD | with_reducible apply graphD | with_reducible apply pairD

theorem topD (P R p : α) :
    D.{w} (α := α) (fun _ [_] E v => greatest E (v P) (v R) (v p)) := by
  unfold greatest stronger
  repeat' first | logicD | with_reducible apply graphD

theorem omegaD (o : α) :
    D.{w} (α := α) (fun _ [_] E v => Omega.leastInductive E (v o)) := by
  unfold Omega.leastInductive Omega.inductiveSet Omega.incl Omega.voidSet Omega.nextSet
  repeat' first | logicD

theorem sizeD (a b : α) :
    D.{w} (α := α) (fun _ [_] E v => sameSize E (v a) (v b)) := by
  unfold sameSize isRange
  repeat' first | logicD | with_reducible apply fnD | with_reducible apply graphD

theorem ordD (a : α) :
    D.{w} (α := α) (fun _ [_] E v => isOrdSet E (v a)) := by
  exact ⟨Core.ordinal a, fun _ _ E v => (ordinalRealize E v a).2.1⟩

theorem succD (o l : α) :
    D.{w} (α := α) (fun _ [_] E v => isSuccessorCardinal E (v o) (v l)) := by
  unfold isSuccessorCardinal isInitial
  repeat' first | logicD | with_reducible apply ordD | with_reducible apply sizeD

theorem condD (X b o p : α) :
    D.{w} (α := α) (fun _ [_] E v => Cohen.condition E (v X) (v b) (v o) (v p)) := by
  unfold Cohen.condition setIncl Omega.finiteSeq
  repeat' first | logicD | with_reducible apply fnD | with_reducible apply graphD | with_reducible apply sizeD

theorem dataD (u o z b X B P R : α) :
    D.{w} (α := α) (fun _ [_] E v => Cohen.data E (v u) (v o) (v z) (v b) (v X) (v B) (v P) (v R)) := by
  unfold Cohen.data Omega.voidSet Omega.nextSet isProduct isMaps Cohen.order setIncl
  repeat' first | logicD | with_reducible apply omegaD | with_reducible apply condD | with_reducible apply pairD | with_reducible apply fnD

theorem copyD (o l z u x y : α) :
    D.{w} (α := α) (fun _ [_] E v => cohenCopy E (v o) (v l) (v z) (v u) (v x) (v y)) := by
  unfold cohenCopy injection isRange isForcing isPoset stronger
  repeat' first | logicD | with_reducible apply dataD | with_reducible apply fnD | with_reducible apply graphD | with_reducible apply preD | with_reducible apply topD

theorem trivD (z x y : α) :
    D.{w} (α := α) (fun _ [_] E v => MAIteration.trivial E (v z) (v x) (v y)) := by
  unfold MAIteration.trivial
  repeat' first | logicD | with_reducible apply pairD

open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem oneD (q : ClassRec.Rel 1) (o x y : α) :
    D.{w} (α := α) (fun _ [_] E v => instanceRel E q (fun _ => v o) (v x) (v y)) :=
  ⟨app q (fun _ => o) x y, fun _ _ _ v => appReal q (fun _ => o) x y v⟩

theorem zeroD (q : ClassRec.Rel 0) (x y : α) :
    D.{w} (α := α) (fun _ [_] E v => instanceRel E q Fin.elim0 (v x) (v y)) := by
  refine ⟨app q Fin.elim0 x y, fun M _ E v => ?_⟩
  have h := appReal (E := E) q Fin.elim0 x y v
  rw [show v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from funext fun i => Fin.elim0 i] at h
  exact h

theorem lawsD (N : Names.Codes) :
    D.{w} (α := α) (fun _ [_] E _ => laws E N) := by
  unfold laws rankLaw total ExistsUnique name check generic val nameRank subname
  repeat' first | logicD | with_reducible apply oneD | with_reducible apply zeroD
                | with_reducible apply pairD | with_reducible apply graphD
                | with_reducible apply nameD | with_reducible apply ordD

theorem testD (T : Atomic.Test) (P R x y p : α) :
    D.{w} (α := α) (fun _ [_] E v => Atomic.test E T (v P) (v R) (v x) (v y) (v p)) := by
  refine ⟨Formula.relabel ![P,R,x,y,p] T, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  unfold Atomic.test Core.satisfies
  rw [Formula.realize_relabel, show v ∘ ![P,R,x,y,p] = ![v P,v R,v x,v y,v p] by
    funext i; fin_cases i <;> rfl]

theorem validD (C : Atomic.Codes) (P R : α) :
    D.{w} (α := α) (fun _ [_] E v => Mixing.valid E C (v P) (v R)) := by
  unfold Mixing.valid Atomic.clauses Atomic.regular Atomic.both Atomic.memberStep
    Atomic.subStep Atomic.denseAt stronger
  repeat' first | logicD | with_reducible apply graphD | with_reducible apply testD

theorem forceD (C : Atomic.Codes) {β : Type} {n : ℕ} (t : Tree β n)
    (P R p : α) (a : β → α) (b : Fin n → α) :
    D.{w} (α := α) (fun _ [_] E v =>
      forces E C (v P) (v R) Set.univ (v ∘ a) t (v ∘ b) (v p)) := by
  obtain ⟨f,h⟩ := forcingFormula.{w} C t P R p ⊤ a b
  refine ⟨f, fun M _ E v => ?_⟩
  let _ := Core.interpret E
  have e : {x | satisfies E (⊤ : Form (Option α)) (fun i => i.elim x v)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Formula.realize_top.mpr True.intro
  simpa only [e] using h E v

theorem belowD (C : Atomic.Codes) (P R Q S x y p : α) :
    D.{w} (α := α) (fun _ [_] E v =>
      TwoStep.below E C (v P) (v R) (v Q) (v S) (v x) (v y) (v p)) := by
  obtain ⟨f,h⟩ := forceD.{w} C TwoStep.edge P R p ![S,Q,Q] ![y,x]
  refine ⟨f, fun M _ E v => ?_⟩
  rw [h M E v]
  dsimp only
  rw [show v ∘ ![S,Q,Q] = ![v S,v Q,v Q] by funext i; fin_cases i <;> rfl,
    show v ∘ ![y,x] = ![v y,v x] by funext i; fin_cases i <;> rfl]
  rfl

theorem countD (C : Atomic.Codes) (P R X cw Q p : α) :
    D.{w} (α := α) (fun _ [_] E v =>
      forces E C (v P) (v R) Set.univ ![v X,v cw,v Q] (.ex Successor.number) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := forceD.{w} C (.ex Successor.number) P R p ![X,cw,Q] Fin.elim0
  refine ⟨f, fun M _ E v => ?_⟩
  rw [h M E v]
  dsimp only
  rw [show v ∘ ![X,cw,Q] = ![v X,v cw,v Q] by funext i; fin_cases i <;> rfl,
    show v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from funext fun i => Fin.elim0 i]

theorem branchD (C : Atomic.Codes) (φ : Form (Fin 6)) (P R m l z u q s p : α) :
    D.{w} (α := α) (fun _ [_] E v =>
      forces E C (v P) (v R) Set.univ ![v m,v l,v z,v u,v q,v s] (parse φ) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := forceD.{w} C (parse φ) P R p ![m,l,z,u,q,s] Fin.elim0
  refine ⟨f, fun M _ E v => ?_⟩
  rw [h M E v]
  dsimp only
  rw [show v ∘ ![m,l,z,u,q,s] = ![v m,v l,v z,v u,v q,v s] by
    funext i; fin_cases i <;> rfl,
    show v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from funext fun i => Fin.elim0 i]

section
variable {M : Type w} [Nonempty M] (E : M → M → Prop) (C : Atomic.Codes) (P R Q S t : M)
local notation "IN" => Atomic.test E C.member P R
local notation "LE" => TwoStep.below E C P R Q S

theorem factor_iff : TwoStep.Factor E C P R Q S t ↔
    isName E P Q ∧ isName E P S ∧ isName E P t ∧
    (∀ p, E p P → IN t Q p) ∧
    (∀ p x, E p P → isName E P x → IN x Q p → LE x t p) ∧
    (∀ p x, E p P → isName E P x → IN x Q p → LE x x p) ∧
    ∀ p x y z, E p P → isName E P x → isName E P y → isName E P z →
      IN x Q p → IN y Q p → IN z Q p → LE x y p → LE y z p → LE x z p :=
  ⟨fun h => ⟨h.carrier,h.order,h.top,h.mem,h.greatest,h.refl,h.trans⟩,
   fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
end

theorem safeD (C : Atomic.Codes) (P R q s t l o : α) :
    D.{w} (α := α) (fun _ [_] E v =>
      Safe E C (v P) (v R) (v q) (v s) (v t) (v l) (v o)) := by
  unfold Safe Successor.forcedCcc Successor.forcedAnti stronger
  simp only [factor_iff]
  repeat' first | logicD | with_reducible apply nameD | with_reducible apply graphD
                | with_reducible apply testD | with_reducible apply belowD | with_reducible apply countD

theorem testsD (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)) (o l z u : α) :
    D.{w} (α := α) (fun _ [_] E v => Tests E C N φ (v o) (v l) (v z) (v u)) := by
  unfold Tests check
  repeat' first | logicD | with_reducible apply preD | with_reducible apply topD
                | with_reducible apply validD | with_reducible apply oneD
                | with_reducible apply copyD | with_reducible apply trivD
                | with_reducible apply safeD | with_reducible apply nameD
                | with_reducible apply branchD

/-- Keep all finite hypotheses inside the transferred formula. ZF itself
is transferred separately, one sentence at a time. -/
theorem implicationD (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)) :
    D.{w} (α := Fin 4) (fun _ [_] E v =>
      laws E N → Omega.leastInductive E (v 0) → isSuccessorCardinal E (v 0) (v 1) →
      Omega.voidSet E (v 2) → Omega.nextSet E (v 2) (v 3) → E (v 2) (v 1) →
      Tests E C N φ (v 0) (v 1) (v 2) (v 3)) := by
  unfold Omega.voidSet Omega.nextSet
  repeat' first | logicD | with_reducible apply lawsD | with_reducible apply omegaD
                | with_reducible apply succD | with_reducible apply testsD

/-- The membership reduct of the Skolem closure of the four parameters.
Its universe stays unchanged even for a ground in Type 0. -/
private theorem parameterHull {A : Type w} [Nonempty A] [L.Structure A] (v : Fin 4 → A) :
    ∃ H : L.ElementarySubstructure A, Countable H ∧ Set.range v ⊆ H := by
  let : Countable L.Symbols := by
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, PLift (n = 2)))
    infer_instance
  let : Countable (Σ n, (L.sum L.skolem₁).Functions n) :=
    Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
      (max_le le_rfl Cardinal.mk_le_aleph0))
  let S := Substructure.closure (L.sum L.skolem₁) (Set.range v)
  exact ⟨S.elementarySkolem₁Reduct, (Set.countable_range v).substructure_closure _,
    Substructure.subset_closure⟩

theorem lift : Specs.JointFoundations.FND02.MAStageTransfer.lift_type.{w} := by
  intro C N φ small A ne E o l z u zf ac law om sc hz hu zl
  let _ := Core.interpret E
  let v : Fin 4 → A := ![o,l,z,u]
  obtain ⟨H,hc,hv⟩ := parameterHull v
  let a : Fin 4 → H := fun i => ⟨v i,hv ⟨i,rfl⟩⟩
  let : Nonempty H := ⟨a 0⟩
  let J : H → H → Prop := fun x y => E x.val y.val
  have induced : Core.interpret J = (inferInstance : L.Structure H) := by
    apply FirstOrder.Language.Structure.ext
    · funext n f
      exact nomatch f
    · rfl
  have agree {β : Type} (g : Form β) (b : β → H) :
      Core.satisfies E g (H.subtype ∘ b) ↔ Core.satisfies J g b := by
    dsimp only [Core.satisfies]
    rw [induced]
    exact H.subtype.map_formula g b
  have sentence (σ : L.Sentence) (h : Core.satisfies E σ default) :
      Core.satisfies J σ default := by
    apply (agree σ default).mp
    rw [Unique.eq_default (H.subtype ∘ (default : Empty → H))]
    exact h
  have hzfc : modelsZF J := fun σ h => sentence σ (zf σ h)
  obtain ⟨f,hf⟩ := implicationD.{w} C N φ
  have hs : Core.satisfies J f a :=
    (hf H J a).mpr (small J (a 0) (a 1) (a 2) (a 3) hzfc (sentence choiceAx ac))
  have hb : Core.satisfies E f v := (agree f a).mpr hs
  exact (hf A E v).mp hb law om sc hz hu zl

end JointFoundations.FND02.MAStageTransfer
