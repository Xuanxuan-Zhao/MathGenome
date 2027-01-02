import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddDefinability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Relativize

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalOddDefinability
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 ResponseTree
universe u
variable {M : Type u} {W : World M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- The hierarchy equations constrain these two families of entries. The signed
evaluation tables only consult entries of these shapes, even at internal arities. -/
def Rows (W : World M) (A B : Stage M) :=
  (∀ i j p c δ x, Internal.L W A i j p c δ x ↔ Internal.L W B i j p c δ x) ∧
  ∀ i δ k x, Internal.D W A i δ k x ↔ Internal.D W B i δ k x

theorem atomHolds {A B : Stage M} (e : Rows W A B) {R : M → M → Prop} {c b}
    (h : Internal.atom W R c b) : Internal.holds W A b ↔ Internal.holds W B b := by
  rcases h with ⟨_,rfl⟩|⟨t,v,w,y,z,tag,_,_,_,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,_,_,_,_,_,rfl⟩|⟨i,v,w,x,y,z,u,_,_,_,_,_,rfl⟩
  · simp [Internal.holds,zero_ne_pair]
  · rcases tag with rfl|rfl|rfl <;> simp [Internal.holds,pairEq,numEq]
  · simpa [Internal.holds,pairEq,numEq,Internal.L] using e.1 i j p y z u
  · simpa [Internal.holds,pairEq,numEq,Internal.D] using e.2 i y z u

theorem truthOfRows {A B : Stage M} (e : Rows W A B) (η n κ δ x c : M) :
    Internal.truth W A η n κ δ x c → Internal.truth W B η n κ δ x c := by
  rintro ⟨g,h,f⟩
  refine ⟨g,h,?_⟩
  intro s a z j
  rcases f s a z j with ⟨b,t,r⟩|r
  · exact .inl ⟨b,t,by rwa [← atomHolds e t]⟩
  · exact .inr r

theorem completeEq {A B : M → Stage M} {η} (e : Rows W (A η) (B η)) (n κ δ x : M) :
    Internal.completeType W A η n κ δ x = Internal.completeType W B η n κ δ x :=
  Set.ext fun _ => and_congr_right fun _ =>
    ⟨truthOfRows e _ _ _ _ _ _,truthOfRows (W := W) (A := B η) (B := A η)
      ⟨fun _ _ _ _ _ _ => (e.1 _ _ _ _ _ _).symm,fun _ _ _ _ => (e.2 _ _ _ _).symm⟩ _ _ _ _ _ _⟩

theorem rowsStep {A B : M → Stage M} (ha : Hierarchy W A) (hb : Hierarchy W B)
    {η} (o : IsOrdinal W.r η) (ih : ∀ ν, W.r ν η → Rows W (A ν) (B ν)) :
    Rows W (A η) (B η) := by
  have ct (ν) (h : W.r ν η) := completeEq (A := A) (B := B) (η := ν) (ih ν h)
  constructor
  · intro i j p c δ x
    rw [(ha η o).1,(hb η o).1]
    unfold Internal.LowerClause Internal.Realizes
    apply and_congr_right; intro
    apply and_congr_right; intro
    apply and_congr_right; intro
    apply and_congr_right; intro
    apply and_congr_right; intro
    refine exists_congr fun ν => exists_congr fun τ => exists_congr fun b => exists_congr fun z =>
      and_congr_right fun h => ?_
    rw [ct ν h]
  · intro i δ κ x
    rw [(ha η o).2,(hb η o).2]
    unfold Internal.ElasticClause Internal.Realizes
    iterate 6 apply and_congr_right; intro
    refine exists_congr fun ζ => and_congr_right fun h => ?_
    simp only [ct ζ ((h ζ).mpr (.inr rfl))]

section
open D01_09c2.Uniform
variable {α : Type}
theorem uRows (l d a b : α) : U.{u} (fun W s => Rows W ⟨s l,s d⟩ ⟨s a,s b⟩) := by
  unfold Rows Internal.L Internal.D
  repeat' first | apply U.all | apply U.and | apply U.iff | apply Uniform.tmem
                | refine var _ | apply Uniform.tpair
end

variable [Nonempty M] {A B : {C // Hierarchy W C}}

/-- Fix the two defining formulas externally. The induction predicate compares
their outputs at the given ordinal, so internal Foundation applies. -/
theorem definedRows (Z : SetTheory.models W.r Core.ZFC) (a : Defined W A) (b : Defined W B)
    (η : M) : IsOrdinal W.r η → Rows W (A.val η) (B.val η) := by
  obtain ⟨φ,hφ⟩ := a
  obtain ⟨ψ,hψ⟩ := b
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have app {α : Type} (p : TupleForm 3) (i l d : α) : D W.r (fun s =>
      Core.satisfies W.r p ![s i,s l,s d]) :=
    ⟨_,inferInstance,p,![.inl i,.inl l,.inl d],fun _ => by
      apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
  have rows {α : Type} (l d x y : α) :
      D W.r (fun s => Rows W ⟨s l,s d⟩ ⟨s x,s y⟩) := by
    obtain ⟨p,hp⟩ := uRows.{u} (0 : Fin 4) 1 2 3
    exact ⟨_,inferInstance,p,![.inl l,.inl d,.inl x,.inl y],fun _ => hp W Z _⟩
  have test : D W.r (fun s : Unit → M => isOrdSet W.r (s ()) →
      ∀ l d x y, Core.satisfies W.r φ ![s (),l,d] → Core.satisfies W.r ψ ![s (),x,y] →
        Rows W ⟨l,d⟩ ⟨x,y⟩) := by
    repeat' first | refine D.ord _ _ | apply D.imp | apply D.all | refine app _ _ _ _
                  | refine rows _ _ _ _
  refine setInduction F (P := fun t => IsOrdinal W.r t → Rows W (A.val t) (B.val t)) ?_ ?_ η
  · apply test.cong
    intro s
    rw [← (ordinalRealize W.r (fun _ => s ()) ()).2.1]
    exact ⟨fun h o => h o _ _ _ _ ((hφ _ o _ _).mpr ⟨rfl,rfl⟩) ((hψ _ o _ _).mpr ⟨rfl,rfl⟩),
      fun h o l d x y f g => by
        obtain ⟨rfl,rfl⟩ := (hφ _ o _ _).mp f
        obtain ⟨rfl,rfl⟩ := (hψ _ o _ _).mp g
        exact h o⟩
  · intro t ih o
    exact rowsStep A.property B.property o fun ν h =>
      ih ν h ((ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (ord o) h))

theorem realizesIff (Z : SetTheory.models W.r Core.ZFC) (a : Defined W A) (b : Defined W B)
    (η δ n x κ d : M) :
    Internal.Realizes W A.val η δ n x κ d ↔ Internal.Realizes W B.val η δ n x κ d := by
  unfold Internal.Realizes
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [completeEq (A := A.val) (B := B.val) (η := η) (definedRows Z a b η h.1)]

namespace Tests
open D01_09c2.Uniform
variable {α : Type} (φ : TupleForm 3)

def Canonical : Prop :=
  ∀ {N : Type u} [Nonempty N] (U : World N), SetTheory.models U.r Core.ZFC →
    ∃ H : {C // Hierarchy U C}, ∀ η, IsOrdinal U.r η → ∀ l d,
      Core.satisfies U.r φ ![η,l,d] ↔ l = (H.val η).lower ∧ d = (H.val η).elastic

/-- Use a single formula for the hierarchy in every stage. The ordinal guard
needed to interpret it follows from the rank condition in Real. -/
def real (W : World M) (η δ n x k b : M) :=
  letI : Nonempty M := ⟨η⟩
  ∃ l d, Core.satisfies W.r φ ![η,l,d] ∧ Real W l d η δ n x k b

theorem realIff (h : Canonical.{u} φ) (Z : SetTheory.models W.r Core.ZFC)
    (a : Defined W A) (η δ n x k b : M) :
    real φ W η δ n x k b ↔ Internal.Realizes W A.val η δ n x k b := by
  obtain ⟨H,e⟩ := h W Z
  rw [realizesIff Z a (B := H) ⟨φ,e⟩]
  have eq := real_iff (W := W) (A := H.val) (η := η) (δ := δ) (n := n) (x := x)
    (κ := k) (b := b) (L := (H.val η).lower) (D := (H.val η).elastic) rfl
  constructor
  · rintro ⟨l,d,t,r⟩
    obtain ⟨rfl,rfl⟩ := (e _ r.2.2.1.1 _ _).mp t
    exact eq.mp r
  · exact fun r => ⟨_,_,(e _ r.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,eq.mpr r⟩

theorem ureal (η δ n x k b : α) : U.{u} (fun W s =>
    real φ W (s η) (s δ) (s n) (s x) (s k) (s b)) := by
  unfold real
  apply U.ex
  apply U.ex
  apply U.and
  · refine ⟨FirstOrder.Language.Formula.relabel ![some (some η),some none,none] φ,?_⟩
    intro N _ V Z s
    let _ := Core.interpret V.r
    refine FirstOrder.Language.Formula.realize_relabel.trans ?_
    apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl
  · exact uReal _ _ _ _ _ _ _ _

local macro "logicU" : tactic => `(tactic| first
  | refine Uniform.mem _ _ | refine Uniform.eq _ _ | refine Uniform.gv _ _ _
  | refine Uniform.level _ _ | refine Uniform.natural _ | refine Uniform.domain _
  | refine Uniform.inaccessible _ | refine Uniform.ord _ | refine Uniform.get _ _ _
  | refine Uniform.vec _ _ | refine Uniform.inj _ _ _ | refine Uniform.legal _ _ _
  | refine Uniform.matching _ _ _ _
  | apply U.all | apply U.ex | apply U.and | apply U.or | apply U.iff | apply U.neg | apply U.imp
  | refine Uniform.teq ?_ ?_ | refine Uniform.tmem ?_ ?_
  | refine Uniform.var _ | refine Uniform.numeral _ | apply Uniform.tpair)

theorem slotTerm (n k p t a b : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none) (s t) (s a) (s b)) := by
  unfold Internal.term Internal.derive Internal.free
  dsimp only [Option.elim, Bool.false_eq_true, ite_false, ite_true]
  repeat' logicU

theorem slotAtom (n k p t a b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none)
      (s t)) (s a) (s b)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine slotTerm _ _ _ _ _ _ | logicU

theorem slotRename (n k p a b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s p)) none (s a) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine slotAtom _ _ _ _ _ _ | logicU

theorem uFlat (m k b l r : α) :
    U.{u} (fun W s => flat W (s m) (s k) (s b) (s l) (s r)) := by
  unfold flat initialSlots Internal.slots Internal.Succ
  simp only [Set.ext_iff,Set.mem_ofPred_eq]
  repeat' first | refine slotRename _ _ _ _ _ | logicU

theorem uLabels (n t : α) : U.{u} (fun W s => Internal.labels W (s n) (s t)) := by
  have e : U.{u} (fun W s => Internal.Vec W (s n) (s t) ∧
      ∀ i, W.r i (s n) → ∃ y, y = W.pair (W.num 0) i ∧ Internal.Get W (s t) i y) := by
    repeat' logicU
  exact e.congr fun W _ s => by simp [Internal.labels]

theorem uLower (n m p τ d κ b : α) : U.{u} (fun W s =>
    Internal.Lower W (s n) (s m) (s p) (s τ) (s d) (s κ) (s b)) := by
  unfold Internal.Lower Internal.pack
  repeat' first | refine uLabels _ _ | logicU

theorem uElastic (n b : α) : U.{u} (fun W s => Internal.Elastic W (s n) (s b)) := by
  unfold Internal.Elastic
  repeat' first | refine uLabels _ _ | logicU

def reply (W : World M) (δ θ l n κ r τ d : M) :=
  (Internal.Record W n τ d ∧ Inacc W τ ∧ W.r θ τ ∧ W.r τ δ) ∧
  Internal.Elastic W n d ∧ bareLower W n τ d l κ r ∧
  ∀ η x, real φ W η δ n x τ d → ∀ a S, Internal.Get W x l a → Internal.Get W x (W.num 0) S →
    W.r δ a ∧ inV W S a ∧ twoBelow W η a

theorem uFirst (x S : α) : U.{u} (fun W s => Internal.Get W (s x) (W.num 0) (s S)) := by
  have e : U.{u} (fun W s => ∃ i, i = W.num 0 ∧ Internal.Get W (s x) i (s S)) := by
    repeat' logicU
  exact e.congr fun _ _ _ => by simp

theorem uReply (δ θ l n κ r τ d : α) : U.{u} (fun W s =>
    reply φ W (s δ) (s θ) (s l) (s n) (s κ) (s r) (s τ) (s d)) := by
  unfold reply Internal.Record bareLower initialSlots twoBelow Internal.Succ
  repeat' first | refine uFirst _ _ | refine uElastic _ _ | refine uLower _ _ _ _ _ _ _
                | refine ureal φ _ _ _ _ _ _ | logicU

def realize (answer : Bool) (W : World M) (S B δ K w g : M) :=
  ∃ l m x η τ d, Internal.pack W m τ d = w ∧ Internal.Succ W K l ∧ Internal.Succ W l m ∧
    (if answer then twoBelow W η B else Internal.Succ W B η) ∧
    real φ W η δ m x τ d ∧ Internal.Get W x (W.num 0) S ∧ Internal.Get W x l B ∧
    ∀ i, W.r i K → ∃ j y, Internal.Succ W i j ∧ W.r j l ∧
      graphValue W.r g i y ∧ Internal.Get W x j (W.pair i y)

def legalAnswer (W : World M) (δ θ J Q w : M) :=
  ∃ l m κ b r τ d u, graphValue W.r J Q u ∧ u = Internal.pack W m κ b ∧
    flat W m κ b l r ∧ Internal.pack W m τ d = w ∧ reply φ W δ θ l m κ r τ d

def requestAt (W : World M) (J Q K κ u r : M) :=
  ∃ l m b, Internal.Succ W K l ∧ Internal.Succ W l m ∧
    graphValue W.r J Q u ∧ Internal.pack W m κ b = u ∧ flat W m κ b l r ∧
    Internal.Elastic W l r ∧ Inacc W κ

def compareAt (W : World M) (δ K f u w : M) :=
  ∃ l m b d τ y, Internal.Succ W K l ∧ Internal.Succ W l m ∧ insertBeforeLast W K l m f ∧
    Internal.pack W m d b = u ∧ Internal.pack W l τ y = w ∧ Internal.Elastic W l y ∧
    (W.r τ d ∧ Internal.Inj W l m f ∧ ∃ η ν ξ x z, W.r ν ξ ∧ W.r ξ η ∧
      real φ W η δ l x τ y ∧ real φ W ν δ m z d b ∧ Internal.Match W l f x z)

def insertAt (W : World M) (K f u w : M) :=
  ∃ l m b d τ y, Internal.Succ W K l ∧ Internal.Succ W l m ∧ insertBeforeLast W K l m f ∧
    Internal.pack W m d b = u ∧ Internal.pack W l τ y = w ∧ Internal.Lower W l m f d b τ y

theorem uGetPair (x j i y : α) : U.{u} (fun W s =>
    Internal.Get W (s x) (s j) (W.pair (s i) (s y))) := by
  have e : U.{u} (fun W s => ∃ z, z = W.pair (s i) (s y) ∧ Internal.Get W (s x) (s j) z) := by
    repeat' logicU
  exact e.congr fun _ _ _ => by simp

local macro "blocks" p:ident : tactic => `(tactic| repeat' first
  | refine uGetPair _ _ _ _ | refine uFirst _ _ | refine uElastic _ _
  | refine uLower _ _ _ _ _ _ _ | refine ureal $p _ _ _ _ _ _
  | refine uFlat _ _ _ _ _ | refine uReply $p _ _ _ _ _ _ _ _ | logicU)

theorem uRealize (answer : Bool) : U.{u} (fun W (s : Fin 6 → _) =>
    realize φ answer W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  cases answer <;> simp only [realize, Bool.false_eq_true, ite_false, ite_true,
    Internal.pack, twoBelow, Internal.Succ] <;> blocks φ

theorem uLegal : U.{u} (fun W (s : Fin 5 → _) =>
    legalAnswer φ W (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold legalAnswer Internal.pack
  blocks φ

theorem uRequest : U.{u} (fun W (s : Fin 6 → _) =>
    requestAt W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  unfold requestAt Internal.pack Internal.Succ
  blocks φ

theorem uCompare : U.{u} (fun W (s : Fin 5 → _) =>
    compareAt φ W (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold compareAt Internal.pack Internal.Succ insertBeforeLast
  blocks φ

theorem uInsert : U.{u} (fun W (s : Fin 4 → _) =>
    insertAt W (s 0) (s 1) (s 2) (s 3)) := by
  unfold insertAt Internal.pack Internal.Succ insertBeforeLast
  blocks φ
end Tests

open InternalOddRound
open FirstOrder.Language
variable {P : Data M} {c a h : M} {n : ℕ}

/-- Each input must belong to the indicated stage. The formula is evaluated
with all quantifiers restricted to that same domain. -/
def Run (W : World M) (P : Data M) (c a : M) (p : TupleForm n) (v : Fin n → M) :=
  ∃ s : Fin n → Carrier W P c a, (∀ i, (s i).val = v i) ∧
    Core.inside W.r (InternalIteration.Domain W.r P.ω c a) p s

theorem dAllFin {α : Type} (Q : Fin n → (α → M) → Prop) (hq : ∀ i, D W.r (Q i)) :
    D W.r (fun s => ∀ i, Q i s) := by
  induction n with
  | zero =>
    exact ((D.mem W.r (α := Unit) () ()).imp (D.mem W.r () ()) |>.sub
      (β := α) (fun _ => .inr (W.num 0))).cong fun _ => by simp
  | succ n ih =>
    exact ((hq 0).and (ih (fun i => Q i.succ) (fun i => hq i.succ))).cong
      fun _ => by rw [Fin.forall_fin_succ]

/-- Relativize with the uniform domain formula and three extra parameters
for omega, the iteration code and the stage index. -/
theorem dRun {α : Type} (Z : SetTheory.models W.r Core.ZFC) (P : Data M)
    (c a : α) (p : TupleForm n) (v : Fin n → α ⊕ M) :
    D W.r (fun s => Run W P (s c) (s a) p (Sum.elim s id ∘ v)) := by
  obtain ⟨d,q,m,T,_,e⟩ := InternalEvaluation.evaluate.{u}
  have hd := (e W.r Z).1.1
  let guard := Formula.relabel
    (![some (.inr 0),some (.inr 1),some (.inr 2),none] : Fin 4 → Option (Fin n ⊕ Fin 3)) d
  let f : Fin n ⊕ Fin 3 → α ⊕ M := Sum.elim v ![.inr P.ω,.inl c,.inl a]
  have hg : D W.r (fun s => ∀ i,
      InternalIteration.Domain W.r P.ω (s c) (s a) (Sum.elim s id (v i))) := by
    apply dAllFin
    intro i
    refine ⟨_,inferInstance,d,![.inr P.ω,.inl c,.inl a,v i],fun s => ?_⟩
    refine Iff.trans ?_ (hd P.ω (s c) (s a) (Sum.elim s id (v i)))
    apply iff_of_eq; congr 1; funext j; fin_cases j <;> rfl
  have ht : D W.r (fun s => Core.truth W.r (Core.translate guard Sum.inl p)
      (Sum.elim s id ∘ f)) := ⟨_,inferInstance,_,f,fun _ => Iff.rfl⟩
  apply (hg.and ht).cong
  intro s
  have eval (t : Fin n → Carrier W P (s c) (s a))
      (eq : ∀ i, (t i).val = Sum.elim s id (v i)) :=
    Relativize.restriction.1 W.r (InternalIteration.Domain W.r P.ω (s c) (s a)) guard Sum.inl p
      t (Sum.elim s id ∘ f) (fun i => (eq i).symm) (by
        intro x
        let _ := Core.interpret W.r
        unfold guard Core.truth
        refine Formula.realize_relabel.trans (Iff.trans ?_ (hd P.ω (s c) (s a) x))
        apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl)
  constructor
  · rintro ⟨h,t⟩
    exact ⟨fun i => ⟨_,h i⟩,fun _ => rfl,(eval _ (fun _ => rfl)).mpr t⟩
  · rintro ⟨t,eq,h⟩
    exact ⟨fun i => (show (t i).val = Sum.elim s id (v i) from eq i) ▸ (t i).property,(eval _ eq).mp h⟩

/-- A single inhabitant witnesses Node. Finiteness then supplies a transitive
model, even when the indices are externally nonstandard. -/
theorem stageZ {U : World (Carrier W P c a)} [Nonempty (Carrier W P c a)]
    (Z : SetTheory.models W.r Core.ZFC) (fin : InternalIteration.Finite W.r P.ω c h)
    (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    SetTheory.models U.r Core.ZFC ∧
    TypeArchive.Inclusion U W (⟨Subtype.val,Subtype.val_injective⟩) := by
  have res := InternalStages.stages W.r Z _ fin.2.1 c h (.inl fin.1) fin.2
  obtain ⟨x⟩ := ‹Nonempty (Carrier W P c a)›
  have model := res.models a x.property.1
  have z : SetTheory.models U.r Core.ZFC := by
    rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y)]
    exact model.2.2
  refine ⟨z,fun _ h => z _ (.inr h),fun _ h => Z _ (.inr h),?_⟩
  intro x y
  constructor
  · intro hy
    exact ⟨⟨y,model.2.1 y _ hy x.property⟩,(rel _ _).mpr hy,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact (rel _ _).mp hb

theorem view (Z : SetTheory.models W.r Core.ZFC) (fin : InternalIteration.Finite W.r P.ω c h)
    (a : M) [Nonempty (Carrier W P c a)] :
    ∃ U : World (Carrier W P c a), (∀ x y, U.r x y ↔ W.r x.val y.val) ∧
      ∃ H : {B // Hierarchy U B}, Defined U H := by
  obtain ⟨x⟩ := ‹Nonempty (Carrier W P c a)›
  have model := (InternalStages.stages W.r Z _ fin.2.1 c h (.inl fin.1) fin.2).models a x.property.1
  let E := fun x y : Carrier W P c a => W.r x.val y.val
  have z : SetTheory.models E Core.ZFC := model.2.2
  obtain ⟨U,e⟩ := D01_09c3.worldOf (r := E) (fun _ h => z _ (.inr h))
  exact ⟨U,by rw [e]; exact fun _ _ => Iff.rfl,available U (e.symm ▸ z)⟩

namespace Tests
open D01_09c2.Uniform
noncomputable def code {F : Family.{u} (Fin n)} (t : U F) := Classical.choose t

omit [Nonempty M] in
theorem introRun {F : Family.{u} (Fin n)} (t : U F) {V : World (Carrier W P c a)}
    [Nonempty (Carrier W P c a)] (Z : SetTheory.models V.r Core.ZFC)
    (rel : ∀ x y, V.r x y ↔ W.r x.val y.val)
    (s : Fin n → Carrier W P c a) {v : Fin n → M} (eq : ∀ i, (s i).val = v i)
    (h : F V s) : Run W P c a (code t) v := by
  refine ⟨s,eq,?_⟩
  have r : Core.satisfies V.r (code t) s := (Classical.choose_spec t V Z s).mpr h
  rw [show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y)] at r
  exact r

theorem outRun {F : Family.{u} (Fin n)} (t : U F)
    (Z : SetTheory.models W.r Core.ZFC) (fin : InternalIteration.Finite W.r P.ω c h)
    {v : Fin n → M} (i : Fin n) (r : Run W P c a (code t) v) :
    ∃ (V : World (Carrier W P c a)) (_ : Nonempty (Carrier W P c a)),
      (∀ x y, V.r x y ↔ W.r x.val y.val) ∧
      ∃ H : {B // Hierarchy V B}, Defined V H ∧
      ∃ s : Fin n → Carrier W P c a, (∀ i, (s i).val = v i) ∧ F V s := by
  obtain ⟨s,eq,hs⟩ := r
  let : Nonempty (Carrier W P c a) := ⟨s i⟩
  obtain ⟨V,e,H,d⟩ := view Z fin a
  refine ⟨V,inferInstance,e,H,d,s,eq,(Classical.choose_spec t V (stageZ Z fin e).1 s).mp ?_⟩
  rw [show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (e x y)]
  exact hs
end Tests

open Tests
variable {φ : TupleForm 3} (Z : SetTheory.models W.r Core.ZFC)
  (fin : InternalIteration.Finite W.r P.ω c h) (can : Canonical.{u} φ)
include Z fin

theorem insertedIff (k u w p : M) : Inserted W P c a k u w p ↔
    Run W P c a (code (uInsert.{u})) ![k,p,u,w] := by
  constructor
  · rintro ⟨V,ne,e,H,d,K,l,m,b,t,τ,y,f,rfl,rfl,s,j,i,rfl,rfl,q⟩
    exact introRun uInsert (stageZ Z fin e).1 e ![K,f,Internal.pack V m t b,Internal.pack V l τ y]
      (by intro r; fin_cases r <;> rfl) ⟨l,m,b,t,τ,y,s,j,i,rfl,rfl,q⟩
  · intro r
    obtain ⟨V,ne,e,H,d,s,eq,l,m,b,t,τ,y,j,z,i,x,g,q⟩ := outRun uInsert Z fin 0 r
    exact ⟨V,ne,e,H,d,s 0,l,m,b,t,τ,y,s 1,eq 0,eq 1,j,z,i,
      (congrArg Subtype.val x).trans (eq 2),(congrArg Subtype.val g).trans (eq 3),q⟩

theorem askedIff (Γ q k u κ r : M) : Asked W P c a Γ q k u κ r ↔
    W.r P.θ κ ∧ W.r κ P.δ ∧ ∃ J, ImageAt W P c a Γ J ∧
      Run W P c a (code (uRequest.{u})) ![J,q,k,κ,u,r] := by
  constructor
  · rintro ⟨V,ne,e,H,d,J,Q,K,l,m,b,t,z,hJ,rfl,rfl,i,j,rfl,g,rfl,f,rfl,el,ina,lt,gt⟩
    exact ⟨lt,gt,_,hJ,introRun uRequest (stageZ Z fin e).1 e ![J,Q,K,t,Internal.pack V m t b,z]
      (by intro a; fin_cases a <;> rfl) ⟨l,m,b,i,j,g,rfl,f,el,ina⟩⟩
  · rintro ⟨lt,gt,J,hJ,r'⟩
    obtain ⟨V,ne,e,H,d,s,eq,l,m,b,i,j,g,x,f,el,ina⟩ := outRun uRequest Z fin 0 r'
    exact ⟨V,ne,e,H,d,s 0,s 1,s 2,l,m,b,s 3,s 5,(eq 0).symm ▸ hJ,eq 1,eq 2,i,j,
      eq 3,x.symm ▸ g,(congrArg Subtype.val x).trans (eq 4),f,eq 5,el,ina,lt,gt⟩

include can
theorem comparisonIff (k u w p : M) : Comparison W P c a k u w p ↔
    Run W P c a (code (uCompare.{u} φ)) ![P.δ,k,p,u,w] := by
  constructor
  · rintro ⟨V,ne,e,H,d,δ,K,l,m,b,t,τ,y,f,hδ,rfl,rfl,s,j,i,rfl,rfl,el,q⟩
    have zv := (stageZ Z fin e).1
    refine introRun (uCompare φ) zv e ![δ,K,f,Internal.pack V m t b,Internal.pack V l τ y]
      (by intro r; fin_cases r <;> first | rfl | exact hδ) ⟨l,m,b,t,τ,y,s,j,i,rfl,rfl,el,?_⟩
    simp only [realIff φ can zv d]
    exact q
  · intro r
    obtain ⟨V,ne,e,H,d,s,eq,l,m,b,t,τ,y,j,z,i,x,g,el,q⟩ := outRun (uCompare φ) Z fin 0 r
    simp only [realIff φ can (stageZ Z fin e).1 d] at q
    exact ⟨V,ne,e,H,d,s 0,s 1,l,m,b,t,τ,y,s 2,eq 0,eq 1,eq 2,j,z,i,
      (congrArg Subtype.val x).trans (eq 3),(congrArg Subtype.val g).trans (eq 4),el,q⟩

theorem legalIff (Γ q w : M) : LegalReply W P c a Γ q w ↔
    ∃ J, ImageAt W P c a Γ J ∧ Run W P c a (code (uLegal.{u} φ)) ![P.δ,P.θ,J,q,w] := by
  constructor
  · rintro ⟨V,ne,e,H,d,D,J,Q,l,m,κ,b,r,τ,y,ed,et,hJ,rfl,g,f,rfl,s⟩
    have zv := (stageZ Z fin e).1
    refine ⟨_,hJ,introRun (uLegal φ) zv e ![D.δ,D.θ,J,Q,Internal.pack V m τ y]
      (by intro i; fin_cases i <;> first | rfl | exact ed | exact et)
      ⟨l,m,κ,b,r,τ,y,_,g,rfl,f,rfl,?_⟩⟩
    simp only [reply,realIff φ can zv d]
    exact s
  · rintro ⟨J,hJ,t⟩
    obtain ⟨V,ne,e,H,d,s,eq,l,m,κ,b,r,τ,y,u,g,rfl,f,w',q'⟩ := outRun (uLegal φ) Z fin 0 t
    simp only [reply,realIff φ can (stageZ Z fin e).1 d] at q'
    let D : Data (Carrier W P c a) := ⟨s 0,s 0,s 0,s 0,s 0,s 0,s 0,s 0,s 0,s 1⟩
    have ej : (s 2).val = J := eq 2
    exact ⟨V,ne,e,H,d,D,s 2,s 3,l,m,κ,b,r,τ,y,eq 0,eq 1,ej.symm ▸ hJ,eq 3,g,f,
      (congrArg Subtype.val w').trans (eq 4),q'⟩

/-- Section supplies membership of the graph g in this stage. Its graph
values can then be tested internally at every labelled index. -/
theorem realizationIff (L k g w : M) (answer : Bool) (hg : InternalIteration.Domain W.r P.ω c a g) :
    Realization W P c a L k g w answer ↔
    ∃ S B, ImageAt W P c a P.S S ∧ ImageAt W P c a L B ∧
      Run W P c a (code (uRealize.{u} φ answer)) ![S,B,P.δ,k,w,g] := by
  constructor
  · rintro ⟨V,ne,e,H,d,S,B,δ,K,l,m,x,η,τ,y,s,b,ed,rfl,rfl,i,j,t,r,f,z,slots⟩
    obtain ⟨zv,J⟩ := stageZ Z fin e
    let G : Carrier W P c a := ⟨g,hg⟩
    refine ⟨_,_,s,b,introRun (uRealize φ answer) zv e ![S,B,δ,K,Internal.pack V m τ y,G]
      (by intro a; fin_cases a <;> first | rfl | exact ed)
      ⟨l,m,x,η,τ,y,rfl,i,j,t,(realIff φ can zv d _ _ _ _ _ _).mpr r,f,z,?_⟩⟩
    intro v hv
    obtain ⟨a,u,ha,lt,gv,hx⟩ := slots v hv
    exact ⟨a,u,ha,lt,(J.gv G v u).mp gv,hx⟩
  · rintro ⟨S,B,s,b,t⟩
    obtain ⟨V,ne,e,H,d,v,eq,l,m,x,η,τ,y,w',i,j,o,r,f,z,slots⟩ := outRun (uRealize φ answer) Z fin 0 t
    obtain ⟨zv,J⟩ := stageZ Z fin e
    have es : (v 0).val = S := eq 0
    have eb : (v 1).val = B := eq 1
    have eg : (v 5).val = g := eq 5
    refine ⟨V,ne,e,H,d,v 0,v 1,v 2,v 3,l,m,x,η,τ,y,es.symm ▸ s,eb.symm ▸ b,eq 2,eq 3,
      (congrArg Subtype.val w').trans (eq 4),i,j,o,(realIff φ can zv d _ _ _ _ _ _).mp r,f,z,?_⟩
    intro a ha
    obtain ⟨u,t,hu,lt,gv,hx⟩ := slots a ha
    exact ⟨u,t,hu,lt,by rw [← eg]; exact (J.gv _ _ _).mpr gv,hx⟩
omit Z fin can

/-- Compare two definable ranks by internal set induction. -/
theorem sameRank (F : modelsZF W.r) {R S : M → M → Prop}
    (r : Rank.ranks W.r R) (s : Rank.ranks W.r S) (dr : Def₂ W.r R) (ds : Def₂ W.r S) :
    ∀ x y, R x y → S x y := by
  refine setInduction F ?_ ?_
  · apply D.all
    exact (dr (some ()) none).imp (ds (some ()) none)
  intro x ih y hy
  obtain ⟨z,hz⟩ := (s.1 x).exists
  suffices y = z by rwa [this]
  apply setExt F
  intro i
  rw [(r.2 x y hy).2.1,(s.2 x z hz).2.1]
  constructor
  · rintro ⟨u,hu,b,hb,h⟩
    exact ⟨u,hu,b,ih u hu b hb,h⟩
  · rintro ⟨u,hu,b,hb,h⟩
    obtain ⟨v,hv⟩ := (r.1 u).exists
    obtain rfl := (s.1 u).unique hb (ih u hu v hv)
    exact ⟨u,hu,_,hv,h⟩

open InternalIteration Homogeneity
variable {α : Type}

theorem dDomain (P : Data M) (c a x : α) :
    D W.r (fun s => InternalIteration.Domain W.r P.ω (s c) (s a) (s x)) := by
  obtain ⟨d,hd⟩ := InternalEvaluation.Syntax.DomainForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨_,inferInstance,d,![.inr P.ω,.inl c,.inl a,.inl x],
    fun _ => hd ⟨M,inferInstance,W.r⟩ _⟩

theorem dAgree (F : modelsZF W.r) (P : Data M) (c a b r : α) :
    D W.r (fun s => InternalStages.AgreeBelow W.r
      (InternalIteration.Domain W.r P.ω (s c) (s a))
      (InternalIteration.Domain W.r P.ω (s c) (s b)) (s r)) := by
  obtain ⟨R,V,hR,dR⟩ := ExtenderTruth.Codes.hierarchyExists F
  have d : D W.r (fun s => ∀ x i, R x i → W.r i (s r) →
      (InternalIteration.Domain W.r P.ω (s c) (s a) x ↔
       InternalIteration.Domain W.r P.ω (s c) (s b) x)) := by
    repeat' first | refine dR _ _ | refine D.mem _ _ _ | refine dDomain P _ _ _
                  | apply D.all | apply D.imp | apply diff
  exact d.cong fun _ => ⟨fun t S hS dS x i h => t x i (sameRank F hS hR.1 dS dR x i h),
    fun t => t R hR.1 dR⟩

section
open InternalEvaluation.Syntax
theorem markForm (t i b k : α) : Express.{u} (fun W s =>
    Mark W.rel (s t) (s i) (s b) (s k)) := by
  unfold Mark
  repeat' first | apply ActiveForm | apply LeForm | apply PadForm | apply member
                | apply implies | apply both | apply allQ | apply someQ

theorem finiteForm (o t h : α) : Express.{u} (fun W s =>
    InternalIteration.Finite W.rel (s o) (s t) (s h)) := by
  unfold InternalIteration.Finite Nice
  repeat' first | apply omegaForm | apply graph | apply member | apply PadForm
                | apply ActiveForm | apply LeForm | apply legalForm | apply markForm
                | apply implies | apply both | apply either | apply allQ | apply someQ

theorem stableForm (o c t h : α) : Express.{u} (fun W s =>
    InternalEvaluation.Stable W.rel (s o) (s c) (s t) (s h)) := by
  unfold InternalEvaluation.Stable
  repeat' first | apply DomainForm | apply CalculationForm | apply AncestorForm | apply MapForm
                | apply QuotientNameForm | apply LeForm | apply member | apply equiv
                | apply implies | apply both | apply allQ

theorem tableForm (o c h : α) : Express.{u} (fun W s =>
    InternalEvaluation.Table W.rel (s o) (s c) (s h)) := by
  unfold InternalEvaluation.Table
  repeat' first | apply QueryForm | apply member | apply graph | apply value | apply equiv
                | apply both | apply allQ | apply someQ
end
theorem dActive (t i b k r g : α) :
    D W.r (fun s => InternalIteration.Active W.r (s t) (s i) (s b) (s k) (s r) (s g)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.ActiveForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨_,inferInstance,p,![.inl t, .inl i, .inl b, .inl k, .inl r, .inl g],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dPad (t i : α) :
    D W.r (fun s => InternalIteration.Pad W.r (s t) (s i)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.PadForm.{u} (0 : Fin 2) 1
  exact ⟨_,inferInstance,p,![.inl t, .inl i],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dParent (t i b : α) :
    D W.r (fun s => InternalIteration.Parent W.r (s t) (s i) (s b)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.ParentForm.{u} (0 : Fin 3) 1 2
  exact ⟨_,inferInstance,p,![.inl t, .inl i, .inl b],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dNode (P : Data M) (t j : α) :
    D W.r (fun s => InternalIteration.Node W.r P.ω (s t) (s j)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.NodeForm.{u} (0 : Fin 3) 1 2
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl t, .inl j],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dMap (P : Data M) (t i j x y : α) :
    D W.r (fun s => InternalIteration.Map W.r P.ω (s t) (s i) (s j) (s x) (s y)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl t, .inl i, .inl j, .inl x, .inl y],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dMark (t i b k : α) :
    D W.r (fun s => InternalIteration.Mark W.r (s t) (s i) (s b) (s k)) := by
  obtain ⟨p,hp⟩ := markForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨_,inferInstance,p,![.inl t, .inl i, .inl b, .inl k],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dFinite (P : Data M) (t h : α) :
    D W.r (fun s => InternalIteration.Finite W.r P.ω (s t) (s h)) := by
  obtain ⟨p,hp⟩ := finiteForm.{u} (0 : Fin 3) 1 2
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl t, .inl h],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dStable (P : Data M) (c t h : α) :
    D W.r (fun s => InternalEvaluation.Stable W.r P.ω (s c) (s t) (s h)) := by
  obtain ⟨p,hp⟩ := stableForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl c, .inl t, .inl h],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dTable (P : Data M) (c h : α) :
    D W.r (fun s => InternalEvaluation.Table W.r P.ω (s c) (s h)) := by
  obtain ⟨p,hp⟩ := tableForm.{u} (0 : Fin 3) 1 2
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl c, .inl h],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dImageAt (P : Data M) (X : M) (c a y : α) :
    D W.r (fun s => ImageAt W P (s c) (s a) X (s y)) := by
  obtain ⟨p,hp⟩ := InternalEvaluation.Syntax.MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨_,inferInstance,p,![.inr P.ω, .inl c, .inr (W.num 0), .inl a, .inr X, .inl y],fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

section Predicates
variable (W : World M) (P : Data M) (φ : TupleForm 3)

def asks (c a Γ q k u κ r : M) :=
  W.r P.θ κ ∧ W.r κ P.δ ∧ ∃ J, ImageAt W P c a Γ J ∧
    Run W P c a (code (uRequest.{u})) ![J,q,k,κ,u,r]

def legal (c a Γ q w : M) :=
  ∃ J, ImageAt W P c a Γ J ∧ Run W P c a (code (uLegal.{u} φ)) ![P.δ,P.θ,J,q,w]

def sees (c a L k g w : M) (answer : Bool) :=
  ∃ S B, ImageAt W P c a P.S S ∧ ImageAt W P c a L B ∧
    Run W P c a (code (uRealize.{u} φ answer)) ![S,B,P.δ,k,w,g]

def compares (c a k u w p : M) :=
  Run W P c a (code (uCompare.{u} φ)) ![P.δ,k,p,u,w]

def inserts (c a k u w p : M) :=
  Run W P c a (code (uInsert.{u})) ![k,p,u,w]

def history (T L R Γ s c q G i : M) : Prop :=
  ∃ a o e k v t g x w m τ d p κ ρ f,
    Twice W i a ∧ Next W.r a o ∧ Next W.r o e ∧ Position W P T s i k v t ∧
    graphValue W.r G i g ∧ graphValue W.r s i x ∧ graphValue W.r q i (W.pair x w) ∧
    w = Internal.pack W m τ d ∧ cut W.r q i p ∧ InTree W P c a R p ∧
    Section W P c o k v t g ∧ Branch W P T c G i a o k t g ∧
    sees W P φ c o L k g w true ∧
    (∃ b, Active W.r c o b κ ρ f ∧ (i = W.num 0 → b = o) ∧ (i ≠ W.num 0 → b = a)) ∧
    aboveOmega W τ ρ ∧ legal W P φ c e Γ p w ∧
    ∀ j z, W.r j P.ω → Twice W j z → Node W.r P.ω c z → Le W.r e z → Map W.r P.ω c e z w w

/-- The original prefix with the stage tests replaced by restricted formulas. -/
def initial (T L R Γ n s c a q G : M) : Prop :=
  W.r n P.ω ∧ Omega.finiteSeq W.r P.X n s ∧ Twice W n a ∧
  InternalIteration.Finite W.r P.ω c a ∧ Bounds W P c a ∧
  graphOn W.r q n ∧ graphOn W.r G n ∧ InTree W P c a R q ∧
  ∀ i, W.r i n → history W P φ T L R Γ s c q G i

def edge (T n q c a o t k g u κ : M) : Prop :=
  ∃ j h b x w m τ d p ρ f y z,
    Previous W T t k n j h b ∧ graphValue W.r q j (W.pair x w) ∧
    w = Internal.pack W m τ d ∧ compares W P φ c a k u w p ∧
    Active W.r c a b τ ρ f ∧ inV W f P.δ ∧ aboveOmega W κ ρ ∧ Mark W.r c a b τ ∧
    (∃ l, TypeRecords.Domain W l ∧ W.r τ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
        (InternalIteration.Domain W.r P.ω c b) l) ∧
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c o) ρ ∧
    Map W.r P.ω c b o w y ∧ inserts W P c o k u y p ∧ graphValue W.r g h z

def extension (T L Γ n s c a q G c' o g u κ r : M) : Prop :=
  Next W.r a o ∧ InternalEvaluation.Same W.r c c' a ∧
  InternalEvaluation.Stable W.r P.ω c c' a ∧
  InternalIteration.Finite W.r P.ω c' o ∧ Bounds W P c' o ∧
  InternalEvaluation.Table W.r P.ω c' o ∧
  ∃ k v t, Position W P T s n k v t ∧ asks W P c a Γ q k u κ r ∧
    Section W P c' o k v t g ∧ Branch W P T c' G n a o k t g ∧
    sees W P φ c' o L k g u false ∧
    (n = W.num 0 → ∀ x, Map W.r P.ω c' a o x x) ∧
    (n ≠ W.num 0 → edge W P φ T n q c' a o t k g u κ)

end Predicates

include Z can
theorem initialIff (T L R Γ n s c a q G : M) :
    Prefix W P T L R Γ n s c a q G ↔ initial W P φ T L R Γ n s c a q G := by
  unfold Prefix initial
  iterate 3 apply and_congr_right; intro
  apply and_congr_right
  intro f
  iterate 4 apply and_congr_right; intro
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  unfold History history
  iterate 16 apply exists_congr; intro
  iterate 10 apply and_congr_right; intro
  apply and_congr_right
  intro sec
  rw [realizationIff Z f can _ _ _ _ _ sec.1,legalIff Z f can]
  rfl

/-- The request is evaluated on the old code. The new section, realization
and edge use the extended code and its own finiteness witness. -/
theorem extensionIff (T L Γ n s c a q G c' o g u κ r : M)
    (f : InternalIteration.Finite W.r P.ω c a) :
    Extension W P T L Γ n s c a q G c' o g u κ r ↔
    extension W P φ T L Γ n s c a q G c' o g u κ r := by
  unfold Extension extension
  iterate 3 apply and_congr_right; intro
  apply and_congr_right
  intro f'
  iterate 2 apply and_congr_right; intro
  iterate 3 apply exists_congr; intro
  rw [askedIff Z f]
  apply and_congr_right; intro
  apply and_congr_right; intro
  apply and_congr_right
  intro sec
  rw [realizationIff Z f' can _ _ _ _ _ sec.1]
  unfold NewEdge edge
  simp only [comparisonIff Z f' can,insertedIff Z f']
  rfl
omit Z can

variable (P : Data M) (φ : TupleForm 3)
include Z

theorem dAsks (c a : α) (Γ : M) (q k u κ r : α) :
    D W.r (fun s => asks W P (s c) (s a) Γ (s q) (s k) (s u) (s κ) (s r)) := by
  unfold asks
  apply D.and (dLeft P.θ κ)
  apply D.and (dparam κ P.δ)
  apply D.ex
  apply D.and (dImageAt P Γ (some c) (some a) none)
  apply (dRun Z P (some c) (some a) (code uRequest)
    ![.inl none,.inl (some q),.inl (some k),.inl (some κ),.inl (some u),.inl (some r)]).cong
  intro s; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

theorem dLegalReply (c a : α) (Γ : M) (q w : α) :
    D W.r (fun s => legal W P φ (s c) (s a) Γ (s q) (s w)) := by
  unfold legal
  apply D.ex
  apply D.and (dImageAt P Γ (some c) (some a) none)
  apply (dRun Z P (some c) (some a) (code (uLegal φ))
    ![.inr P.δ,.inr P.θ,.inl none,.inl (some q),.inl (some w)]).cong
  intro s; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

theorem dSees (c a : α) (L : M) (k g w : α) (ans : Bool) :
    D W.r (fun s => sees W P φ (s c) (s a) L (s k) (s g) (s w) ans) := by
  unfold sees
  apply D.ex
  apply D.ex
  apply D.and (dImageAt P P.S (some (some c)) (some (some a)) (some none))
  apply D.and (dImageAt P L (some (some c)) (some (some a)) none)
  apply (dRun Z P (some (some c)) (some (some a)) (code (uRealize φ ans))
    ![.inl (some none),.inl none,.inr P.δ,.inl (some (some k)),.inl (some (some w)),.inl (some (some g))]).cong
  intro s; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

theorem dCompares (c a k u w p : α) :
    D W.r (fun s => compares W P φ (s c) (s a) (s k) (s u) (s w) (s p)) := by
  unfold compares
  apply (dRun Z P c a (code (uCompare φ))
    ![.inr P.δ,.inl k,.inl p,.inl u,.inl w]).cong
  intro s; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

theorem dInserts (c a k u w p : α) :
    D W.r (fun s => inserts W P (s c) (s a) (s k) (s u) (s w) (s p)) := by
  unfold inserts
  apply (dRun Z P c a (code uInsert) ![.inl k,.inl p,.inl u,.inl w]).cong
  intro s; apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

omit Z
theorem dValueZero (W : World M) (g : α) :
    D W.r (fun s => graphValue W.r (s g) (W.num 0) (W.num 0)) :=
  (graphD W.r (0 : Fin 3) 1 2).sub ![.inl g,.inr (W.num 0),.inr (W.num 0)]

theorem dTwice (i a : α) : D W.r (fun s => Twice W (s i) (s a)) := by
  unfold Twice
  repeat' first | refine dSucc _ _ | refine dGraph _ _ | refine graphD _ _ _ _
                | refine D.mem _ _ _ | refine dValueZero W _
                | apply D.ex | apply D.all | apply D.and | apply D.imp

theorem dPosition (T : M) (s i k v t : α) : D W.r (fun x =>
    Position W P T (x s) (x i) (x k) (x v) (x t)) := by
  unfold Position Le
  repeat' first | refine dgraph _ _ _ | refine dSeq _ _ _ | refine dparam _ _
                | refine D.mem _ _ _ | refine deq _ _ _ | refine dCut _ _ _
                | apply D.and | apply dor

theorem dPrevious (T : M) (t k i j h b : α) : D W.r (fun x =>
    Previous W T (x t) (x k) (x i) (x j) (x h) (x b)) := by
  unfold Previous
  repeat' first | refine dgraph _ _ _ | refine dSucc _ _ | refine dCut _ _ _
                | refine D.mem _ _ _ | refine dTwice _ _ | apply D.ex | apply D.and

theorem dBounds (c a : α) : D W.r (fun x => Bounds W P (x c) (x a)) := by
  unfold Bounds
  repeat' first | refine dActive _ _ _ _ _ _ | refine D.mem _ _ _ | refine dLeft _ _
                | refine dparam _ _ | apply D.all | apply D.imp | apply D.and

theorem dInTree (c a : α) (R : M) (q : α) : D W.r (fun x => InTree W P (x c) (x a) R (x q)) := by
  unfold InTree
  apply D.ex
  exact (dImageAt P R (some c) (some a) none).and (D.mem _ (some q) none)

theorem dBranch (T : M) (c G i a o k t g : α) : D W.r (fun x =>
    Branch W P T (x c) (x G) (x i) (x a) (x o) (x k) (x t) (x g)) := by
  unfold InternalOddRound.Branch Ne
  repeat' first | refine dzero W _ | refine dPad _ _ | refine dParent _ _ _
                | refine dPrevious _ _ _ _ _ _ _ | refine graphD _ _ _ _
                | refine dMap P _ _ _ _ _ | refine dCut _ _ _
                | apply D.neg | apply D.imp | apply D.ex | apply D.and

include Z
theorem dSec (c a k v t g : α) : D W.r (fun x =>
    Section W P (x c) (x a) (x k) (x v) (x t) (x g)) := by
  unfold Section Omega.finiteSeq node
  repeat' first | refine dDomain P _ _ _ | refine dImageAt P _ _ _ _ | refine dSync Z P _ _ _ _
                | refine dGraph _ _ | refine graphD _ _ _ _ | refine dKur _ _ _
                | refine D.mem _ _ _ | apply D.ex | apply D.and | apply D.all | apply D.imp

theorem dAbove (a b : α) : D W.r (fun s => aboveOmega W (s a) (s b)) := by
  unfold aboveOmega
  apply D.ex
  exact (dDom Z none).and ((D.mem _ (some a) none).and (D.mem _ none (some b)))

theorem dBelow (δ : M) (f : α) : D W.r (fun s => inV W (s f) δ) :=
  (dInV (W := W) (fun _ t => Z _ (.inr t)) true false).sub
    (fun i => if i then .inl f else .inr δ)

set_option maxHeartbeats 10000000

theorem dHistory (T L R Γ : M) (s c q G i : α) : D W.r (fun x =>
    history W P φ T L R Γ (x s) (x c) (x q) (x G) (x i)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold history Ne Le Internal.pack
  iterate 16 apply D.ex
  repeat' first
    | refine dTwice _ _ | refine dSucc _ _ | refine dPosition P _ _ _ _ _ _
    | refine graphD _ _ _ _ | refine dCut _ _ _ | refine dInTree P _ _ _ _
    | refine dSec Z P _ _ _ _ _ _ | refine dBranch P _ _ _ _ _ _ _ _ _
    | refine dSees Z P φ _ _ _ _ _ _ _
    | refine dActive _ _ _ _ _ _ | refine dAbove Z _ _
    | refine dLegalReply Z P φ _ _ _ _ _
    | refine dNode P _ _ | refine dMap P _ _ _ _ _
    | refine D.mem _ _ _ | refine dparam _ _ | refine deq _ _ _ | refine dzero W _
    | refine dTermValue _ _ ?_ | refine teq _ ?_
    | refine tvar _ | apply tpair F
    | apply D.ex | apply D.and | apply D.all | apply D.neg | apply D.imp | apply dor

theorem dInitial (T L R Γ : M) (n s c a q G : α) : D W.r (fun x =>
    initial W P φ T L R Γ (x n) (x s) (x c) (x a) (x q) (x G)) := by
  unfold initial
  repeat' first
    | refine dparam _ _ | refine dSeq _ _ _ | refine dTwice _ _ | refine dFinite P _ _
    | refine dBounds P _ _ | refine dGraph _ _ | refine dInTree P _ _ _ _
    | refine dHistory Z P φ _ _ _ _ _ _ _ _ _
    | refine D.mem _ _ _ | apply D.and | apply D.all | apply D.imp

theorem dEdge (T : M) (n q c a o t k g u κ : α) : D W.r (fun x =>
    edge W P φ T (x n) (x q) (x c) (x a) (x o) (x t) (x k) (x g) (x u) (x κ)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold edge Internal.pack
  iterate 13 apply D.ex
  repeat' first
    | refine dPrevious _ _ _ _ _ _ _ | refine graphD _ _ _ _
    | refine dCompares Z P φ _ _ _ _ _ _ | refine dActive _ _ _ _ _ _
    | refine dBelow Z _ _ | refine dAbove Z _ _ | refine dMark _ _ _ _
    | refine dDom Z _ | refine D.mem _ _ _ | refine dAgree F P _ _ _ _
    | refine dMap P _ _ _ _ _ | refine dInserts Z P _ _ _ _ _ _
    | refine dTermValue _ _ ?_ | refine teq _ ?_
    | refine tvar _ | apply tpair F | apply D.ex | apply D.and

theorem dExtension (T L Γ : M) (n s c a q G c' o g u κ r : α) : D W.r (fun x =>
    extension W P φ T L Γ (x n) (x s) (x c) (x a) (x q) (x G)
      (x c') (x o) (x g) (x u) (x κ) (x r)) := by
  unfold extension InternalEvaluation.Same Ne
  repeat' first
    | refine dSucc _ _ | refine dStable P _ _ _ | refine dFinite P _ _ | refine dBounds P _ _
    | refine dTable P _ _ | refine dPosition P _ _ _ _ _ _ | refine dAsks Z P _ _ _ _ _ _ _ _
    | refine dSec Z P _ _ _ _ _ _ | refine dBranch P _ _ _ _ _ _ _ _ _
    | refine dSees Z P φ _ _ _ _ _ _ _
    | refine dMap P _ _ _ _ _ | refine dEdge Z P φ _ _ _ _ _ _ _ _ _ _ _
    | refine D.mem _ _ _ | refine graphD _ _ _ _ | refine dzero W _
    | apply D.ex | apply D.and | apply D.all | apply D.neg | apply D.imp | apply diff

def relation (T L R Γ x y : M) :=
  ∃ n s c a q G c' o g u κ r, key W n s c a q G = x ∧ output W c' o g u κ r = y ∧
    initial W P φ T L R Γ n s c a q G ∧ extension W P φ T L Γ n s c a q G c' o g u κ r

theorem dRelation (T L R Γ : M) : Def₂ W.r (relation (W := W) P φ T L R Γ) := by
  intro β x y
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold relation
  iterate 12 apply D.ex
  apply D.and
  · unfold key
    simp only [eq_comm (a := W.pair _ _)]
    repeat' first | refine teq _ ?_ | refine tvar _ | apply tpair F
  apply D.and
  · unfold output
    simp only [eq_comm (a := W.pair _ _)]
    repeat' first | refine teq _ ?_ | refine tvar _ | apply tpair F
  apply D.and
  · exact dInitial Z P φ T L R Γ _ _ _ _ _ _
  · exact dExtension Z P φ T L Γ _ _ _ _ _ _ _ _ _ _ _ _

omit Z
theorem step : Expected.step.{u} := by
  intro M _ W P A H T L L₁ R Γ h _ _ _ _
  have z := zfc h
  obtain ⟨p,hp⟩ := D01_09c2.uniform.{u}
  have can : Canonical.{u} p := by
    intro N _ V zv
    obtain ⟨B,b,e⟩ := hp V zv
    exact ⟨⟨B,b⟩,e⟩
  intro β x y
  apply (dRelation z P p T L R Γ x y).cong
  intro v
  unfold relation InternalOddRound.Step
  iterate 12 apply exists_congr; intro
  iterate 2 apply and_congr_right; intro
  rw [← initialIff z can]
  apply and_congr_right
  intro start
  exact (extensionIff z can _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ start.2.2.2.1).symm

end PC2D1.FND06.InternalOddDefinability
