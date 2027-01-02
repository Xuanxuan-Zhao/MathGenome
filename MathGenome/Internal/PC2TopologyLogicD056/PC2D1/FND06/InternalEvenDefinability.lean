import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenDefinability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddRound
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalEvenDefinability
open TypeRecords LiftData ResponseTree D01_09e1 InternalOddRound D01_09c2
universe u
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M} {α : Type}

section Agreement
variable {A B : Stage M}
omit [Nonempty M] in
theorem holdsOnAtoms
    (l : ∀ i j p c δ x, Internal.L W A i j p c δ x ↔ Internal.L W B i j p c δ x)
    (d : ∀ i δ κ x, Internal.D W A i δ κ x ↔ Internal.D W B i δ κ x)
    {R : M → M → Prop} {c b} (a : Internal.atom W R c b) :
    Internal.holds W A b ↔ Internal.holds W B b := by
  rcases a with ⟨_,rfl⟩|⟨t,v,w,y,z,(rfl|rfl|rfl),_,_,_,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,q,_,_,_,_,_,rfl⟩|⟨i,v,w,x,y,z,q,_,_,_,_,_,rfl⟩
  all_goals simp [Internal.holds,pairEq,numEq,zero_ne_pair]
  all_goals first | exact l _ _ _ _ _ _ | exact d _ _ _ _

omit [Nonempty M] in
theorem sameTruth
    (l : ∀ i j p c δ x, Internal.L W A i j p c δ x ↔ Internal.L W B i j p c δ x)
    (d : ∀ i δ κ x, Internal.D W A i δ κ x ↔ Internal.D W B i δ κ x)
    (η n k δ x c : M) :
    Internal.truth W A η n k δ x c ↔ Internal.truth W B η n k δ x c := by
  have e : EvalStep W (Internal.value W n k δ x) A η =
      EvalStep W (Internal.value W n k δ x) B η := by
    funext J s f z
    apply propext
    refine or_congr ?_ Iff.rfl
    apply exists_congr
    intro b
    apply and_congr_right
    intro a
    rw [holdsOnAtoms l d a]
  change Eval W (Internal.value W n k δ x) A η (W.num 0) c (W.num 1) ↔ Eval W (Internal.value W n k δ x) B η (W.num 0) c (W.num 1)
  unfold Eval
  rw [e]

variable {H G : {C // Hierarchy W C}}
/-- The hierarchy equations determine truth on atomic outputs, even if the
sets coding the two stages differ on other inputs. Induct on agreement of
realizations, which is definable for each pair of defined hierarchies. -/
theorem sameReal (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H) (g : Defined W G) :
    ∀ η δ n x k b, Internal.Realizes W H.val η δ n x k b ↔
      Internal.Realizes W G.val η δ n x k b := by
  have F : modelsZF W.r := fun _ t => Z _ (.inr t)
  refine setInduction F ?_ ?_
  · repeat' first | apply D.all | apply diff | refine dReal Z h _ _ _ _ _ _ | refine dReal Z g _ _ _ _ _ _
  intro η ih δ n x k b
  unfold Internal.Realizes
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hv
  have ct (ν : M) (lt : W.r ν η) (i a y t : M) (o : inV W a ν)
      (dk : TypeRecords.Domain W t) (tn : W.r t ν) (tu : Internal.Tuple W ν i y) :
      Internal.completeType W H.val ν i t a y = Internal.completeType W G.val ν i t a y := by
    obtain ⟨v,r⟩ := D01_09c2.types W Z H.val ν a i y t o.1 dk tn o tu
    exact r.2.2.2.2.symm.trans ((ih ν lt a i y t v).mp r).2.2.2.2
  have l : ∀ i j p c a y, Internal.L W (H.val η) i j p c a y ↔ Internal.L W (G.val η) i j p c a y := by
    intro i j p c a y
    rw [(H.property η hv.1).1,(G.property η hv.1).1]
    unfold Internal.LowerClause
    iterate 5 apply and_congr_right; intro
    iterate 4 apply exists_congr; intro
    apply and_congr_right
    intro lt
    rw [ih _ lt]
  have d : ∀ i a t y, Internal.D W (H.val η) i a t y ↔ Internal.D W (G.val η) i a t y := by
    intro i a t y
    rw [(H.property η hv.1).2,(G.property η hv.1).2]
    unfold Internal.ElasticClause
    iterate 6 apply and_congr_right; intro
    apply exists_congr
    intro ζ
    apply and_congr_right
    intro sz
    have lt := (sz ζ).mpr (.inr rfl)
    apply and_congr_right
    intro az
    apply and_congr_right
    intro ty
    apply forall_congr'
    intro m
    apply imp_congr_right
    intro dm
    apply imp_congr_right
    intro _
    apply imp_congr_right
    intro ma
    have mz := ordLt F dm.1 (down F az ma)
    rw [ct ζ lt i a y m az dm mz ty]
    simp_rw [ih ζ lt]
  simp only [Internal.completeType,sameTruth l d]
end Agreement

section Local
open D01_09c2.Uniform
open FirstOrder.Language

def realizes (U : World M) (η δ n x k b : M) :=
  ∃ H : {C // Hierarchy U C}, Defined U H ∧ Internal.Realizes U H.val η δ n x k b

theorem realizes_iff (Z : SetTheory.models W.r Core.ZFC)
    {H : {C // Hierarchy W C}} (h : Defined W H) (η δ n x k b) :
    realizes W η δ n x k b ↔ Internal.Realizes W H.val η δ n x k b :=
  ⟨by rintro ⟨G,g,r⟩; exact (sameReal Z g h _ _ _ _ _ _).mp r,fun r => ⟨H,h,r⟩⟩

/- The family argument of U has no Nonempty instance. The height argument
supplies it even before the ambient model hypotheses are introduced. -/
def realAt {N : Type u} (U : World N) (η δ n x k b : N) : Prop :=
  letI : Nonempty N := ⟨η⟩
  realizes U η δ n x k b

theorem uRealAt (η δ n x k b : α) : U.{u} (fun W s =>
    realAt W (s η) (s δ) (s n) (s x) (s k) (s b)) := by
  obtain ⟨φ,hφ⟩ := D01_09c2.uniform.{u}
  let test : Family.{u} α := fun {N} W s =>
    letI : Nonempty N := ⟨s η⟩
    ∃ l d, Core.satisfies W.r φ ![s η,l,d] ∧
      Real W l d (s η) (s δ) (s n) (s x) (s k) (s b)
  have testU : U test := by
    unfold test
    apply U.ex
    apply U.ex
    apply U.and
    · refine ⟨Formula.relabel ![some (some η),some none,none] φ,?_⟩
      intro N _ V _ s
      let _ := Core.interpret V.r
      refine Formula.realize_relabel.trans ?_
      apply iff_of_eq
      unfold Core.satisfies
      congr 1
      funext i
      fin_cases i <;> rfl
    · exact uReal _ _ _ _ _ _ _ _
  apply testU.congr
  intro N _ V Z s
  obtain ⟨C,hC,p⟩ := hφ V Z
  let H : {A // Hierarchy V A} := ⟨C,hC⟩
  have dh : Defined V H := ⟨φ,p⟩
  unfold realAt test
  rw [realizes_iff Z dh]
  constructor
  · rintro ⟨l,d,v,r⟩
    obtain ⟨rfl,rfl⟩ := (p _ r.2.2.1.1 _ _).mp v
    exact (real_iff (A := C) (η := s η) (L := (C (s η)).lower)
      (D := (C (s η)).elastic) rfl).mp r
  · intro r
    exact ⟨_,_,(p _ r.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,
      (real_iff (A := C) (η := s η) (L := (C (s η)).lower)
        (D := (C (s η)).elastic) rfl).mpr r⟩

theorem uSucc (i j : α) : U.{u} (fun W s => Internal.Succ W (s i) (s j)) := by
  unfold Internal.Succ
  apply U.all
  exact U.iff (mem _ _) (U.or (mem _ _) (Uniform.eq _ _))

theorem uGet {f g h : ∀ {N : Type u}, World N → (α → N) → N}
    (a : T f) (b : T g) (c : T h) :
    U (fun W s => Internal.Get W (f W s) (g W s) (h W s)) := by
  have d : U (α := α) (fun W s => ∃ x y z, x = f W s ∧ y = g W s ∧ z = h W s ∧
      Internal.Get W x y z) := by
    apply U.ex
    apply U.ex
    apply U.ex
    let r : α → Option (Option (Option α)) := some ∘ some ∘ some
    exact (a r (some (some none))).and ((b r (some none)).and ((c r none).and (Uniform.get _ _ _)))
  exact d.congr fun _ _ _ => by simp

local macro "localLogic" : tactic => `(tactic| first
  | refine Uniform.mem _ _ | refine Uniform.eq _ _ | refine level _ _
  | refine natural _ | refine domain _ | refine inaccessible _ | refine Uniform.ord _
  | refine vec _ _ | refine Uniform.get _ _ _ | refine gv _ _ _ | refine graph _ _
  | refine inj _ _ _ | refine matching _ _ _ _ | refine uSucc _ _
  | refine Uniform.teq ?_ ?_ | refine Uniform.tmem ?_ ?_ | refine uGet ?_ ?_ ?_
  | refine var _ | refine numeral _ | apply Uniform.tpair
  | apply U.all | apply U.ex | apply U.and | apply U.or | apply U.iff | apply U.neg | apply U.imp)

theorem uSlotTerm (n k p t v y : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  simp only [Option.elim, Bool.false_eq_true, ite_false]
  repeat' localLogic

theorem uSlotAtom (n k p t c b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none) (s t))
      (s c) (s b)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine uSlotTerm _ _ _ _ _ _ | localLogic

theorem uSlotRename (n k p c b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s p)) none (s c) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine uSlotAtom _ _ _ _ _ _ | localLogic

theorem uInitial (l n p : α) : U.{u} (fun W s => initialSlots W (s l) (s n) (s p)) := by
  unfold initialSlots
  repeat' localLogic

theorem uFlat (n κ b l r : α) : U.{u} (fun W s => flat W (s n) (s κ) (s b) (s l) (s r)) := by
  unfold flat Internal.slots
  simp only [Set.ext_iff,Set.mem_ofPred_eq]
  repeat' first | refine uSlotRename _ _ _ _ _ | refine uInitial _ _ _ | localLogic

theorem uElastic (n b : α) : U.{u} (fun W s => Internal.Elastic W (s n) (s b)) := by
  unfold Internal.Elastic Internal.labels
  repeat' localLogic

theorem uLower (m τ d n κ b : α) :
    U.{u} (fun W s => bareLower W (s m) (s τ) (s d) (s n) (s κ) (s b)) := by
  unfold bareLower Internal.Lower Internal.labels Internal.pack
  repeat' first | refine uInitial _ _ _ | localLogic

variable {N : Type u}
def switchBlock (V : World N) (δ B C K R D u w : N) :=
  ∃ h i j t l m p y x b d,
    Internal.Succ V B h ∧ Internal.Succ V h i ∧ Internal.Succ V i j ∧
    Internal.Succ V C t ∧ V.r j t ∧
    Internal.pack V m K b = u ∧ Internal.pack V m D d = w ∧
    initialSlots V l m p ∧ Internal.Match V l p y x ∧ Internal.Get V x l B ∧
    realAt V h δ m x K b ∧ flat V m K b l R ∧
    realAt V t δ l y K R ∧ Internal.Elastic V l R ∧
    aboveOmega V K D ∧ V.r D δ ∧ Inacc V D ∧
    realAt V j δ m x D d ∧ Internal.Elastic V m d ∧
    V.r K D ∧ Internal.Inj V l m p ∧ ∃ η ν ξ a z, V.r ν ξ ∧ V.r ξ η ∧
      realAt V η δ l a K R ∧ realAt V ν δ m z D d ∧ Internal.Match V l p a z

def replyBlock (V : World N) (δ θ J Q w : N) :=
  ∃ l m κ b r τ d p, graphValue V.r J Q p ∧ p = Internal.pack V m κ b ∧
    flat V m κ b l r ∧ Internal.pack V m τ d = w ∧
    (Internal.Record V m τ d ∧ Inacc V τ ∧ V.r θ τ ∧ V.r τ δ) ∧
    Internal.Elastic V m d ∧ bareLower V m τ d l κ r ∧
    ∀ η x, realAt V η δ m x τ d → ∀ a S, Internal.Get V x l a →
      Internal.Get V x (V.num 0) S → V.r δ a ∧ inV V S a ∧ twoBelow V η a

def answerBlock (V : World N) (S B δ K g w : N) :=
  ∃ l m x η τ d, Internal.pack V m τ d = w ∧
    Internal.Succ V K l ∧ Internal.Succ V l m ∧ twoBelow V η B ∧
    realAt V η δ m x τ d ∧ Internal.Get V x (V.num 0) S ∧ Internal.Get V x l B ∧
    ∀ i, V.r i K → ∃ j y, Internal.Succ V i j ∧ V.r j l ∧
      graphValue V.r g i y ∧ Internal.Get V x j (V.pair i y)

def lowerBlock (V : World N) (D k z w : N) :=
  ∃ l m d, Internal.pack V m D d = w ∧ Internal.Succ V l m ∧ bareLower V m D d l k z

local macro "blockLogic" : tactic => `(tactic| repeat' first
  | refine uRealAt _ _ _ _ _ _ | refine uInitial _ _ _ | refine matching _ _ _ _
  | refine uFlat _ _ _ _ _ | refine uElastic _ _ | refine uLower _ _ _ _ _ _
  | refine Uniform.legal _ _ _ | localLogic)

theorem switchU (a b c k r d i j : α) : U.{u} (fun W s =>
    switchBlock W (s a) (s b) (s c) (s k) (s r) (s d) (s i) (s j)) := by
  unfold switchBlock aboveOmega Internal.pack
  blockLogic

theorem replyU (a b c d e : α) : U.{u} (fun W s =>
    replyBlock W (s a) (s b) (s c) (s d) (s e)) := by
  unfold replyBlock Internal.pack Internal.Record twoBelow
  blockLogic

theorem answerU (a b c d e f : α) : U.{u} (fun W s =>
    answerBlock W (s a) (s b) (s c) (s d) (s e) (s f)) := by
  unfold answerBlock Internal.pack twoBelow
  blockLogic

theorem lowerU (a b c d : α) : U.{u} (fun W s =>
    lowerBlock W (s a) (s b) (s c) (s d)) := by
  unfold lowerBlock Internal.pack
  blockLogic
end Local

open InternalIteration InternalEvenRound
section Diagrams
open InternalEvaluation.Syntax
theorem markForm (t i b k : α) : Express.{u} (fun W s =>
    Mark W.rel (s t) (s i) (s b) (s k)) := by
  unfold Mark
  repeat' first | apply ActiveForm | apply PadForm | apply LeForm | apply member
                | apply both | apply implies | apply allQ | apply someQ

theorem finiteForm (o t i : α) : Express.{u} (fun W s =>
    InternalIteration.Finite W.rel (s o) (s t) (s i)) := by
  unfold InternalIteration.Finite Nice
  repeat' first | apply legalForm | apply omegaForm | apply markForm | apply graph
                | apply ActiveForm | apply PadForm | apply LeForm | apply member
                | apply both | apply either | apply implies | apply allQ | apply someQ

theorem stableForm (o t s i : α) : Express.{u} (fun W v =>
    InternalEvaluation.Stable W.rel (v o) (v t) (v s) (v i)) := by
  unfold InternalEvaluation.Stable
  repeat' first | apply DomainForm | apply CalculationForm | apply AncestorForm
                | apply MapForm | apply QuotientNameForm | apply LeForm | apply member
                | apply both | apply equiv | apply implies | apply allQ

theorem tableForm (o t i : α) : Express.{u} (fun W s =>
    InternalEvaluation.Table W.rel (s o) (s t) (s i)) := by
  unfold InternalEvaluation.Table
  repeat' first | apply QueryForm | apply graph | apply value | apply member
                | apply both | apply equiv | apply allQ | apply someQ

theorem dFinite (o : M) (c i : α) :
    D W.r (fun s => InternalIteration.Finite W.r o (s c) (s i)) := by
  obtain ⟨p,hp⟩ := finiteForm.{u} (0 : Fin 3) 1 2
  exact ⟨Fin 3,inferInstance,p,![.inr o,.inl c,.inl i],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dTable (o : M) (c i : α) :
    D W.r (fun s => InternalEvaluation.Table W.r o (s c) (s i)) := by
  obtain ⟨p,hp⟩ := tableForm.{u} (0 : Fin 3) 1 2
  exact ⟨Fin 3,inferInstance,p,![.inr o,.inl c,.inl i],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dStable (o : M) (c d i : α) :
    D W.r (fun s => InternalEvaluation.Stable W.r o (s c) (s d) (s i)) := by
  obtain ⟨p,hp⟩ := stableForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨Fin 4,inferInstance,p,![.inr o,.inl c,.inl d,.inl i],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dDom (o : M) (c i x : α) :
    D W.r (fun s => InternalIteration.Domain W.r o (s c) (s i) (s x)) := by
  obtain ⟨p,hp⟩ := DomainForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨Fin 4,inferInstance,p,![.inr o,.inl c,.inl i,.inl x],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dMap (o : M) (c i j x y : α) :
    D W.r (fun s => Map W.r o (s c) (s i) (s j) (s x) (s y)) := by
  obtain ⟨p,hp⟩ := MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨Fin 6,inferInstance,p,![.inr o,.inl c,.inl i,.inl j,.inl x,.inl y],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dImage (o : M) (c i x y : α) :
    D W.r (fun s => Map W.r o (s c) (W.num 0) (s i) (s x) (s y)) := by
  obtain ⟨p,hp⟩ := MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨Fin 6,inferInstance,p,![.inr o,.inl c,.inr (W.num 0),.inl i,.inl x,.inl y],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dActive (c i b k r g : α) :
    D W.r (fun s => Active W.r (s c) (s i) (s b) (s k) (s r) (s g)) := by
  obtain ⟨p,hp⟩ := ActiveForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨Fin 6,inferInstance,p,![.inl c,.inl i,.inl b,.inl k,.inl r,.inl g],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

theorem dMark (c i b k : α) :
    D W.r (fun s => Mark W.r (s c) (s i) (s b) (s k)) := by
  obtain ⟨p,hp⟩ := markForm.{u} (0 : Fin 4) 1 2 3
  exact ⟨Fin 4,inferInstance,p,![.inl c,.inl i,.inl b,.inl k],
    fun _ => hp ⟨M,inferInstance,W.r⟩ _⟩

end Diagrams

theorem stageModel (Z : SetTheory.models W.r Core.ZFC) {c i}
    (f : InternalIteration.Finite W.r P.ω c i) :
    SetTheory.transitiveModel W.r (InternalIteration.Domain W.r P.ω c i) Core.ZFC :=
  (InternalStages.stages W.r Z P.ω f.2.1 c i (.inl f.1) f.2).models i
    ((InternalStages.indexFacts (fun _ h => Z _ (.inr h)) f.2 (.inl f.1)).2.2.2.2 f.1)

def agrees (W : World M) (P : Data M) (c i : M) (V : World (Carrier W P c i)) :=
  ∀ x y, V.r x y ↔ W.r x.val y.val

theorem stageZ (Z : SetTheory.models W.r Core.ZFC) {c i}
    (f : InternalIteration.Finite W.r P.ω c i) {V : World (Carrier W P c i)}
    [Nonempty (Carrier W P c i)] (a : agrees W P c i V) : SetTheory.models V.r Core.ZFC := by
  rw [show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (a x y)]
  exact (stageModel Z f).2.2

section Reader
open FirstOrder.Language
variable {n : ℕ}

def Read (W : World M) (P : Data M) (c i : M)
    (B : Uniform.Family.{u} (Fin n)) (s : Fin n → M) :=
  AtStage W P c i fun V _ _ => ∃ v, (∀ j, (v j).val = s j) ∧ B V v

def translated (δ : TupleForm 4) (p : TupleForm n) : Form (Fin n ⊕ Fin 3) :=
  Core.translate (Formula.relabel ![some (.inr 0),some (.inr 1),some (.inr 2),none] δ)
    Sum.inl p

theorem interpreted {δ : TupleForm 4} {q m : TupleForm 6}
    (uni : InternalEvaluation.Uniform W.r δ q m) (p : TupleForm n)
    {c i} (v : Fin n → Carrier W P c i) :
    Core.inside W.r (InternalIteration.Domain W.r P.ω c i) p v ↔
    Core.truth W.r (translated δ p) (Sum.elim (Subtype.val ∘ v) ![P.ω,c,i]) := by
  apply interpretation W.r (InternalIteration.Domain W.r P.ω c i) _ _ _ _ _ (fun _ => rfl)
  intro a
  let _ := Core.interpret W.r
  unfold Core.truth
  rw [Formula.realize_relabel]
  refine Iff.trans ?_ (uni.1 P.ω c i a)
  apply iff_of_eq
  unfold Core.satisfies
  congr 1
  funext j
  fin_cases j <;> rfl

theorem dEvery {R : (α → M) → Fin n → Prop} (d : ∀ j, D W.r (fun s => R s j)) :
    D W.r (fun s => ∀ j, R s j) := by
  induction n with
  | zero =>
    exact ((deq W.r true true).sub (fun _ => .inr (W.num 0))).cong
      fun _ => ⟨fun _ j => Fin.elim0 j,fun _ => rfl⟩
  | succ n ih =>
    exact ((d 0).and (ih (R := fun s j => R s j.succ) (fun j => d j.succ))).cong
      fun _ => Fin.forall_fin_succ.symm

/-- Under the finite diagram guard the stage satisfies ZFC. Relativize a
single fixed formula to its domain and check the domain of every argument.
The reverse implication builds a world and a defined hierarchy there. -/
theorem dRead (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i : α)
    {B : Uniform.Family.{u} (Fin n)} (ub : Uniform.U B) (s : Fin n → α) :
    D W.r (fun t => InternalIteration.Finite W.r P.ω (t c) (t i) ∧
      Read W P (t c) (t i) B (t ∘ s)) := by
  obtain ⟨δ,q,m,u⟩ := InternalEvaluation.uniformFormulas.{u}
  obtain ⟨p,hp⟩ := ub
  have dt : D W.r (fun t : α → M => Core.truth W.r (translated δ p)
      (Sum.elim (t ∘ s) ![P.ω,t c,t i])) := by
    refine ⟨_,inferInstance,translated δ p,Sum.elim (Sum.inl ∘ s) ![.inr P.ω,.inl c,.inl i],fun t => ?_⟩
    apply iff_of_eq
    unfold JointFoundations.FND02.satisfies Core.satisfies Core.truth
    congr 1
    funext j
    rcases j with j|j
    · rfl
    fin_cases j <;> rfl
  have dd : D W.r (fun t : α → M => ∀ j, InternalIteration.Domain W.r P.ω (t c) (t i) (t (s j))) :=
    dEvery (W := W) fun j => dDom P.ω c i (s j)
  apply ((dFinite (W := W) P.ω c i).and (dd.and dt)).cong
  intro t
  apply and_congr_right
  intro f
  let S : Set M := InternalIteration.Domain W.r P.ω (t c) (t i)
  let r := fun a b : S => W.r a.val b.val
  have sm := stageModel (P := P) Z f
  let _ : Nonempty S := sm.1.to_subtype
  have z : SetTheory.models r Core.ZFC := sm.2.2
  have test (V : World S) (e : V.r = r) (v : Fin n → S) (hv : ∀ j, (v j).val = t (s j)) :
      B V v ↔ Core.truth W.r (translated δ p) (Sum.elim (t ∘ s) ![P.ω,t c,t i]) := by
    refine (hp V (by rw [e]; exact z) v).symm.trans ?_
    rw [e]
    have k := interpreted (P := P) (c := t c) (i := t i) (u W.r) p v
    rw [← show Subtype.val ∘ v = t ∘ s from funext hv]
    exact k
  constructor
  · rintro ⟨dom,h⟩
    obtain ⟨V,e⟩ := D01_09c3.worldOf (r := r) (fun a ha => z a (.inr ha))
    obtain ⟨H,dh⟩ := available V (by rw [e]; exact z)
    let v : Fin n → S := fun j => ⟨_,dom j⟩
    exact ⟨V,sm.1.to_subtype,by rw [e]; exact fun _ _ => Iff.rfl,H,dh,v,fun _ => rfl,
      (test V e v (fun _ => rfl)).mpr h⟩
  · rintro ⟨V,_,a,H,dh,v,hv,b⟩
    exact ⟨fun j => (show (v j).val = t (s j) from hv j) ▸ (v j).property,
      (test V (funext fun x => funext fun y => propext (a x y)) v hv).mp b⟩
end Reader

section Blocks
variable {c i : M}
def switchRead (W : World M) (P : Data M) (c i δ B C κ r τ u w : M) :=
  InternalIteration.Finite W.r P.ω c i ∧
    Read W P c i (n := 8) (fun V v => switchBlock V (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) ![δ,B,C,κ,r,τ,u,w]

theorem dSwitchRead (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i δ B C κ r τ u w : α) :
    D W.r (fun s => switchRead W P (s c) (s i) (s δ) (s B) (s C) (s κ) (s r) (s τ) (s u) (s w)) := by
  apply (dRead Z P c i (switchU (0 : Fin 8) 1 2 3 4 5 6 7) ![δ,B,C,κ,r,τ,u,w]).cong
  intro s
  have v : s ∘ ![δ,B,C,κ,r,τ,u,w] = ![s δ,s B,s C,s κ,s r,s τ,s u,s w] := by
    funext j
    fin_cases j <;> rfl
  rw [v]
  rfl

def replyRead (W : World M) (P : Data M) (c i δ θ J q w : M) :=
  InternalIteration.Finite W.r P.ω c i ∧
    Read W P c i (n := 5) (fun V v => replyBlock V (v 0) (v 1) (v 2) (v 3) (v 4)) ![δ,θ,J,q,w]

theorem dReplyRead (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i δ θ J q w : α) :
    D W.r (fun s => replyRead W P (s c) (s i) (s δ) (s θ) (s J) (s q) (s w)) := by
  apply (dRead Z P c i (replyU (0 : Fin 5) 1 2 3 4) ![δ,θ,J,q,w]).cong
  intro s
  have v : s ∘ ![δ,θ,J,q,w] = ![s δ,s θ,s J,s q,s w] := by
    funext j
    fin_cases j <;> rfl
  rw [v]
  rfl

def answerRead (W : World M) (P : Data M) (c i S B δ k g w : M) :=
  InternalIteration.Finite W.r P.ω c i ∧
    Read W P c i (n := 6) (fun V v => answerBlock V (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) ![S,B,δ,k,g,w]

theorem dAnswerRead (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i S B δ k g w : α) :
    D W.r (fun s => answerRead W P (s c) (s i) (s S) (s B) (s δ) (s k) (s g) (s w)) := by
  apply (dRead Z P c i (answerU (0 : Fin 6) 1 2 3 4 5) ![S,B,δ,k,g,w]).cong
  intro s
  have v : s ∘ ![S,B,δ,k,g,w] = ![s S,s B,s δ,s k,s g,s w] := by
    funext j
    fin_cases j <;> rfl
  rw [v]
  rfl

def lowerRead (W : World M) (P : Data M) (c i τ K y w : M) :=
  InternalIteration.Finite W.r P.ω c i ∧
    Read W P c i (n := 4) (fun V v => lowerBlock V (v 0) (v 1) (v 2) (v 3)) ![τ,K,y,w]

theorem dLowerRead (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i τ K y w : α) :
    D W.r (fun s => lowerRead W P (s c) (s i) (s τ) (s K) (s y) (s w)) := by
  apply (dRead Z P c i (lowerU (0 : Fin 4) 1 2 3) ![τ,K,y,w]).cong
  intro s
  have v : s ∘ ![τ,K,y,w] = ![s τ,s K,s y,s w] := by
    funext j
    fin_cases j <;> rfl
  rw [v]
  rfl

theorem switchTest (Z : SetTheory.models W.r Core.ZFC)
    (f : InternalIteration.Finite W.r P.ω c i) (L J u κ r w τ : M) :
    Switch W P c i L J u κ r w τ ↔ ∃ B C, ImageAt W P c i L B ∧ ImageAt W P c i J C ∧
      switchRead W P c i P.δ B C κ r τ u w := by
  constructor
  · rintro ⟨V,ne,a,H,h,δ,B,C,l₁,l₂,l₃,t,l,m,p,y,x,b,d,K,R,D,
      ed,bl,cj,ek,er,et,s₁,s₂,s₃,st,jt,eu,ew,rest⟩
    refine ⟨B.val,C.val,bl,cj,f,V,ne,a,H,h,
      ![δ,B,C,K,R,D,Internal.pack V m K b,Internal.pack V m D d],?_,?_⟩
    · intro j
      fin_cases j
      exact ed
      rfl
      rfl
      exact ek
      exact er
      exact et
      exact eu
      exact ew
    · change switchBlock V δ B C K R D (Internal.pack V m K b) (Internal.pack V m D d)
      unfold switchBlock
      simp only [realAt,realizes_iff (stageZ Z f a) h]
      exact ⟨l₁,l₂,l₃,t,l,m,p,y,x,b,d,s₁,s₂,s₃,st,jt,rfl,rfl,rest⟩
  · rintro ⟨B,C,bl,cj,_,V,ne,a,H,h,v,hv,block⟩
    simp only [switchBlock,realAt,realizes_iff (stageZ Z f a) h] at block
    obtain ⟨l₁,l₂,l₃,t,l,m,p,y,x,b,d,s₁,s₂,s₃,st,jt,eu,ew,rest⟩ := block
    refine ⟨V,ne,a,H,h,v 0,v 1,v 2,l₁,l₂,l₃,t,l,m,p,y,x,b,d,v 3,v 4,v 5,
      hv 0,?_,?_,hv 3,hv 4,hv 5,s₁,s₂,s₃,st,jt,?_,?_,rest⟩
    · rw [show (v 1).val = B from hv 1]; exact bl
    · rw [show (v 2).val = C from hv 2]; exact cj
    · rw [eu]; exact hv 6
    · rw [ew]; exact hv 7

theorem replyTest (Z : SetTheory.models W.r Core.ZFC)
    (f : InternalIteration.Finite W.r P.ω c i) (Γ q w : M) :
    LegalReply W P c i Γ q w ↔ ∃ J, ImageAt W P c i Γ J ∧ replyRead W P c i P.δ P.θ J q w := by
  constructor
  · rintro ⟨V,ne,a,H,h,D,J,Q,l,m,κ,b,r,τ,d,ed,et,im,eq,gv,fl,ew,ad,el,lo,dec⟩
    refine ⟨J.val,im,f,V,ne,a,H,h,![D.δ,D.θ,J,Q,Internal.pack V m τ d],?_,?_⟩
    · intro j
      fin_cases j
      exact ed
      exact et
      rfl
      exact eq
      exact ew
    · change replyBlock V D.δ D.θ J Q (Internal.pack V m τ d)
      simp only [replyBlock,realAt,realizes_iff (stageZ Z f a) h]
      exact ⟨l,m,κ,b,r,τ,d,_,gv,rfl,fl,rfl,ad,el,lo,dec⟩
  · rintro ⟨J,im,_,V,ne,a,H,h,v,hv,block⟩
    simp only [replyBlock,realAt,realizes_iff (stageZ Z f a) h] at block
    obtain ⟨l,m,κ,b,r,τ,d,p,gv,rfl,fl,ew,ad,el,lo,dec⟩ := block
    -- Only the two displayed fields occur in the response test.
    let D : Data (Carrier W P c i) := ⟨v 0,v 0,v 0,v 0,v 0,v 0,v 0,v 0,v 0,v 1⟩
    refine ⟨V,ne,a,H,h,D,v 2,v 3,l,m,κ,b,r,τ,d,hv 0,hv 1,?_,hv 3,gv,fl,?_,ad,el,lo,dec⟩
    · rw [show (v 2).val = J from hv 2]; exact im
    · rw [ew]; exact hv 4

theorem answerTest (Z : SetTheory.models W.r Core.ZFC)
    (f : InternalIteration.Finite W.r P.ω c i) (L k g w : M) (dg : InternalIteration.Domain W.r P.ω c i g) :
    Realization W P c i L k g w true ↔ ∃ S B, ImageAt W P c i P.S S ∧ ImageAt W P c i L B ∧
      answerRead W P c i S B P.δ k g w := by
  have abs (V : World (Carrier W P c i)) (a : agrees W P c i V) (G j y : Carrier W P c i) :
      graphValue V.r G j y ↔ graphValue W.r G.val j.val y.val := by
    rw [show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (a x y)]
    exact InternalStages.valueAbs (stageModel Z f).2.1 G j y
  constructor
  · rintro ⟨V,ne,a,H,h,S,B,δ,K,l,m,x,η,τ,d,si,bi,ed,ek,ew,sl,sm,ht,r,gs,gb,mid⟩
    let G : Carrier W P c i := ⟨g,dg⟩
    refine ⟨S.val,B.val,si,bi,f,V,ne,a,H,h,![S,B,δ,K,G,Internal.pack V m τ d],?_,?_⟩
    · intro j
      fin_cases j
      rfl
      rfl
      exact ed
      exact ek
      rfl
      exact ew
    · change answerBlock V S B δ K G (Internal.pack V m τ d)
      simp only [answerBlock,realAt,realizes_iff (stageZ Z f a) h,abs V a]
      exact ⟨l,m,x,η,τ,d,rfl,sl,sm,ht,r,gs,gb,mid⟩
  · rintro ⟨S,B,si,bi,_,V,ne,a,H,h,v,hv,block⟩
    simp only [answerBlock,realAt,realizes_iff (stageZ Z f a) h,abs V a] at block
    obtain ⟨l,m,x,η,τ,d,ew,sl,sm,ht,r,gs,gb,mid⟩ := block
    rw [show (v 4).val = g from hv 4] at mid
    refine ⟨V,ne,a,H,h,v 0,v 1,v 2,v 3,l,m,x,η,τ,d,?_,?_,hv 2,hv 3,?_,sl,sm,ht,r,gs,gb,mid⟩
    · rw [show (v 0).val = S from hv 0]; exact si
    · rw [show (v 1).val = B from hv 1]; exact bi
    · rw [ew]; exact hv 5

omit [Nonempty M] in
theorem lowerTest (f : InternalIteration.Finite W.r P.ω c i) (τ K y w : M) :
    (AtStage W P c i fun U _ _ =>
      ∃ l m D d k z, D.val = τ ∧ k.val = K ∧ z.val = y ∧
        (Internal.pack U m D d).val = w ∧ Internal.Succ U l m ∧ bareLower U m D d l k z) ↔
    lowerRead W P c i τ K y w := by
  constructor
  · rintro ⟨V,ne,a,H,h,l,m,D,d,k,z,et,ek,ey,ew,sl,lo⟩
    refine ⟨f,V,ne,a,H,h,![D,k,z,Internal.pack V m D d],?_,l,m,d,rfl,sl,lo⟩
    intro j
    fin_cases j
    exact et
    exact ek
    exact ey
    exact ew
  · rintro ⟨_,V,ne,a,H,h,v,hv,l,m,d,ew,sl,lo⟩
    exact ⟨V,ne,a,H,h,l,m,v 0,d,v 1,v 2,hv 0,hv 1,hv 2,
      (congrArg Subtype.val ew).trans (hv 3),sl,lo⟩
end Blocks

section Rank
theorem ranksAgree (F : modelsZF W.r) {R S : M → M → Prop}
    (hr : Rank.ranks W.r R) (dr : Def₂ W.r R)
    (hs : Rank.ranks W.r S) (ds : Def₂ W.r S) :
    ∀ x a b, R x a → S x b → a = b := by
  refine setInduction F ?_ ?_
  · apply D.all
    apply D.all
    apply D.imp
    · exact dr _ _
    apply D.imp
    · exact ds _ _
    exact deq _ _ _
  intro x ih a b ra sb
  apply setExt F
  intro t
  rw [(hr.2 x a ra).2.1,(hs.2 x b sb).2.1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro ix
  obtain ⟨u,ru⟩ := (hr.1 i).exists
  obtain ⟨v,sv⟩ := (hs.1 i).exists
  obtain rfl := ih i ix u v ru sv
  constructor
  · rintro ⟨z,rz,lt⟩
    exact ⟨z,(hr.1 i).unique ru rz ▸ sv,lt⟩
  · rintro ⟨z,sz,lt⟩
    exact ⟨z,(hs.1 i).unique sv sz ▸ ru,lt⟩

/-- Test one ambient definable rank. Internal Foundation identifies any
other definable rank with this one on each set. -/
theorem dAgree (F : modelsZF W.r) (o : M) (c i j r : α) :
    D W.r (fun s => InternalStages.AgreeBelow W.r
      (InternalIteration.Domain W.r o (s c) (s i)) (InternalIteration.Domain W.r o (s c) (s j)) (s r)) := by
  obtain ⟨R,V,h,dr⟩ := ExtenderTruth.Codes.hierarchyExists F
  have d : D W.r (fun s : α → M => ∀ x a, R x a → W.r a (s r) →
      (InternalIteration.Domain W.r o (s c) (s i) x ↔ InternalIteration.Domain W.r o (s c) (s j) x)) := by
    repeat' first | refine dr _ _ | refine dDom o _ _ _ | refine D.mem _ _ _
                  | apply D.all | apply D.imp | apply diff
  apply d.cong
  intro s
  constructor
  · intro a S hs ds x b sx br
    obtain ⟨u,ru⟩ := (h.1.1 x).exists
    obtain rfl := ranksAgree F h.1 dr hs ds x u b ru sx
    exact a x u ru br
  · exact fun e => e R h.1 dr
end Rank

section Odd
variable {T L R Γ : M}

omit [Nonempty M] in
theorem oddFields (W : World M) (P : Data M) (T L R Γ n s c a q G d o g u κ r : M) :
    InternalOddRound.Step W P T L R Γ (key W n s c a q G) (output W d o g u κ r) ↔
    Prefix W P T L R Γ n s c a q G ∧ Extension W P T L Γ n s c a q G d o g u κ r := by
  constructor
  · rintro ⟨n',s',c',a',q',G',d',o',g',u',κ',r',e,f,h⟩
    simp only [key,output,pairEq] at e f
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := f
    exact h
  · exact fun h => ⟨n,s,c,a,q,G,d,o,g,u,κ,r,rfl,rfl,h⟩

theorem dApply {B : M → M → Prop} (d : Def₂ W.r B)
    {f g : (α → M) → M} (a : DefTerm W f) (b : DefTerm W g) :
    D W.r (fun s => B (f s) (g s)) := by
  have h : D W.r (fun s => ∃ x y, x = f s ∧ y = g s ∧ B x y) := by
    apply D.ex
    apply D.ex
    exact (a (some ∘ some) (some none)).and ((b (some ∘ some) none).and (d (some none) none))
  exact h.cong fun _ => by simp

def CanContinue (W : World M) (P : Data M) (T L R Γ : M) :=
  ∀ n s c a q G, Prefix W P T L R Γ n s c a q G →
    ∃ d o g u κ r, Extension W P T L Γ n s c a q G d o g u κ r

theorem dPrefix (F : modelsZF W.r) (next : CanContinue W P T L R Γ)
    (d : Def₂ W.r (InternalOddRound.Step W P T L R Γ)) (n s c a q G : α) :
    D W.r (fun v => Prefix W P T L R Γ (v n) (v s) (v c) (v a) (v q) (v G)) := by
  have h : D W.r (fun v : α → M => ∃ y, InternalOddRound.Step W P T L R Γ
      (key W (v n) (v s) (v c) (v a) (v q) (v G)) y) := by
    apply D.ex
    unfold key
    apply dApply d
    all_goals repeat' first | refine tvar _ | apply tpair F
  apply h.cong
  intro v
  constructor
  · rintro ⟨_,n',s',c',a',q',G',d',o',g',u',κ',r',e,_,p,_⟩
    simp only [key,pairEq] at e
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := e
    rwa [e₁,e₂,e₃,e₄,e₅,e₆] at p
  · intro p
    obtain ⟨d',o,g,u,κ,r,e⟩ := next _ _ _ _ _ _ p
    exact ⟨_,(oddFields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨p,e⟩⟩
end Odd

section Assembly
open Homogeneity

def edgeCode (W : World M) (P : Data M) (c n a o e q κ r w τ : M) :=
  ∃ b ρ f K y, (n = W.num 0 → b = o) ∧ (n ≠ W.num 0 → b = a) ∧
    Active W.r c o b κ ρ f ∧ inV W f P.δ ∧ Mark W.r c o b κ ∧
    aboveOmega W τ ρ ∧ W.r ρ P.δ ∧
    (∀ i z k σ h, W.r i o → Active W.r c i z k σ h → W.r σ ρ) ∧
    (∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c o)
        (InternalIteration.Domain W.r P.ω c b) l) ∧
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c o)
      (InternalIteration.Domain W.r P.ω c e) ρ ∧
    Map W.r P.ω c a e q q ∧
    (∀ i x v, W.r i n → graphValue W.r q i (W.pair x v) → Map W.r P.ω c a e v v) ∧
    Map W.r P.ω c a e κ K ∧ Map W.r P.ω c a e r y ∧ lowerRead W P c e τ K y w

omit [Nonempty M] in
theorem edgeTest {c n a o e q κ r w τ : M} (f : InternalIteration.Finite W.r P.ω c e) :
    ReturnEdge W P c n a o e q κ r w τ ↔ edgeCode W P c n a o e q κ r w τ := by
  unfold ReturnEdge edgeCode
  iterate 5 apply exists_congr; intro
  iterate 14 apply and_congr_right; intro
  exact lowerTest f _ _ _ _

theorem dEdge (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c n a o e q κ r w τ : α) :
    D W.r (fun s => edgeCode W P (s c) (s n) (s a) (s o) (s e) (s q) (s κ) (s r) (s w) (s τ)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold edgeCode aboveOmega Ne
  repeat' first
    | refine dActive _ _ _ _ _ _ | refine dFixedV F _ _ | refine dMark _ _ _ _
    | refine dAgree F P.ω _ _ _ _ | refine dMap P.ω _ _ _ _ _ | refine ResponseTree.dDom Z _
    | refine dLowerRead Z P _ _ _ _ _ _ | refine dTermValue _ _ ?_
    | refine dzero _ _ | refine deq _ _ _ | refine D.mem _ _ _ | refine dparam _ _
    | apply D.neg | apply D.and | apply D.imp | apply D.all | apply D.ex
    | refine tvar _ | apply tpair F

def completeCode (W : World M) (P : Data M) (T L J R Γ n s a q G c o g u κ r c' e w : M) :=
  Next W.r o e ∧ InternalEvaluation.Same W.r c c' o ∧
  InternalEvaluation.Stable W.r P.ω c c' o ∧
  InternalIteration.Finite W.r P.ω c' e ∧ Bounds W P c' e ∧
  InternalEvaluation.Table W.r P.ω c' e ∧
  ∃ k v t τ m G', Position W P T s n k v t ∧
    (∃ S B, ImageAt W P c o P.S S ∧ ImageAt W P c o L B ∧ answerRead W P c o S B P.δ k g w) ∧
    (∃ B C, ImageAt W P c o L B ∧ ImageAt W P c o J C ∧ switchRead W P c o P.δ B C κ r τ u w) ∧
    inV W w P.δ ∧ edgeCode W P c' n a o e q κ r w τ ∧
    (∃ Y, ImageAt W P c' e Γ Y ∧ replyRead W P c' e P.δ P.θ Y q w) ∧
    Next W.r n m ∧ Append W n m G g G' ∧
    ∀ x, W.r x P.X → ∃ s' q', Append W n m s x s' ∧ Append W n m q (W.pair x w) q' ∧
      Prefix W P T L R Γ m s' c' e q' G'

theorem completeTest (Z : SetTheory.models W.r Core.ZFC)
    {T L J R Γ n s a q G c o g u κ r d e w : M}
    (f : InternalIteration.Finite W.r P.ω c o) (dg : InternalIteration.Domain W.r P.ω c o g) :
    Completion W P T L J R Γ n s a q G c o g u κ r d e w ↔
    completeCode W P T L J R Γ n s a q G c o g u κ r d e w := by
  unfold Completion completeCode
  iterate 3 apply and_congr_right; intro
  apply and_congr_right
  intro fe
  iterate 2 apply and_congr_right; intro
  iterate 6 apply exists_congr; intro
  rw [answerTest Z f _ _ _ _ dg,switchTest Z f,edgeTest fe,replyTest Z fe]

theorem dImageConst (P : Data M) (x : M) (c i y : α) :
    D W.r (fun s => ImageAt W P (s c) (s i) x (s y)) :=
  (dImage (W := W) P.ω (0 : Fin 4) 1 2 3).sub ![.inl c,.inl i,.inr x,.inl y]

theorem dAnswer (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i S B k g w : α) :
    D W.r (fun s => answerRead W P (s c) (s i) (s S) (s B) P.δ (s k) (s g) (s w)) :=
  (dAnswerRead Z P (0 : Fin 8) 1 2 3 4 5 6 7).sub
    ![.inl c,.inl i,.inl S,.inl B,.inr P.δ,.inl k,.inl g,.inl w]

theorem dSwitch (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i B C κ r τ u w : α) :
    D W.r (fun s => switchRead W P (s c) (s i) P.δ (s B) (s C) (s κ) (s r) (s τ) (s u) (s w)) :=
  (dSwitchRead Z P (0 : Fin 10) 1 2 3 4 5 6 7 8 9).sub
    ![.inl c,.inl i,.inr P.δ,.inl B,.inl C,.inl κ,.inl r,.inl τ,.inl u,.inl w]

theorem dReply (Z : SetTheory.models W.r Core.ZFC) (P : Data M) (c i Y q w : α) :
    D W.r (fun s => replyRead W P (s c) (s i) P.δ P.θ (s Y) (s q) (s w)) :=
  (dReplyRead Z P (0 : Fin 7) 1 2 3 4 5 6).sub
    ![.inl c,.inl i,.inr P.δ,.inr P.θ,.inl Y,.inl q,.inl w]

theorem dComplete (Z : SetTheory.models W.r Core.ZFC) {T L R Γ : M} (J : M)
    (next : CanContinue W P T L R Γ) (d : Def₂ W.r (InternalOddRound.Step W P T L R Γ))
    (n s a q G c o g u κ r c' e w : α) :
    D W.r (fun v => completeCode W P T L J R Γ (v n) (v s) (v a) (v q) (v G)
      (v c) (v o) (v g) (v u) (v κ) (v r) (v c') (v e) (v w)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold completeCode InternalEvaluation.Same Bounds Position InternalEvenRound.Append Next Le
  repeat' first
    | refine dStable P.ω _ _ _ | refine dFinite P.ω _ _ | refine dTable P.ω _ _
    | refine dActive _ _ _ _ _ _ | refine dFixedV F _ _ | refine dImageConst P _ _ _ _
    | refine dAnswer Z P _ _ _ _ _ _ _ | refine dSwitch Z P _ _ _ _ _ _ _ _ _
    | refine dReply Z P _ _ _ _ _ | refine dEdge Z P _ _ _ _ _ _ _ _ _ _
    | refine dPrefix F next d _ _ _ _ _ _
    | refine dSeq _ _ _ | refine dCut _ _ _ | refine dGraph _ _
    | refine graphD _ _ _ _ | refine dgraph _ _ _ | refine dTermValue _ _ ?_
    | refine deq _ _ _ | refine D.mem _ _ _ | refine dparam _ _ | refine dLeft _ _
    | apply D.and | apply D.imp | apply D.all | apply D.ex | apply diff | apply dor
    | refine tvar _ | apply tpair F

theorem definable (Z : SetTheory.models W.r Core.ZFC) {T L R Γ : M} (J : M)
    (next : CanContinue W P T L R Γ) (d : Def₂ W.r (InternalOddRound.Step W P T L R Γ)) :
    Def₂ W.r (InternalEvenRound.Step W P T L J R Γ) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  intro β x y
  have test : D W.r (fun v : β → M => ∃ n s c a q G t o g u κ r c' e w,
      v x = W.pair (key W n s c a q G) (output W t o g u κ r) ∧ v y = W.pair c' (W.pair e w) ∧
      InternalOddRound.Step W P T L R Γ (key W n s c a q G) (output W t o g u κ r) ∧
      completeCode W P T L J R Γ n s a q G t o g u κ r c' e w) := by
    iterate 15 apply D.ex
    unfold key output
    apply D.and
    · apply teq
      repeat' first | refine tvar _ | apply tpair F
    apply D.and
    · apply teq
      repeat' first | refine tvar _ | apply tpair F
    apply D.and
    · apply dApply d
      all_goals repeat' first | refine tvar _ | apply tpair F
    exact dComplete Z J next d _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply test.cong
  intro v
  unfold InternalEvenRound.Step
  iterate 15 apply exists_congr; intro
  iterate 2 apply and_congr_right; intro
  rw [oddFields,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro ext
  have fin := ext.2.2.2.1
  obtain ⟨k,b,t,_,_,sec,_⟩ := ext.2.2.2.2.2.2
  exact (completeTest Z fin sec.1).symm
end Assembly

/-- The odd-round premise supplies a definable graph and totality on
prefixes. The upper top may be any member of a full witness. -/
theorem step_conditional (odd : InternalOddRound.Expected.extend.{u}) : Expected.step.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh lt ind tree β C J gap L₂ L₃ J₁ _
  obtain ⟨_,next,select⟩ := odd W P A H T L L₁ R Γ h dh lt ind tree
  exact definable (zfc h) J next select.1

end PC2D1.FND06.InternalEvenDefinability

universe v8_closure_a9d8f8bfa171babe_u0
theorem _root_.«PC2D1».«FND06».«InternalEvenDefinability».«step» : _root_.«PC2D1».«FND06».«InternalEvenDefinability».«Expected».«step».{v8_closure_a9d8f8bfa171babe_u0} :=
  @_root_.«PC2D1».«FND06».«InternalEvenDefinability».«step_conditional».{v8_closure_a9d8f8bfa171babe_u0} (@_root_.«PC2D1».«FND06».«InternalOddRound».«extend».{v8_closure_a9d8f8bfa171babe_u0})
