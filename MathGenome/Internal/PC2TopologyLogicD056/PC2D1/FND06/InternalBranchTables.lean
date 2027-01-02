import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOperations

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranchCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalBranchTables
open InternalIteration Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
open FiniteClosure D01_09b1.Internal
variable {M : Type u} [Nonempty M] (E : M → M → Prop) {α : Type}

private theorem onD (f a : α) : D E (fun s => graphOn E (s f) (s a)) :=
  Local.graphOnD ⟨M,inferInstance,E⟩ f a

private theorem subsetD (i j : α) : D E (fun s => setIncl E (s i) (s j)) :=
  D.all ((D.mem E none (some i)).imp (D.mem E none (some j)))

set_option maxHeartbeats 2000000

theorem dMaximum (x y z : α) :
    Reflection.D E (fun s => PreExtender.Maximum E (s x) (s y) (s z)) := by
  unfold PreExtender.Maximum
  repeat' first | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply orD

theorem dPairBefore (x y a b : α) :
    Reflection.D E (fun s => PreExtender.PairBefore E (s x) (s y) (s a) (s b)) := by
  unfold PreExtender.PairBefore
  repeat' first | apply dMaximum | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply orD

theorem dZero (x : α) :
    Reflection.D E (fun s => InternalIteration.Zero E (s x)) := by
  unfold InternalIteration.Zero
  repeat' first | apply Reflection.D.mem | apply Reflection.D.neg | apply Reflection.D.all

theorem dNext (x y : α) :
    Reflection.D E (fun s => InternalIteration.Next E (s x) (s y)) := by
  unfold InternalIteration.Next
  repeat' first | apply Reflection.D.mem | apply eqD | apply Reflection.D.all | apply iffD | apply orD

theorem dLe (x y : α) :
    Reflection.D E (fun s => InternalIteration.Le E (s x) (s y)) := by
  unfold InternalIteration.Le
  repeat' first | apply Reflection.D.mem | apply eqD | apply orD

theorem dPair (p x y z : α) :
    Reflection.D E (fun s => InternalIteration.Pair E (s p) (s x) (s y) (s z)) := by
  unfold InternalIteration.Pair
  repeat' first | apply graphD | apply pairD | apply Reflection.D.and | apply Reflection.D.ex

theorem dCoding (p a : α) :
    Reflection.D E (fun s => InternalIteration.Coding E (s p) (s a)) := by
  unfold InternalIteration.Coding
  simp only [ExistsUnique]
  repeat' first | apply dPairBefore | apply dPair | apply Reflection.D.ord | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dAtomE (p k g f a h b : α) :
    Reflection.D E (fun s => InternalIteration.Atom E (s p) (s k) (s g) E (s f) (s a) (s h) (s b)) := by
  unfold InternalIteration.Atom
  unfold InternalIteration.Binary
  repeat' first | apply dPair | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dAtomEq (p k g f a h b : α) :
    Reflection.D E (fun s => InternalIteration.Atom E (s p) (s k) (s g) Eq (s f) (s a) (s h) (s b)) := by
  unfold InternalIteration.Atom
  unfold InternalIteration.Binary
  repeat' first | apply dPair | apply graphD | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dPad (t i : α) :
    Reflection.D E (fun s => InternalIteration.Pad E (s t) (s i)) := by
  unfold InternalIteration.Pad
  repeat' first | apply dZero | apply graphD | apply Reflection.D.and | apply Reflection.D.ex

theorem dActive (t i b k r g : α) :
    Reflection.D E (fun s => InternalIteration.Active E (s t) (s i) (s b) (s k) (s r) (s g)) := by
  unfold InternalIteration.Active
  repeat' first | apply graphD | apply pairD | apply Reflection.D.and | apply Reflection.D.ex

theorem dParent (t i b : α) :
    Reflection.D E (fun s => InternalIteration.Parent E (s t) (s i) (s b)) := by
  unfold InternalIteration.Parent
  repeat' first | apply dPad | apply dActive | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply orD

theorem dNode (o t j : α) :
    Reflection.D E (fun s => InternalIteration.Node E (s o) (s t) (s j)) := by
  unfold InternalIteration.Node
  repeat' first | apply dZero | apply dNext | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply orD

theorem dLink (t b j : α) :
    Reflection.D E (fun s => InternalIteration.Link E (s t) (s b) (s j)) := by
  unfold InternalIteration.Link
  repeat' first | apply dNext | apply dParent | apply Reflection.D.and | apply Reflection.D.ex

theorem dAncestor (o t i j : α) :
    Reflection.D E (fun s => InternalIteration.Ancestor E (s o) (s t) (s i) (s j)) := by
  unfold InternalIteration.Ancestor
  repeat' first | apply dLe | apply dNode | apply dLink | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.imp | apply Reflection.D.all

theorem dBound (v : α) :
    Reflection.D E (fun s => InternalIteration.Bound E (s v)) := by
  unfold InternalIteration.Bound
  repeat' first | apply dZero | apply dNext | apply onD | apply subsetD | apply graphD | apply Reflection.D.ord | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.neg | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dRep (P k r f a : α) :
    Reflection.D E (fun s => InternalIteration.Rep E (s P) (s k) (s r) (s f) (s a)) := by
  unfold InternalIteration.Rep
  repeat' first | apply onD | apply Reflection.D.mem | apply Reflection.D.and

theorem dName (C f a x : α) :
    Reflection.D E (fun s => InternalIteration.Name E (s C) (s f) (s a) (s x)) := by
  unfold InternalIteration.Name
  repeat' first | apply graphD | apply pairD | apply Reflection.D.and | apply Reflection.D.ex

theorem dCollapse (P k r g C : α) :
    Reflection.D E (fun s => InternalIteration.Collapse E (s P) (s k) (s r) (s g) (s C)) := by
  unfold InternalIteration.Collapse
  repeat' first | apply dCoding | apply dRep | apply dName | apply dAtomE | apply dAtomEq | apply onD | apply pairD | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dStep (t v D i T C : α) :
    Reflection.D E (fun s => InternalIteration.Step E (s t) (s v) (s D) (s i) (s T) (s C)) := by
  unfold InternalIteration.Step
  repeat' first | apply dZero | apply dLe | apply dPad | apply dActive | apply dName | apply dCollapse | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.all | apply iffD | apply orD

theorem dCalculation (t j v D U : α) :
    Reflection.D E (fun s => InternalIteration.Calculation E (s t) (s j) (s v) (s D) (s U)) := by
  unfold InternalIteration.Calculation
  repeat' first | apply dZero | apply dNext | apply dBound | apply dStep | apply onD | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all

theorem dDomain (o t j x : α) :
    Reflection.D E (fun s => InternalIteration.Domain E (s o) (s t) (s j) (s x)) := by
  unfold InternalIteration.Domain
  repeat' first | apply dNode | apply dCalculation | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex

theorem dQuotientName (o t i f a x : α) :
    Reflection.D E (fun s => InternalIteration.QuotientName E (s o) (s t) (s i) (s f) (s a) (s x)) := by
  unfold InternalIteration.QuotientName
  repeat' first | apply dNext | apply dNode | apply dName | apply dCalculation | apply graphD | apply Reflection.D.and | apply Reflection.D.ex

theorem dEdge (o t b n x y : α) :
    Reflection.D E (fun s => InternalIteration.Edge E (s o) (s t) (s b) (s n) (s x) (s y)) := by
  unfold InternalIteration.Edge
  repeat' first | apply dNext | apply dPad | apply dActive | apply dQuotientName | apply onD | apply graphD | apply Reflection.D.mem | apply eqD | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply orD

theorem dMap (o t i j x y : α) :
    Reflection.D E (fun s => InternalIteration.Map E (s o) (s t) (s i) (s j) (s x) (s y)) := by
  unfold InternalIteration.Map
  repeat' first | apply dLink | apply dAncestor | apply dDomain | apply dEdge | apply onD | apply graphD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply iffD

theorem dCofinal (o t B : α) :
    Reflection.D E (fun s => InternalIteration.Cofinal E (s o) (s t) (s B)) := by
  unfold InternalIteration.Cofinal
  repeat' first | apply dZero | apply dAncestor | apply subsetD | apply Reflection.D.mem | apply Reflection.D.and | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all | apply orD


variable {E}

theorem separate (Z : SetTheory.models E Core.ZFC) (a : M) (R : M → Prop)
    (d : D E (fun s : Unit → M => R (s ()))) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ R x :=
  separateD ⟨M,inferInstance,E⟩ (basicOfLocal (localOfZFC Z a)) a (R := R) d

theorem branchSet (Z : SetTheory.models E Core.ZFC) (o t : M) :
    ∃ B, ∀ b, E b B ↔ Cofinal E o t b := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨p,hp⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) o
  obtain ⟨B,hB⟩ := separate Z p (Cofinal E o t)
    ((dCofinal E (0 : Fin 3) 1 2).sub ![.inr o,.inr t,.inl ()])
  exact ⟨B,fun b => (hB b).trans (and_iff_right_of_imp fun h => (hp b).mpr h.1)⟩

theorem domainFamily (Z : SetTheory.models E Core.ZFC) (o B : M) :
    ∃ G, graphOn E G o ∧ ∀ n d, graphValue E G n d → ∀ b, E b d ↔ E b B ∧ E n b := by
  let R := fun n d => ∀ b, E b d ↔ E b B ∧ E n b
  have dr : Def₂ E R := by
    intro α n d
    exact D.all (iffD (D.mem E none (some d)) ((memC E none B).and (D.mem E (some n) none)))
  obtain ⟨G,hG,sel⟩ := selectGraph Z o R dr (fun n _ =>
    separate Z B (fun b => E n b) ((D.mem E true false).sub (fun i => if i then .inr n else .inl ())))
  refine ⟨G,hG,fun n d v => ?_⟩
  have hn := (hG.1.1 n).mpr ⟨_,v⟩
  obtain ⟨e,w,r⟩ := sel n hn
  exact (hG.1.2 _ hn).unique w v ▸ r

/-- A descent indexed by the nodes themselves. -/
def Full (E : M → M → Prop) (o t b g : M) :=
  graphOn E g b ∧
  (∀ n a, graphValue E g n a → isOrdSet E a ∧ Domain E o t n a) ∧
  ∀ m n a c, Ancestor E o t m n → ¬ m = n → graphValue E g m a → graphValue E g n c →
    ∃ y, Map E o t m n a y ∧ E c y

theorem dFull (E : M → M → Prop) (o t b g : α) :
    D E (fun s => Full E (s o) (s t) (s b) (s g)) := by
  unfold Full
  repeat' first | apply onD | apply dDomain | apply dAncestor | apply dMap | apply graphD
                | apply D.ord | apply D.mem | apply eqD | apply D.and | apply D.ex
                | apply D.neg | apply D.imp | apply D.all

theorem chooseFull (Z : SetTheory.models E Core.ZFC) (o t B : M)
    (h : ∀ b, E b B → ∃ g, Full E o t b g) :
    ∃ G, graphOn E G B ∧ ∀ b g, graphValue E G b g → Full E o t b g := by
  have dr : Def₂ E (Full E o t) := fun x y =>
    (dFull E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr t,.inl x,.inl y]
  obtain ⟨G,hG,sel⟩ := selectGraph Z B _ dr h
  refine ⟨G,hG,fun b g v => ?_⟩
  have hb := (hG.1.1 b).mpr ⟨_,v⟩
  obtain ⟨e,w,r⟩ := sel b hb
  exact (hG.1.2 _ hb).unique w v ▸ r

open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

/-- The range of the union of all the chosen graphs contains precisely
the labels. No regularity or cofinality condition on the bound is needed. -/
theorem boundFull (H : modelsZF E) {o t G : M}
    (full : ∀ b g, graphValue E G b g → Full E o t b g) :
    ∃ θ, isOrdSet E θ ∧ ∀ b g n a, graphValue E G b g → graphValue E g n a → E a θ := by
  obtain ⟨A,hA⟩ := (existsRange E H G).exists
  obtain ⟨U,hU⟩ := (unionSemantics E).mp (H _ ((memZF _).mpr (by simp))) A
  obtain ⟨L,hL⟩ := (existsRange E H U).exists
  have ord (a) (ha : E a L) : isOrdSet E a := by
    obtain ⟨n,p,hp,k⟩ := (hL a).mp ha
    obtain ⟨g,hg,hpg⟩ := (hU p).mp hp
    obtain ⟨b,v⟩ := (hA g).mp hg
    exact ((full b g v).2.1 n a ⟨p,hpg,k⟩).1
  obtain ⟨u,_,hu,le,_⟩ := (ordinalFamily E H L ord).2
  obtain ⟨θ,hθ,next⟩ := HierarchyProof.successorOrd H hu
  refine ⟨θ,hθ,?_⟩
  rintro b g n a v ⟨p,hp,k⟩
  exact (next a).mpr (le a ((hL a).mpr ⟨n,p,(hU p).mpr ⟨g,(hA g).mpr ⟨b,v⟩,hp⟩,k⟩))

def Row (E : M → M → Prop) (G D n f : M) :=
  ∃ d, graphValue E D n d ∧ graphOn E f d ∧
    ∀ b a, graphValue E f b a → ∃ g, graphValue E G b g ∧ graphValue E g n a

theorem transpose (Z : SetTheory.models E Core.ZFC) {o t B G D : M}
    (hg : graphOn E G B) (full : ∀ b g, graphValue E G b g → Full E o t b g)
    (hd : graphOn E D o) (through : ∀ n d, graphValue E D n d → ∀ b, E b d ↔ E b B ∧ E n b) :
    ∃ F, graphOn E F o ∧ ∀ n f, graphValue E F n f → Row E G D n f := by
  have dr : Def₂ E (Row E G D) := by
    intro α n f
    unfold Row
    repeat' first | apply onD | apply graphC | apply graphD | apply Reflection.D.and
                  | apply Reflection.D.ex | apply Reflection.D.imp | apply Reflection.D.all
  have ex (n) (hn : E n o) : ∃ f, Row E G D n f := by
    obtain ⟨d,vd⟩ := (hd.1.2 _ hn).exists
    let R := fun b a => ∃ g, graphValue E G b g ∧ graphValue E g n a
    have rel : Def₂ E R := by
      intro α b a
      exact Reflection.D.ex ((graphC E G (some b) none).and
        ((graphD E (0 : Fin 3) 1 2).sub ![.inl none,.inr n,.inl (some a)]))
    obtain ⟨f,hf,s⟩ := selectGraph Z d R rel (by
      intro b hb
      obtain ⟨hB,nb⟩ := (through _ _ vd b).mp hb
      obtain ⟨g,v⟩ := (hg.1.2 _ hB).exists
      obtain ⟨a,w⟩ := ((full _ _ v).1.1.2 n nb).exists
      exact ⟨a,g,v,w⟩)
    refine ⟨f,d,vd,hf,fun b a v => ?_⟩
    have hb := (hf.1.1 b).mpr ⟨_,v⟩
    obtain ⟨e,w,r⟩ := s b hb
    exact (hf.1.2 _ hb).unique w v ▸ r
  obtain ⟨F,hF,s⟩ := selectGraph Z o _ dr ex
  refine ⟨F,hF,fun n f v => ?_⟩
  have hn := (hF.1.1 n).mpr ⟨_,v⟩
  obtain ⟨e,w,r⟩ := s n hn
  exact (hF.1.2 _ hn).unique w v ▸ r

section Closure
variable {S : Set M}

private theorem liftTwo (tr : Core.transitiveClass E S) {x y z : S} (p : twoSet (fun x y : S => E x.val y.val) x y z) :
    twoSet E x.val y.val z.val := by
  intro a
  constructor
  · intro h
    exact ((p ⟨a,tr _ _ h z.property⟩).mp h).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (p x).mpr (.inl rfl)
    · exact (p y).mpr (.inr rfl)

private theorem liftPair (tr : Core.transitiveClass E S) {x y z : S} (p : kuratowski (fun x y : S => E x.val y.val) x y z) :
    kuratowski E x.val y.val z.val := by
  obtain ⟨a,h,b,k,l⟩ := p
  exact ⟨_,liftTwo tr h,_,liftTwo tr k,liftTwo tr l⟩

theorem pairInside (H : modelsZF E) (T : SetTheory.transitiveModel E S Core.ZFC)
    {x y p : M} (hx : x ∈ S) (hy : y ∈ S) (hp : kuratowski E x y p) : p ∈ S := by
  let : Nonempty S := ⟨⟨x,hx⟩⟩
  have Z : modelsZF (fun x y : S => E x.val y.val) := fun φ h => T.2.2 φ (.inr h)
  obtain ⟨q,hq⟩ := (pairExists _ Z ⟨x,hx⟩ ⟨y,hy⟩).exists
  exact (pairExists E H x y).unique (liftPair T.2.1 hq) hp ▸ q.property

theorem rangeInside (H : modelsZF E) (T : SetTheory.transitiveModel E S Core.ZFC)
    {f A : M} (hf : f ∈ S) (hr : isRange E f A) : A ∈ S := by
  let : Nonempty S := ⟨⟨f,hf⟩⟩
  have Z : modelsZF (fun x y : S => E x.val y.val) := fun φ h => T.2.2 φ (.inr h)
  obtain ⟨B,hB⟩ := (existsRange _ Z ⟨f,hf⟩).exists
  have tr := T.2.1
  suffices isRange E f B.val from (existsRange E H f).unique this hr ▸ B.property
  intro y
  constructor
  · intro h
    obtain ⟨x,p,hp,k⟩ := (hB ⟨y,tr _ _ h B.property⟩).mp h
    exact ⟨_,_,hp,liftPair tr k⟩
  · rintro ⟨x,p,hp,k⟩
    obtain ⟨a,ha,b,hb,l⟩ := k
    have bs := tr _ _ ((l b).mpr (.inr rfl)) (tr _ _ hp hf)
    let i : S := ⟨x,tr _ _ ((hb x).mpr (.inl rfl)) bs⟩
    let j : S := ⟨y,tr _ _ ((hb y).mpr (.inr rfl)) bs⟩
    obtain ⟨q,hq⟩ := (pairExists _ Z i j).exists
    have eq : p = q.val := (pairExists E H x y).unique ⟨a,ha,b,hb,l⟩ (liftPair tr hq)
    exact (hB j).mpr ⟨i,q,show E q.val f from eq ▸ hp,hq⟩

/-- A nonempty small set is the range of a sequence, with repetitions
allowed outside the image of its injection. -/
theorem smallInside (Z : SetTheory.models E Core.ZFC) (T : SetTheory.transitiveModel E S Core.ZFC)
    (cl : InternalStages.Closed E S) (ords : ∀ x, isOrdSet E x → x ∈ S)
    {a A : M} (len : Length E a) (sub : ∀ x, E x A → x ∈ S)
    (R : M → M → Prop) (dr : Def₂ E R)
    (onto : ∀ x, E x A → ∃ i, E i a ∧ R i x)
    (unique : ∀ i x y, R i x → R i y → x = y) : A ∈ S := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  by_cases ex : ∃ x, E x A
  · obtain ⟨x,hx⟩ := ex
    let P := fun i y => E y A ∧ (R i y ∨ (y = x ∧ ¬ ∃ z, E z A ∧ R i z))
    have dp : Def₂ E P := by
      intro α i y
      exact (memC E y A).and (orD (dr i y)
        ((Local.eqC (S := ⟨M,inferInstance,E⟩) E y x).and
          (D.ex ((memC E none A).and (dr (some i) none))).neg))
    obtain ⟨f,hf,sel⟩ := selectGraph Z a P dp (by
      intro i _
      by_cases h : ∃ z, E z A ∧ R i z
      · obtain ⟨z,hz,v⟩ := h
        exact ⟨z,hz,.inl v⟩
      · exact ⟨x,hx,.inr ⟨rfl,h⟩⟩)
    have mem (i y) (v : graphValue E f i y) : E y A := by
      have hi := (hf.1.1 i).mpr ⟨_,v⟩
      obtain ⟨z,w,p⟩ := sel i hi
      exact (hf.1.2 _ hi).unique w v ▸ p.1
    apply rangeInside H T (cl a len f hf fun i y v => sub y (mem i y v))
    intro y
    constructor
    · intro hy
      obtain ⟨i,hi,v⟩ := onto y hy
      obtain ⟨z,w,_,r|⟨_,no⟩⟩ := sel i hi
      · exact ⟨i,unique i z y r v ▸ w⟩
      · exact (no ⟨y,hy,v⟩).elim
    · rintro ⟨i,v⟩
      exact mem i y v
  · have none (x) (hx : E x A) : False := ex ⟨x,hx⟩
    exact ords A ⟨fun x hx => (none x hx).elim,ordinalsWellOrdered H fun x hx => (none x hx).elim⟩

theorem realInside (Z : SetTheory.models E Core.ZFC) (T : SetTheory.transitiveModel E S Core.ZFC)
    (cl : InternalStages.Closed E S) (ords : ∀ x, isOrdSet E x → x ∈ S)
    {o b : M} (ho : Omega.leastInductive E o) (hb : setIncl E b o) : b ∈ S := by
  have len := omegaLength Z ho
  exact smallInside Z T cl ords len (fun x hx => ords x (ordMember len.1 (hb x hx)))
    Eq (eqD E) (fun x hx => ⟨x,hb x hx,rfl⟩) (fun _ _ _ h k => h.symm.trans k)

theorem rowInside (Z : SetTheory.models E Core.ZFC) (T : SetTheory.transitiveModel E S Core.ZFC)
    (cl : InternalStages.Closed E S) (ords : ∀ x, isOrdSet E x → x ∈ S)
    {o d f θ : M} (ho : Omega.leastInductive E o) (reals : ∀ b, E b d → setIncl E b o)
    (ord : isOrdSet E θ) (hf : Into E f d θ) : f ∈ S := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨B,hB⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) o
  obtain ⟨k,⟨hk,_⟩,_⟩ := cardinalExists E H (Z _ (.inl rfl)) B
  have len : Length E k := ⟨hk.1,o,B,k,ho,hB,hk,.inl rfl⟩
  obtain ⟨j,hj,rj,inj⟩ := hk.2.1
  let R := fun i p => E p f ∧ ∃ b a, graphValue E j b i ∧ kuratowski E b a p
  have dr : Def₂ E R := by
    intro α i p
    unfold R
    repeat' first | apply memC | apply graphC | apply pairD | apply D.and | apply D.ex
  refine smallInside Z T cl ords len ?_ R dr ?_ ?_
  · intro p hp
    obtain ⟨b,hb,a,pair⟩ := hf.1.2 _ hp
    exact pairInside H T (realInside Z T cl ords ho (reals b hb))
      (ords a (ordMember ord (hf.2 b a ⟨p,hp,pair⟩))) pair
  · intro p hp
    obtain ⟨b,hb,a,pair⟩ := hf.1.2 _ hp
    obtain ⟨i,v⟩ := (hj.1.2 _ ((hB b).mpr (reals b hb))).exists
    exact ⟨i,(rj i).mpr ⟨_,v⟩,hp,b,a,v,pair⟩
  · rintro i p q ⟨hp,b,a,v,pair⟩ ⟨hq,c,z,w,kp⟩
    obtain rfl := inj _ _ _ v w
    have vb : graphValue E f b a := ⟨_,hp,pair⟩
    have hb := (hf.1.1.1 b).mpr ⟨_,vb⟩
    exact (pairEquality E H _ _ _ _ _ _ pair kp).mpr
      ⟨rfl,(hf.1.1.2 _ hb).unique vb ⟨_,hq,kp⟩⟩
end Closure

section Movement
open FirstOrder.Language
open private memReal eqReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private def indF {ι : Type} (a : ι) : Form ι :=
  Core.bex a (Core.empty none) ⊓ Core.ball a (Core.bex (some a) (Core.successor (some none) none))

private def leastF {ι : Type} (a : ι) : Form ι :=
  indF a ⊓ Core.univ ((indF none).imp (Core.subset (some a) none))

private theorem leastReal (r : M → M → Prop) (v : Fin 1 → M) :
    Core.satisfies r (leastF 0) v ↔ Omega.leastInductive r (v 0) := by
  let _ := Core.interpret r
  simp only [Core.satisfies, leastF, indF, Core.bex, Core.ball, Core.empty, Core.successor,
    Core.subset, univClause, existClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_iff, Formula.realize_sup, memReal, eqReal,
    Option.elim, Omega.leastInductive, Omega.incl, Omega.inductiveSet, Omega.voidSet, Omega.nextSet]

private theorem succReal (r : M → M → Prop) (v : Fin 2 → M) :
    Core.satisfies r (Core.successor 0 1) v ↔ Next r (v 0) (v 1) := by
  let _ := Core.interpret r
  simp only [Core.satisfies, Core.successor, univClause, Formula.realize_iff,
    Formula.realize_sup, memReal, eqReal, Option.elim, Next]

private theorem emptyReal (r : M → M → Prop) (v : Fin 1 → M) :
    Core.satisfies r (Core.empty 0) v ↔ Zero r (v 0) := by
  let _ := Core.interpret r
  simp only [Core.satisfies, Core.empty, univClause, Formula.realize_not, memReal, Option.elim, InternalIteration.Zero]

private theorem subReal (r : M → M → Prop) (v : Fin 2 → M) :
    Core.satisfies r (Core.subset 0 1) v ↔ setIncl r (v 0) (v 1) := by
  let _ := Core.interpret r
  simp only [Core.satisfies, Core.subset, Core.ball, univClause, Formula.realize_imp,
    memReal, Option.elim, setIncl]

private def rel (E : M → M → Prop) (S : Set M) (x y : S) := E x.val y.val

private theorem omegaSub {S : Set M} (tr : Core.transitiveClass E S) (o : S)
    (ho : Omega.leastInductive E o.val) : Omega.leastInductive (rel E S) o := by
  obtain ⟨z,hz,k⟩ := ho.1.1
  refine ⟨⟨⟨⟨z,tr _ _ hz o.property⟩,hz,fun a => k a.val⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,v⟩ := ho.1.2 x.val hx
    exact ⟨⟨y,tr _ _ hy o.property⟩,hy,fun a =>
      (v a.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · intro A h
    have ha : Omega.inductiveSet E A.val := by
      obtain ⟨w,hw,e⟩ := h.1
      refine ⟨⟨w.val,hw,fun a h => e ⟨a,tr _ _ h w.property⟩ h⟩,?_⟩
      intro x hx
      let i : S := ⟨x,tr _ _ hx A.property⟩
      obtain ⟨j,hj,n⟩ := h.2 i hx
      refine ⟨j.val,hj,fun a => ⟨fun h => ?_,?_⟩⟩
      · exact ((n ⟨a,tr _ _ h j.property⟩).mp h).imp id (congrArg Subtype.val)
      · rintro (h|rfl)
        · exact (n ⟨a,tr _ _ h i.property⟩).mpr (.inl h)
        · exact (n i).mpr (.inr rfl)
    exact fun a h => ho.2 A.val ha a.val h

theorem nodeOf {o t : M} (H : modelsZF E) (nice : OmegaTree E o t)
    (i : M) (hi : E i o) : Node E o t i := by
  refine ⟨hi,?_⟩
  rcases ((omegaOrder E H o nice.1).2 i hi).2.2.1 with h|⟨j,hj,s⟩
  · exact .inl h
  obtain ⟨a,v⟩ := (nice.2.1.1.2 _ hj).exists
  exact .inr ⟨j,a,s,v⟩

open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

theorem rootAncestor {o t z n : M} (H : modelsZF E) (nice : OmegaTree E o t)
    (hz : Zero E z) (hn : E n o) : Ancestor E o t z n := by
  have zo := closeZero H nice.1.1 hz
  have ord := omegaOrder E H o nice.1
  have le (i) (hi : E i o) : Le E z i := by
    rcases (ord.2 i hi).2.2.2.1 z zo with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (hz _ h).elim
  refine ⟨nodeOf H nice _ zo,nodeOf H nice _ hn,le n hn,?_⟩
  intro A ha closed
  let P := fun i => E i A ∧ Le E i n
  have dp : D E (fun v : Unit → M => P (v ())) :=
    (memC E () A).and ((dLe E true false).sub (fun i => if i then .inl () else .inr n))
  obtain ⟨i,hi,⟨ia,li⟩,mn⟩ := minimal H o P dp ⟨n,hn,ha,.inr rfl⟩
  rcases (ord.2 i hi).2.2.1 with h|⟨j,hj,s⟩
  · exact (extSet H (a := i) (b := z) fun x => iff_of_false (h x) (hz x)) ▸ ia
  have parent : ∃ b, Parent E t j b ∧ Le E b j := by
    rcases nice.2.2 j hj with pad|⟨b,k,r,g,v,l,_⟩
    · exact ⟨j,.inl ⟨pad,rfl⟩,.inr rfl⟩
    · exact ⟨b,.inr ⟨k,r,g,v⟩,l⟩
  obtain ⟨b,p,l⟩ := parent
  have bi := (s b).mpr l
  have bn : E b n := by
    rcases li with h|rfl
    · exact (ord.2 n hn).1 i h b bi
    · exact bi
  exact (mn b bi (ord.1 i hi b bi) ⟨closed b i ia li ⟨j,s,p⟩,.inl bn⟩).elim

private theorem subLift {S : Set M} (tr : Core.transitiveClass E S) {a b : S}
    (h : setIncl (rel E S) a b) : setIncl E a.val b.val :=
  fun x hx => h ⟨x,tr _ _ hx a.property⟩ hx

private theorem subDown {S : Set M} {a b : S} (h : setIncl E a.val b.val) :
    setIncl (rel E S) a b := fun x hx => h x.val hx

private theorem familyReal (r : M → M → Prop) (v : Fin 2 → M) :
    Core.satisfies r (Core.ball 0 (Core.subset none (some 1))) v ↔
    ∀ x, r x (v 0) → setIncl r x (v 1) := by
  let _ := Core.interpret r
  simp only [Core.satisfies, Core.subset, Core.ball, univClause, Formula.realize_imp,
    memReal, Option.elim, setIncl]

section Embedding
variable {S T : Set M} [Nonempty S] [Nonempty T] {j : S → T}
  (el : SetTheory.elementary (rel E S) (rel E T) j)
include el

private theorem memJ (x y : S) : E x.val y.val ↔ E (j x).val (j y).val :=
  el (Core.mem (0 : Fin 2) 1) ![x,y]

private theorem subJ (tr : Core.transitiveClass E T) (x y : S) (h : setIncl E x.val y.val) :
    setIncl E (j x).val (j y).val := by
  have w := (el (Core.subset (0 : Fin 2) 1) ![x,y]).mp
    ((subReal (rel E S) ![x,y]).mpr (subDown (a := x) (b := y) h))
  exact subLift tr ((subReal _ _).mp w)

private theorem familyJ (tr : Core.transitiveClass E T) (x y : S)
    (h : ∀ a, E a x.val → setIncl E a y.val) :
    ∀ a, E a (j x).val → setIncl E a (j y).val := by
  have w := (el (Core.ball (0 : Fin 2) (Core.subset none (some 1))) ![x,y]).mp
    ((familyReal (rel E S) ![x,y]).mpr fun a ha => subDown (a := a) (b := y) (h _ ha))
  exact fun a ha => subLift tr (a := ⟨a,tr _ _ ha (j x).property⟩) (b := j y)
    ((familyReal _ _).mp w _ ha)

private theorem omegaJ (H : modelsZF E) (s : Core.transitiveClass E S)
    (tr : Core.transitiveClass E T) (x : S) (ho : Omega.leastInductive E x.val)
    (ht : x.val ∈ T) : (j x).val = x.val := by
  have w := (el (leastF (0 : Fin 1)) ![x]).mp ((leastReal _ _).mpr (omegaSub s x ho))
  have hj : Omega.leastInductive (rel E T) (j x) := (leastReal _ _).mp w
  have h := omegaSub tr ⟨x.val,ht⟩ ho
  exact extSet H fun a => ⟨subLift tr (hj.2 _ h.1) a,subLift tr (h.2 _ hj.1) a⟩
end Embedding

variable {o t : M} (Z : SetTheory.models E Core.ZFC) (nice : OmegaTree E o t)
  (st : InternalStages.Result E o t o)
include Z nice st

theorem fixNat (n : M) (hn : E n o) : Fixed E o t n := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have ord := (omegaLength Z nice.1).1
  refine ⟨fun i hi => st.ordinals i (nodeOf H nice i hi) n (ordMember ord hn),?_⟩
  intro i k anc
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t k
  let : Nonempty S := ⟨⟨_,s.choose_spec⟩⟩
  let : Nonempty T := ⟨⟨_,w.choose_spec⟩⟩
  have tr := (st.models _ anc.2.1).2.1
  have src := (st.models _ anc.1).2.1
  let P := fun a => Map E o t i k a a
  have dp : D E (fun v : Unit → M => P (v ())) :=
    (dMap E (0 : Fin 6) 1 2 3 4 5).sub ![.inr o,.inr t,.inr i,.inr k,.inl (),.inl ()]
  obtain ⟨l,p,v,hp⟩ := one (P := P) dp
  have fix (a : S) (h : (j a).val = a.val) : P a.val :=
    by have u := (m a (j a)).mpr rfl; rw [h] at u; exact u
  refine indBy H nice.1 P p v hp ?_ ?_ n hn
  · intro z hz
    let a : S := ⟨z,st.ordinals _ anc.1 _ (ordMember ord (closeZero H nice.1.1 hz))⟩
    have e := (el (Core.empty (0 : Fin 1)) ![a]).mp
      ((emptyReal _ _).mpr fun x => hz x.val)
    apply fix a
    apply extSet H
    intro y
    exact iff_of_false (fun h => (emptyReal _ _).mp e ⟨y,tr _ _ h (j a).property⟩ h) (hz y)
  · intro x y hx next ih
    let a : S := ⟨x,st.ordinals _ anc.1 _ (ordMember ord hx)⟩
    have hy : E y o := by
      obtain ⟨z,hz,h⟩ := nice.1.1.2 _ hx
      exact (extSet H (a := z) (b := y) fun i => (h i).trans (next i).symm) ▸ hz
    let b : S := ⟨y,st.ordinals _ anc.1 _ (ordMember ord hy)⟩
    have ex : (j a).val = x := congrArg Subtype.val
      ((m a ⟨x,st.ordinals _ anc.2.1 _ (ordMember ord hx)⟩).mp ih)
    have e := (el (Core.successor (0 : Fin 2) 1) ![a,b]).mp
      ((succReal _ _).mpr fun q => (next q.val).trans (or_congr Iff.rfl ⟨fun e => Subtype.ext e,congrArg Subtype.val⟩))
    have h : Next (rel E T) (j a) (j b) := (succReal _ _).mp e
    apply fix b
    apply extSet H
    intro q
    rw [next,← ex]
    constructor
    · intro hq
      exact ((h ⟨q,tr _ _ hq (j b).property⟩).mp hq).imp id (congrArg Subtype.val)
    · rintro (hq|rfl)
      · exact (h ⟨q,tr _ _ hq (j a).property⟩).mpr (.inl hq)
      · exact (h (j a)).mpr (.inr rfl)

theorem fixOmega : Fixed E o t o := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have dom (i) (hi : E i o) := st.ordinals i (nodeOf H nice i hi) o (omegaLength Z nice.1).1
  refine ⟨dom,?_⟩
  intro i k anc
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let srcSet : Set M := Domain E o t i
  let : Nonempty srcSet := ⟨⟨_,s.choose_spec⟩⟩
  let dstSet : Set M := Domain E o t k
  let : Nonempty dstSet := ⟨⟨_,w.choose_spec⟩⟩
  apply (m ⟨o,dom i anc.1.1⟩ ⟨o,dom k anc.2.1.1⟩).mpr
  exact Subtype.ext (omegaJ (j := j) el H (st.models _ anc.1).2.1
    (st.models _ anc.2.1).2.1 _ nice.1 (dom k anc.2.1.1))

private theorem fixFromRoot (a : M)
    (step : ∀ i k, Ancestor E o t i k → Domain E o t i a → Map E o t i k a a) :
    Fixed E o t a := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have all (k) (hk : E k o) : Domain E o t k a := by
    obtain ⟨z,_,hz⟩ := nice.1.1.1
    obtain ⟨_,_,_,_,_,_,v,inside,_⟩ :=
      step z k (rootAncestor H nice hz hk) (st.root z hz a)
    exact inside k a v
  exact ⟨all,fun i k anc => step i k anc (all i anc.1.1)⟩

theorem fixPart {A X : M} (fa : Fixed E o t A) (sub : setIncl E X A)
    (each : ∀ x, E x A → Fixed E o t x) : Fixed E o t X := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  apply fixFromRoot Z nice st X
  intro i k anc hx
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let srcSet : Set M := Domain E o t i
  let : Nonempty srcSet := ⟨⟨_,s.choose_spec⟩⟩
  let dstSet : Set M := Domain E o t k
  let : Nonempty dstSet := ⟨⟨_,w.choose_spec⟩⟩
  let x := (⟨X,hx⟩ : {x // Domain E o t i x})
  let a := (⟨A,fa.1 _ anc.1.1⟩ : {x // Domain E o t i x})
  have e : (j a).val = A := congrArg Subtype.val
    ((m a ⟨A,fa.1 _ anc.2.1.1⟩).mp (fa.2 i k anc))
  have inc := subJ (j := j) el (st.models _ anc.2.1).2.1 x a sub
  rw [e] at inc
  have eq : (j x).val = X := by
    apply extSet H
    intro b
    by_cases hb : E b A
    · have f := each b hb
      let y := (⟨b,f.1 _ anc.1.1⟩ : {x // Domain E o t i x})
      have ey : (j y).val = b := congrArg Subtype.val
        ((m y ⟨b,f.1 _ anc.2.1.1⟩).mp (f.2 _ _ anc))
      have r := memJ (j := j) el y x
      rw [ey] at r
      exact r.symm
    · exact iff_of_false (fun h => hb (inc b h)) (fun h => hb (sub b h))
  have u := (m x (j x)).mpr rfl
  rw [eq] at u
  exact u

theorem fixPower {A P : M} (fa : Fixed E o t A) (hp : ∀ x, E x P ↔ setIncl E x A)
    (each : ∀ x, E x A → Fixed E o t x) : Fixed E o t P := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  apply fixFromRoot Z nice st P
  intro i k anc hx
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let srcSet : Set M := Domain E o t i
  let : Nonempty srcSet := ⟨⟨_,s.choose_spec⟩⟩
  let dstSet : Set M := Domain E o t k
  let : Nonempty dstSet := ⟨⟨_,w.choose_spec⟩⟩
  let x := (⟨P,hx⟩ : {x // Domain E o t i x})
  let a := (⟨A,fa.1 _ anc.1.1⟩ : {x // Domain E o t i x})
  have e : (j a).val = A := congrArg Subtype.val
    ((m a ⟨A,fa.1 _ anc.2.1.1⟩).mp (fa.2 i k anc))
  have inc := familyJ (j := j) el (st.models _ anc.2.1).2.1 x a (fun b => (hp b).mp)
  rw [e] at inc
  have eq : (j x).val = P := by
    apply extSet H
    intro b
    refine ⟨fun h => (hp b).mpr (inc b h),fun hb => ?_⟩
    have f := fixPart Z nice st fa ((hp b).mp hb) each
    let y := (⟨b,f.1 _ anc.1.1⟩ : {x // Domain E o t i x})
    have ey : (j y).val = b := congrArg Subtype.val
      ((m y ⟨b,f.1 _ anc.2.1.1⟩).mp (f.2 _ _ anc))
    exact ey ▸ (memJ (j := j) el y x).mp hb
  have u := (m x (j x)).mpr rfl
  rw [eq] at u
  exact u

theorem fixReals {B : M} (h : ∀ b, E b B → setIncl E b o) : Fixed E o t B := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨P,hp⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) o
  have fo := fixOmega Z nice st
  have fn := fixNat Z nice st
  exact fixPart Z nice st (fixPower Z nice st fo hp fn)
    (fun b hb => (hp b).mpr (h b hb)) (fun b hb => fixPart Z nice st fo ((hp b).mp hb) fn)

theorem fixRelation {R : M} (h : ∀ p, E p R → ∃ i j, E i o ∧ E j o ∧ kuratowski E i j p) :
    Fixed E o t R := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨P,hp⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) o
  obtain ⟨Q,hq⟩ := (powerSetSemantics E).mp (H _ ((memZF _).mpr (by simp))) P
  have fo := fixOmega Z nice st
  have fn := fixNat Z nice st
  have fp := fixPower Z nice st fo hp fn
  have all (x) (hx : E x P) := fixPart Z nice st fo ((hp x).mp hx) fn
  refine fixPart Z nice st (fixPower Z nice st fp hq all) ?_
    (fun b hb => fixPart Z nice st fp ((hq b).mp hb) all)
  intro p hpr
  obtain ⟨i,j,hi,hj,a,ha,b,hb,k⟩ := h p hpr
  apply (hq p).mpr
  intro x hx
  apply (hp x).mpr
  intro y hy
  rcases (k x).mp hx with rfl|rfl
  · rcases (ha y).mp hy with rfl|rfl <;> exact hi
  · rcases (hb y).mp hy with rfl|rfl
    · exact hi
    · exact hj

omit Z nice st in
private theorem ordJ {S T : Set M} [Nonempty S] [Nonempty T] {j : S → T}
    (H : modelsZF E) (el : SetTheory.elementary (rel E S) (rel E T) j)
    (tr : Core.transitiveClass E T) (x : S) (h : isOrdSet E x.val) :
    isOrdSet E (j x).val := by
  have e := (el (Core.boundedOrdinal (0 : Fin 1)) ![x]).mp
    ((ordinalRealize _ _ _).2.2.mpr ⟨fun a ha b hb => h.1 _ ha _ hb,
      fun a ha b hb c hc => (ordMember h ha).1 _ hb _ hc⟩)
  have w : Core.transSet (rel E T) (j x) ∧
      ∀ a, rel E T a (j x) → Core.transSet (rel E T) a := (ordinalRealize _ _ _).2.2.mp e
  have lift (a : T) (m : Core.transSet (rel E T) a) : Core.transSet E a.val :=
    fun b hb => subLift tr (a := ⟨b,tr _ _ hb a.property⟩) (b := a) (m _ hb)
  exact ordOfTransitiveMembers H (lift _ w.1)
    fun a ha => lift ⟨a,tr _ _ ha (j x).property⟩ (w.2 _ ha)

omit nice in
theorem moveOrd {i k a : M} (anc : Ancestor E o t i k) (ha : isOrdSet E a) :
    ∃ y, Map E o t i k a y ∧ isOrdSet E y ∧ Le E a y := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let srcSet : Set M := Domain E o t i
  let : Nonempty srcSet := ⟨⟨_,s.choose_spec⟩⟩
  let dstSet : Set M := Domain E o t k
  let : Nonempty dstSet := ⟨⟨_,w.choose_spec⟩⟩
  let x := (⟨a,st.ordinals _ anc.1 _ ha⟩ : {x // Domain E o t i x})
  have hy := ordJ (j := j) H el (st.models _ anc.2.1).2.1 x ha
  refine ⟨_,(m x (j x)).mpr rfl,hy,?_⟩
  rcases (ordinalComparison _ H _ _ ha hy).1 with h|h|h
  · exact .inl h
  · exact .inr h
  let P := fun b => ∃ c, Map E o t i k b c ∧ E c b
  have dp : D E (fun v : Unit → M => P (v ())) :=
    D.ex (((dMap E (0 : Fin 6) 1 2 3 4 5).sub
      ![.inr o,.inr t,.inr i,.inr k,.inl (some ()),.inl none]).and (D.mem E none (some ())))
  obtain ⟨d,hd,succ⟩ := HierarchyProof.successorOrd H ha
  obtain ⟨b,hb,⟨c,v,cb⟩,mn⟩ := minimal H d P dp
    ⟨a,(succ a).mpr (.inr rfl),_,(m x (j x)).mpr rfl,h⟩
  have hc := hd.1 b hb c cb
  let u := (⟨b,st.ordinals _ anc.1 _ (ordMember hd hb)⟩ : {x // Domain E o t i x})
  let l := (⟨c,st.ordinals _ anc.1 _ (ordMember hd hc)⟩ : {x // Domain E o t i x})
  have eq : (j u).val = c := congrArg Subtype.val
    ((m u ⟨_,st.ordinals _ anc.2.1 _ (ordMember hd hc)⟩).mp v)
  have e := (memJ (j := j) el l u).mp cb
  rw [eq] at e
  exact (mn c cb hc ⟨_,(m l (j l)).mpr rfl,e⟩).elim
end Movement

theorem relations (Z : SetTheory.models E Core.ZFC) (o t : M) :
    ∃ P R, (∀ p, E p P ↔ ∃ i j, E i o ∧ E j o ∧ Link E t i j ∧ kuratowski E i j p) ∧
      (∀ p, E p R ↔ ∃ i j, Ancestor E o t i j ∧ kuratowski E i j p) := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨A,hA⟩ := (existsProduct E H o o).exists
  obtain ⟨P,hP⟩ := separate Z A
    (fun p => ∃ i j, E i o ∧ E j o ∧ Link E t i j ∧ kuratowski E i j p) (by
      apply D.ex
      apply D.ex
      apply D.and (memC _ _ _)
      apply D.and (memC _ _ _)
      apply D.and _ (pairD _ _ _ _)
      exact (dLink E (0 : Fin 3) 1 2).sub ![.inr t,.inl (some none),.inl none])
  obtain ⟨R,hR⟩ := separate Z A
    (fun p => ∃ i j, Ancestor E o t i j ∧ kuratowski E i j p) (by
      apply D.ex
      apply D.ex
      apply D.and _ (pairD _ _ _ _)
      exact (dAncestor E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr t,.inl (some none),.inl none])
  refine ⟨P,R,fun p => (hP p).trans (and_iff_right_of_imp ?_),
    fun p => (hR p).trans (and_iff_right_of_imp ?_)⟩
  · rintro ⟨i,j,hi,hj,_,v⟩
    exact (hA p).mpr ⟨i,hi,j,hj,v⟩
  · rintro ⟨i,j,h,v⟩
    exact (hA p).mpr ⟨i,h.1.1,j,h.2.1.1,v⟩

theorem tablesOfFull (Z : SetTheory.models E Core.ZFC) {o t : M} (nice : OmegaTree E o t)
    (st : InternalStages.Result E o t o) (ex : ∀ b, Cofinal E o t b → ∃ g, Full E o t b g) :
    ∃ P R B D θ F, Tables E o t P R B D θ F := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨P,R,hP,hR⟩ := relations Z o t
  obtain ⟨B,hB⟩ := branchSet Z o t
  obtain ⟨D,hd,through⟩ := domainFamily Z o B
  obtain ⟨G,hg,full⟩ := chooseFull Z o t B fun b hb => ex b ((hB b).mp hb)
  obtain ⟨θ,ord,bound⟩ := boundFull H full
  obtain ⟨F,hF,rows⟩ := transpose Z hg full hd through
  have reals (b) (hb : E b B) := ((hB b).mp hb).1
  refine ⟨P,R,B,D,θ,F,hP,hR,hB,hd,through,ord,hF,?_,?_,?_,?_,
    fixReals Z nice st reals,fun b hb =>
      fixPart Z nice st (fixOmega Z nice st) (reals b hb) (fixNat Z nice st),
    fun n d v => fixReals Z nice st (fun b hb => reals b (((through n d v b).mp hb).1)),?_⟩
  · intro n d f vd vf
    obtain ⟨e,w,g,v⟩ := rows n f vf
    have hn := (hd.1.1 _).mpr ⟨_,vd⟩
    obtain rfl := (hd.1.2 n hn).unique vd w
    have into : Into E f d θ := by
      refine ⟨g,fun b a va => ?_⟩
      obtain ⟨q,vq,u⟩ := v b a va
      exact bound b q n a vq u
    have node := nodeOf H nice n hn
    refine ⟨into,rowInside Z (st.models n node) (st.closed n node) (st.ordinals n node)
      nice.1 (fun b hb => reals b (((through n d vd b).mp hb).1)) ord into,?_⟩
    intro empty p hp
    obtain ⟨b,hb,_⟩ := g.2 _ hp
    exact empty b hb
  · intro m n f g b a c anc ne vf vg hb _ va vc
    obtain ⟨_,_,_,u⟩ := rows m f vf
    obtain ⟨_,_,_,v⟩ := rows n g vg
    obtain ⟨x,hx,xa⟩ := u b a va
    obtain ⟨y,hy,yc⟩ := v b c vc
    obtain rfl := (hg.1.2 b hb).unique hx hy
    exact (full b x hx).2.2 m n a c anc ne xa yc
  · apply fixRelation Z nice st
    intro p hp
    obtain ⟨i,j,hi,hj,_,v⟩ := (hP p).mp hp
    exact ⟨i,j,hi,hj,v⟩
  · apply fixRelation Z nice st
    intro p hp
    obtain ⟨i,j,h,v⟩ := (hR p).mp hp
    exact ⟨i,j,h.1.1,h.2.1.1,v⟩
  · intro z n hz hn
    obtain ⟨y,v,_,le⟩ := moveOrd Z st (rootAncestor H nice hz hn) ord
    exact ⟨y,v,le⟩

section Padding
open FirstOrder.Language Core.ClassRec InternalBranchCodes
open JointFoundations.FND02.Iteration (app appReal val)

def scaleF (A B : Rel 1) : Form (Fin 4) :=
  Core.exist (app B (some 0) (some 1) none ⊓ app A none (some 2) (some 3))

theorem scaleReal (r : M → M → Prop) (A B : Rel 1) (s : Fin 4 → M) :
    Core.satisfies r (scaleF A B) s ↔
      ∃ m, val r B (s 0) (s 1) m ∧ val r A m (s 2) (s 3) := by
  let _ := Core.interpret r
  simp only [Core.satisfies,scaleF,existClause,Formula.realize_inf,appReal,Option.elim]

def InStage4 (E : M → M → Prop) (o t : M) (p : Form (Fin 4)) (n a r x : M) :=
  ∃ s : Fin 4 → {y // Domain E o t n y}, Subtype.val ∘ s = ![o,a,r,x] ∧
    Core.inside E (Domain E o t n) p s

theorem stage4_iff (E : M → M → Prop) (o t : M) (p : Form (Fin 4)) (n : M)
    (w a r x : {y // Domain E o t n y}) (hw : w.val = o) :
    InStage4 E o t p n a.val r.val x.val ↔
      Core.inside E (Domain E o t n) p ![w,a,r,x] := by
  have e : Subtype.val ∘ ![w,a,r,x] = ![o,a.val,r.val,x.val] := by
    funext i
    fin_cases i
    · exact hw
    all_goals rfl
  refine ⟨?_,fun h => ⟨_,e,h⟩⟩
  rintro ⟨s,h,d⟩
  have eq : s = ![w,a,r,x] := funext fun i => Subtype.ext (congrFun (h.trans e.symm) i)
  exact eq ▸ d

theorem dStage4 (E : M → M → Prop) (o t : M) (p : Form (Fin 4)) (n a r x : α) :
    D E (fun s => InStage4 E o t p (s n) (s a) (s r) (s x)) := by
  have dom : Def₂ E (Domain E o t) := fun i j =>
    (dDomain E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr t,.inl i,.inl j]
  obtain ⟨k,q,v,hq⟩ := D.binary (R := Domain E o t) (dom true false)
  let β := Fin 4 ⊕ Option (Fin k)
  let f : Option (Option (Fin k)) → Option β := Option.map Sum.inr
  let g : β → α ⊕ M := Sum.elim ![.inr o,.inl a,.inl r,.inl x]
    (fun i => i.elim (.inl n) (Sum.inr ∘ v))
  let b := Formula.relabel f q
  let u (s : α → M) := Sum.elim s id ∘ g
  let V (s : α → M) := ![o,s a,s r,s x]
  have d : D E (fun s => Core.truth E (Core.translate b Sum.inl p) (u s)) :=
    ⟨β,inferInstance,_,g,fun _ => Iff.rfl⟩
  have guard (s : α → M) (y) :
      Core.truth E b (fun i => i.elim y (u s)) ↔ Domain E o t (s n) y := by
    let _ := Core.interpret E
    unfold Core.truth b
    rw [Formula.realize_relabel,← hq]
    apply iff_of_eq
    unfold instanceRel Core.satisfies
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl
  have slots (s : α → M) (i : Fin 4) : u s (.inl i) = V s i := by fin_cases i <;> rfl
  have all : D E (fun s => ∀ i, Domain E o t (s n) (V s i)) := by
    have z := (dDomain E (0 : Fin 4) 1 2 3).sub (β := α) ![.inr o,.inr t,.inl n,.inr o]
    refine (z.and ((dom n a).and ((dom n r).and (dom n x)))).cong ?_
    intro s
    exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2,
      fun h => ⟨h 0,h 1,h 2,h 3⟩⟩
  refine (all.and d).cong ?_
  intro s
  constructor
  · rintro ⟨h,e⟩
    let l : Fin 4 → {y // Domain E o t (s n) y} := fun i => ⟨_,h i⟩
    exact ⟨l,rfl,(interpretation E _ b Sum.inl p l (u s) (slots s) (guard s)).mpr e⟩
  · rintro ⟨l,h,e⟩
    have w (i) : V s i = (l i).val := (congrFun h i).symm
    exact ⟨fun i => (w i).symm ▸ (l i).property,
      (interpretation E _ b Sum.inl p l (u s) (fun i => (slots s i).trans (w i)) (guard s)).mp e⟩

private theorem ordIn {S : Set M} [Nonempty S] (H : modelsZF (rel E S)) (a : S)
    (h : isOrdSet E a.val) : isOrdSet (rel E S) a :=
  ordOfTransitiveMembers H (fun _ hx _ hy => h.1 _ hx _ hy)
    fun _ hx _ hy _ hz => (ordMember h hx).1 _ hy _ hz

private theorem ordOut {S : Set M} (H : modelsZF E) (tr : Core.transitiveClass E S)
    (a : S) (h : isOrdSet (rel E S) a) : isOrdSet E a.val := by
  have lift (b : S) (m : Core.transSet (rel E S) b) : Core.transSet E b.val :=
    fun c hc => subLift tr (a := ⟨c,tr _ _ hc b.property⟩) (b := b) (m _ hc)
  exact ordOfTransitiveMembers H (lift a h.1)
    fun c hc => lift ⟨c,tr _ _ hc a.property⟩ (ordMember h (show rel E S ⟨c,tr _ _ hc a.property⟩ a from hc)).1

def Lex (E : M → M → Prop) (a r b s : M) := E a b ∨ (a = b ∧ E r s)

private theorem arithmeticScale {A B C : Rel 1} {add mul pow : M → M → M}
    (H : modelsZF E) (L : Arithmetic.laws E A B C add mul pow) {o : M}
    (ho : isOrdSet E o) :
    (∀ a r, isOrdSet E a → E r o → ∃ x, isOrdSet E x ∧
      Core.satisfies E (scaleF A B) ![o,a,r,x]) ∧
    ∀ a r x b s y, isOrdSet E a → E r o → isOrdSet E b → E s o →
      Core.satisfies E (scaleF A B) ![o,a,r,x] →
      Core.satisfies E (scaleF A B) ![o,b,s,y] → Lex E a r b s → E x y := by
  have eq (a r x) (ha : isOrdSet E a) (hr : E r o) :
      Core.satisfies E (scaleF A B) ![o,a,r,x] ↔ x = add (mul o a) r := by
    obtain ⟨hm,vm⟩ := (L.1 o ho).2.1 a ha
    obtain ⟨_,va⟩ := (L.1 _ hm).1 r (ordMember ho hr)
    rw [scaleReal]
    exact ⟨by
      rintro ⟨m,h,g⟩
      have e : m = mul o a := (vm _).mp h
      subst m
      exact (va _).mp g,fun e => ⟨_,(vm _).mpr rfl,(va _).mpr e⟩⟩
  constructor
  · intro a r ha hr
    exact ⟨_,((L.1 _ (((L.1 o ho).2.1 a ha).1)).1 r (ordMember ho hr)).1,(eq a r _ ha hr).mpr rfl⟩
  · intro a r x b s y ha hr hb hs hx hy lt
    rw [(eq a r x ha hr).mp hx,(eq b s y hb hs).mp hy]
    obtain ⟨c,hc,v⟩ := HierarchyProof.successorOrd H hb
    have ac : E a c := (v a).mpr (lt.imp_right And.left)
    exact (((L.1 o ho).2.2.2.2.2.2.1 c hc).2.1.2 a ac r hr b
      ((v b).mpr (.inr rfl)) s hs).mpr lt

structure Scaling (E : M → M → Prop) (o t : M) (p : Form (Fin 4)) : Prop where
  total : ∀ n a r, E n o → isOrdSet E a → E r o →
    ∃ x, isOrdSet E x ∧ InStage4 E o t p n a r x
  strict : ∀ n a r x b s y, E n o → isOrdSet E a → E r o → isOrdSet E b → E s o →
    InStage4 E o t p n a r x → InStage4 E o t p n b s y → Lex E a r b s → E x y

theorem scaling (Z : SetTheory.models E Core.ZFC) {o t : M} (nice : OmegaTree E o t)
    (st : InternalStages.Result E o t o) : ∃ p, Scaling E o t p := by
  obtain ⟨A,B,C,laws⟩ := ordinalOperations.{u}
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have ord := (omegaLength Z nice.1).1
  refine ⟨scaleF A B,?_,?_⟩
  · intro n a r hn ha hr
    let S : Set M := Domain E o t n
    have node := nodeOf H nice n hn
    have T := st.models _ node
    let : Nonempty S := ⟨⟨_,T.1.choose_spec⟩⟩
    have h : modelsZF (rel E S) := fun φ e => T.2.2 φ (.inr e)
    obtain ⟨add,mul,pow,l⟩ := laws _ h
    let w : S := ⟨o,st.ordinals _ node _ ord⟩
    let a' : S := ⟨a,st.ordinals _ node _ ha⟩
    let r' : S := ⟨r,st.ordinals _ node _ (ordMember ord hr)⟩
    obtain ⟨x,hx,v⟩ := (arithmeticScale h l (ordIn h w ord)).1 a' r' (ordIn h a' ha) hr
    exact ⟨x.val,ordOut H T.2.1 x hx,(stage4_iff E o t _ n w a' r' x rfl).mpr v⟩
  · intro n a r x b s y hn ha hr hb hs hx hy lt
    let S : Set M := Domain E o t n
    have node := nodeOf H nice n hn
    have T := st.models _ node
    let : Nonempty S := ⟨⟨_,T.1.choose_spec⟩⟩
    have h : modelsZF (rel E S) := fun φ e => T.2.2 φ (.inr e)
    obtain ⟨add,mul,pow,l⟩ := laws _ h
    let w : S := ⟨o,st.ordinals _ node _ ord⟩
    let a' : S := ⟨a,st.ordinals _ node _ ha⟩
    let b' : S := ⟨b,st.ordinals _ node _ hb⟩
    let r' : S := ⟨r,st.ordinals _ node _ (ordMember ord hr)⟩
    let s' : S := ⟨s,st.ordinals _ node _ (ordMember ord hs)⟩
    have inside {a r x} (v : InStage4 E o t (scaleF A B) n a r x) : x ∈ S := by
      obtain ⟨u,e,_⟩ := v
      have q : (u 3).val = x := congrFun e 3
      exact q ▸ (u 3).property
    let x' : S := ⟨x,inside hx⟩
    let y' : S := ⟨y,inside hy⟩
    exact (arithmeticScale h l (ordIn h w ord)).2 a' r' x' b' s' y'
      (ordIn h a' ha) hr (ordIn h b' hb) hs
      ((stage4_iff E o t _ n w a' r' x' rfl).mp hx)
      ((stage4_iff E o t _ n w b' s' y' rfl).mp hy)
      (lt.imp id (fun h => ⟨Subtype.ext h.1,h.2⟩))

def Reverse (E : M → M → Prop) (o e f : M) :=
  Into E f e o ∧ ∀ i j x y, E i j → graphValue E f i x → graphValue E f j y → E y x

theorem dReverse (E : M → M → Prop) (o e f : α) :
    D E (fun s => Reverse E (s o) (s e) (s f)) := by
  unfold Reverse Into
  repeat' first | apply onD | apply graphD | apply D.and | apply D.mem | apply D.imp | apply D.all

open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

open private indBy closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
theorem countdown (Z : SetTheory.models E Core.ZFC) {o : M} (ho : Omega.leastInductive E o) :
    ∃ G, graphOn E G o ∧ ∀ e f, graphValue E G e f → Reverse E o e f := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have dr : Def₂ E (Reverse E o) := fun e f =>
    (dReverse E (0 : Fin 3) 1 2).sub ![.inr o,.inl e,.inl f]
  obtain ⟨k,p,v,hp⟩ := one (P := fun e => ∃ f, Reverse E o e f) (D.ex (dr (some ()) none))
  have ex : ∀ e, E e o → ∃ f, Reverse E o e f := by
    refine indBy H ho _ p v hp ?_ ?_
    · intro z hz
      have no (i a) (h : graphValue E z i a) := hz _ h.choose_spec.1
      exact ⟨z,⟨⟨⟨fun i => iff_of_false (hz _) (fun ⟨_,h⟩ => no i _ h),
        fun i hi => (hz i hi).elim⟩,fun i hi => (hz i hi).elim⟩,fun i a h => (no i a h).elim⟩,
        fun i _ x _ _ h => (no i x h).elim⟩
    · rintro e d he next ⟨f,⟨g,into⟩,lt⟩
      let R := fun i a => (i = e ∧ Zero E a) ∨ (E i e ∧ ∃ x, graphValue E f i x ∧ Next E x a)
      have dR : Def₂ E R := by
        intro α i a
        exact orD ((Local.eqC (S := ⟨M,inferInstance,E⟩) E i e).and (dZero E a))
          ((memC E i e).and (D.ex ((graphC E f (some i) none).and (dNext E none (some a)))))
      obtain ⟨u,gu,s⟩ := selectGraph Z d R dR (by
        intro i hi
        rcases (next i).mp hi with l|eq
        · obtain ⟨x,hx⟩ := (g.1.2 i l).exists
          obtain ⟨a,_,v⟩ := ho.1.2 x (into i x hx)
          exact ⟨a,.inr ⟨l,x,hx,v⟩⟩
        · obtain ⟨z,_,hz⟩ := ho.1.1
          exact ⟨z,.inl ⟨eq,hz⟩⟩)
      have rule (i a) (v : graphValue E u i a) : R i a := by
        have hi := (gu.1.1 _).mpr ⟨_,v⟩
        obtain ⟨b,hb,r⟩ := s _ hi
        exact (gu.1.2 _ hi).unique hb v ▸ r
      have nat (i a) (v : graphValue E u i a) : E a o := by
        rcases rule i a v with ⟨_,z⟩|⟨_,x,hx,h⟩
        · exact closeZero H ho.1 z
        obtain ⟨b,hb,k⟩ := ho.1.2 x (into _ _ hx)
        exact (extSet H (a := b) (b := a) fun t => (k t).trans (h t).symm) ▸ hb
      refine ⟨u,⟨gu,nat⟩,?_⟩
      intro i j a b ij va vb
      have ie : E i e := by
        rcases (next j).mp ((gu.1.1 j).mpr ⟨_,vb⟩) with l|rfl
        · exact ((omegaOrder E H o ho).2 e he).1 j l i ij
        · exact ij
      rcases rule i a va with ⟨rfl,_⟩|⟨_,x,hx,kx⟩
      · exact (noSelf H _ ie).elim
      have cmp := ((omegaOrder E H o ho).2 b (nat _ _ vb)).2.2.2.1 x (into _ _ hx)
      apply (kx b).mpr
      rcases cmp with h|h|h
      · rcases rule j b vb with ⟨_,z⟩|⟨_,y,hy,ky⟩
        · exact (z x h).elim
        have yx := lt i j x y ij hx hy
        rcases (ky x).mp h with xy|rfl
        · exact (noSelf H _ ((ordMember (omegaLength Z ho).1 (into _ _ hx)).1 y yx x xy)).elim
        · exact (noSelf H _ yx).elim
      · exact .inr h.symm
      · exact .inl h
  obtain ⟨G,g,s⟩ := selectGraph Z o _ dr ex
  refine ⟨G,g,fun e f v => ?_⟩
  have he := (g.1.1 _).mpr ⟨_,v⟩
  obtain ⟨a,w,h⟩ := s _ he
  exact (g.1.2 _ he).unique w v ▸ h

variable {o t b : M} (Z : SetTheory.models E Core.ZFC) (nice : OmegaTree E o t)
  (st : InternalStages.Result E o t o)
include Z nice st

theorem moveScale {i k a r x y c : M} {p : Form (Fin 4)}
    (anc : Ancestor E o t i k) (hr : E r o) (ha : isOrdSet E a) (hx : isOrdSet E x)
    (ma : Map E o t i k a c) (mx : Map E o t i k x y)
    (h : InStage4 E o t p i a r x) : InStage4 E o t p k c r y := by
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t k
  let v : Fin 4 → S := ![⟨o,(fixOmega Z nice st).1 _ anc.1.1⟩,
    ⟨a,st.ordinals _ anc.1 _ ha⟩,⟨r,(fixNat Z nice st r hr).1 _ anc.1.1⟩,
    ⟨x,st.ordinals _ anc.1 _ hx⟩]
  have eq (z : S) (q) (h : Map E o t i k z.val q) : (j z).val = q := by
    have ⟨_,_,_,_,_,_,v,hdom,_⟩ := id h
    exact congrArg Subtype.val ((m z ⟨q,hdom k q v⟩).mp h)
  refine ⟨j ∘ v,?_,(el p v).mp ((stage4_iff E o t _ i (v 0) (v 1) (v 2) (v 3) rfl).mp h)⟩
  funext l
  fin_cases l
  · exact eq _ _ ((fixOmega Z nice st).2 i k anc)
  · exact eq _ _ ma
  · exact eq _ _ ((fixNat Z nice st r hr).2 i k anc)
  · exact eq _ _ mx

omit nice in
theorem moveLess {i k a b c d : M} (anc : Ancestor E o t i k)
    (ha : isOrdSet E a) (hb : isOrdSet E b) (lt : E a b)
    (ma : Map E o t i k a c) (mb : Map E o t i k b d) : E c d := by
  obtain ⟨s,w,j,m,el⟩ := st.elementary _ _ anc
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t k
  let : Nonempty S := ⟨⟨_,s.choose_spec⟩⟩
  let : Nonempty T := ⟨⟨_,w.choose_spec⟩⟩
  let x : S := ⟨a,st.ordinals _ anc.1 _ ha⟩
  let y : S := ⟨b,st.ordinals _ anc.1 _ hb⟩
  have eq (z : S) (q) (h : Map E o t i k z.val q) : (j z).val = q := by
    have ⟨_,_,_,_,_,_,v,hdom,_⟩ := id h
    exact congrArg Subtype.val ((m z ⟨q,hdom k q v⟩).mp h)
  have u := (memJ (j := j) el x y).mp lt
  rwa [eq x c ma,eq y d mb] at u

omit Z nice st in
theorem branchAnc (H : modelsZF E) (ho : isOrdSet E o) (br : Cofinal E o t b)
    {x y} (hx : E x b) (hy : E y b) (le : Le E x y) : Ancestor E o t x y := by
  rcases br.2.2.2.1 x y hx hy with h|h
  · exact h
  rcases le with l|rfl
  · rcases h.2.2.1 with k|rfl
    · exact (noSelf H _ ((ordMember ho (br.1 _ hy)).1 x l y k)).elim
    · exact (noSelf H _ l).elim
  · exact h

/-- Every previous selected position remains eligible, even after its
countdown has expired. Past expiry its successor supplies a strictly
better candidate. This avoids an induction over all skipped blocks. -/
def Anchor (E : M → M → Prop) (o t f g u v n a e : M) :=
  (e = v ∧ ∃ z, Zero E z ∧ Map E o t z n u a) ∨ ∃ i j m z, Next E i j ∧ graphValue E f i m ∧
    graphValue E f j e ∧ graphValue E g i z ∧ Map E o t m n z a

structure Anchors (E : M → M → Prop) (o t b : M) (R : M → M → M → Prop) : Prop where
  definable : ∀ {α : Type} (n a e : α), D E (fun s => R (s n) (s a) (s e))
  existsAt : ∀ n, E n b → ∃ a e, isOrdSet E a ∧ E e o ∧ R n a e
  improves : ∀ m n a e y, E m b → E n b → Ancestor E o t m n →
    isOrdSet E a → E e o → R m a e → Map E o t m n a y → isOrdSet E y →
    ∃ c l, isOrdSet E c ∧ E l o ∧ R n c l ∧ (E c y ∨ c = y ∧ l = e ∧ E n e)

theorem anchors (br : Cofinal E o t b) (lab : Labels E o t b) :
    ∃ R, Anchors E o t b R := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have ord := (omegaLength Z nice.1).1
  obtain ⟨f,g,⟨hf,into⟩,inc,hg,_,good,dec⟩ := lab
  obtain ⟨zero,hz,empty⟩ := nice.1.1.1
  obtain ⟨v,hv⟩ := (hf.1.2 _ hz).exists
  obtain ⟨z,hzv⟩ := (hg.1.2 _ hz).exists
  have oz := (good _ _ _ hv hzv).2
  obtain ⟨u,ou,succ⟩ := HierarchyProof.successorOrd H oz
  have vo := br.1 _ (into _ _ hv)
  let R := Anchor E o t f g u v
  have nextAt (i e a n) (hi : graphValue E f i e) (ha : graphValue E g i a)
      (h : Ancestor E o t e n) :
      ∃ c l, isOrdSet E c ∧ E l o ∧ R n c l ∧ Map E o t e n a c := by
    obtain ⟨j,hj,s⟩ := nice.1.1.2 i ((hf.1.1 _).mpr ⟨_,hi⟩)
    obtain ⟨l,w⟩ := (hf.1.2 _ hj).exists
    obtain ⟨c,m,oc,_⟩ := moveOrd Z st h (good _ _ _ hi ha).2
    exact ⟨c,l,oc,br.1 _ (into _ _ w),.inr ⟨i,j,e,a,s,hi,w,ha,m⟩,m⟩
  refine ⟨R,?_,?_,?_⟩
  · intro α n a e
    have dm : ∀ {β : Type} (i j x y : β), D E (fun s => Map E o t (s i) (s j) (s x) (s y)) :=
      fun i j x y => (dMap E (0 : Fin 6) 1 2 3 4 5).sub
        ![.inr o,.inr t,.inl i,.inl j,.inl x,.inl y]
    unfold R Anchor
    apply orD
    · apply D.and (Local.eqC (S := ⟨M,inferInstance,E⟩) E e v)
      apply D.ex
      apply D.and (dZero E none)
      exact (dMap E (0 : Fin 6) 1 2 3 4 5).sub
        ![.inr o,.inr t,.inl none,.inl (some n),.inr u,.inl (some a)]
    repeat' first | apply dm | apply graphC | apply dNext | apply D.and | apply D.ex
  · intro n nb
    obtain ⟨a,m,oa,_⟩ := moveOrd Z st (rootAncestor H nice empty (br.1 _ nb)) ou
    exact ⟨a,v,oa,vo,.inl ⟨rfl,zero,empty,m⟩⟩
  · intro m n a e y mb nb mn oa eo r my oy
    have move (x z) (ox : isOrdSet E x) (h : Ancestor E o t z m)
        (v : Map E o t z m x a) : Map E o t z n x y :=
      ((st.evaluated _ mn.2.1).compose z m n (.inr rfl) h mn _ _).mpr ⟨a,v,my⟩
    have uni (i x) (ix : Ancestor E o t i n) (ox : isOrdSet E x) :=
      (st.evaluated _ mn.2.1).total i n (.inr rfl) ix x (st.ordinals _ ix.1 _ ox)
    have after (eb : E e b) (h : ¬ E n e) : Ancestor E o t e n := by
      apply branchAnc H ord br eb nb
      rcases (ordinalComparison E H _ _ (ordMember ord eo) (ordMember ord (br.1 _ nb))).1 with he|he|he
      · exact .inl he
      · exact .inr he
      · exact (h he).elim
    have better (i d x a') (hi : graphValue E f i e) (ha : graphValue E g i a')
        (ox : isOrdSet E x) (de : Ancestor E o t d e) (dn : Map E o t d n x y)
        (h : ¬ E n e) (lower : ∃ w, Map E o t d e x w ∧ E a' w) :
        ∃ c l, isOrdSet E c ∧ E l o ∧ R n c l ∧ E c y := by
      have en := after (into _ _ hi) h
      obtain ⟨c,l,oc,lo,r,mc⟩ := nextAt _ _ _ _ hi ha en
      obtain ⟨w,mw,lt⟩ := lower
      obtain ⟨q,mq,oq,_⟩ := moveOrd Z st de ox
      obtain ⟨w',mw',wy⟩ := ((st.evaluated _ mn.2.1).compose d e n (.inr rfl) de en _ _).mp dn
      have unique := (st.evaluated _ de.2.1).total d e (.inr rfl) de x (st.ordinals _ de.1 _ ox)
      obtain rfl := unique.unique mw mq
      obtain rfl := unique.unique mw mw'
      exact ⟨c,l,oc,lo,r,moveLess Z st en (good _ _ _ hi ha).2 oq lt mc wy⟩
    suffices (∃ c l, isOrdSet E c ∧ E l o ∧ R n c l ∧ E c y) ∨
        (R n y e ∧ E n e) by
      rcases this with ⟨c,l,oc,lo,r,h⟩|⟨r,h⟩
      · exact ⟨c,l,oc,lo,r,.inl h⟩
      · exact ⟨y,e,oy,eo,r,.inr ⟨rfl,rfl,h⟩⟩
    rcases r with ⟨rfl,d,hd,ma⟩|⟨i,j,d,x,s,hd,he,hx,ma⟩
    · have dn := move _ _ ou ma.1 ma
      by_cases h : E n e
      · exact .inr ⟨.inl ⟨rfl,d,hd,dn⟩,h⟩
      have de := rootAncestor H nice hd eo
      obtain ⟨w,mw,ow,le⟩ := moveOrd Z st de ou
      have zw : E z w := by
        have zu := (succ z).mpr (.inr rfl)
        rcases le with l|rfl
        · exact ow.1 _ l _ zu
        · exact zu
      exact .inl (better _ _ _ _ hv hzv ou de dn h ⟨w,mw,zw⟩)
    · have ox := (good _ _ _ hd hx).2
      have dn := move _ _ ox ma.1 ma
      by_cases h : E n e
      · exact .inr ⟨.inr ⟨i,j,d,x,s,hd,he,hx,dn⟩,h⟩
      obtain ⟨a',ha⟩ := (hg.1.2 j ((hf.1.1 j).mpr ⟨_,he⟩)).exists
      have low := dec _ _ _ _ _ _ s hd he hx ha
      exact .inl (better _ _ _ _ he ha ox low.choose_spec.1.1 dn h low)

open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

omit Z nice st in
theorem leastGraph (Z : SetTheory.models E Core.ZFC) (b : M) (R : M → M → Prop)
    (d : Def₂ E R) (ord : ∀ n x, R n x → isOrdSet E x)
    (ex : ∀ n, E n b → ∃ x, R n x) :
    ∃ g, graphOn E g b ∧ ∀ n x, graphValue E g n x → R n x ∧ ∀ y, R n y → Le E x y := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  let P := fun n x => R n x ∧ ∀ y, R n y → Le E x y
  have dp : Def₂ E P := fun n x => (d n x).and (D.all
    ((d (some n) none).imp (dLe E (some x) none)))
  obtain ⟨g,hg,sel⟩ := selectGraph Z b P dp (by
    intro n hn
    obtain ⟨a,ha⟩ := ex n hn
    obtain ⟨u,ou,succ⟩ := HierarchyProof.successorOrd H (ord n a ha)
    obtain ⟨x,hx,r,mn⟩ := minimal H u (R n) ((d true false).sub
      (fun i => if i then .inr n else .inl ())) ⟨a,(succ a).mpr (.inr rfl),ha⟩
    refine ⟨x,r,fun y hy => ?_⟩
    rcases (ordinalComparison E H _ _ (ord n x r) (ord n y hy)).1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (mn y h (ou.1 _ hx _ h) hy).elim)
  refine ⟨g,hg,fun n x v => ?_⟩
  have hn := (hg.1.1 _).mpr ⟨_,v⟩
  obtain ⟨y,w,r⟩ := sel _ hn
  exact (hg.1.2 _ hn).unique w v ▸ r

theorem extendLabels (br : Cofinal E o t b) (lab : Labels E o t b) :
    ∃ g, Full E o t b g := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  have ord := (omegaLength Z nice.1).1
  obtain ⟨R,hR⟩ := anchors Z nice st br lab
  obtain ⟨G,gG,rev⟩ := countdown Z nice.1
  obtain ⟨p,hp⟩ := scaling Z nice st
  let Rem := fun n e r => (E n e → ∃ f, graphValue E G e f ∧ graphValue E f n r)
  have remD : ∀ {α : Type} (n e r : α), D E (fun s => Rem (s n) (s e) (s r)) := by
    intro α n e r
    unfold Rem
    repeat' first | apply graphC | apply graphD | apply D.mem | apply D.and | apply D.ex | apply D.imp
  have rem (n e) (he : E e o) : ∃ r, E r o ∧ Rem n e r := by
    by_cases h : E n e
    · obtain ⟨f,hf⟩ := (gG.1.2 e he).exists
      obtain ⟨r,hr⟩ := ((rev e f hf).1.1.1.2 n h).exists
      exact ⟨r,(rev e f hf).1.2 n r hr,fun _ => ⟨f,hf,hr⟩⟩
    · obtain ⟨z,hz,_⟩ := nice.1.1.1
      exact ⟨z,hz,fun k => (h k).elim⟩
  let C := fun n x => isOrdSet E x ∧ ∃ a e r, R n a e ∧ isOrdSet E a ∧ E e o ∧
    E r o ∧ Rem n e r ∧ InStage4 E o t p n a r x
  have d : Def₂ E C := by
    intro α n x
    unfold C
    repeat' first | apply hR.definable | apply remD | apply dStage4 | apply D.ord
                  | apply memC | apply D.and | apply D.ex
  obtain ⟨g,hg,minG⟩ := leastGraph Z b C d (fun _ _ h => h.1) (by
    intro n nb
    obtain ⟨a,e,oa,eo,seed⟩ := hR.existsAt n nb
    obtain ⟨r,ro,v⟩ := rem n e eo
    obtain ⟨x,ox,s⟩ := hp.total n a r (br.1 _ nb) oa ro
    exact ⟨x,ox,a,e,r,seed,oa,eo,ro,v,s⟩)
  refine ⟨g,hg,?_,?_⟩
  · intro n x v
    have ox := (minG n x v).1.1
    exact ⟨ox,st.ordinals _ (nodeOf H nice n (br.1 n ((hg.1.1 n).mpr ⟨_,v⟩))) _ ox⟩
  · intro m n x y anc ne vx vy
    have mb := (hg.1.1 _).mpr ⟨_,vx⟩
    have nb := (hg.1.1 _).mpr ⟨_,vy⟩
    have mn := anc.2.2.1.resolve_right ne
    obtain ⟨ox,a,e,r,seed,oa,eo,ro,v,s⟩ := (minG m x vx).1
    obtain ⟨z,mz,oz,_⟩ := moveOrd Z st anc ox
    obtain ⟨w,mw,ow,_⟩ := moveOrd Z st anc oa
    have sw := moveScale Z nice st anc ro oa ox mw mz s
    obtain ⟨c,l,oc,lo,rc,better⟩ := hR.improves m n a e w mb nb anc oa eo seed mw ow
    obtain ⟨q,qo,u⟩ := rem n l lo
    obtain ⟨d,od,sd⟩ := hp.total n c q anc.2.1.1 oc qo
    have lex : Lex E c q w r := by
      rcases better with h|⟨eq,rfl,ne'⟩
      · exact .inl h
      obtain ⟨f,hf,vr⟩ := v ((ordMember ord eo).1 n ne' m mn)
      obtain ⟨f',hf',vq⟩ := u ne'
      obtain rfl := (gG.1.2 _ eo).unique hf hf'
      exact .inr ⟨eq,(rev _ _ hf).2 m n r q mn vr vq⟩
    have dz := hp.strict n c q d w r z anc.2.1.1 oc qo ow ro sd sw lex
    refine ⟨z,mz,?_⟩
    rcases (minG n y vy).2 d ⟨od,c,l,q,rc,oc,lo,qo,u,sd⟩ with yd|rfl
    · exact oz.1 _ dz _ yd
    · exact dz
end Padding

theorem tables_conditional (branch : InternalBranchCodes.Expected.branch.{u})
    (stages : InternalStages.Expected.stages.{u}) : Expected.tables.{u} := by
  intro M _ E Z o ho t nice bad
  have st := stages E Z o ho t o (.inr rfl) nice
  apply tablesOfFull Z nice st
  intro b br
  exact extendLabels Z nice st br ((branch E Z o ho t nice b br).2.1.mp (bad b br))

end PC2D1.FND06.InternalBranchTables

universe v8_closure_5c65f1979246a0b6_u0
theorem _root_.«PC2D1».«FND06».«InternalBranchTables».«tables» : _root_.«PC2D1».«FND06».«InternalBranchTables».«Expected».«tables».{v8_closure_5c65f1979246a0b6_u0} :=
  @_root_.«PC2D1».«FND06».«InternalBranchTables».«tables_conditional».{v8_closure_5c65f1979246a0b6_u0} (@_root_.«PC2D1».«FND06».«InternalBranchCodes».«branch».{v8_closure_5c65f1979246a0b6_u0}) (@_root_.«PC2D1».«FND06».«InternalStages».«stages».{v8_closure_5c65f1979246a0b6_u0})
