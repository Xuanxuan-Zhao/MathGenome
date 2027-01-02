import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalIteration

open JointFoundations.FND02 JointFoundations.FND02.Core
open FirstOrder.Language
universe u
namespace PC2D1.FND06.InternalEvaluation
open InternalIteration
variable {M : Type u} (E : M → M → Prop)

/-- Agreement below h, with no constraint at h itself. -/
def Same (t s h : M) :=
  ∀ i, E i h → ∀ x, graphValue E t i x ↔ graphValue E s i x

def Prefix (o t h : M) :=
  E h o ∧ ∀ i, E i h → ∃! x, graphValue E t i x

def Stable (o t s h : M) :=
  (∀ j, Le E j h → (∀ x, Domain E o t j x ↔ Domain E o s j x) ∧
    (∀ v D U, Calculation E t j v D U ↔ Calculation E s j v D U) ∧
    ∀ i, Le E i j → (Ancestor E o t i j ↔ Ancestor E o s i j) ∧
      ∀ x y, Map E o t i j x y ↔ Map E o s i j x y) ∧
  ∀ i, E i h → ∀ f a x, QuotientName E o t i f a x ↔ QuotientName E o s i f a x

/-- A single calculation covers all stage inputs in A, including functions
used as representatives. -/
def Covers (o t h A v D : M) :=
  E A v ∧ ∀ j T, Le E j h → graphValue E D j T →
    ∀ x, E x A → Domain E o t j x → E x T

def Coherent (h v D U w F G : M) :=
  (setIncl E v w → ∀ i T R, Le E i h → graphValue E D i T → graphValue E F i R →
    setIncl E T R) ∧
  ∀ i C H, E i h → graphValue E U i C → graphValue E G i H →
    (setIncl E v w → setIncl E C H) ∧
    ∀ f a x y, Name E C f a x → Name E H f a y → x = y

/-- First-order invariant for internal induction. -/
structure Evaluated (o t h : M) : Prop where
  prefixOK : Prefix E o t h
  bounds : ∀ A, ∃ v D U, Calculation E t h v D U ∧ Covers E o t h A v D ∧
    ∀ w, Bound E w → setIncl E v w → ∃ F G, Calculation E t h w F G
  overlap : ∀ v D U w F G, Calculation E t h v D U → Calculation E t h w F G →
    Coherent E h v D U w F G
  restrictCut : ∀ v D U, Calculation E t h v D U → ∀ j T, Le E j h →
    graphValue E D j T → ∀ x, E x T → Domain E o t j x
  exactCut : ∀ v D U, Calculation E t h v D U → ∀ j T, Le E j h →
    graphValue E D j T → ∀ x, E x T ↔ E x v ∧ Domain E o t j x
  restrictName : ∀ v D U, Calculation E t h v D U → ∀ i C, E i h →
    graphValue E U i C → ∀ f a x, Name E C f a x → QuotientName E o t i f a x
  functional : ∀ i, E i h → ∀ f a x y, QuotientName E o t i f a x → QuotientName E o t i f a y → x = y
  trans : ∀ j, Le E j h → ∀ x, Domain E o t j x → ∀ y, E y x → Domain E o t j y
  identity : ∀ j, Le E j h → ∀ x y, Map E o t j j x y ↔ Domain E o t j x ∧ x = y
  total : ∀ i j, Le E j h → Ancestor E o t i j → ∀ x, Domain E o t i x →
    ∃! y, Map E o t i j x y
  compose : ∀ i j l, Le E l h → Ancestor E o t i j → Ancestor E o t j l →
    ∀ x z, Map E o t i l x z ↔ ∃ y, Map E o t i j x y ∧ Map E o t j l y z

def Valid (P : M → Prop) (k r f a : M) := P f ∧ graphOn E f k ∧ E a r

/-- Minimality on V-sets of pairs, without choosing any external representatives. -/
def Founded (P : M → Prop) (p k r g : M) :=
  ∀ A, (∀ z, E z A → ∃ f a, Valid E P k r f a ∧ kuratowski E f a z) →
    (∃ z, E z A) → ∃ f a z, E z A ∧ kuratowski E f a z ∧
      ∀ h b w, E w A → kuratowski E h b w → ¬ Atom E p k g E h b f a

def Usable (S P : M → Prop) (o k r g : M) :=
  Legal E S P o k r g ∧
  ∀ p, Coding E p k → Coding E p r → Founded E P p k r g

def ExtendsAt (o t _i j b : M) :=
  Evaluated E o t j ∧ Ancestor E o t b j ∧
  ∀ x y, Map E o t b j x y ↔ Domain E o t b x ∧ Edge E o t b j x y

structure Realizes (o t i j b k r g : M) : Prop where
  extended : ExtendsAt E o t i j b
  names : ∀ f a, Valid E (Domain E o t b) k r f a → ∃! x, QuotientName E o t i f a x
  exactDomain : ∀ x, Domain E o t j x ↔ ∃ f a, QuotientName E o t i f a x
  legalNames : ∀ f a x, QuotientName E o t i f a x → Valid E (Domain E o t b) k r f a
  tests : ∀ p, Coding E p k → Coding E p r → ∀ f a x h c y,
    QuotientName E o t i f a x → QuotientName E o t i h c y →
    (x = y ↔ Atom E p k g Eq f a h c) ∧ (E x y ↔ Atom E p k g E f a h c)
  constants : ∀ x y, Map E o t b j x y ↔
    ∃ f, graphOn E f k ∧ (∀ z, E z k → graphValue E f z x) ∧ QuotientName E o t i f k y

def stage (S : Set M) (ne : S.Nonempty) : Iteration.Stage :=
  ⟨S, ⟨⟨_,ne.choose_spec⟩⟩, fun x y => E x.val y.val⟩

/-- The identification is literally on the common ordinals. The active
presentation uses the actual graph and the very same quotient names. -/
def Presentation (o t i j b k r g : M) :=
  let S : Set M := Domain E o t i
  let P : Set M := Domain E o t b
  let T : Set M := Domain E o t j
  ∃ (s : S.Nonempty) (q : P.Nonempty) (w : T.Nonempty)
    (A : Iteration.Active (stage E S s) (stage E P q) (stage E T w)),
    A.Nice ∧ A.B.κ.val = k ∧ A.B.cut.val = k ∧ A.B.support.val = r ∧ A.E.graph.val = g ∧
    (∀ x, (A.B.identify x).val.val = x.val.val) ∧
    (∀ f a, QuotientName E o t i f.val.val a.val.val
      (A.repr (ExtenderTruth.name A.F A.rank (f,a))).val) ∧
    (∀ x y, Map E o t b j x.val y.val ↔ A.map x = y) ∧
    SetTheory.elementary (stage E P q).r (stage E T w).r A.map

/-- Semantic interpretation of legality, independent of well-foundedness. -/
def Supplier (S P : Set M) (k r g : M) :=
  ∃ (s : S.Nonempty) (q : P.Nonempty) (B : PreExtender.Base S P)
    (H : PreExtender.Extender (ChangeBase.supplier B)) (F : PreExtender.Short B),
    B.r = (stage E S s).r ∧ B.s = (stage E P q).r ∧
    B.κ.val = k ∧ B.cut.val = k ∧ B.support.val = r ∧ H.graph.val = g ∧
    (∀ x, (B.identify x).val.val = x.val.val) ∧
    ChangeBase.Agree B ∧ ChangeBase.Uses H.toShort F ∧ PreExtender.Graph F H.graph ∧
    ExtenderTruth.Fragment B ∧ ExtenderTruth.Fragment (ChangeBase.supplier B) ∧
    Iteration.Inaccessible (stage E S s) B.support ∧ Iteration.Missing H.toShort B.support ∧
    ∀ d, B.r d B.support → ¬ Iteration.Missing H.toShort d

def Uniform (d : TupleForm 4) (q m : TupleForm 6) [Nonempty M] :=
  (∀ o t i x, Core.satisfies E d ![o,t,i,x] ↔ Domain E o t i x) ∧
  (∀ o t i f a x, Core.satisfies E q ![o,t,i,f,a,x] ↔ QuotientName E o t i f a x) ∧
  ∀ o t i j x y, Core.satisfies E m ![o,t,i,j,x,y] ↔ Map E o t i j x y

/-- Three disjoint tags in a single partial graph on any set of requests.
Domain requests return x when x is in that stage. -/
def Query (o t h z y : M) :=
  ∃ a b c u, Zero E a ∧ Next E a b ∧ Next E b c ∧
   ((kuratowski E a u z ∧ ∃ i, Le E i h ∧ kuratowski E i y u ∧ Domain E o t i y) ∨
    (kuratowski E b u z ∧ ∃ i f s v, E i h ∧ kuratowski E i v u ∧ kuratowski E f s v ∧
      QuotientName E o t i f s y) ∨
    (kuratowski E c u z ∧ ∃ i j x v, Le E j h ∧ kuratowski E i v u ∧ kuratowski E j x v ∧
      Map E o t i j x y))

def Table (o t h : M) :=
  ∀ A, ∃ d F, graphOn E F d ∧ ∀ z y, graphValue E F z y ↔ E z A ∧ Query E o t h z y

def Laws (o : M) (T : L.Theory) :=
  (∀ t z, Zero E z → Evaluated E o t z ∧ ∀ x, Domain E o t z x) ∧
  (∀ t s h, E h o → Same E t s h → Stable E o t s h ∧
    (Evaluated E o t h ↔ Evaluated E o s h)) ∧
  (∀ t h, Evaluated E o t h → Table E o t h) ∧
  (∀ t i j, Evaluated E o t i → Prefix E o t j → Next E i j → Pad E t i →
    ExtendsAt E o t i j i ∧ (∀ x, Domain E o t j x ↔ Domain E o t i x) ∧
    ∀ x y, Map E o t i j x y ↔ Domain E o t i x ∧ x = y) ∧
  (∀ S P k r g, SetTheory.transitiveModel E S Core.ZFC → SetTheory.transitiveModel E P Core.ZFC →
    Legal E S P o k r g → Supplier E S P k r g) ∧
  ∀ t i j b k r g, Evaluated E o t i → Prefix E o t j → Next E i j →
    Active E t i b k r g → Le E b i →
    let S : Set M := Domain E o t i
    let P : Set M := Domain E o t b
    SetTheory.transitiveModel E S T → SetTheory.transitiveModel E P T →
    Usable E S P o k r g → Realizes E o t i j b k r g ∧
      (SetTheory.transitiveModel E S Core.ZFC → SetTheory.transitiveModel E P Core.ZFC →
        Presentation E o t i j b k r g)

namespace Expected
def evaluate : Prop :=
  ∃ (d : TupleForm 4) (q m : TupleForm 6) (T : Finset L.Sentence),
    (T : L.Theory) ⊆ Core.ZFC ∧
    ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
      Uniform r d q m ∧ ∀ o, Omega.leastInductive r o → Laws r o T
end Expected
end PC2D1.FND06.InternalEvaluation
