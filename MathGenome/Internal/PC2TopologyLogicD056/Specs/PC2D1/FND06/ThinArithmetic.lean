import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassReflection

namespace PC2D1.FND06.ThinArithmetic
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega Bernstein
universe u
variable {M : Type u} (E : M → M → Prop) (o : M)

abbrev GridReader := ℕ → ℕ → ℕ → ℕ → Test
abbrev Reader := ℕ → ℕ → ℕ → Test
abbrev StageReader := ℕ → ℕ → ℕ → ℕ → Test

def Entry (F k i j : M) := ∃ u, graphValue E F k u ∧ kuratowski E i j u
def Arrows (f i j : M) := ∃ a b, graphValue E f a i ∧ graphValue E f b j ∧ E a b

def Diagram (F k x : M) :=
  ∃ d n f i p h t, E x d ∧ Core.transSet E d ∧ E n o ∧ graphOn E f d ∧
    (∀ a j, graphValue E f a j → E j n) ∧
    (∀ a b j, graphValue E f a j → graphValue E f b j → a = b) ∧
    graphValue E f x i ∧ E p o ∧ Entry E F k i p ∧ E h o ∧
    setIncl E t h ∧ Prefix E t h p ∧
    ∀ a b, Arrows E f a b ↔ ∃ l, E l t ∧ Entry E F l a b

def ReadsGrid (F : M) (G : GridReader) :=
  ∀ V (v : ℕ → M) w i j k, v w = o → E (v i) o → E (v j) o → E (v k) o →
    (Test.holds E o V v (G w i j k) ↔ Entry E F (v k) (v i) (v j))

def Reads (N : M → M → Prop) (R : Reader) :=
  ∀ V (v : ℕ → M) w k x, v w = o → E (v k) o → HF E o (v x) →
    (Test.holds E o V v (R w k x) ↔ N (v k) (v x))

abbrev UniverseHF : Set M := {x | HF E o x}

structure Closure : Prop where
  graphHF : ∀ {d f}, HF E o d → graphOn E f d →
    (∀ x y, graphValue E f x y → HF E o y) → HF E o f
  subsetHF : ∀ {x d}, (Core.transSet E d ∧ ∃ n, E n o ∧ injectsInto E d n) →
    setIncl E x d → HF E o x
  prefixDown : ∀ {x n k : UniverseHF E o}, E n.val o → Prefix E x.val n.val k.val →
    Prefix (sub E (UniverseHF E o)) x n k

def Expected.diagramReader : Prop :=
  ∀ G : GridReader, ∃ R : Reader, ∀ {A : Type u} [Nonempty A] (J : A → A → Prop),
    modelsZF J → ∀ w, leastInductive J w → Closure J w →
    ∀ {B : Codes.Grid.Base J w} (U : Codes.Grid.Enumeration B),
      ReadsGrid J w U.f G → Reads J w (Diagram J w U.f) R

variable [Nonempty M]
structure Names (N : M → M → Prop) (R : Reader) : Prop where
  defn : Reflection.D E (fun s : Bool → M => N (s true) (s false))
  valid : ∀ k x, N k x → E k o ∧ HF E o x
  unique : ∀ k x y, N k x → N k y → x = y
  total : ∀ x, HF E o x → ∃ k, N k x
  reads : Reads E o N R

structure Resources (G : GridReader) (R : Reader) : Prop where
  pairHF : ∀ {x y z}, HF E o x → HF E o y → kuratowski E x y z → HF E o z
  subsetHF : ∀ {x n}, E n o → setIncl E x n → HF E o x
  enumerateHF : ∃ f, graphOn E f o ∧ ∀ x, HF E o x ↔ ∃ i, graphValue E f i x
  grid : ∃ (B : Codes.Grid.Base E o) (U : Codes.Grid.Enumeration B), ReadsGrid E o U.f G
  names : ∃ N, Names E o N R

def Sat (Q : StageReader) (r x d f g a n h u : M) :=
  ∃ y, voidSet E y ∧ Test.holds E o (Test.oracles E r x d f g a y)
    (Test.push (Test.init o n h) u) (Q 3 2 1 0)

def Square (b d d' : M) :=
  ∀ i j, E i b → E j b → (graphValue E d i j ↔ graphValue E d' i j)

structure StageAt (t : Test) (Q : StageReader) (r x d f g a : M) : Prop where
  stable : ∀ y, setIncl E y o → ∀ (v : ℕ → M) w n h u,
    v w = o → E (v n) o → E (v h) o → setIncl E (v u) (v h) →
    (Test.holds E o (Test.oracles E r x d f g a y) v (Q w n h u) ↔
      Sat E o Q r x d f g a (v n) (v h) (v u))
  persist : ∀ n h u, E n o → E h o → setIncl E u h → Sat E o Q r x d f g a n h u →
    ∃ b, E b o ∧ ∀ D F G A, Binary E o D → Binary E o F → Binary E o G → Binary E o A →
      Square E b d D → Square E b f F → Square E b g G → Square E b a A →
        Sat E o Q r x D F G A n h u
  down : ∀ n h u, E n o → E h o → setIncl E u h → Sat E o Q r x d f g a n h u →
    ∀ m, E m n → Sat E o Q r x d f g a m h u
  projection : ¬ Matrix E o t r x d f g a ↔
    ∃ W, setIncl E W o ∧ ∀ n b, E n o → E b o →
      ∃ h, E h o ∧ E b h ∧ ∃ u, setIncl E u h ∧ Nearby E W u h ∧ Sat E o Q r x d f g a n h u

def Stage (t : Test) (Q : StageReader) (G : GridReader) (R : Reader) : Prop :=
  ∀ {A : Type u} [Nonempty A] (J : A → A → Prop), modelsZF J →
    Core.satisfies J Core.choiceAx default → ∀ w, leastInductive J w → Resources J w G R →
    ∀ r x d f g a, setIncl J r w → setIncl J x w → Binary J w d → Binary J w f →
      Binary J w g → Binary J w a → StageAt J w t Q r x d f g a

end PC2D1.FND06.ThinArithmetic
