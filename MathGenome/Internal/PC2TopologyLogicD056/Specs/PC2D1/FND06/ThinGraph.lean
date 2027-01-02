import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein

namespace PC2D1.FND06.ThinGraph
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels Bernstein
universe u
variable {M : Type u} (E : M → M → Prop) (o : M)

/-- An internal continuous map from Cantor space into Cantor space. -/
def Map (f : M) :=
  (∃ A, (∀ x, E x A ↔ setIncl E x o) ∧ graphOn E f A) ∧
  (∀ x y, graphValue E f x y → setIncl E y o) ∧
  ∀ x y, graphValue E f x y → ∀ n, E n o → ∃ m, E m o ∧
    ∀ x' y', graphValue E f x' y' → Nearby E x x' m → Nearby E y y' n

def Thin (C : M) :=
  ¬ ∃ f, Map E o f ∧ (∀ x y, graphValue E f x y → E y C) ∧
    ∀ x x' y, graphValue E f x y → graphValue E f x' y → x = x'

def Pack (d f g a z : M) :=
  ∃ u v, kuratowski E d f u ∧ kuratowski E g a v ∧ kuratowski E u v z

/-- A graph point is a real and four binary relations on omega. -/
def Point (x z : M) :=
  setIncl E x o ∧ ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
    Binary E o a ∧ Pack E d f g a z

def NearRel (d d' n : M) :=
  ∀ i j, E i n → E j n → (graphValue E d i j ↔ graphValue E d' i j)

def NearCert (z z' n : M) :=
  ∃ d f g a d' f' g' a', Pack E d f g a z ∧ Pack E d' f' g' a' z' ∧
    NearRel E d d' n ∧ NearRel E f f' n ∧ NearRel E g g' n ∧ NearRel E a a' n

def ThinProduct (G : M) :=
  ¬ ∃ f h, Map E o f ∧
    (∃ A, (∀ x, E x A ↔ setIncl E x o) ∧ graphOn E h A) ∧
    (∀ x z, graphValue E h x z → ∀ n, E n o → ∃ m, E m o ∧
      ∀ x' z', graphValue E h x' z' → Nearby E x x' m → NearCert E z z' n) ∧
    (∀ x y z, graphValue E f x y → graphValue E h x z → graphValue E G y z) ∧
    ∀ x x' y z, graphValue E f x y → graphValue E f x' y →
      graphValue E h x z → graphValue E h x' z → x = x'

/-- With the finite arithmetic formula fixed uniformly, the only variable
part of the coanalytic code is the model real k. -/
def Selects (t p : Bernstein.Test) (r C k G : M) :=
  setIncl E k o ∧ graphOn E G C ∧
  (∀ x z, graphValue E G x z → Point E o x z) ∧
  ∀ x d f g a z, setIncl E x o → Binary E o d → Binary E o f →
    Binary E o g → Binary E o a → Pack E d f g a z →
    (graphValue E G x z ↔ Matrix E o p k x d f g a) ∧
    (graphValue E G x z → Matrix E o t r x d f g a)

def Conclusion (t p : Bernstein.Test) (r C : M) :=
  ¬ injectsInto E C o ∧ Thin E o C ∧
  ∃ k G, Selects E o t p r C k G ∧ ¬ injectsInto E G o ∧ ThinProduct E o G

namespace Expected
def thinGraph : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)) (test : Bool → Bernstein.Test) (p : Bernstein.Test),
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        let S := relativeL F P r
        Core.innerModel F Core.ZFC S ∧
        (∃ B : Machine F w, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
        ∃ (_ : Nonempty S) (v a : S), v.val = w ∧ a.val = r ∧ InClass F P q c S v a ∧
          let J := sub F S
          Result J v P a (At J true a c) test ∧
          ∀ C, (∀ x, J x C ↔ setIncl J x v ∧
            ∃ d f g b, Binary J v d ∧ Binary J v f ∧ Binary J v g ∧ Binary J v b ∧
              Matrix J v (test false) a x d f g b) →
            Conclusion J v (test false) p a C
end Expected
end PC2D1.FND06.ThinGraph
