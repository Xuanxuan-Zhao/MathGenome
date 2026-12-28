import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallPrefixes

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02.PrefixArguments
variable {M : Type w} [Nonempty M] (E : M → M → Prop)

def Rexpression (a b c d e f g h i j k l : M) :=
  satisfies E (Inf.expression (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11) ![a,b,c,d,e,f,g,h,i,j,k,l]

def RisoMap (a b c : M) :=
  satisfies E (Inf.isoMap (0 : Fin 3) 1 2) ![a,b,c]

def Rsignature (a b c : M) :=
  satisfies E (Inf.signature (0 : Fin 3) 1 2) ![a,b,c]

def Rkids (a b c d : M) :=
  satisfies E (Inf.kids (0 : Fin 4) 1 2 3) ![a,b,c,d]

def Rargs (a b c d : M) :=
  satisfies E (Inf.args (0 : Fin 4) 1 2 3) ![a,b,c,d]

def Rnode (a b c d e f g h i : M) :=
  satisfies E (Inf.node (0 : Fin 9) 1 2 3 4 5 6 7 8) ![a,b,c,d,e,f,g,h,i]

def Rop0 (a b : M) :=
  satisfies E (Inf.op0 (0 : Fin 2) 1) ![a,b]

def Rop1 (a b : M) :=
  satisfies E (Inf.op1 (0 : Fin 2) 1) ![a,b]

def Rop2 (a b : M) :=
  satisfies E (Inf.op2 (0 : Fin 2) 1) ![a,b]

def Rop3 (a b : M) :=
  satisfies E (Inf.op3 (0 : Fin 2) 1) ![a,b]

def Rop7 (a b : M) :=
  satisfies E (Inf.op7 (0 : Fin 2) 1) ![a,b]

def Rop8 (a b : M) :=
  satisfies E (Inf.op8 (0 : Fin 2) 1) ![a,b]


def Same (d f F : M) := ∀ x X, graphValue E d x X → ∀ u,
  graphValue E f x u ↔ graphValue E F X u

def transfer_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ k f p a r t v o l n b e d A w V m D C F P O N B K : M,
  Rexpression E k f p a r t v o l n b e →
  RisoMap E d a A → RisoMap E w v V → RisoMap E m D C →
  (∀ x s, graphValue E n x s → E s D) →
  Rsignature E k F P → Same E m f F → Same E m p P →
  graphOn E O A → graphOn E N A → Same E d o O → Prefix.image E d b B →
  (∀ x X, graphValue E d x X → ∀ s S, graphValue E n x s → graphValue E N X S →
    (Rop0 E o x → graphValue E w s S) ∧
    (Rop1 E o x ∨ Rop2 E o x → graphValue E m s S) ∧
    (Rop7 E o x ∨ Rop8 E o x → setIncl E S V)) →
  E A k → setIncl E k K → transSet E K →
  (∀ x y z, E x K → E y K → kuratowski E x y z → E z K) →
  (∀ h g, E h k → graphOn E g h → (∀ i y, graphValue E g i y → E y K) → E g K) →
  ∃ L', graphOn E L' A ∧ E L' K ∧ ∀ x X, graphValue E d x X →
    (∀ s S, Rkids E a r x s → Prefix.image E d s S → Rnode E F P V O L' N B X S) ∧
    (Rop1 E o x ∨ Rop2 E o x → ∃ h q Q, Rargs E l x h q ∧ Rargs E L' X h Q ∧
      (∀ i Y, graphValue E Q i Y ↔ ∃ y, graphValue E q i y ∧ graphValue E d y Y) ∧
      ∀ i y, graphValue E q i y → E y a) ∧
    (Rop3 E o x → ∃ y z Y Z, Rargs E l x y z ∧ Rargs E L' X Y Z ∧
      graphValue E d y Y ∧ graphValue E d z Z)

end Specs.JointFoundations.FND02.PrefixArguments
