import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A4

noncomputable section
namespace IndexGeometry.TOP05.EightProductSpec
open RealSpec RealGluingSpec AntipodalSpec EightfoldSpec
universe u

def Acts (c : reduced D) (P : Pointed.{u})
    (m : reduced P →+ reduced (smashSpace P D)) : Prop :=
  ∃ (r : KR0 (smashSpace P D).action →+ KR0 (cart8 P))
    (t : KR0 P.action →+ KR0 D.action →+ KR0 (cart8 P)),
    Pulls (collapse8 P) r ∧
    (∀ E L, ∃ G, Tensor8 (P := P) E L G ∧ t (ofBundle _ E) (ofBundle _ L) = ofBundle _ G) ∧
    Function.Injective (fun z : reduced (smashSpace P D) => r z.val) ∧
    ∀ z, r (m z).val = t z.val c.val

def existence : Prop :=
  ∀ (c : reduced D) (P : Pointed.{u}), Good P → ∃ m, Acts c P m

def uniqueness : Prop :=
  ∀ (c : reduced D) (P : Pointed.{u}), Good P → ∀ m n, Acts c P m → Acts c P n → m = n

def naturality : Prop :=
  ∀ (c : reduced D) {X Y : Pointed.{u}}, Good X → Good Y →
    ∀ (i : Arrow X Y) mX mY, Acts c X mX → Acts c Y mY →
    ∀ a b, Induces i a → Induces (extend D i) b → ∀ z, mX (a z) = b (mY z)

end IndexGeometry.TOP05.EightProductSpec
