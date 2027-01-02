import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TwistedTriangle

noncomputable section
open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open JointGeometry.Spectra.Specs
open scoped OnePoint
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.AtiyahSpec
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec DiagonalSpec

/-- Free orthogonal spectrum at zero on the pointed compactification.
For compact X the added point is isolated. -/
structure Suspension (X : Type) [TopologicalSpace X] where
  cg : IsCGWH (based (OnePoint X) ∞)
  valid : IsSpectrum (free 0 ⟨_,cg⟩)

namespace Suspension
variable {X : Type} [TopologicalSpace X] (A : Suspension X)
abbrev space : Spaces.Objects.{0} := ⟨_,A.cg⟩
abbrev sp : Sp.{0} := ⟨free 0 A.space,A.valid⟩
abbrev obj : Ho.{0} := orthQ.obj A.sp
def gen (x : OnePoint X) : A.sp.val.level 0 := EnrichedSpec.gen 0 A.space x
end Suspension

section
variable [ModelCategory Sp.{0}] [MonoidalCategory Sp.{0}]
  [(cofibrantObjects Sp.{0}).IsMonoidal] [MonoidalCategory Ho.{0}]
  [(CofibrantObject.ι ⋙ orthQ.{0}).Monoidal]

/-- The derived pairing is induced by the specified strict map on
cofibrant replacements of the inputs. -/
def derives {A B C : Sp.{0}} (f : A ⊗ B ⟶ C)
    (e : orthQ.obj A ⊗ orthQ.obj B ⟶ orthQ.obj C) : Prop :=
  ∃ (P Q : CofibrantObject Sp.{0}) (p : P.obj ⟶ A) (q : Q.obj ⟶ B),
    orthWeak p ∧ orthWeak q ∧
    (orthQ.map p ⊗ₘ orthQ.map q) ≫ e =
      Functor.LaxMonoidal.μ (CofibrantObject.ι ⋙ orthQ) P Q ≫ orthQ.map ((p ⊗ₘ q) ≫ f)

variable [MonoidalClosed Ho.{0}]

/-- Smashing on the right with an inverse of the compactified
Euclidean sphere realizes desuspension by q. -/
def identifies (X T S : Ho.{0}) (e : X ⊗ T ⟶ S) : Prop :=
  ∃ (I : Ho.{0}) (i : S ⊗ I ≅ 𝟙_ Ho.{0}) (a : T ⊗ I ≅ dual X),
    a.hom = curry ((α_ X T I).inv ≫ e ▷ I ≫ i.hom)

def geometric (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    {n q : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {j : M → Euclidean q} (D : Tubes S j) (X : Suspension M)
    (T : Suspension (NormalTotal S j)) (R : Suspension (Euclidean q))
    (e : X.obj ⊗ T.obj ⟶ R.obj) : Prop :=
  ∃ f : X.sp ⊗ T.sp ⟶ R.sp,
    (∀ x v, (show Map _ _ from f).level 0 ((d X.sp T.sp).p 0 0 (X.gen x) (T.gen v)) =
      R.gen (evalMap D (DiagonalSpec.pair (x,v)))) ∧ derives f e

/-- One common dual for every ambient dimension and embedding. -/
def allEmbeddings (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M), ∃ X : Suspension M,
    ∀ {q : ℕ} (U : SmoothManifold q .euclidean (Euclidean q)),
      euclideanChart q ∈ U.smoothStructure.val →
      ∀ j : M → Euclidean q, IsSmoothEmbedding S U j →
      ∃ (D : Tubes S j) (T : Suspension (NormalTotal S j)) (R : Suspension (Euclidean q))
        (e : X.obj ⊗ T.obj ⟶ R.obj),
        normalSign D ∧ geometric d D X T R e ∧ identifies X.obj T.obj R.obj e
end

def result : Prop :=
  ∃ (_ : ModelCategory Sp.{0}) (_ : MonoidalCategory Sp.{0})
    (_ : SymmetricCategory Sp.{0}) (_ : MonoidalClosed Sp.{0})
    (_ : (cofibrantObjects Sp.{0}).IsMonoidal)
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point) ∧
    (∀ m n (j : J m n) k, (𝟙_ Sp.{0}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ {A B C D : Sp.{0}} (i : A ⟶ C) (j : B ⟶ D),
      PushoutProductSpec.induced (d A B) (d C D) i j (i ⊗ₘ j)) ∧
    weakEquivalences Sp.{0} = orthWeak ∧ cofibrations Sp.{0} = cof orth ∧
    ∃ (_ : MonoidalCategory Ho.{0}) (_ : SymmetricCategory Ho.{0})
      (_ : (CofibrantObject.ι ⋙ orthQ.{0}).Braided) (_ : MonoidalClosed Ho.{0}),
      allEmbeddings d

end IndexGeometry.TOP05.AtiyahSpec
