import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.KrullDimension
import Mathlib.CategoryTheory.Subobject.Limits

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open scoped ZeroObject
universe u
noncomputable section

namespace GeoVolumeTwo.Etale
set_option maxHeartbeats 1000000
variable {X : Scheme.{u}}

/-- Free abelian sheaf modulo n on an étale object. -/
def cyclicAb (U : X.Etale) (n : ℕ) : AbSheaf X :=
  cokernel (n • 𝟙 (freeAb U))

inductive CyclicSum (X : Scheme.{u}) : AbSheaf X → Prop
  | empty : CyclicSum X 0
  | single (U : X.AffineEtale) (n : ℕ) (hn : 0 < n) :
      CyclicSum X (cyclicAb ((Scheme.AffineEtale.Spec X).obj U) n)
  | add {A B} : CyclicSum X A → CyclicSum X B → CyclicSum X (A ⨿ B)

def cyclicImages (F : AbSheaf X) : Set (Subobject F) :=
  {S | ∃ A : AbSheaf X, CyclicSum X A ∧ ∃ f : A ⟶ F, imageSubobject f = S}

def boundedAb (F : AbSheaf X) : Prop := ∃ n : ℕ, 0 < n ∧ n • 𝟙 F = 0

def finitePointSupport (F : AbSheaf X) : Prop :=
  ∃ Z : Set X, Z.Finite ∧ IsClosed Z ∧
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
      Finite ((stalkAb s).obj F) ∧ (Disjoint (Set.range s) Z → IsZero ((stalkAb s).obj F))

/-- Extension closure, allowing an arbitrary isomorphic representative of a piece.
An abelian sheaf killed by a prime has canonical prime field scalars. -/
inductive CurvePieces {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) : AbSheaf X → Prop
  | points {F} : finitePointSupport F → CurvePieces p F
  | curve {F} (U : Scheme.{u}) (j : U ⟶ X) [IsOpenImmersion j] [ConnectedSpace U]
      (dim : topologicalKrullDim U = 1) (sm : Smooth (j ≫ p))
      (L : AbSheaf U) (lc : finiteLocallyConstantAb L)
      (l : ℕ) (prime : l.Prime) (kill : l • 𝟙 L = 0)
      (e : F ≅ (shriek AddCommGrpCat j).obj L) : CurvePieces p F
  | extension (S : ShortComplex (AbSheaf X)) : S.ShortExact →
      CurvePieces p S.X₁ → CurvePieces p S.X₃ → CurvePieces p S.X₂
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaCurveStrata
set_option maxHeartbeats 1000000

def filteredUnion : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProper p], topologicalKrullDim X ≤ 1 →
    ∀ F : AbSheaf X, torsionAb F →
      (cyclicImages F).Nonempty ∧ DirectedOn (· ≤ ·) (cyclicImages F) ∧
      ∀ (G : AbSheaf X) (f g : F ⟶ G),
        (∀ S ∈ cyclicImages F, S.arrow ≫ f = S.arrow ≫ g) → f = g

def strata : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProper p], topologicalKrullDim X ≤ 1 →
    ∀ (F A : AbSheaf X), CyclicSum X A → ∀ f : A ⟶ F,
      constructibleAb A ∧ constructibleAb (kernel f) ∧
      constructibleAb (imageSubobject f : AbSheaf X) ∧ boundedAb (imageSubobject f : AbSheaf X)

def reduction : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProper p], topologicalKrullDim X ≤ 1 →
    ∀ (F : AbSheaf X), constructibleAb F → boundedAb F →
    ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsReduced Y] (i : Y ⟶ X)
      [IsClosedImmersion i] [Surjective i],
      CurvePieces (i ≫ p) ((inverseImage AddCommGrpCat i).obj F)
end Specs.GeoVolumeTwo.EtaCurveStrata
