import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Godement
variable {X : TopCat.{u}}

def Acyclic (A : AbSheaf X) : Prop :=
  ∀ n : ℕ, IsZero ((H X (n+1)).obj A)

def liftSectionsType : Prop :=
  ∀ {X : TopCat.{u}} (S : ShortComplex (AbSheaf X)), S.ShortExact →
    flabby S.X₁ → ∀ U : Opens X, Function.Surjective (S.g.hom.app (op U))

def quotientFlabbyType : Prop :=
  ∀ {X : TopCat.{u}} (S : ShortComplex (AbSheaf X)), S.ShortExact →
    flabby S.X₁ → flabby S.X₂ → flabby S.X₃

def flabbyAcyclicType : Prop :=
  ∀ {X : TopCat.{u}} (A : AbSheaf X), flabby A → Acyclic A

/-- Exact augmented complex presented with its cycle objects. The resolved
sheaf is Z 0, with augmentation i 0. -/
structure ExactResolution (X : TopCat.{u}) where
  K : CochainComplex (AbSheaf X) ℕ
  Z : ℕ → AbSheaf X
  i : ∀ n, Z n ⟶ K.X n
  p : ∀ n, K.X n ⟶ Z (n+1)
  w : ∀ n, i n ≫ p n = 0
  short : ∀ n, (ShortComplex.mk _ _ (w n)).ShortExact
  d : ∀ n, K.d n (n+1) = p n ≫ i (n+1)

namespace ExactResolution
abbrev Γ (X : TopCat.{u}) := (globalSections X).mapHomologicalComplex (ComplexShape.up ℕ)
def Good (R : ExactResolution X) : Prop := ∀ n, Acyclic (R.K.X n)

structure Map (R T : ExactResolution X) where
  f : R.K ⟶ T.K
  z : ∀ n, R.Z n ⟶ T.Z n
  left : ∀ n, R.i n ≫ f.f n = z n ≫ T.i n
  right : ∀ n, R.p n ≫ z (n+1) = f.f n ≫ T.p n

def resolutionRuleType : Prop :=
  ∀ (X : TopCat.{u}) (q : ℕ),
    ∃ e : ∀ (R : ExactResolution X) (_ : R.Good),
        (H X q).obj (R.Z 0) ≅ ((Γ X).obj R.K).homology q,
      ∀ (R T : ExactResolution X) (h : R.Good) (k : T.Good) (a : Map R T),
        (H X q).map (a.z 0) ≫ (e T k).hom =
          (e R h).hom ≫ HomologicalComplex.homologyMap ((Γ X).map a.f) q
end ExactResolution
end FourVolumes.AN05.Godement
