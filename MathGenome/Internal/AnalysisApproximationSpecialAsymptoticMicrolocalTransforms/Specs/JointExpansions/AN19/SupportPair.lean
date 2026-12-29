import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafMicro
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Homology.CochainComplexPlus

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold
universe u v
namespace JointExpansions.AN19.PairSpec
open SheafSpec MicroSpec
local instance vecFiltered : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))
variable {X Y : TopCat.{u}}

abbrev Vec := ModuleCat.{u} ℂ
abbrev cutSections (D : Opens X) : X.Presheaf Vec ⥤ X.Presheaf Vec :=
  (Functor.whiskeringLeft _ _ _).obj (cut D).op

instance (D : Opens X) : (cutSections D).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def inc (D : Opens X) : supported D ⟶ 𝟭 _ where
  app F := kernel.ι _
  naturality := by intro A B f; simp [supported]

def res (D : Opens X) : 𝟭 _ ⟶ cutSections D where
  app F := restriction D F
  naturality := by intro A B f; ext1 U; exact (f.naturality _).symm

def pair (D : Opens X) (I : VectorCochains X) :
    ShortComplex (CochainComplex (X.Presheaf Vec) ℤ) :=
  let J := ((sheafToPresheaf _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  ShortComplex.mk (((inc D).mapHomologicalComplex _).app J)
    (((res D).mapHomologicalComplex _).app J) (by
      ext1 n
      exact kernel.condition _)

def sequence (S : ShortComplex (CochainComplex Vec.{u} ℤ)) : Prop :=
  ∃ h : S.ShortExact, ∀ q : ℤ,
    (ShortComplex.mk _ _ (h.comp_δ q (q+1) rfl)).Exact ∧
    (ShortComplex.mk _ _ (h.δ_comp q (q+1) rfl)).Exact ∧
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f q)
      (HomologicalComplex.homologyMap S.g q) (by rw [← HomologicalComplex.homologyMap_comp,
        S.zero, HomologicalComplex.homologyMap_zero])).Exact

def pairSequences : Prop :=
  ∀ {X : TopCat.{u}} (D : Opens X) (I : VectorCochains X) [∀ n, Injective (I.X n)],
    (∀ U : Opens X, sequence ((pair D I).map
      (((evaluation _ _).obj (op U)).mapHomologicalComplex _))) ∧
    (∀ x : X, sequence ((pair D I).map
      ((TopCat.Presheaf.stalkFunctor _ x).mapHomologicalComplex _)))

def shiftSupport : Prop :=
  ∀ {X : TopCat.{u}} [EnoughInjectives (VectorSheaf X)]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    (K : VectorCochains X) (b n c : ℤ) [K.IsStrictlyGE b] [(K⟦n⟧).IsStrictlyGE c],
    microsupport E (K⟦n⟧) c = microsupport E K b

abbrev direct (i : Y ⟶ X) := TopCat.Sheaf.pushforward Vec.{u} i
instance (i : Y ⟶ X) : (direct i).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def closedSupport : Prop :=
  ∀ {X Y : TopCat.{u}} [EnoughInjectives (VectorSheaf X)] [EnoughInjectives (VectorSheaf Y)]
    (i : Y ⟶ X), Topology.IsClosedEmbedding i →
    PreservesFiniteLimits (direct i) ∧ PreservesFiniteColimits (direct i) ∧
    (direct i).PreservesInjectiveObjects ∧
    ∀ (K : VectorCochains Y) (b : ℤ) [K.IsStrictlyGE b],
      let L : VectorCochains X := ((direct i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
      ∃ h : L.IsStrictlyGE b, letI := h; ∀ (Z : Set X), IsClosed Z → ∀ (y : Y) (q : ℤ),
        Nonempty (localCohomology L b Z (i y) q ≅ localCohomology K b (i ⁻¹' Z) y q)

end JointExpansions.AN19.PairSpec
