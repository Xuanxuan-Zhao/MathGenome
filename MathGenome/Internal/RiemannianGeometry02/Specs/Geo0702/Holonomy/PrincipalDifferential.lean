import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Star.StarAlgHom

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.PrincipalDifferential

open _root_.SmoothManifolds (ModelKind globalToGerm differential differential_pair manifoldContDiff_comp)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.VectorFields (composeGlobal)
open _root_.Specs.Geo0702.Core.Principal
open scoped BigOperators

universe u
variable {n m d : ℕ} {a b : ModelKind} {M N P G A : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {L : SmoothManifold d .euclidean G}
  [Ring A] [Algebra ℝ A] [Module.Finite ℝ A]

/-- Smoothness in finite-dimensional real linear coordinates. In particular the
algebra can be a real or complex endomorphism algebra, with scalars restricted to real. -/
def AlgebraSmooth (S : SmoothManifold n a M) (f : M → A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, (fun p => l (f p)) ∈ globalSmoothAlgebra S

structure SmoothAlgebraRepresentation (L : SmoothManifold d .euclidean G) (A : Type u)
    [Ring A] [Algebra ℝ A] [Module.Finite ℝ A] where
  hom : G →* Aˣ
  smooth : AlgebraSmooth L (fun g => (hom g : A))

def scalarCoordinate (f : M → A) (hf : AlgebraSmooth S f) (l : A →ₗ[ℝ] ℝ) :
    GlobalSmooth S := ⟨fun p => l (f p), hf l⟩

/-- The differential into a vector space, expressed by its evaluation on scalar
linear coordinate germs. -/
def algebraDifferential (f : M → A) (hf : AlgebraSmooth S f) (p : M) :
    TangentSpace S p →ₗ[ℝ] A :=
  let e := Module.finBasis ℝ A
  { toFun := fun v => ∑ i, v.val (globalToGerm S p (scalarCoordinate f hf (e.coord i))) • e i
    map_add' := by
      intro v w
      simp only [Submodule.coe_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [Submodule.coe_smul, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
        mul_smul, Finset.smul_sum] }

def representationDifferential (ρ : SmoothAlgebraRepresentation L A) :
    PrincipalLieAlgebra L →ₗ[ℝ] A :=
  algebraDifferential (fun g => (ρ.hom g : A)) ρ.smooth 1

theorem smoothChangeOfSection {H : LieGroupStructure L} (D : SmoothPrincipalBundle S L H P)
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ) (g : N → G) (hg : IsSmoothMap T L g) :
    IsSmoothMap T D.totalManifold (fun x => D.action.act (σ x) (g x)) :=
  manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.actionProduct.manifold.smoothStructure.property.1.1
    (fun x => (σ x, g x)) (fun z => D.action.act z.1 z.2)
    (differential_pair D.totalManifold L T D.actionProduct.coordinates
      D.actionProduct.manifold D.actionProduct.atlas_eq σ g hσ hg).1 D.smooth_action

theorem smoothRepresentationComp (ρ : SmoothAlgebraRepresentation L A)
    (g : N → G) (hg : IsSmoothMap T L g) : AlgebraSmooth T (fun x => (ρ.hom (g x) : A)) :=
  fun l => (composeGlobal T L g hg (scalarCoordinate _ ρ.smooth l)).property

def adjointIntertwining : Prop :=
  ∀ (H : LieGroupStructure L) (ρ : SmoothAlgebraRepresentation L A)
    (g : G) (v : PrincipalLieAlgebra L),
    representationDifferential ρ (principalAdjoint H g v) =
      (ρ.hom g : A) * representationDifferential ρ v * (ρ.hom g⁻¹ : A)

def bracketIntertwining : Prop :=
  ∀ (H : LieGroupStructure L) (ρ : SmoothAlgebraRepresentation L A) (v w : PrincipalLieAlgebra L),
    representationDifferential ρ (principalLieBracket H v w) =
      representationDifferential ρ v * representationDifferential ρ w -
      representationDifferential ρ w * representationDifferential ρ v

/-- The domain T may be any open section domain. The identity also holds on
pullbacks along smooth maps, so the formula is stated for arbitrary σ. -/
def gaugeTransformation : Prop :=
  ∀ {H : LieGroupStructure L} (D : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection D)
    (ρ : SmoothAlgebraRepresentation L A)
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ) (g : N → G) (hg : IsSmoothMap T L g)
    (x : N) (v : TangentSpace T x),
    let τ := fun y => D.action.act (σ y) (g y)
    let B := representationDifferential ρ
    let Bσ := B (principalOneForm D ω.form (σ x)
      (differential T D.totalManifold σ hσ x v))
    B (principalOneForm D ω.form (τ x)
      (differential T D.totalManifold τ (smoothChangeOfSection D σ hσ g hg) x v)) =
      (ρ.hom (g x)⁻¹ : A) * Bσ * (ρ.hom (g x) : A) +
        (ρ.hom (g x)⁻¹ : A) * algebraDifferential (fun y => (ρ.hom (g y) : A))
          (smoothRepresentationComp ρ g hg) x v

def skewAdjoint [StarRing A] [StarModule ℝ A] : Prop :=
  ∀ (ρ : SmoothAlgebraRepresentation L A)
    (_ : ∀ g, star (ρ.hom g : A) * (ρ.hom g : A) = 1)
    (v : PrincipalLieAlgebra L),
    star (representationDifferential ρ v) = -representationDifferential ρ v

abbrev representationDifferentialType := type_of% @representationDifferential
abbrev representationDifferentialValue : representationDifferentialType := @representationDifferential
abbrev smoothAlgebraRepresentationType := type_of% @SmoothAlgebraRepresentation
abbrev smoothAlgebraRepresentationValue : smoothAlgebraRepresentationType := @SmoothAlgebraRepresentation

def adjointIntertwiningType : Prop :=
  ∀ {d : ℕ} {G A : Type u} [TopologicalSpace G] [Group G]
    {L : SmoothManifold d .euclidean G} [Ring A] [Algebra ℝ A] [Module.Finite ℝ A],
    adjointIntertwining (L := L) (A := A)

def bracketIntertwiningType : Prop :=
  ∀ {d : ℕ} {G A : Type u} [TopologicalSpace G] [Group G]
    {L : SmoothManifold d .euclidean G} [Ring A] [Algebra ℝ A] [Module.Finite ℝ A],
    bracketIntertwining (L := L) (A := A)

def gaugeTransformationType : Prop :=
  ∀ {n m d : ℕ} {a b : ModelKind} {M N P G A : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {L : SmoothManifold d .euclidean G}
    [Ring A] [Algebra ℝ A] [Module.Finite ℝ A],
    gaugeTransformation (S := S) (T := T) (L := L) (P := P) (A := A)

def skewAdjointType : Prop :=
  ∀ {d : ℕ} {G A : Type u} [TopologicalSpace G] [Group G]
    {L : SmoothManifold d .euclidean G} [Ring A] [Algebra ℝ A] [Module.Finite ℝ A]
    [StarRing A] [StarModule ℝ A],
    skewAdjoint (L := L) (A := A)

end Specs.Geo0702.Holonomy.PrincipalDifferential
