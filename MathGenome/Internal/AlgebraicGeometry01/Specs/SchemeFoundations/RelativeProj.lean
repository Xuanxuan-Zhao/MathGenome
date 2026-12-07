import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjAffineBaseChange
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! Relative Proj, GEO-01 Construction 6.5. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.RelativeProj

open QuasiCoherentAffineTest
open ProjAffineBaseChange (scalarToZero)

noncomputable section

/-- The section ring on an open is the direct sum of the sections of the individual
degrees. The grading and the linear identifications express this even on non-quasicompact
opens, where sections need not commute with the sheaf direct sum. -/
structure QCGradedAlgebra (S : Scheme.{u}) where
  sections : S.Opensᵒᵖ ⥤ CommRingCat.{u}
  scalar : S.presheaf ⟶ sections
  grading (U : S.Opens) :
    letI := (scalar.app (op U)).hom.toAlgebra
    ℕ → Submodule Γ(S, U) (sections.obj (op U))
  graded (U : S.Opens) :
    letI := (scalar.app (op U)).hom.toAlgebra
    GradedAlgebra (grading U)
  degree : ℕ → S.Modules
  qc (n : ℕ) : (degree n).IsQuasicoherent
  degreeSections (U : S.Opens) (n : ℕ) : Γ(degree n, U) ≃ₗ[Γ(S, U)] grading U n
  map_mem {U V : S.Opens} (h : V ≤ U) {n : ℕ} {x : sections.obj (op U)} :
    x ∈ grading U n → sections.map (homOfLE h).op x ∈ grading V n
  degreeSections_res {U V : S.Opens} (h : V ≤ U) (n : ℕ) (x : Γ(degree n, U)) :
    (degreeSections V n ((degree n).presheaf.map (homOfLE h).op x) :
      sections.obj (op V)) =
    sections.map (homOfLE h).op (degreeSections U n x : sections.obj (op U))
  zero_bijective (U : S.Opens) :
    letI := (scalar.app (op U)).hom.toAlgebra
    letI := graded U
    Function.Bijective (scalarToZero (grading U))

variable {S T W : Scheme.{u}}

namespace QCGradedAlgebra

abbrev ring (B : QCGradedAlgebra S) (U : S.Opens) := B.sections.obj (op U)

instance (B : QCGradedAlgebra S) (U : S.Opens) : Algebra Γ(S, U) (B.ring U) :=
  (B.scalar.app (op U)).hom.toAlgebra

instance (B : QCGradedAlgebra S) (U : S.Opens) : GradedAlgebra (B.grading U) := B.graded U

def res (B : QCGradedAlgebra S) {U V : S.Opens} (h : V ≤ U) :
    B.grading U →+*ᵍ B.grading V where
  __ := (B.sections.map (homOfLE h).op).hom
  map_mem := B.map_mem h

/-- The absolute Proj of the graded sections on an affine open. -/
abbrev chart (B : QCGradedAlgebra S) (U : S.affineOpens) : Scheme.{u} :=
  Proj (B.grading U.1)

def chartBase (B : QCGradedAlgebra S) (U : S.affineOpens) : B.chart U ⟶ U.1 :=
  ProjAffineBaseChange.structureMap (B.grading U.1) ≫ U.2.isoSpec.inv

def HasProjRestrictions (B : QCGradedAlgebra S) : Prop :=
  ∀ {U V : S.affineOpens} (h : U ≤ V),
    HomogeneousIdeal.irrelevant (B.grading U.1) ≤
      (HomogeneousIdeal.irrelevant (B.grading V.1)).map (B.res h)

def charts (B : QCGradedAlgebra S) (H : B.HasProjRestrictions) :
    S.affineOpens ⥤ Scheme.{u} where
  obj := B.chart
  map i := Proj.map (B.res i.le) (H i.le)
  map_id U := by
    have e : B.res (Preorder.le_refl U.1) = GradedRingHom.id (B.grading U.1) := by
      ext x
      change B.sections.map (𝟙 (op U.1)) x = x
      exact congrArg (fun k : B.ring U.1 ⟶ B.ring U.1 => k x)
        (B.sections.map_id (op U.1))
    simpa only [e] using Proj.map_id (𝒜 := B.grading U.1)
  map_comp {U V W} i j := by
    have e : (B.res i.le).comp (B.res j.le) = B.res (i ≫ j).le := by
      ext x
      change B.sections.map (homOfLE (show U.1 ≤ V.1 from i.le)).op
          (B.sections.map (homOfLE (show V.1 ≤ W.1 from j.le)).op x) =
        B.sections.map (homOfLE (show U.1 ≤ W.1 from (i ≫ j).le)).op x
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    simpa only [e] using
      Proj.map_comp (B.res j.le) (B.res i.le) (H j.le) (H i.le)

end QCGradedAlgebra

/-- A graded algebra map over a morphism of schemes, written as a graded map into
the pushforward. -/
structure SectionMap (f : T ⟶ S) (B : QCGradedAlgebra S) (C : QCGradedAlgebra T) where
  app (U : S.Opens) : B.grading U →+*ᵍ C.grading (f ⁻¹ᵁ U)
  scalar (U : S.Opens) (a : Γ(S, U)) :
    app U (B.scalar.app (op U) a) = C.scalar.app (op (f ⁻¹ᵁ U)) (f.app U a)
  naturality {U V : S.Opens} (h : V ≤ U) :
    (C.res (f.preimage_mono h)).comp (app U) = (app V).comp (B.res h)

namespace SectionMap

variable {f : T ⟶ S} {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}

def onPair (a : SectionMap f B C) {U : S.Opens} {V : T.Opens} (h : V ≤ f ⁻¹ᵁ U) :
    B.grading U →+*ᵍ C.grading V :=
  (C.res h).comp (a.app U)

/-- On an affine pair the comparison is scalar extension, on each degree. -/
def IsAffineTensor (a : SectionMap f B C) : Prop :=
  ∀ (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) (n : ℕ),
    letI := (f.appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : (Γ(T, V.1) ⊗[Γ(S, U.1)] B.grading U.1 n) ≃ₗ[Γ(T, V.1)] C.grading V.1 n,
      ∀ (s : Γ(T, V.1)) (b : B.grading U.1 n),
        (e (s ⊗ₜ b) : C.ring V.1) = C.scalar.app (op V.1) s * a.onPair h (b : B.ring U.1)

/-- The comparison on the degree sheaves is the adjoint of the same graded section
map, so the base change uses the actual inverse image of modules. -/
def IsDegreewisePullback (a : SectionMap f B C) : Prop :=
  ∀ n : ℕ, ∃ e : (Scheme.Modules.pullback f).obj (B.degree n) ≅ C.degree n,
    ∀ (U : S.Opens) (x : Γ(B.degree n, U)),
      (C.degreeSections (f ⁻¹ᵁ U) n
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U x) :
          C.ring (f ⁻¹ᵁ U)) =
        a.app U (B.degreeSections U n x : B.ring U)

end SectionMap

/-- The universal gluing of the absolute Proj charts, including the identified
inverse image over every affine open and compatibility with restriction. -/
structure Gluing (B : QCGradedAlgebra S) (P : Over S) where
  hasRestrictions : B.HasProjRestrictions
  ι : B.charts hasRestrictions ⟶ (Functor.const _).obj P.left
  isPullback (U : S.affineOpens) : IsPullback (B.chartBase U) (ι.app U) U.1.ι P.hom

def RelativeProjType := ∀ S : Scheme.{u}, QCGradedAlgebra S → Over S

def relativeProj : RelativeProjType.{u} := fun S B =>
  @Classical.epsilon (Over S) ⟨Over.mk (𝟙 S)⟩ (fun P => Nonempty (Gluing B P))

def RestrictionStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), ∃ H : B.HasProjRestrictions,
    ∀ {U V : S.affineOpens} (i : U ⟶ V),
      IsPullback ((B.charts H).map i) (B.chartBase U) (B.chartBase V) (S.homOfLE i.le)

def GluingStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), Nonempty (Gluing B (relativeProj S B))

def UniquenessStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S) (P : Over S)
    (G : Gluing B (relativeProj S B)) (G' : Gluing B P),
    ∃! e : relativeProj S B ≅ P, ∀ U : S.affineOpens, G.ι.app U ≫ e.hom.left = G'.ι.app U

def GradedPullbackStatement : Prop :=
  ∀ {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S),
    ∃ (C : QCGradedAlgebra T) (a : SectionMap f B C),
      a.IsDegreewisePullback ∧ a.IsAffineTensor

/-- The twice pulled-back graded algebra realizes the direct pullback, with its
adjunction map equal to the composite of the two graded maps. -/
def GradedPullbackCompositionStatement : Prop :=
  ∀ {S T W : Scheme.{u}} {f : T ⟶ S} {g : W ⟶ T}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} {D : QCGradedAlgebra W}
    (a : SectionMap f B C) (b : SectionMap g C D),
    a.IsDegreewisePullback → b.IsDegreewisePullback →
    ∃ c : SectionMap (g ≫ f) B D, c.IsDegreewisePullback ∧ c.IsAffineTensor ∧
      ∀ U (x : B.ring U), c.app U x = b.app (f ⁻¹ᵁ U) (a.app U x)

/-- The map over a change of base is characterized by the Proj maps induced by
graded scalar extension on all compatible affine pairs. -/
def IsComparison {f : T ⟶ S} {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
    {P : Over S} {Q : Over T} (a : SectionMap f B C)
    (G : Gluing B P) (H : Gluing C Q) (g : Q.left ⟶ P.left) : Prop :=
  ∀ (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1),
    ∃ k : HomogeneousIdeal.irrelevant (C.grading V.1) ≤
        (HomogeneousIdeal.irrelevant (B.grading U.1)).map (a.onPair h),
      H.ι.app V ≫ g = Proj.map (a.onPair h) k ≫ G.ι.app U

def BaseChangeStatement : Prop :=
  ∀ {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S) (C : QCGradedAlgebra T)
    (a : SectionMap f B C), a.IsAffineTensor →
    ∀ (G : Gluing B (relativeProj S B)) (H : Gluing C (relativeProj T C)),
      ∃! g : (relativeProj T C).left ⟶ (relativeProj S B).left,
        IsComparison a G H g ∧ IsPullback g (relativeProj T C).hom (relativeProj S B).hom f

/-- The direct comparison for a composite base change agrees with the composite
comparison, with the iterated pullback thus identified by its projections. -/
def IterationStatement : Prop :=
  ∀ {S T W : Scheme.{u}} {f : T ⟶ S} {g : W ⟶ T}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} {D : QCGradedAlgebra W}
    (a : SectionMap f B C) (b : SectionMap g C D) (c : SectionMap (g ≫ f) B D),
    (∀ U (x : B.ring U), c.app U x = b.app (f ⁻¹ᵁ U) (a.app U x)) →
    ∀ (G : Gluing B (relativeProj S B)) (H : Gluing C (relativeProj T C))
      (I : Gluing D (relativeProj W D)) (p : (relativeProj T C).left ⟶ (relativeProj S B).left)
      (q : (relativeProj W D).left ⟶ (relativeProj T C).left)
      (r : (relativeProj W D).left ⟶ (relativeProj S B).left),
      IsComparison a G H p → IsComparison b H I q → IsComparison c G I r → q ≫ p = r

end

end Specs.SchemeFoundations.RelativeProj
