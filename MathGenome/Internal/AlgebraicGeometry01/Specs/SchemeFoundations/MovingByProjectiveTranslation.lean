import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionSpecialization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMatrixAction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalEquivalenceByFibres
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry BigOperators

universe u

namespace Specs.SchemeFoundations.MovingByProjectiveTranslation

open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace StandardCharts)
open Specs.SchemeFoundations.ProperIntersectionSpecialization
open Specs.SchemeFoundations.ProperIntersectionTorCycle
  (ProperIn IntersectionSupport cycleProduct)
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open _root_.SchemeFoundations.ChowCycleSpecs

noncomputable section

variable {k : Type u} [Field k]

abbrev Projective (k : Type u) [Field k] (N : ℕ) :=
  (projectiveSpace (Spec (.of k)) N).left

abbrev projectiveProjection (k : Type u) [Field k] (N : ℕ) :
    Projective k N ⟶ Spec (.of k) :=
  (projectiveSpace (Spec (.of k)) N).hom

abbrev affineLine (k : Type u) [Field k] := Spec (.of (Polynomial k))

abbrev affineProjection (k : Type u) [Field k] : affineLine k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

/-- The affine parameter chart `[1:t]` of the canonical projective line. -/
structure ParameterChart (k : Type u) [Field k] where
  charts : StandardCharts (Spec (.of k)) 1
  iso : affineLine k ≅ (charts.opens 0).toScheme
  overBase : iso.hom ≫ (charts.opens 0).ι ≫ parameterProjection k = affineProjection k
  coordinate : iso.hom.appTop ((charts.opens 0).topIso.inv (charts.coord 0 1)) =
    (Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X

abbrev ParameterChart.inclusion (D : ParameterChart k) : affineLine k ⟶ parameterLine k :=
  D.iso.hom ≫ (D.charts.opens 0).ι

abbrev affinePoint (t : k) : Spec (.of k) ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

def ParameterChart.endpoint (D : ParameterChart k) (t : k) : ParameterPoint k :=
  ⟨affinePoint t ≫ D.inclusion, by
    simp only [ParameterChart.inclusion, Category.assoc, D.overBase]
    have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext x; simp
    simpa [affinePoint, affineProjection, ← Spec.map_comp] using
      congrArg (fun f : k →+* k => Spec.map (CommRingCat.ofHom f)) h⟩

/-- The polynomial matrix `I+t(g-I)`. -/
def interpolatingMatrix {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial k) :=
  (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial k)) +
    (Polynomial.X : Polynomial k) • (g.val.map (Polynomial.C : k →+* Polynomial k) - 1)

abbrev parameterRing {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :=
  Localization.Away (interpolatingMatrix g).det

abbrev parameterOpen {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :=
  Spec (.of (parameterRing g))

abbrev toAffineLine {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :
    parameterOpen g ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (parameterRing g)))

/-- The equations of the action in the canonical projective ratio charts. -/
abbrev IsMatrixAction {N : ℕ} {S : Scheme.{u}} (D : StandardCharts (Spec (.of k)) N)
    (source target : S ⟶ Projective k N)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) Γ(S, ⊤)) : Prop :=
  ProjectiveMatrixAction.IsMatrixAction D source target M

abbrev productOverOpen {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) :=
  pullback p (toAffineLine g ≫ affineProjection k)

abbrev productOpenInclusion {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (D : ParameterChart k) :
    productOverOpen p g ⟶ totalSpace p :=
  pullback.map _ _ _ _ (𝟙 P) (toAffineLine g ≫ D.inclusion) (𝟙 _)
    (by simp) (by simp [D.overBase])

abbrev openFiberInclusion {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k)
    (a : Spec (.of k) ⟶ parameterOpen g) (h : a ≫ toAffineLine g ≫ affineProjection k = 𝟙 _) :
    P ⟶ productOverOpen p g :=
  pullback.lift (𝟙 P) (p ≫ a) (by simpa using (congrArg (p ≫ ·) h).symm)

/-- A closed member of the list of subvarieties on `X`. -/
structure TestSubvariety (X : Scheme.{u}) where
  scheme : Scheme.{u}
  ι : scheme ⟶ X
  closed : IsClosedImmersion ι
  integral : IsIntegral scheme
  dim : ℕ
  dimension : topologicalKrullDim scheme = (dim : WithBot ℕ∞)

/-- The graph family over the determinant open, with its endpoint maps on
the ambient projective space. The matrix acts on homogeneous coordinates. -/
structure TranslationFamily {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) where
  parameter : ParameterChart k
  charts : StandardCharts (Spec (.of k)) N
  action : productOverOpen (projectiveProjection k N) g ≅
    productOverOpen (projectiveProjection k N) g
  overOpen : action.hom ≫ pullback.snd _ _ = pullback.snd _ _
  coordinates : IsMatrixAction charts (pullback.fst _ _) (action.hom ≫ pullback.fst _ _)
    ((interpolatingMatrix g).map fun f =>
      (pullback.snd (projectiveProjection k N) (toAffineLine g ≫ affineProjection k)).appTop
        ((Scheme.ΓSpecIso (.of (parameterRing g))).inv
          (algebraMap (Polynomial k) (parameterRing g) f)))
  zero : Spec (.of k) ⟶ parameterOpen g
  one : Spec (.of k) ⟶ parameterOpen g
  zero_over : zero ≫ toAffineLine g = affinePoint (0 : k)
  one_over : one ≫ toAffineLine g = affinePoint (1 : k)
  zero_base : zero ≫ toAffineLine g ≫ affineProjection k = 𝟙 _
  one_base : one ≫ toAffineLine g ≫ affineProjection k = 𝟙 _
  translate : Projective k N ≅ Projective k N
  zero_agrees : openFiberInclusion _ g zero zero_base ≫ action.hom ≫ pullback.fst _ _ = 𝟙 _
  one_agrees : openFiberInclusion _ g one one_base ≫ action.hom ≫ pullback.fst _ _ =
    translate.hom

/-- The translated copy of `C` over the invertible part of the parameter line. -/
abbrev translatedProduct {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k}
    (F : TranslationFamily g) :
    productOverOpen (c ≫ projectiveProjection k N) g ⟶
      productOverOpen (projectiveProjection k N) g :=
  pullback.map _ _ _ _ c (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ F.action.hom

abbrev graphFamilyMap {N : ℕ} {C : Scheme.{u}}
    (c : C ⟶ Projective k N) {g : Matrix.GeneralLinearGroup (Fin (N + 1)) k}
    (F : TranslationFamily g) :
    productOverOpen (c ≫ projectiveProjection k N) g ⟶ totalSpace (projectiveProjection k N) :=
  translatedProduct c F ≫ productOpenInclusion _ g F.parameter

/-- A projective translate satisfying all the properness tests, with the
scheme-theoretic deformation and a horizontal cycle on the embedded variety. -/
def movingDeformationType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (N dX dC : ℕ) (x : X ⟶ Projective k N) [IsClosedImmersion x]
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    [Smooth (x ≫ projectiveProjection k N)],
    topologicalKrullDim X = (dX : WithBot ℕ∞) →
    topologicalKrullDim C = (dC : WithBot ℕ∞) →
    ∀ {ι : Type u} [Finite ι] (T : ι → TestSubvariety X),
    let r : ℤ := (dX : ℤ) + dC - N
    ProperIn (IntersectionSupport x c) r →
    ∃ (g : Matrix.GeneralLinearGroup (Fin (N + 1)) k) (F : TranslationFamily g),
      let p := projectiveProjection k N
      let pX := x ≫ p
      let c' := c ≫ F.translate.hom
      let f := graphFamilyMap c F
      let a := F.parameter.endpoint (0 : k)
      let b := F.parameter.endpoint (1 : k)
      let j := constantFamilyι p x
      ProperIn (IntersectionSupport x c') r ∧
      (∀ i, ProperIn (IntersectionSupport ((T i).ι ≫ x) c') ((T i).dim + (dC : ℤ) - N)) ∧
      IsIntegral f.image ∧ IsDominant (f.imageι ≫ projection p) ∧
      IsPullback f.toImage (translatedProduct c F) f.imageι (productOpenInclusion p g F.parameter) ∧
      (∃ e : familyFiber p f.imageι a ≅ C, e.hom ≫ c = familyFiberι p f.imageι a) ∧
      (∃ e : familyFiber p f.imageι b ≅ C, e.hom ≫ c' = familyFiberι p f.imageι b) ∧
      ∃ (hP : IsNoetherian (Projective k N)) (hX : IsNoetherian X),
        letI := hP
        letI := hX
        ∃ γ : Cycles (totalSpace pX) (r + 1),
          Horizontal pX γ ∧
          (pullback.map pX (parameterProjection k) p (parameterProjection k)
            x (𝟙 _) (𝟙 _) (by simp [pX]) (by simp)) '' cycleSupport γ ⊆
              IntersectionSupport j f.imageι ∧
          toCycle (properPush x (r + 1 - 1) (fiberCycle pX γ a)) =
            toCycle (cycleProduct N (closedCycle dX x) (closedCycle dC c)) ∧
          toCycle (properPush x (r + 1 - 1) (fiberCycle pX γ b)) =
            toCycle (cycleProduct N (closedCycle dX x) (closedCycle dC c')) ∧
          QuotientAddGroup.mk' (RationalEquivalence X (r + 1 - 1)) (fiberCycle pX γ a) =
            QuotientAddGroup.mk' (RationalEquivalence X (r + 1 - 1)) (fiberCycle pX γ b)

end
end Specs.SchemeFoundations.MovingByProjectiveTranslation
