import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels
import Mathlib.Algebra.Exact.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.Specs (suspendedSpectrum suspendedSpectrum_structure_mk)
open JointGeometry.SpaceCofibers.Specs (coneBoundary)

universe u

namespace JointGeometry.StableExcision.Specs

open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- Vanishing of the stable groups below a single integer bound. -/
def BoundedBelow (E : Spectrum.{u}) : Prop :=
  ∃ b : ℤ, ∀ j : ℤ, j < b → Subsingleton (stablePi E j)

/-- The level cone boundary collapses the target and retains the cone coordinate. -/
def cofiberBoundary {E F : Spectrum.{u}} (f : E ⟶ F) :
    mappingCofiber f ⟶ suspendedSpectrum E where
  level n := coneBoundary (f.level n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨s, x⟩)
    · change (suspension (E.stage (n + 1))).point =
        (suspendedSpectrum E).structureMap n (suspMk _ t (suspension (E.stage n)).point)
      have hx : suspMk (suspension (E.stage n)) t (suspension (E.stage n)).point =
          (suspension ((suspendedSpectrum E).stage n)).point :=
        suspMk_eq_point (Or.inr (Or.inr rfl))
      exact ((congrArg ((suspendedSpectrum E).structureMap n) hx).trans
        ((suspendedSpectrum E).structureMap n).point_eq).symm
    · rfl

/-- The level suspension of a strict map. -/
def suspendedMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    suspendedSpectrum E ⟶ suspendedSpectrum F where
  level n := suspMap (f.level n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨s, x⟩
    change suspMk _ s (f.level (n + 1) (E.structureMap n (suspMk _ t x))) =
      suspMk _ s (F.structureMap n (suspMk _ t (f.level n x)))
    rw [f.commute]

/-- A commuting square induces the map of level cones with the cone coordinate fixed. -/
def cofiberMap {E F E' F' : Spectrum.{u}} {f : E ⟶ F} {f' : E' ⟶ F'}
    (a : E ⟶ E') (b : F ⟶ F') (h : f ≫ b = a ≫ f') :
    mappingCofiber f ⟶ mappingCofiber f' where
  level n := JointGeometry.SpaceCofibers.Specs.coneMap (f.level n) (f'.level n)
    (a.level n) (b.level n) (fun x => congrArg (fun g : E ⟶ F' => g.level n x) h)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨s, x⟩)
    · change coneInclusion (f'.level (n + 1))
          (b.level (n + 1) (F.structureMap n (suspMk _ t y))) =
        coneInclusion (f'.level (n + 1))
          (F'.structureMap n (suspMk _ t (b.level n y)))
      rw [b.commute]
    · change coneCylinder (f'.level (n + 1))
          (s, a.level (n + 1) (E.structureMap n (suspMk _ t x))) =
        coneCylinder (f'.level (n + 1))
          (s, E'.structureMap n (suspMk _ t (a.level n x)))
      rw [a.commute]

/-- Place the suspension parameter first, so the stabilization parameter can
still be appended last at every transition. -/
def suspendFirstLoop {X : BasedSpace.{u}} {d : ℕ} (a : CubicalLoop d X) :
    CubicalLoop (d + 1) (suspension X) := by
  refine ⟨⟨fun v => suspMk X (v 0) (a (Fin.tail v)), ?_⟩, ?_⟩
  · have ht : Continuous (Fin.tail : (Fin (d + 1) → I) → (Fin d → I)) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (continuous_suspMk X).comp
      ((continuous_apply (0 : Fin (d + 1))).prodMk (a.val.continuous.comp ht))
  · rintro v ⟨i, hi⟩
    change suspMk X (v 0) (a (Fin.tail v)) = _
    refine Fin.cases ?_ (fun k => ?_) i hi
    · intro h
      exact suspMk_eq_point (h.imp_right Or.inl)
    · intro h
      exact suspMk_eq_point (Or.inr (Or.inr (GenLoop.boundary a _ ⟨k, h⟩)))

namespace Expected

/-- The suspension isomorphisms are given on finite-stage representatives
by the first-coordinate suspension and are natural in strict maps. -/
def stableSuspensionComparison : Prop :=
  ∃ e : ∀ (E : Spectrum.{u}) (j : ℤ), stablePi E j ≅ stablePi (suspendedSpectrum E) (j + 1),
    (∀ {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ),
      stablePiMap f j ≫ (e F j).hom =
        (e E j).hom ≫ stablePiMap (suspendedMap f) (j + 1)) ∧
    ∀ (E : Spectrum.{u}) (j : ℤ) (n : ℕ)
        (a : CubicalLoop (excessDegree j + n + 2) (E.stage (tailStart j + n))),
      let m := tailStart j + n - tailStart (j + 1)
      ∃ b : CubicalLoop (excessDegree (j + 1) + m + 2)
          ((suspendedSpectrum E).stage (tailStart (j + 1) + m)),
        HEq b (suspendFirstLoop a) ∧
        (colimit.ι (stablePiDiagram E j) n ≫ (e E j).hom) (Quotient.mk' a) =
          colimit.ι (stablePiDiagram (suspendedSpectrum E) (j + 1)) m (Quotient.mk' b)

/-- Exactness at all three places of the level mapping cone triangle, in
every stable degree. -/
def stableCofiberExact : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
    HasCWStructure E.obj → HasCWStructure F.obj →
    BoundedBelow E.obj → BoundedBelow F.obj →
    ∀ j : ℤ,
      Function.Exact (stablePiMap f.hom j) (stablePiMap (cofiberInclusion f.hom) j) ∧
      Function.Exact (stablePiMap (cofiberInclusion f.hom) j)
        (stablePiMap (cofiberBoundary f.hom) j) ∧
      Function.Exact (stablePiMap (cofiberBoundary f.hom) j)
        (stablePiMap (suspendedMap f.hom) j)

/-- On CW stages the convenient cofiber computes the stable groups of the
unreflected level cone. -/
def cofiberReflection : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
    HasCWStructure E.obj → HasCWStructure F.obj →
    stableEquivalence (spectrumReflectionMap (mappingCofiber f.hom)
      (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1))

/-- A comparison square between bounded-below CW spectra induces a stable
equivalence on the actual mapping cones when both sides are stable equivalences. -/
def cofiberComparison : Prop :=
  ∀ {E F E' F' : ConvenientSpectrum.{u}} {f : E ⟶ F} {f' : E' ⟶ F'}
    (a : E ⟶ E') (b : F ⟶ F') (h : f.hom ≫ b.hom = a.hom ≫ f'.hom),
    HasCWStructure E.obj → HasCWStructure F.obj →
    HasCWStructure E'.obj → HasCWStructure F'.obj →
    BoundedBelow E.obj → BoundedBelow F.obj →
    BoundedBelow E'.obj → BoundedBelow F'.obj →
    convenientStableEquivalence a → convenientStableEquivalence b →
    stableEquivalence (cofiberMap a.hom b.hom h)

end Expected
end JointGeometry.StableExcision.Specs
