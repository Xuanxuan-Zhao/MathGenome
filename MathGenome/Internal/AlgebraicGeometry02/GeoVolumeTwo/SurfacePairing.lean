import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfacePairing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHodgeIndex
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations
open Specs.SchemeFoundations.SurfaceDivisorIntersection
open Specs.SchemeFoundations.SurfaceHodgeIndex (IsAmpleDivisor)
open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)
open SchemeFoundations.LineBundleSpecs (IsLineBundle Section tensorPower nonvanishing)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
universe u

namespace GeoVolumeTwo.SurfacePairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private degree_of_cartier_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open private ample_square_positive ample_intersection_curve_generators intersectionOnCycles
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHodgeIndex
open private universal_lines_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
open private pullSection_nonvanishing powerIsLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

theorem existence : Specs.GeoVolumeTwo.SurfacePairing.existence.{u} :=
  SurfaceDivisorIntersection.surfaceChowExists

theorem bilinear : Specs.GeoVolumeTwo.SurfacePairing.bilinear.{u} :=
  SurfaceDivisorIntersection.symmetricBilinear

theorem restriction : Specs.GeoVolumeTwo.SurfacePairing.restriction.{u} :=
  SurfaceDivisorIntersection.curveRestriction

theorem lengths : Specs.GeoVolumeTwo.SurfacePairing.lengths.{u} :=
  SurfaceDivisorIntersection.effectiveLength

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem representative_unique [IsIntegral X] {I : EffectiveCartier X} {D E : CartierDiv X}
    (hD : RepresentsEffective I D) (hE : RepresentsEffective I E) : D = E := by
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, a, ha, he⟩ := I.property x.val
  let : Nonempty U.1 := ⟨⟨x.val, hx⟩⟩
  exact (hD U a ha he ⟨x.val, hx⟩).trans (hE U a ha he ⟨x.val, hx⟩).symm

theorem degrees : Specs.GeoVolumeTwo.SurfacePairing.degrees.{u} := by
  intro k _ _ X _ _ p _ hp hd A C i _ _ hc h E he D
  let := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨_, F, hf, _, _, hC, _, _, hdeg⟩ := restriction p hp A i hc
  have eq := representative_unique he hf
  subst F
  let : IsNoetherian C := hC
  let M := (modulePullback i).obj (associatedModule D)
  have hm : IsLineBundle M := (hdeg D).1.1
  have hn := LineBundles.pullbackIsLineBundle (fromNormalization C) _ hm
  let L : LineBundle C := ⟨M, hm⟩
  have hcurve : IsIntegralCurve (i ≫ p) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨B, ⟨e⟩⟩ := CartierPicard.representsLineBundles C L
  have ht := degree_of_cartier_iso (i ≫ p) hc (hdeg D).1 e
  exact ⟨hm, hn, ht.trans (CurveDegree.comparison (i ≫ p) hcurve B L ⟨e⟩).symm,
    ht.trans (CurveDegree.normalizedComparison (i ≫ p) hcurve B L e hn).symm⟩

/-- The complements of the coordinate hyperplanes pull back to affine opens
covering the surface. Transport their sections to the specified line. -/
theorem ample_of_veryAmple [CompactSpace X] (p : X ⟶ Spec (.of k))
    (L : LineBundle X) (h : IsVeryAmple p L) : IsAmple L := by
  obtain ⟨n, C, q, j, hq, hj, ⟨e⟩⟩ := h
  obtain ⟨b, hb, coords⟩ := RepresentableProjectivePoints.universalTuple _ n C
  obtain ⟨a⟩ := universal_lines_iso C b q hb hq
  let f := j.left
  let : IsClosedImmersion f := hj
  let iso : (modulePullback f).obj b.line.val ≅ tensorPower L.val 1 :=
    (modulePullback f).mapIso a ≪≫ e ≪≫ (LineBundles.tensorUnitLeft L.val).symm
  apply SectionDenominators.ampleBasis X L
  intro x
  have hx : f x ∈ (⨆ i, C.opens i) := C.cover.symm ▸ trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨d, _⟩ := C.affineCoordinates i
  have ha : IsAffineOpen (C.opens i) := IsAffine.of_isIso ((C.affineIso i) ≪≫ d).hom
  have hv : nonvanishing (b.sectionAt i) = C.opens i := by
    simpa using (coords i).choose
  let s := pullSection f (b.sectionAt i)
  refine ⟨f ⁻¹ᵁ C.opens i, ⟨ha.preimage f, 1, Nat.one_pos, iso.hom.app ⊤ s, ?_⟩, hi⟩
  exact (nonvanishing_iso (LineBundles.pullbackIsLineBundle f _ b.line.property)
    (powerIsLineBundle L 1) iso s).trans
      ((pullSection_nonvanishing f b.line.property _).trans (congrArg (f ⁻¹ᵁ ·) hv))

theorem positive : Specs.GeoVolumeTwo.SurfacePairing.positive.{u} := by
  intro k _ _ X _ _ p _ hp hd A D h
  have hD : IsAmpleDivisor D := by
    rcases h with h | ⟨hl, hv⟩
    · exact h
    · exact ⟨hl, ample_of_veryAmple p ⟨_, hl⟩ hv⟩
  refine ⟨ample_square_positive p hp A D hD, ?_⟩
  intro C i _ _ hc hI E he
  obtain ⟨_, F, hf, ⟨hx, heq⟩, _⟩ := restriction p hp A i hc
  have eq := representative_unique he hf
  subst F
  change 0 < intersectionOnCycles A D (A.cycle (divisorClass E))
  rw [heq]
  exact ample_intersection_curve_generators p hp A D hD ⟨_, hx⟩

end GeoVolumeTwo.SurfacePairing
