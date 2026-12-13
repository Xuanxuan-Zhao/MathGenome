import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (IsLineBundle unit)
universe u
noncomputable section
namespace GeoVolumeTwo.CurveRR
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private canonical_isLineBundle asNormalProperCurve proper_of_projective
  firstCohomology_zero_of_degree_gt from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
open private lineBundle_quasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration

theorem divisorFormula : Specs.GeoVolumeTwo.CurveRR.divisorFormula.{u} :=
  VeryAmpleDegreeOnCurves.canonicalDegreeAndRiemannRoch

theorem generation : Specs.GeoVolumeTwo.CurveRR.generation.{u} :=
  VeryAmpleDegreeOnCurves.globallyGenerated_of_degree_ge

theorem veryAmple : Specs.GeoVolumeTwo.CurveRR.veryAmple.{u} :=
  VeryAmpleDegreeOnCurves.veryAmple_of_degree_ge

theorem canonical : Specs.GeoVolumeTwo.CurveRR.canonical.{u} := by
  intro k _ _ X _ p _ hp hd
  let := proper_of_projective p hp
  let C := asNormalProperCurve p hd
  let W : LineBundle X := ⟨_, canonical_isLineBundle p hp hd⟩
  obtain ⟨K, hK⟩ := CartierPicard.representsLineBundles X W
  exact ⟨W.property, (CurveDegree.normalComparison C W K hK.some).trans
    (divisorFormula k X p hp hd K hK).1⟩

theorem vanishing : Specs.GeoVolumeTwo.CurveRR.vanishing.{u} := by
  intro k _ _ X _ p _ hp hd L hl
  let := proper_of_projective p hp
  let C := asNormalProperCurve p hd
  let : Smooth C.structureMap := inferInstanceAs (Smooth p)
  obtain ⟨hw, ew⟩ := canonical p hp hd
  let W : LineBundle X := ⟨_, hw⟩
  obtain ⟨K, hK⟩ := CartierPicard.representsLineBundles C.scheme W
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles C.scheme L
  have lt := (CurveDegree.normalComparison C W K hK.some).symm.trans ew
  have hz := firstCohomology_zero_of_degree_gt C hp CurveRiemannRoch.riemannRoch K hK D
    ((lt.trans_lt hl).trans_eq
      (CurveDegree.normalComparison C L D e))
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso ((baseCohomology p ⊤ 1).mapIso e.symm))

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem eulerTwo [IsIntegral X] [IsAlgClosed k] (p : X ⟶ Spec (.of k))
    [Smooth p] (hp : ClassicallyProjective p) (hd : topologicalKrullDim X = 1)
    (M : X.Modules) (h : IsLineBundle M) :
    (∑ᶠ i : ℕ, (-1 : ℤ)^i * (cohomologyDimension p M i : ℤ)) =
      (cohomologyDimension p M 0 : ℤ) - cohomologyDimension p M 1 := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, sub_eq_add_neg]
  intro i hi
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hn
  have := ModuleCat.isZero_iff_subsingleton.mp
    ((CurveRiemannRoch.riemannRoch k X p hp hd).2.1 M (lineBundle_quasicoherent h) i hn)
  have hz : cohomologyDimension p M i = 0 := Module.finrank_zero_of_subsingleton
  exact hi (by simp [hz])

theorem riemannRoch : Specs.GeoVolumeTwo.CurveRR.riemannRoch.{u} := by
  intro k _ _ X _ p _ hp hd L
  obtain ⟨e, _⟩ := (CurveRiemannRoch.riemannRoch k X p hp hd).1
  have h0 : cohomologyDimension p (unit X) 0 = 1 :=
    e.finrank_eq.symm.trans (Module.finrank_self k)
  change _ = ((∑ᶠ i : ℕ, (-1 : ℤ)^i * (cohomologyDimension p L.val i : ℤ)) -
    ∑ᶠ i : ℕ, (-1 : ℤ)^i * (cohomologyDimension p (unit X) i : ℤ)) + 1 -
      (cohomologyDimension p (unit X) 1 : ℤ)
  rw [eulerTwo p hp hd _ L.property, eulerTwo p hp hd _ (LineBundles.unitIsLineBundle X), h0]
  omega

private theorem finiteLine (p : X ⟶ Spec (.of k)) [IsProper p]
    (L : LineBundle X) (i : ℕ) :
    Module.Finite k ((baseCohomology p ⊤ i).obj L.val) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact (ProperCohomologyFiniteness.affineFiniteness p L.val
    (FiniteTwistPresentations.lineBundle_coherent _ L.property) i).1

private theorem zeroOfDimension (p : X ⟶ Spec (.of k)) [IsProper p]
    (L : LineBundle X) (i : ℕ) (h : cohomologyDimension p L.val i = 0) :
    Subsingleton ((baseCohomology p ⊤ i).obj L.val) := by
  let := finiteLine p L i
  exact (Module.finrank_eq_zero_iff_of_free k _).mp h

theorem fibre : Specs.GeoVolumeTwo.CurveRR.fibre.{u} := by
  intro k K _ _ _ _ X p _ L g Y M hX hs hp hd
  let h : IsLineBundle M :=
    LineBundles.pullbackIsLineBundle (projection (Over.mk p) g) _ L.property
  let N : LineBundle Y.left := ⟨M, h⟩
  let : IsProper Y.hom := proper_of_projective Y.hom hp
  have dim (i : ℕ) : cohomologyDimension p L.val i = cohomologyDimension Y.hom M i :=
    (CurveDegree.dimensionExtension (K := K) p L.val (lineBundle_quasicoherent L.property) i).symm
  have high (i : ℕ) (hi : 2 ≤ i) : Subsingleton ((baseCohomology Y.hom ⊤ i).obj M) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((CurveRiemannRoch.riemannRoch K Y.left Y.hom hp hd).2.1 M
        (lineBundle_quasicoherent h) i hi)
  have a : HasFiniteCohomology p L.val := by
    refine ⟨finiteLine p L, 2, fun i hi => zeroOfDimension p L i ?_⟩
    rw [dim]
    have := high i hi
    exact Module.finrank_zero_of_subsingleton
  have b : HasFiniteCohomology Y.hom M := ⟨finiteLine Y.hom N, 2, high⟩
  have hg : genus p = genus Y.hom := by
    obtain ⟨e⟩ := LineBundles.pullbackUnit (projection (Over.mk p) g)
    exact (CurveDegree.dimensionExtension (K := K) p (unit X)
      (lineBundle_quasicoherent (LineBundles.unitIsLineBundle X)) 1).symm.trans
        ((baseCohomology Y.hom ⊤ 1).mapIso e).toLinearEquiv.finrank_eq
  have deg : lineBundleDegree p L = lineBundleDegree Y.hom N :=
    (CurveDegree.fieldExtension (K := K) p L h).symm
  have rr : (cohomologyDimension p L.val 0 : ℤ) - cohomologyDimension p L.val 1 =
      lineBundleDegree p L + 1 - (genus p : ℤ) := by
    rw [dim, dim, deg, hg]
    exact riemannRoch Y.hom hp hd N
  refine ⟨h, a, b, dim, ?_, hg, deg, rr, ?_⟩
  · apply finsum_congr
    intro i
    rw [dim]
  · intro hl
    rw [hg, deg] at hl
    have hz : cohomologyDimension p L.val 1 = 0 := by
      rw [dim]
      have := vanishing Y.hom hp hd N hl
      exact Module.finrank_zero_of_subsingleton
    exact ⟨zeroOfDimension p L 1 hz, by simpa [hz] using rr⟩

end GeoVolumeTwo.CurveRR
