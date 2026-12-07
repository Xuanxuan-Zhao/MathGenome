import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHyperplaneAvoidance
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHyperplaneSectionIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothTransverseSurfaceQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierLineOfHyperplaneSection

/-! Smooth effective Cartier hyperplane sections of smooth integral projective surfaces. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces

open Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces)
open Specs.SchemeFoundations.RelativeProj (Gluing)
open Specs.SchemeFoundations.ProjTwistingLine (chartRatio pullbackOpen)

private theorem hyperplaneEquation_ne_zero_of_chart
    {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P)) {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ (projectiveOver P).left) (a : Fin (n + 1) → k) (j : Fin (n + 1))
    (W : Y.affineOpens) [Nonempty W.1] (h : W.1 ≤ i ⁻¹ᵁ ambientChart G j)
    (hchart : i.appLE (ambientChart G j) _ le_rfl
      (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a)) ≠ 0) :
    hyperplaneEquation G i a j W h ≠ 0 := by
  intro hz
  apply hchart
  rw [i.appLE_eq_app]
  apply map_injective_of_isIntegral Y (homOfLE h)
  simpa only [hyperplaneEquation, Scheme.Hom.appLE, CommRingCat.comp_apply, map_zero] using hz

/-- The same degree-one equation defines the smooth closed subscheme and the
Cartier divisor with associated line the restriction of the projective twist. -/
theorem smoothHyperplaneSections : SmoothHyperplaneSections.{u} := by
  classical
  intro k _ _ n
  obtain ⟨pieces, G, hG, twist, hcover⟩ := SurfaceHyperplaneAvoidance.existsProjectiveTwist k n
  let P := Classical.choice pieces
  refine ⟨pieces, G, hG, twist, hcover, ?_⟩
  intro Y _ i _ _ hd
  obtain ⟨O, hO, hchart, hjet⟩ := SurfaceHyperplaneAvoidance.existsSurfaceAvoidanceOpen G i hd
  refine ⟨O, hO, ?_⟩
  intro a ha hmem
  have hmem' : SurfaceHyperplaneAvoidance.coefficientPoint a ha ∈ O := hmem
  let I := SurfaceHyperplaneSectionIdeal.hyperplaneIdeal G i (linearForm P a)
  have hideal (j : Fin (n + 1)) (W : Y.affineOpens) (h : W.1 ≤ i ⁻¹ᵁ ambientChart G j) :
      I.ideal W = Ideal.span {hyperplaneEquation G i a j W h} :=
    SurfaceHyperplaneSectionIdeal.affineIdealComparison G i (coordinate P j) (linearForm P a) W h
  have hpos : 0 < topologicalKrullDim Y := by
    rw [hd]
    decide
  letI : Nonempty I.subscheme :=
    SurfaceHyperplaneSectionIdeal.hyperplaneSubscheme_nonempty G i hpos (linearForm P a)
  let U (j : Fin (n + 1)) : Y.affineOpens :=
    ⟨i ⁻¹ᵁ ambientChart G j, SurfaceHyperplaneAvoidance.chart_isAffineOpen G i j⟩
  have hU : (⨆ j, (U j).1) = ⊤ := i.iSup_preimage_eq_top hcover
  obtain ⟨hsmooth, hdim⟩ := SmoothTransverseSurfaceQuotients.smoothTransverseQuotient
    k Y (i ≫ (projectiveOver P).hom) I (Fin (n + 1)) U hU (fun j hj ↦
      ⟨SurfaceHyperplaneAvoidance.chartAlgebra G i j, (hchart j hj).1, (hchart j hj).2,
        hyperplaneEquation G i a j (U j) le_rfl, hideal j (U j) le_rfl,
        (hjet a ha hmem' j hj).2⟩)
  have htop : pullbackOpen P.algebra (baseOpen k) = ⊤ := (projectiveOver P).hom.preimage_top
  obtain ⟨heffective, D, hequation, hline⟩ := CartierLineOfHyperplaneSection.cartierLine
    (Base k) P.algebra G (baseOpen k) htop (Classical.choice twist) (linearForm P a)
    (coordinate P) hcover Y i I (by
      intro j W _ h
      have hnonempty : Nonempty (i ⁻¹ᵁ ambientChart G j) := by
        obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty W.1)
        exact ⟨⟨x, h hx⟩⟩
      exact ⟨hideal j W h,
        hyperplaneEquation_ne_zero_of_chart G i a j W h (hjet a ha hmem' j hnonempty).1⟩)
  refine ⟨I, D, ?_, heffective, inferInstance, hsmooth, hdim, hline⟩
  intro j W _ h
  exact ⟨hideal j W h, hequation j W h⟩

end SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
