import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DivCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DivSmooth
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectFieldReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MODA04

variable {k : Type u} [Field k] (X : SchemeOverRing k)

/-- The finite flat family and the divisor have the same ideal sheaf. -/
def familyEquiv (hs : SmoothOfRelativeDimension 1 X.hom) (hp : IsProper X.hom)
    (d : ℕ) (T : SchemeOverRing k) :
    Hilb.Family X d T ≃ Divisor.Family X (some d) T where
  toFun I := by
    have h := (MODA03.degreeIff X hs hp T I.val d).mp I.property
    refine ⟨I.val, h.1, ?_⟩
    intro n e
    cases e
    exact h.2
  invFun D := ⟨D.val, (MODA03.degreeIff X hs hp T D.val d).mpr
    ⟨D.property.1, D.property.2 d rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two inverse image conventions use opposite orders of the pullback legs. -/
lemma inverse_eq {T U : SchemeOverRing k} (f : U ⟶ T)
    (I : (Hilb.space X T).IdealSheafData) :
    Hilb.inverseIdeal X f I = Divisor.inverse X f I := by
  unfold Hilb.inverseIdeal Divisor.inverse Scheme.IdealSheafData.comap
  rw [← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry I.subschemeι (Hilb.change X f)).hom
    (pullback.fst (Hilb.change X f) I.subschemeι), pullbackSymmetry_hom_comp_fst]

def divisorRep (hs : SmoothOfRelativeDimension 1 X.hom) (hp : IsProper X.hom)
    (d : ℕ) (h : Hilb.Laws X d) (H : SchemeOverRing k)
    (r : (Hilb.presheaf X d h).RepresentableBy H) :
    (Divisor.presheaf X (some d)).RepresentableBy H where
  homEquiv := r.homEquiv.trans (familyEquiv X hs hp d _)
  homEquiv_comp f g := by
    have eq := congrArg (fun I : Hilb.Family X d _ => I.val) (r.homEquiv_comp f g)
    exact Subtype.ext (eq.trans (inverse_eq X f (show Hilb.Family X d _ from r.homEquiv g).val))

theorem represents : Specs.GeoVolumeTwo.MODA04.represents.{u} := by
  intro K _ _ C hc hs hp hi d
  have proper : IsProper C.hom := by
    obtain ⟨n,i,_,e⟩ := hp
    have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of K)) n
    rw [← e]
    infer_instance
  have rel := MODA03.fieldCurve C.hom hc hs proper
  let h := HilbFunctor.laws C d
  obtain ⟨H,hzero,hsep,hft,hqc,r,_⟩ := HilbCharts.represents C hp d h
  obtain ⟨hd,hdim⟩ := DivSmooth.smooth C ⟨⟨hc,rel⟩,hp⟩ hi d h H r
  obtain ⟨_,hclosed,hirr⟩ := DivCover.cover C hc hs hp hi d h H r
  refine ⟨H,hzero,hd,⟨⟩,?_,hdim,⟨divisorRep C rel proper d h H r⟩⟩
  have dom (x : H.left) : IsDomain (H.left.presheaf.stalk x) := by
    have := (Local.regular H).mp (SmoothOfRelativeDimension.smooth d H.hom) x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  have : IsReduced H.left := isReduced_of_isReduced_stalk H.left
  have := SchemeFoundations.PerfectFieldReduction.geometrically_reduced_of_perfect_field K H.hom
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible H.hom

end GeoVolumeTwo.MODA04
