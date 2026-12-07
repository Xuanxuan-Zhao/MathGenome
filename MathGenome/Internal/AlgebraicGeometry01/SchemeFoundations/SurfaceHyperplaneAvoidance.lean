import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceHyperplaneAvoidance
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Avoidance for coordinate hyperplane sections of a projective surface. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry BigOperators

universe u v

namespace SchemeFoundations.SurfaceHyperplaneAvoidance

open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces grading)
open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProj (Gluing)
open Specs.SchemeFoundations.ProjTwistingLine (standardOpen chartRatio LocalDegreeOne ratio)
open MvPolynomial HomogeneousLocalization

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Base := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.Base
abbrev baseOpen := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.baseOpen
abbrev coefficientEvaluation := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coefficientEvaluation
abbrev coefficientPoint := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coefficientPoint
abbrev projectiveOver := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.projectiveOver
abbrev coordinate := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coordinate
abbrev linearForm := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.linearForm
abbrev ambientChart := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.ambientChart
abbrev hyperplaneEquation := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.hyperplaneEquation
abbrev ChartRing := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.ChartRing
abbrev chartPresentation := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.chartPresentation
abbrev chartAlgebra := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.chartAlgebra
abbrev coordinateBaseChange := @Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coordinateBaseChange

private theorem polynomialGeneratedInDegreeOne {S : Scheme.{u}} {n : ℕ}
    (P : PolynomialPieces S n) : Specs.SchemeFoundations.ProjTwistingLine.GeneratedInDegreeOne P.algebra := by
  intro U
  let R := Γ(S, U.1)
  let J := Algebra.adjoin (P.algebra.grading U.1 0)
    (Set.range (fun x : P.algebra.grading U.1 1 => (x : P.algebra.ring U.1)))
  change J = ⊤
  suffices ∀ p : MvPolynomial (Fin (n + 1)) R, p ∈ J from
    eq_top_iff.mpr fun p _ ↦ this p
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact J.algebraMap_mem ⟨C r, isHomogeneous_C _ _⟩
  | add p q hp hq => exact J.add_mem hp hq
  | mul_X p j hp =>
    exact J.mul_mem hp (Algebra.subset_adjoin ⟨⟨X j, isHomogeneous_X _ _⟩, rfl⟩)

variable {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateChartsCover
    (G : Specs.SchemeFoundations.RelativeProj.Gluing P.algebra (projectiveOver P)) :
    (⨆ j, ambientChart G j) = ⊤ := by
  let U := baseOpen k

  have : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Base k)).hom)
  have : IsIso (G.ι.app U) := (G.isPullback U).isIso_snd_of_isIso
  have h (x : (projectiveOver P).left) :
      ∃ j : Fin (n + 1), x ∈ ambientChart G j := by
    obtain ⟨y, rfl⟩ := (G.ι.app U).homeomorph.surjective x
    let v : Fin (n + 1) → P.algebra.ring U.1 := fun j ↦ X j
    let 𝒜 := P.algebra.grading U.1
    have hv : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range v) := by
      letI : GradedRing 𝒜 := inferInstance
      apply (HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr
      intro d hd p hp
      change p ∈ MvPolynomial.idealOfVars (Fin (n + 1)) Γ(Base k, ⊤)
      rw [← pow_one (MvPolynomial.idealOfVars _ _), MvPolynomial.mem_pow_idealOfVars_iff]
      intro m hm
      rw [Finsupp.degree_eq_weight_one]
      exact hd.trans_eq ((show p.IsHomogeneous d from hp)
        (MvPolynomial.mem_support_iff.mp hm)).symm
    have hcover := Proj.iSup_basicOpen_eq_top 𝒜 v hv
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.ge (show y ∈ (⊤ : (P.algebra.chart U).Opens) from trivial))
    exact ⟨j, y, hj, rfl⟩
  exact eq_top_iff.mpr (fun x _ ↦ Opens.mem_iSup.mpr (h x))

theorem existsProjectiveTwist (k : Type u) [Field k] (n : ℕ) :
    ∃ (h : Nonempty (PolynomialPieces (Base k) n)),
      let P := Classical.choice h
      ∃ (G : Specs.SchemeFoundations.RelativeProj.Gluing P.algebra (projectiveOver P)),
        Specs.SchemeFoundations.ProjTwistingLine.gluingModel P.algebra = some G ∧
        Nonempty (Specs.SchemeFoundations.ProjTwistingLine.TwistingData G
          (Specs.SchemeFoundations.ProjTwistingLine.twisting (Base k) P.algebra)) ∧
        (⨆ j, ambientChart G j) = ⊤ := by
  let h := RelativeProjectiveSpace.polynomialPieces (Base k) n
  let P := Classical.choice h
  obtain ⟨_, G, hG, hd⟩ := ProjTwistingLine.construction (Base k) P.algebra
    (polynomialGeneratedInDegreeOne P)
  exact ⟨h, G, hG, hd, coordinateChartsCover G⟩

private theorem standardOpen_isAffineOpen
    (G : Gluing P.algebra (projectiveOver P))
    (a : LocalDegreeOne P.algebra (baseOpen k)) :
    IsAffineOpen (standardOpen G (baseOpen k) a) := by
  let U := baseOpen k
  apply (G.ι.app U).isAffineOpen_iff_of_isOpenImmersion.mpr
  exact Proj.isAffineOpen_basicOpen _ _ a.property Nat.one_pos

theorem chart_isAffineOpen (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (j : Fin (n + 1)) : IsAffineOpen (i ⁻¹ᵁ ambientChart G j) :=
  (standardOpen_isAffineOpen G (coordinate P j)).preimage i

/-- The ambient section `X_l / X_j` on the chart framed by `X_j`. -/
def coordinateRatio (G : Gluing P.algebra (projectiveOver P))
    (j l : Fin (n + 1)) : Γ((projectiveOver P).left, ambientChart G j) :=
  chartRatio G (baseOpen k) (coordinate P j) (coordinate P l)

@[simp]
theorem coordinateRatio_self (G : Gluing P.algebra (projectiveOver P))
    (j : Fin (n + 1)) : coordinateRatio G j j = 1 := by
  let U := baseOpen k
  let f := coordinate P j
  have h : Specs.SchemeFoundations.ProjTwistingLine.ratio (P.algebra.grading U.1)
      f.property f.property = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [Specs.SchemeFoundations.ProjTwistingLine.ratio, Away.val_mk,
      HomogeneousLocalization.val_one, Localization.mk_eq_mk'_apply]
    let y : Submonoid.powers (f : P.algebra.ring U.1) :=
      ⟨f, ⟨1, pow_one _⟩⟩
    simpa only [pow_one, y] using IsLocalization.mk'_self'
      (Localization.Away (f : P.algebra.ring U.1)) (x := y)
  unfold coordinateRatio chartRatio
  change ((G.ι.app U).appIso _).inv (Proj.awayToSection _ _ (Specs.SchemeFoundations.ProjTwistingLine.ratio
    (P.algebra.grading U.1) f.property f.property)) = 1
  rw [h, map_one]
  exact ((G.ι.app U).appIso (Proj.basicOpen (P.algebra.grading U.1) f)).inv.hom.map_one

/-- The relative polynomial Proj over a field is proper over that field. -/
theorem projectiveOver_isProper
    (G : Gluing P.algebra (projectiveOver P)) :
    IsProper (projectiveOver P).hom := by
  let U := baseOpen k
  have : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Base k)).hom)
  have : IsIso (G.ι.app U) := (G.isPullback U).isIso_snd_of_isIso
  let A := P.algebra.ring U.1
  let 𝒜 := P.algebra.grading U.1
  let c := ProjAffineBaseChange.scalarToZero 𝒜
  have hc : Function.Bijective c := P.algebra.zero_bijective U
  have : IsIso (CommRingCat.ofHom c) := (RingEquiv.ofBijective c hc).toCommRingCatIso.isIso_hom
  have : Algebra.FiniteType (𝒜 0) A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    change (C : Γ(Base k, ⊤) →+* MvPolynomial (Fin (n + 1)) Γ(Base k, ⊤)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) (G.ι.app U) _).mp
  have hproper : IsProper (P.algebra.chartBase U ≫ U.1.ι) := by
    change IsProper (((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c)) ≫ U.2.isoSpec.inv) ≫ U.1.ι)
    infer_instance
  exact (congrArg IsProper (G.isPullback U).w).mp hproper

open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates DegreeZero ratios)

set_option backward.isDefEq.respectTransparency false in
theorem chartPresentation_surjective
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (j : Fin (n + 1)) : Function.Surjective (chartPresentation G i j) := by
  let U := baseOpen k
  let R := Γ(Base k, ⊤)
  let 𝒜 := P.algebra.grading U.1
  let f : P.algebra.ring U.1 := X j
  let e : grading R n →+*ᵍ 𝒜 := ⟨RingHom.id _, fun h ↦ h⟩
  let e' : 𝒜 →+*ᵍ grading R n := ⟨RingHom.id _, fun h ↦ h⟩
  have hmap : Function.Surjective (HomogeneousLocalization.Away.map e (X j)) := by
    intro z
    refine ⟨HomogeneousLocalization.Away.map e' f z, ?_⟩
    change Away 𝒜 f at z
    obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective 𝒜 (isHomogeneous_X _ j) z
    rw [Away.map_mk, Away.map_mk]
    rfl
  have hb : Function.Surjective (Proj.awayToSection 𝒜 f) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 f (isHomogeneous_X _ j) Nat.one_pos]
    exact (Proj.basicOpenIsoAway 𝒜 f (isHomogeneous_X _ j) Nat.one_pos).commRingCatIsoToRingEquiv.surjective
  have hc := ((G.ι.app U).appIso (Proj.basicOpen 𝒜 f)).symm.commRingCatIsoToRingEquiv.surjective
  have hi := i.app_surjective _ (standardOpen_isAffineOpen G (coordinate P j))
  exact (((hi.comp hc).comp hb).comp hmap).comp
    ((SchemeFoundations.ProjectiveDehomogenization.ratiosBijective R j).surjective)

set_option backward.isDefEq.respectTransparency false in
private theorem chartPresentation_X
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (j : Fin (n + 1)) (l : {l : Fin (n + 1) // l ≠ j}) :
    chartPresentation G i j (X l) = i.app (ambientChart G j) (coordinateRatio G j l) := by
  let U := baseOpen k
  let R := Γ(Base k, ⊤)
  let 𝒜 := P.algebra.grading U.1
  let e : grading R n →+*ᵍ 𝒜 := ⟨RingHom.id _, fun h ↦ h⟩
  have hr : ratios R j (X l) = Specs.SchemeFoundations.ProjectiveDehomogenization.ratio R j l :=
    MvPolynomial.aeval_X _ l
  let f : P.algebra.ring U.1 := X j
  let b := Proj.awayToSection 𝒜 f
  let c := ((G.ι.app U).appIso (Proj.basicOpen 𝒜 f)).inv
  let h := ((i.app (ambientChart G j)).hom.comp c.hom).comp b.hom
  change h (Away.map e (X j) (ratios R j (X l))) =
    h (Specs.SchemeFoundations.ProjTwistingLine.ratio 𝒜
      (coordinate P j).property (coordinate P l).property)
  rw [hr, Specs.SchemeFoundations.ProjectiveDehomogenization.ratio, Away.map_mk]
  rfl

private def pullbackCoordinate
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (j : Fin (n + 1)) (l : ULift.{u} (Fin (n + 1))) : Γ(Y, i ⁻¹ᵁ ambientChart G j) :=
  i.app (ambientChart G j) (coordinateRatio G j l.down)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackCoordinate_aeval_surjective
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i] (j : Fin (n + 1)) :
    letI := chartAlgebra G i j
    Function.Surjective (MvPolynomial.aeval (R := k) (pullbackCoordinate G i j)) := by
  letI := chartAlgebra G i j
  let h := (MvPolynomial.aeval (R := k) (pullbackCoordinate G i j)).toRingHom
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let ρ := MvPolynomial.rename (R := k)
    (fun l : {l : Fin (n + 1) // l ≠ j} ↦ ULift.up l.1)
  have he : h.comp ρ = (chartPresentation G i j).comp (MvPolynomial.map e.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ρ, MvPolynomial.rename_C, MvPolynomial.map_C, h,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rfl
    · intro l
      simp only [RingHom.comp_apply, ρ, MvPolynomial.rename_X, MvPolynomial.map_X, h,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      exact (chartPresentation_X G i j l).symm
  have hsurj : Function.Surjective ((chartPresentation G i j).comp (MvPolynomial.map e.toRingHom)) :=
    (chartPresentation_surjective G i j).comp (MvPolynomial.map_surjective _ e.surjective)
  intro y
  obtain ⟨p, hp⟩ := hsurj y
  exact ⟨ρ p, (DFunLike.congr_fun he p).trans hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dividing a homogeneous linear form by the chart frame distributes
over its coordinates, with constants interpreted in the degree-zero ring. -/
theorem ratio_linearForm
    (P : PolynomialPieces (Base k) n) (i : Fin (n+1)) (a : Fin (n+1) → k) :
    let U := baseOpen k
    let 𝒜 := P.algebra.grading U.1
    let f := coordinate P i
    Specs.SchemeFoundations.ProjTwistingLine.ratio 𝒜 f.property (linearForm P a).property =
      ∑ j, fromZeroRingHom 𝒜 (Submonoid.powers (f : P.algebra.ring U.1))
        ⟨C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a j)), isHomogeneous_C _ _⟩ *
          Specs.SchemeFoundations.ProjTwistingLine.ratio 𝒜 f.property (coordinate P j).property := by
  intro U 𝒜 f
  apply HomogeneousLocalization.val_injective
  have hsum : ∀ (q : Fin (n+1) → Away 𝒜 (f : P.algebra.ring U.1)),
      (∑ j, q j).val = ∑ j, (q j).val :=
    fun q ↦ map_sum (algebraMap (Away 𝒜 (f : P.algebra.ring U.1))
      (Localization.Away (f : P.algebra.ring U.1))) q _
  rw [hsum]
  simp only [Specs.SchemeFoundations.ProjTwistingLine.ratio,
    Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.linearForm,
    Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coordinate, Away.val_mk,
    HomogeneousLocalization.val_mul, Localization.mk_sum]
  apply Finset.sum_congr rfl
  intro j _
  let b : P.algebra.ring U.1 := C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a j))
  let x : P.algebra.ring U.1 := X j
  let t : Submonoid.powers (f : P.algebra.ring U.1) := ⟨f ^ 1, ⟨1, rfl⟩⟩
  change Localization.mk (b * x) t = Localization.mk b 1 * Localization.mk x t
  rw [Localization.mk_mul, one_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem chartPresentation_C
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (j : Fin (n + 1)) (r : Γ(Base k, ⊤)) :
    let U := baseOpen k
    let 𝒜 := P.algebra.grading U.1
    let f : P.algebra.ring U.1 := X j
    let b := Proj.awayToSection 𝒜 f
    let c := ((G.ι.app U).appIso (Proj.basicOpen 𝒜 f)).inv
    let h := ((i.app (ambientChart G j)).hom.comp c.hom).comp b.hom
    chartPresentation G i j (C r) = h
      (fromZeroRingHom 𝒜 (Submonoid.powers f) ⟨C r, isHomogeneous_C _ _⟩) := by
  intro U 𝒜 f b c h
  let R := Γ(Base k, ⊤)
  let e : grading R n →+*ᵍ 𝒜 := ⟨RingHom.id _, fun h ↦ h⟩
  let a : DegreeZero R j := algebraMap R (DegreeZero R j) r
  change h (Away.map e (X j) (ratios R j (C r))) = _
  rw [show ratios R j (C r) = a from MvPolynomial.aeval_C _ _]
  have ha : a = Away.mk (grading R n) (isHomogeneous_X R j) 0 (C r)
      (by simp) := rfl
  rw [ha, Away.map_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem awayToSection_appLE
    {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {x : A} (hx : x ∈ 𝒜 1)
    (h : ⊤ ≤ (Proj.awayι 𝒜 x hx Nat.one_pos) ⁻¹ᵁ Proj.basicOpen 𝒜 x) :
    Proj.awayToSection 𝒜 x ≫ (Proj.awayι 𝒜 x hx Nat.one_pos).appLE _ _ h =
      (Scheme.ΓSpecIso _).inv := by
  let V := Proj.basicOpen 𝒜 x
  let e := Proj.basicOpenIsoSpec 𝒜 x hx Nat.one_pos
  have hι : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have happ : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 x ≫ V.topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 x
  have he' : e.inv.appTop = e.inv.appLE ⊤ ⊤ (by simp) := by
    unfold Scheme.Hom.appTop Scheme.Hom.appLE
    simp
  change Proj.awayToSection 𝒜 x ≫ (e.inv ≫ V.ι).appLE V ⊤ h = _
  rw [← Scheme.Hom.appLE_comp_appLE e.inv V.ι V ⊤ ⊤ (by simp) (by simp), ← he', hι]
  calc
    _ = (Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ e.inv.appTop := by rw [happ]; simp
    _ = _ := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp

private theorem appLE_top_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (V : X.Opens) :
    f.appLE ⊤ V (by simp) = g.appLE ⊤ V (by simp) := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chartBase_appLE
    (P : PolynomialPieces (Base k) n) (j : Fin (n + 1)) :
    let U := baseOpen k
    let 𝒜 := P.algebra.grading U.1
    let x : P.algebra.ring U.1 := X j
    let γ := CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp
      (ProjAffineBaseChange.scalarToZero 𝒜))
    (P.algebra.chartBase U ≫ U.1.ι).appLE ⊤ (Proj.basicOpen 𝒜 x) (by simp) =
      γ ≫ Proj.awayToSection 𝒜 x := by
  intro U 𝒜 x γ
  let V := Proj.basicOpen 𝒜 x
  have hx : x ∈ 𝒜 1 := (coordinate P j).property
  let m := Proj.awayι 𝒜 x hx Nat.one_pos
  have hm : ⊤ ≤ m ⁻¹ᵁ V := fun z _ =>
    (Proj.opensRange_awayι 𝒜 x hx Nat.one_pos).le ⟨z, rfl⟩
  let t := m.appLE V ⊤ hm
  have ht : Proj.awayToSection 𝒜 x ≫ t = (Scheme.ΓSpecIso _).inv :=
    awayToSection_appLE 𝒜 hx hm
  haveI : IsIso (Proj.awayToSection 𝒜 x ≫ t) := by rw [ht]; infer_instance
  haveI : IsIso (Proj.awayToSection 𝒜 x) := (Proj.basicOpenIsoAway 𝒜 x hx Nat.one_pos).isIso_hom
  haveI : IsIso t := IsIso.of_isIso_comp_left (Proj.awayToSection 𝒜 x) t
  have hcomp : m ≫ (P.algebra.chartBase U ≫ U.1.ι) =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ γ) := by
    rw [RelativeProj.QCGradedAlgebra.chartBase, Category.assoc, ← IsAffineOpen.fromSpec]
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    simp only [ProjAffineBaseChange.structureMap, Category.assoc, ← Spec.map_comp]
    change Proj.awayι 𝒜 x hx Nat.one_pos ≫ Proj.toSpecZero 𝒜 ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        CommRingCat.ofHom (ProjAffineBaseChange.scalarToZero 𝒜)) = _
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  rw [← cancel_mono t, Category.assoc, ht]
  change (P.algebra.chartBase U ≫ U.1.ι).appLE ⊤ V (by simp) ≫ m.appLE V ⊤ hm = _
  rw [Scheme.Hom.appLE_comp_appLE]
  refine (appLE_top_of_eq hcomp ⊤).trans ?_
  have htop {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    unfold Scheme.Hom.appLE Scheme.Hom.appTop
    simp
  rw [htop, ← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv]
  simpa only [Category.assoc] using
    (Scheme.ΓSpecIso_inv_naturality ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ γ)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The coefficients in the dehomogenized chart are pulled back by the
structural morphism of the embedded scheme. -/
theorem chartAlgebra_algebraMap (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)) :
    letI := chartAlgebra G i j
    algebraMap k (ChartRing G i j) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (i ≫ (projectiveOver P).hom).appLE ⊤ (i ⁻¹ᵁ ambientChart G j) (by simp)).hom := by
  letI := chartAlgebra G i j
  let U := baseOpen k
  let 𝒜 := P.algebra.grading U.1
  let x : P.algebra.ring U.1 := X j
  let V := Proj.basicOpen 𝒜 x
  let W := ambientChart G j
  let g : Proj 𝒜 ⟶ (projectiveOver P).left := G.ι.app U
  haveI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (G.ι.app U))
  let f := (projectiveOver P).hom
  let b := Proj.awayToSection 𝒜 x
  let c : Γ((projectiveOver P).left, W) ≅ Γ(Proj 𝒜, V) := g.appIso V
  let γ := CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp
    (ProjAffineBaseChange.scalarToZero 𝒜))
  have hscalar : f.appLE ⊤ W (by simp) = γ ≫ b ≫ c.inv := by
    rw [← cancel_mono c.hom, Category.assoc, Category.assoc, c.inv_hom_id]
    calc
      _ = (g ≫ f).appLE ⊤ V (by simp) := by
        change f.appLE ⊤ W (by simp) ≫ (g.appIso V).hom = _
        rw [g.appIso_hom' V]
        exact Scheme.Hom.appLE_comp_appLE g f ⊤ W V (by simp)
          (g.preimage_image_eq V).ge
      _ = γ ≫ b := (appLE_top_of_eq (G.isPullback U).w.symm V).trans (chartBase_appLE P j)
      _ = _ := congrArg (fun r : CommRingCat.of (Away 𝒜 x) ⟶ Γ(Proj 𝒜, V) ↦ γ ≫ r)
        (Category.comp_id b).symm
  have hi := Scheme.Hom.appLE_comp_appLE i f ⊤ W (i ⁻¹ᵁ W) (by simp) le_rfl
  rw [i.appLE_eq_app, hscalar] at hi
  apply RingHom.ext
  intro r
  let r' := (Scheme.ΓSpecIso (CommRingCat.of k)).inv r
  change chartPresentation G i j (C r') = (i ≫ f).appLE ⊤ (i ⁻¹ᵁ W) (by simp) r'
  rw [← hi, chartPresentation_C]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackLinearForm_eq_sum
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (j : Fin (n + 1)) (a : Fin (n + 1) → k) :
    letI := chartAlgebra G i j
    i.app (ambientChart G j) (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a)) =
      ∑ l, algebraMap k Γ(Y, i ⁻¹ᵁ ambientChart G j) (a l) *
        pullbackCoordinate G i j (ULift.up l) := by
  letI := chartAlgebra G i j
  let U := baseOpen k
  let 𝒜 := P.algebra.grading U.1
  let f : P.algebra.ring U.1 := X j
  let b := Proj.awayToSection 𝒜 f
  let c := ((G.ι.app U).appIso (Proj.basicOpen 𝒜 f)).inv
  let h := ((i.app (ambientChart G j)).hom.comp c.hom).comp b.hom
  change h (ratio 𝒜 (coordinate P j).property (linearForm P a).property) = _
  rw [ratio_linearForm P j a, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul]
  change h (fromZeroRingHom 𝒜 (Submonoid.powers f)
      ⟨C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l)), isHomogeneous_C _ _⟩) *
      h (ratio 𝒜 (coordinate P j).property (coordinate P l).property) =
    chartPresentation G i j (C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) *
      pullbackCoordinate G i j (ULift.up l)
  rw [chartPresentation_C]
  rfl

private theorem coefficientEvaluation_monomial (a : Fin (n + 1) → k)
    (d : Fin (n + 1) →₀ ℕ) (r : k) :
    coefficientEvaluation a (monomial d r) = C (eval a (monomial d r)) * X () ^ d.degree := by
  change eval₂Hom C (fun j ↦ C (a j) * X ()) (monomial d r) = _
  simp only [eval₂Hom_monomial, eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, mul_assoc]

private theorem coefficientEvaluation_homogeneous (a : Fin (n + 1) → k)
    {q : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hq : q.IsHomogeneous m) :
    coefficientEvaluation a q = C (eval a q) * X () ^ m := by
  have heq : ∀ d ∈ q.support, d.degree = m := by
    intro d hd
    rw [Finsupp.degree_eq_weight_one]
    exact hq (MvPolynomial.mem_support_iff.mp hd)
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  calc
    _ = ∑ d ∈ q.support, C (eval a (monomial d (q.coeff d))) * X () ^ m := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [coefficientEvaluation_monomial, heq d hd]
    _ = _ := by
      rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← q.as_sum]

private theorem coefficientPoint_mem_basicOpen_iff (a : Fin (n + 1) → k) (ha : a ≠ 0)
    {q : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hq : q.IsHomogeneous m) :
    coefficientPoint a ha ∈ Proj.basicOpen (grading k n) q ↔ eval a q ≠ 0 := by
  change ¬coefficientEvaluation a q ∈ (⊥ : Ideal (MvPolynomial Unit k)) ↔ _
  rw [Ideal.mem_bot, coefficientEvaluation_homogeneous a hq, mul_eq_zero]
  simp [X_ne_zero]

private def genericCoefficientPoint (k : Type u) [Field k] (n : ℕ) :
    ProjectiveSpectrum (grading k n) where
  asHomogeneousIdeal := ⊥
  isPrime := (inferInstance : (⊥ : Ideal (MvPolynomial (Fin (n + 1)) k)).IsPrime)
  not_irrelevant_le := by
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading k n) Nat.one_pos
      (isHomogeneous_X k (0 : Fin (n + 1))))
    exact X_ne_zero _ (Ideal.mem_bot.mp hm)

/-- A finite family of nonzero homogeneous polynomials can be avoided on
a nonempty open of the coefficient projective space. -/
private theorem existsCoefficientOpen {ι : Type*} [Fintype ι]
    (q : ι → MvPolynomial (Fin (n + 1)) k) (m : ι → ℕ)
    (hq : ∀ i, q i ≠ 0) (hm : ∀ i, (q i).IsHomogeneous (m i)) :
    ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
      ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
        ∀ i, eval a (q i) ≠ 0 := by
  classical
  let Q := ∏ i, q i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i
  have hQM : Q.IsHomogeneous (∑ i, m i) := IsHomogeneous.prod _ _ _ fun i _ ↦ hm i
  refine ⟨Proj.basicOpen (grading k n) Q, ⟨⟨genericCoefficientPoint k n, ?_⟩⟩, ?_⟩
  · change Q ∉ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) k))
    exact fun h ↦ hQ (Ideal.mem_bot.mp h)
  · intro a ha h i
    have hne := (coefficientPoint_mem_basicOpen_iff a ha hQM).mp h
    rw [show Q = ∏ j, q j from rfl, map_prod] at hne
    exact Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)

section Differentials

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- A surjective polynomial presentation generates the cotangent module by
the differentials of the coordinate functions. -/
private theorem spanCoordinateDifferentials (f : ι → A)
    (hf : Function.Surjective (MvPolynomial.aeval (R := K) f)) :
    Submodule.span A (Set.range (fun j ↦ KaehlerDifferential.D K A (f j))) = ⊤ := by
  let W := Submodule.span A (Set.range (fun j ↦ KaehlerDifferential.D K A (f j)))
  change W = ⊤
  apply eq_top_iff.mpr
  rw [← KaehlerDifferential.span_range_derivation K A]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, rfl⟩
  obtain ⟨p, rfl⟩ := hf b
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    exact W.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add]
    exact W.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)) (W.smul_mem _ hp)

/-- If one coordinate equals 1, the value of the form can be prescribed
independently of its differential. -/
private theorem valueAndDifferentialSurjective [Fintype ι] (f : ι → A)
    (hf : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (j : ι) (hj : f j = 1) :
    Function.Surjective (Fintype.linearCombination A (fun j ↦ (f j, KaehlerDifferential.D K A (f j)))) := by
  classical
  let d := Fintype.linearCombination A (fun j ↦ KaehlerDifferential.D K A (f j))
  let v := Fintype.linearCombination A f
  let L := Fintype.linearCombination A (fun j ↦ (f j, KaehlerDifferential.D K A (f j)))
  have hL (a : ι → A) : L a = (v a, d a) := by
    ext <;> simp [L, v, d, Fintype.linearCombination_apply, Prod.fst_sum, Prod.snd_sum]
  have hd : Function.Surjective d :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp
      (spanCoordinateDifferentials f hf)
  rintro ⟨r, w⟩
  obtain ⟨a, ha⟩ := hd w
  refine ⟨a + Pi.single j (r - v a), ?_⟩
  change L _ = _
  rw [map_add, hL, hL, ha]
  simp [v, d, hj, Derivation.map_one_eq_zero]

end Differentials

section Elimination

open Algebra

variable {K A ι η : Type u} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

/-- A linear parametrization over a domain of transcendence degree `d`, with
fewer than `card ι - d` parameters, has a nonzero homogeneous relation over
the ground field. -/
private theorem existsHomogeneousRelation (b : ι → MvPolynomial η A)
    (hb : ∀ i, (b i).IsHomogeneous 1)
    (hsize : trdeg K A + Cardinal.mk η < Cardinal.mk ι) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      MvPolynomial.aeval b q = 0 := by
  classical
  let evalGraded : MvPolynomial.homogeneousSubmodule ι K →+*ᵍ
      MvPolynomial.homogeneousSubmodule η A :=
    ⟨(MvPolynomial.aeval b).toRingHom, fun {m p} hp ↦ by
      change (MvPolynomial.eval₂ (C.comp (algebraMap K A)) b p).IsHomogeneous m
      simpa only [one_mul] using (show p.IsHomogeneous m from hp).eval₂
        (C.comp (algebraMap K A)) b (fun r ↦ MvPolynomial.isHomogeneous_C _ _) hb⟩
  let J := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule η A)).comap evalGraded
  have hJ : J.toIdeal = RingHom.ker (MvPolynomial.aeval b).toRingHom := by
    ext p
    exact Ideal.mem_bot
  have hni : ¬ AlgebraicIndependent K b := by
    intro h
    have hle := h.cardinalMk_le_trdeg
    have ht : trdeg K (MvPolynomial η A) = trdeg K A + Cardinal.mk η := by
      rw [← trdeg_add_eq (A := MvPolynomial η A) K A, MvPolynomial.trdeg_of_isDomain,
        Cardinal.lift_id]
    exact hsize.not_ge (ht ▸ hle)
  have hne : J.toIdeal ≠ ⊥ := by
    intro he
    exact hni (algebraicIndependent_iff_ker_eq_bot.mpr (hJ.symm.trans he))
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ J.toIdeal, p ≠ 0 := by
    by_contra! hn
    exact hne (eq_bot_iff.mpr (fun p hp ↦ Ideal.mem_bot.mpr (hn p hp)))
  obtain ⟨m, hm⟩ : ∃ m, (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) p m :
      MvPolynomial ι K) ≠ 0 := by
    by_contra! h
    apply hp0
    calc
      p = ∑ m ∈ (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) p).support,
          ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) p m) : MvPolynomial ι K) :=
        (DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule ι K) p).symm
      _ = 0 := by simp only [h, Finset.sum_const_zero]
  refine ⟨m, _, hm, (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) p m).2, ?_⟩
  exact RingHom.mem_ker.mp (hJ ▸ J.isHomogeneous m hp)

/-- The relation for a linear parametrization survives every specialization
of the coefficient ring and all choices of the free parameters. -/
private theorem existsHomogeneousRelationForLinearFamily [Fintype η] (v : η → ι → A)
    (hsize : trdeg K A + Cardinal.mk η < Cardinal.mk ι) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      ∀ {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (c : η → B),
        MvPolynomial.aeval (fun j ↦ ∑ l, φ (v l j) * c l) q = 0 := by
  let b (j : ι) : MvPolynomial η A := ∑ l, C (v l j) * X l
  have hb (j : ι) : (b j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun l _ ↦ isHomogeneous_C_mul_X (v l j) l
  obtain ⟨m, q, hq, hqm, heq⟩ := existsHomogeneousRelation (K := K) b hb hsize
  refine ⟨m, q, hq, hqm, ?_⟩
  intro B _ _ φ c
  let g : MvPolynomial η A →ₐ[K] B :=
    { __ := MvPolynomial.eval₂Hom φ.toRingHom c
      commutes' := fun x => by
        change MvPolynomial.eval₂Hom φ.toRingHom c (C (algebraMap K A x)) = algebraMap K B x
        simp }
  have hcomp : g.comp (MvPolynomial.aeval b) =
      MvPolynomial.aeval (fun j ↦ ∑ l, φ (v l j) * c l) := by
    ext j
    simp [g, b]
  rw [← hcomp, AlgHom.comp_apply, heq, map_zero]

end Elimination

section SmallSpan

open Algebra

variable {K A F ι η : Type u} [Field K] [CommRing A] [Algebra K A]
  [Field F] [Algebra K F] [Fintype ι] [Fintype η]

/-- One may compute the dimension of the linear span of a family after an
injective scalar extension. The resulting polynomial identity holds before
extension, so also for specializations where the extension is unavailable. -/
private theorem existsHomogeneousRelationOfSmallSpan (v : η → ι → A)
    (φ : A →ₐ[K] F) (hφ : Function.Injective φ)
    (hsize : trdeg K F + Module.rank F
      (Submodule.span F (Set.range fun l j ↦ φ (v l j))) < Cardinal.mk ι) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      ∀ {B : Type u} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B) (c : η → B),
        MvPolynomial.aeval (fun j ↦ ∑ l, ψ (v l j) * c l) q = 0 := by
  classical
  let W := Submodule.span F (Set.range fun l j ↦ φ (v l j))
  let b := Module.Free.chooseBasis F W
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)
  have hsize' : trdeg K F + Cardinal.mk (Module.Free.ChooseBasisIndex F W) < Cardinal.mk ι := by
    rw [b.mk_eq_rank'']
    exact hsize
  obtain ⟨m, q, hq, hqm, hrel⟩ :=
    existsHomogeneousRelationForLinearFamily (K := K) (fun t ↦ (b t : ι → F)) hsize'
  let w (l : η) : W := ⟨fun j ↦ φ (v l j), Submodule.subset_span ⟨l, rfl⟩⟩
  let f (j : ι) : MvPolynomial η A := ∑ l, C (v l j) * X l
  let f' (j : ι) : MvPolynomial η F := ∑ l, C (φ (v l j)) * X l
  let d (t : Module.Free.ChooseBasisIndex F W) : MvPolynomial η F :=
    ∑ l, C (b.repr (w l) t) * X l
  have hchange (j : ι) : (∑ t, algebraMap F (MvPolynomial η F) ((b t : ι → F) j) * d t) = f' j := by
    have hcoord (l : η) :
        ∑ t, ((b t : ι → F) j) * b.repr (w l) t = φ (v l j) := by
      have eq := congrArg (fun z : W ↦ (z : ι → F) j) (b.sum_repr (w l))
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, w] at eq
      simpa only [mul_comm] using eq
    simp only [d, f', MvPolynomial.algebraMap_eq, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, hcoord]
  have hvanish : aeval f' q = 0 := by
    have h := hrel (Algebra.ofId F (MvPolynomial η F) |>.restrictScalars K) d
    change aeval (fun j : ι ↦ ∑ t, algebraMap F (MvPolynomial η F) ((b t : ι → F) j) * d t) q = 0 at h
    simpa only [hchange] using h
  let Fmap : MvPolynomial η A →ₐ[K] MvPolynomial η F :=
    { __ := MvPolynomial.map φ.toRingHom
      commutes' := fun x => by
        change MvPolynomial.map φ.toRingHom (C (algebraMap K A x)) = C (algebraMap K F x)
        simp }
  have hcomp : Fmap.comp (MvPolynomial.aeval f) = MvPolynomial.aeval f' := by
    ext j
    simp [Fmap, f, f']
  have hf : MvPolynomial.aeval f q = 0 := by
    apply MvPolynomial.map_injective φ.toRingHom hφ
    change Fmap (aeval f q) = Fmap 0
    rw [← AlgHom.comp_apply, hcomp, hvanish, map_zero]
  refine ⟨m, q, hq, hqm, ?_⟩
  intro B _ _ ψ c
  let g : MvPolynomial η A →ₐ[K] B :=
    { __ := MvPolynomial.eval₂Hom ψ.toRingHom c
      commutes' := fun x => by
        change MvPolynomial.eval₂Hom ψ.toRingHom c (C (algebraMap K A x)) = algebraMap K B x
        simp }
  have hcomp' : g.comp (MvPolynomial.aeval f) =
      MvPolynomial.aeval (fun j ↦ ∑ l, ψ (v l j) * c l) := by
    ext j
    simp [g, f]
  rw [← hcomp', AlgHom.comp_apply, hf, map_zero]

end SmallSpan

section Kernel

open Algebra LinearMap
open scoped TensorProduct Cardinal

variable {A B M ι η : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

/-- A coefficient vector mapped from the original coordinate module becomes
the pure tensor of that vector with the unit in the new coefficient ring. -/
theorem coordinateBaseChange_algebraMap (L : (ι → A) →ₗ[A] M) (x : ι → A) :
    coordinateBaseChange (B := B) L (fun j ↦ algebraMap A B (x j)) =
      (1 : B) ⊗ₜ[A] L x := by
  let e := TensorProduct.piScalarRight A B B ι
  have h : e ((1 : B) ⊗ₜ[A] x) = (fun j ↦ algebraMap A B (x j)) := by
    ext j
    simp [e, Algebra.smul_def]
  rw [← h]
  change L.baseChange B (e.symm (e (1 ⊗ₜ[A] x))) = _
  rw [e.symm_apply_apply, LinearMap.baseChange_tmul]

private theorem baseChangeLinearFamily (v : η → ι → A) :
    (TensorProduct.piScalarRight A B B ι).toLinearMap.comp
      (coordinateBaseChange (B := B) (Fintype.linearCombination A v)) =
      Fintype.linearCombination B (fun l j ↦ algebraMap A B (v l j)) := by
  apply LinearMap.pi_ext
  intro l r
  ext j
  simp [Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.coordinateBaseChange,
    smul_eq_mul, Algebra.smul_def, mul_comm]

private theorem baseChangeKernel (L : (ι → A) →ₗ[A] M) (v : η → ι → A)
    (hL : Function.Surjective L) (hv : Function.Exact (Fintype.linearCombination A v) L) :
    (coordinateBaseChange (B := B) L).ker =
      Submodule.span B (Set.range fun l j ↦ algebraMap A B (v l j)) := by
  let Ei := TensorProduct.piScalarRight A B B ι
  let Ej := TensorProduct.piScalarRight A B B η
  let G := Fintype.linearCombination A v
  have hex : Function.Exact (G.baseChange B) (L.baseChange B) := lTensor_exact B hv hL
  rw [← Fintype.range_linearCombination, ← baseChangeLinearFamily (B := B) v]
  ext x
  constructor
  · intro hx
    have hzero : L.baseChange B (Ei.symm x) = 0 := hx
    obtain ⟨p, hp⟩ := (hex (Ei.symm x)).mp hzero
    refine ⟨Ej p, ?_⟩
    change Ei (G.baseChange B (Ej.symm (Ej p))) = x
    rw [Ej.symm_apply_apply, hp, Ei.apply_symm_apply]
  · rintro ⟨p, rfl⟩
    change L.baseChange B (Ei.symm (Ei (G.baseChange B (Ej.symm p)))) = 0
    rw [Ei.symm_apply_apply]
    exact (hex _).mpr ⟨_, rfl⟩

variable {K F : Type u} [Field K] [Algebra K A]
  [Field F] [Algebra K F] [Algebra A F] [IsScalarTower K A F]

/-- A homogeneous polynomial vanishes on every specialization of the kernel
of a surjective linear map if the generic target rank exceeds the
transcendence degree of the generic coefficient field. -/
private theorem existsHomogeneousRelationForKernel (L : (ι → A) →ₗ[A] M)
    (hL : Function.Surjective L) (v : η → ι → A)
    (hv : Function.Exact (Fintype.linearCombination A v) L)
    (hsize : trdeg K F < Module.rank F (F ⊗[A] M))
    (hφ : Function.Injective (algebraMap A F)) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      ∀ {B : Type u} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B),
        letI : Algebra A B := ψ.toRingHom.toAlgebra
        ∀ x : ι → B, coordinateBaseChange (B := B) L x = 0 →
          MvPolynomial.aeval x q = 0 := by
  let φ : A →ₐ[K] F := (Algebra.ofId A F).restrictScalars K
  let LF := coordinateBaseChange (B := F) L
  have hKF := baseChangeKernel (B := F) L v hL hv
  change LF.ker = _ at hKF
  have hLsurj : Function.Surjective LF :=
    (L.baseChange_surjective F hL).comp (TensorProduct.piScalarRight A F F ι).symm.surjective
  have hsum := LF.rank_range_add_rank_ker
  rw [rank_range_of_surjective LF hLsurj, rank_fun', ← Cardinal.mk_fintype] at hsum
  have hker : Module.rank F LF.ker < ℵ₀ := Module.rank_lt_aleph0 F LF.ker
  have hlt := (Cardinal.add_lt_add_iff_of_right_lt_aleph0 hker).mpr hsize
  rw [hsum, hKF] at hlt
  obtain ⟨m, q, hq, hqm, hrel⟩ := existsHomogeneousRelationOfSmallSpan v φ hφ hlt
  refine ⟨m, q, hq, hqm, ?_⟩
  intro B _ _ ψ
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  intro x hx
  have hx' : x ∈ (coordinateBaseChange (B := B) L).ker := hx
  rw [baseChangeKernel L v hL hv, ← Fintype.range_linearCombination] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have hc : Fintype.linearCombination B (fun l j ↦ algebraMap A B (v l j)) c =
      fun j ↦ ∑ l, ψ (v l j) * c l := by
    ext j
    simp [Fintype.linearCombination_apply, RingHom.algebraMap_toAlgebra, mul_comm]
  rw [hc]
  exact hrel ψ c

end Kernel

section Rank

open Algebra
open scoped TensorProduct Cardinal

/-- For a separably generated field extension, the rank of the cotangent
module is the transcendence degree. -/
private theorem rankDifferentialsOfSeparablyGenerated (K F : Type u) [Field K] [Field F]
    [Algebra K F] [Algebra.IsSeparablyGenerated K F] :
    Module.rank F Ω[F⁄K] = trdeg K F := by
  obtain ⟨s, hs, hsep⟩ := (inferInstance : Algebra.IsSeparablyGenerated K F).isSeparable
  let R := MvPolynomial s K
  let L := IntermediateField.adjoin K (Set.range ((↑) : s → F))
  let e := hs.1.aevalEquivField
  letI : Algebra R L := (e.toRingHom.comp (algebraMap R (FractionRing R))).toAlgebra
  let eR : FractionRing R ≃ₐ[R] L :=
    { __ := e.toRingEquiv
      commutes' := fun _ ↦ rfl }
  let : IsFractionRing R L := IsFractionRing.of_algEquiv eR
  letI : Algebra R F := ((algebraMap L F).comp (algebraMap R L)).toAlgebra
  let : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K L a = e (algebraMap R (FractionRing R) (algebraMap K R a))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  let : IsScalarTower R L F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower K R F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K F a = algebraMap L F (algebraMap R L (algebraMap K R a))
    rw [← IsScalarTower.algebraMap_apply K R L, ← IsScalarTower.algebraMap_apply K L F]
  let : Algebra.FormallyEtale R L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let : Algebra.IsSeparable L F := by
    exact (congrArg (fun t : Set F ↦ Algebra.IsSeparable (IntermediateField.adjoin K t) F)
      (Subtype.range_coe : Set.range ((↑) : s → F) = s)).mpr hsep
  let : Algebra.FormallyEtale L F := Algebra.FormallyEtale.of_isSeparable L F
  let : Algebra.FormallyEtale R F := Algebra.FormallyEtale.comp R L F
  calc
    Module.rank F Ω[F⁄K] = Module.rank F (F ⊗[R] Ω[R⁄K]) :=
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R F).rank_eq.symm
    _ = Module.rank R Ω[R⁄K] := by rw [Module.rank_baseChange, Cardinal.lift_id]
    _ = Cardinal.mk s := (KaehlerDifferential.mvPolynomialBasis K s).mk_eq_rank''.symm
    _ = trdeg K F := hs.cardinalMk_eq_trdeg

/-- Generic value and differentials have rank one greater than the dimension
in the smooth finite-type setting over a perfect field. -/
private theorem rankValueAndDifferentialsAtFractionRing (K A F : Type u) [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Field F] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F] :
    Module.rank F (F ⊗[A] (A × Ω[A⁄K])) = 1 + trdeg K F := by
  let : Algebra.EssFiniteType A F := Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors A)
  let : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K A F
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  rw [(TensorProduct.prodRight A F F A Ω[A⁄K]).rank_eq, rank_prod']
  rw [(TensorProduct.AlgebraTensorModule.rid A F F).rank_eq]
  rw [(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A F).rank_eq,
    rankDifferentialsOfSeparablyGenerated K F, Module.rank_self]

end Rank

section AffineAvoidance

open Algebra
open scoped TensorProduct

variable {K A F ι : Type u} [Field K] [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Algebra K A] [Field F] [Algebra K F] [Algebra A F] [IsScalarTower K A F]
  [Fintype ι] [DecidableEq ι]

/-- Affine avoidance for the value-and-differential condition. The rank
comparison here is made over the generic coefficient field, and the
conclusion applies even at specializations that do not extend to that field. -/
private theorem existsAffineAvoidancePolynomial (f : ι → A)
    (hf : Function.Surjective (MvPolynomial.aeval (R := K) f)) (j : ι) (hj : f j = 1)
    (hsize : trdeg K F < Module.rank F (F ⊗[A] (A × Ω[A⁄K])))
    (hφ : Function.Injective (algebraMap A F)) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      ∀ {B : Type u} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B),
        letI : Algebra A B := ψ.toRingHom.toAlgebra
        ∀ x : ι → B, MvPolynomial.aeval x q ≠ 0 →
          coordinateBaseChange (B := B)
            (Fintype.linearCombination A (fun j ↦ (f j, KaehlerDifferential.D K A (f j)))) x ≠ 0 := by
  classical
  let L := Fintype.linearCombination A (fun j ↦ (f j, KaehlerDifferential.D K A (f j)))
  have hL : Function.Surjective L := valueAndDifferentialSurjective f hf j hj
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian L.ker
  let v : ↥(s : Set (ι → A)) → ι → A := Subtype.val
  have hv : Function.Exact (Fintype.linearCombination A v) L := by
    rw [LinearMap.exact_iff, Fintype.range_linearCombination, hs.symm]
    congr
    exact Subtype.range_coe.symm
  obtain ⟨m, q, hq, hqm, hrel⟩ := existsHomogeneousRelationForKernel L hL v hv hsize hφ
  refine ⟨m, q, hq, hqm, ?_⟩
  intro B _ _ ψ
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  intro x hx h
  exact hx (hrel ψ x h)

/-- On a finite-type domain over a perfect field, the generic target rank
required for affine avoidance equals one plus the transcendence degree. -/
private theorem existsAffineAvoidancePolynomialOverPerfectField [PerfectField K]
    [Algebra.FiniteType K A] [IsFractionRing A F] {d : ℕ}
    (hd : trdeg K F = (d : Cardinal)) (f : ι → A)
    (hf : Function.Surjective (MvPolynomial.aeval (R := K) f)) (j : ι) (hj : f j = 1) :
    ∃ (m : ℕ) (q : MvPolynomial ι K), q ≠ 0 ∧ q.IsHomogeneous m ∧
      ∀ {B : Type u} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B),
        letI : Algebra A B := ψ.toRingHom.toAlgebra
        ∀ x : ι → B, MvPolynomial.aeval x q ≠ 0 →
          coordinateBaseChange (B := B)
            (Fintype.linearCombination A (fun j ↦ (f j, KaehlerDifferential.D K A (f j)))) x ≠ 0 := by
  apply existsAffineAvoidancePolynomial (F := F) f hf j hj _ (IsFractionRing.injective A F)
  rw [rankValueAndDifferentialsAtFractionRing K A F, hd]
  exact_mod_cast (show d < 1 + d by omega)

/-- A single nonempty projective open avoids the bad jets for a finite
family of nonempty affine charts with polynomial coordinate presentations. -/
theorem existsOpenAvoidingAffineJets {k : Type u} [Field k] [PerfectField k] {n : ℕ}
    {T : Type v} [Fintype T]
    (R : T → Type u) [∀ t, CommRing (R t)] [∀ t, IsDomain (R t)]
    [∀ t, Algebra k (R t)] [∀ t, Algebra.FiniteType k (R t)]
    (f : ∀ t, ULift.{u} (Fin (n + 1)) → R t)
    (hf : ∀ t, Function.Surjective (MvPolynomial.aeval (R := k) (f t)))
    (j : T → Fin (n + 1)) (hj : ∀ t, f t (ULift.up (j t)) = 1)
    (hd : ∀ t, trdeg k (FractionRing (R t)) = (2 : Cardinal)) :
    ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
      ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
        ∀ t (ψ : R t →ₐ[k] k),
          letI : Algebra (R t) k := ψ.toRingHom.toAlgebra
          coordinateBaseChange (B := k) (Fintype.linearCombination (R t)
            (fun l ↦ (f t l, KaehlerDifferential.D k (R t) (f t l)))) (a ∘ ULift.down) ≠ 0 := by
  classical
  letI : ∀ t, IsNoetherianRing (R t) := fun t ↦ Algebra.FiniteType.isNoetherianRing k (R t)
  have chartRelation (t : T) := existsAffineAvoidancePolynomialOverPerfectField
    (A := R t) (F := FractionRing (R t)) (hd t) (f t) (hf t) (ULift.up (j t)) (hj t)
  choose m q hq hqm hrel using chartRelation
  let e := MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ _)
  have hQ (t : T) : e (q t) ≠ 0 := fun hz ↦ hq t (e.injective (hz.trans (map_zero e).symm))
  have hQM (t : T) : (e (q t)).IsHomogeneous (m t) := (hqm t).rename_isHomogeneous
  obtain ⟨O, hO, h⟩ := existsCoefficientOpen (fun t ↦ e (q t)) m hQ hQM
  refine ⟨O, hO, ?_⟩
  intro a ha hmem t ψ
  have hne := h a ha hmem t
  change eval a (MvPolynomial.rename ULift.down (q t)) ≠ 0 at hne
  rw [MvPolynomial.eval_rename] at hne
  exact hrel t ψ (a ∘ ULift.down) hne

end AffineAvoidance

section Surface

open Algebra
open scoped Cardinal TensorProduct

private theorem chart_finiteType (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (j : Fin (n + 1)) :
    letI := chartAlgebra G i j
    Algebra.FiniteType k (ChartRing G i j) := by
  letI := chartAlgebra G i j
  exact Algebra.FiniteType.of_surjective (MvPolynomial.aeval (pullbackCoordinate G i j))
    (pullbackCoordinate_aeval_surjective G i j)

private theorem chart_dimension (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (hd : topologicalKrullDim Y = (2 : WithBot ℕ∞))
    (j : Fin (n + 1)) [Nonempty (i ⁻¹ᵁ ambientChart G j)] :
    ringKrullDim (ChartRing G i j) = (2 : WithBot ℕ∞) := by
  haveI : IsProper (projectiveOver P).hom := projectiveOver_isProper G
  let f := i ≫ (projectiveOver P).hom
  haveI : LocallyOfFiniteType f := inferInstanceAs
    (LocallyOfFiniteType (i ≫ (projectiveOver P).hom))
  haveI : QuasiCompact f := inferInstanceAs (QuasiCompact (i ≫ (projectiveOver P).hom))
  let U := i ⁻¹ᵁ ambientChart G j
  let e := (chart_isAffineOpen G i j).isoSpec
  have h := IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph
  change topologicalKrullDim U = topologicalKrullDim (PrimeSpectrum (ChartRing G i j)) at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  exact h.symm.trans ((IntegralSchemeDimension.open_dimension k Y f U).trans hd)

private theorem fieldTrdeg_of_dimension_two {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hd : ringKrullDim A = (2 : WithBot ℕ∞)) :
    trdeg k (FractionRing A) = (2 : Cardinal) := by
  have h := (AffineDimensionHeight.domain_dimension k A).symm.trans hd
  change ((trdeg k (FractionRing A)).toENat : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) at h
  exact Cardinal.toENat_eq_natCast.mp (WithBot.coe_inj.mp h)

set_option maxHeartbeats 1600000 in
private theorem existsChartJetsOpen [IsAlgClosed k]
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (hd : topologicalKrullDim Y = (2 : WithBot ℕ∞)) :
    ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
      ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
        ∀ (j : Fin (n + 1)), Nonempty (i ⁻¹ᵁ ambientChart G j) →
          let A := ChartRing G i j
          letI := chartAlgebra G i j
          ∀ ψ : A →ₐ[k] k,
            letI : Algebra A k := ψ.toRingHom.toAlgebra
            coordinateBaseChange (B := k) (Fintype.linearCombination A
              (fun l ↦ (pullbackCoordinate G i j l,
                KaehlerDifferential.D k A (pullbackCoordinate G i j l))))
              (a ∘ ULift.down) ≠ 0 := by
  classical
  let T := {j : Fin (n + 1) // Nonempty (i ⁻¹ᵁ ambientChart G j)}
  letI instT : Fintype T := Subtype.fintype _
  let R (t : T) : Type u := ChartRing G i t.1
  letI instR : ∀ t : T, CommRing (R t) := fun t ↦ inferInstanceAs (CommRing (ChartRing G i t.1))
  letI instDom : ∀ t : T, IsDomain (R t) := fun t ↦
    letI := t.2
    IsIntegral.component_integral (i ⁻¹ᵁ ambientChart G t.1)
  letI instAlg : ∀ t : T, Algebra k (R t) := fun t ↦ chartAlgebra G i t.1
  letI instFT : ∀ t : T, Algebra.FiniteType k (R t) := fun t ↦ chart_finiteType G i t.1
  let f (t : T) := pullbackCoordinate G i t.1
  have hsurj (t : T) : Function.Surjective (MvPolynomial.aeval (R := k) (f t)) :=
    pullbackCoordinate_aeval_surjective G i t.1
  have hone (t : T) : f t (ULift.up t.1) = 1 := by
    change i.app (ambientChart G t.1) (coordinateRatio G t.1 t.1) = 1
    rw [coordinateRatio_self, map_one]
  have htrdeg (t : T) : trdeg k (FractionRing (R t)) = (2 : Cardinal) := by
    letI := t.2
    exact fieldTrdeg_of_dimension_two (chart_dimension G i hd t.1)
  obtain ⟨O, hO, hjet⟩ := @existsOpenAvoidingAffineJets k _ _ n T instT R instR instDom
    instAlg instFT f hsurj (fun t ↦ t.1) hone htrdeg
  exact ⟨O, hO, fun a ha hmem j hj ψ ↦ hjet a ha hmem ⟨j, hj⟩ ψ⟩

/-- The jet applied to ground-field coefficients is the first jet of their
linear combination. -/
private theorem linearCombination_jet {A ι : Type u} [CommRing A] [Algebra k A] [Fintype ι]
    (f : ι → A) (a : ι → k) :
    let s := ∑ l, algebraMap k A (a l) * f l
    Fintype.linearCombination A (fun l ↦ (f l, KaehlerDifferential.D k A (f l)))
      (fun l ↦ algebraMap k A (a l)) = (s, KaehlerDifferential.D k A s) := by
  intro s
  ext
  · simp [Fintype.linearCombination_apply, Prod.fst_sum, s, Algebra.smul_def]
  · simp only [Fintype.linearCombination_apply, Prod.snd_sum, Prod.smul_snd, s, map_sum,
      Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]

private theorem residueDifferential_ne_zero {A ι : Type u} [CommRing A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] (f : ι → A) (a : ι → k) (s : A)
    (hs : s = ∑ l, algebraMap k A (a l) * f l) (ψ : A →ₐ[k] k) :
    letI : Algebra A k := ψ.toRingHom.toAlgebra
    coordinateBaseChange (B := k) (Fintype.linearCombination A
      (fun l ↦ (f l, KaehlerDifferential.D k A (f l)))) a ≠ 0 →
    ψ s = 0 → (1 : k) ⊗ₜ[A] KaehlerDifferential.D k A s ≠ 0 := by
  letI : Algebra A k := ψ.toRingHom.toAlgebra
  intro hjet hvalue hd
  let e := TensorProduct.prodRight A k k A Ω[A⁄k]
  apply hjet
  have hcoeff : a = fun l ↦ algebraMap A k (algebraMap k A (a l)) :=
    funext fun l ↦ (ψ.commutes (a l)).symm
  conv_lhs => rw [hcoeff]
  rw [coordinateBaseChange_algebraMap, linearCombination_jet, ← hs]
  apply e.injective
  rw [show e ((1 : k) ⊗ₜ[A] (s, KaehlerDifferential.D k A s)) =
    ((1 : k) ⊗ₜ[A] s, (1 : k) ⊗ₜ[A] KaehlerDifferential.D k A s) from rfl,
    map_zero, hd]
  have hz : (1 : k) ⊗ₜ[A] s = 0 := by
    apply (TensorProduct.AlgebraTensorModule.rid A k k).injective
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, map_zero]
    change ψ s * 1 = 0
    rw [hvalue, zero_mul]
  rw [hz]
  rfl

set_option maxHeartbeats 800000 in
theorem existsSurfaceAvoidanceOpen :
    Specs.SchemeFoundations.SurfaceHyperplaneAvoidance.existsSurfaceAvoidanceOpenType.{u} := by
  classical
  intro k _ _ n P G Y _ i _ hd
  obtain ⟨O, hO, hjet⟩ := existsChartJetsOpen G i hd
  refine ⟨O, hO, fun j hj ↦ ?_, ?_⟩
  · letI := hj
    exact ⟨chart_finiteType G i j, chart_dimension G i hd j⟩
  intro a ha hmem j hj
  letI := hj
  let A := ChartRing G i j
  letI := chartAlgebra G i j
  letI : Algebra.FiniteType k A := chart_finiteType G i j
  let s : A := i.appLE (ambientChart G j) _ le_rfl
    (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a))
  have hs : s = ∑ l, algebraMap k A ((a ∘ ULift.down) l) * pullbackCoordinate G i j l := by
    dsimp only [s]
    rw [i.appLE_eq_app]
    exact (pullbackLinearForm_eq_sum G i j a).trans
      (Equiv.ulift.symm.sum_comp
        (fun l ↦ algebraMap k A ((a ∘ ULift.down) l) * pullbackCoordinate G i j l))
  have htrans (ψ : A →ₐ[k] k) :
      ψ s = 0 → letI : Algebra A k := ψ.toRingHom.toAlgebra
      (1 : k) ⊗ₜ[A] KaehlerDifferential.D k A s ≠ 0 :=
    fun hv ↦ residueDifferential_ne_zero (pullbackCoordinate G i j) (a ∘ ULift.down)
      s hs ψ (hjet a ha hmem j hj ψ) hv
  refine ⟨?_, htrans⟩
  intro hz
  change s = 0 at hz
  haveI : IsDomain A := IsIntegral.component_integral (i ⁻¹ᵁ ambientChart G j)
  haveI : Nontrivial A := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    (WeakNullstellensatz.maximal_quotient_algebraMap_bijective k A m hm)
  let ψ : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  letI : Algebra A k := ψ.toRingHom.toAlgebra
  exact htrans ψ (by rw [hz, map_zero]) (by rw [hz, map_zero, TensorProduct.tmul_zero])

end Surface

end

end SchemeFoundations.SurfaceHyperplaneAvoidance
