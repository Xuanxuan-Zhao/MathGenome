import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalProjectiveLineGluing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GluedAffineLines
import Batteries.Tactic.OpenPrivate

/-! Identification of two affine charts with reciprocal parameters. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace SchemeFoundations.ExceptionalProjectiveLineGluing

open Specs.SchemeFoundations.ExceptionalProjectiveLineGluing
open Specs.SchemeFoundations.GluedAffineLines (affineLine puncturedOpen laurentSpectrum)
open Specs.SchemeFoundations.RelativeProjectiveSpace (lineIndex projectiveSpace)
open GluedAffineLines (punctureInclusion overlapIso puncture_range)
open RelativeProjectiveSpace (projectiveLine projectiveLine_reciprocal)

open private isPushout_of_openCover_pair lineBase line_hom_ext puncture_coord
  inversionPuncture_coord inversionPuncture_over lineChart_appLE lineChart_oppPreimage appLE_of_hom_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

noncomputable section

private abbrev polynomialCoordinate (k : Type u) [Field k] : Γ(affineLine k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X

private abbrev secondPuncture (k : Type u) [Field k] :
    laurentSpectrum k ⟶ affineLine k :=
  (overlapIso k .inversion).hom ≫ punctureInclusion k

private theorem pullChartCoordinate {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : X ⟶ affineLine k) {j : affineLine k ⟶ Y} {m : X ⟶ Y}
    (hm : q ≫ j = m) {U : Y.Opens} (s : Γ(Y, U))
    (hj : ⊤ ≤ j ⁻¹ᵁ U) (hc : j.appLE U ⊤ hj s = polynomialCoordinate k)
    (h : ⊤ ≤ m ⁻¹ᵁ U) :
    m.appLE U ⊤ h s = q.appTop (polynomialCoordinate k) := by
  subst m
  have H := Scheme.Hom.appLE_comp_appLE q j U ⊤ ⊤ hj (by simp)
  have htop : q.appLE ⊤ ⊤ (by simp) = q.appTop := by
    exact q.appLE_eq_app
  rw [htop] at H
  rw [← H, CommRingCat.comp_apply, hc]

/-- The genuine chart intersection has the same maps to the two affine
lines as the Laurent spectrum with inversion on its second leg. -/
private theorem inversionPullback {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k))
    (j : Bool → (affineLine k ⟶ Y)) [∀ b, IsOpenImmersion (j b)]
    (U : Bool → Y.Opens) (range : ∀ b, (j b).opensRange = U b)
    (over : ∀ b, j b ≫ p = lineBase k)
    (left : j false ⁻¹ᵁ U true = puncturedOpen k)
    (right : j true ⁻¹ᵁ U false = puncturedOpen k)
    (s : ∀ b, Γ(Y, U b))
    (coord : ∀ b (h : ⊤ ≤ j b ⁻¹ᵁ U b), (j b).appLE (U b) ⊤ h (s b) =
      polynomialCoordinate k)
    (reciprocal :
      Y.presheaf.map (homOfLE (inf_le_right : U false ⊓ U true ≤ U true)).op (s true) *
      Y.presheaf.map (homOfLE (inf_le_left : U false ⊓ U true ≤ U false)).op (s false) = 1) :
    IsPullback (punctureInclusion k) (secondPuncture k) (j false) (j true) := by
  let m := punctureInclusion k ≫ j false
  have r₀ : (punctureInclusion k).opensRange = puncturedOpen k := Opens.ext (puncture_range k)
  have r₁ : (secondPuncture k).opensRange = puncturedOpen k :=
    (Scheme.Hom.opensRange_comp_of_isIso _ _).trans r₀
  have h₀ : ⊤ ≤ m ⁻¹ᵁ U false := fun x _ => (range false).le ⟨punctureInclusion k x, rfl⟩
  have h₁ : ⊤ ≤ m ⁻¹ᵁ U true := fun x _ =>
    left.ge (r₀.le ⟨x, rfl⟩)
  have hR : Set.range m ⊆ Set.range (j true) := by
    rintro y ⟨x, rfl⟩
    exact (range true).ge (h₁ (show x ∈ (⊤ : (laurentSpectrum k).Opens) from trivial))
  let v := IsOpenImmersion.lift (j true) m hR
  have hv : v ≫ j true = m := IsOpenImmersion.lift_fac _ _ _
  have hvbase : v ≫ lineBase k = secondPuncture k ≫ lineBase k := by
    calc
      _ = (v ≫ j true) ≫ p := by rw [Category.assoc, over true]
      _ = punctureInclusion k ≫ lineBase k := by
        rw [hv]
        change (punctureInclusion k ≫ j false) ≫ p = _
        rw [Category.assoc, over false]
      _ = _ := by
        simpa only [secondPuncture, Category.assoc] using (inversionPuncture_over k).symm
  have hvcoord : v.appTop (polynomialCoordinate k) =
      (secondPuncture k).appTop (polynomialCoordinate k) := by
    let W := U false ⊓ U true
    have hW : ⊤ ≤ m ⁻¹ᵁ W := le_inf h₀ h₁
    have pullRestriction (b : Bool) (le : W ≤ U b) :
        m.appLE W ⊤ hW (Y.presheaf.map (homOfLE le).op (s b)) =
          m.appLE (U b) ⊤ (hW.trans (m.preimage_mono le)) (s b) :=
      congrArg (fun f : Γ(Y, U b) ⟶ Γ(laurentSpectrum k, ⊤) => f (s b))
        (m.map_appLE hW (homOfLE le).op)
    have e := congrArg (m.appLE W ⊤ hW) reciprocal
    simp only [map_mul, map_one] at e
    rw [pullRestriction true inf_le_right, pullRestriction false inf_le_left] at e
    rw [pullChartCoordinate v hv _ (by simp [← range]) (coord true _) h₁,
      pullChartCoordinate (punctureInclusion k) rfl _ (by simp [← range]) (coord false _) h₀,
      puncture_coord] at e
    rw [inversionPuncture_coord]
    let monomial (n : ℤ) :=
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T n)
    have hinv : monomial 1 * monomial (-1) = 1 := by
      dsimp [monomial]
      rw [← map_mul, ← LaurentPolynomial.T_add]
      norm_num [LaurentPolynomial.T_zero]
    change v.appTop (polynomialCoordinate k) * monomial 1 = 1 at e
    calc
      _ = v.appTop (polynomialCoordinate k) * monomial 1 * monomial (-1) := by
        rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [e, one_mul]
  have comm : m = secondPuncture k ≫ j true := hv.symm.trans
    (congrArg (fun w => w ≫ j true) (line_hom_ext hvbase hvcoord))
  exact IsOpenImmersion.isPullback _ _ _ _ comm.symm (by rw [range false, right, r₁])

/-- Match the given affine charts and their coordinates with the chosen
standard projective charts over the field. -/
theorem twoChartProjectiveLine : TwoChartProjectiveLineStatement.{u} := by
  intro k _ T p j hj over cover U inter s coord reciprocal C
  have left : j false ⁻¹ᵁ U true = puncturedOpen k := by
    simpa [U, Scheme.Hom.preimage_inf] using inter false
  have right : j true ⁻¹ᵁ U false = puncturedOpen k := by
    simpa [U, Scheme.Hom.preimage_inf] using inter true
  have hT := isPushout_of_openCover_pair
    (inversionPullback p j U (fun _ => rfl) over left right s (fun b _ => coord b) reciprocal) cover
  obtain ⟨_, charts⟩ := projectiveLine k C
  choose a _ aOver aCoord using charts
  let P := projectiveSpace (Spec (CommRingCat.of k)) 1
  let J (b : Bool) := (a b).hom ≫ (C.opens (lineIndex b)).ι
  letI (b : Bool) : IsOpenImmersion (J b) := IsOpenImmersion.comp _ _
  have range (b : Bool) : (J b).opensRange = C.opens (lineIndex b) := by
    simp [J, Scheme.Hom.opensRange_comp_of_isIso]
  have coverP (x : P.left) : x ∈ Set.range (J false) ∨ x ∈ Set.range (J true) := by
    have hx : x ∈ ⨆ i : Fin 2, C.opens i := C.cover.ge trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    fin_cases i
    · exact .inl ((range false).ge hi)
    · exact .inr ((range true).ge hi)
  have coordP := fun b => lineChart_appLE C b (a b) (aCoord b)
  have hP := isPushout_of_openCover_pair
    (inversionPullback P.hom J (fun b => C.opens (lineIndex b)) range aOver
      (lineChart_oppPreimage C false (a false) (aCoord false))
      (lineChart_oppPreimage C true (a true) (aCoord true))
      (fun b => C.coord (lineIndex b) (lineIndex (!b))) coordP
      (projectiveLine_reciprocal _ C)) coverP
  let e := hT.isoIsPushout _ _ hP
  have he (b : Bool) : j b ≫ e.hom = J b := by
    cases b
    · exact IsPushout.inl_isoIsPushout_hom _ _ hT hP
    · exact IsPushout.inr_isoIsPushout_hom _ _ hT hP
  have heOver (b : Bool) : j b ≫ (e.hom ≫ P.hom) = j b ≫ p := by
    rw [← Category.assoc, he]
    exact (aOver b).trans (over b).symm
  refine ⟨e, hT.hom_ext (heOver false) (heOver true), fun b => ⟨?_, ?_⟩⟩
  · apply Opens.ext
    exact (congrArg (fun f : affineLine k ⟶ P.left => Set.range f) (he b)).trans
      (congrArg (fun O : P.left.Opens => (O : Set P.left)) (range b))
  · intro h
    have hJ : ⊤ ≤ J b ⁻¹ᵁ C.opens (lineIndex b) := by
      rw [← range b, Scheme.Hom.preimage_opensRange]
    rw [appLE_of_hom_eq (he b) h hJ]
    exact coordP b hJ

end

end SchemeFoundations.ExceptionalProjectiveLineGluing
