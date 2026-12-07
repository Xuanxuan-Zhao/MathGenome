import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open LinearAlgebraicGroups.Specs.OrderedCechComparison hiding differential
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology
open scoped AlgebraicGeometry Polynomial

universe u

namespace SchemeFoundations.ProjectiveLineDifferentialCohomology

set_option backward.isDefEq.respectTransparency false

private abbrev inversePolynomials (k : Type u) [Field k] := lineFunctionRestriction k 1

private abbrev inverseForms (k : Type u) [Field k] := lineFormRestriction k 1

private abbrev chartFormImage (k : Type u) [Field k] :=
  LinearMap.range (lineFormRestriction k 0) ⊔ LinearMap.range (lineFormRestriction k 1)

section Coordinates
private abbrev fieldSpec (k : Type u) [Field k] := base k
private abbrev line (k : Type u) [Field k] := projectiveSpace (fieldSpec k) 1

variable {k : Type u} [Field k] (C : StandardCharts (fieldSpec k) 1)

private abbrev overlap := lineOverlap C
private abbrev forms := relativeDifferentials (line k).hom

private abbrev restrictRing {W U : (line k).left.Opens} (h : W ≤ U) :
    Γ((line k).left, U) →+* Γ((line k).left, W) :=
  ((line k).left.presheaf.map (homOfLE h).op).hom

private abbrev restrictForm {W U : (line k).left.Opens} (h : W ≤ U) :
    localSections (X := line k) (forms (k := k)) U →ₗ[k]
      localSections (X := line k) (forms (k := k)) W :=
  (localRestriction (X := line k) (forms (k := k)) (homOfLE h)).hom

private def differential (W : (line k).left.Opens) (b : Γ((line k).left, W)) :
    Γ(forms (k := k), W) :=
  (relativeDifferential (line k).hom).d b

private structure RingCoordinates where
  rU : Γ((line k).left, C.opens 0) ≃+* Polynomial k
  rV : Γ((line k).left, C.opens 1) ≃+* Polynomial k
  rW : Γ((line k).left, overlap C) ≃+* LaurentPolynomial k
  g : (Γ((line k).left, overlap C))ˣ
  coordU : rU (C.coord 0 1) = Polynomial.X
  coordV : rV (C.coord 1 0) = Polynomial.X
  baseU (b : k) : rU (groundRingHomOpen (line k) (C.opens 0) b) = Polynomial.C b
  baseV (b : k) : rV (groundRingHomOpen (line k) (C.opens 1) b) = Polynomial.C b
  baseW (b : k) : rW (groundRingHomOpen (line k) (overlap C) b) = LaurentPolynomial.C b
  restrictU (b : Γ((line k).left, C.opens 0)) :
    rW (restrictRing inf_le_left b) = Polynomial.toLaurent (rU b)
  restrictV (b : Γ((line k).left, C.opens 1)) :
    rW (restrictRing inf_le_right b) = inversePolynomials k (rV b)
  unit_val : ↑g = restrictRing (inf_le_left : overlap C ≤ C.opens 0) (C.coord 0 1)

private structure FormCoordinates (R : RingCoordinates C) where
  aU : localSections (X := line k) (forms (k := k)) (C.opens 0) ≃ₗ[k] Polynomial k
  aV : localSections (X := line k) (forms (k := k)) (C.opens 1) ≃ₗ[k] Polynomial k
  aW : localSections (X := line k) (forms (k := k)) (overlap C) ≃ₗ[k] LaurentPolynomial k
  basisU (b : Γ((line k).left, C.opens 0)) :
    aU (b • differential (C.opens 0) (C.coord 0 1)) = R.rU b
  basisV (b : Γ((line k).left, C.opens 1)) :
    aV (b • differential (C.opens 1) (C.coord 1 0)) = R.rV b
  basisW (b : Γ((line k).left, overlap C)) :
    aW (b • differential (overlap C) ↑R.g) = R.rW b
  restrictU (v : localSections (X := line k) (forms (k := k)) (C.opens 0)) :
    aW (restrictForm inf_le_left v) = Polynomial.toLaurent (aU v)
  restrictV (v : localSections (X := line k) (forms (k := k)) (C.opens 1)) :
    aW (restrictForm inf_le_right v) = inverseForms k (aV v)
  inverseDifferential :
    aW (differential (overlap C) ↑(R.g⁻¹)) = -LaurentPolynomial.T (-2)
  inverseLogarithmicDifferential :
    aW ((↑R.g : Γ((line k).left, overlap C)) • differential (overlap C) ↑(R.g⁻¹)) =
      -LaurentPolynomial.T (-1)

end Coordinates

section Residue

open LaurentPolynomial

variable (k : Type u) [Field k]

private lemma toLaurent_monomial (n : ℕ) (a : k) :
    Polynomial.toLaurent (Polynomial.monomial n a) = C a * T (n : ℤ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow]

private lemma inverseForms_monomial (n : ℕ) (a : k) :
    inverseForms k (Polynomial.monomial n a) = C (-a) * T (-(n : ℤ) - 2) := by
  change -T (-2) * invert (Polynomial.toLaurent (Polynomial.monomial n a)) = _
  rw [neg_mul, toLaurent_monomial, map_mul, invert_C, invert_T, ← mul_assoc, mul_comm (T (-2)),
    mul_T_assoc, ← neg_mul, ← map_neg]
  congr 2
  omega

private lemma residue_monomial (n : ℤ) (a : k) :
    Specs.SchemeFoundations.DifferentialChernClasses.laurentResidue k (C a * T n) =
      if (-1 : ℤ) = n then a else 0 := by
  rw [← single_eq_C_mul_T]
  change (AddMonoidAlgebra.single n a : LaurentPolynomial k).coeff (-1) = _
  exact (Finsupp.single_apply : Finsupp.single n a (-1) = _).trans (by simp only [eq_comm (a := n)])

private theorem residue_kernel : ∀ (k : Type u) [Field k],
    (laurentResidue k).ker = chartFormImage k ∧ laurentResidue k (T (-1)) = 1 := by
  intro k _
  let r := Specs.SchemeFoundations.DifferentialChernClasses.laurentResidue k
  let P := lineFormRestriction k 0
  let Q := inverseForms k
  have hP : P.range ≤ r.ker := by
    rintro _ ⟨f, rfl⟩
    change r (P f) = 0
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | monomial n a =>
      change r (Polynomial.toLaurent (Polynomial.monomial n a)) = 0
      rw [toLaurent_monomial, residue_monomial]
      exact ite_eq_right (by omega)
  have hQ : Q.range ≤ r.ker := by
    rintro _ ⟨f, rfl⟩
    change r (Q f) = 0
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | monomial n a =>
      change r (inverseForms k (Polynomial.monomial n a)) = 0
      rw [inverseForms_monomial, residue_monomial]
      exact ite_eq_right (by omega)
  have hm (f : LaurentPolynomial k) : f - r f • T (-1) ∈ P.range ⊔ Q.range := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact Submodule.add_mem _ hf hg
    | C_mul_T n a =>
      rw [show r (C a * T n) = _ from residue_monomial k n a]
      split_ifs with hn
      · subst n
        rw [smul_eq_C_mul, sub_self]
        exact Submodule.zero_mem _
      · rw [zero_smul, sub_zero]
        by_cases h : 0 ≤ n
        · apply (le_sup_left : P.range ≤ P.range ⊔ Q.range)
          refine ⟨Polynomial.monomial n.toNat a, ?_⟩
          change Polynomial.toLaurent (Polynomial.monomial n.toNat a) = _
          rw [toLaurent_monomial, Int.toNat_of_nonneg h]
        · apply (le_sup_right : Q.range ≤ P.range ⊔ Q.range)
          refine ⟨Polynomial.monomial (-n - 2).toNat (-a), ?_⟩
          change inverseForms k (Polynomial.monomial (-n - 2).toNat (-a)) = _
          rw [inverseForms_monomial, neg_neg, Int.toNat_of_nonneg (by omega : 0 ≤ -n - 2)]
          congr 2
          omega
  refine ⟨le_antisymm (fun f hf ↦ ?_) (sup_le hP hQ), ?_⟩
  · change r f = 0 at hf
    simpa only [hf, zero_smul, sub_zero] using hm f
  · rw [← one_mul (T (-1) : LaurentPolynomial k), ← map_one (C (R := k)), residue_monomial]
    exact ite_eq_left rfl

end Residue

section LaurentDifferentials

open LaurentPolynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

variable (k : Type u) [Field k]

local instance : IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (Polynomial.toLaurent_C r).symm)

/-- The Laurent differential module is free on the differential of the
overlap coordinate, using formal étaleness of polynomial localization. -/
def laurentDifferentials :
    Ω[LaurentPolynomial k⁄k] ≃ₗ[LaurentPolynomial k] LaurentPolynomial k := by
  let P := Polynomial k
  let L := LaurentPolynomial k
  letI : Algebra.FormallyEtale P L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (Submonoid.powers (Polynomial.X : P))
  exact (tensorKaehlerEquivOfFormallyEtale k P L).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl L L) (polynomialEquiv k) ≪≫ₗ
    AlgebraTensorModule.rid P L L

@[simp]
theorem laurentDifferentials_coordinate :
    laurentDifferentials k (D k (LaurentPolynomial k) (T 1)) = 1 := by
  let P := Polynomial k
  let L := LaurentPolynomial k
  let : Algebra.FormallyEtale P L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (Submonoid.powers (Polynomial.X : P))
  have h : (T 1 : L) = algebraMap P L Polynomial.X := by
    change _ = Polynomial.toLaurent Polynomial.X
    rw [Polynomial.toLaurent_X]
  rw [h]
  change AlgebraTensorModule.rid P L L
    (AlgebraTensorModule.congr (LinearEquiv.refl L L) (polynomialEquiv k)
      ((tensorKaehlerEquivOfFormallyEtale k P L).symm (D k L (algebraMap P L Polynomial.X)))) = 1
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, polynomialEquiv_D, Polynomial.derivative_X,
    AlgebraTensorModule.rid_tmul, one_smul]

theorem laurentDifferentials_inv_coordinate :
    laurentDifferentials k (D k (LaurentPolynomial k) (T (-1))) = -T (-2) := by
  let L := LaurentPolynomial k
  let e := laurentDifferentials k
  have hm : (T 1 : L) * T (-1) = 1 := by rw [← T_add]; simp
  have hd := (D k L).leibniz (T 1) (T (-1))
  rw [hm, Derivation.map_one_eq_zero] at hd
  have h := congrArg e hd
  simp only [map_zero, map_add, map_smul, e, smul_eq_mul] at h
  change 0 = (T 1 : L) * e (D k L (T (-1))) + T (-1) * e (D k L (T 1)) at h
  have he : e (D k L (T 1)) = 1 := laurentDifferentials_coordinate k
  rw [he, mul_one] at h
  have h' := congrArg (fun v : L ↦ T (-1) * v) h
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm (T (-1) : L) (T 1), hm, one_mul,
    ← T_add] at h'
  rw [show (-1 : ℤ) + (-1) = -2 by decide] at h'
  exact eq_neg_of_add_eq_zero_left h'.symm

end LaurentDifferentials

open LaurentPolynomial

section QuotientResidue

variable (k : Type u) [Field k]

private theorem residue_surjective :
    Function.Surjective (Specs.SchemeFoundations.DifferentialChernClasses.laurentResidue k) := by
  intro a
  refine ⟨a • T (-1), ?_⟩
  rw [map_smul, (residue_kernel k).2, smul_eq_mul, mul_one]

/-- The coefficient of degree minus one gives the cohomological quotient
of Laurent forms by the images of the two polynomial chart modules. -/
def quotientLaurentForms :
    (LaurentPolynomial k ⧸ chartFormImage k) ≃ₗ[k] k :=
  Submodule.quotEquivOfEq _ _ (residue_kernel k).1.symm ≪≫ₗ
    (Specs.SchemeFoundations.DifferentialChernClasses.laurentResidue k).quotKerEquivOfSurjective
      (residue_surjective k)

@[simp]
theorem quotientLaurentForms_apply (x : LaurentPolynomial k) :
    quotientLaurentForms k (Submodule.Quotient.mk x) =
      Specs.SchemeFoundations.DifferentialChernClasses.laurentResidue k x := by
  rw [quotientLaurentForms, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

@[simp]
theorem quotientLaurentForms_generator :
    quotientLaurentForms k (Submodule.Quotient.mk (T (-1))) = 1 :=
  (quotientLaurentForms_apply k _).trans (residue_kernel k).2

theorem quotientLaurentForms_exact : QuotientLaurentFormsStatement.{u} :=
  fun k _ => ⟨quotientLaurentForms k, quotientLaurentForms_apply k,
    quotientLaurentForms_generator k⟩

theorem laurentResidue_exact : LaurentResidueStatement.{u} :=
  fun k _ => ⟨(residue_kernel k).1.symm, quotientLaurentForms k, quotientLaurentForms_apply k⟩

end QuotientResidue

section ChartRings

variable {k : Type u} [Field k] (C : StandardCharts (fieldSpec k) 1)

private theorem chartRing (b : Bool) :
    ∃ r : Γ((line k).left, C.opens (lineIndex b)) ≃+* Polynomial k,
      IsAffineOpen (C.opens (lineIndex b)) ∧
      r (C.coord (lineIndex b) (lineIndex (!b))) = Polynomial.X ∧
      ∀ a, r (groundRingHomOpen (line k) (C.opens (lineIndex b)) a) = Polynomial.C a := by
  obtain ⟨_, h⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveLine k C
  obtain ⟨e, _, he, hc⟩ := h b
  let O := C.opens (lineIndex b)
  let q : (line k).left ⟶ fieldSpec k := (line k).hom
  let m : Γ(O.toScheme, ⊤) ≅ Γ(Spec (CommRingCat.of (Polynomial k)), ⊤) := by
    simpa only [Scheme.Γ_obj, Opposite.unop_op] using Scheme.Γ.mapIso e.op
  let r := Iso.commRingCatIsoToRingEquiv (O.topIso.symm ≪≫
    m ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Polynomial k)))
  have hO : IsAffineOpen O := IsAffine.of_isIso e.inv
  refine ⟨r, hO, ?_, ?_⟩
  · change (Scheme.ΓSpecIso _).hom
      (e.hom.appTop (O.topIso.inv (C.coord (lineIndex b) (lineIndex (!b))))) = _
    rw [hc, Iso.inv_hom_id_apply]
  · intro a
    have inc : O.ι.appLE O ⊤ (by simp) = O.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    have step₁ : (O.ι ≫ q).appTop = q.appLE ⊤ O (by simp) ≫ O.topIso.inv := by
      rw [← inc]
      have htop : (O.ι ≫ q).appLE ⊤ ⊤ (by simp) = (O.ι ≫ q).appTop := by
        unfold Scheme.Hom.appLE
        have h : (homOfLE (show (⊤ : O.toScheme.Opens) ≤ (O.ι ≫ q) ⁻¹ᵁ ⊤ by simp)).op =
            𝟙 (op (⊤ : O.toScheme.Opens)) := Subsingleton.elim _ _
        let W : O.toScheme.Opensᵒᵖ := op ⊤
        have hmap : O.toScheme.presheaf.map (homOfLE
            (show (⊤ : O.toScheme.Opens) ≤ (O.ι ≫ q) ⁻¹ᵁ ⊤ by simp)).op =
            𝟙 (O.toScheme.presheaf.obj W) :=
          (congrArg (fun m : W ⟶ W => O.toScheme.presheaf.map m) h).trans
            (O.toScheme.presheaf.map_id W)
        exact (congrArg (fun m => (O.ι ≫ q).appTop ≫ m) hmap).trans (Category.comp_id _)
      rw [← htop]
      exact (Scheme.Hom.appLE_comp_appLE O.ι q ⊤ O ⊤ (by simp) (by simp)).symm
    have step₂ : (O.ι ≫ q).appTop ≫ e.hom.appTop =
        (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))).appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Category.assoc]
      exact congrArg Scheme.Hom.appTop he
    have eq : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        q.appLE ⊤ O (by simp) ≫ O.topIso.inv ≫ e.hom.appTop ≫ (Scheme.ΓSpecIso _).hom =
        CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) := by
      rw [← Category.assoc (q.appLE ⊤ O (by simp)) O.topIso.inv, ← step₁,
        ← Category.assoc (O.ι ≫ q).appTop e.hom.appTop, step₂,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    change r (groundRingHomOpen (Over.mk q) O a) = _
    rw [groundRingHomOpen_eq q O]
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of (Polynomial k) => f a) eq

private theorem ringCoordinates :
    ∃ _R : RingCoordinates C, IsAffineOpen (C.opens 0) ∧ IsAffineOpen (C.opens 1) ∧
      IsAffineOpen (overlap C) := by
  obtain ⟨rU, hU, hX, hC⟩ := chartRing C false
  obtain ⟨rV, hV, hY, hD⟩ := chartRing C true
  change Γ((line k).left, C.opens 0) ≃+* Polynomial k at rU
  change Γ((line k).left, C.opens 1) ≃+* Polynomial k at rV
  change rU (C.coord 0 1) = Polynomial.X at hX
  change rV (C.coord 1 0) = Polynomial.X at hY
  change ∀ a, rU (groundRingHomOpen (line k) (C.opens 0) a) = Polynomial.C a at hC
  change ∀ a, rV (groundRingHomOpen (line k) (C.opens 1) a) = Polynomial.C a at hD
  let U := C.opens 0
  let V := C.opens 1
  let W := overlap C
  let t := C.coord 0 1
  let s := C.coord 1 0
  let ρ : Γ((line k).left, U) →+* Γ((line k).left, W) := restrictRing inf_le_left
  let σ : Γ((line k).left, V) →+* Γ((line k).left, W) := restrictRing inf_le_right
  have hOpen : W = (line k).left.basicOpen t :=
    (SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen C 0 1).symm
  let := ρ.toAlgebra
  let : IsLocalization.Away t Γ((line k).left, W) :=
    hU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) hOpen
  have hPower : (Submonoid.powers t).map rU.toMonoidHom =
      Submonoid.powers (Polynomial.X : Polynomial k) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hX
  let rW : Γ((line k).left, W) ≃+* LaurentPolynomial k :=
    IsLocalization.ringEquivOfRingEquiv _ _ rU hPower
  have hr (b : Γ((line k).left, U)) : rW (ρ b) = Polynomial.toLaurent (rU b) :=
    IsLocalization.ringEquivOfRingEquiv_eq hPower b
  have hBase (a : k) : rW (groundRingHomOpen (line k) W a) = LaurentPolynomial.C a := by
    have ha := DFunLike.congr_fun
      (localScalars_comp (X := line k) (homOfLE (inf_le_left : W ≤ U))) a
    change groundRingHomOpen (line k) W a = ρ (groundRingHomOpen (line k) U a) at ha
    rw [ha, hr, hC, Polynomial.toLaurent_C]
  obtain ⟨g, hg⟩ := C.overlapUnit 0 1
  have hg' : (↑g : Γ((line k).left, W)) = ρ t := hg
  have ht : rW (ρ t) = LaurentPolynomial.T 1 := by rw [hr, hX, Polynomial.toLaurent_X]
  have hs : rW (σ s) = LaurentPolynomial.T (-1) := by
    have hRec : σ s * ρ t = 1 :=
      SchemeFoundations.RelativeProjectiveSpace.projectiveLine_reciprocal (fieldSpec k) C
    have hMul : rW (σ s) * LaurentPolynomial.T 1 = 1 := by
      rw [← ht, ← map_mul, hRec, map_one]
    have hInv : (LaurentPolynomial.T 1 : LaurentPolynomial k) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]
      simp
    calc
      rW (σ s) = (rW (σ s) * LaurentPolynomial.T 1) * LaurentPolynomial.T (-1) := by
        rw [mul_assoc, hInv, mul_one]
      _ = _ := by rw [hMul, one_mul]
  have hRight (b : Γ((line k).left, V)) : rW (σ b) = inversePolynomials k (rV b) := by
    let f : Polynomial k →+* LaurentPolynomial k :=
      rW.toRingHom.comp (σ.comp rV.symm.toRingHom)
    let j := (inversePolynomials k).toRingHom
    have hc (a : k) : f (Polynomial.C a) = j (Polynomial.C a) := by
      have ha := DFunLike.congr_fun
        (localScalars_comp (X := line k) (homOfLE (inf_le_right : W ≤ V))) a
      change groundRingHomOpen (line k) W a = σ (groundRingHomOpen (line k) V a) at ha
      calc
        f (Polynomial.C a) = LaurentPolynomial.C a := by
          change rW (σ (rV.symm (Polynomial.C a))) = _
          rw [← hD a, RingEquiv.symm_apply_apply, ← ha, hBase]
        _ = j (Polynomial.C a) := by simp [j, lineFunctionRestriction]
    have hx : f Polynomial.X = j Polynomial.X := by
      calc
        f Polynomial.X = T (-1) := by
          change rW (σ (rV.symm Polynomial.X)) = _
          rw [← hY, RingEquiv.symm_apply_apply, hs]
        _ = j Polynomial.X := by simp [j, lineFunctionRestriction, Polynomial.toLaurent_X]
    have hf (p : Polynomial k) : f p = j p := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_mul, map_pow, map_pow, hc, hx]
    have hb := hf (rV b)
    change rW (σ (rV.symm (rV b))) = inversePolynomials k (rV b) at hb
    rwa [RingEquiv.symm_apply_apply] at hb
  refine ⟨⟨rU, rV, rW, g, hX, hY, hC, hD, hBase, hr, hRight, hg'⟩, hU, hV, ?_⟩
  change IsAffineOpen W
  rw [hOpen]
  exact hU.basicOpen t

end ChartRings

section KaehlerTransport

open CommRingCat.KaehlerDifferential (d)

private lemma mapKaehler_smul {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {e : A ⟶ A'} {r : B ⟶ B'} (h : e ≫ f' = f ≫ r)
    (b : B) (x : CommRingCat.KaehlerDifferential f) :
    (CommRingCat.KaehlerDifferential.map h (b • x) : CommRingCat.KaehlerDifferential f') =
      r b • (CommRingCat.KaehlerDifferential.map h x : CommRingCat.KaehlerDifferential f') :=
  (CommRingCat.KaehlerDifferential.map h).hom.map_smul b x

private lemma compKaehlerMap {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (e : A ≅ A') (r : B ≅ B') (h : e.hom ≫ f' = f ≫ r.hom)
    (h' : e.inv ≫ f = f' ≫ r.inv) (x : CommRingCat.KaehlerDifferential f) :
    (CommRingCat.KaehlerDifferential.map h' (CommRingCat.KaehlerDifferential.map h x) :
      CommRingCat.KaehlerDifferential f) = x := by
  let α := CommRingCat.KaehlerDifferential.map h
  let β := CommRingCat.KaehlerDifferential.map h'
  let j : CommRingCat.KaehlerDifferential f ⟶ CommRingCat.KaehlerDifferential f :=
    ModuleCat.ofHom {
      toFun := fun z => β (α z)
      map_add' := fun z w => by
        exact ((congrArg (fun v : CommRingCat.KaehlerDifferential f' => β v)
          (α.hom.map_add z w)).trans (β.hom.map_add (α z) (α w)))
      map_smul' := fun b z => by
        change (CommRingCat.KaehlerDifferential.map h'
          (CommRingCat.KaehlerDifferential.map h (b • z)) :
            CommRingCat.KaehlerDifferential f) = b • β (α z)
        erw [mapKaehler_smul h, mapKaehler_smul h', Iso.hom_inv_id_apply] }
  have hj : j = 𝟙 _ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    change (β (α (d b)) : CommRingCat.KaehlerDifferential f) = d b
    simp only [α, β, CommRingCat.KaehlerDifferential.map_d, Iso.hom_inv_id_apply]
  exact congrArg (fun m : CommRingCat.KaehlerDifferential f ⟶
    CommRingCat.KaehlerDifferential f => m x) hj

private lemma modelKaehlerBasis {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (b : B) (L : Ω[B⁄k] ≃ₗ[B] B) (hL : L (KaehlerDifferential.D k B b) = 1) :
    ∃ e : CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap k B)) ≃ₗ[B] B,
      e (d b) = 1 := by
  let P : Algebra k B → Prop := fun A => letI := A
    ∃ e : Ω[B⁄k] ≃ₗ[B] B, e (KaehlerDifferential.D k B b) = 1
  have hP : P ‹Algebra k B› := ⟨L, hL⟩
  exact (toAlgebra_algebraMap : (algebraMap k B).toAlgebra = ‹Algebra k B›).symm ▸ hP

private theorem sectionBasis {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    {W : (line k).left.Opens} (hW : IsAffineOpen W)
    (r : Γ((line k).left, W) ≃+* B)
    (hbase : ∀ c, r (groundRingHomOpen (line k) W c) = algebraMap k B c)
    (t : Γ((line k).left, W))
    (L : Ω[B⁄k] ≃ₗ[B] B) (hL : L (KaehlerDifferential.D k B (r t)) = 1) :
    ∃ a : localSections (X := line k) (forms (k := k)) W ≃ₗ[k] B,
      ∀ b : Γ((line k).left, W), a (b • differential W t) = r b := by
  let p := (line k).hom
  let f := p.appLE ⊤ W (by simp)
  let f' := CommRingCat.ofHom (algebraMap k B)
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let r' : Γ((line k).left, W) ≅ CommRingCat.of B := r.toCommRingCatIso
  have h : e.hom ≫ f' = f ≫ r'.hom := by
    rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc]
    ext c
    have hc : r (groundRingHomOpen (Over.mk p) W c) = algebraMap k B c := hbase c
    rw [groundRingHomOpen_eq] at hc
    exact hc.symm
  have h' : e.inv ≫ f = f' ≫ r'.inv := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  let htop : W ≤ p ⁻¹ᵁ ⊤ := by simp
  obtain ⟨a, ha⟩ := SchemeFoundations.QuasiCoherentDifferentials.affine_sections p W ⊤
    hW (isAffineOpen_top _) htop
  obtain ⟨m, hm⟩ := modelKaehlerBasis (r t) L hL
  let α := CommRingCat.KaehlerDifferential.map h
  let β := CommRingCat.KaehlerDifferential.map h'
  have hα : Function.Bijective (fun x => (α x : CommRingCat.KaehlerDifferential f')) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun x => β x, compKaehlerMap e r' h h',
      compKaehlerMap e.symm r'.symm h' h⟩
  let v : localSections (X := line k) (forms (k := k)) W →ₗ[k] B :=
    { toFun := fun z => m (α (a.inv z))
      map_add' := fun x y => by
        exact (congrArg (fun z => m (α z)) (a.inv.hom.map_add x y)).trans
          ((congrArg m (α.hom.map_add (a.inv x) (a.inv y))).trans (m.map_add _ _))
      map_smul' := fun c z => by
        have hc : r (groundRingHomOpen (line k) W c) = algebraMap k B c := hbase c
        let z' : Γ(forms (k := k), W) := z
        let b := groundRingHomOpen (line k) W c
        change m (α (a.inv (b • z'))) = c • m (α (a.inv z'))
        have haS := a.inv.hom.map_smul b z'
        erw [haS, mapKaehler_smul, m.map_smul, Algebra.smul_def]
        change r (groundRingHomOpen (line k) W c) * m (α (a.inv z)) = _
        rw [hc]
        exact (Algebra.smul_def _ _).symm }
  have hv : Function.Bijective v :=
    m.bijective.comp (hα.comp (ConcreteCategory.bijective_of_isIso a.inv))
  refine ⟨LinearEquiv.ofBijective v hv, ?_⟩
  intro b
  have ha' : a.inv (differential W t) = d (f := f) t := by
    exact (congrArg (fun z : Γ(forms (k := k), W) => a.inv z) (ha t).symm).trans
      (Iso.hom_inv_id_apply a (d t))
  change m (α (a.inv (b • differential W t))) = r b
  erw [a.inv.hom.map_smul b (differential W t), ha', mapKaehler_smul h,
    CommRingCat.KaehlerDifferential.map_d, m.map_smul, hm]
  exact mul_one _

end KaehlerTransport

section ChartForms

open KaehlerDifferential

variable {k : Type u} [Field k] (C : StandardCharts (fieldSpec k) 1)

private lemma restrictForm_basis {U W : (line k).left.Opens} (h : W ≤ U)
    (b t : Γ((line k).left, U)) :
    (restrictForm h (b • differential U t) : Γ(forms (k := k), W)) =
      restrictRing h b • differential W (restrictRing h t) := by
  let p := (line k).hom
  let f : Opposite.op U ⟶ Opposite.op W := (homOfLE h).op
  change (forms (k := k)).val.map f (b • differential U t) = _
  erw [PresheafOfModules.map_smul]
  exact congrArg (fun z : Γ(forms (k := k), W) => restrictRing h b • z)
    ((relativeDifferential p).d_map f t).symm

private lemma differential_inverse (W : (line k).left.Opens) (g : (Γ((line k).left, W))ˣ) :
    differential W (↑(g⁻¹) : Γ((line k).left, W)) =
      -((↑(g⁻¹) : Γ((line k).left, W)) ^ 2 • differential W ↑g) := by
  let p := (line k).hom
  have h : differential W ((↑g : Γ((line k).left, W)) * ↑(g⁻¹)) =
      (↑g : Γ((line k).left, W)) • differential W ↑(g⁻¹) +
        (↑(g⁻¹) : Γ((line k).left, W)) • differential W ↑g :=
    (relativeDifferential p).d_mul _ _
  have h1 : differential W 1 = 0 := (relativeDifferential p).d_one (op W)
  rw [Units.mul_inv, h1] at h
  have h' := congrArg (fun z : Γ(forms (k := k), W) =>
    (↑(g⁻¹) : Γ((line k).left, W)) • z) h
  rw [smul_zero, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, ← pow_two] at h'
  exact eq_neg_of_add_eq_zero_left h'.symm

private theorem formCoordinates (R : RingCoordinates C) (hU : IsAffineOpen (C.opens 0))
    (hV : IsAffineOpen (C.opens 1)) (hW : IsAffineOpen (overlap C)) :
    Nonempty (FormCoordinates C R) := by
  let U := C.opens 0
  let V := C.opens 1
  let W := overlap C
  let t := C.coord 0 1
  let s := C.coord 1 0
  let g := R.g
  have hg : R.rW (↑g : Γ((line k).left, W)) = T 1 := by
    rw [R.unit_val, R.restrictU, R.coordU, Polynomial.toLaurent_X]
  have hs : restrictRing (inf_le_right : W ≤ V) s = (↑(g⁻¹) : Γ((line k).left, W)) := by
    have hm : restrictRing (inf_le_right : W ≤ V) s * (↑g : Γ((line k).left, W)) = 1 := by
      rw [R.unit_val]
      exact SchemeFoundations.RelativeProjectiveSpace.projectiveLine_reciprocal (fieldSpec k) C
    calc
      _ = (restrictRing (inf_le_right : W ≤ V) s * (↑g : Γ((line k).left, W))) * ↑(g⁻¹) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hm, one_mul]
  have hgInv : R.rW (↑(g⁻¹) : Γ((line k).left, W)) = T (-1) := by
    rw [← hs, R.restrictV, R.coordV]
    simp [lineFunctionRestriction, Polynomial.toLaurent_X]
  obtain ⟨aU, haU⟩ := sectionBasis hU R.rU R.baseU t (polynomialEquiv k)
    (by rw [R.coordU, polynomialEquiv_D, Polynomial.derivative_X])
  obtain ⟨aV, haV⟩ := sectionBasis hV R.rV R.baseV s (polynomialEquiv k)
    (by rw [R.coordV, polynomialEquiv_D, Polynomial.derivative_X])
  obtain ⟨aW, haW⟩ := sectionBasis hW R.rW R.baseW (↑g) (laurentDifferentials k)
    (by rw [hg, laurentDifferentials_coordinate])
  have hInvSq : (T (-1) : LaurentPolynomial k) ^ 2 = T (-2) := by
    rw [pow_two, ← T_add]
    rfl
  have hProd : (T 1 : LaurentPolynomial k) * T (-2) = T (-1) := by
    rw [← T_add]
    rfl
  have invCoefficient (b : Γ((line k).left, W)) :
      aW (b • differential W ↑(g⁻¹)) = -(R.rW b * T (-2)) := by
    erw [differential_inverse, smul_neg, smul_smul, aW.map_neg, haW, map_mul, map_pow, hgInv, hInvSq]
  refine ⟨⟨aU, aV, aW, haU, haV, haW, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    let b := R.rU.symm (aU v)
    have h : b • differential U t = v :=
      aU.injective ((haU b).trans (R.rU.apply_symm_apply _))
    rw [← h, restrictForm_basis, ← R.unit_val, haW, haU, R.restrictU]
  · intro v
    let b := R.rV.symm (aV v)
    have h : b • differential V s = v :=
      aV.injective ((haV b).trans (R.rV.apply_symm_apply _))
    rw [← h, restrictForm_basis, hs, invCoefficient, haV, R.restrictV]
    change _ = -T (-2) * inversePolynomials k (R.rV b)
    rw [neg_mul, mul_comm (T (-2))]
  · simpa only [one_smul, map_one, one_mul] using invCoefficient 1
  · rw [invCoefficient, hg, hProd]

end ChartForms


section OrderedCover

variable {k : Type u} [Field k] (C : StandardCharts (base k) 1)

private theorem tuple_length {n : ℕ} (e : Fin n ↪o ULift.{u} (Fin 2)) : n ≤ 2 := by
  have h := Fintype.card_le_of_injective
    (fun i : Fin n => (e i).down) (ULift.down_injective.comp e.injective)
  simpa only [Fintype.card_fin] using h

private theorem pair_unique (e : Fin 2 ↪o ULift.{u} (Fin 2)) : e = linePair := by
  have h := e.strictMono (show (0 : Fin 2) < 1 by decide)
  change (e 0).down < (e 1).down at h
  have h0 : (e 0).down = 0 := by omega
  have h1 : (e 1).down = 1 := by omega
  apply RelEmbedding.ext
  intro j
  apply ULift.down_injective
  fin_cases j
  · exact h0
  · exact h1

private theorem singleton_open (e : Fin 1 ↪o ULift.{u} (Fin 2)) :
    tupleOpen (lineOpens C) e = C.opens (e 0).down := by
  unfold tupleOpen
  exact iInf_unique (f := fun j : Fin 1 => lineOpens C (e j))

private theorem lineCover_affine (hU : IsAffineOpen (C.opens 0))
    (hV : IsAffineOpen (C.opens 1)) (hW : IsAffineOpen (lineOverlap C)) :
    AffineIntersections (lineOpens C) := by
  intro n e
  have hn := tuple_length e
  rcases n with _ | _ | n
  · rw [singleton_open]
    exact Fin.forall_fin_two (p := fun i => IsAffineOpen (C.opens i)) |>.mpr ⟨hU, hV⟩ (e 0).down
  · rwa [pair_unique e, linePair_open]
  · omega

private theorem lineCover_top : (⨆ i, lineOpens C i) = ⊤ := by
  rw [iSup_ulift]
  exact C.cover

private theorem cech_d_one : (lineCech C).d 1 2 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext e
  exact (by decide : ¬(3 ≤ 2)) (tuple_length (n := 3) e) |>.elim

private lemma localRestrict_comp {U V W : (projectiveLine k).Opens}
    (h : V ≤ U) (h' : W ≤ V) (x : lineLocalSections U) :
    restrictForm h' (restrictForm h x) = restrictForm (h'.trans h) x := by
  let P := coefficientPresheaf (X := Over.mk (lineStructure k)) (forms (k := k))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (P.map_comp (homOfLE h).op (homOfLE h').op)).symm x

private lemma localRestrict_refl {U : (projectiveLine k).Opens} (x : lineLocalSections U) :
    restrictForm (le_refl U) x = x := by
  let P := coefficientPresheaf (X := Over.mk (lineStructure k)) (forms (k := k))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.map_id (op U))) x

/-- Evaluating at the increasing pair gives all sections on the overlap. -/
private def overlapEvaluation : (lineCech C).X 1 ≃ₗ[k] lineLocalSections (lineOverlap C) := by
  classical
  let v : (lineCech C).X 1 →ₗ[k] lineLocalSections (lineOverlap C) :=
    (localRestriction (X := Over.mk (lineStructure k)) (forms (k := k))
      (homOfLE (linePair_open C).ge)).hom.comp (LinearMap.proj linePair)
  refine LinearEquiv.ofBijective v ⟨?_, ?_⟩
  · intro x y h
    funext e
    obtain rfl := pair_unique e
    have h' := congrArg (restrictForm (linePair_open C).le) h
    change restrictForm (linePair_open C).le (restrictForm (linePair_open C).ge (x linePair)) =
      restrictForm (linePair_open C).le (restrictForm (linePair_open C).ge (y linePair)) at h'
    simpa only [localRestrict_comp, localRestrict_refl] using h'
  · intro x
    let y : ∀ e : Fin 2 ↪o ULift.{u} (Fin 2), lineLocalSections (tupleOpen (lineOpens C) e) :=
      Pi.single linePair (restrictForm (linePair_open C).le x)
    refine ⟨y, ?_⟩
    change restrictForm (linePair_open C).ge (y linePair) = x
    dsimp only [y]
    rw [Pi.single_eq_same, localRestrict_comp, localRestrict_refl]

private def vertex (i : Fin 2) : Fin 1 ↪o ULift.{u} (Fin 2) :=
  OrderEmbedding.ofStrictMono (fun _ => ULift.up i) (fun j l h => by
    rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero l] at h
    exact (lt_irrefl _ h).elim)

private def vertexSection (x : (lineCech C).X 0) (i : Fin 2) : lineLocalSections (C.opens i) :=
  restrictForm (singleton_open C (vertex i)).ge (x (vertex i))

private lemma vertexSection_surj (v : ∀ i : Fin 2, lineLocalSections (C.opens i)) :
    ∃ x : (lineCech C).X 0, ∀ i, vertexSection C x i = v i := by
  refine ⟨fun e => restrictForm (singleton_open C e).le (v (e 0).down), fun i => ?_⟩
  change restrictForm (singleton_open C (vertex i)).ge
    (restrictForm (singleton_open C (vertex i)).le (v i)) = v i
  rw [localRestrict_comp, localRestrict_refl]

open scoped Simplicial in
private lemma differential_overlap (x : (lineCech C).X 0) :
    overlapEvaluation C ((lineCech C).d 0 1 x) =
      restrictForm (lineOverlap_le C 1) (vertexSection C x 1) -
        restrictForm (lineOverlap_le C 0) (vertexSection C x 0) := by
  let P := coefficientPresheaf (X := Over.mk (lineStructure k)) (forms (k := k))
  let F (i : Fin 2) : (lineCech C).X 0 ⟶ (lineCech C).X 1 :=
    (orderedCochains (lineOpens C) P).map (coface i)
  have hd : (lineCech C).d 0 1 = F 0 - F 1 := by
    have h : (lineCech C).d 0 1 =
        LinearAlgebraicGroups.Specs.OrderedCechComparison.differential (lineOpens C) P 0 := by
      change (cechComplex (lineOpens C) P).d 0 (0+1) = _
      exact CochainComplex.of_d (fun n => (orderedCochains (lineOpens C) P).obj ⦋n⦌ₛ)
        (LinearAlgebraicGroups.Specs.OrderedCechComparison.differential (lineOpens C) P) 0
    rw [h, LinearAlgebraicGroups.Specs.OrderedCechComparison.differential, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      sub_eq_add_neg, F]
  have hface (i : Fin 2) :
      overlapEvaluation C (F i x) =
        restrictForm (lineOverlap_le C (if i = 0 then 1 else 0))
          (vertexSection C x (if i = 0 then 1 else 0)) := by
    have he : (SemiSimplexCategory.homEquiv (coface (n := 0) i)).trans linePair =
        vertex (if i = 0 then 1 else 0) := by
      fin_cases i <;> apply RelEmbedding.ext <;> intro j <;>
        rw [Fin.fin_one_eq_zero j] <;> rfl
    change restrictForm _ (restrictForm _ (x
      ((SemiSimplexCategory.homEquiv (coface (n := 0) i)).trans linePair))) =
        restrictForm _ (restrictForm _ (x (vertex (if i = 0 then 1 else 0))))
    rw [localRestrict_comp, localRestrict_comp]
    have aux (e e' : Fin 1 ↪o ULift.{u} (Fin 2)) (h : e = e')
        (h₁ : lineOverlap C ≤ tupleOpen (lineOpens C) e)
        (h₂ : lineOverlap C ≤ tupleOpen (lineOpens C) e') :
        restrictForm h₁ (x e) = restrictForm h₂ (x e') := by
      subst e'
      rfl
    exact aux _ _ he _ _
  rw [hd]
  change overlapEvaluation C ((F 0 - F 1).hom x) = _
  rw [ModuleCat.hom_sub, LinearMap.sub_apply, map_sub, hface, hface]
  rfl

end OrderedCover


section CechResidue

variable {k : Type u} [Field k] (C : StandardCharts (base k) 1)

private theorem quotient_homology {S : ShortComplex (ModuleCat.{u} k)}
    (hg : S.g = 0) (ρ : S.X₂ →ₗ[k] k) (hs : Function.Surjective ρ)
    (hker : LinearMap.range S.f.hom = LinearMap.ker ρ) :
    ∃ e : S.homology ≃ₗ[k] k, ∀ z : S.cycles, e (S.homologyπ z) = ρ (S.iCycles z) := by
  let Q := Submodule.quotEquivOfEq _ _ hker ≪≫ₗ ρ.quotKerEquivOfSurjective hs
  let I := S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso
  refine ⟨I.toLinearEquiv ≪≫ₗ Q, fun z => ?_⟩
  have hπ : S.homologyπ ≫ I.hom = S.iCycles ≫
      ModuleCat.ofHom (Submodule.mkQ (LinearMap.range S.f.hom)) := by
    change S.homologyπ ≫ S.homologyι ≫ _ = _
    rw [ShortComplex.homology_π_ι_assoc, ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
  change Q ((S.homologyπ ≫ I.hom) z) = _
  rw [hπ]
  change Q (Submodule.Quotient.mk (S.iCycles z)) = _
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The residue vanishes exactly on Čech boundaries, since either chart
coefficient can be prescribed independently in degree zero. -/
private theorem cech_residue_equiv
    (aChart : ∀ i : Fin 2, lineLocalSections (C.opens i) ≃ₗ[k] Polynomial k)
    (aW : lineLocalSections (lineOverlap C) ≃ₗ[k] LaurentPolynomial k)
    (h : ∀ (i : Fin 2) (z : lineLocalSections (C.opens i)),
      aW (restrictForm (lineOverlap_le C i) z) = lineFormRestriction k i (aChart i z)) :
    ∃ e : (lineCech C).homology 1 ≃ₗ[k] k, ∀ z : (lineCech C).cycles 1,
      e ((lineCech C).homologyπ 1 z) =
        laurentResidue k (aW (lineOverlapComponent C ((lineCech C).iCycles 1 z))) := by
  let K := lineCech C
  let S := K.sc' 0 1 2
  have hf : S.f = K.d 0 1 := rfl
  have hg : S.g = 0 := cech_d_one C
  let a := overlapEvaluation C ≪≫ₗ aW
  let ρ := (laurentResidue k).comp a.toLinearMap
  have hdiff (x : K.X 0) :
      a (K.d 0 1 x) =
        lineFormRestriction k 1 (aChart 1 (vertexSection C x 1)) -
          lineFormRestriction k 0 (aChart 0 (vertexSection C x 0)) := by
    change aW (overlapEvaluation C ((lineCech C).d 0 1 x)) = _
    rw [differential_overlap, map_sub, h, h]
  have hker : LinearMap.range S.f.hom = LinearMap.ker ρ := by
    ext z
    change (∃ x : K.X 0, S.f x = z) ↔ laurentResidue k (a z) = 0
    rw [hf, ← LinearMap.mem_ker, (residue_kernel k).1]
    constructor
    · rintro ⟨x, rfl⟩
      erw [hdiff x]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right ⟨_, rfl⟩) (Submodule.mem_sup_left ⟨_, rfl⟩)
    · intro hz
      obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩ := Submodule.mem_sup.mp hz
      let v : ∀ i : Fin 2, lineLocalSections (C.opens i) :=
        Fin.cases (aChart 0 |>.symm (-p)) (fun j => aChart j.succ |>.symm q)
      obtain ⟨x, hx⟩ := vertexSection_surj C v
      refine ⟨x, a.injective ?_⟩
      erw [hdiff x, hx 1, hx 0]
      change lineFormRestriction k 1 (aChart 1 ((aChart 1).symm q)) -
        lineFormRestriction k 0 (aChart 0 ((aChart 0).symm (-p))) = a z
      simpa only [LinearEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_comm] using hpq
  obtain ⟨e, he⟩ := quotient_homology hg ρ ((residue_surjective k).comp a.surjective) hker
  have hi : (ComplexShape.up ℕ).prev 1 = 0 := ComplexShape.prev_eq' _ (by rfl)
  have hj : (ComplexShape.up ℕ).next 1 = 2 := ComplexShape.next_eq' _ (by rfl)
  let H := K.homologyIsoSc' 0 1 2 hi hj
  let Z := K.cyclesIsoSc' 0 1 2 hi hj
  refine ⟨H.toLinearEquiv ≪≫ₗ e, fun z => ?_⟩
  change e ((K.homologyπ 1 ≫ H.hom) z) = _
  rw [K.π_homologyIsoSc'_hom, show
    e ((Z.hom ≫ S.homologyπ) z) = ρ ((Z.hom ≫ S.iCycles) z) from he (Z.hom z),
    K.cyclesIsoSc'_hom_iCycles]
  rfl

end CechResidue

section Calculation

variable {k : Type u} [Field k]

private lemma coefficient_action {W : (projectiveLine k).Opens}
    {B : Type u} [CommRing B] [Algebra k B]
    (r : Γ(projectiveLine k, W) ≃+* B) (a : lineLocalSections W ≃ₗ[k] B)
    (t : Γ(projectiveLine k, W))
    (h : ∀ b : Γ(projectiveLine k, W), a (b • differential W t) = r b)
    (b : Γ(projectiveLine k, W)) (z : Γ(forms (k := k), W)) :
    a (b • z) = r b * a z := by
  let c := r.symm (a z)
  have hc : c • differential W t = z := a.injective ((h c).trans (r.apply_symm_apply _))
  rw [← hc, smul_smul, h, h, map_mul]

private theorem inverse_normalization (C : StandardCharts (base k) 1)
    (R : RingCoordinates C) (A : FormCoordinates C R)
    (g : Γ(projectiveLine k, lineOverlap C)ˣ)
    (hg : (g : Γ(projectiveLine k, lineOverlap C)) = overlapCoordinate C) :
    A.aW (differential _ ↑(g⁻¹)) = -T (-2) ∧
    A.aW (dlog (lineStructure k) (lineOverlap C) g⁻¹) = -T (-1) ∧
    laurentResidue k (A.aW (dlog (lineStructure k) (lineOverlap C) g⁻¹)) = -1 := by
  have ht : (↑R.g : Γ(projectiveLine k, lineOverlap C)) = overlapCoordinate C := R.unit_val
  have hg' : g = R.g := Units.ext (hg.trans ht.symm)
  rw [hg']
  have hlog : A.aW (dlog (lineStructure k) (lineOverlap C) R.g⁻¹) = -T (-1) :=
    A.inverseLogarithmicDifferential
  refine ⟨A.inverseDifferential, hlog, ?_⟩
  rw [hlog, map_neg, (residue_kernel k).2]

set_option maxHeartbeats 1600000 in
theorem projectiveLineForms : ProjectiveLineFormsStatement.{u} := by
  intro k _ C
  obtain ⟨R, hU, hV, hW⟩ := ringCoordinates C
  obtain ⟨A⟩ := formCoordinates C R hU hV hW
  let r : ∀ i : Fin 2, Γ(projectiveLine k, C.opens i) ≃+* Polynomial k :=
    Fin.cases R.rU (fun j => (Fin.fin_one_eq_zero j).symm ▸ R.rV)
  let a : ∀ i : Fin 2, lineLocalSections (C.opens i) ≃ₗ[k] Polynomial k :=
    Fin.cases A.aU (fun j => (Fin.fin_one_eq_zero j).symm ▸ A.aV)
  have ha (i : Fin 2) (z : lineLocalSections (C.opens i)) :
      A.aW (restrictForm (lineOverlap_le C i) z) = lineFormRestriction k i (a i z) := by
    exact Fin.forall_fin_two (p := fun i => ∀ z : lineLocalSections (C.opens i),
      A.aW (restrictForm (lineOverlap_le C i) z) = lineFormRestriction k i (a i z))
      |>.mpr ⟨A.restrictU, A.restrictV⟩ i z
  obtain ⟨e, he⟩ := cech_residue_equiv C a A.aW ha
  have hcover := lineCover_top C
  have hAffine := lineCover_affine C hU hV hW
  have ht : (↑R.g : Γ(projectiveLine k, lineOverlap C)) = overlapCoordinate C := R.unit_val
  let calcLine : ProjectiveLineCalculation k C :=
    { cover := hcover
      affineIntersections := hAffine
      chartRing := r
      overlapRing := R.rW
      ringScalars := by
        intro i
        fin_cases i
        · exact R.baseU
        · exact R.baseV
      overlapScalars := R.baseW
      chartVariable := by
        intro i
        fin_cases i
        · exact R.coordU
        · exact R.coordV
      overlapVariable := by
        rw [← ht, R.unit_val, R.restrictU, R.coordU, Polynomial.toLaurent_X]
      restrictFunctions := by
        intro i
        fin_cases i
        · exact R.restrictU
        · exact R.restrictV
      aChart := a
      aW := A.aW
      chartAction := by
        intro i
        fin_cases i
        · exact coefficient_action R.rU A.aU _ A.basisU
        · exact coefficient_action R.rV A.aV _ A.basisV
      overlapAction := coefficient_action R.rW A.aW _ A.basisW
      chartDerivative := by
        intro i
        fin_cases i
        · change A.aU (differential (C.opens 0) (C.coord 0 1)) = 1
          simpa only [one_smul, map_one] using A.basisU 1
        · change A.aV (differential (C.opens 1) (C.coord 1 0)) = 1
          simpa only [one_smul, map_one] using A.basisV 1
      overlapDerivative := by
        change A.aW (differential _ (overlapCoordinate C)) = _
        rw [← ht]
        simpa only [one_smul, map_one] using A.basisW 1
      restrictForms := ha
      cechResidue := e
      cechResidue_apply := he }
  have comparison : HasComparison (lineStructure k) (lineOpens C) :=
    SchemeFoundations.AffineCoverCohomology.affineCoverComparison
      (lineStructure k) (lineOpens C) hcover hAffine
  exact ⟨calcLine, comparison, ⟨R.g, ht⟩, inverse_normalization C R A⟩

end Calculation

end SchemeFoundations.ProjectiveLineDifferentialCohomology
