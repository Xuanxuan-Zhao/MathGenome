import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocalizeModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion
import Mathlib.RingTheory.Localization.LocalizationLocalization

namespace JointGeometry.LocalizeModel

open scoped Classical
open Set MvPolynomial Nash
open Specs.JointGeometry.RealAffine Specs.JointGeometry.LabeledUnion
open Specs.JointGeometry.LocalizeModel (LocalizedNormalization)
open JointGeometry.RealAffine (mem_vanishingIdeal evalPoint_mk vanishingIdeal_zariskiClosure
  zariskiClosure_eq normalization_principalOpen)

noncomputable section

abbrev reciprocalModel := @Specs.JointGeometry.LocalizeModel.reciprocalModel

open private polynomialMap_analytic semialgebraic_inter semialgebraic_polynomial_preimage_euclidean
  LocallyAnalyticExtension IsAnalyticMap.localExtension analyticMap_of_localExtension
  LocallyAnalyticExtension.comp embedded_inter_open coordinates_unsplit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private normalizationMap_injective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Normalization
open private nashLocus from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion

private abbrev presentationEquiv {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) :=
  Ideal.quotientKerAlgEquivOfSurjective hπ

private def presentationPoint {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π)
    (x : zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) : realPoints B :=
  (Specs.JointGeometry.AffineCotangent.quotientPoint _ x.val x.property).comp
    (presentationEquiv π hπ).symm.toAlgHom

@[simp] private theorem presentationPoint_apply {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π)
    (x : zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) (p : Poly m) :
    presentationPoint π hπ x (π p) = eval x.val p := by
  let E := presentationEquiv π hπ
  let φ := Specs.JointGeometry.AffineCotangent.quotientPoint _ x.val x.property
  change φ (E.symm (π p)) = _
  have he : E (Ideal.Quotient.mk _ p) = π p := rfl
  rw [← he, E.symm_apply_apply]
  rfl

private theorem normalization_lift_separates {n m : ℕ} {S : Set (Point n)}
    {A : Type} [CommRing A] [Algebra ℝ A] [IsDomain A] [Algebra.FiniteType ℝ A]
    (mk : Poly n →ₐ[ℝ] A) (hmk : Function.Surjective mk)
    (hbase : ∀ p : Poly n, (∀ x ∈ S, eval x p = 0) → mk p = 0)
    (π : Poly m →ₐ[ℝ] normalization A) (hπ : Function.Surjective π)
    (P : Fin n → Poly m)
    (hP : ∀ j, π (P j) = normalizationMap A (mk (MvPolynomial.X j)))
    (f : S → zeroLocus (RingHom.ker π.toRingHom : Set (Poly m)))
    (hf : ∀ (x : S) j, eval (f x).val (P j) = x.val j)
    (b : normalization A) (hb : ∀ x, presentationPoint π hπ (f x) b = 0) : b = 0 := by
  let ν := normalizationMap A
  have hνinj : Function.Injective ν := normalizationMap_injective A
  -- Clear a denominator on the principal open where normalization is an isomorphism.
  obtain ⟨a, ha, hop, _⟩ := normalization_principalOpen A
  have hna : ν a ≠ 0 := fun h => ha (hνinj (h.trans (map_zero ν).symm))
  obtain ⟨r, k, he'⟩ := Localization.awayMap_surjective_iff.mp hop.2 b
  have he : ν r = ν a ^ k * b := he'
  obtain ⟨p, rfl⟩ := hmk r
  have hp : mk p = 0 := hbase p fun x hx => by
    let φ := presentationPoint π hπ (f ⟨x, hx⟩)
    have heval : (φ.comp ν).comp mk = aeval x := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, aeval_X]
      rw [← hP j, presentationPoint_apply]
      exact hf ⟨x, hx⟩ j
    have hz := DFunLike.congr_fun heval p
    change φ (ν (mk p)) = eval x p at hz
    rw [← hz, he, map_mul, show φ b = 0 from hb ⟨x, hx⟩, mul_zero]
  rw [hp, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hna)

private theorem presentation_vanishingIdeal {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π)
    (S : Set (Point m)) (hS : S ⊆ zeroLocus (RingHom.ker π.toRingHom : Set (Poly m)))
    (hfaithful : ∀ b : B,
      (∀ x : S, presentationPoint π hπ ⟨x.val, hS x.property⟩ b = 0) → b = 0) :
    vanishingIdeal S = RingHom.ker π.toRingHom := by
  ext p
  rw [mem_vanishingIdeal]
  change (∀ x ∈ S, eval x p = 0) ↔ π p = 0
  constructor
  · intro h
    apply hfaithful
    intro x
    rw [presentationPoint_apply π hπ ⟨x.val, hS x.property⟩ p]
    exact h x.val x.property
  · intro h x hx
    rw [← presentationPoint_apply π hπ ⟨x, hS hx⟩, h, map_zero]

private theorem reciprocal_algebraic {m : ℕ} {X : Set (Point m)} (hX : isAlgebraic X)
    (q : Poly m) : isAlgebraic (reciprocalModel X q) := by
  obtain ⟨I, hI⟩ := hX
  let r := MvPolynomial.X (Fin.natAdd m (0 : Fin 1)) * rename (Fin.castAdd 1) q - 1
  refine ⟨rename (Fin.castAdd 1) '' I ∪ {r}, ?_⟩
  ext z
  change (left z ∈ X ∧ right z 0 * eval (left z) q = 1) ↔
    ∀ p ∈ rename (Fin.castAdd 1) '' I ∪ {r}, eval z p = 0
  simp only [hI, zeroLocus, mem_ofPred_eq, forall_mem_union, forall_mem_image,
    forall_mem_singleton, r, map_sub, map_mul, map_one, eval_X, eval_rename, sub_eq_zero]
  rfl

private def reciprocalEquiv {m : ℕ} (X : Set (Point m)) (q : Poly m) :
    reciprocalModel X q ≃ {x : X // eval x.val q ≠ 0} where
  toFun z := ⟨⟨left z.val, z.property.1⟩, fun h => by
    have hz := z.property.2
    rw [h, mul_zero] at hz
    exact zero_ne_one hz⟩
  invFun x := ⟨Fin.append x.val.val (fun _ : Fin 1 => (eval x.val.val q)⁻¹), by
    change (_ ∧ _)
    simp only [left, right, Function.comp_def, Fin.append_left, Fin.append_right]
    exact ⟨x.val.property, inv_mul_cancel₀ x.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [left, Function.comp_def]
    · have hz := z.property.2
      have hne := (show eval (left (m := 1) z.val) q ≠ 0 from fun h => by
        rw [h, mul_zero] at hz
        exact zero_ne_one hz)
      have he := (eq_div_iff hne).2 hz
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [right, Function.comp_def, one_div] using he.symm
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp [left]

private def reciprocalPresentation {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (q : Poly m) : Poly (m + 1) →ₐ[ℝ] Localization.Away (π q) :=
  aeval (Fin.append
    (fun i => algebraMap B (Localization.Away (π q)) (π (MvPolynomial.X i)))
    (fun _ : Fin 1 => IsLocalization.Away.invSelf (π q)))

@[simp] private theorem reciprocalPresentation_rename {m : ℕ} {B : Type*} [CommRing B]
    [Algebra ℝ B] (π : Poly m →ₐ[ℝ] B) (q p : Poly m) :
    reciprocalPresentation π q (rename (Fin.castAdd 1) p) =
      algebraMap B (Localization.Away (π q)) (π p) := by
  let F := reciprocalPresentation π q
  let i : B →ₐ[ℝ] Localization.Away (π q) := IsScalarTower.toAlgHom ℝ B _
  have h : F.comp (rename (Fin.castAdd 1)) = i.comp π := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [F, i, reciprocalPresentation]
  exact DFunLike.congr_fun h p

private theorem reciprocalPresentation_surjective {m : ℕ} {B : Type*} [CommRing B]
    [Algebra ℝ B] (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m) :
    Function.Surjective (reciprocalPresentation π q) := by
  intro z
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (π q) z
  obtain ⟨p, rfl⟩ := hπ a
  refine ⟨rename (Fin.castAdd 1) p * MvPolynomial.X (Fin.natAdd m (0 : Fin 1)) ^ k, ?_⟩
  simp only [map_mul, map_pow, reciprocalPresentation_rename]
  rw [show reciprocalPresentation π q (MvPolynomial.X (Fin.natAdd m (0 : Fin 1))) =
    IsLocalization.Away.invSelf (π q) by simp [reciprocalPresentation], ← ha, mul_assoc, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private def reciprocalPoint {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m)
    (z : reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q) :
    realPoints (Localization.Away (π q)) :=
  let z₀ := reciprocalEquiv _ q z
  IsLocalization.Away.liftAlgHom (π q)
    (f := presentationPoint π hπ z₀.val)
    (isUnit_iff_ne_zero.mpr (by simpa using z₀.property))

@[simp] private theorem reciprocalPoint_base {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m)
    (z : reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q) (a : B) :
    reciprocalPoint π hπ q z (algebraMap B (Localization.Away (π q)) a) =
      presentationPoint π hπ (reciprocalEquiv _ q z).val a := by
  simp [reciprocalPoint]

@[simp] private theorem reciprocalPoint_apply {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m)
    (z : reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q) (p : Poly (m + 1)) :
    reciprocalPoint π hπ q z (reciprocalPresentation π q p) = eval z.val p := by
  have he : (reciprocalPoint π hπ q z).comp (reciprocalPresentation π q) = aeval z.val := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show MvPolynomial.X (Fin.castAdd 1 i) =
        rename (Fin.castAdd 1) (MvPolynomial.X i) by simp,
        reciprocalPresentation_rename, reciprocalPoint_base, presentationPoint_apply, eval_X]
      rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [show reciprocalPresentation π q (MvPolynomial.X (Fin.natAdd m (0 : Fin 1))) =
        IsLocalization.Away.invSelf (π q) by simp [reciprocalPresentation]]
      have hz := z.property.2
      have hne := (reciprocalEquiv _ q z).property
      have hv := congrArg (reciprocalPoint π hπ q z)
        (IsLocalization.Away.mul_invSelf (S := Localization.Away (π q)) (π q))
      simp only [map_mul, map_one, reciprocalPoint_base, presentationPoint_apply] at hv
      change eval (left z.val) q * reciprocalPoint π hπ q z (IsLocalization.Away.invSelf (π q)) = 1 at hv
      have hz' : eval (left z.val) q * z.val (Fin.natAdd m (0 : Fin 1)) = 1 :=
        (mul_comm _ _).trans hz
      exact mul_left_cancel₀ (show eval (left z.val) q ≠ 0 from hne) (hv.trans hz'.symm)
  exact DFunLike.congr_fun he p

private theorem reciprocal_vanishingIdeal {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m)
    (S : Set (Point (m + 1)))
    (hS : S ⊆ reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q)
    (hfaithful : ∀ b : B,
      (∀ z : S, presentationPoint π hπ (reciprocalEquiv _ q ⟨z.val, hS z.property⟩).val b = 0) →
      b = 0) : vanishingIdeal S = RingHom.ker (reciprocalPresentation π q).toRingHom := by
  ext p
  rw [mem_vanishingIdeal]
  let F := reciprocalPresentation π q
  change (∀ x ∈ S, eval x p = 0) ↔ F p = 0
  constructor
  · intro h
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (π q) (F p)
    have ha0 : a = 0 := hfaithful a fun z => by
      let z' : reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q := ⟨z.val, hS z.property⟩
      have he := congrArg (reciprocalPoint π hπ q z') ha
      simp only [map_mul, map_pow, reciprocalPoint_base] at he
      change reciprocalPoint π hπ q z' (reciprocalPresentation π q p) * _ = _ at he
      rw [reciprocalPoint_apply, show eval z'.val p = 0 from h z.val z.property, zero_mul] at he
      exact he.symm
    rw [ha0, map_zero] at ha
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π q)) (π q)).pow k
      |>.mul_left_inj.mp (ha.trans (zero_mul _).symm)
  · intro h z hz
    rw [← reciprocalPoint_apply π hπ q ⟨z, hS hz⟩, show reciprocalPresentation π q p = 0 from h,
      map_zero]

private def localRingEquiv_of_compatible {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (E : A ≃ₐ[ℝ] B) (φ : realPoints B) (ψ : realPoints A)
    (h : φ.comp E.toAlgHom = ψ) : localRingAt ψ ≃+* localRingAt φ := by
  apply Localization.localRingEquiv (pointIdeal ψ) (pointIdeal φ) E.toRingEquiv
  ext x
  change ψ x = 0 ↔ φ (E x) = 0
  rw [← h]
  rfl

private def coordPresentation {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (F : Poly m →ₐ[ℝ] B) (hF : Function.Surjective F) {V : Set (Point m)}
    (hV : vanishingIdeal V = RingHom.ker F.toRingHom) : coordRing V ≃ₐ[ℝ] B :=
  (Ideal.quotientEquivAlgOfEq ℝ hV).trans (presentationEquiv F hF)

@[simp] private theorem coordPresentation_apply {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (F : Poly m →ₐ[ℝ] B) (hF : Function.Surjective F) {V : Set (Point m)}
    (hV : vanishingIdeal V = RingHom.ker F.toRingHom) (p : Poly m) :
    coordPresentation F hF hV (Ideal.Quotient.mk (vanishingIdeal V) p) = F p := rfl

private theorem coordPresentation_eval {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (F : Poly m →ₐ[ℝ] B) (hF : Function.Surjective F) {V : Set (Point m)}
    (hV : vanishingIdeal V = RingHom.ker F.toRingHom) (z : V) (φ : realPoints B)
    (hφ : ∀ p, φ (F p) = eval z.val p) :
    φ.comp (coordPresentation F hF hV).toAlgHom = evalPoint z := by
  ext1 a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (vanishingIdeal V) a
  change φ (coordPresentation F hF hV (Ideal.Quotient.mk (vanishingIdeal V) p)) = eval z.val p
  rw [coordPresentation_apply, hφ]

open Filter
open scoped Topology

private def forgetReciprocal {m : ℕ} : Euclidean (m + 1) →L[ℝ] Euclidean m :=
  (ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean 1)).comp
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).toContinuousLinearMap

private theorem forgetReciprocal_apply {m : ℕ} (z : Euclidean (m + 1)) :
    forgetReciprocal z = (coordinates m).symm (left (m := 1) (coordinates (m + 1) z)) := rfl

private def adjoinReciprocal {m : ℕ} (q : Poly m) (z : Euclidean m) : Euclidean (m + 1) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm
    (z, lineCoordinates ((eval (coordinates m z) q)⁻¹))

private theorem coordinates_adjoinReciprocal {m : ℕ} (q : Poly m) (z : Euclidean m) :
    coordinates (m + 1) (adjoinReciprocal q z) =
      Fin.append (coordinates m z) (fun _ : Fin 1 => (eval (coordinates m z) q)⁻¹) := by
  rw [adjoinReciprocal, coordinates_unsplit]
  congr 1

private theorem eval_analyticAt {m : ℕ} (q : Poly m) (x : Euclidean m) :
    AnalyticAt ℝ (fun z => eval (coordinates m z) q) x :=
  AnalyticAt.aeval_mvPolynomial
    (fun j => ((ContinuousLinearMap.proj j).comp (coordinates m).toContinuousLinearMap).analyticAt x) q

private theorem adjoinReciprocal_analytic {m : ℕ} (q : Poly m) :
    AnalyticOnNhd ℝ (adjoinReciprocal q) {x | eval (coordinates m x) q ≠ 0} := by
  intro x hx
  exact (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm.toContinuousLinearMap.analyticAt _ |>.comp
    (analyticAt_id.prod (lineCoordinates.toContinuousLinearMap.analyticAt _ |>.comp
      ((eval_analyticAt q x).inv hx)))

private theorem continuous_of_extension {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {f : M → N} (hf : LocallyAnalyticExtension f) :
    Continuous (fun x => (f x).val) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨U, F, hU, hx, hF, hEq⟩ := hf x
  apply ((hF _ hx).continuousAt.comp continuous_subtype_val.continuousAt).congr
  filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hx] with y hy
  exact hEq y hy

private theorem localized_nash_lift {n m : ℕ} {M : Set (Euclidean n)}
    {X : Set (Point m)} (q : Poly m) (P : Fin n → Poly m)
    (O : Set (Euclidean m)) (hO : IsOpen O)
    (hM : IsClosed M)
    (hreg : ∀ x : X, eval x.val q ≠ 0 ↔ isNonsingularAt x)
    (hV : isAlgebraic (reciprocalModel X q))
    (hrV : isNonsingular (reciprocalModel X q))
    (e₀ : M ≃ ({y : Euclidean m | ∃ hy : coordinates m y ∈ X,
      isNonsingularAt (⟨coordinates m y, hy⟩ : X)} ∩ O : Set (Euclidean m)))
    (he₀ : IsNashDiffeomorphism e₀)
    (hP : ∀ y, (e₀.symm y).val = polynomialMap P y.val) :
    let V := reciprocalModel X q
    let U := euclidean V ∩ forgetReciprocal ⁻¹' O
    IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) ∧ IsSemialgebraic U ∧
      ∃ e : M ≃ U, IsNashDiffeomorphism e ∧
        (∀ z, (e.symm z).val = polynomialMap (fun j => rename (Fin.castAdd 1) (P j)) z.val) ∧
        ∀ x, forgetReciprocal (e x).val = (e₀ x).val := by
  let V := reciprocalModel X q
  let R := {y : Euclidean m | ∃ hy : coordinates m y ∈ X,
    isNonsingularAt (⟨coordinates m y, hy⟩ : X)}
  let U := euclidean V ∩ forgetReciprocal ⁻¹' O
  have heq (y : Euclidean m) : y ∈ R ∩ O ↔
      ∃ hy : coordinates m y ∈ X, eval (coordinates m y) q ≠ 0 ∧ y ∈ O := by
    constructor
    · rintro ⟨⟨hy, hr⟩, ho⟩
      exact ⟨hy, (hreg ⟨_, hy⟩).mpr hr, ho⟩
    · rintro ⟨hy, hne, ho⟩
      exact ⟨⟨hy, (hreg ⟨_, hy⟩).mp hne⟩, ho⟩
  let g : (R ∩ O : Set (Euclidean m)) ≃ U :=
    { toFun := fun y => ⟨adjoinReciprocal q y.val, by
        obtain ⟨hy, hne, ho⟩ := (heq y.val).mp y.property
        refine ⟨?_, ?_⟩
        · change coordinates (m + 1) (adjoinReciprocal q y.val) ∈ V
          rw [coordinates_adjoinReciprocal]
          change (_ ∧ _)
          simp only [left, right, Function.comp_def, Fin.append_left, Fin.append_right]
          exact ⟨hy, inv_mul_cancel₀ hne⟩
        · simpa [forgetReciprocal, adjoinReciprocal] using ho⟩
      invFun := fun z => ⟨forgetReciprocal z.val, by
        let z₀ := reciprocalEquiv X q ⟨coordinates (m + 1) z.val, z.property.1⟩
        apply (heq _).mpr
        rw [forgetReciprocal_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨z₀.val.property, z₀.property, z.property.2⟩⟩
      left_inv := fun y => by
        apply Subtype.ext
        simp [forgetReciprocal, adjoinReciprocal]
      right_inv := fun z => by
        apply Subtype.ext
        apply (coordinates (m + 1)).injective
        change coordinates _ (adjoinReciprocal q (forgetReciprocal z.val)) = _
        rw [coordinates_adjoinReciprocal, forgetReciprocal_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact congrArg Subtype.val ((reciprocalEquiv X q).left_inv
          ⟨coordinates (m + 1) z.val, z.property.1⟩) }
  let e := e₀.trans g
  let ν := polynomialMap (fun j => rename (Fin.castAdd 1) (P j))
  have hν (z : U) : (e.symm z).val = ν z.val := by
    change (e₀.symm (g.symm z)).val = _
    rw [hP]
    simp only [ν, polynomialMap, eval_rename]
    rfl
  have hproj (z : Euclidean (m + 1)) :
      polynomialMap (fun i : Fin m => MvPolynomial.X (Fin.castAdd 1 i)) z = forgetReciprocal z := by
    rw [forgetReciprocal_apply]
    simp only [polynomialMap, eval_X]
    rfl
  have hUeq : U = euclidean V ∩ forgetReciprocal ⁻¹' (R ∩ O) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, (g.symm ⟨z, hz⟩).property⟩
    · exact fun hz => ⟨hz.1, hz.2.2⟩
  have hVU := nashLocus hV hrV
  have hsemi : IsSemialgebraic U := by
    rw [hUeq]
    apply semialgebraic_inter hVU.2
    simpa only [← funext hproj] using
      semialgebraic_polynomial_preimage_euclidean he₀.1.2.1.2
        (fun i : Fin m => MvPolynomial.X (Fin.castAdd 1 i))
  have hUman : IsAffineNashManifold U :=
    ⟨embedded_inter_open hVU.1 (hO.preimage forgetReciprocal.continuous), hsemi⟩
  have hext : LocallyAnalyticExtension e := by
    have hg : LocallyAnalyticExtension g := by
      intro y
      refine ⟨_, adjoinReciprocal q, isOpen_ne.preimage
        (continuous_iff_continuousAt.mpr fun z => (eval_analyticAt q z).continuousAt),
        ((heq y.val).mp y.property).2.1, adjoinReciprocal_analytic q, fun _ _ => rfl⟩
    change LocallyAnalyticExtension (g ∘ e₀)
    exact LocallyAnalyticExtension.comp (f := ⇑e₀) (g := ⇑g) hg
      (IsAnalyticMap.localExtension he₀.1.2.2.1)
  have hnc : Continuous ν := continuousOn_univ.mp (polynomialMap_analytic _).continuousOn
  -- The graph of the section is a continuous equalizer over the preimage of M.
  have hclosed {T} [TopologicalSpace T] (f : T → Euclidean (m + 1)) (hf : Continuous f) :
      IsClosed (f ⁻¹' U) := by
    let C := (ν ∘ f) ⁻¹' M
    have hC : IsClosed C := hM.preimage (hnc.comp hf)
    let p : C → M := fun x => ⟨ν (f x.val), x.property⟩
    have hp : Continuous p := ((hnc.comp hf).comp continuous_subtype_val).subtype_mk _
    let D : Set C := {x | (e (p x)).val = f x.val}
    have hD : IsClosed D :=
      isClosed_eq ((continuous_of_extension hext).comp hp) (hf.comp continuous_subtype_val)
    have heqD : Subtype.val '' D = f ⁻¹' U := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        change f x.val ∈ U
        rw [← show (e (p x)).val = f x.val from hx]
        exact (e (p x)).property
      · intro ht
        let z : U := ⟨f t, ht⟩
        have hz : t ∈ C := by
          change ν (f t) ∈ M
          rw [← show (e.symm z).val = ν (f t) from hν z]
          exact (e.symm z).property
        refine ⟨⟨t, hz⟩, ?_, rfl⟩
        have hpz : p ⟨t, hz⟩ = e.symm z := Subtype.ext (hν z).symm
        change (e (p ⟨t, hz⟩)).val = f t
        rw [hpz, Equiv.apply_symm_apply]
    rw [← heqD]
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap _ hD
  have hclopen : IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) := by
    refine ⟨hclosed Subtype.val continuous_subtype_val, ?_⟩
    have h : (Subtype.val ⁻¹' U : Set (euclidean V)) =
        (forgetReciprocal ∘ Subtype.val) ⁻¹' O := by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨z.property, h⟩⟩
    rw [h]
    exact hO.preimage (forgetReciprocal.continuous.comp continuous_subtype_val)
  have heInv : IsNashMap e.symm := by
    have hmaps : MapsTo ν U M := fun z hz => hν ⟨z, hz⟩ ▸ (e.symm ⟨z, hz⟩).property
    convert JointGeometry.Nash.nashPolynomialRestrictions _ hmaps hUman he₀.1.1 using 1
    funext z
    exact Subtype.ext (hν z)
  refine ⟨hclopen, hsemi, e, ⟨?_, heInv⟩, hν, ?_⟩
  · exact JointGeometry.Nash.nashInverses e.symm heInv
      (analyticMap_of_localExtension he₀.1.1.1 hUman.1 hext)
  · intro x
    exact congrArg Subtype.val (g.left_inv (e₀ x))

private theorem realSingularLocusByMinors {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    [IsDomain B] (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π)
    (hI : vanishingIdeal (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) = RingHom.ker π.toRingHom) :
    let I := RingHom.ker π.toRingHom
    let X := zeroLocus (I : Set (Poly m))
    ∃ (c : ℕ) (b : Finset (Poly m)),
      (c : WithBot ℕ∞) + ringKrullDim B = m ∧
      (∀ g ∈ b, ∃ (f : Fin c → I) (j : Fin c ↪ Fin m),
        g = Matrix.det (fun a k => pderiv (j k) (f a).val)) ∧
      ∀ x : X, (¬ isNonsingularAt x) ↔ x.val ∈ zeroLocus (b : Set (Poly m)) := by
  let I := RingHom.ker π.toRingHom
  let X := zeroLocus (I : Set (Poly m))
  let E := presentationEquiv π hπ
  let : IsDomain (Poly m ⧸ I) := E.injective.isDomain _
  obtain ⟨c, hc, b, hb, hsing⟩ := JointGeometry.AffineCotangent.singularLocusByMinors I
  refine ⟨c, b, (ringKrullDim_eq_of_ringEquiv E.toRingEquiv) ▸ hc, hb, ?_⟩
  intro x
  rw [← hsing x.val x.property, ← JointGeometry.AffineCotangent.regularRealLocusCriterion x]
  let E' : coordRing X ≃ₐ[ℝ] Poly m ⧸ I := Ideal.quotientEquivAlgOfEq ℝ hI
  let φ := Specs.JointGeometry.AffineCotangent.quotientPoint I x.val x.property
  have hcomp : φ.comp E'.toAlgHom = evalPoint x := by
    ext1 a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (vanishingIdeal X) a
    rfl
  let L := localRingEquiv_of_compatible E' φ (evalPoint x) hcomp
  exact not_congr ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ L,
    fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ L.symm⟩

private theorem reciprocalRegular {m : ℕ} {B : Type*} [CommRing B] [Algebra ℝ B]
    (π : Poly m →ₐ[ℝ] B) (hπ : Function.Surjective π) (q : Poly m)
    (hI : vanishingIdeal (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) = RingHom.ker π.toRingHom)
    (hV : vanishingIdeal (reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q) =
      RingHom.ker (reciprocalPresentation π q).toRingHom)
    (hreg : ∀ x : zeroLocus (RingHom.ker π.toRingHom : Set (Poly m)), eval x.val q ≠ 0 → isNonsingularAt x) :
    isNonsingular (reciprocalModel (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) q) := by
  intro z
  let φ := reciprocalPoint π hπ q z
  let x := reciprocalEquiv _ q z
  let ψ := presentationPoint π hπ x.val
  let ev := evalPoint z
  let ex := evalPoint x.val
  let E := coordPresentation (reciprocalPresentation π q)
    (reciprocalPresentation_surjective π hπ q) hV
  let E₀ := coordPresentation π hπ hI
  let L := localRingEquiv_of_compatible E φ ev
    (coordPresentation_eval _ _ hV z φ (reciprocalPoint_apply π hπ q z))
  let L₀ := localRingEquiv_of_compatible E₀ ψ ex
    (coordPresentation_eval π hπ hI x.val ψ (presentationPoint_apply π hπ x.val))
  have hcomap : (pointIdeal φ).comap (algebraMap B (Localization.Away (π q))) = pointIdeal ψ := by
    ext a
    change φ (algebraMap B (Localization.Away (π q)) a) = 0 ↔ ψ a = 0
    rw [reciprocalPoint_base]
  have L₁ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (M := Submonoid.powers (π q)) (pointIdeal φ)
  let L₂ := Localization.localRingEquiv (pointIdeal ψ)
    ((pointIdeal φ).comap (algebraMap B (Localization.Away (π q)))) (RingEquiv.refl B)
    (by
      change pointIdeal ψ = ((pointIdeal φ).comap _).comap (RingHom.id B)
      rw [Ideal.comap_id, hcomap])
  exact (JointGeometry.RealAffine.localRingChange x.val z
    (L₀.trans (L₂.trans (L₁.toRingEquiv.trans L.symm)))).2.mp (hreg x.val x.property)

private theorem eval_sum_sq_ne_zero {m : ℕ} (X : Set (Point m)) (b : Finset (Poly m))
    (hb : ∀ x : X, (¬ isNonsingularAt x) ↔ x.val ∈ zeroLocus (b : Set (Poly m))) (x : X) :
    eval x.val (if isNonsingular X then 1 else ∑ g ∈ b, g ^ 2) ≠ 0 ↔ isNonsingularAt x := by
  classical
  split_ifs with h
  · simp [h x]
  · rw [map_sum]
    simp only [map_pow]
    change ¬ (∑ g ∈ b, eval x.val g ^ 2) = 0 ↔ _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun g (_ : g ∈ b) => sq_nonneg (eval x.val g))]
    simp only [sq_eq_zero_iff]
    change x.val ∉ zeroLocus (b : Set (Poly m)) ↔ _
    rw [← hb x, not_not]

set_option maxHeartbeats 800000 in
theorem localizedNormalization : LocalizedNormalization := by
  classical
  intro n d M hM hconn hclosed
  let S := coordinates n '' M
  let W := zariskiClosure S
  let A := coordRing W
  let mk : Poly n →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ (vanishingIdeal W)
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective ℝ _
  obtain ⟨hA, ⟨m, π, hπ⟩, hLift⟩ := JointGeometry.GEO13_D01_A02.nashNormalizationLift hM hconn
  let : IsDomain A := hA
  let : Algebra.FiniteType ℝ A := Algebra.FiniteType.of_surjective mk hmk
  let I := RingHom.ker π.toRingHom
  let X := zeroLocus (I : Set (Poly m))
  obtain ⟨P, O, hO, hP, e₀, he₀, hInv⟩ := hLift m π hπ
  let basePoint (x : S) : M := ⟨(coordinates n).symm x.val, by
    obtain ⟨y, hy, he⟩ := x.property
    simpa [← he] using hy⟩
  let f (x : S) : X :=
    ⟨coordinates m (e₀ (basePoint x)).val, (e₀ (basePoint x)).property.1.choose⟩
  have hf (x : S) (j : Fin n) : eval (f x).val (P j) = x.val j := by
    let t := basePoint x
    have h := hInv (e₀ t)
    rw [Equiv.symm_apply_apply] at h
    have he := congrArg (fun z => coordinates n z j) h
    simpa [t, basePoint, polynomialMap, f] using he.symm
  have hfaith : ∀ b : normalization A, (∀ x, presentationPoint π hπ (f x) b = 0) → b = 0 := by
    apply normalization_lift_separates mk hmk _ π hπ P hP f hf
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change p ∈ vanishingIdeal (zariskiClosure S)
    have hZ : vanishingIdeal (zariskiClosure S) = vanishingIdeal S := vanishingIdeal_zariskiClosure
    rw [hZ]
    exact mem_vanishingIdeal.mpr hp
  -- Compare the real and presentation ideals before applying the Jacobian criterion.
  have hI : vanishingIdeal X = I := presentation_vanishingIdeal π hπ X Subset.rfl
    (fun b hb => hfaith b fun x => hb (f x))
  obtain ⟨c, b, hc, hb, hsing⟩ := realSingularLocusByMinors π hπ hI
  let q := if isNonsingular X then 1 else ∑ g ∈ b, g ^ 2
  let V := reciprocalModel X q
  have hreg := eval_sum_sq_ne_zero X b hsing
  have hV : isAlgebraic V := reciprocal_algebraic ⟨_, rfl⟩ q
  -- Any subset carrying the lift separates the localized coordinate ring.
  have faithfulSubset (T : Set (Point (m + 1))) (hT : T ⊆ V)
      (hlift : ∀ x : S, ∃ z : T, left (m := 1) z.val = (f x).val) :
      vanishingIdeal T = RingHom.ker (reciprocalPresentation π q).toRingHom := by
    apply reciprocal_vanishingIdeal π hπ q T hT
    intro a ha
    apply hfaith a
    intro x
    obtain ⟨z, hz⟩ := hlift x
    have hh := ha z
    have hx : (reciprocalEquiv X q ⟨z.val, hT z.property⟩).val = f x := Subtype.ext hz
    rwa [hx] at hh
  have hIV : vanishingIdeal V = RingHom.ker (reciprocalPresentation π q).toRingHom := by
    apply faithfulSubset V Subset.rfl
    intro x
    have hfx : isNonsingularAt (f x) := (e₀ (basePoint x)).property.1.choose_spec
    exact ⟨(reciprocalEquiv X q).symm ⟨f x, (hreg _).mpr hfx⟩, by
      simp [reciprocalEquiv, left, Function.comp_def]⟩
  have hrV : isNonsingular V := reciprocalRegular π hπ q hI hIV (fun x => (hreg x).mp)
  let U := euclidean V ∩ forgetReciprocal ⁻¹' O
  obtain ⟨hclopen, hsemi, e, he, heInv, hproj⟩ :=
    localized_nash_lift q P O hO hclosed hreg hV hrV e₀ he₀ hInv
  have hUV : coordinates (m + 1) '' U ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1
  have hIT : vanishingIdeal (coordinates (m + 1) '' U) = vanishingIdeal V := by
    rw [hIV]
    apply faithfulSubset _ hUV
    intro x
    let t := basePoint x
    refine ⟨⟨coordinates (m + 1) (e t).val, mem_image_of_mem _ (e t).property⟩, ?_⟩
    exact congrArg (coordinates m) (hproj t)
  have hdense : zariskiClosure (coordinates (m + 1) '' U) = V := by
    unfold zariskiClosure
    rw [hIT]
    exact zariskiClosure_eq hV
  refine ⟨hA, m, π, hπ, c, b, hc, hb, hsing, hV, hrV, ?_, ?_,
    P, O, U, hP, hO, rfl, hclopen, hsemi, hdense, e, he, heInv⟩
  · let E : {x : X // eval x.val q ≠ 0} ≃ {x : X // isNonsingularAt x} :=
      Equiv.subtypeEquivRight (fun x => hreg x)
    exact ⟨(reciprocalEquiv X q).trans E, fun _ => rfl⟩
  · let F := reciprocalPresentation π q
    let E := coordPresentation F (reciprocalPresentation_surjective π hπ q) hIV
    refine ⟨E, fun p => ?_⟩
    change E (Ideal.Quotient.mk (vanishingIdeal V) (rename (Fin.castAdd 1) p)) = _
    rw [show E (Ideal.Quotient.mk (vanishingIdeal V) (rename (Fin.castAdd 1) p)) =
      F (rename (Fin.castAdd 1) p) from coordPresentation_apply F _ hIV _]
    exact reciprocalPresentation_rename π q p

end

end JointGeometry.LocalizeModel
