import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTwistResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GradedPolynomialFreeResolution
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.FiniteTwistPresentations
open Specs.SchemeFoundations.GradedPolynomialFreeResolution
open Specs.SchemeFoundations.AmbientProjectiveTwistResolution
open Specs.SchemeFoundations.DerivedSheafHom (BoundedComplex singleBounded)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open scoped AlgebraicGeometry
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

universe u

namespace SchemeFoundations.AmbientProjectiveTwistResolution

open SchemeFoundations.FiniteTwistPresentations

open private polynomialLaurent_injective allowed_polynomialLaurent
  total polyProjection polyProjection_coeff polyProjection_mul freeProjection freeProjection_mem
  freeProjection_of_mem degreesIn sum_freeProjection quotientProjection quotientProjection_mk
  quotientProjection_of_mem polynomialQuotientMap freeProjection_matrix clear_denominator
  cleared_degree homogeneous_chartProduct homogeneous_smul negativeChartPower_allowed
  negativeChartPower_mul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

variable {A : CommRingCat.{u}} {n : ℕ} {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}

private theorem total_eq_degree (e : Index n →₀ ℕ) : total e = (e.degree : ℤ) := by
  rw [Finsupp.degree_eq_sum]
  simp [total, integerExponent]

private theorem homogeneous_nat {p : Polynomial A n} {j : ℕ} (h : p.IsHomogeneous j) :
    Homogeneous (j : ℤ) p := by
  intro e he
  change total e = _
  rw [total_eq_degree]
  congr 1
  rw [Finsupp.degree_eq_weight_one]
  exact h he

/-- The degree projections descend through the homogeneous relations. -/
private def cokernelGrading {k : Type u} [Field k] {a : Fin m → ℤ} {b : Fin r → ℤ}
    (B : PolynomialMatrix (CommRingCat.of k) n a b) :
    Grading (k := k) (n := n) B.Cokernel where
  proj := quotientProjection B
  orthogonal d e x := by
    obtain ⟨y, rfl⟩ := (LinearMap.range B.linear).mkQ_surjective x
    rw [quotientProjection_mk]
    exact quotientProjection_of_mem B (show polynomialQuotientMap B (freeProjection a e y) ∈
      B.degree e from ⟨freeProjection a e y, freeProjection_mem a e y, rfl⟩) d
  sum_proj x := by
    obtain ⟨y, rfl⟩ := (LinearMap.range B.linear).mkQ_surjective x
    refine ⟨degreesIn a y, ?_⟩
    simp_rw [quotientProjection_mk, ← map_sum, sum_freeProjection]
  proj_smul j p hp d x := by
    obtain ⟨y, rfl⟩ := (LinearMap.range B.linear).mkQ_surjective x
    rw [← map_smul, quotientProjection_mk, quotientProjection_mk, ← map_smul]
    congr 1
    funext i
    change polyProjection (A := CommRingCat.of k) (n := n) (d + a i) (p * y i) =
      p * polyProjection (A := CommRingCat.of k) (n := n) (d - (j : ℤ) + a i) (y i)
    have h := polyProjection_mul (A := CommRingCat.of k) (n := n)
      (homogeneous_nat (A := CommRingCat.of k) (n := n) hp) (d - (j : ℤ) + a i) (y i)
    rw [show d - (j : ℤ) + a i + j = d + a i by omega] at h
    exact h

private theorem freeProjection_eq_shifted {k : Type u} [Field k] (a : Fin m → ℤ) (d : ℤ)
    (x : Fin m → PolynomialRing k n) :
    freeProjection (A := CommRingCat.of k) a d x =
      shiftedProject (fun j => -a j) d x := by
  funext i
  ext e
  change (polyProjection (A := CommRingCat.of k) (n := n) (d + a i) (x i)).coeff e =
    (if 0 ≤ d - -a i then MvPolynomial.homogeneousComponent (d - -a i).toNat (x i) else 0).coeff e
  rw [polyProjection_coeff, total_eq_degree, sub_neg_eq_add]
  by_cases hd : 0 ≤ d + a i
  · rw [ite_eq_left hd, MvPolynomial.coeff_homogeneousComponent]
    simp only [show ((e.degree : ℤ) = d + a i) ↔ (e.degree = (d + a i).toNat) by omega]
  · simp [hd, show (e.degree : ℤ) ≠ d + a i by omega]

private theorem linear_eq_sum_single (L : (Fin r → Polynomial A n) →ₗ[Polynomial A n]
    (Fin m → Polynomial A n)) (x : Fin r → Polynomial A n) (i : Fin m) :
    L x i = ∑ j, L (Pi.single j 1) i * x j := by
  classical
  conv_lhs => rw [show x = ∑ j, x j • Pi.single j 1 by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]]
  simp [Finset.sum_apply, mul_comm]

private theorem single_mem_freeDegree (b : Fin r → ℤ) (j : Fin r) :
    (Pi.single j (1 : Polynomial A n)) ∈ freeDegree b (-b j) := by
  intro i e he
  by_cases h : i = j
  · subst i
    simp only [Pi.single_eq_same, MvPolynomial.coeff_one] at he
    have he' : e = 0 := by by_contra hh; exact he (ite_eq_right (Ne.symm hh))
    subst e
    simp
  · simp [Pi.single_eq_of_ne h] at he

private theorem polynomialMatrix_linear_single (B : PolynomialMatrix A n a b) (j : Fin r) :
    B.linear (Pi.single j (1 : Polynomial A n)) = fun i => B.entry i j := by
  funext i
  change (∑ k : Fin r, B.entry i k * (Pi.single (M := fun _ : Fin r => Polynomial A n) j 1) k) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, mul_one]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero]

private def polynomialMatrixOfLinear (L : (Fin r → Polynomial A n) →ₗ[Polynomial A n]
    (Fin m → Polynomial A n)) (hL : ∀ d x, x ∈ freeDegree b d → L x ∈ freeDegree a d) :
    PolynomialMatrix A n a b where
  entry i j := L (Pi.single j 1) i
  homogeneous i j := by
    simpa only [sub_eq_add_neg, add_comm (a i)] using
      (hL (-b j) _ (single_mem_freeDegree b j) i : Homogeneous (-b j + a i) _)

@[simp] private theorem polynomialMatrixOfLinear_linear (L :
    (Fin r → Polynomial A n) →ₗ[Polynomial A n] (Fin m → Polynomial A n)) (hL) :
    (polynomialMatrixOfLinear (a := a) (b := b) L hL).linear = L := by
  apply LinearMap.ext
  intro x
  funext i
  exact (linear_eq_sum_single L x i).symm


section SheafMatrix

open private globalLaurent globalLaurent_eq lowerLaurent laurentOfCoeffs_coeff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
open private twistSumSections cokernel_twist_convert modelTwist_isLineBundle
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

variable (M : ProjectiveComparison A n)

private theorem polynomial_has_section {d : ℤ} {f : Polynomial A n} (hf : Homogeneous d f) :
    ∃ v : GlobalSections M.p d, RepresentsPolynomial M d f v := by
  classical
  by_cases hd : 0 ≤ d
  · let e (x : {x // x ∈ f.support}) : Lower n d :=
      ⟨⟨integerExponent n x.val, hf _ (MvPolynomial.mem_support_iff.mp x.property)⟩,
        Or.inr fun _ => Int.natCast_nonneg _⟩
    let c : Lower n d →₀ A := ∑ x ∈ f.support.attach, Finsupp.single (e x) (f.coeff x.val)
    have hu : IsIso (sectionUnit M.p d) := by
      let S := sectionsFunctor (Over.mk (Model M.p).hom)
      let T := modelTwist M.p d
      let e := (S.rightDerivedZeroIsoSelf.app T).symm ≪≫
        (sectionCohomologyIso (Model M.p).hom 0).app T
      exact e.isIso_hom
    obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (sectionUnit M.p d)).surjective
      ((M.lower d).symm c)
    have hv' : M.lower d (sectionUnit M.p d v) = c := by
      rw [hv, LinearEquiv.apply_symm_apply]
    have hchart (s : Finset (Index n)) (hs : s.Nonempty) :
        globalLaurent M d hs v = polynomialLaurent A n f := by
      rw [globalLaurent_eq, hv']
      ext t
      rw [lowerLaurent, laurentOfCoeffs_coeff]
      change Finsupp.mapDomain (fun a : Lower n d => a.val.val) c t =
        Finsupp.mapDomain (integerExponent n) f.coeff t
      rw [show Finsupp.mapDomain (fun a : Lower n d => a.val.val) c =
        Finsupp.mapDomain (integerExponent n) f.coeff by
        simp only [c, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, e]
        exact Finset.sum_attach f.support (fun x => Finsupp.single (integerExponent n x) (f.coeff x))]
    obtain ⟨g, _, hg⟩ := exists_polynomial_section M (Or.inr hd) v
    have hgf : g = f := polynomialLaurent_injective
      ((hg.2 {0} (Finset.singleton_nonempty _)).symm.trans (hchart {0} (Finset.singleton_nonempty _)))
    simpa [hgf] using (show ∃ v : GlobalSections M.p d, RepresentsPolynomial M d g v from ⟨v, hg⟩)
  · have hf0 : f = 0 := by
      ext e
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra he
      have h := hf e he
      change total e = d at h
      rw [total_eq_degree] at h
      omega
    subst f
    refine ⟨0, ?_⟩
    constructor
    · simp
    · intro s hs
      change ((M.T.sections d hs).toLinearMap
        (restrictModule le_top (0 : Γ(modelTwist M.p d, ⊤)))).val = 0
      unfold restrictModule
      rw [map_zero, map_zero]
      simp

private def matrixSection (B : PolynomialMatrix A n a b) (i : Fin m) (j : Fin r) :
    GlobalSections M.p (a i - b j) :=
  (polynomial_has_section M (B.homogeneous i j)).choose

private def sheafMatrix (B : PolynomialMatrix A n a b) : TwistSum M.p b ⟶ TwistSum M.p a :=
  biproduct.matrix fun j i => multiplyBySection M.T (matrixSection M B i j) ≫
    eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j)))

private theorem sheafMatrix_sections (B : PolynomialMatrix A n a b)
    {s : Finset (Index n)} (hs : s.Nonempty) (x : Γ(TwistSum M.p b, chart M.G s)) :
    twistSumSections M hs a ((sheafMatrix M B).app (chart M.G s) x) =
      chartMatrix B s (twistSumSections M hs b x) := by
  apply cokernel_twist_convert M hs B _ (matrixSection M B)
  · intro i j
    exact (polynomial_has_section M (B.homogeneous i j)).choose_spec
  · intro i j
    simp [sheafMatrix]

private theorem twistSum_coherent [IsNoetherianRing A] (a : Fin m → ℤ) :
    Specs.SchemeFoundations.CoherentModules.IsCoherent (TwistSum M.p a) := by
  let : IsLocallyNoetherian (P M.p) := locallyNoetherian M
  exact biproduct_coherent _ (fun i => lineBundle_coherent _ (modelTwist_isLineBundle M (a i)))

end SheafMatrix


section ChartExactness

open private laurentMonomial chartExponent allowedExponents_mul
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

private abbrev chartPower (A : CommRingCat.{u}) (s : Finset (Index n)) (k : ℕ) :=
  polynomialLaurent A n (chartProduct A s ^ k)

private def HasNumerator (s : Finset (Index n)) (x : ChartFree A s a) (k : ℕ)
    (y : Fin m → Polynomial A n) : Prop :=
  ∀ i, polynomialLaurent A n (y i) = chartPower A s k * (x i).val

private def divide (s : Finset (Index n)) (k : ℕ) (y : Fin m → Polynomial A n)
    (hy : y ∈ freeDegree a ((k : ℤ) * s.card)) : ChartFree A s a :=
  fun i => ⟨laurentMonomial (-(k • chartExponent s)) * polynomialLaurent A n (y i), by
    change HasAllowedExponents s (a i) _
    simpa only [neg_add_cancel_left] using allowedExponents_mul
      (negativeChartPower_allowed (A := A) s k) (allowed_polynomialLaurent (hy i) s)⟩

private theorem numerator_divide (s : Finset (Index n)) (k : ℕ) (y : Fin m → Polynomial A n)
    (hy : y ∈ freeDegree a ((k : ℤ) * s.card)) : HasNumerator s (divide s k y hy) k y := by
  intro i
  change _ = chartPower A s k *
    (laurentMonomial (-(k • chartExponent s)) * polynomialLaurent A n (y i))
  rw [← mul_assoc, mul_comm (chartPower A s k), negativeChartPower_mul, one_mul]

private theorem numerator_unique_section {s : Finset (Index n)} {x x' : ChartFree A s a}
    {k : ℕ} {y : Fin m → Polynomial A n} (hx : HasNumerator s x k y)
    (hx' : HasNumerator s x' k y) : x = x' := by
  funext i
  apply Subtype.ext
  have h := (hx i).symm.trans (hx' i)
  have h' := congrArg (laurentMonomial (-(k • chartExponent s)) * ·) h
  simpa only [← mul_assoc, negativeChartPower_mul, one_mul] using h'

private theorem numerator_zero (s : Finset (Index n)) (k : ℕ) :
    HasNumerator (A := A) (a := a) s 0 k 0 := by
  intro i
  simp

private theorem numerator_matrix (B : PolynomialMatrix A n a b)
    {s : Finset (Index n)} {k : ℕ} {x : ChartFree A s b} {y : Fin r → Polynomial A n}
    (hy : HasNumerator s x k y) : HasNumerator s (chartMatrix B s x) k (B.linear y) := by
  intro i
  rw [chartMatrix_apply, Finset.mul_sum]
  change polynomialLaurent A n (∑ j, B.entry i j * y j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, hy j, mul_left_comm]

/-- Exactness after clearing a common chart denominator and projecting the lift to its degree. -/
private theorem chartMatrix_exact {l : ℕ} {c : Fin l → ℤ}
    (B : PolynomialMatrix A n a b) (D : PolynomialMatrix A n b c)
    (h : Function.Exact D.linear B.linear) (s : Finset (Index n)) :
    Function.Exact (chartMatrix D s) (chartMatrix B s) := by
  intro x
  obtain ⟨k, y, hy⟩ := clear_denominator b s x
  constructor
  · intro hx
    have hy0 : B.linear y = 0 := by
      have ht := numerator_matrix B (show HasNumerator s x k y from hy)
      rw [hx] at ht
      funext i
      apply polynomialLaurent_injective
      exact (ht i).trans ((numerator_zero (a := a) s k i).symm)
    obtain ⟨z, hz⟩ := (h y).mp hy0
    let j : ℤ := (k : ℤ) * s.card
    have hp : D.linear (freeProjection c j z) = y := by
      rw [← freeProjection_matrix, hz, freeProjection_of_mem b (cleared_degree b s x k y hy), ite_eq_left rfl]
    let z' := divide s k (freeProjection c j z) (freeProjection_mem c j z)
    have ht := numerator_matrix D (numerator_divide s k _ (freeProjection_mem c j z))
    rw [hp] at ht
    exact ⟨z', numerator_unique_section ht hy⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨l, v, hv⟩ := clear_denominator c s z
    have ht := numerator_matrix B (numerator_matrix D (show HasNumerator s z l v from hv))
    rw [(h _).mpr ⟨v, rfl⟩] at ht
    exact numerator_unique_section ht (numerator_zero s l)

set_option maxHeartbeats 1400000 in
/-- Lift the graded augmentation to the free generators of the presentation. -/
private theorem lift_graded_augmentation
    (B : PolynomialMatrix A n a b) {l : ℕ} (c : Fin l → ℤ)
    (ε : (Fin l → Polynomial A n) →ₗ[Polynomial A n] B.Cokernel)
    (hε : ∀ j x, ε (freeProjection c j x) = quotientProjection B j (ε x)) :
    ∃ L : PolynomialMatrix A n a c, ∀ x, polynomialQuotientMap B (L.linear x) = ε x := by
  classical
  choose y hy using fun j : Fin l => (LinearMap.range B.linear).mkQ_surjective
    (ε (Pi.single j 1))
  let L : PolynomialMatrix A n a c :=
    ⟨fun i j => freeProjection a (-c j) (y j) i, fun i j => by
      simpa only [sub_eq_add_neg, add_comm (a i)] using freeProjection_mem a (-c j) (y j) i⟩
  refine ⟨L, fun x => ?_⟩
  have hL (j : Fin l) : L.linear (Pi.single j 1) = freeProjection a (-c j) (y j) :=
    polynomialMatrix_linear_single L j
  have hh (j : Fin l) : polynomialQuotientMap B (L.linear (Pi.single j 1)) = ε (Pi.single j 1) := by
    let v : Fin l → Polynomial A n := Pi.single j 1
    have hv : freeProjection c (-c j) v = v :=
      (freeProjection_of_mem c (single_mem_freeDegree c j) (-c j)).trans (ite_eq_left rfl)
    calc
      polynomialQuotientMap B (L.linear v) =
          polynomialQuotientMap B (freeProjection a (-c j) (y j)) :=
        congrArg (polynomialQuotientMap B) (hL j)
      _ = quotientProjection B (-c j) (polynomialQuotientMap B (y j)) :=
        (quotientProjection_mk B (-c j) (y j)).symm
      _ = quotientProjection B (-c j) (ε v) :=
        congrArg (quotientProjection B (-c j)) (hy j)
      _ = ε (freeProjection c (-c j) v) := (hε (-c j) v).symm
      _ = ε v := congrArg ε hv
  have he : (polynomialQuotientMap B).comp L.linear = ε := by
    apply (Pi.basisFun (Polynomial A n) (Fin l)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact hh j
  exact LinearMap.congr_fun he x

variable (B : PolynomialMatrix A n a b) {l : ℕ} {c : Fin l → ℤ}
variable (loc : LocalizedPresentation B) (L : PolynomialMatrix A n a c)
variable {ε : (Fin l → Polynomial A n) →ₗ[Polynomial A n] B.Cokernel}
variable (hL : ∀ x, polynomialQuotientMap B (L.linear x) = ε x)

private def chartAugmentation (s : Finset (Index n)) (x : ChartFree A s c) :
    moduleQuotient (R := RingOn A s) (E := ChartFree A s a) (LinearMap.range (loc.matrix s)) :=
  Submodule.Quotient.mk (chartMatrix L s x)

include hL in
private theorem fraction_augmentation {s : Finset (Index n)} {k : ℕ}
    {x : ChartFree A s c} {y : Fin l → Polynomial A n} (hy : HasNumerator s x k y) :
    loc.fractionMap s (chartAugmentation B loc L s x) =
      LocalizedModule.mk (ε y) (denominator A s k) := by
  rw [← hL]
  unfold chartAugmentation
  exact loc.fractionMap_apply s (chartMatrix L s x) k
    (L.linear y) (numerator_matrix L hy)

private theorem lift_homogeneous_numerator (hε : Function.Surjective ε)
    (hproj : ∀ j x, ε (freeProjection c j x) = quotientProjection B j (ε x))
    {j : ℤ} {y : Fin m → Polynomial A n} (hy : y ∈ freeDegree a j) :
    ∃ w : Fin l → Polynomial A n, w ∈ freeDegree c j ∧ ε w = polynomialQuotientMap B y := by
  obtain ⟨w, hw⟩ := hε (polynomialQuotientMap B y)
  refine ⟨freeProjection c j w, freeProjection_mem c j w, ?_⟩
  calc
    ε (freeProjection c j w) = quotientProjection B j (ε w) := hproj j w
    _ = quotientProjection B j (polynomialQuotientMap B y) :=
      congrArg (quotientProjection B j) hw
    _ = polynomialQuotientMap B y :=
      (quotientProjection_mk B j y).trans
        (congrArg (polynomialQuotientMap B) ((freeProjection_of_mem a hy j).trans (ite_eq_left rfl)))

include hL in
private theorem chartAugmentation_lifts_numerator
    (hε : Function.Surjective ε)
    (hproj : ∀ j x, ε (freeProjection c j x) = quotientProjection B j (ε x))
    (s : Finset (Index n)) (x : ChartFree A s a) :
    ∃ t : ChartFree A s c, chartAugmentation B loc L s t = Submodule.Quotient.mk x := by
  obtain ⟨k, y, hy⟩ := clear_denominator a s x
  obtain ⟨w, hdeg, hw⟩ := lift_homogeneous_numerator B hε hproj (cleared_degree a s x k y hy)
  refine ⟨divide s k w hdeg, loc.fractionMap_injective s ?_⟩
  calc
    _ = LocalizedModule.mk (ε w) (denominator A s k) :=
      fraction_augmentation B loc L hL (numerator_divide s k w hdeg)
    _ = LocalizedModule.mk (polynomialQuotientMap B y) (denominator A s k) :=
      congrArg (fun v : B.Cokernel => LocalizedModule.mk v (denominator A s k)) hw
    _ = _ := (loc.fractionMap_apply s x k y hy).symm

include hL in
private theorem chartAugmentation_exact {p : ℕ} {e : Fin p → ℤ}
    (D : PolynomialMatrix A n c e) (h : Function.Exact D.linear ε)
    (s : Finset (Index n)) : Function.Exact (chartMatrix D s) (chartAugmentation B loc L s) := by
  intro x
  constructor
  · intro hx
    obtain ⟨k, y, hy⟩ := clear_denominator c s x
    have ht := fraction_augmentation B loc L hL (show HasNumerator s x k y from hy)
    rw [hx, map_zero] at ht
    have ht' : LocalizedModule.mk (ε y) (denominator A s k) =
        LocalizedModule.mk (0 : B.Cokernel) (denominator A s 0) :=
      ht.symm.trans (LocalizedModule.zero_mk _).symm
    -- Vanishing of the localized class can require another power of the chart product.
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := LocalizedModule.mk_eq.mp ht'
    have hz : ε (chartProduct A s ^ l • y) = 0 := by
      simpa only [Submonoid.smul_def, denominator, pow_zero, one_smul, smul_zero, map_smul] using hl
    obtain ⟨w, hw⟩ := (h _).mp hz
    let j : ℤ := ((k + l : ℕ) : ℤ) * s.card
    have hy' : chartProduct A s ^ l • y ∈ freeDegree c j := by
      simpa only [j, Nat.cast_add, add_mul, add_comm ((k : ℤ) * s.card)] using
        homogeneous_smul (homogeneous_chartProduct s l) y (cleared_degree c s x k y hy)
    have hw' : D.linear (freeProjection e j w) = chartProduct A s ^ l • y := by
      rw [← freeProjection_matrix, hw, freeProjection_of_mem c hy', ite_eq_left rfl]
    have ht' : HasNumerator s x (k + l) (chartProduct A s ^ l • y) := by
      intro i
      change polynomialLaurent A n (chartProduct A s ^ l * y i) =
        polynomialLaurent A n (chartProduct A s ^ (k + l)) * (x i).val
      rw [map_mul, hy, pow_add, map_mul]
      ring
    refine ⟨divide s (k + l) _ (freeProjection_mem e j w), ?_⟩
    have ht'' := numerator_matrix D (numerator_divide s (k + l) _ (freeProjection_mem e j w))
    rw [hw'] at ht''
    exact numerator_unique_section ht'' ht'
  · rintro ⟨w, rfl⟩
    obtain ⟨k, y, hy⟩ := clear_denominator e s w
    apply loc.fractionMap_injective s
    rw [fraction_augmentation B loc L hL (numerator_matrix D (show HasNumerator s w k y from hy)),
      (h _).mpr ⟨y, rfl⟩, LocalizedModule.zero_mk, map_zero]

end ChartExactness


section SheafExactness

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open private chart_affine chart_covers from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
open private affine_cover_hom_ext twistSumSections twistSumSections_apply localCokernel_surjective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

variable [IsNoetherianRing A] (M : ProjectiveComparison A n)
variable {D E F : (P M.p).Modules} {f : D ⟶ E} {g : E ⟶ F}

/-- Exactness of a sequence of coherent sheaves can be verified on the standard affine charts. -/
private theorem exact_of_chart_exact
    (hD : Specs.SchemeFoundations.CoherentModules.IsCoherent D) (hE : Specs.SchemeFoundations.CoherentModules.IsCoherent E)
    (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    (h : ∀ i : Index n, Function.Exact (f.app (chart M.G {i})) (g.app (chart M.G {i}))) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact := by
  have w : f ≫ g = 0 := by
    apply affine_cover_hom_ext (coherent_isQuasicoherent hD) (Cover M.G)
      (fun i => chart_affine M.C (Finset.singleton_nonempty i.down)) (chart_covers M.C)
    intro i
    ext x
    exact (h i.down _).mpr ⟨x, rfl⟩
  refine ⟨w, (ShortComplex.exact_iff_epi_kernel_lift _).mpr ?_⟩
  let : IsLocallyNoetherian (P M.p) := locallyNoetherian M
  have hk := (CoherentModules.coherent_kernel_cokernel g hE hF).1
  apply epi_of_affine_chart_surjective _ (coherent_isQuasicoherent hk) (Cover M.G)
    (fun i => chart_affine M.C (Finset.singleton_nonempty i.down)) (chart_covers M.C)
  intro i y
  let U := chart M.G {i.down}
  have hz : g.app U ((kernel.ι g).app U y) = 0 := by
    change ((kernel.ι g ≫ g).app U) y = _
    simp
  obtain ⟨x, hx⟩ := (h i.down _).mp hz
  have hinj : Function.Injective ((kernel.ι g).app U) := by
    apply (ModuleCat.mono_iff_injective ((sectionsOn (P M.p) U).map (kernel.ι g))).mp
    let W := SheafOfModules.evaluation (P M.p).ringCatSheaf (op U)
    let : PreservesFiniteLimits W := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
    let : PreservesLimitsOfShape WalkingCospan W := PreservesFiniteLimits.preservesFiniteLimits _
    have hmono : Mono (kernel.ι g) := by
      let c := KernelFork.ofι (kernel.ι g) (kernel.condition g)
      have hc := mono_of_isLimit_fork (c := c) (kernelIsKernel g)
      simpa only [c, Fork.ι_ofι] using hc
    exact @Functor.map_mono _ _ _ _ W (preservesMonomorphisms_of_preservesLimitsOfShape W)
      _ _ (kernel.ι g) hmono
  refine ⟨x, hinj ?_⟩
  change ((kernel.lift g f w ≫ kernel.ι g).app U) x = _
  simpa only [kernel.lift_ι] using hx

private theorem sheafMatrix_exact {l : ℕ} {c : Fin l → ℤ}
    (B : PolynomialMatrix A n a b) (D : PolynomialMatrix A n b c)
    (h : Function.Exact D.linear B.linear) :
    ∃ w : sheafMatrix M D ≫ sheafMatrix M B = 0,
      (ShortComplex.mk (sheafMatrix M D) (sheafMatrix M B) w).Exact := by
  apply exact_of_chart_exact M (twistSum_coherent M c) (twistSum_coherent M b)
    (twistSum_coherent M a)
  intro i x
  let hs := Finset.singleton_nonempty i
  have he := chartMatrix_exact B D h {i} (twistSumSections M hs b x)
  constructor
  · intro hx
    have hz := (sheafMatrix_sections M B hs x).symm.trans
      (by rw [hx, map_zero])
    obtain ⟨y, hy⟩ := he.mp hz
    obtain ⟨z, rfl⟩ := (twistSumSections M hs c).surjective y
    refine ⟨z, (twistSumSections M hs b).injective ?_⟩
    rwa [sheafMatrix_sections]
  · rintro ⟨y, rfl⟩
    apply (twistSumSections M hs a).injective
    rw [sheafMatrix_sections, sheafMatrix_sections, map_zero]
    exact (chartMatrix_exact B D h {i} _).mpr ⟨_, rfl⟩

variable (Q : Presentation M F) {l : ℕ} {c : Fin l → ℤ}
variable (L : PolynomialMatrix A n Q.a c)
variable {ε : (Fin l → Polynomial A n) →ₗ[Polynomial A n] Q.B.Cokernel}
variable (hL : ∀ x, polynomialQuotientMap Q.B (L.linear x) = ε x)

private abbrev augmentation : TwistSum M.p c ⟶ F := sheafMatrix M L ≫ Q.q

omit [IsNoetherianRing A] in
private theorem augmentation_sections {s : Finset (Index n)} (hs : s.Nonempty)
    (x : Γ(TwistSum M.p c, chart M.G s)) :
    (Q.sections hs).toLinearMap ((augmentation M Q L).app (chart M.G s) x) =
      chartAugmentation Q.B Q.localized L s (twistSumSections M hs c x) := by
  change (Q.sections hs).toLinearMap (Q.q.app (chart M.G s)
    ((sheafMatrix M L).app (chart M.G s) x)) = _
  rw [Q.quotient_on_chart]
  change Submodule.Quotient.mk _ = _
  congr 1
  exact (funext (twistSumSections_apply M hs Q.a _)).symm.trans
    (sheafMatrix_sections M L hs x)

include hL in
private theorem augmentation_epi (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F) (hε : Function.Surjective ε)
    (hp : ∀ j x, ε (freeProjection c j x) = quotientProjection Q.B j (ε x)) :
    Epi (augmentation M Q L) := by
  apply epi_of_affine_chart_surjective _ (coherent_isQuasicoherent hF) (Cover M.G)
    (fun i => chart_affine M.C (Finset.singleton_nonempty i.down)) (chart_covers M.C)
  intro i y
  let hs := Finset.singleton_nonempty i.down
  have hsurj := localCokernel_surjective M hs Q.relationMap Q.q Q.zero Q.cokernel
    (coherent_isQuasicoherent (twistSum_coherent M Q.b))
    (coherent_isQuasicoherent (twistSum_coherent M Q.a)) (coherent_isQuasicoherent hF)
  obtain ⟨v, hv⟩ := hsurj y
  let x := twistSumSections M hs Q.a v
  have hx : Submodule.Quotient.mk x = (Q.sections hs).toLinearMap y := by
    rw [← hv, Q.quotient_on_chart]
    congr 1
    exact funext (twistSumSections_apply M hs Q.a v)
  obtain ⟨t, ht⟩ := chartAugmentation_lifts_numerator Q.B Q.localized L hL hε hp {i.down} x
  obtain ⟨z, hz⟩ := (twistSumSections M hs c).surjective t
  have hchart := augmentation_sections M Q L hs z
  rw [hz] at hchart
  have hval : (Q.sections hs).toLinearMap ((augmentation M Q L).app (chart M.G {i.down}) z) =
      (Q.sections hs).toLinearMap y := hchart.trans (ht.trans hx)
  exact ⟨z, (Q.sections hs).bijective.injective hval⟩

include hL in
private theorem augmentation_exact (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    {p : ℕ} {e : Fin p → ℤ} (D : PolynomialMatrix A n c e) (h : Function.Exact D.linear ε) :
    ∃ w : sheafMatrix M D ≫ augmentation M Q L = 0,
      (ShortComplex.mk (sheafMatrix M D) (augmentation M Q L) w).Exact := by
  apply exact_of_chart_exact M (twistSum_coherent M e) (twistSum_coherent M c) hF
  intro i x
  let hs := Finset.singleton_nonempty i
  have he := chartAugmentation_exact Q.B Q.localized L hL D h {i} (twistSumSections M hs c x)
  constructor
  · intro hx
    have hz := (augmentation_sections M Q L hs x).symm.trans (by rw [hx, map_zero])
    obtain ⟨y, hy⟩ := he.mp hz
    obtain ⟨z, rfl⟩ := (twistSumSections M hs e).surjective y
    refine ⟨z, (twistSumSections M hs c).injective ?_⟩
    rwa [sheafMatrix_sections]
  · rintro ⟨y, rfl⟩
    apply (Q.sections hs).bijective.injective
    rw [augmentation_sections, sheafMatrix_sections, map_zero]
    exact (chartAugmentation_exact Q.B Q.localized L hL D h {i} _).mpr ⟨_, rfl⟩

end SheafExactness


section Assembly

open HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
private theorem chainAugmentation_quasiIso {C : Type*} [Category C] [Abelian C]
    (X : ℕ → C) (d : ∀ i, X (i + 1) ⟶ X i) (sq : ∀ i, d (i + 1) ≫ d i = 0)
    {F : C} (q : X 0 ⟶ F) (w : d 0 ≫ q = 0) [Epi q]
    (h₀ : (ShortComplex.mk (d 0) q w).Exact)
    (h : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (sq i)).Exact) :
    let K := ChainComplex.of X d sq
    QuasiIso ((ChainComplex.toSingle₀Equiv K F).symm ⟨q, by rw [show K.d 1 0 = d 0 from ChainComplex.of_d X d 0]; exact w⟩) := by
  dsimp only
  let K := ChainComplex.of X d sq
  let q' := (ChainComplex.toSingle₀Equiv K F).symm ⟨q, by rw [show K.d 1 0 = d 0 from ChainComplex.of_d X d 0]; exact w⟩
  change QuasiIso q'
  constructor
  intro i
  cases i with
  | zero =>
      have hp : (ComplexShape.down ℕ).prev 0 = 1 :=
        (ComplexShape.down ℕ).prev_eq' rfl
      have hn : (ComplexShape.down ℕ).next 0 = 0 :=
        (ComplexShape.down ℕ).next_eq_self' _ (by intro j hj; change j + 1 = 0 at hj; omega)
      rw [quasiIsoAt_iff' q' 1 0 0 hp hn, ShortComplex.quasiIso_iff]
      let S := K.sc' 1 0 0
      let T := ((ChainComplex.single₀ C).obj F).sc' 1 0 0
      let φ : S ⟶ T := (shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map q'
      change IsIso (ShortComplex.homologyMap φ)
      have hSg : S.g = 0 := K.shape 0 0 (by simp)
      have hTg : T.g = 0 := single_obj_d (ComplexShape.down ℕ) 0 F 0 0
      have hTf : T.f = 0 := single_obj_d (ComplexShape.down ℕ) 0 F 1 0
      have hd : S.f = d 0 := ChainComplex.of_d X d 0
      have hw : S.f ≫ q = 0 := by rwa [hd]
      have hc : IsColimit (CokernelCofork.ofπ q hw) := by
        generalize hf : S.f = f at hw ⊢
        rw [hf] at hd
        subst f
        exact h₀.gIsCokernel
      have hq' : φ.τ₂ = q := ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := K) (X := F) q _
      have hcomp : ShortComplex.opcyclesMap φ =
          (S.isoOpcyclesOfIsColimit hc).inv ≫ T.pOpcycles := by
        rw [← cancel_epi S.pOpcycles, ShortComplex.p_opcyclesMap, ← Category.assoc,
          ShortComplex.pOpcycles_π_isoOpcyclesOfIsColimit_inv, hq']
        rfl
      have := T.isIso_pOpcycles hTf
      have : IsIso (ShortComplex.opcyclesMap φ) := by rw [hcomp]; infer_instance
      have := S.isIso_homologyι hSg
      have := T.isIso_homologyι hTg
      have : IsIso (ShortComplex.homologyMap φ ≫ T.homologyι) := by
        rw [ShortComplex.homologyι_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ T.homologyι
  | succ i =>
      apply (quasiIsoAt_iff_exactAt' q' _ (ExactAt.of_isZero
        (isZero_single_obj_X (ComplexShape.down ℕ) 0 F _ (Nat.succ_ne_zero i)))).mpr
      apply (K.exactAt_iff' (i + 2) (i + 1) i ((ComplexShape.down ℕ).prev_eq' (i := i + 1) (j := i + 2) rfl)
        ((ComplexShape.down ℕ).next_eq' (i := i + 1) (j := i) rfl)).mpr
      have hIso : ShortComplex.mk (d (i + 1)) (d i) (sq i) ≅ K.sc' (i + 2) (i + 1) i := by
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
          exact ChainComplex.of_d X d (i + 1)
        · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
          exact ChainComplex.of_d X d i
      exact ShortComplex.exact_of_iso hIso (h i)


private def HasTwistResolution (X : Scheme.{u}) (T : ℤ → X.Modules) (F : X.Modules) : Prop :=
  ∃ (K : BoundedComplex X) (q : K ⟶ (singleBounded X 0).obj F),
    QuasiIso q.hom ∧
    ∀ i : ℤ, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ biproduct (fun j => T (a j)))

private theorem hasTwistResolution_of_chain {X : Scheme.{u}} (T : ℤ → X.Modules)
    (F : X.Modules) {r : ℕ → ℕ} (s : ∀ i, Fin (r i) → ℤ)
    (d : ∀ i, biproduct (fun j => T (s (i + 1) j)) ⟶ biproduct (fun j => T (s i j)))
    (sq : ∀ i, d (i + 1) ≫ d i = 0)
    (q : biproduct (fun j => T (s 0 j)) ⟶ F) (w : d 0 ≫ q = 0) [Epi q]
    (h₀ : (ShortComplex.mk (d 0) q w).Exact)
    (h : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (sq i)).Exact)
    {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    HasTwistResolution X T F := by
  classical
  let V (i : ℕ) := biproduct (fun j => T (s i j))
  let K := ChainComplex.of V d sq
  let e := ComplexShape.embeddingDownNat
  have hz (m : ℕ) (a : Fin m → ℤ) (hm : m = 0) :
      IsZero (biproduct (fun j => T (a j))) := by
    subst m
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext
    intro j
    exact Fin.elim0 j
  have hge : CochainComplex.IsStrictlyGE (K.extend e) (-(N : ℤ)) := by
    constructor
    intro i hi
    by_cases he : ∃ j : ℕ, e.f j = i
    · obtain ⟨j, hj⟩ := he
      apply (hz (r j) (s j) (hr j ?_)).of_iso (K.extendXIso e hj)
      by_contra! hle
      apply hi ((i + N).toNat)
      change -(N : ℤ) + ((i + N).toNat : ℤ) = i
      change -(j : ℤ) = i at hj
      omega
    · exact K.isZero_extend_X e i (fun j hj => he ⟨j, hj⟩)
  let K' : BoundedComplex X := ⟨K.extend e, ⟨⟨_, hge⟩, ⟨0, inferInstance⟩⟩⟩
  let α := (ChainComplex.toSingle₀Equiv K F).symm ⟨q, by rw [show K.d 1 0 = d 0 from ChainComplex.of_d V d 0]; exact w⟩
  have : QuasiIso α := chainAugmentation_quasiIso V d sq q w h₀ h
  have : QuasiIso (extendMap α e) := (quasiIso_extendMap_iff α e).2 inferInstance
  let β := extendSingleIso e F (i := 0) (i' := 0) (by simp [e])
  refine ⟨K', ObjectProperty.homMk (extendMap α e ≫ β.hom), ?_, ?_⟩
  · change QuasiIso (extendMap α e ≫ β.hom)
    infer_instance
  ·
    intro i
    by_cases hi : ∃ j : ℕ, e.f j = i
    · obtain ⟨j, hj⟩ := hi
      exact ⟨r j, s j, ⟨K.extendXIso e hj⟩⟩
    · refine ⟨0, Fin.elim0, ⟨?_⟩⟩
      exact (K.isZero_extend_X e i (fun j hj => hi ⟨j, hj⟩)).iso (hz 0 Fin.elim0 rfl)

private theorem resolutionOfPresentation {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) {F : (P M.p).Modules}
    (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F) (Q : Presentation M F) :
    HasTwistResolution (P M.p) (modelTwist M.p) F := by
  let : Module.Finite (PolynomialRing k n) Q.B.Cokernel := Q.finite
  obtain ⟨r, shift, ε, δ, hr, hε, h₀, hδ, hp, hproj⟩ :=
    SchemeFoundations.GradedPolynomialFreeResolution.gradedFreeResolution
      k n Q.B.Cokernel (cokernelGrading Q.B)
  let a (i : ℕ) (j : Fin (r i)) := -shift i j
  have hε' (j : ℤ) (x : Fin (r 0) → PolynomialRing k n) :
      ε (freeProjection (A := CommRingCat.of k) (a 0) j x) =
        quotientProjection Q.B j (ε x) := by
    simpa only [freeProjection_eq_shifted, a, neg_neg, cokernelGrading] using hp j x
  obtain ⟨L, hL⟩ := lift_graded_augmentation Q.B (a 0) ε hε'
  have hδ' (i : ℕ) (j : ℤ) (x : Fin (r (i + 1)) → PolynomialRing k n)
      (hx : x ∈ freeDegree (A := CommRingCat.of k) (a (i + 1)) j) :
      δ i x ∈ freeDegree (A := CommRingCat.of k) (a i) j := by
    have hx' : freeProjection (A := CommRingCat.of k) (a (i + 1)) j x = x := by
      rw [freeProjection_of_mem _ hx, ite_eq_left rfl]
    have he : δ i (freeProjection (A := CommRingCat.of k) (a (i + 1)) j x) =
        freeProjection (A := CommRingCat.of k) (a i) j (δ i x) := by
      simpa only [freeProjection_eq_shifted, a, neg_neg] using hproj i j x
    rw [hx'] at he
    rw [he]
    exact freeProjection_mem _ _ _
  let B (i : ℕ) := polynomialMatrixOfLinear (A := CommRingCat.of k) (n := n) (a := a i) (b := a (i + 1)) (δ i) (hδ' i)
  let d (i : ℕ) := sheafMatrix M (B i)
  have h (i : ℕ) : ∃ w : d (i + 1) ≫ d i = 0, (ShortComplex.mk (d (i + 1)) (d i) w).Exact :=
    sheafMatrix_exact M (B i) (B (i + 1)) (by simpa [B] using hδ i)
  choose sq hs using h
  obtain ⟨w, hw⟩ := augmentation_exact M Q L hL hF (B 0) (by simpa [B] using h₀)
  have := augmentation_epi M Q L hL hF hε hε'
  exact hasTwistResolution_of_chain (modelTwist M.p) F a d sq _ w hw hs hr

private theorem transportResolution {X Y : Scheme.{u}} (e : X = Y)
    {T : ℤ → X.Modules} {T' : ℤ → Y.Modules}
    (h : ∀ d, T d = cast (congrArg (fun X : Scheme.{u} => X.Modules) e.symm) (T' d)) :
    (∀ F : X.Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F → HasTwistResolution X T F) ↔
      (∀ F : Y.Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F → HasTwistResolution Y T' F) := by
  subst Y
  have : T = T' := funext h
  subst T'
  rfl

private theorem resolutionOnActualSpace {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) n) :
    let A := CommRingCat.of k
    let Y := Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec A) n
    (∀ F : Y.left.Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F → HasTwistResolution Y.left (twist A n) F) ↔
      (∀ F : (P M.p).Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F →
        HasTwistResolution (P M.p) (modelTwist M.p) F) := by
  exact transportResolution (congrArg Over.left (model_eq (CommRingCat.of k) n M.p)) M.actual_twist

/-- A coherent sheaf on projective space over a field has a bounded resolution by twist sums. -/
theorem finiteTwistResolution : finiteTwistResolutionType.{u} := by
  intro k _ n M
  obtain ⟨M₀, h⟩ := finiteTwistPresentation (CommRingCat.of k) n
  apply (resolutionOnActualSpace M).mp
  apply (resolutionOnActualSpace M₀).mpr
  intro F hF
  obtain ⟨Q⟩ := h F hF
  exact resolutionOfPresentation M₀ hF Q

end Assembly

end SchemeFoundations.AmbientProjectiveTwistResolution
