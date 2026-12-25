import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealAffine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCotangent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Smooth.GeometricClosedPointRegularity
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight

namespace JointGeometry.AffineCotangent

open RealAffine MvPolynomial IsLocalRing
noncomputable section

abbrev linearPart := @Specs.JointGeometry.AffineCotangent.linearPart
abbrev quotientPoint := @Specs.JointGeometry.AffineCotangent.quotientPoint

variable {n : ℕ}

private abbrev evalIdeal (x : Point n) : Ideal (Poly n) :=
  pointIdeal (MvPolynomial.aeval x)

@[simp] private theorem mem_evalIdeal (x : Point n) (p : Poly n) :
    p ∈ evalIdeal x ↔ MvPolynomial.eval x p = 0 := Iff.rfl

private def centeredVar (x : Point n) (i : Fin n) : Poly n := X i - C (x i)

@[simp] private theorem centeredVar_mem (x : Point n) (i : Fin n) :
    centeredVar x i ∈ evalIdeal x := by simp [centeredVar]

private def gradient (x : Point n) : Poly n →ₗ[ℝ] Point n where
  toFun := linearPart x
  map_add' p q := by ext i; simp [Specs.JointGeometry.AffineCotangent.linearPart]
  map_smul' r p := by
    ext i
    simp [Specs.JointGeometry.AffineCotangent.linearPart, MvPolynomial.smul_eq_C_mul]

private theorem grad_mul (x : Point n) (p q : Poly n) :
    gradient x (p * q) = eval x p • gradient x q + eval x q • gradient x p := by
  ext i
  simp [gradient, Specs.JointGeometry.AffineCotangent.linearPart]

@[simp] private theorem grad_C (x : Point n) (r : ℝ) : gradient x (C r) = 0 := by
  ext i
  simp [gradient, Specs.JointGeometry.AffineCotangent.linearPart]

@[simp] private theorem grad_X (x : Point n) (i : Fin n) :
    gradient x (X i) = Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [gradient, Specs.JointGeometry.AffineCotangent.linearPart, pderiv_X, h]

@[simp] private theorem grad_centeredVar (x : Point n) (i : Fin n) :
    gradient x (centeredVar x i) = Pi.single i 1 := by simp [centeredVar]

private def linearPolynomial (x : Point n) : Point n →ₗ[ℝ] Poly n :=
  ∑ i : Fin n, (LinearMap.proj i : Point n →ₗ[ℝ] ℝ).smulRight (centeredVar x i)

private theorem linearPolynomial_apply (x : Point n) (v : Point n) :
    linearPolynomial x v = ∑ i, v i • centeredVar x i := by
  simp [linearPolynomial, LinearMap.sum_apply]

@[simp] private theorem linearPolynomial_single (x : Point n) (i : Fin n) :
    linearPolynomial x (Pi.single i 1) = centeredVar x i := by
  simp [linearPolynomial_apply, Pi.single_apply]

private theorem linearPolynomial_mem (x : Point n) (v : Point n) :
    linearPolynomial x v ∈ evalIdeal x := by
  rw [linearPolynomial_apply]
  apply (evalIdeal x).sum_mem
  intro i _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (evalIdeal x).mul_mem_left _ (centeredVar_mem x i)

@[simp] private theorem gradient_linearPolynomial (x : Point n) (v : Point n) :
    gradient x (linearPolynomial x v) = v := by
  rw [linearPolynomial_apply, map_sum]
  simp only [map_smul, grad_centeredVar]
  simp [Pi.single_apply, Finset.sum_ite_eq, Pi.smul_apply, funext_iff, Finset.sum_apply]

/-- The first-order Taylor identity modulo the square of the evaluation ideal. -/
private theorem first_order (x : Point n) (p : Poly n) :
    p - C (eval x p) - linearPolynomial x (gradient x p) ∈ evalIdeal x ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using (evalIdeal x ^ 2).add_mem hp hq
  | mul_X p i hp =>
      have hm : (p - C (eval x p)) * centeredVar x i ∈ evalIdeal x ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (by simp) (centeredVar_mem x i)
      have hk := (evalIdeal x ^ 2).mul_mem_left (C (x i)) hp
      rw [map_mul, eval_X, grad_mul, map_add, map_smul, map_smul, grad_X,
        linearPolynomial_single]
      convert (evalIdeal x ^ 2).add_mem hm hk using 1
      simp only [centeredVar, MvPolynomial.smul_eq_C_mul, map_mul, eval_X]
      ring

private def gradientOnIdeal (x : Point n) : (evalIdeal x).Cotangent →ₗ[ℝ] Point n :=
  Ideal.Cotangent.lift ((gradient x).comp ((evalIdeal x).restrictScalars ℝ).subtype) (by
    intro p q
    change gradient x (p.val * q.val) = 0
    rw [grad_mul, (mem_evalIdeal x p.val).mp p.prop, (mem_evalIdeal x q.val).mp q.prop]
    simp)

@[simp] private theorem gradientOnIdeal_apply (x : Point n) (p : evalIdeal x) :
    gradientOnIdeal x ((evalIdeal x).toCotangent p) = gradient x p :=
  Ideal.Cotangent.lift_toCotangent _ _ _

private def linearPartEquiv (x : Point n) : (evalIdeal x).Cotangent ≃ₗ[ℝ] Point n :=
  LinearEquiv.ofBijective (gradientOnIdeal x) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro t ht
      obtain ⟨p, rfl⟩ := (evalIdeal x).toCotangent_surjective t
      have hp : gradient x p = 0 := by simpa using (LinearMap.mem_ker.mp ht)
      have he := first_order x p.val
      rw [(mem_evalIdeal x p.val).mp p.prop, hp, map_zero, map_zero, sub_zero, sub_zero] at he
      exact (Submodule.mem_bot ℝ).mpr (((evalIdeal x).toCotangent_eq_zero p).mpr he)
    · intro v
      refine ⟨(evalIdeal x).toCotangent ⟨linearPolynomial x v, linearPolynomial_mem x v⟩, ?_⟩
      simp)

private theorem algPoint_surj {A : Type*} [CommRing A] [Algebra ℝ A] (φ : A →ₐ[ℝ] ℝ) :
    Function.Surjective φ :=
  fun r => ⟨algebraMap ℝ A r, φ.commutes r⟩

private def localCotangentMap {A : Type*} [CommRing A] [Algebra ℝ A] (φ : realPoints A) :
    (pointIdeal φ).Cotangent →ₗ[ℝ] CotangentSpace (localRingAt φ) :=
  Ideal.mapCotangent _ _ (IsScalarTower.toAlgHom ℝ A (localRingAt φ))
    (IsLocalization.AtPrime.under_maximalIdeal (localRingAt φ) (pointIdeal φ)).ge

private theorem localCotangentMap_bijective {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) : Function.Bijective (localCotangentMap φ) := by
  let m := pointIdeal φ
  let L := localRingAt φ
  let M := maximalIdeal L
  have hM : M.comap (algebraMap A L) = m := IsLocalization.AtPrime.under_maximalIdeal L m
  have hM2 : (M ^ 2).comap (algebraMap A L) = m ^ 2 :=
    IsLocalization.AtPrime.under_maximalIdeal_pow m L 2
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨p, rfl⟩ := m.toCotangent_surjective z
    have hzp : M.toCotangent ⟨algebraMap A L p.val, hM.ge p.prop⟩ = 0 :=
      LinearMap.mem_ker.mp hz
    rw [Ideal.toCotangent_eq_zero] at hzp
    apply (Submodule.mem_bot ℝ).mpr
    rw [Ideal.toCotangent_eq_zero, ← hM2]
    exact hzp
  · intro z
    obtain ⟨p, rfl⟩ := M.toCotangent_surjective z
    let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow m L 2
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk (M ^ 2) p.val))
    have he : Ideal.Quotient.mk (M ^ 2) (algebraMap A L a) =
        Ideal.Quotient.mk (M ^ 2) p.val := by
      change e (Ideal.Quotient.mk (m ^ 2) a) = _
      rw [ha, e.apply_symm_apply]
    have he' := Ideal.Quotient.eq.mp he
    have ham : a ∈ m := by
      rw [← hM, Ideal.mem_comap]
      exact (M.sub_mem_iff_left p.prop).mp (Ideal.pow_le_self two_ne_zero he')
    refine ⟨m.toCotangent ⟨a, ham⟩, ?_⟩
    change M.toCotangent ⟨algebraMap A L a, hM.ge ham⟩ = M.toCotangent p
    rw [Ideal.toCotangent_eq]
    exact he'

private def quotientCotangentMap (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I) :
    (evalIdeal x).Cotangent →ₗ[ℝ] (pointIdeal (quotientPoint I x hx)).Cotangent :=
  Ideal.mapCotangent _ _ (Ideal.Quotient.mkₐ ℝ I) (by
    intro p hp
    exact hp)

private theorem quotient_map_eq (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I) :
    (evalIdeal x).map (Ideal.Quotient.mk I) = pointIdeal (quotientPoint I x hx) := by
  rw [← show (pointIdeal (quotientPoint I x hx)).comap (Ideal.Quotient.mk I) = evalIdeal x from rfl,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

private theorem quotientCotangentMap_surjective (I : Ideal (Poly n)) (x : Point n)
    (hx : x ∈ zeroLocus I) : Function.Surjective (quotientCotangentMap I x hx) := by
  intro z
  let m := pointIdeal (quotientPoint I x hx)
  obtain ⟨q, rfl⟩ := m.toCotangent_surjective z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective q.val
  have hp' : p ∈ evalIdeal x := by
    change Ideal.Quotient.mk I p ∈ m
    rw [hp]
    exact q.prop
  refine ⟨(evalIdeal x).toCotangent ⟨p, hp'⟩, ?_⟩
  change m.toCotangent ⟨Ideal.Quotient.mk I p, hp'⟩ = m.toCotangent q
  exact congrArg m.toCotangent (Subtype.ext hp)

private theorem quotientCotangentMap_zero (I : Ideal (Poly n)) (x : Point n)
    (hx : x ∈ zeroLocus I) (p : evalIdeal x) :
    quotientCotangentMap I x hx ((evalIdeal x).toCotangent p) = 0 ↔
      (p.val : Poly n) ∈ evalIdeal x ^ 2 ⊔ I := by
  let m := pointIdeal (quotientPoint I x hx)
  change m.toCotangent ⟨Ideal.Quotient.mk I p.val, p.prop⟩ = 0 ↔ _
  rw [Ideal.toCotangent_eq_zero]
  change Ideal.Quotient.mk I p.val ∈ pointIdeal (quotientPoint I x hx) ^ 2 ↔ _
  rw [← quotient_map_eq I x hx, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

private theorem rows_eq_range (I : Ideal (Poly n)) (x : Point n) :
    jacobianRows I x =
      LinearMap.range ((gradient x).comp (I.restrictScalars ℝ).subtype) := by
  change Submodule.span ℝ _ = LinearMap.range _
  rw [LinearMap.range_eq_map, ← Submodule.span_univ, Submodule.map_span, Set.image_univ]
  rfl

theorem cotangentComparison : Specs.JointGeometry.AffineCotangent.cotangentComparison := by
  intro n I x hx
  let m := evalIdeal x
  let φ := quotientPoint I x hx
  let L := localRingAt φ
  let g := (localCotangentMap φ).comp
    ((quotientCotangentMap I x hx).comp (linearPartEquiv x).symm.toLinearMap)
  have hsurj : Function.Surjective g :=
    (localCotangentMap_bijective φ).2.comp
      ((quotientCotangentMap_surjective I x hx).comp (linearPartEquiv x).symm.surjective)
  have hk : g.ker = jacobianRows I x := by
    rw [rows_eq_range]
    ext v
    obtain ⟨p, hp⟩ := m.toCotangent_surjective ((linearPartEquiv x).symm v)
    have hv : gradient x p = v := by
      rw [← gradientOnIdeal_apply]
      change linearPartEquiv x (m.toCotangent p) = v
      rw [hp, LinearEquiv.apply_symm_apply]
    rw [← hv, LinearMap.mem_ker]
    change localCotangentMap φ
      (quotientCotangentMap I x hx ((linearPartEquiv x).symm (gradient x p))) = 0 ↔ _
    rw [← hv] at hp
    have hp' : (linearPartEquiv x).symm (gradient x p) = m.toCotangent p := hp.symm
    rw [hp', (localCotangentMap_bijective φ).1.eq_iff' (map_zero _),
      quotientCotangentMap_zero I x hx, LinearMap.mem_range]
    constructor
    · intro hp
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hp
      have ham : a ∈ m := Ideal.pow_le_self two_ne_zero ha
      have ha0 : gradient x a = 0 := by
        rw [← gradientOnIdeal_apply x ⟨a, ham⟩, (m.toCotangent_eq_zero _).mpr ha, map_zero]
      refine ⟨⟨b, hb⟩, ?_⟩
      change gradient x b = gradient x p
      rw [← hab, map_add, ha0, zero_add]
    · rintro ⟨b, hb⟩
      change gradient x b.val = gradient x p at hb
      have hbm : b.val ∈ m := hx _ b.prop
      have ht := first_order x (p.val - b.val)
      rw [map_sub, (mem_evalIdeal x p.val).mp p.prop, (mem_evalIdeal x b.val).mp hbm,
        sub_zero, map_sub, hb, sub_self, map_zero, map_zero, sub_zero, sub_zero] at ht
      exact Submodule.mem_sup.mpr ⟨p.val - b.val, ht, b.val, b.prop, sub_add_cancel _ _⟩
  let e := (Submodule.quotEquivOfEq (jacobianRows I x) g.ker hk.symm).trans
    (g.quotKerEquivOfSurjective hsurj)
  refine ⟨e, fun p hp => ?_⟩
  let q : evalIdeal x := ⟨p, hp⟩
  have he : e (Submodule.Quotient.mk (linearPart x p)) = g (gradient x p) := rfl
  rw [he]
  have hsymm : (linearPartEquiv x).symm (gradient x p) = m.toCotangent q :=
    (linearPartEquiv x).symm_apply_apply (m.toCotangent q)
  change ∃ z : maximalIdeal L, z.val = _ ∧
    localCotangentMap φ (quotientCotangentMap I x hx ((linearPartEquiv x).symm (gradient x p))) =
      toCotangentSpace L z
  rw [hsymm]
  exact ⟨_, rfl, rfl⟩

private def localResidueEquiv {A : Type*} [CommRing A] [Algebra ℝ A] (φ : realPoints A) :
    ResidueField (localRingAt φ) ≃ₐ[ℝ] ℝ :=
  (AlgEquiv.restrictScalars ℝ
      (IsLocalization.AtPrime.equivQuotMaximalIdeal (pointIdeal φ) (localRingAt φ)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (algPoint_surj φ))

private theorem algebraMap_localResidue_bijective {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) : Function.Bijective (algebraMap ℝ (ResidueField (localRingAt φ))) := by
  convert (localResidueEquiv φ).symm.bijective using 1
  ext r
  exact ((localResidueEquiv φ).symm.commutes r).symm

private instance cotangentScalarTower {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) :
    IsScalarTower ℝ (ResidueField (localRingAt φ)) (CotangentSpace (localRingAt φ)) := by
  let L := localRingAt φ
  apply IsScalarTower.of_algebraMap_smul
  intro r z
  change (algebraMap ℝ (ResidueField L) r) • z = r • z
  rw [IsScalarTower.algebraMap_apply ℝ L (ResidueField L),
    IsScalarTower.algebraMap_smul (A := ResidueField L)]
  exact IsScalarTower.algebraMap_smul (A := L) r z

private theorem finrank_localCotangent {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) :
    Module.finrank (ResidueField (localRingAt φ)) (CotangentSpace (localRingAt φ)) =
      Module.finrank ℝ (CotangentSpace (localRingAt φ)) := by
  let L := localRingAt φ
  let K := ResidueField L
  have h : Function.Bijective (algebraMap ℝ K) := algebraMap_localResidue_bijective φ
  simpa only [Module.finrank_of_bijective_algebraMap h, one_mul] using
    (Module.finrank_mul_finrank ℝ K (CotangentSpace L))

theorem regularJacobianCriterion :
    Specs.JointGeometry.AffineCotangent.regularJacobianCriterion := by
  intro n I x hx
  let φ := quotientPoint I x hx
  let L := localRingAt φ
  obtain ⟨e, -⟩ := cotangentComparison I x hx
  have hsum : Module.finrank ℝ (CotangentSpace L) + jacobianRank I x = n := by
    rw [← e.finrank_eq]
    simpa [Specs.JointGeometry.RealAffine.jacobianRank] using
      (jacobianRows I x).finrank_quotient_add_finrank
  have hsum' := congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hsum
  rw [Nat.cast_add, add_comm] at hsum'
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, finrank_localCotangent φ]
  change ((Module.finrank ℝ (CotangentSpace L) : WithBot ℕ∞) = ringKrullDim L) ↔
    (jacobianRank I x : WithBot ℕ∞) + ringKrullDim L = n
  constructor
  · intro h
    rwa [← h]
  · intro h
    have he : ringKrullDim L = (Module.finrank ℝ (CotangentSpace L) : WithBot ℕ∞) := by
      exact ENat.WithBot.natCast_add_cancel.mp (h.trans hsum'.symm)
    exact he.symm

theorem regularRealLocusCriterion :
    Specs.JointGeometry.AffineCotangent.regularRealLocusCriterion := by
  intro n X x
  have hx : x.val ∈ zeroLocus (vanishingIdeal X) := subset_zariskiClosure x.prop
  exact regularJacobianCriterion (vanishingIdeal X) x.val hx

theorem dimensionAtRealPoint : Specs.JointGeometry.AffineCotangent.dimensionAtRealPoint := by
  intro A _ _ _ _ φ
  let m := pointIdeal φ
  let L := localRingAt φ
  obtain ⟨d, h, r, hd, _, hh, hr, hsum⟩ :=
    SchemeFoundations.AffineDimensionHeight.affine_height ℝ A m
  have hr0 : Algebra.trdeg ℝ m.ResidueField = 0 := by
    have he := (localResidueEquiv φ).lift_trdeg_eq
    change Cardinal.lift (Algebra.trdeg ℝ m.ResidueField) = _ at he
    simpa [trdeg_eq_zero] using he
  have hr' : r = 0 := by exact_mod_cast hr.symm.trans hr0
  have hhd : h = d := by omega
  change ringKrullDim L = ringKrullDim A
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m L, hh, hd, hhd]
  rfl

private theorem exists_relation_basis (I : Ideal (Poly n)) (x : Point n) :
    ∃ f : Fin (jacobianRank I x) → I,
      Submodule.span ℝ (Set.range fun i => gradient x (f i).val) = jacobianRows I x ∧
      LinearIndependent ℝ (fun i => gradient x (f i).val) := by
  classical
  obtain ⟨v, hv, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (Set.range fun p : I => gradient x p.val)
  choose f hf using hv
  have heq : (fun i => gradient x (f i).val) = v := funext hf
  change ∃ f : Fin (Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun p : I => gradient x p.val))) → I, _
  refine ⟨f, ?_, ?_⟩
  · change Submodule.span ℝ (Set.range (fun i => gradient x (f i).val)) = _
    rw [heq]
    exact hspan
  · change LinearIndependent ℝ (fun i => gradient x (f i).val)
    rwa [heq]

private theorem ringKrullDim_poly (n : ℕ) : ringKrullDim (Poly n) = (n : WithBot ℕ∞) := by
  simp [Poly]

theorem independentLocalEquations :
    Specs.JointGeometry.AffineCotangent.independentLocalEquations := by
  classical
  intro n I x hx hreg
  let P := Poly n
  let A := P ⧸ I
  let π : P →+* A := Ideal.Quotient.mk I
  let φ := quotientPoint I x hx
  let ψ : P →ₐ[ℝ] ℝ := MvPolynomial.aeval x
  let m := pointIdeal ψ
  let q := pointIdeal φ
  let T := localRingAt ψ
  let L := localRingAt φ
  let g : T →+* L := Localization.localRingHom m q π rfl
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hm : m.primeCompl.map π = q.primeCompl :=
    q.map_primeCompl_comap_of_surjective π hπ
  have hg : Function.Surjective g := by
    let : IsLocalization (m.primeCompl.map π) L := hm.symm ▸
      (inferInstance : IsLocalization q.primeCompl L)
    exact IsLocalization.map_surjective_of_surjective m.primeCompl T L hπ
  have hker : RingHom.ker g = Ideal.map (algebraMap P T) I := by
    have hπker : RingHom.ker π = I := Ideal.mk_ker
    exact (IsLocalization.ker_map (S := T) L π hm).trans
      (congrArg (Ideal.map (algebraMap P T)) hπker)
  have hT : ringKrullDim T = n := (dimensionAtRealPoint P ψ).trans (ringKrullDim_poly n)
  have : IsRegularLocalRing T := inferInstanceAs (IsRegularLocalRing (Localization.AtPrime m))
  obtain ⟨f, _, hf⟩ := exists_relation_basis I x
  let c := jacobianRank I x
  let F : Fin c → maximalIdeal T := fun i =>
    ⟨algebraMap P T (f i).val, (IsLocalization.AtPrime.under_maximalIdeal T m).ge (hx _ (f i).prop)⟩
  let e := (linearPartEquiv x).symm.trans
    (LinearEquiv.ofBijective (localCotangentMap ψ) (localCotangentMap_bijective ψ))
  have hF (i : Fin c) : e (gradient x (f i).val) = (maximalIdeal T).toCotangent (F i) := by
    have hi : (f i).val ∈ m := hx _ (f i).prop
    change localCotangentMap ψ ((linearPartEquiv x).symm (gradient x (f i).val)) = _
    rw [show gradient x (f i).val = linearPartEquiv x (m.toCotangent ⟨_, hi⟩) from rfl,
      LinearEquiv.symm_apply_apply]
    rfl
  have hFℝ : LinearIndependent ℝ (fun i => (maximalIdeal T).toCotangent (F i)) := by
    have heq : (fun i => (maximalIdeal T).toCotangent (F i)) = e ∘
        (fun i => gradient x (f i).val) := funext fun i => (hF i).symm
    rw [heq]
    exact hf.map' e.toLinearMap e.ker
  have hFK : LinearIndependent (ResidueField T) (fun i => (maximalIdeal T).toCotangent (F i)) :=
    hFℝ.map_of_surjective_injective _ (AddMonoidHom.id (CotangentSpace T))
      (algebraMap_localResidue_bijective ψ).2 (fun _ h => h)
      (fun _ _ => (IsScalarTower.algebraMap_smul (A := ResidueField T) _ _).symm)
  let J := Ideal.span (Set.range fun i => (F i).val)
  obtain ⟨hregJ, hdimJ⟩ := AdvCommAlg.Smooth.regular_quotient_of_cotangent_independent hT F hFK
  have hdimL : (c : WithBot ℕ∞) + ringKrullDim L = n :=
    (regularJacobianCriterion I x hx).mp hreg
  have hc : c ≤ n := by
    simpa [c, Specs.JointGeometry.RealAffine.jacobianRank] using
      (Submodule.finrank_le (jacobianRows I x))
  have hdimL' : ringKrullDim L = ((n - c : ℕ) : WithBot ℕ∞) := by
    apply (ENat.WithBot.natCast_add_cancel (c := c)).mp
    rw [hdimL, ← Nat.cast_add, Nat.add_sub_of_le hc]
  have hJ : J ≤ RingHom.ker g := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (f i).prop
  let g' : T ⧸ J →+* L := Ideal.Quotient.lift J g fun _ hz => hJ hz
  have hg' : Function.Surjective g' := Ideal.Quotient.lift_surjective_of_surjective J _ hg
  have hJ' : RingHom.ker g ≤ J := by
    intro a ha
    by_contra hn
    have : IsRegularLocalRing (T ⧸ J) := hregJ
    have : IsDomain (T ⧸ J) := AdvCommAlg.Normality.regularLocal_isDomain _
    have hne : Ideal.Quotient.mk J a ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem.not).mpr hn
    have hle := ringKrullDim_succ_le_of_surjective g' hg'
      (mem_nonZeroDivisors_iff_ne_zero.mpr hne) (show g' (Ideal.Quotient.mk J a) = 0 from ha)
    rw [hdimJ, hdimL', ← Nat.cast_one (R := WithBot ℕ∞), ← Nat.cast_add] at hle
    exact Nat.not_succ_le_self _ (by exact_mod_cast hle)
  exact ⟨f, hker ▸ le_antisymm hJ' hJ, hf⟩

/-- Independent rows admit a nonsingular square restriction of the column set. -/
private theorem exists_nonzero_minor {c n : ℕ} (B : Matrix (Fin c) (Fin n) ℝ)
    (hB : LinearIndependent ℝ B.row) :
    ∃ j : Fin c ↪ Fin n, (B.submatrix id j).det ≠ 0 := by
  classical
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range B.col)) = c := by
    rw [← B.rank_eq_finrank_span_cols, B.rank_eq_finrank_span_row, finrank_span_eq_card hB,
      Fintype.card_fin]
  have hbasis : ∃ v : Fin c → (Fin c → ℝ),
      (∀ i, v i ∈ Set.range B.col) ∧ LinearIndependent ℝ v := by
    obtain ⟨v, hv, _, hvi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range B.col)
    let e := finCongr hdim.symm
    exact ⟨v ∘ e, fun i => hv (e i), hvi.comp _ e.injective⟩
  obtain ⟨v, hv, hvi⟩ := hbasis
  choose j hj using hv
  have he : (fun i => B.col (j i)) = v := funext hj
  have hji : Function.Injective j := fun a b hab => hvi.injective (by rw [← hj a, ← hj b, hab])
  let E : Fin c ↪ Fin n := ⟨j, hji⟩
  refine ⟨E, fun hz => ?_⟩
  obtain ⟨w, hw, hzero⟩ := ((Matrix.exists_mulVec_eq_zero_iff (M := B.submatrix id E)).mpr hz)
  refine hw (funext fun k => ?_)
  have hh := Fintype.linearIndependent_iff.mp hvi w ?_ k
  · exact hh
  · ext i
    have hh' := congrFun hzero i
    change (∑ k, B i (j k) * w k) = 0 at hh'
    simpa only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hj, Matrix.col, Matrix.transpose_apply, mul_comm (w _)] using hh'

private theorem span_minors_finite (s : Set (Poly n)) :
    ∃ t : Finset (Poly n), (t : Set (Poly n)) ⊆ s ∧ Ideal.span (t : Set (Poly n)) = Ideal.span s := by
  classical
  obtain ⟨u, hu⟩ := (Ideal.span s).fg_of_isNoetherianRing
  have hsub : (u : Set (Poly n)) ⊆ Submodule.span (Poly n) s := by
    have hh : Submodule.span (Poly n) (u : Set (Poly n)) = Submodule.span (Poly n) s := hu
    rw [← hh]
    exact Submodule.subset_span
  obtain ⟨t, hts, hut⟩ := Submodule.subset_span_finite_of_subset_span hsub
  exact ⟨t, hts, le_antisymm (Ideal.span_mono hts) (hu ▸ Submodule.span_le.mpr hut)⟩

theorem singularLocusByMinors : Specs.JointGeometry.AffineCotangent.singularLocusByMinors := by
  classical
  intro n I _
  let A := Poly n ⧸ I
  obtain ⟨d, _, _, hd, _, _, _, _⟩ :=
    SchemeFoundations.AffineDimensionHeight.affine_height ℝ A (⊥ : Ideal A)
  have hle : ringKrullDim A ≤ (n : WithBot ℕ∞) :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).trans
      (ringKrullDim_poly n).le
  rw [hd] at hle
  have hdn : d ≤ n := by exact_mod_cast hle
  let c := n - d
  have hcd : c + d = n := Nat.sub_add_cancel hdn
  have hcd' : (c : WithBot ℕ∞) + ringKrullDim A = n := by
    rw [hd, ← Nat.cast_add, hcd]
  let s : Set (Poly n) :=
    { b | ∃ (f : Fin c → I) (j : Fin c ↪ Fin n),
      b = Matrix.det (fun a k => MvPolynomial.pderiv (j k) (f a).val) }
  obtain ⟨t, hts, ht⟩ := span_minors_finite s
  refine ⟨c, hcd', t, (fun _ hb => hts hb), ?_⟩
  intro x hx
  let φ := quotientPoint I x hx
  let L := localRingAt φ
  have hdL : ringKrullDim L = (d : WithBot ℕ∞) := (dimensionAtRealPoint A φ).trans hd
  have hreg : IsRegularLocalRing L ↔ jacobianRank I x = c := by
    rw [regularJacobianCriterion I x hx]
    change (jacobianRank I x : WithBot ℕ∞) + ringKrullDim L = n ↔ _
    rw [hdL, ← Nat.cast_add, Nat.cast_inj]
    omega
  have hbound : jacobianRank I x ≤ c := by
    have he := ringKrullDim_le_spanFinrank_maximalIdeal L
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, finrank_localCotangent φ, hdL] at he
    obtain ⟨e, -⟩ := cotangentComparison I x hx
    have hsum : Module.finrank ℝ (CotangentSpace L) + jacobianRank I x = n := by
      rw [← e.finrank_eq]
      simpa [Specs.JointGeometry.RealAffine.jacobianRank] using
        (jacobianRows I x).finrank_quotient_add_finrank
    have hde : d ≤ Module.finrank ℝ (CotangentSpace L) := by exact_mod_cast he
    omega
  have hminors : jacobianRank I x = c ↔ ∃ b ∈ s, eval x b ≠ 0 := by
    constructor
    · intro he
      have hfamily : ∃ f : Fin c → I, LinearIndependent ℝ (fun i => gradient x (f i).val) := by
        rw [← he]
        obtain ⟨f, _, hf⟩ := exists_relation_basis I x
        exact ⟨f, hf⟩
      obtain ⟨f, hf⟩ := hfamily
      let B : Matrix (Fin c) (Fin n) ℝ := fun i => gradient x (f i).val
      obtain ⟨j, hj⟩ := exists_nonzero_minor B hf
      let b := Matrix.det (fun i k => pderiv (j k) (f i).val)
      exact ⟨b, ⟨f, j, rfl⟩, fun hz =>
        hj ((RingHom.map_det (eval x) (fun a k => pderiv (j k) (f a).val)).symm.trans hz)⟩
    · rintro ⟨b, ⟨f, j, rfl⟩, hb⟩
      let B : Matrix (Fin c) (Fin n) ℝ := fun i => gradient x (f i).val
      have hj : (B.submatrix id j).det ≠ 0 := fun hz =>
        hb ((RingHom.map_det (eval x) (fun a k => pderiv (j k) (f a).val)).trans hz)
      have h1 : c ≤ B.rank := by
        simpa [Matrix.rank_of_det_ne_zero hj] using B.rank_submatrix_le id j
      have h2 : B.rank ≤ jacobianRank I x := by
        rw [Matrix.rank_eq_finrank_span_row]
        apply Submodule.finrank_mono
        exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩)
      exact le_antisymm hbound (h1.trans h2)
  have hzero : x ∈ zeroLocus (t : Set (Poly n)) ↔ ∀ b ∈ s, eval x b = 0 := by
    change (t : Set (Poly n)) ⊆ RingHom.ker (eval x) ↔ s ⊆ RingHom.ker (eval x)
    rw [← Ideal.span_le, ht, Ideal.span_le]
  rw [hreg, hminors, hzero]
  push Not
  rfl

end
end JointGeometry.AffineCotangent
