import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TriangularBCH
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.UnitriangularLog
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.NilpotentProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHMatrixCoefficients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.EmbeddedLie
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Finset Set Function
open Specs.GeoEleven.UnitriangularLog
open Specs.GeoEleven.TriangularBCH

noncomputable section

namespace GeoEleven.TriangularBCH

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false

private def gap {n : ℕ} (d : ℕ) : Submodule ℝ (Mat n) where
  carrier := { A | ∀ i j : Fin n, j.val < i.val + d → A i j = 0 }
  zero_mem' := by simp
  add_mem' := by intro A B hA hB i j h; simp [hA i j h, hB i j h]
  smul_mem' := by intro a A hA i j h; simp [hA i j h]

private theorem gap_one {n : ℕ} {A : Mat n} :
    A ∈ gap 1 ↔ A ∈ strictUpperValue n := by
  change (∀ i j : Fin n, j.val < i.val + 1 → A i j = 0) ↔
    (∀ i j : Fin n, j.val ≤ i.val → A i j = 0)
  simp only [Nat.lt_succ_iff]

private theorem gap_mul {n a b : ℕ} {A B : Mat n}
    (hA : A ∈ gap a) (hB : B ∈ gap b) : A * B ∈ gap (a + b) := by
  intro i j h
  change j.val < i.val + (a + b) at h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + a
  · rw [hA _ _ hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

private theorem gap_eq_zero {n d : ℕ} {A : Mat n} (h : A ∈ gap d) (hd : n ≤ d) :
    A = 0 := by
  ext i j
  exact h i j (by have := j.isLt; omega)

private theorem one_mem_gap_zero (n : ℕ) : (1 : Mat n) ∈ gap 0 := by
  intro i j h
  exact Matrix.one_apply_ne (by intro e; subst j; exact Nat.lt_irrefl _ h)

private theorem pow_mem_gap {n : ℕ} {A : Mat n} (hA : A ∈ gap 1) (k : ℕ) :
    A ^ k ∈ gap k := by
  induction k with
  | zero => simpa using one_mem_gap_zero n
  | succ k ih =>
    rw [pow_succ]
    exact gap_mul ih hA

theorem nilpotence : nilpotenceType := by
  intro n u hu
  let S (k : ℕ) : Submodule ℝ u := (gap k).comap u.subtype
  have h (k : ℕ) : (LieModule.lowerCentralSeries ℝ u u k : Submodule ℝ u) ≤ S (k + 1) := by
    induction k with
    | zero =>
      intro X _
      exact gap_one.mpr (hu X X.property)
    | succ k ih =>
      change (LieModule.lowerCentralSeries ℝ ↥u ↥u (k + 1)).toSubmodule ≤ _
      rw [congrArg LieSubmodule.toSubmodule (LieModule.lowerCentralSeries_succ ℝ ↥u ↥u k)]
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span'
        (LieModule.lowerCentralSeries ℝ ↥u ↥u k) (⊤ : LieIdeal ℝ ↥u), Submodule.span_le]
      rintro _ ⟨X, _, Y, hY, rfl⟩
      have hx : (X : Mat n) ∈ gap 1 := gap_one.mpr (hu X X.property)
      have hy : (Y : Mat n) ∈ gap (k + 1) := ih hY
      change (X : Mat n) * Y - (Y : Mat n) * X ∈ gap (k + 1 + 1)
      exact Submodule.sub_mem _ (by simpa only [Nat.add_comm 1 (k + 1)] using gap_mul hx hy)
        (gap_mul hy hx)
  apply le_antisymm ?_ bot_le
  intro X hX
  have hz : X = 0 := Subtype.ext (gap_eq_zero (h n hX) (Nat.le_succ n))
  subst X
  exact LieSubmodule.zero_mem _

private def Graded {n : ℕ} (p : PowerSeries (Mat n)) : Prop :=
  ∀ d, PowerSeries.coeff d p ∈ gap d

private theorem Graded.mul {n : ℕ} {p q : PowerSeries (Mat n)}
    (hp : Graded p) (hq : Graded q) : Graded (p * q) := by
  intro d
  rw [PowerSeries.coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  rw [← hab]
  exact gap_mul (hp a) (hq b)

private theorem graded_one {n : ℕ} : Graded (1 : PowerSeries (Mat n)) := by
  intro d
  rw [PowerSeries.coeff_one]
  split
  · subst d
    exact one_mem_gap_zero n
  · exact Submodule.zero_mem _

private theorem Graded.pow {n : ℕ} {p : PowerSeries (Mat n)} (hp : Graded p) (k : ℕ) :
    Graded (p ^ k) := by
  induction k with
  | zero => simpa using (graded_one (n := n))
  | succ k ih => rw [pow_succ]; exact ih.mul hp

private def evalAtOne {n : ℕ} : PowerSeries (Mat n) →ₗ[ℝ] Mat n :=
  ∑ d ∈ range (n + 1), (PowerSeries.coeff (R := Mat n) d).restrictScalars ℝ

private theorem evalAtOne_apply {n : ℕ} (p : PowerSeries (Mat n)) :
    evalAtOne p = ∑ d ∈ range (n + 1), PowerSeries.coeff d p := by
  simp [evalAtOne, LinearMap.sum_apply]

private def asPolynomial {n : ℕ} (p : PowerSeries (Mat n)) : Polynomial (Mat n) :=
  ∑ d ∈ range (n + 1), Polynomial.monomial d (PowerSeries.coeff d p)

private theorem coe_asPolynomial {n : ℕ} {p : PowerSeries (Mat n)} (hp : Graded p) :
    (asPolynomial p : PowerSeries (Mat n)) = p := by
  apply PowerSeries.ext
  intro d
  rw [Polynomial.coeff_coe]
  simp only [asPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (gap_eq_zero (hp d) (by simp at hd; omega)).symm

private def polyEval {n : ℕ} : Polynomial (Mat n) →+* Mat n :=
  Polynomial.eval₂RingHom' (RingHom.id _) 1 (fun _ => Commute.one_right _)

private theorem polyEval_asPolynomial {n : ℕ} (p : PowerSeries (Mat n)) :
    polyEval (asPolynomial p) = evalAtOne p := by
  rw [evalAtOne_apply, asPolynomial, map_sum]
  simp [polyEval, Polynomial.eval₂RingHom', Polynomial.eval₂_monomial]

private theorem evalAtOne_mul {n : ℕ} {p q : PowerSeries (Mat n)}
    (hp : Graded p) (hq : Graded q) : evalAtOne (p * q) = evalAtOne p * evalAtOne q := by
  simp_rw [← polyEval_asPolynomial, ← map_mul]
  congr 1
  exact Polynomial.coe_injective _ (by rw [Polynomial.coe_mul, coe_asPolynomial (hp.mul hq),
    coe_asPolynomial hp, coe_asPolynomial hq])

private theorem evalAtOne_one {n : ℕ} : evalAtOne (1 : PowerSeries (Mat n)) = 1 := by
  rw [evalAtOne_apply]
  simp [PowerSeries.coeff_one]

private theorem evalAtOne_pow {n : ℕ} {p : PowerSeries (Mat n)} (hp : Graded p) (k : ℕ) :
    evalAtOne (p ^ k) = evalAtOne p ^ k := by
  induction k with
  | zero => simp [evalAtOne_one]
  | succ k ih => rw [pow_succ, pow_succ, evalAtOne_mul (hp.pow k) hp, ih]


private theorem coeff_pow_eq_zero_of_lt {n : ℕ} {p : PowerSeries (Mat n)}
    (hp : PowerSeries.coeff 0 p = 0) {k d : ℕ} (hd : d < k) :
    PowerSeries.coeff d (p ^ k) = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    change a + b = d at hab
    by_cases hb : b = 0
    · subst b
      rw [hp, mul_zero]
    · rw [ih (by omega : a < k), zero_mul]

open GeoEleven.C02.BCHMatrixCoefficients (expLinear U formalExp coeffBCH expBCH)

private theorem graded_expLinear {n : ℕ} {X : Mat n} (hX : X ∈ strictUpperValue n) :
    Graded (expLinear X) := by
  intro d
  change PowerSeries.coeff d (PowerSeries.mk _) ∈ gap d
  rw [PowerSeries.coeff_mk]
  exact Submodule.smul_mem _ _ (pow_mem_gap (gap_one.mpr hX) d)

private theorem graded_U {n : ℕ} {X Y : Mat n} (hX : X ∈ strictUpperValue n)
    (hY : Y ∈ strictUpperValue n) : Graded (U X Y) := by
  intro d
  change PowerSeries.coeff d (expLinear X * expLinear Y - 1) ∈ gap d
  rw [map_sub]
  exact Submodule.sub_mem _ ((graded_expLinear hX).mul (graded_expLinear hY) d) (graded_one d)

private theorem evalAtOne_expLinear {n : ℕ} {X : Mat n} (hX : X ∈ strictUpperValue n) :
    evalAtOne (expLinear X) = NormedSpace.exp X := by
  rw [GeoEleven.UnitriangularLog.exp_eq_sum n X hX, evalAtOne_apply, sum_range_succ]
  change (∑ d ∈ range n, PowerSeries.coeff d (PowerSeries.mk _)) +
    PowerSeries.coeff n (PowerSeries.mk _) = _
  simp [GeoEleven.UnitriangularLog.pow_eq_zero n X hX]

private theorem formalExp_eq_sum {n : ℕ} {p : PowerSeries (Mat n)}
    (hp : Graded p) (h0 : PowerSeries.coeff 0 p = 0) :
    formalExp p = ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹) • p ^ k := by
  apply PowerSeries.ext
  intro d
  change PowerSeries.coeff d (PowerSeries.mk _) = _
  rw [PowerSeries.coeff_mk, map_sum]
  simp only [PowerSeries.coeff_smul]
  by_cases hdn : d ≤ n
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [coeff_pow_eq_zero_of_lt h0 (by simpa using hk), smul_zero]
  · have hz (k : ℕ) : PowerSeries.coeff d (p ^ k) = 0 :=
      gap_eq_zero (hp.pow k d) (by omega)
    simp [hz]

theorem exp_mul_exp : exp_mul_expType := by
  intro n u hu X Y
  let P : PowerSeries (Mat n) :=
    PowerSeries.mk fun d => Specs.GeoEleven.C02.BCHPolynomials.B d (X : Mat n) (Y : Mat n)
  have hx := hu X X.property
  have hy := hu Y Y.property
  have hP : Graded P := by
    intro d
    change PowerSeries.coeff d (PowerSeries.mk _) ∈ gap d
    rw [PowerSeries.coeff_mk]
    rw [show Specs.GeoEleven.C02.BCHPolynomials.B _ (X : Mat n) (Y : Mat n) = _ from
      coeffBCH (X : Mat n) (Y : Mat n) _]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ ((graded_U hx hy).pow k d)
  have h0 : PowerSeries.coeff 0 P = 0 := by
    change PowerSeries.coeff 0 (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk]
    rw [show Specs.GeoEleven.C02.BCHPolynomials.B _ (X : Mat n) (Y : Mat n) = _ from
      coeffBCH (X : Mat n) (Y : Mat n) _]
    simp
  have heval : evalAtOne P =
      ((Specs.GeoEleven.C02.NilpotentProduct.product n X Y : u) : Mat n) := by
    rw [evalAtOne_apply]
    change (∑ d ∈ range (n + 1), PowerSeries.coeff d (PowerSeries.mk _)) =
      u.incl (∑ d ∈ range (n + 1), Specs.GeoEleven.C02.BCHPolynomials.B d X Y)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [PowerSeries.coeff_mk]
    exact (GeoEleven.C02.BCHPolynomials.map_B u.incl d X Y).symm
  have hf : formalExp P = expLinear (X : Mat n) * expLinear (Y : Mat n) := by
    rw [show formalExp P = 1 + U (X : Mat n) (Y : Mat n) from expBCH _ _]
    change 1 + (_ - 1) = _
    abel
  have hh := congrArg evalAtOne hf
  rw [evalAtOne_mul (graded_expLinear hx) (graded_expLinear hy),
    evalAtOne_expLinear hx, evalAtOne_expLinear hy,
    formalExp_eq_sum hP h0, map_sum] at hh
  simp only [map_smul, evalAtOne_pow hP, heval] at hh
  have hZ := hu _ (Specs.GeoEleven.C02.NilpotentProduct.product n X Y).property
  rw [GeoEleven.UnitriangularLog.exp_eq_sum n _ hZ]
  rw [sum_range_succ, GeoEleven.UnitriangularLog.pow_eq_zero n _ hZ, smul_zero, add_zero] at hh
  exact hh.symm


private def expSubgroup (n : ℕ) (u : LieSubalgebra ℝ (Mat n))
    (hu : ∀ X ∈ u, X ∈ strictUpperValue n) : Subgroup (Mat n)ˣ where
  carrier := {a | ∃ X : u, NormedSpace.exp (X : Mat n) = (a : Mat n)}
  one_mem' := ⟨0, NormedSpace.exp_zero⟩
  mul_mem' := by
    rintro a b ⟨X, hX⟩ ⟨Y, hY⟩
    exact ⟨Specs.GeoEleven.C02.NilpotentProduct.product n X Y,
      (exp_mul_exp n u hu X Y).symm.trans (by rw [hX, hY]; rfl)⟩
  inv_mem' := by
    rintro a ⟨X, hX⟩
    refine ⟨-X, ?_⟩
    change NormedSpace.exp (-(X : Mat n)) = ↑a⁻¹
    have h := NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl (X : Mat n)))
    rw [neg_add_cancel, NormedSpace.exp_zero] at h
    have hprod : NormedSpace.exp (-(X : Mat n)) * (a : Mat n) = 1 :=
      hX ▸ h.symm
    calc
      NormedSpace.exp (-(X : Mat n)) = (NormedSpace.exp (-(X : Mat n)) * a) * ↑a⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑a⁻¹ := by rw [hprod, one_mul]

open private log_contDiff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.UnitriangularLog

private theorem exp_contDiff {n : ℕ} (u : LieSubalgebra ℝ (Mat n))
    (hu : ∀ X ∈ u, X ∈ strictUpperValue n) :
    ContDiff ℝ ∞ (fun X : u => NormedSpace.exp (X : Mat n)) := by
  simp_rw [show ∀ X : u, NormedSpace.exp (X : Mat n) = _ from
    fun X => GeoEleven.UnitriangularLog.exp_eq_sum n X (hu X X.property)]
  exact ContDiff.sum fun j _ => (u.toSubmodule.subtypeL.contDiff.pow j).const_smul _

open Topology
local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem matrix_derivative_bracket {n : ℕ} {A G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group G] [TopologicalSpace G] [ChartedSpace A G] [T2Space G]
    [SecondCountableTopology G] [LieGroup 𝓘(ℝ, A) ∞ G]
    (F : G → Mat n) (hF : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, Mat n) ∞ F)
    (hOne : F 1 = 1) (hMul : ∀ a b, F (a * b) = F a * F b)
    (v w : GroupLieAlgebra 𝓘(ℝ, A) G) :
    (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) F 1 ⁅v, w⁆ : Mat n) =
      ⁅(show Mat n from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) F 1 v),
        (show Mat n from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) F 1 w)⁆ := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, Mat n)
  let D (z : GroupLieAlgebra I G) : Mat n := mfderiv I J F 1 z
  let R (z : GroupLieAlgebra I G) : Mat n →L[ℝ] Mat n :=
    (ContinuousLinearMap.mul ℝ (Mat n)).flip (D z)
  let W (z : GroupLieAlgebra I G) (x : Mat n) : TangentSpace J x := R z x
  have hs (z : GroupLieAlgebra I G) : SmoothField J (W z) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := J) (n := ∞)).comp
      (contMDiff_id.prodMk_space (R z).contDiff.contMDiff)
  have hr (z : GroupLieAlgebra I G) :
      FieldsRelated I J F (mulInvariantVectorField z) (W z) := by
    intro a
    let M := ContinuousLinearMap.mul ℝ (Mat n) (F a)
    have hf : F ∘ (a * ·) = M ∘ F := funext (hMul a)
    have ha := mfderiv_comp (1 : G) (hF.mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiableAt (by simp))
    have hb := mfderiv_comp (1 : G)
      ((M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
    rw [hf, hb, mfderiv_eq_fderiv, M.fderiv, mul_one] at ha
    exact (DFunLike.congr_fun ha z).symm
  have h := fieldsRelated_bracket hF
    (leftInvariantExtension (E := A) (G := G) v).1
    (leftInvariantExtension (E := A) (G := G) w).1 (hs v) (hs w) (hr v) (hr w) (1 : G)
  change D ⁅v, w⁆ = VectorField.mlieBracket J (W v) (W w) (F 1) at h
  rw [hOne, ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ, VectorField.lieBracket] at h
  change D ⁅v, w⁆ = fderiv ℝ (R w) 1 (R v 1) - fderiv ℝ (R v) 1 (R w 1) at h
  rw [(R w).fderiv, (R v).fderiv] at h
  change D ⁅v, w⁆ = (1 * D v) * D w - (1 * D w) * D v at h
  change D ⁅v, w⁆ = D v * D w - D w * D v
  simpa only [one_mul] using h

set_option backward.isDefEq.respectTransparency false in
theorem subgroup : subgroupType := by
  intro n u hu
  let R := Mat n
  let H := expSubgroup n u hu
  let F : H → R := fun a => ((a : Rˣ) : R)
  let eu (X : u) : Rˣ := (NormedSpace.isUnit_exp (X : R)).unit
  have heu (X : u) : (eu X : R) = NormedSpace.exp (X : R) := IsUnit.unit_spec _
  let E (X : u) : H := ⟨eu X, ⟨X, (heu X).symm⟩⟩
  have hE (X : u) : F (E X) = NormedSpace.exp (X : R) := heu X
  have hlog (a : H) : logValue (F a) ∈ u := by
    obtain ⟨X, hX⟩ := a.property
    change NormedSpace.exp (X : R) = F a at hX
    rw [← hX, (GeoEleven.UnitriangularLog.log_exp n X (hu X X.property)).2]
    exact X.property
  let L (a : H) : u := ⟨logValue (F a), hlog a⟩
  have hleft : LeftInverse L E := by
    intro X
    apply Subtype.ext
    change logValue (F (E X)) = _
    rw [hE, (GeoEleven.UnitriangularLog.log_exp n X (hu X X.property)).2]
  have hright : RightInverse L E := by
    intro a
    obtain ⟨X, hX⟩ := a.property
    have heq : E X = a := Subtype.ext (Units.ext ((heu X).trans hX))
    rw [← heq, hleft X]
  have hFu : IsEmbedding F := Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal
  have hEF : ContDiff ℝ ∞ (F ∘ E) := by
    rw [show F ∘ E = fun X : u => NormedSpace.exp (X : Mat n) from funext hE]
    exact exp_contDiff u hu
  have hLc : Continuous L := ((log_contDiff n).continuous.comp hFu.continuous).subtype_mk _
  let e : u ≃ₜ H :=
    { toEquiv := ⟨E, L, hleft, hright⟩
      continuous_toFun := hFu.continuous_iff.mpr hEF.continuous
      continuous_invFun := hLc }
  letI : ChartedSpace ↥u H := e.symm.isOpenEmbedding.singletonChartedSpace
  let I := 𝓘(ℝ, ↥u)
  let J := 𝓘(ℝ, R)
  have hLs : ContMDiff I I ∞ L :=
    contMDiff_isOpenEmbedding e.symm.isOpenEmbedding
  have hEs : ContMDiff I I ∞ E := by
    apply ContMDiff.of_comp_isOpenEmbedding e.symm.isOpenEmbedding
    convert (contMDiff_id : ContMDiff I I ∞ id) using 1
    exact funext hleft
  let d : Diffeomorph I I ↥u H ∞ := ⟨e.toEquiv, hEs, hLs⟩
  have hFs : ContMDiff I J ∞ F := by
    rw [show F = (F ∘ E) ∘ L from (funext fun a => congrArg F (hright a)).symm]
    exact hEF.contMDiff.comp hLs
  obtain ⟨Q, hQ⟩ := u.toSubmodule.exists_isCompl
  let P : R →L[ℝ] ↥u := (u.toSubmodule.projectionOnto Q hQ).toContinuousLinearMap
  let ℓ : R → ↥u := P ∘ logValue
  have hℓ : ContMDiff J I ∞ ℓ := (P.contDiff.comp (log_contDiff n)).contMDiff
  have hLF : ℓ ∘ F = L := by
    funext a
    exact Submodule.projectionOnto_apply_left hQ (L a)
  let incl : H → (Mat n)ˣ := H.subtype
  have hincl : ContMDiff I J ∞ incl := ContMDiff.of_comp_isOpenEmbedding
    Units.isOpenEmbedding_val hFs
  have liftSmooth {D B M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M] {f : M → H}
      {K : ModelWithCorners ℝ D B}
      (hf : ContMDiff K J ∞ (F ∘ f)) : ContMDiff K I ∞ f := by
    apply ContMDiff.of_comp_isOpenEmbedding e.symm.isOpenEmbedding
    change ContMDiff K I ∞ (L ∘ f)
    rw [← hLF]
    exact hℓ.comp hf
  haveI : LieGroup I ∞ H := by
    refine { toIsManifold := ?_, contMDiff_mul := ?_, contMDiff_inv := ?_ }
    · exact e.symm.isOpenEmbedding.isManifold_singleton
    · have hm : ContMDiff (I.prod I) J ∞ (fun ab : H × H => F ab.1 * F ab.2) :=
        (contDiff_mul.contMDiff (𝕜 := ℝ)).comp
          ((hFs.comp contMDiff_fst).prodMk_space (hFs.comp contMDiff_snd))
      exact liftSmooth hm
    · exact liftSmooth (Units.contMDiff_val.comp hincl.inv)
  refine ⟨H, inferInstance, inferInstance, ?_, ?_, ?_, d, hE, fun _ => rfl, ?_⟩
  · have hc : IsClosed (u : Set R) := u.toSubmodule.closed_of_finiteDimensional
    have ht : IsClosed (unitriangularValue n) := by
      exact (strictUpperValue n).closed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const)
    have hset : (H : Set Rˣ) =
        Units.val ⁻¹' (unitriangularValue n ∩ logValue ⁻¹' (u : Set R)) := by
      ext a
      change (∃ X : u, NormedSpace.exp (X : R) = (a : R)) ↔
        ((a : R) ∈ unitriangularValue n ∧ logValue (a : R) ∈ u)
      constructor
      · rintro ⟨X, hX⟩
        rw [← hX]
        obtain ⟨ht, hl⟩ := GeoEleven.UnitriangularLog.log_exp n X (hu X X.property)
        exact ⟨ht, by rw [hl]; exact X.property⟩
      · rintro ⟨ha, hla⟩
        exact ⟨⟨logValue (a : R), hla⟩, (GeoEleven.UnitriangularLog.exp_log n a ha).2⟩
    rw [hset]
    exact (ht.inter (hc.preimage (log_contDiff n).continuous)).preimage
      Units.isOpenEmbedding_val.continuous
  · apply Set.Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      exact a.property
    · rintro _ ⟨X, rfl⟩
      exact ⟨E X, hE X⟩
  · refine ⟨⟨hincl, ?_⟩, IsEmbedding.subtypeVal⟩
    intro a
    have hd := mfderiv_comp a
      (hℓ.mdifferentiableAt (by simp)) (hFs.mdifferentiableAt (by simp))
    rw [hLF] at hd
    have hi := (d.symm.mfderivToContinuousLinearEquiv (by simp) a).injective
    have hf : Injective (mfderiv I J F a) :=
      fun v w hvw => hi (by
        change mfderiv I I L a v = mfderiv I I L a w
        rw [hd]
        exact congrArg (mfderiv J I ℓ (F a)) hvw)
    have hval := mfderiv_comp a
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hincl.mdifferentiableAt (by simp))
    intro v w hvw
    apply hf
    rw [show F = Units.val ∘ incl from rfl, hval]
    exact congrArg (mfderiv J J Units.val (incl a)) hvw
  · have hEone : E 0 = 1 := by
      apply Subtype.ext
      apply Units.ext
      exact (hE 0).trans NormedSpace.exp_zero
    have hLone : L 1 = 0 := by rw [← hEone, hleft 0]
    let T : GroupLieAlgebra I H →L[ℝ] ↥u := mfderiv I I L (1 : H)
    let S := u.toSubmodule.subtypeL
    let ef (X : u) : R := NormedSpace.exp (X : R)
    have hfe : F = ef ∘ L := by
      funext a
      exact (congrArg F (hright a)).symm.trans (hE (L a))
    have hder : mfderiv I J ef (L 1) = S := by
      rw [hLone, mfderiv_eq_fderiv]
      have hexp : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ R) (0 : R) :=
        hasFDerivAt_exp_zero
      have he' := hexp.comp (0 : u) S.hasFDerivAt
      change fderiv ℝ ef 0 = S
      exact he'.fderiv
    have hD : mfderiv I J F (1 : H) = S.comp T := by
      rw [hfe, mfderiv_comp _ ((exp_contDiff u hu).contMDiff.mdifferentiableAt (by simp))
        (hLs.mdifferentiableAt (by simp)), hder]
    have hb (v w : GroupLieAlgebra I H) : T ⁅v, w⁆ = ⁅T v, T w⁆ := by
      apply Subtype.ext
      haveI : T2Space H := hFu.t2Space
      haveI : SecondCountableTopology H := hFu.secondCountableTopology
      have hv := matrix_derivative_bracket F hFs (by rfl) (fun _ _ => rfl) v w
      rw [hD] at hv
      exact hv
    let m : GroupLieAlgebra I H →ₗ⁅ℝ⁆ u :=
      { T.toLinearMap with map_lie' := hb _ _ }
    have hm : Bijective m := (d.symm.mfderivToContinuousLinearEquiv (by simp) 1).bijective
    refine ⟨LieEquiv.ofBijective m hm, fun v => ?_⟩
    rw [hD]
    rfl

end GeoEleven.TriangularBCH
