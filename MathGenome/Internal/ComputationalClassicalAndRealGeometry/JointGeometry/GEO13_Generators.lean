import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Generators
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ProjectiveTangent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import Mathlib.Data.Nat.Choose.Lucas
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.SurfaceCupPairing

namespace JointGeometry.Generators

open _root_.Specs.JointGeometry.GEO13 (bordismParts steenrodParts steenrodPart)

private theorem choose_pow_mul_pow_odd (j m : ℕ) (hm : Odd m) :
    Odd ((2 ^ j * m).choose (2 ^ j)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    have h := Choose.choose_mul_mul_modEq_choose_nat
      (p := 2) (a := 2 ^ j * m) (b := 2 ^ j)
    exact Nat.odd_iff.mpr ((show _ % 2 = _ % 2 from h).trans (Nat.odd_iff.mp ih))

theorem oddDimensions : Specs.oddDimensions_type := by
  intro e he ho
  have hnot : e ∉ steenrodParts := he.2
  let n := e + 1
  let j := n.factorization 2
  let a := 2 ^ j
  let m := n / a
  have hn : n ≠ 0 := by dsimp [n]; omega
  have htwo : 2 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp ho
    dsimp [n]
    omega
  have hj : 0 < j := Nat.prime_two.factorization_pos_of_dvd hn htwo
  have ha : 2 ≤ a := by
    dsimp [a]
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega))
  have hfact : a * m = n := by
    exact Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm : Odd m := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn
  have hmne : m ≠ 1 := by
    intro hm1
    have hnj : n = 2 ^ (j - 1 + 1) := by
      have hj' : j - 1 + 1 = j := by omega
      simpa [hm1, a, hj'] using hfact.symm
    apply hnot
    refine ⟨j - 1, ?_⟩
    change 2 ^ (j - 1 + 1) - 1 = e
    rw [← hnj]
    simp [n]
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hm
    omega
  let b := a * (m - 1)
  have hab : n = a + b := by
    have hmul : a * (m - 1 + 1) = a * m :=
      congrArg (fun k => a * k) (by omega)
    rw [Nat.mul_add, mul_one] at hmul
    dsimp [b]
    omega
  have hle : a ≤ b := by
    have h := Nat.mul_le_mul_left a (show 1 ≤ m - 1 by omega)
    simpa [b] using h
  refine ⟨a, b, j, hab, rfl, Nat.ordProj_dvd n 2, hm, ha, hle, ?_, ?_, ?_⟩
  · change e + 1 = a + b at hab
    omega
  · change e + 1 = a + b at hab
    omega
  · rw [← hab, ← hfact]
    exact choose_pow_mul_pow_odd j m hm

open JointGeometry.ProjectiveTangent.Specs (RP orthogonalPairs)
open SmoothManifolds.Projective (projectiveManifold)

private theorem existsGenerator_of_numbers
    (projectiveNumber : Specs.projectiveNumber_type)
    (hypersurfaceNumber : Specs.hypersurfaceNumber_type) : Specs.existsGenerator_type := by
  intro e he
  rcases Nat.even_or_odd e with heven | hodd
  · obtain ⟨h, hnum⟩ := projectiveNumber e he.1 heven
    exact ⟨RP e, inferInstance, projectiveManifold e, h, hnum⟩
  · obtain ⟨a, b, j, hab, haj, hadvd, hm, ha, hle, hae, hbe, hc⟩ :=
      oddDimensions e he hodd
    obtain ⟨T, hT, hnum⟩ := hypersurfaceNumber a b ha hle
    have hn : a + b - 1 = e := by omega
    rw [hc.natCast_zmod_two] at hnum
    subst e
    exact ⟨orthogonalPairs hle, inferInstance, T, hT, hnum⟩


open MvPolynomial

/-- Evaluating the elementary expression on elementary functions of a root list
recovers the sum of the powers of those roots. -/
private theorem evaluate_powerSum_roots
    (hexpr : Characteristic.Specs.elementaryExpression_spec_type)
    (hroots : Characteristic.Specs.powerSumRoots_type.{0})
    {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {r e : ℕ} (he : 0 < e)
    (x : Fin r → R) :
    aeval (fun i : Fin r => aeval x (esymm (Fin r) (ZMod 2) (i.val + 1)))
      (Characteristic.Specs.elementaryExpression r (Nat.Partition.indiscrete e).parts) =
      ∑ j : Fin r, x j ^ e := by
  have h := (hexpr r (Nat.Partition.indiscrete e).parts).1
  rw [Nat.Partition.indiscrete_parts he.ne', hroots (Fin r) e he] at h
  have hcomp : (aeval x).comp (Characteristic.Specs.elementarySubstitution r) =
      aeval (fun i : Fin r => aeval x (esymm (Fin r) (ZMod 2) (i.val + 1))) := by
    ext i
    simp [Characteristic.Specs.elementarySubstitution]
  rw [← hcomp, AlgHom.comp_apply, Nat.Partition.indiscrete_parts he.ne', h]
  simp

/-- In complementary top degrees the binomial expansion has one surviving term. -/
private theorem add_pow_of_truncation {R : Type*} [CommRing R] {a b : ℕ} {x y : R}
    (hx : ∀ k, a < k → x ^ k = 0) (hy : ∀ k, b < k → y ^ k = 0) :
    (x + y) ^ (a + b) = ((a + b).choose a) • (x ^ a * y ^ b) := by
  rw [add_pow, Finset.sum_eq_single a]
  · rw [Nat.add_sub_cancel_left, nsmul_eq_mul, mul_comm]
  · intro k hk hka
    rcases lt_or_gt_of_ne hka with h | h
    · rw [hy _ (by omega), mul_zero, zero_mul]
    · rw [hx _ h, zero_mul, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim


section ProjectiveProduct

open CategoryTheory
open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.ProjectiveTangent.Specs (Tautological classOne pulledClass)
open JointGeometry.CohomologyRing.Specs (naturalRing)
open JointGeometry.Homology.Specs (cohomologyCross kronecker)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ closedClassValue)
open P202Specs.CupProduct (H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)
open scoped JointGeometry.Characteristic.Specs

private theorem projectiveCohomology_eq_zero {n k : ℕ} (hk : n < k)
    (z : H F₂ (TopCat.of (RP n)) k) : z = 0 := by
  let e : P202Specs.RealProjectiveHomology.projective n ≅ TopCat.of (RP n) :=
    TopCat.isoOfHomeo (smoothProjectiveHomeomorph n)
  have hinj : Function.Injective (hPullback F₂ e.hom k) :=
    (ConcreteCategory.bijective_of_isIso
      ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ (k : ℤ)).map e.hom.op)).1
  apply hinj
  rw [map_zero]
  exact modTwoCohomologyAboveDimension n k hk _

private theorem homogeneous_cupPower {X : TopCat} (x : H F₂ X 1) (n : ℕ) :
    (homogeneous 1 x : Cohomology X) ^ n =
      homogeneous n (cupPower (naturalRing.ring X) x n) :=
  cupPower_homogeneous X (naturalRing.ring X) x n

/-- The ambient projective-product pairing in the hypersurface calculation. -/
theorem projectiveProductCupEvaluation {a b : ℕ}
    (A : Tautological a) (B : Tautological b)
    (P : Manifold (a + b) .euclidean (RP a × RP b)) (hP : IsClosedManifold P) :
    kronecker F₂ (TopCat.of (RP a × RP b)) ((a + b : ℕ) : ℤ)
      (cupPower (naturalRing.ring _) (pulledClass A B) (a + b))
      (closedClassValue P hP) = ((a + b).choose a : F₂) := by
  let X := TopCat.of (RP a)
  let Y := TopCat.of (RP b)
  let Z := productSpace X Y
  let x := hPullback F₂ (firstProjection X Y) 1 (classOne A)
  let y := hPullback F₂ (secondProjection X Y) 1 (classOne B)
  let xa := cupPower (naturalRing.ring X) (classOne A) a
  let yb := cupPower (naturalRing.ring Y) (classOne B) b
  have hx (k : ℕ) (hk : a < k) : (homogeneous 1 x : Cohomology Z) ^ k = 0 := by
    rw [homogeneous_cupPower]
    change homogeneous k (cupPower (naturalRing.ring Z)
      (hPullback F₂ (firstProjection X Y) 1 (classOne A)) k) = 0
    rw [← cupPower_natural naturalRing]
    have hz := projectiveCohomology_eq_zero hk
      (cupPower (naturalRing.ring X) (classOne A) k)
    erw [hz, map_zero, map_zero]
  have hy (k : ℕ) (hk : b < k) : (homogeneous 1 y : Cohomology Z) ^ k = 0 := by
    rw [homogeneous_cupPower]
    change homogeneous k (cupPower (naturalRing.ring Z)
      (hPullback F₂ (secondProjection X Y) 1 (classOne B)) k) = 0
    rw [← cupPower_natural naturalRing]
    have hz := projectiveCohomology_eq_zero hk
      (cupPower (naturalRing.ring Y) (classOne B) k)
    erw [hz, map_zero, map_zero]
  have hpow : (homogeneous 1 (pulledClass A B) : Cohomology Z) ^ (a + b) =
      ((a + b).choose a) • homogeneous (a + b) (cohomologyCross F₂ X Y a b xa yb) := by
    change (homogeneous 1 (x + y) : Cohomology Z) ^ (a + b) = _
    rw [map_add, add_pow_of_truncation hx hy, homogeneous_cupPower, homogeneous_cupPower]
    change ((a + b).choose a) •
      ((homogeneous a (cupPower (naturalRing.ring Z)
        (hPullback F₂ (firstProjection X Y) 1 (classOne A)) a) : Cohomology Z) *
       homogeneous b (cupPower (naturalRing.ring Z)
        (hPullback F₂ (secondProjection X Y) 1 (classOne B)) b)) = _
    rw [← cupPower_natural naturalRing, ← cupPower_natural naturalRing]
    let := (naturalRing.ring Z).gradedRing
    rw [DirectSum.of_mul_of, (naturalRing.ring Z).product_eq]
    rfl
  change (homogeneous 1 (x + y) : Cohomology Z) ^ (a + b) = _ at hpow
  rw [homogeneous_cupPower] at hpow
  have hsmul := (homogeneous (a + b) (X := Z)).map_nsmul
    ((a + b).choose a) (cohomologyCross F₂ X Y a b xa yb)
  erw [← hsmul] at hpow
  have htop := DirectSum.of_injective (β := H F₂ Z) (a + b) hpow
  change kronecker F₂ Z ((a + b : ℕ) : ℤ)
    (cupPower (naturalRing.ring Z) (x + y) (a + b)) (closedClassValue P hP) = _
  rw [htop]
  let hA := ProjectiveTangent.projective_closed a
  let hB := ProjectiveTangent.projective_closed b
  rw [← CompactDuality.fundamentalClassProduct
    (projectiveManifold a) (projectiveManifold b) P hA hB hP]
  let z := JointGeometry.Homology.Specs.homologyCross F₂ X Y a b
    (TensorProduct.tmul F₂ (closedClassValue (projectiveManifold a) hA)
      (closedClassValue (projectiveManifold b) hB))
  change (kronecker F₂ Z ((a + b : ℕ) : ℤ)).flip z
    (((a + b).choose a) • cohomologyCross F₂ X Y a b xa yb) = _
  erw [map_nsmul]
  change ((a + b).choose a) •
    (kronecker F₂ Z ((a + b : ℕ) : ℤ) (cohomologyCross F₂ X Y a b xa yb) z) = _
  erw [CompactDuality.exteriorEvaluation]
  change ((a + b).choose a) •
    (P202Specs.RealProjectiveRing.kronecker X a xa (closedClassValue (projectiveManifold a) hA) *
      P202Specs.RealProjectiveRing.kronecker Y b yb (closedClassValue (projectiveManifold b) hB)) = _
  rw [ProjectiveTangent.topPower a A hA,
    ProjectiveTangent.topPower b B hB, one_mul, nsmul_one]


section StablePowerSum

open Bundle
open SmoothManifolds.ModelData (Euclidean)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open JointGeometry.Characteristic.Specs (elementaryExpression powerSum)
open JointGeometry.WhitneySum.Specs (totalClass)
open JointGeometry.Flags.Specs (whitneyValue)
open JointGeometry.WhitneySum (totalClass_component homogeneous_elementarySymmetric)

universe u v

private theorem powerSum_of_stable_total_class
    (hexpr : Characteristic.Specs.elementaryExpression_spec_type)
    (hroots : Characteristic.Specs.powerSumRoots_type.{0})
    (hzero : Characteristic.Specs.zeroExtension_type)
    {Y : Type u} [TopologicalSpace Y] {I : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m k e : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) (he : 0 < e)
    (x : Fin (m + 1 + k) → H F₂ (TopCat.of Y) 1)
    (htotal : totalClass B = (List.ofFn fun j => 1 + homogeneous 1 (x j)).prod) :
    powerSum B e = ∑ j, (homogeneous 1 (x j)) ^ e := by
  let Y' := TopCat.of Y
  let c (i : Fin (m + 1)) : Cohomology Y' := homogeneous (i.val + 1)
    (whitneyValue B (i.val + 1))
  let d (i : Fin (m + 1 + k)) : Cohomology Y' := homogeneous (i.val + 1)
    (whitneyValue B (i.val + 1))
  let z : Fin (m + 1 + k) → Cohomology Y' := fun j => homogeneous 1 (x j)
  let lam := (Nat.Partition.indiscrete e).parts
  have hspec : (aeval c).comp (aeval (R := F₂) (fun i : Fin (m + 1 + k) =>
      if hi : i.val < m + 1 then X (⟨i.val, hi⟩ : Fin (m + 1)) else 0)) =
      aeval (R := F₂) d := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    by_cases hi : i.val < m + 1
    · rw [dite_eq_left hi, aeval_X]
    · rw [dite_eq_right hi, map_zero]
      symm
      change homogeneous (i.val + 1) (whitneyValue B (i.val + 1)) = 0
      rw [whitneyValue, dite_eq_right (by omega), dite_eq_right (by omega), map_zero]
  have hcoeff (i : Fin (m + 1 + k)) :
      d i = aeval z (esymm (Fin (m + 1 + k)) F₂ (i.val + 1)) := by
    change homogeneous (i.val + 1) (whitneyValue B (i.val + 1)) = _
    rw [← totalClass_component, htotal, homogeneous_elementarySymmetric]
    simp only [esymm, aeval_sum, aeval_prod, aeval_X, z]
    rfl
  calc
    powerSum B e = aeval c (elementaryExpression (m + 1) lam) := rfl
    _ = aeval d (elementaryExpression (m + 1 + k) lam) := by
      rw [← hspec, AlgHom.comp_apply, hzero]
    _ = ∑ j, (homogeneous 1 (x j)) ^ e := by
      rw [show d = _ from funext hcoeff]
      exact evaluate_powerSum_roots hexpr hroots he z

end StablePowerSum


section CapEvaluation

open JointGeometry.Homology.Specs (chains cochains)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open P202Specs.CupProduct (cocycleValue)
open P202Specs.CapProducts (capAt castOrdinary)
open P202Specs.SingularChains (ordinaryComplex ordinaryNonnegativeIso)

private theorem cast_cycle_projection (X : TopCat.{0}) {i j : ℤ} (h : i = j)
    (w : (ordinaryComplex F₂ F₂ X).cycles i) :
    h ▸ ((ordinaryComplex F₂ F₂ X).homologyπ i w) =
      (ordinaryComplex F₂ F₂ X).homologyπ j (h ▸ w) := by
  subst j
  rfl

private theorem cast_cycle_inclusion (X : TopCat.{0}) {i j : ℤ} (h : i = j)
    (w : (ordinaryComplex F₂ F₂ X).cycles i) :
    (ordinaryComplex F₂ F₂ X).iCycles j (h ▸ w) =
      castOrdinary F₂ h ((ordinaryComplex F₂ F₂ X).iCycles i w) := by
  subst j
  rfl

private theorem cocycleValue_on_chain (X : TopCat.{0}) (n : ℕ)
    (a : ((cochains F₂).obj (Opposite.op X)).cycles (n : ℤ))
    (z : (ordinaryComplex F₂ F₂ X).X (n : ℤ)) :
    cocycleValue F₂ X n a ((ordinaryNonnegativeIso F₂ F₂ X n).hom z) =
      (show _ →ₗ[F₂] F₂ from ((cochains F₂).obj (Opposite.op X)).iCycles (n : ℤ) a) z := by
  change (show _ →ₗ[F₂] F₂ from ((cochains F₂).obj (Opposite.op X)).iCycles (n : ℤ) a)
    ((ordinaryNonnegativeIso F₂ F₂ X n).inv ((ordinaryNonnegativeIso F₂ F₂ X n).hom z)) = _
  rw [Iso.hom_inv_id_apply]

set_option maxHeartbeats 800000 in
private theorem cup_evaluation_eq_cap (X : TopCat.{0}) (p q : ℕ)
    (μ : JointGeometry.Homology.Specs.H F₂ X ((p + q : ℕ) : ℤ))
    (D : ∀ i : ℤ, JointGeometry.Homology.Specs.HC F₂ X i ≃ₗ[F₂]
      JointGeometry.Homology.Specs.H F₂ X (((p + q : ℕ) : ℤ) - i))
    (hD : RepresentsCap X (p + q) μ D)
    (x : H F₂ X p) (y : H F₂ X q)
    (hq : ((p + q : ℕ) : ℤ) - (p : ℤ) = q) :
    kronecker F₂ X ((p + q : ℕ) : ℤ) ((naturalRing.ring X).product p q x y) μ =
      kronecker F₂ X (q : ℤ) y (hq ▸ D (p : ℤ) x) := by
  let K := (chains F₂).obj X
  let Q := (cochains F₂).obj (Opposite.op X)
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ (p : ℤ))).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ (q : ℤ))).mp inferInstance y
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
    (K.homologyπ ((p + q : ℕ) : ℤ))).mp inferInstance μ
  obtain ⟨w, hw, he⟩ := hD p a z hz
  obtain ⟨c, hc, hp⟩ := (naturalRing.ring X).represents p q a b
  let wq : K.cycles (q : ℤ) := hq ▸ w
  have heq : (hq ▸ D (p : ℤ) (Q.homologyπ (p : ℤ) a) : K.homology (q : ℤ)) =
      K.homologyπ (q : ℤ) wq := by
    rw [he]
    exact cast_cycle_projection X hq w
  have hwq : K.iCycles (q : ℤ) wq = castOrdinary F₂ hq
      (P202Specs.CapProducts.cap F₂ X p ((p + q : ℕ) : ℤ)
        (cocycleValue F₂ X p a) (K.iCycles _ z)) := by
    exact (cast_cycle_inclusion X hq w).trans (congrArg (castOrdinary F₂ hq) hw)
  have hcEval : kronecker F₂ X ((p + q : ℕ) : ℤ) (Q.homologyπ _ c) (K.homologyπ _ z) =
      cocycleValue F₂ X (p + q) c ((ordinaryNonnegativeIso F₂ F₂ X (p + q)).hom
        (K.iCycles _ z)) :=
    (P202.SurfaceCupPairing.evaluation_class F₂ K _ c z).trans
      (cocycleValue_on_chain X (p + q) c (K.iCycles _ z)).symm
  have hbEval : kronecker F₂ X (q : ℤ) (Q.homologyπ _ b) (K.homologyπ _ wq) =
      cocycleValue F₂ X q b ((ordinaryNonnegativeIso F₂ F₂ X q).hom (K.iCycles _ wq)) :=
    (P202.SurfaceCupPairing.evaluation_class F₂ K _ b wq).trans
      (cocycleValue_on_chain X q b (K.iCycles _ wq)).symm
  change kronecker F₂ X ((p + q : ℕ) : ℤ)
    ((naturalRing.ring X).product p q (Q.homologyπ _ a) (Q.homologyπ _ b)) μ =
      kronecker F₂ X (q : ℤ) (Q.homologyπ _ b)
        (hq ▸ D (p : ℤ) (Q.homologyπ _ a))
  have hprod : (naturalRing.ring X).product p q (Q.homologyπ _ a) (Q.homologyπ _ b) =
      Q.homologyπ _ c := hp
  refine (congrArg₂ (fun c z => kronecker F₂ X ((p + q : ℕ) : ℤ) c z)
    hprod hz.symm).trans (hcEval.trans ?_)
  refine Eq.trans ?_ (hbEval.symm.trans
    (congrArg (kronecker F₂ X (q : ℤ) (Q.homologyπ _ b)) heq.symm))
  rw [hwq]
  have hcap := P202.CapProducts.cap_nonnegative F₂ X p (p + q) q rfl
    (cocycleValue F₂ X p a) (K.iCycles ((p + q : ℕ) : ℤ) z)
  rw [hcap]
  erw [Iso.inv_hom_id_apply]
  have hc' : cocycleValue F₂ X (p + q) c =
      P202Specs.CupProduct.cup F₂ X p q (cocycleValue F₂ X p a) (cocycleValue F₂ X q b) := hc
  rw [hc']
  exact (P202.CapProducts.pairing F₂ X p (p + q) q rfl
    (cocycleValue F₂ X p a) (cocycleValue F₂ X q b)
    ((ordinaryNonnegativeIso F₂ F₂ X (p + q)).hom (K.iCycles _ z))).symm

end CapEvaluation


section BundleComparison

open Bundle
open SmoothManifolds.ModelData (Euclidean)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)
open JointGeometry.WhitneySum.Specs (totalClass)
open private continuous_sameFibrePairing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

universe u v w

private theorem totalClass_eq_of_fiber_equiv
    {Y : Type u} [TopologicalSpace Y] {I : Type v} {J : Type w} {E F : Y → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (B : MetricBundle m I E) (C : MetricBundle m J F)
    (L : ∀ p, E p ≃ₗ[ℝ] F p)
    (hL : Continuous (fun z : TotalSpace (Euclidean (m + 1)) E =>
      (⟨z.proj, L z.proj z.snd⟩ : TotalSpace (Euclidean (m + 1)) F))) :
    totalClass B = totalClass C := by
  let B' : MetricBundle m I E :=
    { B with
      metric := fun p => (C.metric p).compl₁₂ (L p).toLinearMap (L p).toLinearMap
      symmetric := fun p a b => C.symmetric p (L p a) (L p b)
      positive := fun p a ha => C.positive p _ ((L p).map_ne_zero_iff.mpr ha)
      continuousMetric := by
        intro i
        let V := (B.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1)
        let f (z : V) := L z.1.val ((B.chart i).symm z.1.val z.2.1)
        let g (z : V) := L z.1.val ((B.chart i).symm z.1.val z.2.2)
        have hf : Continuous (fun z : V => (⟨z.1.val, f z⟩ :
            TotalSpace (Euclidean (m + 1)) F)) :=
          hL.comp ((B.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
            (fun z => ⟨z.1.property, Set.mem_univ _⟩))
        have hg : Continuous (fun z : V => (⟨z.1.val, g z⟩ :
            TotalSpace (Euclidean (m + 1)) F)) :=
          hL.comp ((B.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
            (fun z => ⟨z.1.property, Set.mem_univ _⟩))
        exact continuous_sameFibrePairing C
          (fun z : V => (⟨z.1.val, g z⟩ : TotalSpace (Euclidean (m + 1)) F)) f hg hf }
  let idY : C(Y, Y) := ⟨id, continuous_id⟩
  let L' : MetricBundleMap B' C idY :=
    { fiber := L
      isometry := fun _ _ _ => rfl
      continuous := hL }
  have h := JointGeometry.WhitneySum.totalClass_pullback JointGeometry.Flags.whitneyNatural
    B' C idY L'
  have hId : TopCat.ofHom idY = 𝟙 (TopCat.of Y) := rfl
  rw [hId] at h
  refine (JointGeometry.WhitneySum.totalClass_metric_independent
    JointGeometry.Flags.whitneyNatural JointGeometry.Flags.whitneyNatural B B').trans (h.trans ?_)
  ext i
  rw [JointGeometry.WhitneySum.totalPullback_component]
  exact ConcreteCategory.congr_hom
    ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ (i : ℤ)).map_id _) _

end BundleComparison


section ProjectiveTangentNumber

open JointGeometry.WhitneySum.Specs (totalClass)
open JointGeometry.Characteristic.Specs (tangentClass characteristicNumber powerSum)
open Geo0702.Spin.Projectivization (underlyingMetricBundle)

private noncomputable def canonicalTangentMetricBundle
    {r : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold (r + 1) .euclidean M) :=
  let R := P202.MetricData.tangentRealization S
  letI := R.space.topology
  let g := Classical.choice (Geo0702.exists_riemannianMetric S)
  (underlyingMetricBundle (m := r) R.space.bundle g).val

private noncomputable def canonicalTangentTotalClass
    {r : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold (r + 1) .euclidean M) :
    Cohomology (TopCat.of M) :=
  letI := (P202.MetricData.tangentRealization S).space.topology
  totalClass (canonicalTangentMetricBundle S)

set_option maxHeartbeats 450000 in
private theorem projectiveNumber_of_tangent_totalClass
    (hexpr : Characteristic.Specs.elementaryExpression_spec_type)
    (hroots : Characteristic.Specs.powerSumRoots_type.{0})
    (hzero : Characteristic.Specs.zeroExtension_type)
    (r : ℕ) (A : Tautological (r + 1)) (he : Even (r + 1))
    (htotal : canonicalTangentTotalClass (projectiveManifold (r + 1)) =
        (1 + homogeneous 1 (classOne A)) ^ (r + 1 + 1)) :
    characteristicNumber (projectiveManifold (r + 1))
      (ProjectiveTangent.projective_closed (r + 1)) (Nat.Partition.indiscrete (r + 1)) = 1 := by
  let S := projectiveManifold (r + 1)
  let hS := ProjectiveTangent.projective_closed (r + 1)
  let X := TopCat.of (RP (r + 1))
  let R := P202.MetricData.tangentRealization S
  letI := R.space.topology
  let B := canonicalTangentMetricBundle S
  change totalClass B = (1 + homogeneous 1 (classOne A)) ^ (r + 1 + 1) at htotal
  have hconst : totalClass B =
      (List.ofFn (fun _ : Fin (r + 1 + 1) => 1 + homogeneous 1 (classOne A))).prod := by
    rw [List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact htotal
  have hpow := powerSum_of_stable_total_class hexpr hroots hzero
    (k := 1) B (Nat.succ_pos r) (fun _ => classOne A) hconst
  change kronecker F₂ X (↑(r + 1 : ℕ) : ℤ) (powerSum B (r + 1) (r + 1)) (closedClassValue S hS) = 1
  rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, homogeneous_cupPower]
  let c := cupPower (naturalRing.ring X) (classOne A) (r + 1)
  have hn := (homogeneous (r + 1) (X := X)).map_nsmul (r + 1 + 1) c
  erw [← hn]
  let evaluate := (kronecker F₂ X (↑(r + 1 : ℕ) : ℤ)).flip (closedClassValue S hS)
  have hp : (homogeneous (r + 1) ((r + 1 + 1) • c) : Cohomology X) (r + 1) =
      (r + 1 + 1) • c := DirectSum.of_eq_same _ _
  refine (congrArg evaluate hp).trans ?_
  erw [map_nsmul]
  change (r + 1 + 1) •
    (P202Specs.RealProjectiveRing.kronecker X (r + 1) c (closedClassValue S hS)) = 1
  rw [ProjectiveTangent.topPower (r + 1) A hS, nsmul_one]
  exact ZMod.natCast_eq_one_iff_odd.mpr (he.add_one)


open SmoothManifolds.BundleOperationsData (TangentRealization TangentIndex)
open SmoothManifolds.TangentBundleData (TangentBundleStructure TotalSpace)
open SmoothManifolds.TangentData (TangentSpace)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)

set_option maxHeartbeats 450000 in
/-- Two realizations of the intrinsic tangent bundle agree via the identity on derivations. -/
private theorem tangentRealization_totalClass
    {r : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold (r + 1) .euclidean M)
    (TB : TangentBundleStructure S) (R : TangentRealization TB)
    (B : @MetricBundle M _ r (TangentIndex S) (TangentSpace S) _ _ R.space.topology) :
    canonicalTangentTotalClass S = @totalClass M _ (TangentIndex S) (TangentSpace S) _ _ r
      R.space.topology B := by
  let TB₀ := P202.MetricData.tangentStructure S
  let R₀ := P202.MetricData.tangentRealization S
  let B₀ := canonicalTangentMetricBundle S
  let f : Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean (r + 1)) (TangentSpace S) →
      TotalSpace S := fun z => ⟨z.proj, z.snd⟩
  let k : TotalSpace S →
      Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean (r + 1)) (TangentSpace S) :=
    fun z => ⟨z.1, z.2⟩
  have hf : @Continuous _ _ R₀.space.topology TB₀.topology f :=
    (@continuous_iff_continuousAt _ _ R₀.space.topology TB₀.topology f).mpr
      (fun z => (R₀.smooth_to_original z).1)
  have hk : @Continuous _ _ TB.topology R.space.topology k :=
    (@continuous_iff_continuousAt _ _ TB.topology R.space.topology k).mpr
      (fun z => (R.smooth_from_original z).1)
  have hid : @Continuous _ _ TB₀.topology TB.topology id :=
    (@continuous_iff_continuousAt _ _ TB₀.topology TB.topology id).mpr
      (fun z => (SmoothManifolds.TangentBundle.identity_smooth S TB₀ TB z).1)
  have hmid := @Continuous.comp _ _ _ R₀.space.topology TB₀.topology TB.topology f id hid hf
  have hfull := @Continuous.comp _ _ _ R₀.space.topology TB.topology R.space.topology
    (id ∘ f) k hk hmid
  exact @totalClass_eq_of_fiber_equiv M _ (TangentIndex S) (TangentIndex S)
    (TangentSpace S) (TangentSpace S) _ _ _ _ r R₀.space.topology R.space.topology
    B₀ B (fun _ => LinearEquiv.refl ℝ _) hfull

end ProjectiveTangentNumber


section RepeatedLine

open Bundle Topology Filter
open SmoothManifolds.ModelData (Euclidean)

private theorem repeatedLine_isInducing
    {Y : Type u} [TopologicalSpace Y] {E : Y → Type u} {ι : Type v} (m : ℕ)
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) (fun p => Fin (m + 1) → E p))]
    (D : ι → Trivialization (Euclidean 1) (TotalSpace.proj (F := Euclidean 1) (E := E)))
    (W : ι → Trivialization (Euclidean (m + 1))
      (TotalSpace.proj (F := Euclidean (m + 1)) (E := fun p => Fin (m + 1) → E p)))
    (hcover : ∀ p, ∃ i, p ∈ (W i).baseSet)
    (hbase : ∀ i, (W i).baseSet = (D i).baseSet)
    (hcoord : ∀ i p, p ∈ (W i).baseSet → ∀ (v : Fin (m + 1) → E p) j,
      ((W i) ⟨p, v⟩).2 j = ((D i) ⟨p, v j⟩).2 0) :
    IsInducing (fun w : TotalSpace (Euclidean (m + 1)) (fun p => Fin (m + 1) → E p) =>
      fun j => (⟨w.proj, w.snd j⟩ : TotalSpace (Euclidean 1) E)) := by
  let V := TotalSpace (Euclidean (m + 1)) (fun p => Fin (m + 1) → E p)
  let f (w : V) (j : Fin (m + 1)) := (⟨w.proj, w.snd j⟩ : TotalSpace (Euclidean 1) E)
  apply isInducing_iff_nhds.mpr
  intro w
  obtain ⟨i, hi⟩ := hcover w.proj
  have hw : w ∈ (W i).source := (W i).mem_source.mpr hi
  have hf (j : Fin (m + 1)) : f w j ∈ (D i).source :=
    (D i).mem_source.mpr (hbase i ▸ hi)
  change 𝓝 w = Filter.comap f (𝓝 (f w))
  apply eq_of_forall_le_iff
  intro l
  rw [← Filter.tendsto_id', ← Filter.tendsto_iff_comap, (W i).tendsto_nhds_iff hw]
  rw [tendsto_pi_nhds (f := f)]
  simp only [id_eq, Function.comp_id]
  have hvalue (j : Fin (m + 1)) :
      ((W i) w).2 j = ((D i) (f w j)).2 0 := hcoord i w.proj hi w.snd j
  have hcongr (hp : Tendsto (fun z : V => z.proj) l (𝓝 w.proj)) (j : Fin (m + 1)) :
      (fun z : V => ((W i) z).2 j) =ᶠ[l] fun z => ((D i) (f z j)).2 0 := by
    filter_upwards [hp ((W i).open_baseSet.mem_nhds hi)] with z hz
    exact hcoord i z.proj hz z.snd j
  constructor
  · rintro ⟨hp, hv⟩ j
    apply ((D i).tendsto_nhds_iff (hf j)).mpr
    refine ⟨hp, tendsto_pi_nhds.mpr fun k => ?_⟩
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    rw [← hvalue j]
    exact ((tendsto_pi_nhds.mp hv) j).congr' (hcongr hp j)
  · intro h
    have hh (j : Fin (m + 1)) := ((D i).tendsto_nhds_iff (hf j)).mp (h j)
    have hp : Tendsto (fun z : V => z.proj) l (𝓝 w.proj) := (hh 0).1
    refine ⟨hp, tendsto_pi_nhds.mpr fun j => ?_⟩
    rw [hvalue j]
    exact ((tendsto_pi_nhds.mp (hh j).2) 0).congr' (hcongr hp j).symm


open SmoothManifolds.BundleOperationsData (DirectSumBundle)
open SmoothManifolds.BundleData (SmoothVectorBundle)

private theorem smoothDirectSum_isSumTopology
    {Y : Type u} [TopologicalSpace Y] {n m k : ℕ} {S : Manifold n .euclidean Y}
    {E F : Y → Type u} {I : Type v} {J : Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (k + 1)) F)]
    (B : SmoothVectorBundle S (m + 1) I E) (C : SmoothVectorBundle S (k + 1) J F)
    (V : DirectSumBundle B C) :
    letI := V.space.topology
    IsInducing (fun z : TotalSpace (Euclidean ((m + 1) + (k + 1))) (fun p => E p × F p) =>
      ((⟨z.proj, z.snd.1⟩ : TotalSpace (Euclidean (m + 1)) E),
       (⟨z.proj, z.snd.2⟩ : TotalSpace (Euclidean (k + 1)) F))) := by
  letI := V.space.topology
  let D := TotalSpace (Euclidean ((m + 1) + (k + 1))) (fun p => E p × F p)
  let f (w : D) := (⟨w.proj, w.snd.1⟩ : TotalSpace (Euclidean (m + 1)) E)
  let g (w : D) := (⟨w.proj, w.snd.2⟩ : TotalSpace (Euclidean (k + 1)) F)
  change IsInducing (fun w : D => (f w, g w))
  apply isInducing_iff_nhds.mpr
  intro z
  obtain ⟨i, hi⟩ := V.space.bundle.covers z.proj
  let b := B.trivialization i.1
  let c := C.trivialization i.2
  let d := V.space.bundle.trivialization i
  have hbase : d.baseSet = b.baseSet ∩ c.baseSet := by
    dsimp [b, c, d]
    simp only [SmoothVectorBundle.trivialization_baseSet, V.baseSet]
  have hD : z.proj ∈ d.baseSet := (V.space.bundle.trivialization_baseSet i).symm ▸ hi
  have hBC : z.proj ∈ b.baseSet ∩ c.baseSet := hbase ▸ hD
  let hcoordL (w : D) (hw : w.proj ∈ d.baseSet) (j : Fin (m + 1)) :
      (d w).2 (j.castAdd (k + 1)) = (b (f w)).2 j :=
    V.coordinates_left i w.proj ((V.space.bundle.trivialization_baseSet i) ▸ hw) w.snd j
  let hcoordR (w : D) (hw : w.proj ∈ d.baseSet) (j : Fin (k + 1)) :
      (d w).2 (j.natAdd (m + 1)) = (c (g w)).2 j :=
    V.coordinates_right i w.proj ((V.space.bundle.trivialization_baseSet i) ▸ hw) w.snd j
  apply eq_of_forall_le_iff
  intro l
  rw [← Filter.tendsto_id', ← Filter.tendsto_iff_comap,
    d.tendsto_nhds_iff (d.mem_source.mpr hD), nhds_prod_eq, Filter.tendsto_prod_iff',
    b.tendsto_nhds_iff (b.mem_source.mpr hBC.1), c.tendsto_nhds_iff (c.mem_source.mpr hBC.2)]
  change (Tendsto (fun w : D => w.proj) l (𝓝 z.proj) ∧
    Tendsto (fun w => (d w).2) l (𝓝 (d z).2)) ↔
    (Tendsto (fun w : D => w.proj) l (𝓝 z.proj) ∧ Tendsto (fun w => (b (f w)).2) l (𝓝 (b (f z)).2)) ∧
    (Tendsto (fun w : D => w.proj) l (𝓝 z.proj) ∧ Tendsto (fun w => (c (g w)).2) l (𝓝 (c (g z)).2))
  have hnear (hp : Tendsto (fun w : D => w.proj) l (𝓝 z.proj)) :
      ∀ᶠ w : D in l, w.proj ∈ d.baseSet := hp (d.open_baseSet.mem_nhds hD)
  have hL (hp : Tendsto (fun w : D => w.proj) l (𝓝 z.proj)) (j : Fin (m + 1)) :
      (fun w : D => (d w).2 (j.castAdd (k + 1))) =ᶠ[l] fun w => (b (f w)).2 j :=
    (hnear hp).mono (fun w hw => hcoordL w hw j)
  have hR (hp : Tendsto (fun w : D => w.proj) l (𝓝 z.proj)) (j : Fin (k + 1)) :
      (fun w : D => (d w).2 (j.natAdd (m + 1))) =ᶠ[l] fun w => (c (g w)).2 j :=
    (hnear hp).mono (fun w hw => hcoordR w hw j)
  constructor
  · rintro ⟨hp, hv⟩
    refine ⟨⟨hp, tendsto_pi_nhds.mpr fun j => ?_⟩, ⟨hp, tendsto_pi_nhds.mpr fun j => ?_⟩⟩
    · rw [← hcoordL z hD j]
      exact ((tendsto_pi_nhds.mp hv) (j.castAdd _)).congr' (hL hp j)
    · rw [← hcoordR z hD j]
      exact ((tendsto_pi_nhds.mp hv) (j.natAdd _)).congr' (hR hp j)
  · rintro ⟨⟨hp, hvL⟩, ⟨_, hvR⟩⟩
    refine ⟨hp, tendsto_pi_nhds.mpr ?_⟩
    intro j
    refine Fin.addCases (motive := fun j => Tendsto (fun w : D => (d w).2 j) l (𝓝 ((d z).2 j))) ?_ ?_ j
    · intro j
      rw [hcoordL z hD j]
      exact ((tendsto_pi_nhds.mp hvL) j).congr' (hL hp j).symm
    · intro j
      rw [hcoordR z hD j]
      exact ((tendsto_pi_nhds.mp hvR) j).congr' (hR hp j).symm

end RepeatedLine


section ProjectiveStableTangent

open Bundle
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.BundleMetrics (exists_smoothFiberMetric)
open Geo0702.Spin.Projectivization (underlyingMetricBundle)
open Geo0702.ThomData.Spec (ofSmoothBundle)
open JointGeometry.WhitneySum.Specs (totalClass IsTrivial LineDecomposition)
open JointGeometry.Flags.Specs (lineAtlasOfMetric whitneyValue)
open JointGeometry.ProjectiveTangent.Specs (Dual)
open SmoothManifolds.ProjectiveData (projectiveLocus)

set_option maxHeartbeats 1800000 in
private theorem projective_tangent_totalClass (r : ℕ) (A : Tautological (r + 1)) :
    canonicalTangentTotalClass (projectiveManifold (r + 1)) =
      (1 + homogeneous 1 (classOne A)) ^ (r + 1 + 1) := by
  let S := projectiveManifold (r + 1)
  obtain ⟨TB, R, g, hg, U, V, W, e, hu, hucoord, hw, hwcoord, he, hs, hsinv⟩ :=
    ProjectiveTangent.tangent (r + 1) A
  letI := R.space.topology
  letI := U.topology
  letI := V.space.topology
  letI := W.topology
  letI := A.line.topology
  letI := A.dual.space.topology
  obtain ⟨gR⟩ := exists_smoothFiberMetric R.space.bundle
  obtain ⟨gU⟩ := exists_smoothFiberMetric U.bundle
  obtain ⟨gV⟩ := exists_smoothFiberMetric V.space.bundle
  obtain ⟨gW⟩ := exists_smoothFiberMetric W.bundle
  obtain ⟨gD⟩ := exists_smoothFiberMetric A.dual.space.bundle
  let B := (underlyingMetricBundle (m := r) R.space.bundle gR).val
  let C := (underlyingMetricBundle (m := 0) U.bundle gU).val
  let D := (underlyingMetricBundle (m := r + 1) V.space.bundle gV).val
  let W' := (underlyingMetricBundle (m := r + 1) W.bundle gW).val
  let L := (underlyingMetricBundle (m := 0) A.dual.space.bundle gD).val
  have hC : IsTrivial (E := fun _ : RP (r + 1) => Euclidean 1) 0 := by
    refine ⟨U.bundle.trivialization (), U.bundle.linear (), ?_⟩
    rw [U.bundle.trivialization_baseSet, hu]
  have hBD : totalClass D = totalClass B :=
    JointGeometry.WhitneySum.stabilization B C D
      (smoothDirectSum_isSumTopology R.space.bundle U.bundle V) hC
  have hDW : totalClass D = totalClass W' :=
    totalClass_eq_of_fiber_equiv D W' e
      (continuous_iff_continuousAt.mpr (fun z => (hs z).1))
  let allLines (_ : Fin (r + 1 + 1)) := L
  have hDb (i : Fin (r + 1 + 1)) :
      (A.dual.space.bundle.trivialization i).baseSet = projectiveLocus i := by
    rw [A.dual.space.bundle.trivialization_baseSet, A.dual.baseSet, A.domain]
  have hWb (i : Fin (r + 1 + 1)) :
      (W.bundle.trivialization i).baseSet = projectiveLocus i := by
    rw [W.bundle.trivialization_baseSet, hw]
  have hdecomp : Nonempty (LineDecomposition
      (X := RP (r + 1)) (m := r + 1) (E := fun p => Fin (r + 1 + 1) → Dual p)
      (L := fun _ p => Dual p)) := by
    refine ⟨⟨fun _ => LinearEquiv.refl ℝ _, repeatedLine_isInducing (r + 1)
      A.dual.space.bundle.trivialization W.bundle.trivialization ?_ ?_ ?_⟩⟩
    · intro p
      obtain ⟨i, hi⟩ := W.bundle.covers p
      exact ⟨i, (W.bundle.trivialization_baseSet i).symm ▸ hi⟩
    · intro i
      exact (hWb i).trans (hDb i).symm
    · intro i p hp v j
      exact hwcoord i p (hWb i ▸ hp) v j
  have hEuler : lineAtlasOfMetric L = ofSmoothBundle A.dual.space.bundle := rfl
  have h1 : whitneyValue L 1 = classOne A := by
    have ht : JointGeometry.ThomIso.Specs.Normalized (lineAtlasOfMetric L) A.thom := by
      rw [hEuler]
      exact A.normalized
    exact JointGeometry.Flags.whitneyLine L A.thom ht
  have hsplit := JointGeometry.WhitneySum.splitFormula W' allLines hdecomp
  calc
    canonicalTangentTotalClass S = totalClass B := tangentRealization_totalClass S TB R B
    _ = totalClass W' := hBD.symm.trans hDW
    _ = (1 + homogeneous 1 (classOne A)) ^ (r + 1 + 1) := by
      rw [hsplit, List.prod_ofFn]
      simp only [allLines, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem projectiveNumber : Specs.projectiveNumber_type := by
  intro e he hEven
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨A⟩ := ProjectiveTangent.tautological (r + 1)
  exact ⟨ProjectiveTangent.projective_closed (r + 1),
    projectiveNumber_of_tangent_totalClass Characteristic.BundleAlgebra.elementaryExpression_spec
      Characteristic.BundleAlgebra.powerSumRoots Characteristic.BundleAlgebra.zeroExtension r A hEven
      (projective_tangent_totalClass r A)⟩

end ProjectiveStableTangent


section HypersurfacePairing

open JointGeometry.Homology.Specs (chains homologyFunctor)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open JointGeometry.ZeroLocus.Specs (zeros)

private theorem cupPower_product_left (X : TopCat.{0}) (x : H F₂ X 1) (q : ℕ) :
    (naturalRing.ring X).product 1 q x (cupPower (naturalRing.ring X) x q) =
      cupPower (naturalRing.ring X) x (1 + q) := by
  apply DirectSum.of_injective (β := H F₂ X) (1 + q)
  let := (naturalRing.ring X).gradedRing
  rw [← (naturalRing.ring X).product_eq, ← DirectSum.of_mul_of]
  change (homogeneous 1 x : Cohomology X) *
    homogeneous q (cupPower (naturalRing.ring X) x q) = _
  rw [← homogeneous_cupPower, ← homogeneous_cupPower, Nat.add_comm 1 q, pow_succ']

private theorem cupPower_evaluation_eq_cap (X : TopCat.{0}) (n q : ℕ)
    (hn : 1 + q = n) (hq : (n : ℤ) - 1 = q)
    (μ : JointGeometry.Homology.Specs.H F₂ X (n : ℤ))
    (D : ∀ i : ℤ, JointGeometry.Homology.Specs.HC F₂ X i ≃ₗ[F₂]
      JointGeometry.Homology.Specs.H F₂ X ((n : ℤ) - i))
    (hD : RepresentsCap X n μ D)
    (x : H F₂ X 1) :
    kronecker F₂ X (n : ℤ) (cupPower (naturalRing.ring X) x n) μ =
      kronecker F₂ X (q : ℤ) (cupPower (naturalRing.ring X) x q) (hq ▸ D 1 x) := by
  subst n
  rw [← cupPower_product_left X x q]
  exact cup_evaluation_eq_cap X 1 q μ D hD x _ hq

private theorem projectiveHypersurfaceCupEvaluation {a b : ℕ}
    (A : Tautological a) (B : Tautological b)
    (P : Manifold (a + b) .euclidean (RP a × RP b)) (hP : IsClosedManifold P)
    {E : RP a × RP b → Type} [∀ p, AddCommGroup (E p)] (s : ∀ p, E p)
    (T : Manifold (a + b - 1) .euclidean (zeros s)) (hT : IsClosedManifold T)
    (D : ∀ i : ℤ, JointGeometry.Homology.Specs.HC F₂ (TopCat.of (RP a × RP b)) i ≃ₗ[F₂]
      JointGeometry.Homology.Specs.H F₂ (TopCat.of (RP a × RP b)) ((↑(a + b : ℕ) : ℤ) - i))
    (hD : RepresentsCap (TopCat.of (RP a × RP b)) (a + b) (closedClassValue P hP) D)
    (hq : (↑(a + b : ℕ) : ℤ) - 1 = ((a + b - 1 : ℕ) : ℤ))
    (hpush : (hq ▸ D 1 (pulledClass A B) :
        JointGeometry.Homology.Specs.H F₂ (TopCat.of (RP a × RP b)) ((a + b - 1 : ℕ) : ℤ)) =
      (homologyFunctor F₂ ((a + b - 1 : ℕ) : ℤ)).map
        (JointGeometry.ZeroLocus.Specs.inclusion s) (closedClassValue T hT)) :
    kronecker F₂ (TopCat.of (zeros s)) ((a + b - 1 : ℕ) : ℤ)
      (cupPower (naturalRing.ring _) (hPullback F₂ (JointGeometry.ZeroLocus.Specs.inclusion s) 1 (pulledClass A B)) (a + b - 1))
      (closedClassValue T hT) = ((a + b).choose a : F₂) := by
  let X := TopCat.of (RP a × RP b)
  let Y := TopCat.of (zeros s)
  let q := a + b - 1
  let x := pulledClass A B
  have hn : 1 + q = a + b := by dsimp [q]; omega
  let z := (homologyFunctor F₂ (q : ℤ)).map (JointGeometry.ZeroLocus.Specs.inclusion s)
    (closedClassValue T hT)
  have hcap := cupPower_evaluation_eq_cap X (a + b) q hn hq (closedClassValue P hP) D hD x
  have hpair : kronecker F₂ X (q : ℤ) (cupPower (naturalRing.ring X) x q) z =
      ((a + b).choose a : F₂) :=
    (congrArg (kronecker F₂ X (q : ℤ) (cupPower (naturalRing.ring X) x q)) hpush.symm).trans
      (hcap.symm.trans (projectiveProductCupEvaluation A B P hP))
  let c := cupPower (naturalRing.ring X) x q
  change kronecker F₂ Y (q : ℤ) (cupPower (naturalRing.ring Y)
    (hPullback F₂ (JointGeometry.ZeroLocus.Specs.inclusion s) 1 x) q) (closedClassValue T hT) = _
  rw [← cupPower_natural naturalRing]
  have hnaturality := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    ((chains F₂).map (JointGeometry.ZeroLocus.Specs.inclusion s)) LinearMap.id (q : ℤ) c (closedClassValue T hT)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hnaturality
  exact hnaturality.trans hpair


private theorem projectiveHypersurfaceCupEvaluation_of_pushforward {a b : ℕ}
    (A : Tautological a) (B : Tautological b)
    (P : Manifold (a + b) .euclidean (RP a × RP b)) (hP : IsClosedManifold P)
    {E : RP a × RP b → Type} [∀ p, AddCommGroup (E p)] (s : ∀ p, E p)
    (T : Manifold (a + b - 1) .euclidean (zeros s)) (hT : IsClosedManifold T)
    (D : ∀ i : ℤ, JointGeometry.Homology.Specs.HC F₂ (TopCat.of (RP a × RP b)) i ≃ₗ[F₂]
      JointGeometry.Homology.Specs.H F₂ (TopCat.of (RP a × RP b)) ((↑(a + b : ℕ) : ℤ) - i))
    (hD : RepresentsCap (TopCat.of (RP a × RP b)) (a + b) (closedClassValue P hP) D)
    (hn : 1 ≤ a + b)
    (hpush : D 1 (pulledClass A B) =
      Eq.mpr (congrArg (fun i : ℤ => ↥(JointGeometry.Homology.Specs.H F₂ (TopCat.of (RP a × RP b)) i))
        (show (↑(a + b : ℕ) : ℤ) - 1 = ((a + b - 1 : ℕ) : ℤ) by omega))
        ((homologyFunctor F₂ ((a + b - 1 : ℕ) : ℤ)).map
          (JointGeometry.ZeroLocus.Specs.inclusion s) (closedClassValue T hT))) :
    kronecker F₂ (TopCat.of (zeros s)) ((a + b - 1 : ℕ) : ℤ)
      (cupPower (naturalRing.ring _) (hPullback F₂ (JointGeometry.ZeroLocus.Specs.inclusion s) 1 (pulledClass A B)) (a + b - 1))
      (closedClassValue T hT) = ((a + b).choose a : F₂) := by
  have hq : (↑(a + b : ℕ) : ℤ) - 1 = ((a + b - 1 : ℕ) : ℤ) := by omega
  let X := TopCat.of (RP a × RP b)
  let z := (homologyFunctor F₂ ((a + b - 1 : ℕ) : ℤ)).map
    (JointGeometry.ZeroLocus.Specs.inclusion s) (closedClassValue T hT)
  have hcast {j k : ℤ} (hjk : j = k) (z : JointGeometry.Homology.Specs.H F₂ X k) :
      (hjk ▸ (Eq.mpr (congrArg (fun i : ℤ => ↥(JointGeometry.Homology.Specs.H F₂ X i)) hjk) z) :
        JointGeometry.Homology.Specs.H F₂ X k) = z := by
    subst k
    rfl
  have he : D 1 (pulledClass A B) =
      Eq.mpr (congrArg (fun i : ℤ => ↥(JointGeometry.Homology.Specs.H F₂ X i)) hq) z := hpush
  have h' : (hq ▸ D 1 (pulledClass A B) :
      JointGeometry.Homology.Specs.H F₂ X ((a + b - 1 : ℕ) : ℤ)) = z :=
    (congrArg (fun t : JointGeometry.Homology.Specs.H F₂ X _ => hq ▸ t) he).trans (hcast hq z)
  exact projectiveHypersurfaceCupEvaluation A B P hP s T hT D hD hq h'

/-- The restricted power of the tensor-line class on the actual closed
orthogonal-pairs manifold evaluates to the ambient binomial coefficient. -/
theorem orthogonalPairsCupEvaluation {a b : ℕ} (ha : 2 ≤ a) (h : a ≤ b)
    (A : Tautological a) (B : Tautological b) :
    ∃ (T : Manifold (a + b - 1) .euclidean (orthogonalPairs h))
      (hT : IsClosedManifold T),
      let i : TopCat.of (orthogonalPairs h) ⟶ TopCat.of (RP a × RP b) :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      kronecker F₂ (TopCat.of (orthogonalPairs h)) ((a + b - 1 : ℕ) : ℤ)
        (cupPower (naturalRing.ring _) (hPullback F₂ i 1 (pulledClass A B)) (a + b - 1))
        (closedClassValue T hT) = ((a + b).choose a : F₂) := by
  obtain ⟨C, P, hP, L, M, N, s, hchart, hsection, hzero, hs, htrans,
    T, hT, hi, hnormal, D, hD, hpush⟩ :=
    ProjectiveTangent.orthogonalHypersurface a b ha h A B
  have heval := projectiveHypersurfaceCupEvaluation_of_pushforward A B P hP s T hT D hD
    (by omega) hpush
  rw [← hzero]
  exact ⟨T, hT, heval⟩

end HypersurfacePairing

section HypersurfaceTangent

open Bundle Topology
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.BundleOperationsData (PullbackBundle NormalBundle DirectSumBundle TangentIndex)
open SmoothManifolds.MetricSplittingData (SmoothBundleIso)
open SmoothManifolds.BundleMetricData (SmoothFiberMetric)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open SmoothManifolds.BundleMetrics (exists_smoothFiberMetric)
open SmoothManifolds.ConstantRankData (SmoothBundleMorphism)
open SmoothManifolds.BundleOperations (exists_directSum exists_pullback)
open Geo0702.Spin.Projectivization (underlyingMetricBundle)
open JointGeometry.Characteristic.Specs (powerSum tangentClass characteristicNumber)
open JointGeometry.WhitneySum (totalPullback)
open JointGeometry.WhitneySum.Specs (totalClass)
open JointGeometry.Flags.Specs (whitneyValue)
open JointGeometry.ZeroLocus.Specs (zeros inclusion graph IsTransverse NormalIdentification)
open JointGeometry.Smooth (IsSmoothEmbedding)
open private normalDerivative normalDerivative_smooth normalDerivative_surjective
  normalDerivative_kernel from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_NormalGeometry
open Geo0702.ThomData.Spec (ofSmoothBundle eulerClass)
open Geo0702.Thom.Spec (BundleMap)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open SmoothManifolds.DifferentialData (IsDifferential)
open SmoothManifolds.MapData (IsSmoothMap)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.AtlasData (maximalExtension)
open SmoothManifolds.ProductData (ProductCoordinates productAtlas)

private theorem powerSum_eq_of_totalClass
    {Y : Type} [TopologicalSpace Y] {I J : Type} {E F : Y → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)] {m : ℕ}
    [tE : TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [tF : TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (B : MetricBundle m I E) (C : MetricBundle m J F)
    (h : totalClass B = totalClass C) (e : ℕ) :
    powerSum B e = powerSum C e := by
  have hc (i : Fin (m + 1)) :
      homogeneous (i.val + 1) (whitneyValue B (i.val + 1)) =
        homogeneous (i.val + 1) (whitneyValue C (i.val + 1)) := by
    rw [← JointGeometry.WhitneySum.totalClass_component B,
      ← JointGeometry.WhitneySum.totalClass_component C, h]
  unfold powerSum Characteristic.Specs.bundleClass
  rw [funext hc]

private theorem smoothPullback_powerSum
    {n d m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    {E : X → Type} {I : Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {B : SmoothVectorBundle S (m + 1) I E} (f : C(Y, X))
    (P : PullbackBundle B T f) (A : MetricBundle m I E)
    (C : @MetricBundle Y _ m I (fun p => E (f p)) _ _ P.space.topology) (e : ℕ) :
    letI := P.space.topology
    powerSum C e = totalPullback (TopCat.ofHom f) (powerSum A e) := by
  letI := P.space.topology
  exact Characteristic.BundleAlgebra.bundleClass_pullback_of_linear C A f
    (fun p => LinearEquiv.refl ℝ (E (f p)))
    (continuous_iff_continuousAt.mpr (fun z => (P.canonical_smooth z).1)) _

private theorem line_powerSum
    {Y : Type} [TopologicalSpace Y] {I : Type} {E : Y → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    (B : MetricBundle 0 I E) {e : ℕ} (he : 0 < e) :
    powerSum B e = (homogeneous 1 (whitneyValue B 1)) ^ e := by
  have htotal : totalClass B =
      (List.ofFn fun _ : Fin (0 + 1 + 0) => 1 + homogeneous 1 (whitneyValue B 1)).prod := by
    simp only [totalClass, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h0 : homogeneous 0 (whitneyValue B 0) = 1 := by
      change homogeneous 0 (JointGeometry.Flags.Specs.whitneyZeroValue (TopCat.of Y) 0) = 1
      rw [JointGeometry.Flags.Specs.whitneyZeroValue, dite_eq_left rfl]
      rfl
    rw [h0, Nat.add_zero, pow_one]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add, Nat.add_zero, one_nsmul] using
    powerSum_of_stable_total_class Characteristic.BundleAlgebra.elementaryExpression_spec
      Characteristic.BundleAlgebra.powerSumRoots Characteristic.BundleAlgebra.zeroExtension
      (k := 0) B he (fun _ => whitneyValue B 1) htotal

private theorem smoothPullback_isInducing
    {n d r : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    {E : X → Type} {I : Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r I E} (f : Y → X) (P : PullbackBundle B T f) :
    letI := P.space.topology
    IsInducing (fun z : TotalSpace (Euclidean r) (fun p => E (f p)) =>
      (z.proj, (⟨f z.proj, z.snd⟩ : TotalSpace (Euclidean r) E))) := by
  letI := P.space.topology
  apply isInducing_iff_nhds.mpr
  intro z
  obtain ⟨i, hi⟩ := B.covers (f z.proj)
  let c := B.trivialization i
  let b := P.space.bundle.trivialization i
  have hc : f z.proj ∈ c.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hb : z.proj ∈ b.baseSet := by
    change z.proj ∈ (P.space.bundle.trivialization i).baseSet
    rw [P.space.bundle.trivialization_baseSet, P.baseSet]
    exact hi
  apply eq_of_forall_le_iff
  intro l
  rw [← Filter.tendsto_id', ← Filter.tendsto_iff_comap,
    b.tendsto_nhds_iff (b.mem_source.mpr hb), nhds_prod_eq, Filter.tendsto_prod_iff',
    c.tendsto_nhds_iff (c.mem_source.mpr hc)]
  have heq (w : TotalSpace (Euclidean r) (fun p => E (f p))) (hw : f w.proj ∈ c.baseSet) :
      (b w).2 = (c ⟨f w.proj, w.snd⟩).2 :=
    P.coordinates i w.proj (B.trivialization_baseSet i ▸ hw) w.snd
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · have hh : Filter.Tendsto
          (fun w : TotalSpace (Euclidean r) (fun p => E (f p)) =>
            (⟨f w.proj, w.snd⟩ : TotalSpace (Euclidean r) E)) l (𝓝 ⟨f z.proj, z.snd⟩) :=
        ((P.canonical_smooth z).1.tendsto).comp
          ((b.tendsto_nhds_iff (b.mem_source.mpr hb)).mpr h)
      exact ((c.tendsto_nhds_iff (c.mem_source.mpr hc)).mp hh).1
    · rw [← heq z hc]
      have hnear : ∀ᶠ w in l, w.proj ∈ b.baseSet := h.1 (b.open_baseSet.mem_nhds hb)
      exact h.2.congr' (hnear.mono (fun w hw =>
        heq w (by
          change w.proj ∈ (P.space.bundle.trivialization i).baseSet at hw
          rw [P.space.bundle.trivialization_baseSet, P.baseSet] at hw
          exact (B.trivialization_baseSet i).symm ▸ hw)))
  · rintro ⟨hp, hf, hv⟩
    refine ⟨hp, ?_⟩
    rw [heq z hc]
    have hnear : ∀ᶠ w in l, f w.proj ∈ c.baseSet := hf (c.open_baseSet.mem_nhds hc)
    exact hv.congr' (hnear.mono (fun w hw =>
      (heq w hw).symm))

private theorem projective_powerSum_zero
    {a m : ℕ} {I : Type} {E : RP a → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {e : ℕ} (he : a < e) :
    powerSum B e = 0 := by
  change Characteristic.Specs.bundleClass B (Nat.Partition.indiscrete e) = 0
  have hz := projectiveCohomology_eq_zero he
    (Characteristic.Specs.bundleClass B (Nat.Partition.indiscrete e) e)
  rw [Characteristic.BundleAlgebra.bundleDegree B (Nat.Partition.indiscrete e), hz, map_zero]

private theorem powerSum_add_of_inducing
    {Y : Type} [TopologicalSpace Y] {I J K : Type} {E F : Y → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)] {m n r : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean (r + 1)) (fun p => E p × F p))]
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle r K (fun p => E p × F p)) (hr : r = m + n + 1)
    (ht : IsInducing (fun z : TotalSpace (Euclidean (r + 1)) (fun p => E p × F p) =>
      ((⟨z.proj, z.snd.1⟩ : TotalSpace (Euclidean (m + 1)) E),
       (⟨z.proj, z.snd.2⟩ : TotalSpace (Euclidean (n + 1)) F))))
    {e : ℕ} (he : 0 < e) : powerSum D e = powerSum B e + powerSum C e := by
  subst r
  exact Characteristic.BundleAlgebra.powerSumAdd B C D ht e he

private theorem realizedDifferential_continuous
    {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Manifold n .euclidean X) (T : Manifold m .euclidean Y)
    (f : X → Y) (hf : IsSmoothMap S T f)
    (D : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hD : ∀ p, IsDifferential S T f p (D p)) :
    letI := (P202.MetricData.tangentRealization S).space.topology
    letI := (P202.MetricData.tangentRealization T).space.topology
    Continuous (fun z : TotalSpace (Euclidean n) (TangentSpace S) =>
      (⟨f z.proj, D z.proj z.snd⟩ : TotalSpace (Euclidean m) (TangentSpace T))) := by
  let A := P202.MetricData.tangentStructure S
  let B := P202.MetricData.tangentStructure T
  let R := P202.MetricData.tangentRealization S
  let Q := P202.MetricData.tangentRealization T
  letI := R.space.topology
  letI := Q.space.topology
  letI := A.topology
  letI := B.topology
  have hR : Continuous (fun z : TotalSpace (Euclidean n) (TangentSpace S) =>
      (⟨z.proj, z.snd⟩ : SmoothManifolds.TangentBundleData.TotalSpace S)) :=
    continuous_iff_continuousAt.mpr (fun z => (R.smooth_to_original z).1)
  have hQ : Continuous (fun z : SmoothManifolds.TangentBundleData.TotalSpace T =>
      (⟨z.1, z.2⟩ : TotalSpace (Euclidean m) (TangentSpace T))) :=
    continuous_iff_continuousAt.mpr (fun z => (Q.smooth_from_original z).1)
  have hd := SmoothManifolds.TangentBundle.map_smooth S T A B f hf D hD
  have hd' : Continuous (fun z : SmoothManifolds.TangentBundleData.TotalSpace S =>
      (⟨f z.1, D z.1 z.2⟩ : SmoothManifolds.TangentBundleData.TotalSpace T)) :=
    continuous_iff_continuousAt.mpr (fun z => (hd z).1)
  exact hQ.comp (hd'.comp hR)

set_option maxHeartbeats 1400000 in
private theorem projectiveProduct_powerSum_zero
    {a b : ℕ} (C : ProductCoordinates (a + 1) .euclidean (b + 1) .euclidean .euclidean)
    (P : Manifold ((a + 1) + (b + 1)) .euclidean (RP (a + 1) × RP (b + 1)))
    (hP : P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C (projectiveManifold (a + 1)).smoothStructure.val
        (projectiveManifold (b + 1)).smoothStructure.val))
    {e : ℕ} (hea : a + 1 < e) (heb : b + 1 < e) :
    letI := (P202.MetricData.tangentRealization P).space.topology
    powerSum (canonicalTangentMetricBundle (r := (a + 1) + b) P) e = 0 := by
  let S := projectiveManifold (a + 1)
  let T := projectiveManifold (b + 1)
  let RS := P202.MetricData.tangentRealization S
  let RT := P202.MetricData.tangentRealization T
  let R := P202.MetricData.tangentRealization P
  letI := RS.space.topology
  letI := RT.space.topology
  letI := R.space.topology
  let f : C(RP (a + 1) × RP (b + 1), RP (a + 1)) := ⟨Prod.fst, continuous_fst⟩
  let g : C(RP (a + 1) × RP (b + 1), RP (b + 1)) := ⟨Prod.snd, continuous_snd⟩
  obtain ⟨hf, hg, hex⟩ := SmoothManifolds.differential_product S T C P hP
  obtain ⟨L⟩ := exists_pullback RS.space.bundle P f hf
  obtain ⟨M⟩ := exists_pullback RT.space.bundle P g hg
  letI := L.space.topology
  letI := M.space.topology
  obtain ⟨V⟩ := exists_directSum L.space.bundle M.space.bundle
  letI := V.space.topology
  obtain ⟨gL⟩ := exists_smoothFiberMetric L.space.bundle
  obtain ⟨gM⟩ := exists_smoothFiberMetric M.space.bundle
  obtain ⟨gV⟩ := exists_smoothFiberMetric V.space.bundle
  let BL := (underlyingMetricBundle (m := a) L.space.bundle gL).val
  let BM := (underlyingMetricBundle (m := b) M.space.bundle gM).val
  let BV := (underlyingMetricBundle (m := (a + 1) + b) V.space.bundle gV).val
  let BP := canonicalTangentMetricBundle (r := (a + 1) + b) P
  have hsum := smoothDirectSum_isSumTopology L.space.bundle M.space.bundle V
  have hL := smoothPullback_powerSum f L (canonicalTangentMetricBundle S) BL e
  have hSL := projective_powerSum_zero (canonicalTangentMetricBundle S) hea
  rw [hSL, map_zero] at hL
  have hM := smoothPullback_powerSum g M (canonicalTangentMetricBundle T) BM e
  have hTM := projective_powerSum_zero (canonicalTangentMetricBundle T) heb
  rw [hTM, map_zero] at hM
  have hV := powerSum_add_of_inducing BL BM BV (by omega) hsum (by omega : 0 < e)
  rw [hL, hM, add_zero] at hV
  choose E hfst hsnd using hex
  have hleft := realizedDifferential_continuous P S f hf
    (fun p => (LinearMap.fst ℝ _ _).comp (E p).toLinearMap) hfst
  have hright := realizedDifferential_continuous P T g hg
    (fun p => (LinearMap.snd ℝ _ _).comp (E p).toLinearMap) hsnd
  have hcont : Continuous (fun z : TotalSpace (Euclidean (((a + 1) + b) + 1))
      (fun p => TangentSpace P p) =>
        (⟨z.proj, E z.proj z.snd⟩ : TotalSpace (Euclidean (((a + 1) + b) + 1))
          (fun p => TangentSpace S p.1 × TangentSpace T p.2))) := by
    apply hsum.continuous_iff.mpr
    apply Continuous.prodMk
    · apply (smoothPullback_isInducing f L).continuous_iff.mpr
      apply Continuous.prodMk
      · exact continuous_iff_continuousAt.mpr (fun z => (R.space.bundle.projection_smooth z).1)
      · exact hleft
    · apply (smoothPullback_isInducing g M).continuous_iff.mpr
      apply Continuous.prodMk
      · exact continuous_iff_continuousAt.mpr (fun z => (R.space.bundle.projection_smooth z).1)
      · exact hright
  exact (powerSum_eq_of_totalClass BP BV (totalClass_eq_of_fiber_equiv BP BV E hcont) e).trans hV

private theorem eq_of_add_eq_zero_modTwo {X : TopCat.{0}}
    {x y : Cohomology X} (h : x + y = 0) : x = y := by
  have hy : y + y = 0 := by
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul F₂]
    change (2 : F₂) • y = 0
    rw [show (2 : F₂) = 0 by decide, zero_smul]
  calc
    x = (x + y) + y := by rw [add_assoc, hy, add_zero]
    _ = y := by rw [h, zero_add]

private theorem pulledLine_powerSum
    {n d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    {E : X → Type} {I : Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    (B : SmoothVectorBundle P 1 I E) (f : C(Y, X)) (L : PullbackBundle B T f)
    (g : letI := L.space.topology; SmoothFiberMetric L.space.bundle)
    {x : H F₂ (TopCat.of X) 1}
    (hx : ∃ t, JointGeometry.ThomIso.Specs.Normalized (ofSmoothBundle B) t ∧
      eulerClass F₂ (ofSmoothBundle B) t = x)
    {e : ℕ} (he : 0 < e) :
    letI := L.space.topology
    powerSum (underlyingMetricBundle (m := 0) L.space.bundle g).val e =
      homogeneous e (cupPower (naturalRing.ring _) (hPullback F₂ (TopCat.ofHom f) 1 x) e) := by
  letI := L.space.topology
  let BQ := (underlyingMetricBundle (m := 0) L.space.bundle g).val
  obtain ⟨t, ht, hx⟩ := hx
  let GQ : BundleMap (ofSmoothBundle L.space.bundle) (ofSmoothBundle B) (TopCat.ofHom f) :=
    { fiber := fun p => LinearEquiv.refl ℝ (E (f p))
      continuous_total := continuous_iff_continuousAt.mpr fun z => (L.canonical_smooth z).1 }
  obtain ⟨htQ, hclass⟩ := ProjectiveTangent.modTwoEuler_pullback GQ t ht
  have h1 : whitneyValue BQ 1 = hPullback F₂ (TopCat.ofHom f) 1 x := by
    have h := JointGeometry.Flags.whitneyLine BQ _ htQ
    exact h.trans (hclass.trans (congrArg _ hx))
  change powerSum BQ e = _
  rw [line_powerSum BQ he, h1, homogeneous_cupPower]

private theorem directSum_of_shortExact
    {n l r k : ℕ} {Y : Type} [TopologicalSpace Y] {T : Manifold n .euclidean Y}
    {E F G : Y → Type} {I J K : Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [∀ p, AddCommGroup (G p)] [∀ p, Module ℝ (G p)]
    [TopologicalSpace (TotalSpace (Euclidean l) E)]
    [TopologicalSpace (TotalSpace (Euclidean r) F)]
    [TopologicalSpace (TotalSpace (Euclidean k) G)]
    (A : SmoothVectorBundle T l I E) (U : SmoothVectorBundle T r J F)
    (Q : SmoothVectorBundle T k K G) (i : SmoothBundleMorphism A U)
    (q : SmoothBundleMorphism U Q)
    (hi : ∀ p, Function.Injective (i.linearMap p))
    (hq : ∀ p, Function.Surjective (q.linearMap p))
    (he : ∀ p, LinearMap.range (i.linearMap p) = LinearMap.ker (q.linearMap p)) :
    ∃ V : DirectSumBundle A Q, letI := V.space.topology
      Nonempty (SmoothBundleIso V.space.bundle U) := by
  obtain ⟨_, _, hsplit⟩ := SmoothManifolds.MetricSplittings.shortExact_splitting A U Q i q hi hq he
  obtain ⟨V⟩ := exists_directSum A Q
  obtain ⟨e, _⟩ := hsplit V
  exact ⟨V, ⟨e⟩⟩

set_option maxHeartbeats 700000 in
private theorem normalLine_directSum
    {n : ℕ} {X : Type} [TopologicalSpace X] {P : Manifold n .euclidean X}
    {E : X → Type} {I : Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    (B : SmoothVectorBundle P 1 I E) (s : ∀ p, E p)
    (hs : IsSmoothMap P B.totalManifold (graph s)) (ht : IsTransverse B s)
    {T : Manifold (n - 1) .euclidean (zeros s)}
    (hi : IsSmoothEmbedding T P Subtype.val) (N : NormalBundle T P Subtype.val)
    (L : PullbackBundle B T Subtype.val) :
    letI := N.ambientRealization.space.topology
    letI := N.sourceRealization.space.topology
    letI := N.pullback.space.topology
    letI := L.space.topology
    ∃ V : @DirectSumBundle (n - 1) (n - 1) 1 .euclidean (zeros s) _ T
        (TangentIndex T) I (TangentSpace T) (fun p => E p.val)
        _ _ _ _ N.sourceRealization.space.topology L.space.topology
        N.sourceRealization.space.bundle L.space.bundle,
      Nonempty (@SmoothBundleIso (n - 1) ((n - 1) + 1) n .euclidean (zeros s) _ T
        (TangentIndex T × I) (TangentIndex P) (fun p => TangentSpace T p × E p.val)
        (fun p => TangentSpace P p.val) _ _ _ _ V.space.topology N.pullback.space.topology
        V.space.bundle N.pullback.space.bundle) := by
  letI := N.ambientRealization.space.topology
  letI := N.sourceRealization.space.topology
  letI := N.pullback.space.topology
  letI := L.space.topology
  let TB := P202.MetricData.tangentStructure B.totalManifold
  let A := N.sourceRealization.space.bundle
  let U := N.pullback.space.bundle
  let Q := L.space.bundle
  let i : SmoothBundleMorphism A U := ⟨N.differential, N.differential_smooth⟩
  let q : SmoothBundleMorphism U Q :=
    ⟨normalDerivative B TB s hs, normalDerivative_smooth B TB s hs N L⟩
  exact directSum_of_shortExact A U Q i q N.injective (normalDerivative_surjective B TB s hs ht)
    (fun p => (normalDerivative_kernel B TB s hs ht hi N p).symm)

set_option maxHeartbeats 1400000 in
private theorem hypersurface_powerSum
    {d : ℕ} {X : Type} [TopologicalSpace X] (P : Manifold (d + 1 + 1) .euclidean X)
    {E : X → Type} {I : Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    (B : SmoothVectorBundle P 1 I E) (s : ∀ p, E p)
    (T : Manifold (d + 1) .euclidean (zeros s))
    (hs : IsSmoothMap P B.totalManifold (graph s)) (ht : IsTransverse B s)
    (hi : IsSmoothEmbedding T P Subtype.val) (hN : NormalIdentification B s T)
    (x : H F₂ (TopCat.of X) 1)
    (hx : ∃ t, JointGeometry.ThomIso.Specs.Normalized (ofSmoothBundle B) t ∧
      eulerClass F₂ (ofSmoothBundle B) t = x)
    (hP : letI := (P202.MetricData.tangentRealization P).space.topology
      powerSum (canonicalTangentMetricBundle P) (d + 1) = 0) :
    tangentClass T (Nat.Partition.indiscrete (d + 1)) =
      homogeneous (d + 1)
        (cupPower (naturalRing.ring _) (hPullback F₂ (inclusion s) 1 x) (d + 1)) := by
  obtain ⟨N, L, _, _, _⟩ := hN
  change @NormalBundle (d + 1) (d + 1 + 1) .euclidean .euclidean
    (zeros s) X _ _ T P Subtype.val at N
  letI : TopologicalSpace (TotalSpace (Euclidean (d + 1 + 1)) (TangentSpace P)) :=
    N.ambientRealization.space.topology
  letI : TopologicalSpace (TotalSpace (Euclidean (d + 1)) (TangentSpace T)) :=
    N.sourceRealization.space.topology
  letI := N.pullback.space.topology
  letI := L.space.topology
  let A := N.sourceRealization.space.bundle
  let U := N.pullback.space.bundle
  let Q := L.space.bundle
  obtain ⟨V, ⟨G⟩⟩ := normalLine_directSum B s hs ht hi N L
  let W := @DirectSumBundle.space (d + 1) (d + 1) 1 .euclidean (zeros s) _ T
    (TangentIndex T) I (TangentSpace T) (fun p => E p.val)
    _ _ _ _ N.sourceRealization.space.topology L.space.topology _ _ V
  letI := W.topology
  letI : TopologicalSpace (TotalSpace (Euclidean ((d + 1 + 1 - 1) + 1))
      (fun p : zeros s => TangentSpace T p × E p.val)) := W.topology
  obtain ⟨gA⟩ := exists_smoothFiberMetric A
  obtain ⟨gU⟩ := exists_smoothFiberMetric U
  obtain ⟨gQ⟩ := exists_smoothFiberMetric Q
  obtain ⟨gV⟩ := exists_smoothFiberMetric W.bundle
  obtain ⟨gR⟩ := exists_smoothFiberMetric N.ambientRealization.space.bundle
  let BA := (underlyingMetricBundle (m := d) A gA).val
  let BU := (underlyingMetricBundle (m := d + 1) U gU).val
  let BQ := (underlyingMetricBundle (m := 0) Q gQ).val
  let BV := (underlyingMetricBundle (m := d + 1) W.bundle gV).val
  let BR := (underlyingMetricBundle (m := d + 1) N.ambientRealization.space.bundle gR).val
  let f : C(zeros s, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hR := (powerSum_eq_of_totalClass
    (tE := (P202.MetricData.tangentRealization P).space.topology)
    (canonicalTangentMetricBundle P) BR
    (tangentRealization_totalClass P N.ambientTangent N.ambientRealization BR)
    (d + 1)).symm.trans hP
  have hU := (smoothPullback_powerSum f N.pullback BR BU (d + 1)).trans
    ((congrArg (totalPullback (TopCat.ofHom f)) hR).trans (map_zero _))
  have hV := powerSum_eq_of_totalClass BV BU
    (totalClass_eq_of_fiber_equiv BV BU G.equiv
      (continuous_iff_continuousAt.mpr (fun z => (G.smooth z).1))) (d + 1)
  have hadd := powerSum_add_of_inducing BA BQ BV (by omega)
    (smoothDirectSum_isSumTopology A Q V) (Nat.succ_pos d)
  have hAQ := eq_of_add_eq_zero_modTwo (hadd.symm.trans (hV.trans hU))
  have hline := pulledLine_powerSum B f L gQ hx (Nat.succ_pos d)
  have htan := powerSum_eq_of_totalClass
    (tE := (P202.MetricData.tangentRealization T).space.topology)
    (canonicalTangentMetricBundle T) BA
    (tangentRealization_totalClass T N.sourceTangent N.sourceRealization BA) (d + 1)
  exact htan.trans (hAQ.trans hline)

set_option maxHeartbeats 600000 in
theorem hypersurfaceNumber : Specs.hypersurfaceNumber_type := by
  intro a b ha h
  obtain ⟨a₀, ha₀⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b', b = (b' + 1) + 1 := ⟨b - 2, by omega⟩
  subst a
  subst b
  obtain ⟨A⟩ := ProjectiveTangent.tautological (a₀ + 1)
  obtain ⟨B⟩ := ProjectiveTangent.tautological (b₀ + 1 + 1)
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  obtain ⟨C, P, hP, L, M, N, s, hchart, hsection, hzero, hs, htrans,
    T, hT, hi, hnormal, D, hD, hpush⟩ :=
    ProjectiveTangent.orthogonalHypersurface (a₀ + 1) (b₀ + 1 + 1) ha h A B
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (ofSmoothBundle N.space.bundle)
  have heuler := ProjectiveTangent.tensorEuler_comparison ha h A B P L M N t ht
  let e := (a₀ + 1) + (b₀ + 1 + 1) - 1
  have hea : a₀ + 1 < e := by dsimp [e]; omega
  have heb : b₀ + 1 + 1 < e := by dsimp [e]; omega
  have htangent := hypersurface_powerSum P N.space.bundle s T hs htrans hi hnormal (pulledClass A B)
    ⟨t, ht, heuler⟩ (projectiveProduct_powerSum_zero C P hchart hea heb)
  have heval := projectiveHypersurfaceCupEvaluation_of_pushforward A B P hP s T hT D hD
    (by omega) hpush
  rw [← hzero]
  refine ⟨T, hT, ?_⟩
  let evaluate := (kronecker F₂ (TopCat.of (zeros s)) (e : ℤ)).flip (closedClassValue T hT)
  let c := cupPower (naturalRing.ring _) (hPullback F₂ (inclusion s) 1 (pulledClass A B)) e
  have hc : (homogeneous e c : Cohomology (TopCat.of (zeros s))) e = c :=
    DirectSum.of_eq_same _ _
  exact (congrArg (fun u : Cohomology (TopCat.of (zeros s)) => evaluate (u e)) htangent).trans
    ((congrArg evaluate hc).trans heval)

theorem existsGenerator : Specs.existsGenerator_type :=
  existsGenerator_of_numbers projectiveNumber hypersurfaceNumber

end HypersurfaceTangent

end ProjectiveProduct

end JointGeometry.Generators
