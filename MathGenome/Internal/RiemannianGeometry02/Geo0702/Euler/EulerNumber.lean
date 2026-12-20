import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerNumber
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.FiniteBetti
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalExpansion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerClassComparison
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geo0702.Euler.EulerNumber

open scoped BigOperators TensorProduct
open Set SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.OrientationData SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.BundleOperationsData SmoothManifolds.DeRhamData SmoothManifolds.LocalIntegrationData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open P202Specs.AlexanderWhitney (Diagonal firstProjection secondProjection)
open P202Specs.CupProduct (hPullback)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Euler.EulerNumber
open Specs.Geo0702.Euler.DiagonalExpansion
open Specs.Geo0702.Euler.DiagonalPairing
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.EulerClassComparison
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.DeRhamBridge
open Specs.Geo0702.Euler.ProductClasses
open Geo0702.ThomData.Spec (ofSmoothBundle bundlePair IsTangentThomClass HasFiberValues)
open Geo0702.Cohomology.Spec (Absolute)
open CategoryTheory
open P202Specs.SmoothSingularComparison (underlyingMap)
open private comparisonSum_lof_tmul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductClasses

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d .euclidean M}

private theorem support_compact (hS : IsClosedManifold S) {k : ℕ} (ω : Field S k) :
    IsCompact (sectionSupport ω) :=
  hS.1.of_isClosed_subset isClosed_closure (subset_univ _)

private def compactForm (ω : smoothFormValue S d)
    (hc : IsCompact (sectionSupport ω.val)) : CompactTopForm S :=
  ⟨ω.val, (Geo06.OrientedIntegration.continuous_top_form_iff (cotangentValue S) ω.val).mpr
    (SmoothManifolds.ExteriorDerivativeResults.regular_continuous (cotangentValue S) d ⊤ _
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular (cotangentValue S) d (formBundleValue S d) _ ⊤
        ((calculus S).mem_forms _ _ |>.mp ω.property))), hc⟩

private theorem integral_exact {k : ℕ} {S : SmoothManifold (k+1) .euclidean M}
    (hS : IsClosedManifold S) (o : Orientation S) (β : smoothFormValue S k) :
    integrateValue o (exteriorDerivativeValue S k β)
      (support_compact hS _) = 0 := by
  have hβ : IsRegularField (cotangentValue S) 1 k β.val :=
    SmoothManifolds.ExteriorDerivativeResults.smooth_regular _ _ _ _ _
      (((calculus S).mem_forms _ _).mp β.property)
  obtain ⟨D, _, q, _, _, _, α, γ, hα, _, hStokes⟩ :=
    Geo06.OrdinaryStokes.stokes S (cotangentValue S) o β.val hβ (support_compact hS _)
  have he : compactForm (exteriorDerivativeValue S k β) (support_compact hS _) = α := by
    apply SmoothManifolds.ClassicalResults.compactTopForm_ext
    change (calculus S).D k β.val = α.field
    rw [(canonicalCalculusValue S).property]
    exact hα.symm
  change Specs.Geo06.OrientedIntegration.integralValue o (compactForm _ _) = 0
  rw [he, hStokes]
  exact Geo06.OrdinaryStokes.empty_boundary_integral S D q hS.2 γ

private def closedIntegral (hS : IsClosedManifold S) (o : Orientation S) :
    ClosedForm S d →ₗ[ℝ] ℝ where
  toFun α := integrateValue o α.val (support_compact hS _)
  map_add' α β :=
    (Geo06.OrientedIntegration.integral_spec o).1
      (compactForm α.val (support_compact hS _)) (compactForm β.val (support_compact hS _))
      (compactForm (α+β).val (support_compact hS _)) rfl
  map_smul' r α :=
    (Geo06.OrientedIntegration.integral_spec o).2.1
      r (compactForm α.val (support_compact hS _))
        (compactForm (r • α).val (support_compact hS _)) rfl

private def integrateClass (hS : IsClosedManifold S) (o : Orientation S) :
    H S d →ₗ[ℝ] ℝ :=
  ((calculus S).boundaries d).liftQ (closedIntegral hS o) (by
    intro α hα
    have hex : α.val ∈ (calculus S).exact d := hα
    change integrateValue o α.val (support_compact hS _) = 0
    cases d with
    | zero =>
      have hz : α.val = 0 := (Submodule.mem_bot ℝ).1 hex
      have hα₀ : α = 0 := Subtype.ext hz
      change closedIntegral hS o α = 0
      rw [hα₀, map_zero]
    | succ k =>
      obtain ⟨β, hβ⟩ := hex
      change exteriorDerivativeValue S k β = α.val at hβ
      simpa only [hβ] using integral_exact hS o β)

private theorem integrateClass_apply (hS : IsClosedManifold S) (o : Orientation S)
    (α : ClosedForm S d) (hα : IsCompact (sectionSupport α.val.val)) :
    integrateClass hS o (deRhamClassValue S d α) = integrateValue o α.val hα := rfl

variable {P : SmoothManifold (d+d) .euclidean (M × M)}

private theorem diagonal_exterior_homogeneous
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) (p q : ℕ) (x : H S p) (y : H S q) :
    deRhamPullbackValue (S := S) (T := P) _ hΔ (Int.ofNat (p+q))
      (deRhamExteriorMap S P (p+q)
        (DirectSum.lof ℝ (Diagonal (p+q)) _ ⟨(p,q),rfl⟩ (x ⊗ₜ[ℝ] y))) =
      classMul p q x y := by
  let X := TopCat.of M
  let Δ := underlyingMap S P (fun x : M => (x,x)) hΔ
  let f := firstProjection X X
  let g := secondProjection X X
  have hf : Δ ≫ f = 𝟙 X := by ext z; rfl
  have hg : Δ ≫ g = 𝟙 X := by ext z; rfl
  let i : Diagonal (p+q) := ⟨(p,q),rfl⟩
  let z : deRhamTensorSum S (p+q) := DirectSum.lof ℝ _ _ i (x ⊗ₜ[ℝ] y)
  have he : comparisonValue P (p+q) (deRhamExteriorMap S P (p+q) z) =
      externalCup p q (comparisonValue S p x) (comparisonValue S q y) :=
    ((comparisonValue P (p+q)).apply_symm_apply
      (singularExteriorMap X X (p+q) (comparisonSum S (p+q) z))).trans
    ((congrArg (singularExteriorMap X X (p+q)) (comparisonSum_lof_tmul S p q x y)).trans
      (Geo0702.ProductClasses.exteriorMap_lof X X (p+q) i
        (comparisonValue S p x) (comparisonValue S q y)))
  have hn := P202.CupProduct.represented_product_natural ℝ
    (fun Y => cup Y) (fun Y => (singularRing Y).represents) Δ p q
    (hPullback ℝ f p (comparisonValue S p x)) (hPullback ℝ g q (comparisonValue S q y))
  apply (comparisonValue S (p+q)).injective
  exact (Geo0702.Euler.DeRhamBridge.naturality _ hΔ (p+q)
    (deRhamExteriorMap S P (p+q) z)).trans
      ((congrArg (hPullback ℝ Δ (p+q)) he).trans
        (hn.trans ((congrArg₂
          (fun (a : Absolute ℝ X (Int.ofNat p)) (b : Absolute ℝ X (Int.ofNat q)) => cup X p q a b)
          (P202.DeRhamRing.ordinaryPullback_retract Δ f hf p (comparisonValue S p x))
          (P202.DeRhamRing.ordinaryPullback_retract Δ g hg q (comparisonValue S q y))).trans
          (Geo0702.Euler.DeRhamBridge.wedgeCup S p q x y).symm)))

private theorem diagonal_exterior
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) {k : ℕ} (i : Diagonal k)
    (x : H S (leftDegree i)) (y : H S (rightDegree i)) :
    deRhamPullbackValue (S := S) (T := P) _ hΔ (Int.ofNat k)
      (deRhamExteriorMap S P k (DirectSum.lof ℝ _ _ i (x ⊗ₜ[ℝ] y))) =
      classRegrade (S := S) (degree_sum i)
        (classMul (leftDegree i) (rightDegree i) x y) := by
  rcases i with ⟨⟨p,q⟩, h⟩
  change p+q = k at h
  subst k
  exact diagonal_exterior_homogeneous hΔ p q x y

private theorem regrade_smul {k l : ℕ} (h : k = l) (r : ℝ) (x : H S k) :
    classRegrade h (r • x) = r • classRegrade h x := by
  subst l
  rfl

private theorem classRegrade_cast {k l : ℕ} (h : k = l) (x : H S k) :
    cast (congrArg (deRhamValue S) (congrArg Int.ofNat h)) x = classRegrade h x := by
  subst l
  rfl

private theorem classRegrade_trans {k l j : ℕ} (h : k = l) (h' : l = j) (x : H S k) :
    classRegrade h' (classRegrade h x) = classRegrade (h.trans h') x := by
  subst l
  rfl

private theorem class_comm (i : Diagonal d) (x : H S (leftDegree i)) (y : H S (rightDegree i)) :
    classRegrade (degree_sum i) (classMul _ _ x y) =
      (-1 : ℝ) ^ (rightDegree i * leftDegree i) •
        classRegrade ((Nat.add_comm _ _).trans (degree_sum i)) (classMul _ _ y x) := by
  rcases i with ⟨⟨p,q⟩, h⟩
  change p+q = d at h
  have hcomm := (deRhamAlgebraValue S).property.comm (Int.ofNat p) (Int.ofNat q) x y
  change classMul p q x y = (-1 : ℝ) ^ (Int.ofNat p * Int.ofNat q) •
    cast (congrArg (deRhamValue S) (congrArg Int.ofNat (Nat.add_comm q p)))
      (classMul q p y x) at hcomm
  have hz : (Int.ofNat p * Int.ofNat q) = Int.ofNat (q*p) := by simp [Nat.mul_comm]
  have hpow : (-1 : ℝ) ^ (Int.ofNat (q*p)) = (-1 : ℝ) ^ (q*p) := zpow_natCast _ _
  rw [hz, hpow, classRegrade_cast (Nat.add_comm q p)] at hcomm
  change classRegrade h (classMul p q x y) =
    (-1 : ℝ) ^ (q*p) • classRegrade ((Nat.add_comm q p).trans h) (classMul q p y x)
  rw [hcomm, regrade_smul, classRegrade_trans]

private theorem pairing_integral (hS : IsClosedManifold S) (o : Orientation S)
    {p q : ℕ} {h : p+q = d} {x : H S p} {y : H S q} {c : ℝ}
    (hp : IsPairingValue o h x y c) :
    integrateClass hS o (classRegrade h (classMul p q x y)) = c := by
  obtain ⟨ω, hω⟩ := ((calculus S).boundaries d).mkQ_surjective (classRegrade h (classMul p q x y))
  change deRhamClassValue S d ω = _ at hω
  rw [← hω, integrateClass_apply hS o ω (support_compact hS _)]
  exact hp ω (support_compact hS _) hω

private theorem pow_complement (m : ℕ) (i : Diagonal (2*m)) :
    (-1 : ℝ) ^ (rightDegree i * leftDegree i) = (-1 : ℝ) ^ rightDegree i := by
  have hs := degree_sum i
  have hmod : (rightDegree i * leftDegree i) % 2 = rightDegree i % 2 := by
    rw [Nat.mul_mod]
    have ha : leftDegree i % 2 = rightDegree i % 2 := by omega
    rw [ha]
    have hb : rightDegree i % 2 = 0 ∨ rightDegree i % 2 = 1 := by omega
    rcases hb with hh | hh <;> simp [hh]
  simp only [neg_one_pow_eq_ite, Nat.even_iff, hmod]

private def rightDegreeEquiv (d : ℕ) : Diagonal d ≃ Fin (d+1) where
  toFun i := ⟨rightDegree i, by have hh := degree_sum i; omega⟩
  invFun j := ⟨(d - j.val, j.val), by omega⟩
  left_inv i := by
    apply Subtype.ext
    exact Prod.ext (by have hh := degree_sum i; dsimp [leftDegree, rightDegree] at *; omega) rfl
  right_inv j := rfl

private theorem above_dimension_finrank (S : SmoothManifold d .euclidean M) (k : ℕ) (hk : d < k) :
    Module.finrank ℝ (Absolute ℝ (TopCat.of M) (Int.ofNat k)) = 0 := by
  have hz (ω : ClosedForm S k) : ω = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact SmoothManifolds.ExteriorAlgebraResults.fields_above_dimension
      (cotangentValue S) k hk ω.val.val p
  letI : Subsingleton (H S k) := ⟨fun x y => by
    obtain ⟨ω, rfl⟩ := ((calculus S).boundaries k).mkQ_surjective x
    obtain ⟨η, rfl⟩ := ((calculus S).boundaries k).mkQ_surjective y
    exact congrArg ((calculus S).boundaries k).mkQ ((hz ω).trans (hz η).symm)⟩
  exact (comparisonValue S k).finrank_eq.symm.trans Module.finrank_zero_of_subsingleton

private theorem expansion_integral {m : ℕ} {S : SmoothManifold (2*m) .euclidean M}
    {P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M)}
    (hS : IsClosedManifold S) (o : Orientation S)
    (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
    {r : ℕ → ℕ} (a : ∀ k, Module.Basis (Fin (r k)) ℝ (H S k))
    (b : Coefficients S r)
    (hb : ∀ (i : Diagonal (2*m)) (j l : Fin (r (rightDegree i))),
      IsPairingValue o ((Nat.add_comm _ _).trans (degree_sum i))
        (a (rightDegree i) j) (b i l) (if j = l then 1 else 0)) :
    integrateClass hS o (deRhamPullbackValue _ hΔ (Int.ofNat (2*m)) (expansion a b)) =
      ∑ j : Fin (2*m+1), (-1 : ℝ)^j.val * (r j.val : ℝ) := by
  classical
  unfold expansion
  simp only [map_sum]
  calc
    _ = ∑ i : Diagonal (2*m), (-1 : ℝ) ^ rightDegree i * (r (rightDegree i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _j : Fin (r (rightDegree i)), (-1 : ℝ) ^ rightDegree i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [diagonal_exterior hΔ, class_comm, map_smul,
            pairing_integral hS o (hb i j j), if_pos rfl, smul_eq_mul, mul_one, pow_complement]
        _ = _ := by simp [mul_comm]
    _ = _ := Fintype.sum_equiv (rightDegreeEquiv (2*m)) _ _ (fun _ => rfl)

private theorem eulerCharacteristic_sum
    {hQ : P202Specs.EulerPoincare.HomologyFiniteType ℚ M}
    (hχ : (∑ᶠ k : ℕ, (-1 : ℤ)^k *
      (Module.finrank ℝ (Absolute ℝ (TopCat.of M) (Int.ofNat k)) : ℤ)) =
        P202Specs.EulerPoincare.topologicalEuler M hQ) :
    (∑ j : Fin (d+1), (-1 : ℝ)^j.val *
      (Module.finrank ℝ (H S j.val) : ℝ)) = (P202Specs.EulerPoincare.topologicalEuler M hQ : ℝ) := by
  have hsupport : Function.support (fun k : ℕ => (-1 : ℤ)^k *
      (Module.finrank ℝ (Absolute ℝ (TopCat.of M) (Int.ofNat k)) : ℤ)) ⊆
        ↑(Finset.range (d+1)) := by
    intro k hk
    by_contra hn
    have hk' : d < k := by
      have hn' : ¬ k < d+1 := fun h => hn (Finset.mem_range.mpr h)
      omega
    apply hk
    change (-1 : ℤ)^k * (Module.finrank ℝ (Absolute ℝ (TopCat.of M) (Int.ofNat k)) : ℤ) = 0
    rw [above_dimension_finrank S k hk', Nat.cast_zero, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupport, ← Fin.sum_univ_eq_sum_range] at hχ
  rw [← hχ, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  exact congrArg (fun n : ℕ => (-1 : ℝ)^j.val * (n : ℝ)) (comparisonValue S j.val).finrank_eq

private theorem tangentEulerClass {m : ℕ} {S : SmoothManifold (2*m) .euclidean M}
    (comparison : eulerClassComparisonType.{u,u}) (hm : 0 < m)
    (g : RiemannianMetric S) (o : Orientation S)
    (bO : Geo0702.FrameData.BundleOrientation (tangentBundle S))
    (hC : Geo0702.BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form)
    (hO : MatchesOrientation o bO) (e : ClosedForm S (2*m))
    (he : Specs.Geo0702.Euler.PfaffianAlgebra.IsEulerForm hm g bO
      (leviCivitaConnectionValue g) hC e.val) :
    let A := ofSmoothBundle (tangentBundle S)
    (∃! t : Geo0702.Cohomology.Spec.Relative ℤ (bundlePair A) (Int.ofNat (2*m)),
       IsTangentThomClass ℤ S (by omega) o t) ∧
    ∀ (t : Geo0702.Cohomology.Spec.Relative ℤ (bundlePair A) (Int.ofNat (2*m))),
      IsTangentThomClass ℤ S (by omega) o t →
      ∀ F : Geo0702.Cohomology.Spec.CoefficientMaps.{0,u} (Int.castAddHom ℝ),
        comparisonValue S (2*m) (deRhamClassValue S (2*m) e) =
          Geo0702.Cohomology.Spec.absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M)
            (Int.ofNat (2*m)) (Geo0702.ThomData.Spec.eulerClass ℤ A t) := by
  obtain ⟨hThom, _, hcompare⟩ :=
    @comparison (2*m) m M _ S (TangentIndex S) (SmoothManifolds.TangentData.TangentSpace S)
      _ _ (tangentTopology S) (tangentBundle S) hm g bO (leviCivitaConnectionValue g) hC
  have hnorm (t : Geo0702.Cohomology.Spec.Relative ℤ
      (bundlePair (ofSmoothBundle (tangentBundle S))) (Int.ofNat (2*m))) :
      IsTangentThomClass ℤ S (by omega) o t ↔
        HasFiberValues ℤ (ofSmoothBundle (tangentBundle S))
          (fun p b => b.orientation = bO.fiber p) t := by
    constructor
    · intro ht p b hb
      exact ht p b ((hO p b).mp hb)
    · intro ht p b hb
      exact ht p b ((hO p b).mpr hb)
  obtain ⟨t, ht, hu⟩ := hThom
  refine ⟨⟨t, (hnorm t).mpr ht, fun s hs => hu s ((hnorm s).mp hs)⟩, ?_⟩
  intro t ht F
  exact hcompare t ((hnorm t).mp ht) F e he

set_option maxHeartbeats 1500000 in
theorem eulerNumber_conditional
    (diagonal : diagonalExpansionType.{u})
    (comparison : eulerClassComparisonType.{u,u}) :
    eulerNumberType.{u} := by
  classical
  intro m M topM S hm g o hS
  letI : CompactSpace M := ⟨hS.1⟩
  have hBetti := @Geo0702.FiniteBetti.finiteBetti (2*m) M topM inferInstance S g
  let hQ := Classical.choose hBetti
  have hdata := Classical.choose_spec hBetti
  have hfinite := hdata.1
  have hχ := hdata.2.2.2
  have hdiag := @diagonal m M topM S hm g o hS
  rcases hdiag with ⟨P₀, P, hP, hId, hΔ, I, ε, h, U₀, U, e, hε, hsource, hdom, hend,
    hP₀, hstructure, hsupp, hU₀, hpair, ⟨bO, hC, hO, he⟩, hΔe, hexp⟩
  have hc := tangentEulerClass (S := S) comparison hm g o bO hC hO e he
  have hThom' := hc.1
  have hcompare := hc.2
  let r := fun k => Module.finrank ℝ (H S k)
  let a (k : ℕ) : Module.Basis (Fin (r k)) ℝ (H S k) :=
    letI : FiniteDimensional ℝ (Absolute ℝ (TopCat.of M) (Int.ofNat k)) :=
      (hfinite (Int.ofNat k)).2.2.2
    letI : FiniteDimensional ℝ (H S k) := (comparisonValue S k).symm.finiteDimensional
    Module.finBasis ℝ (H S k)
  have hbases := hexp r a
  rcases hbases with ⟨b, hb, _, _, hdual⟩
  have heuler : integrateClass hS o (deRhamClassValue S (2*m) e) =
      (P202Specs.EulerPoincare.topologicalEuler M hQ : ℝ) := by
    let L := deRhamPullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ (Int.ofNat (2*m))
    calc
      _ = integrateClass hS o (L (expansion (P := P) a b)) :=
        congrArg (integrateClass hS o) (hΔe.symm.trans (congrArg L hb.symm))
      _ = _ := (expansion_integral hS o hΔ a b hdual).trans (eulerCharacteristic_sum (S := S) hχ)
  let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue P) _ hΔ
  have hcl : deRhamClassValue S (2*m) (F.closed (2*m) U) =
      deRhamClassValue S (2*m) e :=
    (Geo06.DeRhamComplex.pullback_class F (2*m) U).symm.trans hΔe
  have hsquare := hpair.2.1 U
  rcases hsquare with ⟨hUU, hΔU, hself⟩
  have hdiagonalIntegral := (integrateClass_apply hS o (F.closed (2*m) U) hΔU).symm.trans
    ((congrArg (integrateClass hS o) hcl).trans heuler)
  refine ⟨hThom', ?_⟩
  refine ⟨hQ, P₀, P, hP, hId, hΔ, I, ε, h, U₀, U,
    hε, hsource, hdom, hend, hP₀, hstructure, hsupp, hU₀, hpair,
    ⟨hUU, hself.trans hdiagonalIntegral⟩, ?_⟩
  intro t ht Fcoeff
  have hecompare := hcompare t ht Fcoeff
  refine ⟨(congrArg (comparisonValue S (2*m)) hΔe).trans hecompare, ?_⟩
  intro ω hω hωclass
  have hωe := (comparisonValue S (2*m)).injective (hωclass.trans hecompare.symm)
  exact (integrateClass_apply hS o ω hω).symm.trans
    ((congrArg (integrateClass hS o) hωe).trans heuler)

end Geo0702.Euler.EulerNumber

universe v8_closure_c4c15f427f5f2338_u0
theorem _root_.«Geo0702».«Euler».«EulerNumber».«eulerNumber» : _root_.«Specs».«Geo0702».«Euler».«EulerNumber».«eulerNumberType».{v8_closure_c4c15f427f5f2338_u0} :=
  @_root_.«Geo0702».«Euler».«EulerNumber».«eulerNumber_conditional».{v8_closure_c4c15f427f5f2338_u0} (@_root_.«Geo0702».«Euler».«DiagonalExpansion».«diagonalExpansion».{v8_closure_c4c15f427f5f2338_u0}) (@_root_.«Geo0702».«Euler».«EulerClassComparison».«eulerClassComparison».{v8_closure_c4c15f427f5f2338_u0, v8_closure_c4c15f427f5f2338_u0})
