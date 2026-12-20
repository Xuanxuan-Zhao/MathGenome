import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0610MarkedCongruence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610CoordinateRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricRigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Geo0702.Immersion.C0610MarkedCongruence

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
  SmoothManifolds.ModelData SmoothManifolds.MetricSplittingData SmoothManifolds.SectionExtensionData
  SmoothManifolds.MapData SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open P202.MetricData P202.ConnectionData P202.GaussWeingartenData P202.LeviCivitaData
  P202.KillingHopfData P202.SpaceFormData
open P202.Geometry P202.Geometry.KillingHopf.Transport
open P202.Geometry.KillingHopf.CurvatureTransport
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData
  (SumBundle sumPairingValue connectionFormulaValue thetaValue)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle adaptedFormulaValue)
open Specs.Geo0702.Immersion.C0610CoordinateRealization
open Specs.Geo0702.Core.Models
open scoped Topology

open private extendRadially preserves_future_sheet hyperbolic_diffeomorph
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricRigidity
open private pullback_coordinate_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610CoordinateRealization
open private inverseIsometry isometryOfDevelopment from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry

universe u v w z

section Scalar

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {H α : Type} [AddCommGroup H] [Module ℝ H] [Fintype α] [DecidableEq α]

private theorem combine_coordinates (L : H ≃ₗ[ℝ] (α → ℝ)) (ℓ : H →ₗ[ℝ] ℝ)
    (s : α → GlobalSmooth S) (f : M → H) (hf : ∀ i p, (s i).val p = L (f p) i)
    (f' : Field S → M → H) (hd : ∀ i X p, (act S X (s i)).val p = L (f' X p) i) :
    ∃ z : GlobalSmooth S, (∀ p, z.val p = ℓ (f p)) ∧
      ∀ X p, (act S X z).val p = ℓ (f' X p) := by
  let l := ℓ.comp L.symm.toLinearMap
  let z := ∑ i, l (Pi.single i 1) • s i
  have he (v : H) : ∑ i, l (Pi.single i 1) * L v i = ℓ v := by
    have hh := congrArg l ((Pi.basisFun ℝ α).sum_equivFun (L v))
    simpa only [map_sum, map_smul, Pi.basisFun_equivFun, Pi.basisFun_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply, l, mul_comm] using hh
  refine ⟨z, fun p => ?_, fun X p => ?_⟩
  · simpa only [z, l, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, hf] using he (f p)
  · simpa only [z, l, map_sum, Derivation.map_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, hd] using he (f' X p)

private theorem coordinates_constant [PreconnectedSpace M] (f : GlobalSmooth S)
    (hzero : ∀ (X : Field S) p, (act S X f).val p = 0) (p q : M) :
    f.val p = f.val q := by
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property
  have hd (x : M) : SmoothManifolds.CovectorData.dFunction S f.val hf x = 0 := by
    ext v
    obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) x v
    change v.val (SmoothManifolds.globalToGerm S x f) = 0
    rw [← hX, ← ConnectionForms.act_apply]
    exact hzero X x
  have hl := SmoothManifolds.LocalPrimitiveHomotopy.locallyConstantOn_of_dFunction_zero
    S f.val hf Set.univ isOpen_univ (fun x _ => hd x)
  letI : PreconnectedSpace (Set.univ : Set M) := Subtype.preconnectedSpace isPreconnected_univ
  exact hl.apply_eq_of_preconnectedSpace ⟨p, Set.mem_univ p⟩ ⟨q, Set.mem_univ q⟩

end Scalar

section Change

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)] {B : SmoothVectorBundle S r ι F}
  {H : Type} [AddCommGroup H] [Module ℝ H]

/-- The section with a prescribed constant coordinate vector is smooth.
In a bundle chart this is smooth inversion of the coordinate matrix. -/
private theorem smooth_constant_coordinates
    (L : H ≃ₗ[ℝ] Euclidean r) (e : ∀ p, F p ≃ₗ[ℝ] H)
    (he : ∀ (t : Section B) (ℓ : H →ₗ[ℝ] ℝ),
      ∃ b : GlobalSmooth S, ∀ p, b.val p = ℓ (e p (t.val p)))
    (x : H) : SmoothSection B (fun p => (e p).symm x) := by
  classical
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
  obtain ⟨t, ht⟩ := ConnectionForms.local_frame_representative B b ⟨p, hi⟩
  let f : M → Euclidean r →L[ℝ] Euclidean r := fun y =>
    SmoothManifolds.QuotientBundles.columnOperator (fun j => L (e y ((t j).val y)))
  have hf : VectorSmoothAt S.smoothStructure.val f p := by
    apply SmoothManifolds.BundleOperations.columnOperator_smooth
    intro j
    apply VectorSmoothAt.pi
    intro l
    obtain ⟨a, ha⟩ := he (t j) ((LinearMap.proj l).comp L.toLinearMap)
    rw [show (fun y => L (e y ((t j).val y)) l) = a.val from (funext ha).symm]
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp a.property p)
  have ho : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  let E (y : M) (hy : y ∈ B.baseSet i) :=
    ((B.fiberCoordinates i y hy).symm.trans (e y)).trans L
  have hE : ∀ᶠ y in 𝓝 p, ∃ hy : y ∈ B.baseSet i, f y =
      (E y hy).toContinuousLinearEquiv.toContinuousLinearMap := by
    filter_upwards [ho.mem_nhds hi, Filter.eventually_all.mpr ht] with y hy hty
    refine ⟨hy, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    have hcol (j : Fin r) : ((t j).val y) =
        (B.fiberCoordinates i y hy).symm (Pi.single j 1) := by
      rw [hty j, SmoothManifolds.SectionExtension.totalSection_of_mem _ y hy, ← b.basis_eq]
      change ((Pi.basisFun ℝ (Fin r)).map (B.fiberCoordinates i y hy).symm) j = _
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
    have hsum : ∑ j : Fin r, z j • Pi.single j 1 = z := by
      simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.basisFun_apply] using
        (Pi.basisFun ℝ (Fin r)).sum_equivFun z
    change f y z = E y hy z
    calc
      f y z = ∑ j, z j • L (e y ((t j).val y)) :=
        SmoothManifolds.QuotientBundles.columnOperator_apply _ _
      _ = ∑ j, E y hy (z j • Pi.single j 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hcol j, map_smul]
        rfl
      _ = E y hy z := by rw [← map_sum, hsum]
  obtain ⟨hp, hfp⟩ := hE.self_of_nhds
  have hInv : (f p).IsInvertible := by
    rw [hfp]
    exact ContinuousLinearMap.isInvertible_equiv
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates B i hi
  have hs := (hf.inverse hInv).clm_apply (VectorSmoothAt.const S.smoothStructure.val (L x) p)
  apply hs.congr
  filter_upwards [hE] with y hy
  obtain ⟨hy, hfy⟩ := hy
  rw [hfy, ContinuousLinearMap.inverse_equiv]
  change (E y hy).symm (L x) = ((B.trivialization i) ⟨y, (e y).symm x⟩).2
  simp [E, SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply]

private theorem constant_transition [PreconnectedSpace M]
    (D : Connection B) (L : H ≃ₗ[ℝ] Euclidean r)
    (e₁ e₂ : ∀ p, F p ≃ₗ[ℝ] H) (q : H → H → ℝ)
    (hmetric : ∀ p x y, q (e₁ p x) (e₁ p y) = q (e₂ p x) (e₂ p y))
    (h₁ : ∀ (t : Section B) (ℓ : H →ₗ[ℝ] ℝ),
      ∃ b : GlobalSmooth S, (∀ p, b.val p = ℓ (e₁ p (t.val p))) ∧
        ∀ X p, (act S X b).val p = ℓ (e₁ p ((D.cov X t).val p)))
    (h₂ : ∀ (t : Section B) (ℓ : H →ₗ[ℝ] ℝ),
      ∃ b : GlobalSmooth S, (∀ p, b.val p = ℓ (e₂ p (t.val p))) ∧
        ∀ X p, (act S X b).val p = ℓ (e₂ p ((D.cov X t).val p))) :
    ∃ A : H ≃ₗ[ℝ] H, (∀ x y, q (A x) (A y) = q x y) ∧
      (IsEmpty M → A = LinearEquiv.refl ℝ H) ∧ ∀ p z, A (e₁ p z) = e₂ p z := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hm =>
    exact ⟨LinearEquiv.refl ℝ H, fun _ _ => rfl, fun _ => rfl, fun p _ => (hm.false p).elim⟩
  | inr hm =>
    let p₀ := Classical.choice hm
    let A := (e₁ p₀).symm.trans (e₂ p₀)
    refine ⟨A, ?_, fun h => (h.false p₀).elim, ?_⟩
    · intro x y
      change q (e₂ p₀ ((e₁ p₀).symm x)) (e₂ p₀ ((e₁ p₀).symm y)) = q x y
      rw [← hmetric p₀, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · intro p z
      let x := e₁ p z
      let t : Section B := ⟨fun y => (e₁ y).symm x,
        smooth_constant_coordinates L e₁ (fun s ℓ => (h₁ s ℓ).imp fun _ h => h.1) x⟩
      have hcov (X : Field S) (y : M) : (D.cov X t).val y = 0 := by
        apply (e₁ y).injective
        apply L.injective
        funext j
        obtain ⟨b, hb, hd⟩ := h₁ t ((LinearMap.proj j).comp L.toLinearMap)
        have hconst : b = algebraMap ℝ (GlobalSmooth S) (L x j) := by
          apply Subtype.ext
          funext a
          simpa [t, LinearMap.comp_apply, LinearEquiv.apply_symm_apply] using hb a
        have hz : (act S X b).val y = 0 := by
          rw [hconst, Derivation.map_algebraMap]
          rfl
        simpa [LinearMap.comp_apply, map_zero] using (hd X y).symm.trans hz
      apply L.injective
      funext j
      obtain ⟨b, hb, hd⟩ := h₂ t ((LinearMap.proj j).comp L.toLinearMap)
      have hdiff : ∀ y ∈ (Set.univ : Set M),
          SmoothManifolds.CovectorData.dFunction S b.val
            ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp b.property) y = 0 := by
        intro y _
        ext u
        obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) y u
        change u.val (SmoothManifolds.globalToGerm S y b) = 0
        rw [← hX]
        change (act S X b).val y = 0
        rw [hd, hcov, map_zero, map_zero]
      have hloc := SmoothManifolds.LocalPrimitiveHomotopy.locallyConstantOn_of_dFunction_zero
        S b.val ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp b.property)
        Set.univ isOpen_univ hdiff
      letI : PreconnectedSpace (Set.univ : Set M) := Subtype.preconnectedSpace isPreconnected_univ
      have he := hloc.apply_eq_of_preconnectedSpace ⟨p₀, Set.mem_univ _⟩ ⟨p, Set.mem_univ _⟩
      change b.val p₀ = b.val p at he
      rw [hb, hb] at he
      simpa [A, x, t, LinearMap.comp_apply, LinearEquiv.symm_apply_apply] using he

end Change

section Adapted

variable {n k : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold (n + k) .euclidean Q}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {h : RiemannianMetric T}

private def tangentNormalEquiv (R : Realization g h N) (p : M) :
    (TangentSpace S p × F p) ≃ₗ[ℝ] TangentSpace T (R.map p) := by
  letI := (ambientBundle R.immersion).space.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := R.geometry.splitting.sum.space.topology
  exact (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (R.normalIso.equiv p)).trans
    (R.geometry.splitting.iso.equiv p)

private theorem tangentNormalEquiv_apply (R : Realization g h N) (p : M)
    (x : TangentSpace S p × F p) :
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    tangentNormalEquiv R p x =
      R.immersion.differential p x.1 + (R.normalIso.equiv p x.2).val := by
  letI := (ambientBundle R.immersion).space.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := R.geometry.splitting.sum.space.topology
  exact R.geometry.splitting.canonical p (x.1, R.normalIso.equiv p x.2)

private theorem immersion_differential_eq (R : Realization g h N) (p : M) :
    differential S T R.map R.immersion.smooth p = R.immersion.differential p :=
  (SmoothManifolds.differential_exists S T R.map R.immersion.smooth p).unique
    (SmoothManifolds.differential_spec S T R.map R.immersion.smooth p)
    (R.immersion.isDifferential p)

private theorem tangentNormalEquiv_pairing (R : Realization g h N) (p : M)
    (x y : TangentSpace S p × F p) :
    pairing h (R.map p) (tangentNormalEquiv R p x) (tangentNormalEquiv R p y) =
      sumPairingValue g N p x y := by
  letI := (ambientBundle R.immersion).space.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  have horth (u : TangentSpace S p) (ξ : F p) :
      pairing h (R.map p) (R.immersion.differential p u)
        (R.normalIso.equiv p ξ).val = 0 := by
    have hp := (LinearMap.BilinForm.mem_orthogonal_iff.mp (R.normalIso.equiv p ξ).property)
      (R.immersion.differential p u) (LinearMap.mem_range_self _ u)
    change h.form (R.map p) (R.immersion.differential p u) (R.normalIso.equiv p ξ).val = 0
    rw [← R.geometry.ambientForm p]
    exact hp
  have hnorm : pairing h (R.map p) (R.normalIso.equiv p x.2).val
      (R.normalIso.equiv p y.2).val = N.metric.form p x.2 y.2 :=
    (R.geometry.normalForm p _ _).symm.trans (R.isometricNormal p x.2 y.2)
  simp only [tangentNormalEquiv_apply, map_add, LinearMap.add_apply]
  have hz : pairing h (R.map p) (R.normalIso.equiv p x.2).val
      (R.immersion.differential p y.1) = 0 :=
    (h.symmetric (R.map p) _ _).trans (horth y.1 x.2)
  rw [horth x.1 y.2, hz, hnorm, R.geometry.isometric p x.1 y.1]
  change _ = pairing g p x.1 y.1 + N.metric.form p x.2 y.2
  simp

private theorem realized_shape (R : Realization g h N) (p : M) (ξ : F p)
    (x : TangentSpace S p) :
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    R.geometry.shape p (R.normalIso.equiv p ξ) x =
      Specs.Geo0702.Immersion.FundamentalData.shapeValue g N p ξ x := by
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  let u := R.geometry.shape p (R.normalIso.equiv p ξ) x
  let v := Specs.Geo0702.Immersion.FundamentalData.shapeValue g N p ξ x
  have he (y : TangentSpace S p) : pairing g p u y = pairing g p v y := by
    rw [show u = _ from rfl, R.geometry.shape_pairing, ← R.preservesForm,
      R.isometricNormal, show v = _ from rfl, Geo0702.Immersion.FundamentalData.shape_pairing]
  by_contra hne
  have hp := g.positive p (u - v) (sub_ne_zero.mpr hne)
  change 0 < pairing g p (u - v) (u - v) at hp
  have hz : pairing g p (u - v) (u - v) = 0 := by
    calc
      pairing g p (u - v) (u - v) =
          pairing g p u (u - v) - pairing g p v (u - v) :=
        LinearMap.BilinForm.sub_left (B₁ := g.form p) u v (u - v)
      _ = 0 := sub_eq_zero.mpr (he (u - v))
  rw [hz] at hp
  exact (lt_irrefl _ hp)

private theorem ambient_covariant (R : Realization g h N)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) (V : SumBundle B) :
    letI := V.space.topology
    letI := (ambientBundle R.immersion).space.topology
    ∀ (D : Connection V.space.bundle), connectionFormulaValue g C N V D →
    ∀ (s : Section V.space.bundle) (X : Field S),
    ∃ l : Section (ambientBundle R.immersion).space.bundle,
      (∀ p, l.val p = tangentNormalEquiv R p (s.val p)) ∧
      ∀ p, (R.geometry.ambientConnection.cov X l).val p =
        tangentNormalEquiv R p ((D.cov X s).val p) := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  intro D hD s X
  let Y := Geo0702.Immersion.FundamentalData.tangentPart V s
  let ξ := Geo0702.Immersion.FundamentalData.normalPart V s
  let L := isoMorphism (G := R.geometry) R.normalIso
  let η := Geo0702.BundleData.mapBundleSection L ξ
  obtain ⟨l, hl, hd⟩ := Geo0702.Immersion.ImmersionGeometry.gaussWeingarten R.geometry C hC X Y η
  refine ⟨l, fun p => ?_, fun p => ?_⟩
  · rw [hl, tangentNormalEquiv_apply]
    rfl
  · have hc := R.intertwines X ξ
    change R.geometry.normalConnection.cov X η =
      Geo0702.BundleData.mapBundleSection L (N.connection.cov X ξ) at hc
    rw [hd, hc, hD X Y ξ s (fun _ => rfl), tangentNormalEquiv_apply]
    simp only [map_add, ← R.preservesForm, add_assoc]
    have hs (p : M) : R.geometry.shape p (η.val p) (X.val p) =
        Specs.Geo0702.Immersion.FundamentalData.shapeValue g N p (ξ.val p) (X.val p) :=
      realized_shape R p (ξ.val p) (X.val p)
    rw [hs]
    rw [Submodule.coe_add]
    congr 1
    exact add_comm _ _


variable {l : ℕ} {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}
  {K : Connection (tangentBundle T)}

private def tangentFrame (J : ConnectionCoordinates h K c a)
    (R : Realization g h N) (p : M) : (TangentSpace S p × F p) →ₗ[ℝ] Euclidean l :=
  (J.linear (R.map p)).comp (tangentNormalEquiv R p).toLinearMap

private theorem tangentFrame_pairing (J : ConnectionCoordinates h K c a)
    (R : Realization g h N) (p : M) (x y : TangentSpace S p × F p) :
    a (tangentFrame J R p x) (tangentFrame J R p y) = sumPairingValue g N p x y :=
  (J.preserves _ _ _).trans (tangentNormalEquiv_pairing R p x y)

private theorem tangentFrame_theta (J : ConnectionCoordinates h K c a)
    (R : Realization g h N) (p : M) (x : TangentSpace S p) :
    tangentFrame J R p (thetaValue (E := F) p x) =
      J.linear (R.map p) (R.immersion.differential p x) := by
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  change J.linear _ (tangentNormalEquiv R p _) = _
  rw [tangentNormalEquiv_apply]
  simp [thetaValue]

private theorem tangentFrame_normal (J : ConnectionCoordinates h K c a)
    (R : Realization g h N) (p : M) (ξ : F p) :
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    tangentFrame J R p (0, ξ) = J.linear (R.map p) (R.normalIso.equiv p ξ).val := by
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  change J.linear _ (tangentNormalEquiv R p _) = _
  rw [tangentNormalEquiv_apply]
  simp

/-- The marked tangent and normal columns satisfy the adapted equation, with
the radial correction of the literal ambient coordinates. -/
private theorem tangentFrame_derivative (J : ConnectionCoordinates h K c a)
    (hK : IsLeviCivita h K) (R : Realization g h N)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) (V : SumBundle B) :
    letI := V.space.topology
    ∀ (D : Connection V.space.bundle), connectionFormulaValue g C N V D →
    ∀ (s : Section V.space.bundle) (j : Fin l), ∃ b : GlobalSmooth S,
      (∀ p, b.val p = tangentFrame J R p (s.val p) j) ∧
      ∀ (X : Field S) p, (act S X b).val p =
        tangentFrame J R p ((D.cov X s).val p) j +
          (-c * sumPairingValue g N p (thetaValue (E := F) p (X.val p)) (s.val p)) *
            J.position (R.map p) j := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  intro D hD s j
  have hconn : K = R.geometry.ambientLeviCivita :=
    LeviCivita.uniqueness h _ _ hK R.geometry.isAmbientLeviCivita
  have hP : P202.PullbackData.IsPullback (tangentBundle T) K R.map R.immersion.smooth
      (ambientBundle R.immersion) R.geometry.ambientConnection := by rw [hconn]; exact R.geometry.isPullback
  let f : M → ℝ := fun p => tangentFrame J R p (s.val p) j
  have hf : f ∈ globalSmoothAlgebra S := by
    obtain ⟨t, ht, _⟩ := ambient_covariant R C hC V D hD s 0
    have he : f = fun p => J.linear (R.map p) (t.val p) j := by
      funext p
      rw [ht]
      rfl
    rw [he]
    apply (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
    intro p
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
      ((pullback_coordinate_smooth J R.map R.immersion.smooth (ambientBundle R.immersion) t p).postcomp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) j).contDiff)
  refine ⟨⟨f, hf⟩, fun _ => rfl, ?_⟩
  intro X p
  obtain ⟨t, ht, hc⟩ := ambient_covariant R C hC V D hD s X
  have he : f = fun q => J.linear (R.map q) (t.val q) j := by
    funext q
    rw [ht]
    rfl
  have hd := congrFun (C0610CoordinateRealization.derivative_along_map J R.map
    R.immersion.smooth (ambientBundle R.immersion) R.geometry.ambientConnection hP X t p) j
  rw [← he, hc, ht, immersion_differential_eq] at hd
  have hp := tangentNormalEquiv_pairing R p (thetaValue (E := F) p (X.val p)) (s.val p)
  have htheta : tangentNormalEquiv R p (thetaValue (E := F) p (X.val p)) =
      R.immersion.differential p (X.val p) := by
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    rw [tangentNormalEquiv_apply]
    simp [thetaValue]
  rw [htheta] at hp
  rw [hp] at hd
  rw [← ConnectionForms.scalarDerivative_global]
  exact hd

end Adapted

section Comparison

variable {n k l : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold (n + k) .euclidean Q}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {h : RiemannianMetric T} {K : Connection (tangentBundle T)}
  {a : LinearMap.BilinForm ℝ (Euclidean l)}

private theorem position_chain {c : ℝ} (J : ConnectionCoordinates h K c a)
    (z : Fin l → GlobalSmooth T)
    (hd : ∀ i (Y : Field T) q, (act T Y (z i)).val q = J.linear q (Y.val q) i)
    (R : Realization g h N) (X : Field S) (p : M) (i : Fin l) :
    (act S X (PullbackConnections.pullScalar R.map R.immersion.smooth (z i))).val p =
      tangentFrame J R p (thetaValue (E := F) p (X.val p)) i := by
  rw [PullbackConnections.scalar_chain, immersion_differential_eq, tangentFrame_theta]
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T)
    (R.map p) (R.immersion.differential p (X.val p))
  rw [← hY, ConnectionForms.scalarDerivative_global, hd]

private theorem flat_comparison {a : LinearMap.BilinForm ℝ (Euclidean (n + k))}
    (J : ConnectionCoordinates h K 0 a)
    (hK : IsLeviCivita h K) (hj : ∀ q, Function.Surjective (J.linear q))
    (z : Fin (n + k) → GlobalSmooth T) (hz : ∀ i q, (z i).val q = J.position q i)
    (hd : ∀ i (Y : Field T) q, (act T Y (z i)).val q = J.linear q (Y.val q) i)
    (p₀ : M) (R₁ R₂ : Realization g h N) :
    ∃ (A : Euclidean (n + k) ≃ₗ[ℝ] Euclidean (n + k)) (b : Euclidean (n + k)),
      (∀ x y, a (A x) (A y) = a x y) ∧
      (∀ p, A (J.position (R₁.map p)) + b = J.position (R₂.map p)) ∧
      ∀ p x, A (tangentFrame J R₁ p x) = tangentFrame J R₂ p x := by
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  let V := Geo0702.Immersion.FundamentalData.sumBundle B
  letI := V.space.topology
  let D := Geo0702.Immersion.FundamentalData.adaptedConnection V g C N
  have hD := Geo0702.Immersion.FundamentalData.adaptedConnection_formula V g C N
  let e (R : Realization g h N) (p : M) := LinearEquiv.ofBijective (tangentFrame J R p)
    ⟨(J.injective _).comp (tangentNormalEquiv R p).injective,
      (hj _).comp (tangentNormalEquiv R p).surjective⟩
  have hpar (R : Realization g h N) (s : Section V.space.bundle) (ℓ : Euclidean (n + k) →ₗ[ℝ] ℝ) :
      ∃ b : GlobalSmooth S, (∀ p, b.val p = ℓ (e R p (s.val p))) ∧
        ∀ X p, (act S X b).val p = ℓ (e R p ((D.cov X s).val p)) := by
    choose f hf hd' using tangentFrame_derivative J hK R C hC V D hD s
    apply combine_coordinates (LinearEquiv.refl ℝ _) ℓ f _ hf
    intro i X p
    change (act S X (f i)).val p = tangentFrame J R p ((D.cov X s).val p) i
    simpa only [neg_zero, zero_mul, add_zero] using hd' i X p
  obtain ⟨A, hA, _, hrel⟩ := constant_transition D (LinearEquiv.refl ℝ _) (e R₁) (e R₂) (fun x y => a x y)
    (fun p x y => (tangentFrame_pairing J R₁ p x y).trans (tangentFrame_pairing J R₂ p x y).symm)
    (hpar R₁) (hpar R₂)
  let b := J.position (R₂.map p₀) - A (J.position (R₁.map p₀))
  refine ⟨A, b, hA, ?_, hrel⟩
  intro p
  suffices hh : J.position (R₂.map p) - A (J.position (R₁.map p)) = b by rw [← hh]; abel
  funext i
  let s (R : Realization g h N) (j : Fin (n + k)) :=
    PullbackConnections.pullScalar R.map R.immersion.smooth (z j)
  obtain ⟨f, hf, hdf⟩ := combine_coordinates (LinearEquiv.refl ℝ _)
    ((LinearMap.proj i).comp A.toLinearMap) (s R₁) (J.position ∘ R₁.map)
    (fun j p => hz j (R₁.map p)) (fun X p => tangentFrame J R₁ p (thetaValue (E := F) p (X.val p)))
    (fun j X p => position_chain J z hd R₁ X p j)
  have hzero (X : Field S) (q : M) : (act S X (s R₂ i - f)).val q = 0 := by
    rw [map_sub]
    change (act S X (s R₂ i)).val q - (act S X f).val q = 0
    rw [position_chain J z hd R₂, hdf]
    exact sub_eq_zero.mpr (congrFun (hrel q _) i).symm
  have hconst := coordinates_constant (s R₂ i - f) hzero p p₀
  simpa only [Subalgebra.coe_sub, Pi.sub_apply, hf, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, Function.comp_apply, s, PullbackConnections.pullScalar, hz, b] using hconst

private def radialFrame {c : ℝ} (J : ConnectionCoordinates h K c a)
    (R : Realization g h N) (p : M) (x : (TangentSpace S p × F p) × ℝ) : Euclidean l :=
  tangentFrame J R p x.1 + x.2 • J.position (R.map p)

private theorem radial_comparison {a : LinearMap.BilinForm ℝ (Euclidean (n + k + 1))}
    {c : ℝ} (hc : c ≠ 0) (J : ConnectionCoordinates h K c a)
    (hK : IsLeviCivita h K) (ha : ∀ x y, a x y = a y x)
    (hr : ∀ q, Set.range (J.linear q) = {x | a (J.position q) x = 0})
    (z : Fin (n + k + 1) → GlobalSmooth T) (hz : ∀ i q, (z i).val q = J.position q i)
    (hd : ∀ i (Y : Field T) q, (act T Y (z i)).val q = J.linear q (Y.val q) i)
    (R₁ R₂ : Realization g h N) :
    ∃ A : Euclidean (n + k + 1) ≃ₗ[ℝ] Euclidean (n + k + 1),
      (∀ x y, a (A x) (A y) = a x y) ∧
      (∀ p, A (J.position (R₁.map p)) = J.position (R₂.map p)) ∧
      ∀ p x, A (tangentFrame J R₁ p x) = tangentFrame J R₂ p x := by
  let V := Geo0702.Immersion.FundamentalData.sumBundle B
  letI := V.space.topology
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  let D := Geo0702.Immersion.FundamentalData.adaptedConnection V g C N
  have hD := Geo0702.Immersion.FundamentalData.adaptedConnection_formula V g C N
  let W := Geo0702.Immersion.AugmentedConnection.bundle V.space.bundle
  letI := W.line.space.topology
  letI := W.sum.space.topology
  let Dhat := Geo0702.Immersion.AugmentedConnection.adaptedAugmentedConnection V g N W D c
  have hDhat := Geo0702.Immersion.AugmentedConnection.adaptedAugmentedConnection_formula V g N W D c
  have hrange (R : Realization g h N) (p : M) :
      Set.range (tangentFrame J R p) = {x | a (J.position (R.map p)) x = 0} := by
    rw [← hr]
    change Set.range (J.linear (R.map p) ∘ tangentNormalEquiv R p) = _
    exact (tangentNormalEquiv R p).surjective.range_comp _
  let e (R : Realization g h N) (p : M) :=
    extendRadially (K := TangentSpace S p × F p) a (J.position (R.map p)) c hc
      (by simpa only [one_div] using J.position_norm (R.map p) hc)
      (tangentFrame J R p) ((J.injective _).comp (tangentNormalEquiv R p).injective)
      (hrange R p)
  have he (R : Realization g h N) (p : M) (x : (TangentSpace S p × F p) × ℝ) :
      e R p x = radialFrame J R p x := rfl
  have hmetric (R : Realization g h N) (p : M) (x y : (TangentSpace S p × F p) × ℝ) :
      a (e R p x) (e R p y) = sumPairingValue g N p x.1 y.1 + x.2 * y.2 * (1 / c) := by
    have ho (x : TangentSpace S p × F p) : a (J.position (R.map p)) (tangentFrame J R p x) = 0 := by
      have hm : tangentFrame J R p x ∈ Set.range (J.linear (R.map p)) := ⟨_, rfl⟩
      rwa [hr] at hm
    simp only [he, radialFrame, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    rw [ha (tangentFrame J R p x.1) (J.position (R.map p)), ho, ho,
      J.position_norm _ hc, tangentFrame_pairing]
    simp [smul_eq_mul, mul_assoc, mul_left_comm]
  have hpar (R : Realization g h N) (t : Section W.sum.space.bundle) (ℓ : Euclidean (n + k + 1) →ₗ[ℝ] ℝ) :
      ∃ b : GlobalSmooth S, (∀ p, b.val p = ℓ (e R p (t.val p))) ∧
        ∀ X p, (act S X b).val p = ℓ (e R p ((Dhat.cov X t).val p)) := by
    let s := Geo0702.Immersion.AugmentedConnection.basePart W t
    let b := Geo0702.Immersion.AugmentedConnection.scalarPart W t
    let y (i : Fin (n + k + 1)) := PullbackConnections.pullScalar R.map R.immersion.smooth (z i)
    choose f hf hdf using tangentFrame_derivative J hK R C hC V D hD s
    apply combine_coordinates (LinearEquiv.refl ℝ _) ℓ (fun i => f i + b * y i)
    · intro i p
      change (f i).val p + b.val p * (z i).val (R.map p) = e R p (t.val p) i
      rw [hf, hz, he]
      rfl
    · intro i X p
      rw [map_add]
      change (act S X (f i)).val p + (act S X (b * y i)).val p = e R p ((Dhat.cov X t).val p) i
      rw [PullbackConnections.act_mul_apply, hdf, position_chain J z hd R,
        hDhat X s b t (fun _ => rfl), he]
      change _ = (tangentFrame J R p
        ((D.cov X s).val p + b.val p • thetaValue (E := F) p (X.val p)) +
          ((act S X b).val p - c * sumPairingValue g N p
            (thetaValue (E := F) p (X.val p)) (s.val p)) • J.position (R.map p)) i
      rw [show (y i).val p = (z i).val (R.map p) from rfl]
      rw [hz]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨A, hA, _, hrel⟩ := constant_transition Dhat (LinearEquiv.refl ℝ _) (e R₁) (e R₂) (fun x y => a x y)
    (fun p x y => (hmetric R₁ p x y).trans (hmetric R₂ p x y).symm) (hpar R₁) (hpar R₂)
  refine ⟨A, hA, ?_, ?_⟩
  · intro p
    simpa [he, radialFrame] using hrel p (0, 1)
  · intro p x
    simpa [he, radialFrame] using hrel p (x, 0)

end Comparison

section Models

variable {n k l : ℕ} {M Q : Type u} {Y : Type z}
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Y] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M}
  {T : SmoothManifold (n + k) .euclidean Q} {U : SmoothManifold (n + k) .euclidean Y}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {h : RiemannianMetric T} {j : RiemannianMetric U}
  {K : Connection (tangentBundle T)} {L : Connection (tangentBundle U)}
  {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}

private theorem transport_positions (e : CrossIsometry T U h j)
    (J : ConnectionCoordinates j L c a) (J' : ConnectionCoordinates h K c a)
    (hj : ∀ p, J'.linear p = (J.linear (e.homeomorph p)).comp (e.linear p))
    (hp : ∀ p, J'.position p = J.position (e.homeomorph p))
    (z : Fin l → GlobalSmooth U)
    (hz : ∀ i q, (z i).val q = J.position q i)
    (hd : ∀ i (X : Field U) q, (act U X (z i)).val q = J.linear q (X.val q) i) :
    ∃ z' : Fin l → GlobalSmooth T,
      (∀ i q, (z' i).val q = J'.position q i) ∧
      ∀ i (X : Field T) q, (act T X (z' i)).val q = J'.linear q (X.val q) i := by
  let H := tangentEquiv T U e.homeomorph e.smooth e.smooth_inverse
  have hH (p : Q) : (H p).toLinearMap = e.linear p :=
    crossDifferential_unique T U e.homeomorph e.smooth p _ _
      (tangentPush_spec T U e.homeomorph e.smooth p) (e.differential p)
  let A : FieldTransport T U :=
    { homeomorph := e.homeomorph
      smooth := e.smooth
      linear := H
      differential := tangentPush_spec T U e.homeomorph e.smooth
      fields := P202.Geometry.KillingHopf.cross_pushField e.homeomorph e.smooth e.smooth_inverse
        e.linear e.differential
      fields_apply := fun X p => by
        rw [← LinearEquiv.coe_coe, hH]
        exact P202.Geometry.KillingHopf.cross_pushField_apply e.homeomorph e.smooth e.smooth_inverse
          e.linear e.differential X p }
  refine ⟨fun i => composeGlobal A (z i), fun i q => (hz i _).trans (congrFun (hp q).symm i), ?_⟩
  intro i X q
  rw [act_related A X, hj]
  change (act U (A.fields X) (z i)).val (e.homeomorph q) = J.linear _ (e.linear q (X.val q)) i
  rw [hd, ← A.fields_apply]
  change J.linear _ (H q (X.val q)) i = _
  rw [← LinearEquiv.coe_coe, hH]

/-- Conjugate the model motion by the cross-universe comparison. The
coordinate equation determines the differential on the marked normal maps. -/
private theorem conjugate_motion (e : CrossIsometry T U h j)
    (J : ConnectionCoordinates j L c a) (J' : ConnectionCoordinates h K c a)
    (hj : ∀ p, J'.linear p = (J.linear (e.homeomorph p)).comp (e.linear p))
    (hp : ∀ p, J'.position p = J.position (e.homeomorph p))
    (hinj : Function.Injective J.position)
    (R₁ R₂ : Realization g h N)
    (A : Euclidean l ≃ₗ[ℝ] Euclidean l) (b : Euclidean l)
    (ha : ∀ x y, a (A x) (A y) = a x y)
    (hpos : ∀ p, A (J'.position (R₁.map p)) + b = J'.position (R₂.map p))
    (hframe : ∀ p x, A (tangentFrame J' R₁ p x) = tangentFrame J' R₂ p x)
    (I₀ : Diffeomorph U.smoothStructure.val U.smoothStructure.val)
    (hI₀ : ∀ y, J.position (I₀.toEquiv y) = A (J.position y) + b)
    (hD₀ : ∀ y v, J.linear (I₀.toEquiv y)
      (differential U U I₀.toEquiv I₀.contDiff_toFun y v) = A (J.linear y v)) :
    Congruent R₁ R₂ := by
  let inv := inverseIsometry e
  let I : Diffeomorph T.smoothStructure.val T.smoothStructure.val :=
    ⟨(e.homeomorph.toEquiv.trans I₀.toEquiv).trans inv.homeomorph.toEquiv,
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ U.smoothStructure.property.1.1 _ _
        (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
          U.smoothStructure.property.1.1 _ _ e.smooth I₀.contDiff_toFun) inv.smooth,
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ U.smoothStructure.property.1.1 _ _
        (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
          U.smoothStructure.property.1.1 _ _ inv.smooth_inverse I₀.contDiff_invFun) e.smooth_inverse⟩
  have hI (x : Q) : differential T T I.toEquiv I.contDiff_toFun x =
      (inv.linear (I₀.toEquiv (e.homeomorph x))).comp
        ((differential U U I₀.toEquiv I₀.contDiff_toFun (e.homeomorph x)).comp (e.linear x)) := by
    apply crossDifferential_unique T T I.toEquiv I.contDiff_toFun x
    · exact differential_spec T T I.toEquiv I.contDiff_toFun x
    · have hcomp := SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
        U.smoothStructure.property.1.1 _ _ e.smooth I₀.contDiff_toFun
      exact crossDifferential_comp T U T (I₀.toEquiv ∘ e.homeomorph) inv.homeomorph
        hcomp inv.smooth x _ _
        (crossDifferential_comp T U U e.homeomorph I₀.toEquiv e.smooth
          I₀.contDiff_toFun x (e.linear x) _ (e.differential x) (differential_spec U U _ _ _))
        (inv.differential _)
  have cast_coords {x y : Y} (he : x = y) (v : TangentSpace U x) :
      J.linear y (tangentCast U he v) = J.linear x v := by subst y; rfl
  have hInv (y : Y) (v : TangentSpace U y) :
      J'.linear (inv.homeomorph y) (inv.linear y v) = J.linear y v := by
    rw [hj]
    change J.linear (e.homeomorph (e.homeomorph.symm y))
      (e.linear (e.homeomorph.symm y) (tangentPush U T e.homeomorph.symm e.smooth_inverse y v)) = _
    rw [← cast_coords (e.homeomorph.apply_symm_apply y), cross_forward_inverse
      e.homeomorph e.smooth e.smooth_inverse e.linear e.differential]
  have hdiff (x : Q) (v : TangentSpace T x) :
      J'.linear (I.toEquiv x) (differential T T I.toEquiv I.contDiff_toFun x v) =
        A (J'.linear x v) := by
    rw [hI, hj x]
    change J'.linear (inv.homeomorph _) (inv.linear _ _) = _
    rw [hInv]
    exact hD₀ (e.homeomorph x) (e.linear x v)
  have hmap (p : M) : I.toEquiv (R₁.map p) = R₂.map p := by
    have he := hpos p
    rw [hp, hp, ← hI₀] at he
    exact (congrArg e.homeomorph.symm (hinj he)).trans (e.homeomorph.symm_apply_apply _)
  refine ⟨I, ?_, hmap, ?_⟩
  · intro p v w
    rw [← J'.preserves, hdiff, hdiff, ha, J'.preserves]
  · letI := (normalSpace R₁.immersion R₁.geometry.ambientMetric R₁.geometry.splitting).topology
    letI := (normalSpace R₂.immersion R₂.geometry.ambientMetric R₂.geometry.splitting).topology
    intro p ξ
    apply J'.injective (R₂.map p)
    have hcast {x y : Q} (e : x = y) (v : TangentSpace T x) :
        J'.linear y (cast (congrArg (TangentSpace T) e) v) = J'.linear x v := by subst y; rfl
    rw [hcast (hmap p), hdiff, ← tangentFrame_normal J' R₁, hframe, tangentFrame_normal]

end Models

section LiteralMotions

variable {d l : ℕ} {Y : Type} [TopologicalSpace Y]
  {U : SmoothManifold d .euclidean Y} {j : RiemannianMetric U}
  {L : Connection (tangentBundle U)} {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}

private theorem affine_differential (J : ConnectionCoordinates j L c a)
    (z : Fin l → GlobalSmooth U) (hz : ∀ i q, (z i).val q = J.position q i)
    (hd : ∀ i (X : Field U) q, (act U X (z i)).val q = J.linear q (X.val q) i)
    (A : Euclidean l ≃ₗ[ℝ] Euclidean l) (b : Euclidean l)
    (I : Diffeomorph U.smoothStructure.val U.smoothStructure.val)
    (hI : ∀ y, J.position (I.toEquiv y) = A (J.position y) + b)
    (y : Y) (v : TangentSpace U y) :
    J.linear (I.toEquiv y) (differential U U I.toEquiv I.contDiff_toFun y v) =
      A (J.linear y v) := by
  funext i
  obtain ⟨f, hf, hdf⟩ := combine_coordinates (LinearEquiv.refl ℝ _)
    ((LinearMap.proj i).comp A.toLinearMap) z J.position hz
    (fun X q => J.linear q (X.val q)) hd
  have hb : PullbackConnections.pullScalar I.toEquiv I.contDiff_toFun (z i) =
      f + algebraMap ℝ (GlobalSmooth U) (b i) := by
    apply Subtype.ext
    funext q
    change (z i).val (I.toEquiv q) = f.val q + b i
    rw [hz, hI, hf]
    rfl
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle U) y v
  obtain ⟨V, hV⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle U) (I.toEquiv y)
    (differential U U I.toEquiv I.contDiff_toFun y v)
  have h := PullbackConnections.scalar_chain I.toEquiv I.contDiff_toFun (z i) X y
  rw [hb, map_add, Derivation.map_algebraMap, add_zero, hdf, hX, ← hV,
    ConnectionForms.scalarDerivative_global, hd, hV] at h
  exact h.symm

end LiteralMotions

section Standard

open P202.Geometry.EuclideanSphericalModels
open P202.HyperboloidData
open Specs.Geo0702.Immersion.QuadricDevelopment (ambientValue)
open C0610CoordinateRealization
open private ambient_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610CoordinateRealization
open private sphereCoordinate sphereCoordinate_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative

private theorem radius_pos {c : ℝ} (hc : c ≠ 0) : 0 < radiusValue c :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc))

private def hyperboloidOfChart {d : ℕ} {a : ℝ} (ha : 0 < a)
    (T : SmoothManifold d .euclidean (Hyperboloid d a))
    (h : RiemannianMetric T)
    (hchart : P202.ModelPolarData.HasProjectionChart T)
    (hind : P202.HyperboloidData.IsInduced h) : HyperboloidModel d a := by
  let chart := Classical.choose hchart
  obtain ⟨hmem, hsource, _, hproj⟩ := Classical.choose_spec hchart
  exact ⟨T, hchart, HyperboloidModel.inclusion_smoothAt ha T chart hmem hsource hproj, h,
    HyperboloidModel.tangent_identification d a ha T chart hmem hsource hproj, hind⟩

private theorem standard_euclidean_comparison {d : ℕ} (hd : 2 ≤ d)
    (Q : SpaceForm.{u} d 0) :
    letI := Q.topology
    Nonempty (CrossIsometry Q.manifold (euclideanModel d).manifold
      Q.metric (euclideanModel d).metric) := by
  letI := Q.topology
  letI := Q.simply_connected
  have hG := euclidean_conclusion d
  letI : SimplyConnectedSpace (E d) := hG.2.1
  obtain ⟨I⟩ := isometryOfDevelopment
    (GlobalSpaceFormDevelopment.euclidean_development _ hd (euclideanModel d) hG)
    hG.2.2.1 Q.leviCivita Q.represents Q.constant_sectional Q.complete
  exact ⟨inverseIsometry I⟩

variable {n k : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  [PreconnectedSpace M] {S : SmoothManifold n .euclidean M}
  {T : SmoothManifold (n + k) .euclidean Q}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {h : RiemannianMetric T} {K : Connection (tangentBundle T)}

private theorem flat_congruent (hK : IsLeviCivita h K)
    (e : CrossIsometry T (euclideanModel (n + k)).manifold h (euclideanModel (n + k)).metric)
    (p₀ : M) (R₁ R₂ : Realization g h N) : Congruent R₁ R₂ := by
  let d := n + k
  let G := euclideanModel d
  let J := flatCoordinates d
  obtain ⟨J', hj, hp⟩ := transport e G.leviCivita hK J
  let z := euclideanScalarCoordinate d
  have hd (i : Fin d) (X : Field G.manifold) (q : E d) :
      (act G.manifold X (z i)).val q = J.linear q (X.val q) i := by
    rw [← ConnectionForms.scalarDerivative_global]
    exact scalarDerivative_chart (euclideanManifold d) (euclideanChart d) (euclideanChart_mem d)
      q (by simp) (X.val q) i
  have hz (i : Fin d) (q : E d) : (z i).val q = J.position q i := rfl
  obtain ⟨z', hz', hd'⟩ := transport_positions e J J' hj hp z hz hd
  have hsurj (q : Q) : Function.Surjective (J'.linear q) := by
    rw [hj]
    obtain ⟨D, hD, _⟩ := Geo0702.Models.crossIsometry_differential e q
    rw [← hD]
    exact (Set.range_eq_univ.mp (flatCoordinates_range d _)).comp D.surjective
  obtain ⟨A, b, ha, hpos, hframe⟩ := flat_comparison J' hK hsurj z' hz' hd' p₀ R₁ R₂
  let L : E d ≃ₗ[ℝ] Euclidean d := WithLp.linearEquiv 2 ℝ (Euclidean d)
  let U := (L.trans A).trans L.symm
  let b' := L.symm b
  let f := U.toEquiv.trans (Equiv.addRight b')
  let lin : E d →L[ℝ] E d := U.toLinearMap.toContinuousLinearMap
  let linInv : E d →L[ℝ] E d := U.symm.toLinearMap.toContinuousLinearMap
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := lin.contDiff.add contDiff_const
  have hi : ContDiff ℝ (⊤ : ℕ∞) f.symm :=
    linInv.contDiff.comp (contDiff_id.sub contDiff_const)
  let I : Diffeomorph G.manifold.smoothStructure.val G.manifold.smoothStructure.val :=
    ⟨f, ModelPolarDomains.euclidean_contDiff_smooth G G f hf,
      ModelPolarDomains.euclidean_contDiff_smooth G G f.symm hi⟩
  have hI (q : E d) : J.position (I.toEquiv q) = A (J.position q) + b := by
    change L (L.symm (A (L q)) + L.symm b) = A (L q) + b
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact conjugate_motion e J J' hj hp L.injective R₁ R₂ A b ha hpos hframe I hI
    (affine_differential J z hz hd A b I hI)

private theorem spherical_congruent {c : ℝ} (hc : 0 < c)
    {G : EuclideanModel (n + k + 1)} (P : SphericalModel (n + k) (radiusValue c) G)
    (hK : IsLeviCivita h K) (e : CrossIsometry T P.manifold h P.metric)
    (R₁ R₂ : Realization g h N) : Congruent R₁ R₂ := by
  let d := n + k
  let J := sphericalCoordinates hc P
  obtain ⟨J', hj, hp⟩ := transport e P.leviCivita hK J
  let z := sphereCoordinate P
  have hz (i : Fin (d + 1)) (q : Sphere d (radiusValue c)) : (z i).val q = J.position q i := rfl
  have hd (i : Fin (d + 1)) (X : Field P.manifold) (q : Sphere d (radiusValue c)) :
      (act P.manifold X (z i)).val q = J.linear q (X.val q) i :=
    sphereCoordinate_derivative P (radius_pos hc.ne') X q i
  obtain ⟨z', hz', hd'⟩ := transport_positions e J J' hj hp z hz hd
  have hr (q : Q) : Set.range (J'.linear q) = {x | ambientValue d c (J'.position q) x = 0} := by
    rw [hj, hp]
    obtain ⟨D, hD, _⟩ := Geo0702.Models.crossIsometry_differential e q
    have hsurj : Function.Surjective D.toLinearMap := D.surjective
    rw [← hD, LinearMap.coe_comp, hsurj.range_comp]
    exact sphericalCoordinates_range hc P _
  obtain ⟨A, ha, hpos, hframe⟩ := radial_comparison hc.ne' J' hK
    (fun x y => by simp only [ambient_apply]; exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (x i) (y i)])) hr z' hz' hd' R₁ R₂
  let L := WithLp.linearEquiv 2 ℝ (Euclidean (d + 1))
  let U := (L.trans A).trans L.symm
  have hpair (x y : Euclidean (d + 1)) :
      inner ℝ (L.symm x) (L.symm y) = ambientValue d c x y := spherical_pairing hc x y
  have hinner (x y : E (d + 1)) : inner ℝ (U x) (U y) = inner ℝ x y := by
    change inner ℝ (L.symm (A (L x))) (L.symm (A (L y))) = _
    rw [hpair, ha, ← hpair, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  let Ilin : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1) :=
    { toLinearEquiv := U
      norm_map' := fun x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hinner x x) }
  let hf := ModelPolarDomains.euclidean_contDiff_smooth G G Ilin Ilin.toContinuousLinearEquiv.contDiff
  let hi := ModelPolarDomains.euclidean_contDiff_smooth G G Ilin.symm Ilin.symm.toContinuousLinearEquiv.contDiff
  let I := ModelPolarDomains.sphereOrthogonalDiffeomorph P Ilin hf hi
  have hI (y : Sphere d (radiusValue c)) : J.position (I.toEquiv y) = A (J.position y) + 0 := by
    change L (L.symm (A (L y.val))) = A (L y.val) + 0
    rw [LinearEquiv.apply_symm_apply, add_zero]
  refine conjugate_motion e J J' hj hp (fun x y hxy => Subtype.ext (L.injective hxy))
    R₁ R₂ A 0 ha (fun p => (add_zero _).trans (hpos p)) hframe I hI
    (affine_differential J z hz hd A 0 I hI)

private theorem hyperbolic_congruent {c : ℝ} (hc : c < 0)
    (P : HyperboloidModel (n + k) (radiusValue c))
    (hK : IsLeviCivita h K) (e : CrossIsometry T P.manifold h P.metric)
    (p₀ : M) (R₁ R₂ : Realization g h N) : Congruent R₁ R₂ := by
  let d := n + k
  have ha := radius_pos hc.ne
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique P.metric
  let J := hyperbolicCoordinatesOf hc P C hC
  obtain ⟨J', hj, hp⟩ := transport e hC hK J
  obtain ⟨chart, hchart, hs, _, hproj⟩ := P.chart
  let z : Fin (d + 1) → GlobalSmooth P.manifold := Fin.cases
    (HyperboloidModel.timeCoordinate ha P.manifold chart hchart hs hproj)
    (HyperboloidModel.spatialCoordinate ha P.manifold chart hchart hs hproj)
  have hz (i : Fin (d + 1)) (q : Hyperboloid d (radiusValue c)) :
      (z i).val q = J.position q i := by
    exact Fin.cases (motive := fun i => (z i).val q = J.position q i) rfl (fun _ => rfl) i
  have hd (i : Fin (d + 1)) (X : Field P.manifold) (q : Hyperboloid d (radiusValue c)) :
      (act P.manifold X (z i)).val q = J.linear q (X.val q) i := by
    have he := HyperboloidModel.ambientDifferential_act ha P.manifold chart hchart hs hproj X q
    exact Fin.cases (motive := fun i => (act P.manifold X (z i)).val q = J.linear q (X.val q) i)
      (congrArg Prod.snd he).symm (fun t => (congrArg (fun x : Ambient d => x.1 t) he).symm) i
  obtain ⟨z', hz', hd'⟩ := transport_positions e J J' hj hp z hz hd
  have hr (q : Q) : Set.range (J'.linear q) = {x | ambientValue d c (J'.position q) x = 0} := by
    rw [hj, hp]
    obtain ⟨D, hD, _⟩ := Geo0702.Models.crossIsometry_differential e q
    have hsurj : Function.Surjective D.toLinearMap := D.surjective
    rw [← hD, LinearMap.coe_comp, hsurj.range_comp]
    exact hyperbolicCoordinates_range hc P C hC _
  obtain ⟨A, hA, hpos, hframe⟩ := radial_comparison hc.ne J' hK
    (fun x y => by simp only [ambient_apply]; exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (x i) (y i)])) hr z' hz' hd' R₁ R₂
  let L := splitCoordinates d
  let U := (L.symm.trans A).trans L
  have hLorentz (x y : Ambient d) : lorentz (U x) (U y) = lorentz x y := by
    change lorentz (L (A (L.symm x))) (L (A (L.symm y))) = _
    rw [hyperbolic_pairing hc, hA, ← hyperbolic_pairing hc]
    change lorentz (L (L.symm x)) (L (L.symm y)) = lorentz x y
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hs' (p : M) : U (e.homeomorph (R₁.map p)).val = (e.homeomorph (R₂.map p)).val := by
    have hx := hpos p
    rw [hp, hp] at hx
    change A (L.symm (e.homeomorph (R₁.map p)).val) = L.symm (e.homeomorph (R₂.map p)).val at hx
    change L (A (L.symm (e.homeomorph (R₁.map p)).val)) = _
    rw [hx, LinearEquiv.apply_symm_apply]
  have hsheet := preserves_future_sheet ha U hLorentz (e.homeomorph (R₁.map p₀))
    (by rw [hs']; exact (e.homeomorph (R₂.map p₀)).property)
  let I := hyperbolic_diffeomorph ha P U hsheet
  have hI (q : Hyperboloid d (radiusValue c)) : J.position (I.toEquiv q) = A (J.position q) + 0 := by
    change L.symm (L (A (L.symm q.val))) = A (L.symm q.val) + 0
    rw [LinearEquiv.symm_apply_apply, add_zero]
  exact conjugate_motion e J J' hj hp (fun x y hxy => Subtype.ext (L.symm.injective hxy))
    R₁ R₂ A 0 hA (fun p => (add_zero _).trans (hpos p)) hframe I hI
    (affine_differential J z hz hd A 0 I hI)

end Standard

theorem uniqueness : Specs.Geo0702.Immersion.C0610MarkedCongruence.Uniqueness.{u,v,w} := by
  intro n k M _ _ S ι F _ _ _ B g N c Q hd
  letI := Q.topology
  intro R₁ R₂
  rcases isEmpty_or_nonempty M with hempty | hM
  · let hs := SmoothManifolds.manifoldContDiff_id ⊤ _ Q.manifold.smoothStructure.property.1
    let I : Diffeomorph Q.manifold.smoothStructure.val Q.manifold.smoothStructure.val :=
      ⟨Equiv.refl _, hs, hs⟩
    refine ⟨I, ?_, (fun p => (hempty.false p).elim), fun p _ => (hempty.false p).elim⟩
    intro x v w
    change pairing Q.metric x (differential Q.manifold Q.manifold id hs x v)
      (differential Q.manifold Q.manifold id hs x w) = pairing Q.metric x v w
    have he := (SmoothManifolds.differential_exists Q.manifold Q.manifold id hs x).unique
      (differential_spec Q.manifold Q.manifold id hs x) (SmoothManifolds.differential_id Q.manifold x)
    rw [he]
    rfl
  let p₀ := Classical.choice hM
  rcases Q.standard with ⟨hzero, _⟩ | ⟨hpos, G, P, ⟨e⟩⟩ | ⟨hneg, T, j, hchart, hind, ⟨e⟩⟩
  · subst c
    obtain ⟨e⟩ := standard_euclidean_comparison hd Q
    exact flat_congruent Q.leviCivita e p₀ R₁ R₂
  · have hr : 1 / Real.sqrt c = radiusValue c := by rw [radiusValue, abs_of_pos hpos]
    revert e P
    rw [hr]
    intro P e
    exact spherical_congruent hpos P Q.leviCivita e R₁ R₂
  · have hr : 1 / Real.sqrt (-c) = radiusValue c := by rw [radiusValue, abs_of_neg hneg]
    revert e hind hchart j T
    rw [hr]
    intro T j hchart hind e
    let P := hyperboloidOfChart (radius_pos hneg.ne) T j hchart hind
    exact hyperbolic_congruent hneg P Q.leviCivita e p₀ R₁ R₂

end Geo0702.Immersion.C0610MarkedCongruence
