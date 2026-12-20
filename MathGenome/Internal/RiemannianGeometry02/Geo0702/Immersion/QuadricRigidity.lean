import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricRigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AugmentedConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperboloidModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Geo0702.QuadricRigidity

open SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
open SmoothManifolds.ModelData SmoothManifolds.MetricSplittingData SmoothManifolds.SectionExtensionData
open P202.MetricData P202.ConnectionData P202.HyperboloidData P202.GaussWeingartenData
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData (sumPairingValue)
open Specs.Geo0702.Immersion.QuadricRigidity

universe v w

section Radial

variable {K H : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup H] [Module ℝ H]

/-- Adjoining the position vector to its orthogonal hyperplane. -/
private def extendRadially (q : LinearMap.BilinForm ℝ H) (y : H) (c : ℝ)
    (hc : c ≠ 0) (hy : q y y = c⁻¹) (J : K →ₗ[ℝ] H)
    (hinj : Function.Injective J) (hrange : Set.range J = {z | q y z = 0}) :
    (K × ℝ) ≃ₗ[ℝ] H := by
  let L : K × ℝ →ₗ[ℝ] H :=
    J.comp (LinearMap.fst ℝ K ℝ) + (LinearMap.snd ℝ K ℝ).smulRight y
  have hL (x : K × ℝ) : L x = J x.1 + x.2 • y := rfl
  have hp (x : K) : q y (J x) = 0 := by
    have hm : J x ∈ Set.range J := ⟨x, rfl⟩
    rwa [hrange] at hm
  have hr (x : K × ℝ) : q y (L x) = x.2 * c⁻¹ := by
    rw [hL, map_add, map_smul, hp, hy, zero_add, smul_eq_mul]
  apply LinearEquiv.ofBijective L
  constructor
  · intro x z h
    have hb : x.2 = z.2 := by
      apply mul_right_cancel₀ (inv_ne_zero hc)
      rw [← hr, h, hr]
    apply Prod.ext _ hb
    apply hinj
    rw [hL, hL, hb] at h
    exact add_right_cancel h
  · intro z
    let a := c * q y z
    have hz : z - a • y ∈ Set.range J := by
      rw [hrange]
      change q y (z - a • y) = 0
      rw [map_sub, map_smul, hy, smul_eq_mul]
      dsimp [a]
      field_simp
      ring
    obtain ⟨x, hx⟩ := hz
    exact ⟨(x, a), by rw [hL, hx, sub_add_cancel]⟩

private theorem extendRadially_apply (q : LinearMap.BilinForm ℝ H) (y : H) (c : ℝ)
    (hc : c ≠ 0) (hy : q y y = c⁻¹) (J : K →ₗ[ℝ] H)
    (hinj : Function.Injective J) (hrange : Set.range J = {z | q y z = 0})
    (x : K × ℝ) :
    extendRadially q y c hc hy J hinj hrange x = J x.1 + x.2 • y := rfl

end Radial

section Realization

variable {n k : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {H : Type} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  {Q : Set H} {T : SmoothManifold (n + k) .euclidean Q} {h : RiemannianMetric T}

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

private theorem ambientFrame_apply (R : Realization g h N)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H) (p : M)
    (x : (TangentSpace S p × F p) × ℝ) :
    ambientFrame J R p x = J (R.map p) (tangentNormalEquiv R p x.1) + x.2 • (R.map p).val := by
  unfold ambientFrame
  rw [tangentNormalEquiv_apply]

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
    unfold pairing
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

private theorem ambientFrame_pointwise (q : LinearMap.BilinForm ℝ H)
    (hq : ∀ x y, q x y = q y x) (c : ℝ) (hc : c ≠ 0)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    (hJ : ∀ y, Function.Injective (J y) ∧ Set.range (J y) = {z | q y.val z = 0} ∧
      ∀ x z, q (J y x) (J y z) = pairing h y x z)
    (hy : ∀ y : Q, q y.val y.val = c⁻¹) (R : Realization g h N) (p : M) :
    (∃ L : ((TangentSpace S p × F p) × ℝ) ≃ₗ[ℝ] H, ⇑L = ambientFrame J R p) ∧
    ∀ x z, q (ambientFrame J R p x) (ambientFrame J R p z) =
      Specs.Geo0702.Immersion.AugmentedConnection.pairingValue (sumPairingValue g N p) c x z := by
  let y := R.map p
  obtain ⟨hinj, hrange, hmetric⟩ := hJ y
  let L : (TangentSpace T y × ℝ) ≃ₗ[ℝ] H :=
    extendRadially (K := TangentSpace T y) q y.val c hc (hy y) (J y) hinj hrange
  let e := tangentNormalEquiv R p
  let LH := (LinearEquiv.prodCongr e (LinearEquiv.refl ℝ ℝ)).trans L
  have hframe (x : (TangentSpace S p × F p) × ℝ) :
      ambientFrame J R p x = J y (e x.1) + x.2 • y.val := by
    unfold ambientFrame
    rw [tangentNormalEquiv_apply]
  refine ⟨⟨LH, funext fun x => ?_⟩, ?_⟩
  · rw [hframe]
    exact extendRadially_apply (K := TangentSpace T y) q y.val c hc (hy y) (J y) hinj hrange _
  · intro x z
    have ho (u : TangentSpace T y) : q y.val (J y u) = 0 := by
      have hm : J y u ∈ Set.range (J y) := ⟨u, rfl⟩
      rwa [hrange] at hm
    simp only [hframe, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    rw [hq (J y (e x.1)) y.val, ho, ho, hy, hmetric, tangentNormalEquiv_pairing]
    change _ = sumPairingValue g N p x.1 z.1 + c⁻¹ * (x.2 * z.2)
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    ring

end Realization

open P202.Geometry.HyperboloidModel hiding upperSheet in
/-- A Lorentz transformation preserving the time sign at one hyperboloid
point preserves it on the entire future sheet. -/
private theorem preserves_future_sheet {d : ℕ} {a : ℝ} (ha : 0 < a)
    (A : Ambient d ≃ₗ[ℝ] Ambient d)
    (hA : ∀ x y, P202.HyperboloidData.lorentz (A x) (A y) =
      P202.HyperboloidData.lorentz x y)
    (p : Hyperboloid d a) (hp : A p.val ∈ upperSheet d a) :
    ∀ z, A z ∈ upperSheet d a ↔ z ∈ upperSheet d a := by
  letI : ConnectedSpace (Hyperboloid d a) := (topology d a ha).1
  have forward (L : Ambient d ≃ₗ[ℝ] Ambient d)
      (hL : ∀ x, P202.HyperboloidData.lorentz (L x) (L x) =
        P202.HyperboloidData.lorentz x x)
      (o : Hyperboloid d a) (ho : L o.val ∈ upperSheet d a) (x : Hyperboloid d a) :
      L x.val ∈ upperSheet d a := by
    have hnorm (y : Hyperboloid d a) : P202.HyperboloidData.lorentz (L y.val) (L y.val) =
        -(a ^ 2) := (hL y.val).trans y.property.1
    refine ⟨hnorm x, ?_⟩
    by_contra! hx
    have hcont : Continuous (fun y : Hyperboloid d a => (L y.val).2) :=
      continuous_snd.comp (L.toContinuousLinearEquiv.continuous.comp continuous_subtype_val)
    obtain ⟨y, hy⟩ := intermediate_value_univ x o hcont ⟨hx, ho.2.le⟩
    have he := hnorm y
    change spatialDot (L y.val).1 (L y.val).1 - (L y.val).2 * (L y.val).2 = -(a ^ 2) at he
    change (L y.val).2 = 0 at hy
    rw [hy, zero_mul, sub_zero] at he
    exact (sq_pos_of_pos ha).not_ge (by linarith [spatialDot_self_nonneg (L y.val).1])
  intro z
  constructor
  · intro hz
    have hInv (x : Ambient d) : P202.HyperboloidData.lorentz (A.symm x) (A.symm x) =
        P202.HyperboloidData.lorentz x x := by
      simpa only [LinearEquiv.apply_symm_apply] using (hA (A.symm x) (A.symm x)).symm
    have ho : A.symm (A p.val) ∈ upperSheet d a := by simp
    have h := forward A.symm hInv ⟨A p.val, hp⟩ ho ⟨A z, hz⟩
    simpa only [LinearEquiv.symm_apply_apply] using h
  · intro hz
    exact forward A (fun x => hA x x) p hp ⟨z, hz⟩


section Adapted

open SmoothManifolds.BundleOperationsData
open P202.LeviCivitaData
open P202.Geometry
open Specs.Geo0702.Immersion.FundamentalData (SumBundle connectionFormulaValue thetaValue)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle adaptedFormulaValue)

variable {n k : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {H : Type} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  {Q : Set H} {T : SmoothManifold (n + k) .euclidean Q} {h : RiemannianMetric T}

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


end Adapted


section Parallel

variable {α : Type} [Fintype α] [DecidableEq α]
open SmoothManifolds.BundleOperationsData
open P202.LeviCivitaData P202.Geometry
open Specs.Geo0702.Immersion.FundamentalData (SumBundle connectionFormulaValue thetaValue)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle adaptedFormulaValue)
open scoped Topology

variable {n k : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {H : Type} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  {Q : Set H} {T : SmoothManifold (n + k) .euclidean Q} {h : RiemannianMetric T}

/-- Applying an ambient linear functional to a vector given by smooth
coordinates commutes with ordinary differentiation. -/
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

/-- Smoothness of the scalar coordinates of tangent sections along an immersion.
A section germ is a smooth linear combination of pulled back tangent fields. -/
private theorem along_coordinates
    (R : Realization g h N) (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    (L : H ≃ₗ[ℝ] (α → ℝ)) (z : α → GlobalSmooth T)
    (hz : ∀ i (Y : Field T) y, (act T Y (z i)).val y = L (J y (Y.val y)) i) :
    letI := (ambientBundle R.immersion).space.topology
    ∀ (s : Section (ambientBundle R.immersion).space.bundle) (i : α),
      ∃ b : GlobalSmooth S, ∀ p, b.val p = L (J (R.map p) (s.val p)) i := by
  classical
  let P := ambientBundle R.immersion
  letI := P.space.topology
  intro s i
  let f := fun p => L (J (R.map p) (s.val p)) i
  refine ⟨⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr ?_⟩, fun _ => rfl⟩
  intro p
  obtain ⟨b, e, he⟩ := PullbackConnections.section_germ_expansion
    (tangentBundle T) R.map R.immersion.smooth P s p
  let E := fun j => PullbackConnections.pullSection (tangentBundle T) R.map R.immersion.smooth P (e j)
  let a := fun j => PullbackConnections.pullScalar R.map R.immersion.smooth (act T (e j) (z i))
  let r : GlobalSmooth S := ∑ j, b j * a j
  have hr : r.val =ᶠ[𝓝 p] f := by
    filter_upwards [he] with y hy
    change s.val y = (∑ j, mulSection (b j) (E j)).val y at hy
    dsimp [f]
    rw [hy]
    simp only [r, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_mul,
      Pi.mul_apply, ConnectionForms.mulSection_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (a j).val y = (act T (e j) (z i)).val (R.map y) from rfl, hz]
    rfl
  exact SmoothManifolds.ScalarContDiffAt.congr
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S r.val).mp r.property p) hr

private theorem parallel_of_radial
    (q : LinearMap.BilinForm ℝ H) (hq : ∀ x y, q x y = q y x) (c : ℝ) (hc : c ≠ 0)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    (hJ : ∀ y, Function.Injective (J y) ∧ Set.range (J y) = {z | q y.val z = 0} ∧
      ∀ x z, q (J y x) (J y z) = pairing h y x z)
    (hy : ∀ y : Q, q y.val y.val = c⁻¹)
    (R : Realization g h N)
    (L : H ≃ₗ[ℝ] (α → ℝ)) (z : α → GlobalSmooth T)
    (hz : ∀ i y, (z i).val y = L y.val i)
    (hz' : ∀ i (Y : Field T) y, (act T Y (z i)).val y = L (J y (Y.val y)) i)
    (hradial :
      letI := (ambientBundle R.immersion).space.topology
      ∀ (s : Section (ambientBundle R.immersion).space.bundle) (X : Field S) p i,
        scalarDerivative S (fun x => L (J (R.map x) (s.val x)) i) p (X.val p) =
          L (J (R.map p) ((R.geometry.ambientConnection.cov X s).val p) +
            (-c * q (J (R.map p) (R.immersion.differential p (X.val p)))
              (J (R.map p) (s.val p))) • (R.map p).val) i) :
    ParallelFor c (fun x y => q x y) J R := by
  classical
  intro C hC V
  letI := V.space.topology
  intro D hD W
  letI := W.line.space.topology
  letI := W.sum.space.topology
  letI := (ambientBundle R.immersion).space.topology
  intro Dhat hDhat
  refine ⟨fun p => (ambientFrame_pointwise q hq c hc J hJ hy R p).1,
    fun p => (ambientFrame_pointwise q hq c hc J hJ hy R p).2, ?_⟩
  intro t ℓ
  let b := Geo0702.Immersion.AugmentedConnection.scalarPart W t
  let s := Geo0702.Immersion.AugmentedConnection.basePart W t
  have hrep : ∀ i, ∃ u : GlobalSmooth S, ∀ p, u.val p = L (ambientFrame J R p (t.val p)) i := by
    intro i
    let X : Field S := 0
    obtain ⟨l, hl, _⟩ := ambient_covariant R C hC V D hD s X
    obtain ⟨u, hu⟩ := along_coordinates R J L z hz' l i
    let a := PullbackConnections.pullScalar R.map R.immersion.smooth (z i)
    refine ⟨u + b * a, fun p => ?_⟩
    have hb : b.val p = (t.val p).2 := rfl
    change u.val p + b.val p * (z i).val (R.map p) = _
    rw [hu, hl, hz, hb]
    simp only [ambientFrame, tangentNormalEquiv_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  choose u hu using hrep
  apply combine_coordinates L ℓ u _ hu (fun X p => ambientFrame J R p ((Dhat.cov X t).val p))
  intro i X p
  obtain ⟨l, hl, hd⟩ := ambient_covariant R C hC V D hD s X
  obtain ⟨e, he⟩ := along_coordinates R J L z hz' l i
  let a := PullbackConnections.pullScalar R.map R.immersion.smooth (z i)
  have hue : u i = e + b * a := by
    apply Subtype.ext
    funext x
    have hb : b.val x = (t.val x).2 := rfl
    change (u i).val x = e.val x + b.val x * (z i).val (R.map x)
    rw [hu, he, hl, hz, hb]
    simp only [ambientFrame, tangentNormalEquiv_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hderiv := hradial l X p i
  rw [← funext he, ConnectionForms.scalarDerivative_global, hd, hl] at hderiv
  have hchain : (act S X a).val p =
      L (J (R.map p) (R.immersion.differential p (X.val p))) i := by
    rw [PullbackConnections.scalar_chain, immersion_differential_eq R p]
    obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective
      (tangentBundle T) (R.map p) (R.immersion.differential p (X.val p))
    change scalarDerivative T (z i).val (R.map p) (R.immersion.differential p (X.val p)) = _
    rw [← hY, ConnectionForms.scalarDerivative_global, hz']
  have htheta : tangentNormalEquiv R p (thetaValue (E := F) p (X.val p)) =
      R.immersion.differential p (X.val p) := by
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    rw [tangentNormalEquiv_apply]
    change _ + (R.normalIso.equiv p 0).val = _
    simp [thetaValue]
  have hpair := (tangentNormalEquiv_pairing R p (thetaValue (E := F) p (X.val p)) (s.val p))
  rw [htheta, ← (hJ (R.map p)).2.2] at hpair
  rw [hue, map_add, show (act S X e + act S X (b * a)).val p =
    (act S X e).val p + (act S X (b * a)).val p from rfl,
    PullbackConnections.act_mul_apply, hderiv, hpair, hchain,
    hDhat X s b t (fun _ => rfl), ambientFrame_apply]
  change _ = L (J (R.map p) (tangentNormalEquiv R p
      ((D.cov X s).val p + b.val p • thetaValue (E := F) p (X.val p))) +
    ((act S X b).val p -
      c * sumPairingValue g N p (thetaValue (E := F) p (X.val p)) (s.val p)) • (R.map p).val) i
  dsimp only [a]
  rw [show (PullbackConnections.pullScalar R.map R.immersion.smooth (z i)).val p =
    (z i).val (R.map p) from rfl, hz]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htheta]
  ring

end Parallel


section Models

open P202.Geometry P202.SpaceFormData
open Specs.Geo0702.Core.Models
open private sphereCoordinate sphereCoordinate_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative

private theorem radius_pos {c : ℝ} (hc : c ≠ 0) : 0 < radiusValue c :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc))

theorem spherical_parallel : SphericalParallel.{v,w} := by
  intro n k c _ hc A P M _ S ι F _ _ _ B g N R
  let d := n + k
  let q := innerₗ (E (d + 1))
  let L := WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)
  let J := sphericalDifferentialValue P
  have h₀ (p : Sphere d (radiusValue c)) : q p.val p.val = c⁻¹ := by
    change inner ℝ p.val p.val = c⁻¹
    simpa only [one_div] using (Geo0702.Models.sphericalQuadric d c hc p.val).mp p.property
  have hJ (y : Sphere d (radiusValue c)) :
      Function.Injective (J y) ∧ Set.range (J y) = {z | q y.val z = 0} ∧
        ∀ x z, q (J y x) (J y z) = pairing P.metric y x z := by
    obtain ⟨h₁, h₂, h₃⟩ := Geo0702.Models.sphericalDifferential_spec P y
    exact ⟨h₁, h₂, fun x z => (h₃ x z).symm⟩
  apply parallel_of_radial q (fun x y => real_inner_comm y x) c hc.ne' J hJ h₀ R L (sphereCoordinate P)
    (fun _ _ => rfl) (fun i Y y => sphereCoordinate_derivative P (radius_pos hc.ne') Y y i)
  let P' := ambientBundle R.immersion
  letI := P'.space.topology
  intro s X p i
  have he := LeviCivita.uniqueness P.metric _ _ R.geometry.isAmbientLeviCivita P.leviCivita
  have hpb := R.geometry.isPullback
  rw [he] at hpb
  have hw := (Geo0702.QuadricDerivative.spherical_formula hc P R.map R.immersion.smooth P'
    R.geometry.ambientConnection hpb X s p).1
  have hw' := congrArg (fun z : E (d + 1) => z i) hw
  rw [immersion_differential_eq R p] at hw'
  exact hw'

private def hyperbolicCoordinates (d : ℕ) : Ambient d ≃ₗ[ℝ] (Option (Fin d) → ℝ) :=
  (LinearEquiv.prodComm ℝ (Fin d → ℝ) ℝ).trans (LinearEquiv.piOptionEquivProd (M := fun _ : Option (Fin d) => ℝ) ℝ).symm

theorem hyperbolic_parallel : HyperbolicParallel.{v,w} := by
  intro n k c _ hc P M _ S ι F _ _ _ B g N R
  let d := n + k
  let J := hyperboloidDifferentialValue P.manifold
  let q : LinearMap.BilinForm ℝ (Ambient d) := HyperboloidModel.lorentzBilinear
  let L := hyperbolicCoordinates d
  have h₀ (p : Hyperboloid d (radiusValue c)) : q p.val p.val = c⁻¹ := by
    change lorentz p.val p.val = c⁻¹
    simpa only [one_div] using ((Geo0702.Models.futureQuadric d c hc p.val).mp p.property).1
  have hJ (y : Hyperboloid d (radiusValue c)) :
      Function.Injective (J y) ∧ Set.range (J y) = {z | q y.val z = 0} ∧
        ∀ x z, q (J y x) (J y z) = pairing P.metric y x z :=
    ⟨(P.tangent y).1, (P.tangent y).2, fun x z => (P.induced y x z).symm⟩
  obtain ⟨chart, hchart, hs, _, hproj⟩ := P.chart
  have ha := radius_pos hc.ne
  let z : Option (Fin d) → GlobalSmooth P.manifold := fun i =>
    i.elim (HyperboloidModel.timeCoordinate ha P.manifold chart hchart hs hproj)
      (HyperboloidModel.spatialCoordinate ha P.manifold chart hchart hs hproj)
  have hz (i : Option (Fin d)) (p : Hyperboloid d (radiusValue c)) : (z i).val p = L p.val i := by
    cases i <;> rfl
  have hd (i : Option (Fin d)) (Y : Field P.manifold) (p : Hyperboloid d (radiusValue c)) :
      (act P.manifold Y (z i)).val p = L (J p (Y.val p)) i := by
    have he := HyperboloidModel.ambientDifferential_act ha P.manifold chart hchart hs hproj Y p
    cases i with
    | none => exact (congrArg Prod.snd he).symm
    | some j => exact (congrArg (fun x : Ambient d => x.1 j) he).symm
  apply parallel_of_radial q HyperboloidModel.lorentz_comm c hc.ne J hJ h₀ R L z hz hd
  let P' := ambientBundle R.immersion
  letI := P'.space.topology
  intro s X p i
  have hw := (Geo0702.QuadricDerivative.hyperbolic_formula hc P R.geometry.ambientLeviCivita
    R.geometry.isAmbientLeviCivita R.map R.immersion.smooth P'
    R.geometry.ambientConnection R.geometry.isPullback X s p).1
  rw [immersion_differential_eq R p] at hw
  cases i with
  | none => exact congrArg Prod.snd hw
  | some j => exact congrArg (fun x : Ambient d => x.1 j) hw

end Models


section Change

open SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open P202.Geometry
open Specs.Geo0702.Immersion.FundamentalData (SumBundle)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle)
open scoped Topology

variable {n r : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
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


section Restriction

open SmoothManifolds.MapData
open P202.Geometry
open Specs.Geo0702.Immersion.FundamentalData (SumBundle)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle)

variable {n k : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {H : Type} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  {Q : Set H} {T : SmoothManifold (n + k) .euclidean Q} {h : RiemannianMetric T}

/-- Differentiate the equality of flat position functions for the restriction
of an ambient linear equivalence. -/
private theorem restricted_differential
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    {α : Type} [Fintype α] [DecidableEq α] (L : H ≃ₗ[ℝ] (α → ℝ))
    (z : α → GlobalSmooth T) (hz : ∀ i y, (z i).val y = L y.val i)
    (hz' : ∀ i (Y : Field T) y, (act T Y (z i)).val y = L (J y (Y.val y)) i)
    (A : H ≃ₗ[ℝ] H) (I : Diffeomorph T.smoothStructure.val T.smoothStructure.val)
    (hI : ∀ y, (I.toEquiv y).val = A y.val) (y : Q) (x : TangentSpace T y) :
    J (I.toEquiv y) (differential T T I.toEquiv I.contDiff_toFun y x) = A (J y x) := by
  apply L.injective
  funext j
  let ℓ := (LinearMap.proj j).comp L.toLinearMap
  obtain ⟨b, hb, hd⟩ :=
    combine_coordinates L (ℓ.comp A.toLinearMap) z Subtype.val hz
      (fun X p => J p (X.val p)) hz'
  have heb : PullbackConnections.pullScalar I.toEquiv I.contDiff_toFun (z j) = b := by
    apply Subtype.ext
    funext p
    change (z j).val (I.toEquiv p) = b.val p
    rw [hz, hI, hb]
    rfl
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) y x
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) (I.toEquiv y)
    (differential T T I.toEquiv I.contDiff_toFun y x)
  have hc := PullbackConnections.scalar_chain I.toEquiv I.contDiff_toFun (z j) X y
  rw [heb, hd, hX, ← hY, ConnectionForms.scalarDerivative_global, hz', hY] at hc
  exact hc.symm

private theorem rigidity_of_parallel [PreconnectedSpace M] {c : ℝ}
    (q : H → H → ℝ) (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    (hJ : ∀ y, Function.Injective (J y))
    (hmetric : ∀ y x z, q (J y x) (J y z) = pairing h y x z)
    (L : H ≃ₗ[ℝ] Euclidean (n + k + 1))
    (R₁ R₂ : Realization g h N) (h₁ : ParallelFor c q J R₁) (h₂ : ParallelFor c q J R₂)
    (hsheet : ∀ (A : H ≃ₗ[ℝ] H), (∀ x y, q (A x) (A y) = q x y) →
      (IsEmpty M → A = LinearEquiv.refl ℝ H) →
      (∀ p, A (R₁.map p).val = (R₂.map p).val) →
      ∀ z, A z ∈ Q ↔ z ∈ Q)
    (hrestrict : ∀ (A : H ≃ₗ[ℝ] H), (∀ x y, q (A x) (A y) = q x y) →
      (∀ z, A z ∈ Q ↔ z ∈ Q) →
      ∃ I : Diffeomorph T.smoothStructure.val T.smoothStructure.val,
        (∀ y, (I.toEquiv y).val = A y.val) ∧
        ∀ y x, J (I.toEquiv y) (differential T T I.toEquiv I.contDiff_toFun y x) = A (J y x)) :
    RigidityFor q J R₁ R₂ := by
  classical
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  let V := Geo0702.Immersion.FundamentalData.sumBundle B
  letI := V.space.topology
  let D := Geo0702.Immersion.FundamentalData.adaptedConnection V g C N
  have hD := Geo0702.Immersion.FundamentalData.adaptedConnection_formula V g C N
  let W := Geo0702.Immersion.AugmentedConnection.bundle V.space.bundle
  letI := W.line.space.topology
  letI := W.sum.space.topology
  let Dhat := Geo0702.Immersion.AugmentedConnection.adaptedAugmentedConnection V g N W D c
  have hDhat := Geo0702.Immersion.AugmentedConnection.adaptedAugmentedConnection_formula V g N W D c
  obtain ⟨e₁, hf₁⟩ := Classical.skolem.mp (h₁ C hC V D hD W Dhat hDhat).1
  obtain ⟨e₂, hf₂⟩ := Classical.skolem.mp (h₂ C hC V D hD W Dhat hDhat).1
  have hm₁ := (h₁ C hC V D hD W Dhat hDhat).2.1
  have hm₂ := (h₂ C hC V D hD W Dhat hDhat).2.1
  have hp₁ := (h₁ C hC V D hD W Dhat hDhat).2.2
  have hp₂ := (h₂ C hC V D hD W Dhat hDhat).2.2
  simp only [← hf₁] at hm₁ hp₁
  simp only [← hf₂] at hm₂ hp₂
  obtain ⟨A, hA, hEmpty, hEq⟩ := constant_transition Dhat L e₁ e₂ q
    (fun p x y => (hm₁ p x y).trans (hm₂ p x y).symm) hp₁ hp₂
  have heq (p z) : A (ambientFrame J R₁ p z) = ambientFrame J R₂ p z := by
    simpa only [hf₁, hf₂] using hEq p z
  have hp (p : M) : A (R₁.map p).val = (R₂.map p).val := by
    simpa [ambientFrame] using heq p (0, 1)
  have hQ := hsheet A hA hEmpty hp
  obtain ⟨I, hI, hdiff⟩ := hrestrict A hA hQ
  have hIso : Specs.Geo0702.Core.Metric.isometryValue h h I := by
    intro y x z
    rw [← hmetric, hdiff, hdiff, hA, hmetric]
  have he (p : M) : I.toEquiv (R₁.map p) = R₂.map p :=
    Subtype.ext ((hI _).trans (hp p))
  refine ⟨A, hA, hQ, hEmpty, heq, I, hIso, hI, he, ?_⟩
  letI := (normalSpace R₁.immersion R₁.geometry.ambientMetric R₁.geometry.splitting).topology
  letI := (normalSpace R₂.immersion R₂.geometry.ambientMetric R₂.geometry.splitting).topology
  intro p ξ
  apply hJ (R₂.map p)
  have hcast {u v : Q} (h : u = v) (t : TangentSpace T u) :
      J v (cast (congrArg (TangentSpace T) h) t) = J u t := by
    cases h
    rfl
  rw [hcast (he p), hdiff]
  simpa [ambientFrame] using heq p ((0, ξ), 0)

/-- The ambient linear comparison supplies the congruence of realizations
used in the fundamental theorem of submanifolds. -/
theorem congruent_of_rigidity (q : H → H → ℝ)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    {R₁ R₂ : Realization g h N} (hr : RigidityFor q J R₁ R₂) : Congruent R₁ R₂ := by
  obtain ⟨_, _, _, _, _, I, hi, _, he, hn⟩ := hr
  exact ⟨I, hi, he, hn⟩

end Restriction

section ModelsRigidity

open SmoothManifolds.MapData
open P202.Geometry P202.SpaceFormData
open Specs.Geo0702.Core.Models
open private sphereCoordinate sphereCoordinate_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative

theorem spherical_rigidity : SphericalRigidity.{v,w} := by
  intro n k c hn hc E₀ P M _ _ S ι F _ _ _ B g N R₁ R₂
  let d := n + k
  let J := sphericalDifferentialValue P
  let L := WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)
  refine rigidity_of_parallel (inner ℝ) J
    (fun y => (Geo0702.Models.sphericalDifferential_spec P y).1)
    (fun y x z => ((Geo0702.Models.sphericalDifferential_spec P y).2.2 x z).symm)
    L R₁ R₂ (spherical_parallel hn hc P R₁) (spherical_parallel hn hc P R₂) ?_ ?_
  · intro A hA _ _ z
    rw [Geo0702.Models.sphericalQuadric d c hc, Geo0702.Models.sphericalQuadric d c hc, hA]
  · intro A hA _
    let U : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1) :=
      { toLinearEquiv := A
        norm_map' := fun x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          simpa only [real_inner_self_eq_norm_sq] using hA x x) }
    let hf := ModelPolarDomains.euclidean_contDiff_smooth E₀ E₀ U U.toContinuousLinearEquiv.contDiff
    let hi := ModelPolarDomains.euclidean_contDiff_smooth E₀ E₀ U.symm U.symm.toContinuousLinearEquiv.contDiff
    let I := ModelPolarDomains.sphereOrthogonalDiffeomorph P U hf hi
    refine ⟨I, fun _ => rfl, restricted_differential J L (sphereCoordinate P)
      (fun _ _ => rfl) (fun i Y y => sphereCoordinate_derivative P (radius_pos hc.ne') Y y i)
      A I (fun _ => rfl)⟩

private def restrictEquiv {H : Type} [AddCommGroup H] [Module ℝ H] {Q : Set H}
    (A : H ≃ₗ[ℝ] H) (hA : ∀ z, A z ∈ Q ↔ z ∈ Q) : Q ≃ Q where
  toFun y := ⟨A y.val, (hA y.val).mpr y.property⟩
  invFun y := ⟨A.symm y.val, (hA (A.symm y.val)).mp (by simp)⟩
  left_inv y := Subtype.ext (A.symm_apply_apply y.val)
  right_inv y := Subtype.ext (A.apply_symm_apply y.val)

private theorem hyperbolic_restriction_smooth {d : ℕ} {a : ℝ} (ha : 0 < a)
    (P : HyperboloidModel d a) (A : Ambient d ≃ₗ[ℝ] Ambient d)
    (hA : ∀ z, A z ∈ upperSheet d a ↔ z ∈ upperSheet d a) :
    IsSmoothMap P.manifold P.manifold (restrictEquiv A hA) := by
  obtain ⟨chart, hc, hs, _, hp⟩ := P.chart
  intro p
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    P.manifold.smoothStructure.property.1 P.manifold.smoothStructure.property.1 _ p).mpr
  have hcont : Continuous (restrictEquiv A hA) :=
    (A.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hcont.continuousAt, chart, hc, chart, hc, hs ▸ Set.mem_univ _, hs ▸ Set.mem_univ _, ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    fun x => (A (graphPoint a x)).1, ?_, Filter.Eventually.of_forall fun y => ?_⟩
  · exact (A.toContinuousLinearEquiv.contDiff.comp (HyperboloidModel.graph_smooth d a ha)).fst.contDiffOn
  · change (A (graphPoint a (chart y).val)).1 = (chart (restrictEquiv A hA y)).val
    rw [hp, hp, show graphPoint a y.val.1 = y.val from HyperboloidModel.graphPoint_projection y]
    rfl

private def hyperbolic_diffeomorph {d : ℕ} {a : ℝ} (ha : 0 < a)
    (P : HyperboloidModel d a) (A : Ambient d ≃ₗ[ℝ] Ambient d)
    (hA : ∀ z, A z ∈ upperSheet d a ↔ z ∈ upperSheet d a) :
    Diffeomorph P.manifold.smoothStructure.val P.manifold.smoothStructure.val where
  toEquiv := restrictEquiv A hA
  contDiff_toFun := hyperbolic_restriction_smooth ha P A hA
  contDiff_invFun := by
    have hInv (z : Ambient d) : A.symm z ∈ upperSheet d a ↔ z ∈ upperSheet d a := by
      simpa using (hA (A.symm z)).symm
    exact hyperbolic_restriction_smooth ha P A.symm hInv

theorem hyperbolic_rigidity : HyperbolicRigidity.{v,w} := by
  intro n k c hn hc P M _ _ S ι F _ _ _ B g N R₁ R₂
  let d := n + k
  let J := hyperboloidDifferentialValue P.manifold
  let L := hyperbolicCoordinates d
  let L' := L.trans (LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin d) => ℝ) (finSuccEquiv d)).symm
  refine rigidity_of_parallel lorentz J (fun y => (P.tangent y).1)
    (fun y x z => (P.induced y x z).symm) L' R₁ R₂
    (hyperbolic_parallel hn hc P R₁) (hyperbolic_parallel hn hc P R₂) ?_ ?_
  · intro A hA hEmpty hpos
    cases isEmpty_or_nonempty M with
    | inl hempty => rw [hEmpty hempty]; exact fun _ => Iff.rfl
    | inr hnonempty =>
      let p := Classical.choice hnonempty
      apply preserves_future_sheet (radius_pos hc.ne) A hA (R₁.map p)
      rw [hpos]
      exact (R₂.map p).property
  · intro A _ hA
    have ha := radius_pos hc.ne
    let I := hyperbolic_diffeomorph ha P A hA
    obtain ⟨chart, hchart, hs, _, hproj⟩ := P.chart
    let z : Option (Fin d) → GlobalSmooth P.manifold := fun i =>
      i.elim (HyperboloidModel.timeCoordinate ha P.manifold chart hchart hs hproj)
        (HyperboloidModel.spatialCoordinate ha P.manifold chart hchart hs hproj)
    have hz (i : Option (Fin d)) (p : Hyperboloid d (radiusValue c)) : (z i).val p = L p.val i := by
      cases i <;> rfl
    have hd (i : Option (Fin d)) (Y : Field P.manifold) (p : Hyperboloid d (radiusValue c)) :
        (act P.manifold Y (z i)).val p = L (J p (Y.val p)) i := by
      have he := HyperboloidModel.ambientDifferential_act ha P.manifold chart hchart hs hproj Y p
      cases i with
      | none => exact (congrArg Prod.snd he).symm
      | some j => exact (congrArg (fun x : Ambient d => x.1 j) he).symm
    exact ⟨I, fun _ => rfl, restricted_differential J L z hz hd A I (fun _ => rfl)⟩

end ModelsRigidity

end Geo0702.QuadricRigidity
