import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanFlats
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FlatGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanMetric
open Set Filter Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace GeoEleven.D01.CartanFlats

open Specs.GeoEleven
open Specs.GeoEleven.D01 AutomorphismLie CartanData AdjointPolar
open InvariantTensors RiemannianDefs NomizuConstruction ReductiveTensors GlobalSymmetryDefs AffineDefs LeviCivitaBasic
open GeodesicBasic GeodesicDefs CurvatureDefs LengthDistance TotallyGeodesicCurvature

open private exp_eq_of_endpoint from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FlatGeometry

open private affineGeodesic from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

private theorem commutes_of_flat_tangent
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {P : Submodule ℝ L}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup V] [Module ℝ V]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {o : N} (e : P ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) o)
    (g : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (R : CurvatureTensorData (M := N) 𝓘(ℝ, F))
    (A : V →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) o)
    (hflat : ∀ v w : V, R.val o (A v) (A w) (A w) = 0)
    (hcurv : ∀ x y : P, curvatureFormValue g R o (e x) (e y) (e y) (e x) =
      killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆)
    (hzero : ∀ x y : P, killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆ = 0 ↔
      ⁅x.val, y.val⁆ = 0) :
    ∀ x y : (LinearMap.range A).comap e.toLinearMap, ⁅x.val.val, y.val.val⁆ = 0 := by
  intro x y
  obtain ⟨v, hv⟩ := x.property
  obtain ⟨w, hw⟩ := y.property
  change A v = e x.val at hv
  change A w = e y.val at hw
  apply (hzero x.val y.val).mp
  rw [← hcurv, ← hv, ← hw]
  simp [curvatureFormValue, hflat]

private theorem classifyFlat
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {P : Submodule ℝ L}
    {D F : Type*} {M N : Type v}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (g : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (C : AffineConnectionValue (M := N) 𝓘(ℝ, F))
    (R : CurvatureTensorData (M := N) 𝓘(ℝ, F))
    (hC : IsLeviCivitaValue g C) (hR : RepresentsAffineCurvatureValue C R)
    (hcomplete : completeDef g)
    (o : N) (e : P ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) o) (f : P → N)
    (hExp : ∀ x, GeodesicExponentialAtValue C o (e x) (f x))
    (hcurv : ∀ x y : P, curvatureFormValue g R o (e x) (e y) (e y) (e x) =
      killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆)
    (hzero : ∀ x y : P, killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆ = 0 ↔
      ⁅x.val, y.val⁆ = 0)
    (i : M → N) (hi : SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, F) i)
    (gi : RiemannianMetricData (M := M) 𝓘(ℝ, D))
    (Ci : AffineConnectionValue (M := M) 𝓘(ℝ, D))
    (Ri : CurvatureTensorData (M := M) 𝓘(ℝ, D))
    (hmetric : ∀ x v w, gi.inner x v w =
      g.inner (i x) (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) i x w))
    (hCi : IsLeviCivitaValue gi Ci) (hRi : RepresentsAffineCurvatureValue Ci Ri)
    (hcompletei : completeDef gi) (hflati : IsFlatValue Ri)
    (hTG : TotallyGeodesicValue Ci C i) (p : M) (hp : i p = o) :
    ∃ b : Submodule ℝ P, (∀ x y : b, ⁅x.val.val, y.val.val⁆ = 0) ∧
      b.map e.toLinearMap = LinearMap.range (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) i p).toLinearMap ∧
      range i = range (fun x : b => f x.val) := by
  subst o
  let A := (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) i p).toLinearMap
  let T := LinearMap.range A
  let b := T.comap e.toLinearMap
  have ht : ∀ v w, R.val (i p) (A v) (A w) (A w) = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
      GeoEleven.TotallyGeodesicCurvature.immersion gi g Ci C hCi hC i hi.1.1 hi.1.2 hmetric
    intro v w
    have hval := (h hTG Ri R hRi hR p v w w).symm
    rw [hflati p, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero] at hval
    exact hval
  refine ⟨b, commutes_of_flat_tangent e g R A ht hcurv hzero, ?_, ?_⟩
  · exact Submodule.map_comap_eq_of_surjective e.surjective T
  obtain ⟨hdom, hrange⟩ := GeoEleven.FlatGeometry.range_eq_exp_tangent gi g Ci C hCi hC
    hcompletei hcomplete i hi hmetric hTG p
  rw [hrange]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    let x : b := ⟨e.symm w.val, by
      change e (e.symm w.val) ∈ T
      simpa only [e.apply_symm_apply] using w.property⟩
    refine ⟨x, ?_⟩
    have hx : e x.val = w.val := e.apply_symm_apply _
    have h := hExp x.val
    rw [hx] at h
    exact (exp_eq_of_endpoint C (i p) ⟨w, hdom w⟩ h).symm
  · rintro ⟨x, rfl⟩
    let w : T := ⟨e x.val, x.property⟩
    exact ⟨w, exp_eq_of_endpoint C (i p) ⟨w, hdom w⟩ (hExp x.val)⟩

section Exponential

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G
local instance : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
local notation "expG" => Specs.GeoEleven.Exponential.expValue (E := E) (G := G)
local notation "adG" => Specs.GeoEleven.AdExp.adOperatorValue (E := E) (G := G)

private theorem adjoint_exp_add (x y : L) (hxy : ⁅x, y⁆ = 0) :
    Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (expG (x + y)) =
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (expG x) *
        Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (expG y) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hadd : adG (x + y) = adG x + adG y := by
    ext z
    exact add_lie x y (show L from z)
  have hc : Commute (adG x) (adG y) := by
    show adG x * adG y = adG y * adG x
    ext z
    let w : L := z
    change ⁅x, ⁅y, w⁆⁆ = ⁅y, ⁅x, w⁆⁆
    simpa only [hxy, zero_lie, zero_add] using (leibniz_lie x y w)
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [GeoEleven.adjoint_exp, GeoEleven.adjoint_exp, GeoEleven.adjoint_exp, hadd,
    NormedSpace.exp_add_of_commute hc]

private theorem coset_eq_of_map_eq {H : Type*} [Group H] (a : G →* H) (K : Subgroup H)
    {g h : G} (ha : a g = a h) :
    (QuotientGroup.mk g : G ⧸ K.comap a) = QuotientGroup.mk h := by
  apply Quotient.sound
  change QuotientGroup.leftRel (K.comap a) g h
  rw [QuotientGroup.leftRel_apply]
  change a (g⁻¹ * h) ∈ K
  rw [map_mul, map_inv, ha, inv_mul_cancel]
  exact K.one_mem

end Exponential

private theorem exponentialRestriction_embedding
    {P F N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (polar : P ≃ₘ⟮𝓘(ℝ, P), 𝓘(ℝ, F)⟯ N) (b : Submodule ℝ P) :
    SmoothEmbedding 𝓘(ℝ, b) 𝓘(ℝ, F) (fun x : b => polar x.val) := by
  let B : b →L[ℝ] P := b.subtypeL
  change SmoothEmbedding 𝓘(ℝ, b) 𝓘(ℝ, F) (polar ∘ B)
  have hB : ContMDiff 𝓘(ℝ, b) 𝓘(ℝ, P) ∞ B := B.contDiff.contMDiff
  refine ⟨⟨polar.contMDiff.comp hB, ?_⟩, polar.toHomeomorph.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal⟩
  intro x
  rw [mfderiv_comp x (polar.mdifferentiable (by simp) (B x))
    (hB.mdifferentiableAt (by simp)), B.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact ((polar.mfderivToContinuousLinearEquiv (by simp) (B x)).injective).comp
    Subtype.val_injective

section ConstantMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "IV" => 𝓘(ℝ,V)

private def constantMetric (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (hpos : ∀ x ≠ 0, 0 < B x x) :
    RiemannianMetricData (M := V) IV where
  inner := fun _ => B
  symm := fun _ => hB
  pos := fun _ => hpos
  smooth := by
    intro p
    have h : TangentBilinearForm.inFrame (I := IV) (fun _ => B) p = fun _ => B := by
      funext q
      ext x y
      simp [TangentBilinearForm.inFrame, pullbackBilinear,
        ContinuousLinearMap.one_def]
    rw [h]
    exact contMDiffAt_const

private theorem constantMetric_symmetric (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (hpos : ∀ x ≠ 0, 0 < B x x) :
    IsGloballySymmetricValue (constantMetric B hB hpos) := by
  intro p
  let r : V ≃ₘ^∞⟮IV, IV⟯ V :=
    { toFun := fun x => (p + p) - x
      invFun := fun x => (p + p) - x
      left_inv := fun x => by simp [sub_sub_cancel]
      right_inv := fun x => by simp [sub_sub_cancel]
      contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff }
  have hdr (x : V) : mfderiv IV IV r x = -ContinuousLinearMap.id ℝ V := by
    change mfderiv IV IV ((fun _ : V => p + p) - id) x = _
    simpa using ((hasFDerivAt_const (p + p) x).sub (hasFDerivAt_id x)).hasMFDerivAt.mfderiv
  have hiso : pullbackTangentFormValue (I := IV) (J := IV) r (constantMetric B hB hpos).inner =
      (constantMetric B hB hpos).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change B (mfderiv IV IV r x v) (mfderiv IV IV r x w) = B v w
    rw [hdr]
    change B (-v) (-w) = B v w
    simp
  refine ⟨⟨r, hiso⟩, ?_⟩
  have hp : r p = p := by change p + p - p = p; abel
  refine ⟨hp, ?_⟩
  change cast (congrArg (fun q : V => TangentSpace IV p →L[ℝ] TangentSpace IV q) hp)
    (mfderiv IV IV r p) = _
  rw [hdr]
  rfl

private def constantField (v : V) : SmoothVectorFieldValue (M := V) IV :=
  ⟨fun _ => v, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

variable [FiniteDimensional ℝ V]

private theorem const_bracket (v w : V) :
    smoothFieldBracketValue (constantField v) (constantField w) = 0 := by
  ext x
  change VectorField.mlieBracket IV (fun _ => v) (fun _ => w) x = 0
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  simp [VectorField.lieBracketWithin]

private theorem const_cov (B : V →L[ℝ] V →L[ℝ] ℝ)
    {hB hpos} {C : AffineConnectionValue (M := V) IV}
    (hC : IsLeviCivitaValue (constantMetric B hB hpos) C) (v w : V) :
    C.cov (constantField v) (constantField w) = 0 := by
  ext x
  let z : V := C.cov (constantField v) (constantField w) x
  have hk := GeoEleven.LeviCivitaBasic.koszulFormula (constantMetric B hB hpos) C hC
    (constantField v) (constantField w) (constantField z) x
  simp only [const_bracket, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero]
    at hk
  change 2 * B z z =
    (show ℝ from (mfderiv IV 𝓘(ℝ) (fun _ => B w z) x) v) +
    (show ℝ from (mfderiv IV 𝓘(ℝ) (fun _ => B z v) x) w) -
    (show ℝ from (mfderiv IV 𝓘(ℝ) (fun _ => B v w) x) z) - 0 + 0 + 0 at hk
  simp [mfderiv_const] at hk
  change z = 0
  by_contra hz
  linarith [hpos z hz]

private theorem constantMetric_flat (B : V →L[ℝ] V →L[ℝ] ℝ)
    {hB hpos} {C : AffineConnectionValue (M := V) IV}
    (hC : IsLeviCivitaValue (constantMetric B hB hpos) C)
    (R : CurvatureTensorData (M := V) IV) (hR : RepresentsAffineCurvatureValue C R) :
    IsFlatValue R := by
  intro p
  ext x y z
  have h := hR (constantField x) (constantField y) (constantField z) p
  change R.val p x y z = 0
  rw [show R.val p x y z = affineCurvatureValue C (constantField x) (constantField y)
    (constantField z) p from h]
  simp [affineCurvatureValue, const_cov B hC, const_bracket]

private theorem affineLine_geodesic (B : V →L[ℝ] V →L[ℝ] ℝ)
    {hB hpos} {C : AffineConnectionValue (M := V) IV}
    (hC : IsLeviCivitaValue (constantMetric B hB hpos) C) (x v : V) :
    IsGeodesicOnValue C (fun t : ℝ => x + t • v) (fun _ => v) univ := by
  let basis := Module.finBasis ℝ V
  let b := fun j : Fin (Module.finrank ℝ V) => constantField (basis j)
  have hb : IsSmoothTangentFrameOnValue b (univ : Set V) := by
    refine ⟨fun _ => basis.linearIndependent, fun _ => basis.span_eq.ge,
      fun j => (b j).contMDiff.contMDiffOn⟩
  have hv (t : ℝ) : HasCurveVelocityWithinAtValue (I := IV) (fun r : ℝ => x + r • v) univ t v := by
    let A := ContinuousLinearMap.toSpanSingleton ℝ v
    have ha : HasFDerivAt (fun r : ℝ => x + r • v) A t := A.hasFDerivAt.const_add x
    exact ⟨A, ha.hasMFDerivAt.hasMFDerivWithinAt, one_smul ℝ v⟩
  refine ⟨fun t _ => hv t, fun t _ => ?_⟩
  refine ⟨v, hv t, univ, b, hb, isOpen_univ, mem_univ _, fun _ => 0, ?_, ?_⟩
  · intro j
    have hcoeff (q : V) : hb.coeff j q v = basis.repr v j := by
      have he : hb.toBasisAt (mem_univ q) = basis := by
        apply DFunLike.coe_injective
        funext k
        exact hb.toBasisAt_coe (mem_univ q) k
      have hc := hb.coeff_apply_of_mem (mem_univ q)
        (fun q : V => (show TangentSpace IV q from v)) j
      rw [he] at hc
      exact hc
    simp only [hcoeff]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  · simp [frameDerivativeValue, b, const_cov B hC]

end ConstantMetric

section Germs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IV" => 𝓘(ℝ, V)

private theorem geodesic_line_germ
    {C : AffineConnectionValue (M := V) IV}
    (hline : ∀ x v : V, IsGeodesicOnValue C (fun r : ℝ => x + r • v) (fun _ => v) univ)
    {γ : ℝ → V} {U : ∀ t, TangentSpace IV (γ t)} {s : Set ℝ}
    (hs : IsOpen s) (h : IsGeodesicOnValue C γ U s) {t : ℝ} (ht : t ∈ s) :
    ∀ᶠ r in 𝓝 t, γ r = (γ t - t • (show V from U t)) + r • (show V from U t) ∧ (show V from U r) = U t := by
  let A := TangentBundle IV V
  let w : A := ⟨γ t, U t⟩
  let q : ℝ → A := fun r => ⟨γ (t + 1 * r), U (t + 1 * r)⟩
  let l : ℝ → A := fun r => ⟨γ t + r • (show V from U t), U t⟩
  let S := (fun r : ℝ => t + r) ⁻¹' s
  have hS : IsOpen S := hs.preimage (continuous_const.add continuous_id)
  have hS0 : (0 : ℝ) ∈ S := by simpa [S]
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hS 0 hS0
  let T : D13Unified.OpenTimeInterval :=
    { carrier := Metric.ball 0 ε
      nonempty := ⟨0, Metric.mem_ball_self hε⟩
      isOpen := Metric.isOpen_ball
      ordConnected := (convex_ball 0 ε).ordConnected }
  let univT : D13Unified.OpenTimeInterval :=
    { carrier := univ
      nonempty := univ_nonempty
      isOpen := isOpen_univ
      ordConnected := ordConnected_univ }
  have hq : IsGeodesicOnValue C (fun r => (q r).proj) (fun r => (q r).2) T.carrier := by
    have hh := affineGeodesic (d := t) (k := 1) (K := T.carrier) h
      (by intro r hr; simpa [S] using hεS hr)
    simpa only [one_smul] using hh
  obtain ⟨family, hfam, _⟩ := GeoEleven.GeodesicBasic.family_exists C
  have hq' := (hfam w).2.2.2 T q (Metric.mem_ball_self hε) (by change (⟨γ (t + 1 * 0), U (t + 1 * 0)⟩ : A) = ⟨γ t, U t⟩; rw [mul_zero, add_zero]) hq
  have hl' := (hfam w).2.2.2 univT l (mem_univ _) (by simp [l, w]) (hline (γ t) (U t))
  have hE : ∀ᶠ r in 𝓝 t, r - t ∈ T.carrier := by
    have hh : IsOpen {r : ℝ | r - t ∈ T.carrier} := T.isOpen.preimage (continuous_id.sub continuous_const)
    apply hh.mem_nhds
    change t - t ∈ T.carrier
    rw [sub_self]
    exact Metric.mem_ball_self hε
  filter_upwards [hE] with r hr
  have hr' := (hq'.2 hr).symm.trans (hl'.2 (mem_univ (r-t)))
  have hproj := congrArg Bundle.TotalSpace.proj hr'
  have hsnd := congrArg (fun x : A => (show V from x.2)) hr'
  change γ (t + 1 * (r-t)) = γ t + (r-t) • (show V from U t) at hproj
  change (show V from U (t + 1 * (r-t))) = U t at hsnd
  rw [show t + 1 * (r-t) = r by ring] at hproj hsnd
  refine ⟨hproj.trans ?_, hsnd⟩
  rw [sub_smul]
  abel

private theorem parallel_of_phase_germ
    {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {C : AffineConnectionValue (M := N) 𝓘(ℝ, F)}
    {γ δ : ℝ → N} {U : ∀ t, TangentSpace 𝓘(ℝ, F) (γ t)}
    {W : ∀ t, TangentSpace 𝓘(ℝ, F) (δ t)} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s)
    (hγ : γ =ᶠ[𝓝 t] δ)
    (hU : ∀ᶠ r in 𝓝 t, (show F from U r) = (show F from W r))
    (h : HasCovariantDerivativeWithinAtValue C δ W s t 0) :
    HasCovariantDerivativeWithinAtValue C γ U s t 0 := by
  let J := 𝓘(ℝ, F)
  have he := hγ.eq_of_nhds
  have hu := Filter.EventuallyEq.eq_of_nhds (f := fun r => (show F from U r)) hU
  obtain ⟨w, ⟨A, hA, hAw⟩, O, b, hb, hO, htO, dv, hdv, hD⟩ := h
  refine ⟨(show TangentSpace J (γ t) from w), ⟨_, hA.congr_of_eventuallyEq
    (hγ.filter_mono nhdsWithin_le_nhds) he, ?_⟩, O, b, hb, hO, he ▸ ?_, dv, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hAw]
    rfl
  · exact htO
  · intro i
    apply (hdv i).congr_of_eventuallyEq_of_mem _ ht
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hγ, hU] with r hr hv
    exact congrArg₂ (fun (p : N) (v : F) => hb.coeff i p v) hr hv
  · let f (p : N) (v : F) : F := frameDerivativeValue C hb (x := p) w v dv
    change (0 : F) = f (γ t) (U t)
    exact hD.trans (congrArg₂ f he hu).symm

private theorem maps_geodesics_of_maps_lines
    {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {C : AffineConnectionValue (M := V) IV}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)}
    (φ : V → N) (hφ : ContMDiff IV 𝓘(ℝ, F) ∞ φ)
    (hline : ∀ x v : V, IsGeodesicOnValue C (fun r : ℝ => x + r • v) (fun _ => v) univ)
    (hmap : ∀ x v : V, IsGeodesicOnValue D (fun r : ℝ => φ (x + r • v))
      (fun r : ℝ => mfderiv IV 𝓘(ℝ, F) φ (x + r • v) v) univ)
    {γ : ℝ → V} {U : ∀ t, TangentSpace IV (γ t)} {s : Set ℝ}
    (hs : IsOpen s) (h : IsGeodesicOnValue C γ U s) :
    IsGeodesicOnValue D (φ ∘ γ) (fun r => mfderiv IV 𝓘(ℝ, F) φ (γ r) (U r)) s := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨A, hA, hv⟩ := h.1 t ht
    have hφ' := (hφ.mdifferentiableAt (by simp) : MDifferentiableAt IV 𝓘(ℝ, F) φ (γ t))
    exact ⟨_, hφ'.hasMFDerivAt.comp_hasMFDerivWithinAt t hA, by
      change mfderiv IV 𝓘(ℝ, F) φ (γ t) (A ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) = _
      rw [hv]⟩
  · intro t ht
    let x : V := γ t - t • (show V from U t)
    let v : V := U t
    have hg := geodesic_line_germ hline hs h ht
    apply parallel_of_phase_germ ht
      (δ := fun r => φ (x + r • v))
      (W := fun r => mfderiv IV 𝓘(ℝ, F) φ (x + r • v) v)
    · filter_upwards [hg] with r hr
      exact congrArg φ hr.1
    · filter_upwards [hg] with r hr
      rw [show U r = v from hr.2]
      exact congrArg (fun p : V => (show F from mfderiv IV 𝓘(ℝ, F) φ p v)) hr.1
    · exact GeoEleven.GenomeCurveDerivative.restrict D (subset_univ s)
        ((hmap x v).2 t (mem_univ t))

end Germs


section Forward

variable {V F N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "IV" => 𝓘(ℝ, V)
local notation "JF" => 𝓘(ℝ, F)

open RiemannianDefs

private theorem forwardGeometry
    (g : RiemannianMetricData (M := N) JF)
    (C : AffineConnectionValue (M := N) JF) (hC : IsLeviCivitaValue g C)
    (φ : V → N) (hφ : SmoothEmbedding IV JF φ)
    (τ : V → N ≃ₘ^∞⟮JF,JF⟯ N)
    (hτ : ∀ x, pullbackTangentFormValue (I := JF) (J := JF) (τ x) g.inner = g.inner)
    (htrans : ∀ x y, φ (x + y) = τ x (φ y))
    (hradial : ∀ v : V, ∃ U : ∀ t : ℝ, TangentSpace JF (φ (t • v)),
      IsGeodesicOnValue C (fun t : ℝ => φ (t • v)) U univ) :
    ∃ (gV : RiemannianMetricData (M := V) IV) (CV : AffineConnectionValue (M := V) IV)
      (RV : CurvatureTensorData (M := V) IV),
      (∀ x v w, gV.inner x v w =
        g.inner (φ x) (mfderiv IV JF φ x v) (mfderiv IV JF φ x w)) ∧
      IsLeviCivitaValue gV CV ∧ RepresentsAffineCurvatureValue CV RV ∧
      completeDef gV ∧ IsFlatValue RV ∧
      ∀ (γ : ℝ → V) (U : ∀ t, TangentSpace IV (γ t)) (s : Set ℝ),
        IsOpen s → IsGeodesicOnValue CV γ U s →
        IsGeodesicOnValue C (φ ∘ γ) (fun t => mfderiv IV JF φ (γ t) (U t)) s := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := pullbackBilinear
    (show V →L[ℝ] F from mfderiv IV JF φ (0 : V)) (show F →L[ℝ] F →L[ℝ] ℝ from g.inner (φ 0))
  have hBs (v w : V) : B v w = B w v := g.symm _ _ _
  have hBp (v : V) (hv : v ≠ 0) : 0 < B v v := g.pos _ _ (fun hz =>
    hv (hφ.1.2 0 (hz.trans (map_zero _).symm)))
  let gV := constantMetric B hBs hBp
  have hM (x v w : V) : gV.inner x v w =
      g.inner (φ x) (mfderiv IV JF φ x v) (mfderiv IV JF φ x w) := by
    let l : V → V := fun y => x + y
    have hl : HasFDerivAt l (ContinuousLinearMap.id ℝ V) 0 := (hasFDerivAt_id 0).const_add x
    have ht : φ ∘ l = τ x ∘ φ := funext (htrans x)
    have hd₁ := mfderiv_comp (I := IV) (I' := IV) (I'' := JF) (0 : V)
      (hφ.1.1.mdifferentiableAt (by simp) : MDifferentiableAt IV JF φ (l 0))
      hl.hasMFDerivAt.mdifferentiableAt
    rw [ht, hl.hasMFDerivAt.mfderiv] at hd₁
    have hd₂ := mfderiv_comp (I := IV) (I' := JF) (I'' := JF) (0 : V)
      ((τ x).mdifferentiable (by simp) (φ 0)) (hφ.1.1.mdifferentiableAt (by simp))
    have hd := hd₁.symm.trans hd₂
    have hi := congrFun (hτ x) (φ 0)
    have hp : φ x = τ x (φ 0) := by simpa only [add_zero] using htrans x 0
    have hh (v : V) : (show F from mfderiv IV JF φ x v) =
        (show F from mfderiv JF JF (τ x) (φ 0) (mfderiv IV JF φ 0 v)) := by
      have he := DFunLike.congr_fun hd v
      exact (congrArg (fun p : V => (show F from mfderiv IV JF φ p v)) (add_zero x)).symm.trans he
    have hi' := DFunLike.congr_fun (DFunLike.congr_fun hi (mfderiv IV JF φ 0 v))
      (mfderiv IV JF φ 0 w)
    have hpair := congrArg₂ (fun v w : F => g.inner (φ x) v w) (hh v) (hh w)
    have hpoint := congrArg
      (fun p : N => g.inner p
        (show F from mfderiv JF JF (τ x) (φ 0) (mfderiv IV JF φ 0 v))
        (show F from mfderiv JF JF (τ x) (φ 0) (mfderiv IV JF φ 0 w))) hp
    exact hi'.symm.trans (hpair.trans hpoint).symm
  obtain ⟨CV, hCV, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique gV
  obtain ⟨a⟩ := GeoEleven.GenomeAtlas.coordinates V
  obtain ⟨S, hS⟩ := GeoEleven.GenomeAtlas.toGenome (M := V) a
  obtain ⟨_, _, _, _, _, _, _, _, _, hc⟩ := GeoEleven.GenomeCurvature.comparison a S hS
  obtain ⟨RV, hRV⟩ := hc gV CV hCV
  refine ⟨gV, CV, RV, hM, hCV, hRV.represents,
    GeoEleven.SymmetricComplete.complete (constantMetric_symmetric B hBs hBp),
    constantMetric_flat B hCV RV hRV.represents, ?_⟩
  intro c Uc s hOpen hGeod
  refine maps_geodesics_of_maps_lines φ hφ.1.1 (affineLine_geodesic B hCV) ?_ hOpen hGeod
  intro x v
  obtain ⟨U, hU⟩ := hradial v
  have htranslated := GeoEleven.GeodesicNaturality.geodesic hC hC (τ x) (hτ x) hU
  let γ := fun t : ℝ => φ (x + t • v)
  have hγ : (fun t : ℝ => τ x (φ (t • v))) = γ := funext (fun t => (htrans x (t • v)).symm)
  have hex : ∃ W : ∀ t, TangentSpace JF ((fun t : ℝ => τ x (φ (t • v))) t),
      IsGeodesicOnValue C (fun t : ℝ => τ x (φ (t • v))) W univ :=
    ⟨_, htranslated⟩
  rw [hγ] at hex
  obtain ⟨W, hW⟩ := hex
  have hsame : W = fun t => mfderiv IV JF φ (x + t • v) v := by
    funext t
    obtain ⟨D, hD, hDv⟩ := hW.1 t (mem_univ t)
    let A := ContinuousLinearMap.toSpanSingleton ℝ v
    have hA : HasFDerivAt (fun r : ℝ => x + r • v) A t := A.hasFDerivAt.const_add x
    have hφt : MDifferentiableAt IV JF φ (x + t • v) := hφ.1.1.mdifferentiableAt (by simp)
    have h' := hφt.hasMFDerivAt.comp t hA.hasMFDerivAt
    have hD' : HasMFDerivAt 𝓘(ℝ) JF γ t D := by simpa [hasMFDerivWithinAt_univ] using hD
    have hEq := hD'.mfderiv.symm.trans h'.mfderiv
    refine hDv.symm.trans ((DFunLike.congr_fun hEq ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)).trans ?_)
    change mfderiv IV JF φ (x + t • v) ((1 : ℝ) • v) = _
    rw [one_smul]
  simpa only [hsame] using hW

end Forward

theorem cartanFlats_conditional.{u,v}
    (cartanMetric : Specs.GeoEleven.D01.CartanMetric.cartanMetricType.{u,v}) :
    Specs.GeoEleven.D01.CartanFlats.cartanFlatsType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I L
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hd P H Kbar
  obtain ⟨a, ha, tQ, sQ, F, cQ, mQ, hq, ⟨polar, hpolar⟩, hs, e, g, C, R,
    he, hg, hsym, hC, hR, hgeod, _, hcurv, _⟩ := cartanMetric (E := E) (G := G) d hd
  let K := Kbar.comap a
  let Q := G ⧸ K
  let q : G → Q := QuotientGroup.mk
  let o := q 1
  let J := 𝓘(ℝ, F)
  letI : T2Space Q := tQ
  letI : SecondCountableTopology Q := sQ
  letI : ChartedSpace F Q := cQ
  letI : IsManifold J ∞ Q := mQ
  let expG := Specs.GeoEleven.Exponential.expValue (E := E) (G := G)
  have hexp0 : expG (0 : E) = 1 := GeoEleven.Exponential.exp_zero
  have hExp (x : P) : GeodesicExponentialAtValue C o (e x) (q (expG x.val)) := by
    obtain ⟨T, hT, h⟩ := hgeod x
    let γ := fun t : ℝ => q (expG (t • x.val))
    let V := fun t : ℝ => NomizuConstruction.frameValue (E := E) (H := K) (B := F)
      (expG (t • x.val)) x.val
    refine ⟨univ, γ, V, isOpen_univ, ordConnected_univ, mem_univ _, mem_univ _, ?_, h.2.1, ?_⟩
    simpa only [hT] using h.2.2.1
    simp only [γ, one_smul]
  letI : ConnectedSpace Q := by
    exact polar.surjective.connectedSpace polar.continuous
  have hcomplete := GeoEleven.SymmetricComplete.complete hsym
  refine ⟨a, ha, tQ, sQ, F, cQ, mQ, hs, e, g, C, R, he, hg, hC, hR, ?_, ?_⟩
  · intro b hb
    let φ : b → Q := fun x => q (expG x.val.val)
    have hφ : φ = (fun x : b => polar x.val) := funext fun x => (hpolar x.val).symm
    have hEmb : SmoothEmbedding 𝓘(ℝ, b) J φ := hφ.symm ▸ exponentialRestriction_embedding polar b
    have h0 : φ 0 = o := congrArg q hexp0
    have htrans (x y : b) : φ (x + y) = cosetLeftValue K hs (expG x.val.val) (φ y) := by
      change q (expG (x.val.val + y.val.val)) = q (expG x.val.val * expG y.val.val)
      apply coset_eq_of_map_eq a Kbar
      rw [map_mul]
      apply Subtype.ext
      apply Units.ext
      let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
      intro z
      rw [ha]
      have hp : ((a (expG x.val.val) * a (expG y.val.val)).val.val : L →L[ℝ] L) =
        (a (expG x.val.val)).val.val * (a (expG y.val.val)).val.val := rfl
      rw [hp, mul_apply_eq_comp, ha, ha]
      exact DFunLike.congr_fun (adjoint_exp_add x.val.val y.val.val (hb x y)) z
    refine ⟨hEmb, isConnected_range hEmb.1.1.continuous, ⟨0, h0⟩, ?_⟩
    let τ (x : b) := cosetLeftValue K hs (expG x.val.val)
    have hτ (x : b) : pullbackTangentFormValue (I := J) (J := J) (τ x) g.val.inner =
        g.val.inner := by
      funext p
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      exact g.property _ p v w
    have hradial (v : b) : ∃ U : ∀ t : ℝ, TangentSpace J (φ (t • v)),
        IsGeodesicOnValue C (fun t : ℝ => φ (t • v)) U univ := by
      obtain ⟨T, hT, h⟩ := hgeod v.val
      refine ⟨fun t => NomizuConstruction.frameValue (E := E) (H := K) (B := F)
        (expG (t • v.val.val)) v.val.val, ?_⟩
      simpa only [hT, φ, expG, Submodule.coe_smul] using h.2.2.1
    exact forwardGeometry g.val C hC φ hEmb τ hτ htrans hradial
  · intro D M _ _ _ _ _ _ _ _ _ ID i hi gi Ci Ri hmetric hCi hRi hiComplete hiFlat hiTG p hp
    exact classifyFlat (L := L) (P := P) g.val C R hC hR hcomplete o e (fun x => q (expG x.val)) hExp
      (fun x y => (hcurv x y).1) (fun x y => (hcurv x y).2.2)
      i hi gi Ci Ri hmetric hCi hRi hiComplete hiFlat hiTG p hp

end GeoEleven.D01.CartanFlats

universe v8_closure_2ccbb3ee4c59440c_u0 v8_closure_2ccbb3ee4c59440c_u1
theorem _root_.«GeoEleven».«D01».«CartanFlats».«cartanFlats» : _root_.«Specs».«GeoEleven».«D01».«CartanFlats».«cartanFlatsType».{v8_closure_2ccbb3ee4c59440c_u0, v8_closure_2ccbb3ee4c59440c_u1} :=
  @_root_.«GeoEleven».«D01».«CartanFlats».«cartanFlats_conditional».{v8_closure_2ccbb3ee4c59440c_u0, v8_closure_2ccbb3ee4c59440c_u1} (@_root_.«GeoEleven».«D01».«CartanMetric».«cartanMetric».{v8_closure_2ccbb3ee4c59440c_u0, v8_closure_2ccbb3ee4c59440c_u1})
