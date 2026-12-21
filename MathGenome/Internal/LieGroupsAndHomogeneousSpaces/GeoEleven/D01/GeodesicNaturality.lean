import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GeodesicNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
import Batteries.Tactic.OpenPrivate

open Set Filter Bundle Module
open scoped ContDiff Manifold Topology

namespace GeoEleven.GeodesicNaturality

open Specs.GeoEleven.GeodesicNaturality
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.RiemannianDefs Specs.GeoEleven.LeviCivitaBasic

noncomputable section

section Local
variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "IE" => 𝓘(ℝ, E)
local notation "JF" => 𝓘(ℝ, F)
local notation "VM" => SmoothVectorFieldValue (M := M) IE
local notation "VN" => SmoothVectorFieldValue (M := N) JF
local notation "df" => mfderiv IE JF

variable {f : M → N} {U : Set M} {x : M}

private def Related (f : M → N) (x : M) (X : VM) (X' : VN) : Prop :=
  ∀ᶠ y in 𝓝 x, df f y (X y) = X' (f y)

private theorem pairing_natural
    {g : RiemannianMetricData (M := M) IE} {h : RiemannianMetricData (M := N) JF}
    (hi : IsLocalRiemannianIsometryOnValue (I := IE) (J := JF) g h f U) (hx : x ∈ U)
    (v w : TangentSpace IE x) :
    h.inner (f x) (df f x v) (df f x w) = g.inner x v w := by
  unfold IsLocalRiemannianIsometryOnValue at hi
  have he : pullbackTangentFormValue (I := IE) (J := JF) f h.inner x = g.inner x := hi.2 x hx
  exact congrArg (fun b : TangentSpace IE x →L[ℝ] TangentSpace IE x →L[ℝ] ℝ => b v w) he

private theorem pairing_smooth {g : RiemannianMetricData (M := M) IE} (Y Z : VM) (x : M) :
    ContMDiffAt IE 𝓘(ℝ) ∞ (fun y : M => (g.inner y (Y y) (Z y) : ℝ)) x := by
  let e := trivializationAt E (TangentSpace IE) x
  have hy := (Bundle.contMDiffAt_section x).mp (Y.contMDiff x)
  have hz := (Bundle.contMDiffAt_section x).mp (Z.contMDiff x)
  refine (((g.smooth x).clm_apply hy).clm_apply hz).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  change _ = (g.inner.inFrame x y) (e ⟨y, Y y⟩).2 (e ⟨y, Z y⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy (Y y),
    ← e.continuousLinearMapAt_apply_of_mem ℝ hy (Z y)]
  change g.inner y (Y y) (Z y) =
    g.inner y
      (e.symmL ℝ y (e.continuousLinearMapAt ℝ y (Y y)))
      (e.symmL ℝ y (e.continuousLinearMapAt ℝ y (Z y)))
  rw [e.symmL_continuousLinearMapAt hy, e.symmL_continuousLinearMapAt hy]

private theorem extendField {W : Set M} {Z : ∀ y, TangentSpace IE y}
    (hW : IsOpen W) (hx : x ∈ W)
    (hZ : ContMDiffOn IE (ModelWithCorners.prod IE IE) ∞ (fun y => (⟨y, Z y⟩ : TangentBundle IE M)) W) :
    ∃ X : VM, ∀ᶠ y in 𝓝 x, X y = Z y := by
  obtain ⟨cut, hcut, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := IE)
    (hW.mem_nhds hx)).mem_iff.mp (Filter.univ_mem : (univ : Set M) ∈ 𝓝 x)
  refine ⟨⟨fun y => cut y • Z y, cut.contMDiff.contMDiffOn.smul_section_of_tsupport hW hcut hZ⟩, ?_⟩
  filter_upwards [cut.eventuallyEq_one] with y hy
  simp [hy]

private theorem pullback_germ (hu : IsOpen U) (hf : IsLocalDiffeomorphOn IE JF ∞ f U)
    (hx : x ∈ U) (X' : VN) : ∃ X : VM, Related f x X X' := by
  let Z := VectorField.mpullback IE JF f (fun y => X' y)
  have hZ : ContMDiffOn IE (ModelWithCorners.prod IE IE) ∞ (fun y => (⟨y, Z y⟩ : TangentBundle IE M)) U := by
    intro y hy
    exact ((X'.contMDiff (f y)).mpullback_vectorField_preimage
      (hf ⟨y, hy⟩).contMDiffAt ((hf ⟨y, hy⟩).isInvertible_mfderiv (by simp))
      (by simp)).contMDiffWithinAt
  obtain ⟨X, hX⟩ := extendField hu hx hZ
  refine ⟨X, ?_⟩
  filter_upwards [hu.mem_nhds hx, hX] with y hy he
  rw [he]
  exact ((hf ⟨y, hy⟩).isInvertible_mfderiv (by simp)).self_apply_inverse _

private theorem smoothField_value (v : TangentSpace IE x) : ∃ X : VM, X x = v := by
  obtain ⟨W, b, hW, hx, hb⟩ := GeoEleven.exists_smoothTangentFrame (I := IE) x
  let c := (hb.toBasisAt hx).repr v
  refine ⟨∑ i, c i • b i, ?_⟩
  have he : (⇑(∑ i, c i • b i) : ∀ y, TangentSpace IE y) = ∑ i, ⇑(c i • b i) :=
    map_sum (ContMDiffSection.coeAddHom IE E ∞ (TangentSpace IE)) _ _
  change (⇑(∑ i, c i • b i) : ∀ y, TangentSpace IE y) x = v
  rw [he, Finset.sum_apply]
  simpa [c] using (hb.toBasisAt hx).sum_repr v

private theorem bracket_related (hu : IsOpen U) (hf : IsLocalDiffeomorphOn IE JF ∞ f U)
    (hx : x ∈ U) {X Y : VM} {X' Y' : VN}
    (hX : Related f x X X') (hY : Related f x Y Y') :
    df f x (smoothFieldBracketValue X Y x) = smoothFieldBracketValue X' Y' (f x) := by
  have hpull {A : VM} {A' : VN} (ha : Related f x A A') :
      (fun y => A y) =ᶠ[𝓝 x] VectorField.mpullback IE JF f (fun y => A' y) := by
    filter_upwards [hu.mem_nhds hx, ha] with y hy he
    exact (((hf ⟨y, hy⟩).isInvertible_mfderiv (by simp)).inverse_apply_eq.mpr he.symm).symm
  let : IsManifold IE (minSmoothness ℝ 2) M := IsManifold.of_le (show minSmoothness ℝ 2 ≤ ∞ by simp)
  let : IsManifold JF (minSmoothness ℝ 2) N := IsManifold.of_le (show minSmoothness ℝ 2 ≤ ∞ by simp)
  have hb := VectorField.mpullback_mlieBracket
    ((X'.contMDiff (f x)).mdifferentiableAt (by simp))
    ((Y'.contMDiff (f x)).mdifferentiableAt (by simp)) (hf ⟨x, hx⟩).contMDiffAt (by simp)
  have he := (hpull hX).mlieBracket_vectorField_eq (hpull hY)
  exact (((hf ⟨x, hx⟩).isInvertible_mfderiv (by simp)).inverse_apply_eq.mp
    (hb.trans he.symm)).symm

private theorem action_related
    {g : RiemannianMetricData (M := M) IE} {h : RiemannianMetricData (M := N) JF}
    (hu : IsOpen U) (hi : IsLocalRiemannianIsometryOnValue (I := IE) (J := JF) g h f U)
    (hx : x ∈ U) {X Y Z : VM} {X' Y' Z' : VN}
    (hX : Related f x X X') (hY : Related f x Y Y') (hZ : Related f x Z Z') :
    (show ℝ from mfderiv IE 𝓘(ℝ) (fun y : M => (g.inner y (Y y) (Z y) : ℝ)) x (X x)) =
    (show ℝ from mfderiv JF 𝓘(ℝ) (fun z : N => (h.inner z (Y' z) (Z' z) : ℝ)) (f x) (X' (f x))) := by
  have hp : (fun y : M => (g.inner y (Y y) (Z y) : ℝ)) =ᶠ[𝓝 x]
      (fun z : N => (h.inner z (Y' z) (Z' z) : ℝ)) ∘ f := by
    filter_upwards [hu.mem_nhds hx, hY, hZ] with y hy hy' hz'
    exact (pairing_natural hi hy (Y y) (Z y)).symm.trans (by rw [hy', hz']; rfl)
  have hd : (mfderiv IE 𝓘(ℝ) (fun y : M => g.inner y (Y y) (Z y)) x : E →L[ℝ] ℝ) =
      (mfderiv IE 𝓘(ℝ) ((fun z : N => h.inner z (Y' z) (Z' z)) ∘ f) x : E →L[ℝ] ℝ) := by
    have hh := hp.mfderiv_eq (I := IE) (I' := 𝓘(ℝ))
    exact hh.trans (by ext z; rfl)
  let β : N → ℝ := fun z => h.inner z (Y' z) (Z' z)
  have h₁ := congrArg (fun L : E →L[ℝ] ℝ => L (X x)) hd
  have h₂ : (mfderiv IE 𝓘(ℝ) (β ∘ f) x : E →L[ℝ] ℝ) (X x) =
      (mfderiv JF 𝓘(ℝ) β (f x) : F →L[ℝ] ℝ) (df f x (X x)) :=
    mfderiv_comp_apply x
      ((pairing_smooth (g := h) Y' Z' (f x)).mdifferentiableAt (by simp))
      ((hi.1 ⟨x, hx⟩).mdifferentiableAt (by simp)) (X x)
  have h₃ := congrArg (fun u : F => (mfderiv JF 𝓘(ℝ) β (f x) : F →L[ℝ] ℝ) u)
    hX.self_of_nhds
  exact h₁.trans (h₂.trans h₃)

set_option maxHeartbeats 700000 in
theorem localConnection : localConnectionType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi x hx X Y X' Y' hX hY
  let v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (C.cov X Y x) - D.cov X' Y' (f x)
  obtain ⟨Z', hv⟩ := smoothField_value v
  obtain ⟨Z, hZ⟩ := pullback_germ hu hi.1 hx Z'
  have act {A B L : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)} {A' B' L' : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F)}
      (ha : Related f x A A') (hb : Related f x B B') (hl : Related f x L L') :=
    action_related hu hi hx ha hb hl
  have br {A B L : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)} {A' B' L' : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F)}
      (ha : Related f x A A') (hb : Related f x B B') (hl : Related f x L L') :
      g.inner x (A x) (smoothFieldBracketValue B L x) =
        h.inner (f x) (A' (f x)) (smoothFieldBracketValue B' L' (f x)) := by
    rw [← pairing_natural hi hx, ha.self_of_nhds, bracket_related hu hi.1 hx hb hl]
  have h1 := GeoEleven.LeviCivitaBasic.koszulFormula g C hC X Y Z x
  have h2 := GeoEleven.LeviCivitaBasic.koszulFormula h D hD X' Y' Z' (f x)
  rw [act hX hY hZ, act hY hZ hX, act hZ hX hY,
    br hX hY hZ, br hY hZ hX, br hZ hX hY,
    ← pairing_natural hi hx, hZ.self_of_nhds, hv] at h1
  rw [hv] at h2
  have hz : h.inner (f x) v v = 0 := by
    have hsub := congrArg (fun L : TangentSpace 𝓘(ℝ, F) (f x) →L[ℝ] ℝ => L v)
      (map_sub (h.inner (f x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (C.cov X Y x)) (D.cov X' Y' (f x)))
    change h.inner (f x) v v =
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (C.cov X Y x)) v -
        h.inner (f x) (D.cov X' Y' (f x)) v at hsub
    rw [hsub]
    linarith only [h1, h2]
  by_contra hne
  exact (ne_of_gt (h.pos (f x) v (sub_ne_zero.mpr hne))) hz

theorem localCurvature : localCurvatureType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi x hx X Y Z X' Y' Z' hX hY hZ
  have relCov {A B : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)} {A' B' : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F)} (ha : Related f x A A') (hb : Related f x B B') :
      Related f x (C.cov A B) (D.cov A' B') := by
    filter_upwards [hu.mem_nhds hx, eventually_eventually_nhds.mpr ha,
      eventually_eventually_nhds.mpr hb] with y hy hya hyb
    exact localConnection hC hD hu hi hy A B A' B' hya hyb
  have relBr : Related f x (smoothFieldBracketValue X Y) (smoothFieldBracketValue X' Y') := by
    filter_upwards [hu.mem_nhds hx, eventually_eventually_nhds.mpr hX,
      eventually_eventually_nhds.mpr hY] with y hy hyX hyY
    exact bracket_related hu hi.1 hy hyX hyY
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (C.cov X (C.cov Y Z) x - C.cov Y (C.cov X Z) x -
    C.cov (smoothFieldBracketValue X Y) Z x) = _
  rw [map_sub, map_sub, (relCov hX (relCov hY hZ)).self_of_nhds,
    (relCov hY (relCov hX hZ)).self_of_nhds, (relCov relBr hZ).self_of_nhds]
  rfl

private theorem global_isLocal
    {g : RiemannianMetricData (M := M) IE} {h : RiemannianMetricData (M := N) JF}
    (φ : M ≃ₘ^∞⟮IE, JF⟯ N)
    (hi : pullbackTangentFormValue (I := IE) (J := JF) φ h.inner = g.inner) :
    IsLocalRiemannianIsometryOnValue (I := IE) (J := JF) g h φ univ :=
  ⟨φ.isLocalDiffeomorph.isLocalDiffeomorphOn _, fun x _ => congrFun hi x⟩

theorem connection : connectionType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi X Y
  apply ContMDiffSection.ext
  intro y
  rw [← φ.apply_symm_apply y]
  change pushforwardFieldValue φ (C.cov X Y) (φ (φ.symm y)) = _
  have he := GeoEleven.pushforwardField_related φ (C.cov X Y) (φ.symm y)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (φ.symm y) (C.cov X Y (φ.symm y)) = _ at he
  refine he.symm.trans ?_
  exact localConnection hC hD isOpen_univ (global_isLocal φ hi) (mem_univ _) X Y _ _
    (Eventually.of_forall (GeoEleven.pushforwardField_related φ X))
    (Eventually.of_forall (GeoEleven.pushforwardField_related φ Y))

theorem curvature : curvatureType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi X Y Z
  apply ContMDiffSection.ext
  intro y
  rw [← φ.apply_symm_apply y]
  change pushforwardFieldValue φ (affineCurvatureValue C X Y Z) (φ (φ.symm y)) = _
  have he := GeoEleven.pushforwardField_related φ (affineCurvatureValue C X Y Z) (φ.symm y)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (φ.symm y) (affineCurvatureValue C X Y Z (φ.symm y)) = _ at he
  refine he.symm.trans ?_
  exact localCurvature hC hD isOpen_univ (global_isLocal φ hi) (mem_univ _) X Y Z _ _ _
    (Eventually.of_forall (GeoEleven.pushforwardField_related φ X))
    (Eventually.of_forall (GeoEleven.pushforwardField_related φ Y))
    (Eventually.of_forall (GeoEleven.pushforwardField_related φ Z))

private theorem pushforward_germ (hf : IsLocalDiffeomorphAt IE JF ∞ f x) (X : VM) :
    ∃ Y : VN, Related f x X Y := by
  let ψ := hf.localInverse
  have hψ : IsLocalDiffeomorphOn JF IE ∞ ψ ψ.source :=
    fun y => ψ.isLocalDiffeomorphAt JF IE ∞ y.property
  obtain ⟨Y, hy⟩ := pullback_germ ψ.open_source hψ hf.localInverse_mem_source X
  refine ⟨Y, ?_⟩
  have he := hf.localInverse_eqOn_left
  have hmaps : MapsTo f ψ.target ψ.source := by
    intro z hz
    rw [hf.choose_spec.2 (hf.choose.symm_target ▸ hz)]
    exact hf.choose.map_source (hf.choose.symm_target ▸ hz)
  filter_upwards [ψ.open_target.mem_nhds hf.localInverse_mem_target,
    hf.contMDiffAt.continuousAt.eventually hy] with y hyt hy'
  have hyf := hmaps hyt
  have hfy : IsLocalDiffeomorphAt IE JF ∞ f y :=
    ⟨hf.choose, hf.choose.symm_target ▸ hyt, hf.choose_spec.2⟩
  have hid : ψ ∘ f =ᶠ[𝓝 y] id := eventuallyEq_of_mem (ψ.open_target.mem_nhds hyt) he
  have hcomp := mfderiv_comp_apply y ((hψ ⟨f y, hyf⟩).mdifferentiableAt (by simp))
    (hfy.mdifferentiableAt (by simp)) (X y)
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  apply ((hψ ⟨f y, hyf⟩).isInvertible_mfderiv (by simp)).injective
  rw [← hcomp, hy']
  exact (hf.localInverse_left_inv hyt).symm ▸ rfl

private theorem velocity_natural {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    {v : TangentSpace IE (γ t)} (hf : MDifferentiableAt IE JF f (γ t))
    (hv : HasCurveVelocityWithinAtValue γ s t v) :
    HasCurveVelocityWithinAtValue (fun r => f (γ r)) s t (df f (γ t) v) := by
  obtain ⟨A, hA, hv⟩ := hv
  exact ⟨_, hf.hasMFDerivAt.comp_hasMFDerivWithinAt t hA,
    congrArg (df f (γ t)) hv⟩

private theorem transported_frame (hu : IsOpen U) (hf : IsLocalDiffeomorphOn IE JF ∞ f U)
    (hx : x ∈ U) {W : Set M} (hW : IsOpen W) (hxW : x ∈ W)
    {b : Fin (Module.finrank ℝ E) → VM} (hb : IsSmoothTangentFrameOnValue b W) :
    ∃ (e : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ F)) (P : Set M) (Q : Set N)
      (c : Fin (Module.finrank ℝ F) → VN) (hc : IsSmoothTangentFrameOnValue c Q),
      IsOpen P ∧ x ∈ P ∧ IsOpen Q ∧ MapsTo f P Q ∧ P ⊆ U ∧ P ⊆ W ∧
      (∀ y ∈ P, ∀ i, df f y (b i y) = c (e i) (f y)) ∧
      ∀ y ∈ P, ∀ v : TangentSpace IE y, ∀ i, hc.coeff (e i) (f y) (df f y v) = hb.coeff i y v := by
  classical
  let L := (hf ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)
  let EL : E ≃ₗ[ℝ] F := ((tangentSpaceCastModel IE x).symm.toLinearEquiv.trans
    L.toLinearEquiv).trans (tangentSpaceCastModel JF (f x)).toLinearEquiv
  let e := finCongr EL.finrank_eq
  choose B hB using fun i => pushforward_germ (hf ⟨x, hx⟩) (b i)
  let c : Fin (Module.finrank ℝ F) → VN := fun j => B (e.symm j)
  obtain ⟨ψ, hxψ, hψ⟩ := hf ⟨x, hx⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin (Module.finrank ℝ E), df f y (b i y) = B i (f y) :=
    Filter.eventually_all.mpr hB
  have hall : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ W ∧ y ∈ ψ.source ∧
      ∀ i, df f y (b i y) = B i (f y) := by
    filter_upwards [hu.mem_nhds hx, hW.mem_nhds hxW, ψ.open_source.mem_nhds hxψ, hev] with y hy hw hs hr
    exact ⟨hy, hw, hs, hr⟩
  obtain ⟨P, hP, hPo, hxP⟩ := eventually_nhds_iff.mp hall
  have hPQ : f '' P = ψ '' P := image_congr (fun y hy => hψ (hP y hy).2.2.1)
  have hQo : IsOpen (f '' P) := hPQ ▸
    ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hPo (fun y hy => (hP y hy).2.2.1)
  let BQ (y : M) (hy : y ∈ P) : Basis (Fin (Module.finrank ℝ F)) ℝ (TangentSpace JF (f y)) :=
    (((hb.toBasisAt (hP y hy).2.1).map
      ((hf ⟨y, (hP y hy).1⟩).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv).reindex e)
  have hBQ (y : M) (hy : y ∈ P) (j : Fin (Module.finrank ℝ F)) : BQ y hy j = c j (f y) := by
    simp only [BQ, Basis.reindex_apply, Basis.map_apply, IsLocalFrameOn.toBasisAt_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
    exact (hP y hy).2.2.2 _
  have hc : IsSmoothTangentFrameOnValue c (f '' P) := by
    constructor
    · rintro z ⟨y, hy, rfl⟩
      exact (show (⇑(BQ y hy) : _ → _) = _ from funext (hBQ y hy)) ▸ (BQ y hy).linearIndependent
    · rintro z ⟨y, hy, rfl⟩
      exact (show (⇑(BQ y hy) : _ → _) = _ from funext (hBQ y hy)) ▸ (BQ y hy).span_eq.ge
    · intro j
      exact (c j).contMDiff.contMDiffOn
  refine ⟨e, P, f '' P, c, hc, hPo, hxP, hQo, mapsTo_image _ _, fun y hy => (hP y hy).1,
    fun y hy => (hP y hy).2.1, ?_, ?_⟩
  · intro y hy i
    simpa [c] using (hP y hy).2.2.2 i
  · intro y hy v i
    have hyQ : f y ∈ f '' P := mem_image_of_mem _ hy
    have heq : hc.toBasisAt hyQ = BQ y hy := by
      ext j
      simpa only [IsLocalFrameOn.toBasisAt_coe] using (hBQ y hy j).symm
    simp only [IsLocalFrameOn.coeff, dite_eq_left hyQ, dite_eq_left (hP y hy).2.1, heq, BQ,
      Basis.coord_apply, Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.map_repr,
      LinearEquiv.trans_apply]
    let L' := (hf ⟨y, (hP y hy).1⟩).mfderivToContinuousLinearEquiv (by simp)
    change (hb.toBasisAt (hP y hy).2.1).repr (L'.symm (L' v)) i = _
    rw [L'.symm_apply_apply]

/-- Transport the frame near the current base point. Only the germ of each
coefficient on the parameter set is differentiated. -/
theorem localCurveDerivative : localCurveDerivativeType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi γ s hγ V t ht d hd
  obtain ⟨w, hw, W, b, hb, hW, htW, dv, hdv, rfl⟩ := hd
  obtain ⟨e, P, Q, c, hc, hPo, htP, hQo, hPQ, hPU, hPW, hrel, hcoeff⟩ :=
    transported_frame hu hi.1 (hγ ht) hW htW hb
  let η := fun r => f (γ r)
  let V' : ∀ r, TangentSpace 𝓘(ℝ, F) (η r) := fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ r) (V r)
  let w' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) w
  refine ⟨w', velocity_natural ((hi.1 ⟨_, hγ ht⟩).mdifferentiableAt (by simp)) hw,
    Q, c, hc, hQo, hPQ htP, dv ∘ e.symm, ?_, ?_⟩
  · intro j
    apply (hdv (e.symm j)).congr_of_eventuallyEq_of_mem _ ht
    obtain ⟨A, hA, _⟩ := hw
    filter_upwards [hA.1.eventually (hPo.mem_nhds htP)] with r hr
    simpa [η, V'] using hcoeff (γ r) hr (V r) (e.symm j)
  · have hcov (i j : Fin (Module.finrank ℝ E)) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) (C.cov (b j) (b i) (γ t)) = D.cov (c (e j)) (c (e i)) (f (γ t)) :=
      localConnection hC hD hu hi (hγ ht) _ _ _ _
        (eventually_of_mem (hPo.mem_nhds htP) fun y hy => hrel y hy j)
        (eventually_of_mem (hPo.mem_nhds htP) fun y hy => hrel y hy i)
    simp only [frameDerivativeValue, map_sum, map_add, map_smul]
    apply Fintype.sum_equiv e
    intro i
    change _ = (dv ∘ e.symm) (e i) • c (e i) (f (γ t)) +
      hc.coeff (e i) (f (γ t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) (V t)) •
        ∑ j, hc.coeff j (f (γ t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) w) • D.cov (c j) (c (e i)) (f (γ t))
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hcoeff _ htP, hrel _ htP, hcov]
    congr 2
    apply Fintype.sum_equiv e
    intro j
    rw [hcoeff _ htP]

theorem localGeodesic : localGeodesicType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi γ s hγ V hg
  refine ⟨fun t ht => velocity_natural ((hi.1 ⟨_, hγ ht⟩).mdifferentiableAt (by simp))
    (hg.1 t ht), ?_⟩
  intro t ht
  simpa only [map_zero] using localCurveDerivative hC hD hu hi hγ ht (hg.2 t ht)

theorem localExponential : localExponentialType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi p v q
  rintro ⟨s, γ, V, hs, hord, h0, h1, hγ, hg, hinit, hend⟩
  refine ⟨s, fun t => f (γ t), fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) (V t),
    hs, hord, h0, h1, localGeodesic hC hD hu hi hγ hg, ?_, congrArg f hend⟩
  exact congrArg (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f) hinit

private theorem tangentMap_left_inv (φ : M ≃ₘ^∞⟮IE, JF⟯ N) (z : TangentBundle IE M) :
    tangentMap JF IE φ.symm (tangentMap IE JF φ z) = z := by
  rw [← tangentMap_comp_at z
    (φ.symm.contMDiff.mdifferentiable (by simp) _) (φ.contMDiff.mdifferentiable (by simp) _)]
  have he : (φ.symm : N → M) ∘ (φ : M → N) = id := funext φ.symm_apply_apply
  rw [he, tangentMap_id]
  rfl

private theorem inverse_preserves_metric
    {g : RiemannianMetricData (M := M) IE} {h : RiemannianMetricData (M := N) JF}
    (φ : M ≃ₘ^∞⟮IE, JF⟯ N)
    (hi : pullbackTangentFormValue (I := IE) (J := JF) φ h.inner = g.inner) :
    pullbackTangentFormValue (I := JF) (J := IE) φ.symm g.inner = h.inner := by
  apply funext
  intro y
  let L := mfderiv JF IE φ.symm y
  have hdiag (v : TangentSpace JF y) : g.inner (φ.symm y) (L v) (L v) = h.inner y v v := by
    rw [← pairing_natural (global_isLocal φ hi) (mem_univ (φ.symm y))]
    exact congrArg (fun z : TangentBundle JF N => h.inner z.1 z.2 z.2)
      (tangentMap_left_inv φ.symm ⟨y, v⟩)
  ext v w
  change g.inner (φ.symm y) (L v) (L w) = h.inner y v w
  have hc := hdiag (v + w)
  simp only [map_add, add_apply, g.symm _ (L w) (L v), h.symm _ w v] at hc
  linarith only [hc, hdiag v, hdiag w]

theorem exponentialGraph : exponentialGraphType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi p v q
  constructor
  · rintro ⟨s, γ, V, hs, hord, h0, h1, hg, hinit, hend⟩
    exact localExponential hC hD isOpen_univ (global_isLocal φ hi) p v q
      ⟨s, γ, V, hs, hord, h0, h1, fun _ _ => mem_univ _, hg, hinit, hend⟩
  · rintro ⟨s, γ, V, hs, hord, h0, h1, hg, hinit, hend⟩
    refine ⟨s, fun t => φ.symm (γ t), fun t => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ.symm (γ t) (V t),
      hs, hord, h0, h1,
      localGeodesic hD hC isOpen_univ (global_isLocal φ.symm (inverse_preserves_metric φ hi))
        (fun _ _ => mem_univ _) hg, ?_, ?_⟩
    · exact (congrArg (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ.symm) hinit).trans
        (tangentMap_left_inv φ ⟨p, v⟩)
    · exact (congrArg φ.symm hend).trans (φ.symm_apply_apply q)

private theorem exponential_unique {C : AffineConnectionValue (M := M) IE} {p : M}
    {v : TangentSpace IE p} {q q' : M} (hq : GeodesicExponentialAtValue C p v q)
    (hq' : GeodesicExponentialAtValue C p v q') : q = q' := by
  obtain ⟨F, hF, _⟩ := GeoEleven.GeodesicBasic.family_exists C
  have hEndpoint (r : M) (hr : GeodesicExponentialAtValue C p v r) :
      (F.curve ⟨p, v⟩ 1).proj = r := by
    obtain ⟨s, γ, V, hs, hc, h0, h1, hg, hi, hend⟩ := hr
    let K : D13Unified.OpenTimeInterval := ⟨⟨s, ⟨0, h0⟩, hc⟩, hs⟩
    obtain ⟨_, he⟩ := (hF ⟨p, v⟩).2.2.2 K (fun t => ⟨γ t, V t⟩) h0 hi hg
    exact (congrArg Bundle.TotalSpace.proj (he h1)).trans hend
  exact (hEndpoint q hq).symm.trans (hEndpoint q' hq')

theorem exponential : exponentialType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi p v
  have hv := (exponentialGraph hC hD φ hi p v.val _).mp (geodesicExp_endpoint C p v)
  exact ⟨⟨_, hv⟩, exponential_unique (geodesicExp_endpoint D _ _) hv⟩

private theorem transport_eq_of_parallel {C : AffineConnectionValue (M := M) IE}
    {γ : ℝ → M} {s : Set ℝ} {V : ∀ t, TangentSpace IE (γ t)}
    (hs : IsOpen s) (ho : OrdConnected s) (hg : ContMDiffOn 𝓘(ℝ) IE ∞ γ s)
    (hv : ParallelAlongOnValue C γ V s) (a b : s) :
    Specs.GeoEleven.ParallelTransport.transportValue C γ s a b (V a) = V b := by
  classical
  obtain ⟨Z, hZ, hZa, huniq⟩ := GeoEleven.ParallelTransport.existsUnique C γ s hs ho hg a (V a)
  have hex : ∃ W : ∀ t, TangentSpace IE (γ t), ParallelAlongOnValue C γ W s ∧ W a = V a :=
    ⟨V, hv, rfl⟩
  simp only [Specs.GeoEleven.ParallelTransport.transportValue, dite_eq_left hex]
  exact (huniq _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2 b b.property).trans
    (huniq V hv rfl b b.property).symm

theorem localParallel : localParallelType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi γ s hs ho hg hγ a b v
  obtain ⟨V, hV, hva, _⟩ := GeoEleven.ParallelTransport.existsUnique C γ s hs ho hg a v
  have hη := hi.1.contMDiffOn.comp hg hγ
  have hV' t ht := localCurveDerivative hC hD hu hi hγ ht (hV t ht)
  have hpar : ParallelAlongOnValue D (fun r => f (γ r))
      (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ r) (V r)) s := by
    intro t ht
    simpa only [map_zero] using hV' t ht
  have eq₁ := transport_eq_of_parallel hs ho hg hV a b
  have eq₂ := transport_eq_of_parallel hs ho hη hpar a b
  simp only [hva] at eq₁ eq₂
  rw [eq₁]
  exact eq₂

theorem geodesic : geodesicType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi γ s V hg
  exact localGeodesic hC hD isOpen_univ (global_isLocal φ hi) (fun _ _ => mem_univ _) hg

theorem parallel : parallelType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi γ s hs ho hg a b v
  exact localParallel hC hD isOpen_univ (global_isLocal φ hi) hs ho hg (fun _ _ => mem_univ _) a b v

theorem exponentialDomain : exponentialDomainType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD φ hi p v
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨φ q, (exponentialGraph hC hD φ hi p v q).mp hq⟩
  · rintro ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := φ.surjective q
    exact ⟨r, (exponentialGraph hC hD φ hi p v r).mpr hq⟩

private theorem piecewise_push_regular
    {n m : ℕ} {a : E ≃L[ℝ] SmoothManifolds.ModelData.Euclidean n}
    {b : F ≃L[ℝ] SmoothManifolds.ModelData.Euclidean m}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
    {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N}
    (ha : GenomeAtlas.Matches a S) (hb : GenomeAtlas.Matches b T)
    (hu : IsOpen U) (hf : ContMDiffOn IE JF ∞ f U)
    {γ : ℝ → M} {s : Set ℝ} (hγ : MapsTo γ s U) (hcont : ContinuousOn γ s)
    (hreg : P202.CurveData.CoordinateC1On S γ s) :
    P202.CurveData.CoordinateC1On T (f ∘ γ) s := by
  have hchart := ((GenomeAtlas.smoothMaps ha hb f).2 U hu).mp hf
  intro t ht
  obtain ⟨e, he, hp, k, hk, hkt, hrep⟩ := hreg t ht
  obtain ⟨d, hd, hpd⟩ := T.smoothStructure.property.1.1 (f (γ t))
  obtain ⟨W, hW, hpW, F, hF, hcoord⟩ := (hchart (γ t) (hγ ht)).2 e he d hd hp hpd
  have hkW : k t ∈ W := hkt.symm ▸ hpW
  have hF₁ := (hF.contDiffAt (hW.mem_nhds hkW)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  refine ⟨d, hd, hpd, F ∘ k, hF₁.comp t hk, ?_, ?_⟩
  · exact (congrArg F hkt).trans hcoord.eq_of_nhds
  · have heq := hcoord.comp_tendsto (hcont t ht)
    filter_upwards [hrep, heq] with u hu hv
    change (d (f (γ u))).val = F (k u)
    rw [← hu]
    exact hv.symm

open private piecewiseTransport_realizes from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport

theorem localPiecewiseParallel : localPiecewiseParallelType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD f U hu hi n m a b S T ha hb l r c hγ
  have hseg (i : Fin c.pieces) : Icc (c.node i.castSucc) (c.node i.succ) ⊆ Icc l r :=
    fun _ ht => ⟨(P202.Geometry.PiecewiseCurves.node_mem c i.castSucc).1.trans ht.1,
      ht.2.trans (P202.Geometry.PiecewiseCurves.node_mem c i.succ).2⟩
  have hc := hi.1.contMDiffOn.continuousOn.comp c.continuousOn hγ
  have hr (i : Fin c.pieces) := piecewise_push_regular ha hb hu hi.1.contMDiffOn
    (hγ.mono_left (hseg i)) (c.continuousOn.mono (hseg i)) (c.regular i)
  refine ⟨hc, hr, ?_⟩
  let c' : P202.CurveData.PiecewiseC1Curve T l r :=
    ⟨c.ordered, f ∘ c, hc, c.pieces, c.node, c.monotone_node, c.first_node, c.last_node, hr⟩
  dsimp only
  intro s t v
  obtain ⟨V, hV, hVs, _⟩ := GeoEleven.ParallelTransport.piecewiseExistsUnique ha C c s v
  let V' : ∀ t : ℝ, TangentSpace 𝓘(ℝ, F) (c' t) := fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c t) (V t)
  have hV' : Specs.GeoEleven.ParallelTransport.PiecewiseParallel D c' V' := by
    intro i hi' q hq
    change HasCovariantDerivativeWithinAtValue D (fun z => f (c z))
      (fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c z) (V z))
      (Icc (c.node i.castSucc) (c.node i.succ)) q 0
    simpa only [map_zero] using localCurveDerivative hC hD hu hi
      (hγ.mono_left (hseg i)) hq (hV i hi' q hq)
  have e₁ := piecewiseTransport_realizes ha C c s t V hV
  have e₂ := piecewiseTransport_realizes hb D c' s t V' hV'
  change Specs.GeoEleven.ParallelTransport.piecewiseTransportValue D c' s t
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c s) v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c t)
        (Specs.GeoEleven.ParallelTransport.piecewiseTransportValue C c s t v)
  dsimp only [V'] at e₂
  rw [hVs] at e₁ e₂
  rw [e₁]
  exact e₂

end Local
end
end GeoEleven.GeodesicNaturality
