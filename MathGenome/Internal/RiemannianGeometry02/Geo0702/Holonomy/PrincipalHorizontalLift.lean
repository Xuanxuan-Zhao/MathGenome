import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalHorizontalLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0702.Holonomy.PrincipalHorizontalLift

open Set Bundle Filter
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData
open P202.ConnectionData
open scoped Topology ContDiff
universe u


open _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.DifferentialData
open Specs.Geo0702.Core.Principal
open private smooth_pair smooth_comp openChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open SmoothManifolds.LieBrackets (constant_smooth)
open private smooth_orbit castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem differential_openInclusion_surjective
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) {U : Set M} (hU : IsOpen U) (x : U) :
    Function.Surjective (differential (openManifold S U hU) S Subtype.val
      (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2 x) := by
  let T := openManifold S U hU
  have hi : IsSmoothMap T S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  obtain ⟨d, hd, hx⟩ := S.smoothStructure.property.1.1 x.val
  let e := d.subtypeRestr (s := ⟨U, hU⟩) ⟨x⟩
  have he : e ∈ T.smoothStructure.val := openChart_mem hU x d hd
  have hx' : x ∈ e.source := by simpa [e] using hx
  let E := (P202.MetricData.tangentStructure T).fiberCoordinates.equiv e he x hx'
  let D := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv d hd x.val hx
  have heq (v : TangentSpace T x) : D (differential T S Subtype.val hi x v) = E v := by
    have h := SmoothManifolds.differential_jacobian T S Subtype.val hi x _
      (SmoothManifolds.differential_spec T S Subtype.val hi x) e d he hd hx' hx E D
      ((P202.MetricData.tangentStructure T).fiberCoordinates.isCoordinates e he x hx')
      ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates d hd x.val hx)
      univ id isOpen_univ (mem_univ _) contDiffOn_id (Eventually.of_forall (fun _ => rfl)) v
    simpa using h
  intro v
  refine ⟨E.symm (D v), D.injective ?_⟩
  rw [heq, LinearEquiv.apply_symm_apply]

variable {n d : ℕ} {a : ModelKind} {M G P : Type u}
  [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  (D : SmoothPrincipalBundle S L H P)

theorem principalProjection_differential_surjective (p : P) :
    Function.Surjective (differential D.totalManifold S D.proj D.smooth_proj p) := by
  obtain ⟨c, hc, hp⟩ := D.covers (D.proj p)
  let U := c.baseSet
  let B := openManifold S U c.isOpen_baseSet
  let V := D.proj ⁻¹' U
  have hV : IsOpen V := c.isOpen_baseSet.preimage D.continuous_proj
  let p' : V := ⟨p, hp⟩
  let x : U := ⟨D.proj p, hp⟩
  let g := (c.trivialization p').2
  let s (y : U) := (c.trivialization.symm (y, g)).val
  have hsx : s x = p := by
    have h : (c.trivialization p').1 = x := Subtype.ext (c.over_base p')
    change (c.trivialization.symm (x, g)).val = p
    rw [← h]
    exact congrArg Subtype.val (c.trivialization.symm_apply_apply p')
  have hs : IsSmoothMap B D.totalManifold s := by
    obtain ⟨R, _, hr⟩ := D.smooth_charts c hc
    exact smooth_comp (smooth_comp
      (smooth_pair R id (fun _ => g)
        (SmoothManifolds.manifoldContDiff_id _ _ B.smoothStructure.property.1)
        (constant_smooth B g)) hr)
      (SmoothManifolds.exists_openSubset_smoothManifold D.totalManifold V hV).choose_spec.2.2
  have hπ : D.proj ∘ s = Subtype.val := by
    funext y
    have hy := c.over_base (c.trivialization.symm (y, g))
    rw [c.trivialization.apply_symm_apply] at hy
    exact hy.symm
  have hd := SmoothManifolds.differential_comp B D.totalManifold S s D.proj hs D.smooth_proj x
    _ _ (SmoothManifolds.differential_spec B D.totalManifold s hs x)
    (SmoothManifolds.differential_spec D.totalManifold S D.proj D.smooth_proj (s x))
  have hinc : IsDifferential B S Subtype.val x
      (hπ ▸ ((differential D.totalManifold S D.proj D.smooth_proj (s x)).comp
        (differential B D.totalManifold s hs x))) :=
    Eq.recOn hπ hd
  have huniq := (SmoothManifolds.differential_exists B S Subtype.val
    (SmoothManifolds.exists_openSubset_smoothManifold S U c.isOpen_baseSet).choose_spec.2.2 x).unique
      hinc (SmoothManifolds.differential_spec B S Subtype.val
        (SmoothManifolds.exists_openSubset_smoothManifold S U c.isOpen_baseSet).choose_spec.2.2 x)
  have hsurr := differential_openInclusion_surjective S c.isOpen_baseSet x
  rw [← huniq] at hsurr
  have hcast {f g : U → M} (h : f = g) (Q : TangentSpace B x →ₗ[ℝ] TangentSpace S (f x)) :
      (h ▸ Q : TangentSpace B x →ₗ[ℝ] TangentSpace S (g x)) = (congrFun h x ▸ Q) := by
    cases h
    rfl
  rw [hcast hπ] at hsurr
  let Q := (differential D.totalManifold S D.proj D.smooth_proj (s x)).comp
    (differential B D.totalManifold s hs x)
  have hcastSurj {y y' : M} (h : y = y')
      (K : TangentSpace B x →ₗ[ℝ] TangentSpace S y) :
      Function.Surjective (h ▸ K : TangentSpace B x →ₗ[ℝ] TangentSpace S y') ↔
        Function.Surjective K := by
    subst y'
    rfl
  have hQ : Function.Surjective Q := (hcastSurj (congrFun hπ x) Q).mp hsurr
  have h' : Function.Surjective (differential D.totalManifold S D.proj D.smooth_proj (s x)) :=
    Function.Surjective.of_comp hQ
  exact hsx ▸ h'


private theorem differential_of_constant_map
    {α β : Type u} [TopologicalSpace α] [TopologicalSpace β]
    {k l : ℕ} {b c : ModelKind} {X : SmoothManifold k b α} {Y : SmoothManifold l c β}
    (f : α → β) (p : α) (hf : ∀ q, f q = f p) : IsDifferential X Y f p 0 := by
  intro v g h r _ hr
  have hh : h = algebraMap ℝ (SmoothGerm X p) (r (f p)) := by
    apply Subtype.ext
    rw [← hr]
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun q => congrArg r (hf q)))
  change 0 = v.val h
  rw [hh, SmoothManifolds.derivation_kills_constants]

theorem principalFundamental_differential_zero (p : P) (v : PrincipalLieAlgebra L) :
    differential D.totalManifold S D.proj D.smooth_proj p
      (principalFundamental D p v) = 0 := by
  let orbit : G → P := fun g => D.action.act p g
  let w := differential L D.totalManifold orbit (smooth_orbit D p) 1
  have hπ : ∀ g, (D.proj ∘ orbit) g = (D.proj ∘ orbit) 1 :=
    fun g => (D.proj_act p g).trans (D.proj_act p 1).symm
  have hd := SmoothManifolds.differential_comp L D.totalManifold S orbit D.proj
    (smooth_orbit D p) D.smooth_proj 1 w _
    (SmoothManifolds.differential_spec L D.totalManifold orbit (smooth_orbit D p) 1)
    (SmoothManifolds.differential_spec D.totalManifold S D.proj D.smooth_proj (orbit 1))
  have hs : IsSmoothMap L S (D.proj ∘ orbit) :=
    smooth_comp (f := orbit) (g := D.proj) (smooth_orbit D p) D.smooth_proj
  have hzero := (SmoothManifolds.differential_exists L S (D.proj ∘ orbit) hs 1).unique hd
      (differential_of_constant_map (D.proj ∘ orbit) 1 hπ)
  have eq : differential D.totalManifold S D.proj D.smooth_proj (orbit 1) (w v) = 0 :=
    LinearMap.congr_fun hzero v
  have transport {x y : P} (h : x = y) (z : TangentSpace D.totalManifold x)
      (hz : differential D.totalManifold S D.proj D.smooth_proj x z = 0) :
      differential D.totalManifold S D.proj D.smooth_proj y
        (castTangent (T := D.totalManifold) h z) = 0 := by
    subst y
    exact hz
  exact transport (D.action.act_one p) (w v) eq

open private smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

theorem principalRightDifferential_projects (p : P) (h : G)
    (v : TangentSpace D.totalManifold p) :
    (D.proj_act p h) ▸
      differential D.totalManifold S D.proj D.smooth_proj (D.action.act p h)
        (principalRightDifferential D h p v) =
    differential D.totalManifold S D.proj D.smooth_proj p v := by
  let f : P → P := fun q => D.action.act q h
  let Lf := differential D.totalManifold D.totalManifold f (smooth_rightAction D h) p
  let Lg := differential D.totalManifold S D.proj D.smooth_proj (f p)
  have he : D.proj ∘ f = D.proj := funext (fun q => D.proj_act q h)
  have hd := SmoothManifolds.differential_comp D.totalManifold D.totalManifold S f D.proj
    (smooth_rightAction D h) D.smooth_proj p Lf Lg
    (SmoothManifolds.differential_spec D.totalManifold D.totalManifold f (smooth_rightAction D h) p)
    (SmoothManifolds.differential_spec D.totalManifold S D.proj D.smooth_proj (f p))
  have transportD {g₁ g₂ : P → M} (e : g₁ = g₂)
      (K : TangentSpace D.totalManifold p →ₗ[ℝ] TangentSpace S (g₁ p))
      (hK : IsDifferential D.totalManifold S g₁ p K) :
      IsDifferential D.totalManifold S g₂ p
        (e ▸ K : TangentSpace D.totalManifold p →ₗ[ℝ] TangentSpace S (g₂ p)) := by
    cases e
    exact hK
  have hh := transportD he (Lg.comp Lf) hd
  have hq := (SmoothManifolds.differential_exists D.totalManifold S D.proj
    D.smooth_proj p).unique hh
      (SmoothManifolds.differential_spec D.totalManifold S D.proj D.smooth_proj p)
  have transport {f g : P → M} (h : f = g)
      (J : TangentSpace D.totalManifold p →ₗ[ℝ] TangentSpace S (f p)) :
      (h ▸ J : TangentSpace D.totalManifold p →ₗ[ℝ] TangentSpace S (g p)) v =
        (congrFun h p ▸ J v : TangentSpace S (g p)) := by
    cases h
    rfl
  exact (transport he (Lg.comp Lf)).symm.trans (LinearMap.congr_fun hq v)

private def horizontalLinearEquiv {V W K : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ V]
    (proj : V →ₗ[ℝ] W) (lift : K →ₗ[ℝ] V) (form : V →ₗ[ℝ] K)
    (hsur : Function.Surjective proj) (hform : ∀ ξ, form (lift ξ) = ξ)
    (hproj : ∀ ξ, proj (lift ξ) = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ K) :
    LinearMap.ker form ≃ₗ[ℝ] W := by
  have hinj : Function.Injective lift := fun x y h => by
    simpa only [hform] using congrArg form h
  -- Rank-nullity identifies the vertical tangent fiber with the range of the orbit derivative.
  have hker : LinearMap.range lift = LinearMap.ker proj := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨ξ, rfl⟩
      exact hproj ξ
    · rw [LinearMap.finrank_range_of_inj hinj]
      have ht := proj.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at ht
      omega
  let pr := proj.comp (LinearMap.ker form).subtype
  refine LinearEquiv.ofBijective pr ⟨?_, ?_⟩
  · refine (LinearMap.ker_eq_bot (f := pr)).mp ?_
    apply bot_unique
    intro w hw
    have hwp : w.val ∈ LinearMap.ker proj := hw
    rw [← hker] at hwp
    obtain ⟨ξ, hξ⟩ := hwp
    have hfw : form w.val = 0 := w.property
    rw [← hξ, hform] at hfw
    change w = 0
    apply Subtype.ext
    rw [← hξ, hfw, map_zero]
    rfl
  · intro x
    obtain ⟨v, hv⟩ := hsur x
    refine ⟨⟨v - lift (form v), ?_⟩, ?_⟩
    · change form (v - lift (form v)) = 0
      rw [form.map_sub, hform, sub_self]
    · change proj (v - lift (form v)) = x
      rw [proj.map_sub, hproj, sub_zero, hv]

/-- The kernel of a principal connection on a smooth principal bundle
projects linearly and bijectively onto the base tangent fiber. -/
def principalHorizontalEquiv (conn : PrincipalConnection D) (p : P) :
    horizontalSpace D conn p ≃ₗ[ℝ] TangentSpace S (D.proj p) := by
  let V := TangentSpace D.totalManifold p
  let W := TangentSpace S (D.proj p)
  let K := PrincipalLieAlgebra L
  have hV := SmoothManifolds.tangent_dimension D.totalManifold p
  have hW := SmoothManifolds.tangent_dimension S (D.proj p)
  have hL := SmoothManifolds.tangent_dimension L (1 : G)
  letI : FiniteDimensional ℝ V := hV.1
  exact horizontalLinearEquiv (V := V) (W := W) (K := K)
    (differential D.totalManifold S D.proj D.smooth_proj p)
    (principalFundamental D p) (principalOneForm D conn.form p)
    (principalProjection_differential_surjective D p)
    (conn.reproduces p) (principalFundamental_differential_zero D p)
    (hV.2.trans (congrArg₂ Nat.add hW.2 hL.2).symm)

theorem principalHorizontalEquiv_apply (conn : PrincipalConnection D) (p : P)
    (v : horizontalSpace D conn p) :
    principalHorizontalEquiv D conn p v =
      differential D.totalManifold S D.proj D.smooth_proj p v.val :=
  rfl

theorem principalHorizontalLift_equivariant (conn : PrincipalConnection D)
    (p : P) (h : G) (x : TangentSpace S (D.proj p)) :
    principalRightDifferential D h p ((principalHorizontalEquiv D conn p).symm x).val =
      ((principalHorizontalEquiv D conn (D.action.act p h)).symm
        ((D.proj_act p h).symm ▸ x)).val := by
  let v := (principalHorizontalEquiv D conn p).symm x
  let w := principalRightDifferential D h p v.val
  have hv : principalFormEval D conn.form p (fun _ => v.val) = 0 := v.property
  have hw : w ∈ horizontalSpace D conn (D.action.act p h) := by
    change principalFormEval D conn.form (D.action.act p h) (fun _ => w) = 0
    change principalFormEval D conn.form (D.action.act p h)
      (fun _ => principalRightDifferential D h p v.val) = 0
    have he := conn.equivariant p h v.val
    change _ = principalAdjoint H h⁻¹ (principalFormEval D conn.form p (fun _ => v.val)) at he
    exact he.trans (by rw [hv, map_zero])
  let w' : horizontalSpace D conn (D.action.act p h) := ⟨w, hw⟩
  have hx : differential D.totalManifold S D.proj D.smooth_proj p v.val = x :=
    (principalHorizontalEquiv D conn p).apply_symm_apply x
  have hEq : principalHorizontalEquiv D conn (D.action.act p h) w' =
      ((D.proj_act p h).symm ▸ x : TangentSpace S (D.proj (D.action.act p h))) := by
    rw [principalHorizontalEquiv_apply]
    have hp := principalRightDifferential_projects D p h v.val
    rw [hx] at hp
    have cancel {y z : M} (e : y = z) (u : TangentSpace S y) (w : TangentSpace S z)
        (he : (e ▸ u : TangentSpace S z) = w) : u = (e.symm ▸ w : TangentSpace S y) := by
      cases e
      exact he
    exact cancel (D.proj_act p h) _ _ hp
  have he := congrArg (principalHorizontalEquiv D conn (D.action.act p h)).symm hEq
  rw [LinearEquiv.symm_apply_apply] at he
  exact congrArg Subtype.val he

private def tangentProductEquiv {V W K : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup K] [Module ℝ K]
    (f : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] K) (j : K →ₗ[ℝ] V)
    (E : LinearMap.ker F ≃ₗ[ℝ] W) (hE : ∀ x, E x = f x.val)
    (hF : ∀ ξ, F (j ξ) = ξ) (hf : ∀ ξ, f (j ξ) = 0) :
    V ≃ₗ[ℝ] (W × K) := by
  refine LinearEquiv.ofBijective (f.prod F) ⟨?_, ?_⟩
  · intro x y h
    have h₁ : f x = f y := congrArg Prod.fst h
    have h₂ : F x = F y := congrArg Prod.snd h
    have hzF : F (x - y) = 0 := by rw [map_sub, h₂, sub_self]
    have hz : E ⟨x - y, hzF⟩ = 0 := by rw [hE, map_sub, h₁, sub_self]
    have hsub := E.injective (hz.trans E.map_zero.symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hsub)
  · intro x
    refine ⟨(E.symm x.1).val + j x.2, ?_⟩
    apply Prod.ext
    · change f ((E.symm x.1).val + j x.2) = x.1
      rw [map_add, hf, add_zero, ← hE, LinearEquiv.apply_symm_apply]
    · change F ((E.symm x.1).val + j x.2) = x.2
      rw [map_add, hF, show F (E.symm x.1).val = 0 from (E.symm x.1).property, zero_add]

private def principalTangentEquiv (conn : PrincipalConnection D) (p : P) :
    TangentSpace D.totalManifold p ≃ₗ[ℝ]
      (TangentSpace S (D.proj p) × PrincipalLieAlgebra L) :=
  tangentProductEquiv (V := TangentSpace D.totalManifold p) (W := TangentSpace S (D.proj p))
    (K := PrincipalLieAlgebra L) (differential D.totalManifold S D.proj D.smooth_proj p)
    (principalOneForm D conn.form p) (principalFundamental D p)
    (principalHorizontalEquiv D conn p) (principalHorizontalEquiv_apply D conn p)
    (conn.reproduces p) (principalFundamental_differential_zero D p)

open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open _root_.SmoothManifolds.SectionExtension
open scoped ContDiff

set_option maxHeartbeats 1200000 in
/-- Smoothness of the coordinate representatives of the form on smooth
fields suffices for smoothness of its pointwise horizontal lifts. -/
theorem principalHorizontalLift_smooth (conn : PrincipalConnection D)
    (hEval : ∀ (Y : Field D.totalManifold) p,
      VectorSmoothAt D.totalManifold.smoothStructure.val (fun q =>
        principalLieCoordinates L (principalOneForm D conn.form q (Y.val q))) p)
    {U : Set M} {hU : IsOpen U} (X : LocalSection (tangentBundle S) U hU) :
    ManifoldSmooth (openSubsetAtlas D.totalManifold.smoothStructure.val
      (D.proj ⁻¹' U) (hU.preimage D.continuous_proj))
      (tangentBundle D.totalManifold).totalManifold.smoothStructure.val
      (fun p => (⟨p.val, ((principalHorizontalEquiv D conn p.val).symm
        (X.val ⟨D.proj p.val, p.property⟩)).val⟩ :
        TotalSpace (Euclidean (n + d)) (TangentSpace D.totalManifold))) := by
  classical
  let T := D.totalManifold
  let BT := tangentBundle T
  let BS := tangentBundle S
  let V := D.proj ⁻¹' U
  let lift (p : P) := ((principalHorizontalEquiv D conn p).symm
    (totalSection X.val (D.proj p))).val
  have hs : ManifoldSmoothOn T.smoothStructure.val BT.totalManifold.smoothStructure.val
      (fun p => (⟨p, lift p⟩ : TotalSpace (Euclidean (n + d)) (TangentSpace T))) V := by
    intro p hp
    obtain ⟨i, hi⟩ := BT.covers p
    obtain ⟨j, hj⟩ := BS.covers (D.proj p)
    have hiO : IsOpen (BT.baseSet i) :=
      BT.trivialization_baseSet i ▸ (BT.trivialization i).open_baseSet
    have hjO : IsOpen (BS.baseSet j) :=
      BS.trivialization_baseSet j ▸ (BS.trivialization j).open_baseSet
    let b := SmoothManifolds.ConstantRankBundles.trivializationFrame BT i
    obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.local_frame_representative BT b ⟨p, hi⟩
    let W := Euclidean n × Euclidean d
    let coords (q : P) (v : TangentSpace S (D.proj q)) : Euclidean n :=
      ((BS.trivialization j) ⟨D.proj q, v⟩).2
    -- The global representatives supply smooth columns on a neighborhood of p.
    let col (k : Fin (n + d)) (q : P) : W :=
      (coords q (differential T S D.proj D.smooth_proj q ((Y k).val q)),
        principalLieCoordinates L (principalOneForm D conn.form q ((Y k).val q)))
    let op (q : P) : Euclidean (n + d) →L[ℝ] W :=
      ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + d) => ℝ) k).smulRight (col k q)
    have coordsDiff (k : Fin (n + d)) :
        VectorSmoothAt T.smoothStructure.val (fun q => (col k q).1) p := by
      let R := P202.MetricData.tangentRealization S
      let := (P202.MetricData.tangentStructure S).topology
      let v (q : P) := differential T S D.proj D.smooth_proj q ((Y k).val q)
      let f (q : P) : TotalSpace (Euclidean n) (TangentSpace S) := ⟨D.proj q, v q⟩
      have hf : ManifoldSmoothAt T.smoothStructure.val BS.totalManifold.smoothStructure.val f p :=
        SmoothManifolds.manifoldContDiffAt_comp
          (P202.MetricData.tangentStructure S).manifold.smoothStructure.property.1.1
          (P202.Geometry.PullbackConnections.differential_field_smooth D.proj D.smooth_proj (Y k) p)
          (R.smooth_from_original ⟨D.proj p, v p⟩)
      exact VectorSmoothAt.comp (g := f) BS.totalManifold.smoothStructure.property.1.1
        (SmoothManifolds.Frames.trivializationCoordinates_smoothAt BS j (f p) hj) hf
    have hop : VectorSmoothAt T.smoothStructure.val op p := by
      apply VectorSmoothAt.sum
      intro k
      exact ((coordsDiff k).prod (hEval (Y k) p)).postcomp
        (contDiff_const.smulRight contDiff_id)
    let e (q : P) (hqi : q ∈ BT.baseSet i) (hqj : D.proj q ∈ BS.baseSet j) :
        Euclidean (n + d) ≃ₗ[ℝ] W :=
      ((BT.fiberCoordinates i q hqi).symm.trans (principalTangentEquiv D conn q)).trans
        ((BS.fiberCoordinates j (D.proj q) hqj).prodCongr (principalLieCoordinates L))
    -- On the common chart neighborhood the operator represents (dπ, ω).
    have hOp : ∀ᶠ q in 𝓝 p, ∀ (hqi : q ∈ BT.baseSet i) (hqj : D.proj q ∈ BS.baseSet j),
        op q = (e q hqi hqj).toContinuousLinearEquiv.toContinuousLinearMap := by
      filter_upwards [Filter.eventually_all.mpr hY] with q he hqi hqj
      apply ContinuousLinearMap.ext
      intro z
      have hz := (Pi.basisFun ℝ (Fin (n + d))).sum_equivFun z
      rw [← hz]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [Pi.basisFun_apply]
      have hb := he k
      rw [totalSection_of_mem _ _ hqi] at hb
      simp only [op, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, col]
      change _ = (e q hqi hqj) (Pi.single k 1)
      rw [hb]
      let w := (BT.fiberCoordinates i q hqi).symm (Pi.single k 1)
      have hw : b.section_ k ⟨q, hqi⟩ = w := by
        change (BT.fiberCoordinates i q hqi).symm ((Pi.basisFun ℝ (Fin (n + d))) k) = w
        rw [Pi.basisFun_apply]
      rw [hw]
      change (coords q (differential T S D.proj D.smooth_proj q w),
          principalLieCoordinates L (principalOneForm D conn.form q w)) =
        (BS.fiberCoordinates j (D.proj q) hqj (differential T S D.proj D.smooth_proj q w),
          principalLieCoordinates L (principalOneForm D conn.form q w))
      exact Prod.ext (BS.fiberCoordinates_apply j _ hqj _).symm rfl
    have hInv : (op p).IsInvertible := by
      rw [hOp.self_of_nhds hi hj]
      exact ContinuousLinearMap.isInvertible_equiv
    have hX : VectorSmoothAt T.smoothStructure.val
        (fun q => coords q (totalSection X.val (D.proj q))) p := by
      have h := coordinates_smoothAt BS j hj (totalSection_smooth BS hU X.val X.property _ hp)
      exact h.comp (g := D.proj) S.smoothStructure.property.1.1 (D.smooth_proj p)
    apply smoothAt_of_coordinates BT i hi
    apply ((hop.inverse hInv).clm_apply ((hX.prod (VectorSmoothAt.const _ (0 : Euclidean d) p)))).congr
    filter_upwards [hiO.mem_nhds hi, (D.smooth_proj p).1.preimage_mem_nhds (hjO.mem_nhds hj), hOp]
      with q hqi hqj hEq
    rw [hEq hqi hqj, ContinuousLinearMap.inverse_equiv]
    apply (e q hqi hqj).injective
    change (e q hqi hqj) ((e q hqi hqj).symm (coords q _, 0)) =
      (e q hqi hqj) (((BT.trivialization i) ⟨q, lift q⟩).2)
    rw [LinearEquiv.apply_symm_apply, ← BT.fiberCoordinates_apply i q hqi]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · change coords q (totalSection X.val (D.proj q)) =
        BS.fiberCoordinates j (D.proj q) hqj (differential T S D.proj D.smooth_proj q (lift q))
      have hproj : differential T S D.proj D.smooth_proj q (lift q) =
          totalSection X.val (D.proj q) :=
        (principalHorizontalEquiv D conn q).apply_symm_apply _
      rw [hproj]
      exact (BS.fiberCoordinates_apply j _ hqj _).symm
    · change (0 : Euclidean d) = principalLieCoordinates L (principalOneForm D conn.form q (lift q))
      rw [show principalOneForm D conn.form q (lift q) = 0 from
        ((principalHorizontalEquiv D conn q).symm _).property, map_zero]
  have h := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ V
    (hU.preimage D.continuous_proj)).mp hs
  have heq : (fun p : V => (⟨p.val, lift p.val⟩ :
      TotalSpace (Euclidean (n + d)) (TangentSpace D.totalManifold))) =
      (fun p : V => ⟨p.val, ((principalHorizontalEquiv D conn p.val).symm
        (X.val ⟨D.proj p.val, p.property⟩)).val⟩) := by
    funext p
    dsimp only [lift]
    rw [totalSection_of_mem X.val _ p.property]
  rw [heq] at h
  exact h

theorem principalHorizontalLift_spec :
    Specs.Geo0702.Holonomy.PrincipalHorizontalLift.HorizontalLift.{u} := by
  intro n d a M G P _ _ _ _ S L H D conn
  exact ⟨principalHorizontalEquiv D conn, principalHorizontalEquiv_apply D conn,
    principalHorizontalLift_equivariant D conn, fun h _ _ X =>
      principalHorizontalLift_smooth D conn h X⟩

end Geo0702.Holonomy.PrincipalHorizontalLift
