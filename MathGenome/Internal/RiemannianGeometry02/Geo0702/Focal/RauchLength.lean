import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.RauchLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalTransfer
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMinimum
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace Geo0702.Focal.RauchLength

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveConnectionData P202.ConnectionData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData
open Specs.Geo0702.Focal.RauchLength Specs.Geo0702.Focal.FocalTransfer
open Specs.Geo0702.Index.ParallelReduction
open Geo0702.Index.ParallelReduction

open private initial_isometry initial_velocity projection_split tangent_perpendicular
  dot_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix
open private AxisKernel radialFrame radial_mem_iff segment_eq_restriction parallel_coordinates_constant
  restrict_normalJet extend_normalJet from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalTransfer

universe u

variable {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
  {b : ℝ}

private theorem normalProjection_eq_zero (c : NormalSegment D b)
    (hdim : n + 1 = m) {z : TangentSpace T (f c.point)}
    (hz : pairing h (f c.point) c.normal.val z = 0) :
    Specs.Geo0702.Immersion.ImmersionData.normalProjection D.immersion
      D.geometry.ambientMetric D.geometry.splitting c.point z = 0 := by
  let B := normalBundle D
  letI := B.topology
  have hrank := SmoothManifolds.ConstantRankBundles.finrank_fiber B.bundle c.point
  have hr : m - n = 1 := by omega
  rw [hr] at hrank
  have hunit : pairing h (f c.point) c.normal.val c.normal.val = 1 := by
    rw [← initial_velocity c, initial_isometry c]
    exact c.unitSpeed c.segment.left
  have hn : c.normal ≠ 0 := by
    intro he
    rw [he] at hunit
    simp only [Submodule.coe_zero, map_zero, zero_ne_one] at hunit
  let w := Specs.Geo0702.Immersion.ImmersionData.normalProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting c.point z
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hrank hn w
  have hw := congrArg (pairing h (f c.point) c.normal.val) (projection_split c z)
  rw [map_add, tangent_perpendicular c, zero_add, hz] at hw
  change pairing h (f c.point) c.normal.val w.val = 0 at hw
  rw [← ha, Submodule.coe_smul, map_smul, hunit, smul_eq_mul, mul_one] at hw
  change w = 0
  rw [← ha, hw, zero_smul]

private theorem tangentSpace_eq_top (c : NormalSegment D b) (hdim : n + 1 = m) :
    initialTangentSpace c = ⊤ := by
  apply top_unique
  intro x _
  change c.initialFiber x.val ∈ initialTangent D c.point
  have hp : pairing h (f c.point) c.normal.val (c.initialFiber x.val) = 0 := by
    rw [← initial_velocity c, initial_isometry c]
    exact x.property
  have hs := projection_split c (c.initialFiber x.val)
  rw [normalProjection_eq_zero c hdim hp, Submodule.coe_zero, add_zero] at hs
  exact LinearMap.mem_range.mpr ⟨_, hs⟩

private theorem pairing_self_nonneg {a : SmoothManifolds.ModelKind} {k : ℕ}
    {X : Type u} [TopologicalSpace X] {A : SmoothManifold k a X}
    (G : RiemannianMetric A) (p : X) (x : TangentSpace A p) :
    0 ≤ pairing G p x x := by
  by_cases hx : x = 0
  · simp [hx, pairing]
  · exact (G.positive p x hx).le

private theorem normalized_bound {B Q Q' : ℝ} (pos : 0 < B)
    (unit : ∀ r : ℝ, r ^ 2 * B = 1 → r ^ 2 * Q ≤ r ^ 2 * Q') :
    Q ≤ Q' := by
  let a := (Real.sqrt B)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have hu : a ^ 2 * B = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  exact le_of_mul_le_mul_left (unit a hu) (pow_pos ha 2)

private theorem radialPairing_smul (c : NormalSegment D b) (t : Icc (0 : ℝ) b)
    (r : ℝ) (x : c.radialPerpendicular t) :
    radialPairing c t (r • x) (r • x) = r ^ 2 * radialPairing c t x x := by
  simp only [radialPairing, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem radialCurvature_smul (c : NormalSegment D b) (t : Icc (0 : ℝ) b)
    (r : ℝ) (x : c.radialPerpendicular t) :
    radialCurvature c t (r • x) = r ^ 2 * radialCurvature c t x := by
  simp only [radialCurvature, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem initialShape_smul (c : NormalSegment D b)
    (r : ℝ) (x : c.radialPerpendicular c.segment.left) :
    initialShape c (r • x) = r ^ 2 * initialShape c x := by
  simp only [initialShape, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem independentIsMatched : IndependentIsMatched.{u} := by
  intro n n' m M M' N N' _ _ _ _ S S' T T' f f' g g' h h' D D' b c c' hdim hc P
  have ht : initialTangentSpace c' = ⊤ := tangentSpace_eq_top c' hdim
  have hto (x : initialTangentSpace c) :
      P.equiv c.segment.left x.val ∈ initialTangentSpace c' := by rw [ht]; trivial
  refine ⟨fun x hx => hto ⟨x, hx⟩, ?_, ?_⟩
  · intro t x
    by_cases hx : x = 0
    · subst x
      rw [map_zero]
      have h₁ := radialCurvature_smul c t 0 0
      have h₂ := radialCurvature_smul c' t 0 0
      simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] at h₁ h₂
      rw [h₁, h₂]
    have hp : 0 < radialPairing c t x x :=
      h.positive _ x.val (fun e => hx (Subtype.ext e))
    apply normalized_bound hp
    intro r hr
    let y := P.equiv t x
    have hi : radialPairing c' t y y = radialPairing c t x x := P.preservesPairing t x x
    have hu : radialPairing c t (r • x) (r • x) = 1 :=
      (radialPairing_smul c t r x).trans hr
    have hu' : radialPairing c' t (r • y) (r • y) = 1 :=
      (radialPairing_smul c' t r y).trans ((congrArg (r ^ 2 * ·) hi).trans hr)
    have he := hc.1 t (r • x) (r • y) hu hu'
    rw [radialCurvature_smul, radialCurvature_smul] at he
    exact he
  · intro x hx
    let y := P.equiv c.segment.left x
    by_cases hzero : x = 0
    · rw [hzero, map_zero]
      have h₁ := initialShape_smul c 0 0
      have h₂ := initialShape_smul c' 0 0
      simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] at h₁ h₂
      rw [h₁, h₂]
    have hp : 0 < radialPairing c c.segment.left x x :=
      h.positive _ x.val (fun e => hzero (Subtype.ext e))
    apply normalized_bound hp
    intro r hr
    have hi : radialPairing c' c'.segment.left y y = radialPairing c c.segment.left x x :=
      P.preservesPairing c.segment.left x x
    have hu := (radialPairing_smul c c.segment.left r x).trans hr
    have hu' := (radialPairing_smul c' c'.segment.left r y).trans
      ((congrArg (r ^ 2 * ·) hi).trans hr)
    have hxy := hc.2 (r • (⟨x, hx⟩ : initialTangentSpace c))
      (r • (⟨y, hto ⟨x, hx⟩⟩ : initialTangentSpace c')) hu hu'
    change initialShape c (r • x) ≤ initialShape c' (r • y) at hxy
    rw [initialShape_smul, initialShape_smul] at hxy
    exact hxy

private theorem value_eq_zero_of_length (c : NormalSegment D b) (J : c.segment.Field)
    (t : Icc (0 : ℝ) b) (hj : fieldLength c J t = 0) : J t = 0 := by
  by_contra hn
  exact (Real.sqrt_pos.mpr (h.positive _ _ hn)).ne' hj

theorem zeroInitialLength : ZeroInitialLength.{u} := by
  intro n m M N _ _ S T f g h D b c hdim J hJ hzero
  obtain ⟨V, hJV⟩ := hJ
  obtain ⟨P, i, A, B, hiso, haxis, _, hdata, _, hfields, _, _⟩ :=
    Geo0702.Focal.FocalMatrix.focalMatrix c
  obtain ⟨v, hv, _⟩ := (hfields J V).mp hJV
  have hz := value_eq_zero_of_length c J c.segment.left hzero
  have hx := (hdata v).1
  rw [← hv.1, hz, map_zero] at hx
  have ht := D.immersion.injective c.point (hx.symm.trans (map_zero _).symm)
  have hp : pairing h (f c.point) c.normal.val
      (c.initialFiber (P c.segment.left v.val)) = 0 := by
    rw [← initial_velocity c, initial_isometry c]
    exact ((radial_mem_iff c _ i (hiso _) (haxis _) _).mpr v.property)
  have hs := projection_split c (c.initialFiber (P c.segment.left v.val))
  rw [ht, map_zero, normalProjection_eq_zero c hdim hp, Submodule.coe_zero, add_zero] at hs
  have hv0 : v = 0 := by
    apply Subtype.ext
    exact (P c.segment.left).injective ((c.initialFiber).injective
      (hs.symm.trans ((map_zero c.initialFiber).symm.trans
        (congrArg c.initialFiber (map_zero (P c.segment.left))).symm)))
  subst v
  funext t
  change J t = 0
  simpa only [map_zero, Submodule.coe_zero] using hv.1 t

theorem rauchLengthAtZero : RauchLengthAtZero.{u} := by
  intro n n' m M M' N N' _ _ _ _ S S' T T' f f' g g' h h' D D' b b' c c' _ J J' _ _ he _
  exact he.ge

open scoped Matrix
open private dot_single clamped_parallel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

/-- Reflection in the hyperplane perpendicular to the difference of two
equal-length vectors, with the identity used for coincident vectors. -/
private theorem dot_isometry_between (x y : Euclidean m) (he : dot x x = dot y y) :
    ∃ A : Euclidean m ≃ₗ[ℝ] Euclidean m,
      A x = y ∧ (∀ v w, dot (A v) (A w) = dot v w) ∧
      ∀ v, dot v x = dot v y → A v = v := by
  classical
  by_cases hxy : x = y
  · subst y
    exact ⟨LinearEquiv.refl ℝ _, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let z := x - y
  let d := z ⬝ᵥ z
  have hd : d ≠ 0 := fun e => hxy (sub_eq_zero.mp (dotProduct_self_eq_zero.mp e))
  let form : Euclidean m →ₗ[ℝ] ℝ :=
    ⟨⟨fun v => z ⬝ᵥ v, fun v w => dotProduct_add z v w⟩,
      fun r v => dotProduct_smul r z v⟩
  let L : Euclidean m →ₗ[ℝ] Euclidean m :=
    LinearMap.id - form.smulRight ((2 / d : ℝ) • z)
  have hL (v : Euclidean m) : L v = v - (2 * (z ⬝ᵥ v) / d) • z := by
    change v - (z ⬝ᵥ v) • ((2 / d : ℝ) • z) = _
    rw [smul_smul, mul_comm (z ⬝ᵥ v), div_mul_eq_mul_div]
  have hpres (v w : Euclidean m) : dot (L v) (L w) = dot v w := by
    change L v ⬝ᵥ L w = v ⬝ᵥ w
    simp only [hL, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v z]
    have hd0 : z ⬝ᵥ z ≠ 0 := hd
    field_simp [hd, hd0]
    ring
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    change L v = 0 at hv
    have hz := hpres v v
    rw [hv] at hz
    apply dotProduct_self_eq_zero.mp
    change v ⬝ᵥ v = 0
    simpa [dot, dotProduct] using hz.symm
  let A := LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).mp hinj⟩
  refine ⟨A, ?_, hpres, ?_⟩
  · change L x = y
    rw [hL]
    have hd' : d = 2 * (z ⬝ᵥ x) := by
      change (x - y) ⬝ᵥ (x - y) = _
      change x ⬝ᵥ x = y ⬝ᵥ y at he
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct,
        dotProduct_comm x y, he]
      ring
    rw [← hd', div_self hd, one_smul]
    exact sub_sub_cancel _ _
  · intro v hv
    change L v = v
    change v ⬝ᵥ x = v ⬝ᵥ y at hv
    rw [hL, dotProduct_comm z v, show v ⬝ᵥ z = 0 by
      rw [dotProduct_sub, hv, sub_self], mul_zero, zero_div, zero_smul, sub_zero]

private theorem exists_parallelIsometry (c : NormalSegment D b) (c' : NormalSegment D' b)
    (s : Icc (0 : ℝ) b) (x : c.radialPerpendicular s) (y : c'.radialPerpendicular s)
    (he : radialPairing c s x x = radialPairing c' s y y) :
    ∃ P : ParallelIsometry c c', P.equiv s x = y := by
  classical
  rcases c with ⟨p, ν, γ, starts, unit⟩
  rcases c' with ⟨p', ν', γ', starts', unit'⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  obtain ⟨I', q', hsub', hq', heq'⟩ := γ'.extends_geodesic
  have e := segment_eq_restriction γ hq hsub heq
  have e' := segment_eq_restriction γ' hq' hsub' heq'
  generalize γ.ordered = hb at *
  generalize γ'.ordered = hb' at *
  subst γ
  subst γ'
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let γ' := restrictSegmentValue D'.geometry.ambientLeviCivita I' q' hq' hb' hsub'
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  let c' : NormalSegment D' b := ⟨p', ν', γ', starts', unit'⟩
  change ∃ P : ParallelIsometry c c', P.equiv s x = y
  obtain ⟨F, hF⟩ := exists_adaptedFrame h D.geometry.isAmbientLeviCivita I q hq (hsub γ.left.property)
  obtain ⟨i, hi⟩ := hF (unit γ.left)
  obtain ⟨F', hF'⟩ := exists_adaptedFrame h' D'.geometry.isAmbientLeviCivita I' q' hq' (hsub' γ'.left.property)
  obtain ⟨j, hj⟩ := hF' (unit' γ'.left)
  let B (t : Icc (0 : ℝ) b) :=
    radialFrame c (F.atTime t.val) i (F.orthonormal _ (hsub t.property)) (hi _ (hsub t.property))
  let B' (t : Icc (0 : ℝ) b) :=
    radialFrame c' (F'.atTime t.val) j (F'.orthonormal _ (hsub' t.property)) (hj _ (hsub' t.property))
  let a : Euclidean m := ((B s).symm x).val
  let a' : Euclidean m := ((B' s).symm y).val
  let ei : Euclidean m := Pi.single i 1
  let ej : Euclidean m := Pi.single j 1
  have haxis : dot ei ei = dot ej ej := by simp [ei, ej, dot_single]
  obtain ⟨U, hU, hUiso, _⟩ := dot_isometry_between ei ej haxis
  have hnorm : dot (U a) (U a) = dot a' a' := by
    rw [hUiso]
    have h₁ := F.orthonormal s.val (hsub s.property) a a
    have h₂ := F'.orthonormal s.val (hsub' s.property) a' a'
    have hax : F.atTime s.val a = x.val := congrArg Subtype.val ((B s).apply_symm_apply x)
    have hay : F'.atTime s.val a' = y.val := congrArg Subtype.val ((B' s).apply_symm_apply y)
    rw [hax] at h₁
    rw [hay] at h₂
    exact h₁.symm.trans (he.trans h₂)
  obtain ⟨V, hV, hViso, hVfix⟩ := dot_isometry_between (U a) a' hnorm
  have hay : a' j = 0 := ((B' s).symm y).property
  have hax : a i = 0 := ((B s).symm x).property
  have hfix : V ej = ej := by
    apply hVfix
    rw [show dot ej (U a) = dot a ei by
          change ej ⬝ᵥ U a = _
          rw [dotProduct_comm, ← hU]
          exact hUiso a ei,
        show dot ej a' = dot a' ej from dotProduct_comm _ _]
    rw [dot_single, dot_single, hax, hay]
  let L := U.trans V
  have hL (v w : Euclidean m) : dot (L v) (L w) = dot v w :=
    (hViso _ _).trans (hUiso _ _)
  have hLe : L ei = ej := by change V (U ei) = ej; rw [hU, hfix]
  have hcoords (v : Euclidean m) : L v j = v i := by
    have hh := hL v ei
    rw [hLe, dot_single, dot_single] at hh
    exact hh
  let A : AxisKernel i ≃ₗ[ℝ]
      AxisKernel j :=
    { toFun := fun v => ⟨L v.val, (hcoords v.val).trans v.property⟩
      invFun := fun w => ⟨L.symm w.val, (hcoords (L.symm w.val)).symm.trans
        (congrFun (L.apply_symm_apply w.val) j |>.trans w.property)⟩
      left_inv := fun v => Subtype.ext (L.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (L.apply_symm_apply w.val)
      map_add' := fun v w => Subtype.ext (L.map_add v.val w.val)
      map_smul' := fun r v => Subtype.ext (L.map_smul r v.val) }
  let P : ParallelIsometry c c' :=
    { equiv := fun t => (B t).symm.trans (A.trans (B' t))
      preservesPairing := by
        intro t v w
        have hv : F.atTime t.val ((B t).symm v).val = v.val :=
          congrArg Subtype.val ((B t).apply_symm_apply v)
        have hw : F.atTime t.val ((B t).symm w).val = w.val :=
          congrArg Subtype.val ((B t).apply_symm_apply w)
        change pairing h' (q' t.val).1 (F'.atTime t.val (L ((B t).symm v).val))
          (F'.atTime t.val (L ((B t).symm w).val)) = pairing h (q t.val).1 v.val w.val
        rw [F'.orthonormal _ (hsub' t.property), hL, ← F.orthonormal _ (hsub t.property), hv, hw]
      parallel := by
        intro X hX
        have hconst := parallel_coordinates_constant hq hb hsub F (fun t => (X t).val) hX
        have heq (t : Icc (0 : ℝ) b) : ((B t).symm (X t)) = (B γ.left).symm (X γ.left) :=
          Subtype.ext (hconst t)
        intro r hr
        have hfield : (fun t : Icc (0 : ℝ) b => ((B t).symm.trans (A.trans (B' t)) (X t)).val) =
            fun t : Icc (0 : ℝ) b => F'.atTime t.val (L ((B γ.left).symm (X γ.left)).val) := by
          funext t
          change F'.atTime t.val (L ((B t).symm (X t)).val) = _
          rw [heq t]
        rw [hfield]
        exact clamped_parallel h' hq' hb' hsub' F' Subset.rfl hr _ }
  refine ⟨P, ?_⟩
  change B' s (A ((B s).symm x)) = y
  rw [show A ((B s).symm x) = (B' s).symm y from Subtype.ext hV,
    LinearEquiv.apply_symm_apply]

private def lengthSquared (c : NormalSegment D b) (J : c.segment.Field) (r : ℝ) : ℝ :=
  let t := projIcc 0 b c.segment.ordered.le r
  pairing h (c.segment.phase t).1 (J t) (J t)

private theorem lengthSquared_at (c : NormalSegment D b) (J : c.segment.Field)
    (t : Icc (0 : ℝ) b) :
    lengthSquared c J t.val = pairing h (c.segment.phase t).1 (J t) (J t) := by
  unfold lengthSquared
  rw [projIcc_of_mem c.segment.ordered.le t.property]

private theorem lengthSquared_derivative (c : NormalSegment D b) (J V : c.segment.Field)
    (hJV : c.IsNormalJacobiJet J V) (t : Icc (0 : ℝ) b) :
    HasDerivWithinAt (lengthSquared c J)
      (2 * pairing h (c.segment.phase t).1 (V t) (J t)) (Icc 0 b) t.val := by
  rcases c with ⟨p, ν, γ, starts, unit⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have e := segment_eq_restriction γ hq hsub heq
  generalize γ.ordered = hb at *
  subst γ
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  change HasDerivWithinAt (lengthSquared c J) _ _ _
  obtain ⟨F, _⟩ := exists_adaptedFrame h D.geometry.isAmbientLeviCivita I q hq (hsub γ.left.property)
  let X (K : γ.Field) := clampCoordinates γ (coordinates γ (fun r => F.atTime r.val) K)
  have hd : HasDerivWithinAt (X J) (X V t.val) (Icc 0 b) t.val :=
    ((jacobi_jet_iff h hq hb hsub F D.geometry.isAmbientLeviCivita
      (ambientCurvature D) J V).mp hJV.1 t.val t.property).1
  have hx (K : γ.Field) : X K t.val = (F.atTime t.val).symm (K t) := by
    change (F.atTime (projIcc 0 b hb.le t.val).val).symm (K (projIcc 0 b hb.le t.val)) = _
    rw [projIcc_of_mem hb.le t.property]
  have hi (r : ℝ) : dot (X J r) (X J r) = lengthSquared c J r := by
    let w := projIcc 0 b hb.le r
    have hiso := F.orthonormal w.val (hsub w.property) ((F.atTime w.val).symm (J w))
      ((F.atTime w.val).symm (J w))
    rw [LinearEquiv.apply_symm_apply] at hiso
    exact hiso.symm
  have hiso (K L : γ.Field) :
      dot (X K t.val) (X L t.val) = pairing h (γ.phase t).1 (K t) (L t) := by
    rw [hx, hx]
    have he := F.orthonormal t.val (hsub t.property) ((F.atTime t.val).symm (K t))
      ((F.atTime t.val).symm (L t))
    simp only [LinearEquiv.apply_symm_apply] at he
    change _ = pairing h (q t.val).1 (K t) (L t)
    exact he.symm
  have hdot := dot_derivative hd hd
  have hsym : pairing h (γ.phase t).1 (J t) (V t) =
      pairing h (γ.phase t).1 (V t) (J t) := h.symmetric _ _ _
  rw [hiso, hiso, hsym, ← two_mul,
    show (fun r => dot (X J r) (X J r)) = lengthSquared c J from funext hi] at hdot
  exact hdot

private theorem prefix_focalFree (c : NormalSegment D b)
    (hfree : ∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t)
    {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) :
    ∀ r : Icc (0 : ℝ) s, 0 < r.val → ¬ (initialSegment c hs hsb).IsFocalAt r := by
  intro r hr
  rintro ⟨_, K, ⟨W, hKW⟩, hK, hKr⟩
  obtain ⟨K₁, W₁, hKW₁, hres⟩ := extend_normalJet c hs hsb K W hKW
  apply hfree (timeInclusion hsb r) hr
  refine ⟨hr, K₁, ⟨W₁, hKW₁⟩, ?_, (hres r).1.trans hKr⟩
  intro he
  apply hK
  funext a
  exact (hres a).1.symm.trans (congrFun he (timeInclusion hsb a))

private theorem logarithmic_rate_le (c : NormalSegment D b) (c' : NormalSegment D' b)
    (hdim : n' + 1 = m) (hcomp : IndependentComparison c c')
    (hfree : ∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c'.IsFocalAt t)
    (J V : c.segment.Field) (J' V' : c'.segment.Field)
    (hJV : c.IsNormalJacobiJet J V) (hJV' : c'.IsNormalJacobiJet J' V')
    (s : Icc (0 : ℝ) b) (hs : 0 < s.val)
    (hn : J s ≠ 0) (hn' : J' s ≠ 0) :
    pairing h' (c'.segment.phase s).1 (V' s) (J' s) / lengthSquared c' J' s.val ≤
      pairing h (c.segment.phase s).1 (V s) (J s) / lengthSquared c J s.val := by
  let d := initialSegment c hs s.property.2
  let d' := initialSegment c' hs s.property.2
  let K : d.segment.Field := fun t => J (timeInclusion s.property.2 t)
  let W : d.segment.Field := fun t => V (timeInclusion s.property.2 t)
  let K' : d'.segment.Field := fun t => J' (timeInclusion s.property.2 t)
  let W' : d'.segment.Field := fun t => V' (timeInclusion s.property.2 t)
  have hk : d.IsNormalJacobiJet K W := restrict_normalJet c hs s.property.2 J V hJV
  have hk' : d'.IsNormalJacobiJet K' W' := restrict_normalJet c' hs s.property.2 J' V' hJV'
  obtain ⟨U, hU, hgreen⟩ := Geo0702.Focal.FocalMatrix.focalGreen d K W hk
  obtain ⟨U', hU', hgreen'⟩ := Geo0702.Focal.FocalMatrix.focalGreen d' K' W' hk'
  let a := (fieldLength c J s)⁻¹
  let a' := (fieldLength c' J' s)⁻¹
  have hq : 0 < pairing h (c.segment.phase s).1 (J s) (J s) := h.positive _ _ hn
  have hq' : 0 < pairing h' (c'.segment.phase s).1 (J' s) (J' s) := h'.positive _ _ hn'
  have ha : a ^ 2 = (pairing h (c.segment.phase s).1 (J s) (J s))⁻¹ := by
    dsimp [a, fieldLength]
    rw [inv_pow, Real.sq_sqrt hq.le]
  have ha' : a' ^ 2 = (pairing h' (c'.segment.phase s).1 (J' s) (J' s))⁻¹ := by
    dsimp [a', fieldLength]
    rw [inv_pow, Real.sq_sqrt hq'.le]
  have hperp := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c J).mp hJV.2.1
  have hperp' := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c' J').mp hJV'.2.1
  let x : c.radialPerpendicular s := a • ⟨J s, hperp.1 s⟩
  let y : c'.radialPerpendicular s := a' • ⟨J' s, hperp'.1 s⟩
  have hunit : radialPairing c s x x = 1 := by
    rw [show x = a • (⟨J s, hperp.1 s⟩ : c.radialPerpendicular s) from rfl,
      radialPairing_smul, ha]
    exact inv_mul_cancel₀ hq.ne'
  have hunit' : radialPairing c' s y y = 1 := by
    rw [show y = a' • (⟨J' s, hperp'.1 s⟩ : c'.radialPerpendicular s) from rfl,
      radialPairing_smul, ha']
    exact inv_mul_cancel₀ hq'.ne'
  obtain ⟨P, hP⟩ := exists_parallelIsometry c c' s x y (hunit.trans hunit'.symm)
  -- Transfer the unscaled original field with the isometry just chosen.
  obtain ⟨Y, hY, hineq⟩ := Geo0702.Focal.FocalTransfer.indexComparison c c' P (independentIsMatched c c' hdim hcomp P)
    hs s.property.2 U
  -- Compare at the actual barred endpoint using a rescaling of the competitor.
  let ρ := a / a'
  have ha'pos : 0 < a' := inv_pos.mpr (Real.sqrt_pos.mpr hq')
  have hYend : (ρ • Y : d'.admissibleFields).val.val d'.segment.right = J' s := by
    obtain ⟨hm, he⟩ := hY d.segment.right
    change Y.val.val d'.segment.right =
      (P.equiv s ⟨U.val.val d.segment.right, hm⟩).val at he
    have hu : U.val.val d.segment.right = J s := congrFun hU d.segment.right
    have hval := congrArg Subtype.val hP
    change (P.equiv s (a • (⟨J s, hperp.1 s⟩ : c.radialPerpendicular s))).val =
      a' • J' s at hval
    rw [map_smul, Submodule.coe_smul] at hval
    have hsub : (⟨U.val.val d.segment.right, hm⟩ : c.radialPerpendicular s) =
        ⟨J s, hperp.1 s⟩ := Subtype.ext hu
    change ρ • Y.val.val d'.segment.right = J' s
    rw [he, hsub]
    have hscl : ρ = a'⁻¹ * a := by dsimp [ρ]; ring
    rw [hscl, ← smul_smul, hval, smul_smul, inv_mul_cancel₀ ha'pos.ne', one_smul]
  let z : d'.radialPerpendicular d'.segment.right := ⟨J' s, hperp'.1 s⟩
  obtain ⟨Z, _, _, huniq, hmin⟩ := Geo0702.Focal.FocalMinimum.focalMinimum
    d' (prefix_focalFree c' hfree hs s.property.2) z
  have hz : U' = Z := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hU']
    exact huniq K' ⟨W', hk'⟩ rfl
  have hmin' : d'.focalIndexForm U' U' ≤
      d'.focalIndexForm (ρ • Y) (ρ • Y) := by
    rw [hz]
    by_cases hEq : (ρ • Y : d'.admissibleFields) = Z
    · rw [hEq]
    · exact (hmin _ hYend hEq).le
  have hineq' : d'.focalIndexForm U' U' ≤ ρ ^ 2 * d.focalIndexForm U U := by
    calc
      _ ≤ d'.focalIndexForm (ρ • Y) (ρ • Y) := hmin'
      _ = ρ ^ 2 * d'.focalIndexForm Y Y := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
  rw [hgreen U, hgreen' U', hU, hU'] at hineq'
  change pairing h' _ (V' s) (J' s) ≤ ρ ^ 2 * pairing h _ (V s) (J s) at hineq'
  have hρ : ρ ^ 2 = pairing h' (c'.segment.phase s).1 (J' s) (J' s) /
      pairing h (c.segment.phase s).1 (J s) (J s) := by
    rw [show ρ = a / a' from rfl, div_pow, ha, ha']
    rw [inv_div_inv]
  rw [hρ] at hineq'
  rw [lengthSquared_at, lengthSquared_at]
  apply (div_le_div_iff₀ hq' hq).mpr
  rw [div_mul_eq_mul_div] at hineq'
  have hp := (le_div_iff₀ hq).mp hineq'
  rwa [mul_comm (pairing h' (c'.segment.phase s).1 (J' s) (J' s))] at hp

theorem rauchLength : RauchLength.{u} := by
  intro n n' m M M' N N' _ _ _ _ S S' T T' f f' g g' h h' D D' b c c' hdim hcomp hfree
    J J' hJ hJ' hinit
  by_cases hz : fieldLength c' J' c'.segment.left = 0
  · rw [zeroInitialLength c' hdim J' hJ' hz]
    intro t
    have hz' : fieldLength c' (0 : c'.segment.Field) t = 0 := by
      simp [fieldLength, pairing]
    rw [hz']
    exact Real.sqrt_nonneg _
  have hj0 (K : c.segment.Field) (hK : fieldLength c K c.segment.left ≠ 0) :
      K c.segment.left ≠ 0 := by
    intro he
    apply hK
    simp [fieldLength, he, pairing]
  have hn0 : J c.segment.left ≠ 0 := hj0 J (fun he => hz (hinit.symm.trans he))
  have hn0' : J' c'.segment.left ≠ 0 := by
    intro he
    apply hz
    simp [fieldLength, he, pairing]
  have hx := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c J).mp
    (Classical.choose_spec hJ).2.1
  have hx' := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c' J').mp
    (Classical.choose_spec hJ').2.1
  obtain ⟨P, _⟩ := exists_parallelIsometry c c' c.segment.left
    ⟨J c.segment.left, hx.1 c.segment.left⟩ ⟨J' c'.segment.left, hx'.1 c'.segment.left⟩
    (by
      change pairing h _ (J c.segment.left) (J c.segment.left) =
        pairing h' _ (J' c'.segment.left) (J' c'.segment.left)
      have hi := congrArg (fun z : ℝ => z ^ 2) hinit
      simpa only [fieldLength, Real.sq_sqrt (pairing_self_nonneg h _ _),
        Real.sq_sqrt (pairing_self_nonneg h' _ _)] using hi)
  have hf := Geo0702.Focal.FocalTransfer.noFocalTransfer c c' P (independentIsMatched c c' hdim hcomp P) hfree
  obtain ⟨V, hJV⟩ := hJ
  obtain ⟨V', hJV'⟩ := hJ'
  have nonvanishing {k l : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      {A : SmoothManifold k .euclidean X} {B : SmoothManifold l .euclidean Y}
      {F : X → Y} {G : RiemannianMetric A} {H : RiemannianMetric B}
      {E : EmbeddedSubmanifold A B F G H} (d : NormalSegment E b) (K : d.segment.Field)
      (hK : d.IsNormalJacobi K) (h0 : K d.segment.left ≠ 0)
      (hd : ∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ d.IsFocalAt t) :
      ∀ t : Icc (0 : ℝ) b, K t ≠ 0 := by
    intro t ht
    by_cases hts : 0 < t.val
    · exact hd t hts ⟨hts, K, hK, fun he => h0 (congrFun he d.segment.left), ht⟩
    · have he : t = d.segment.left := Subtype.ext (le_antisymm (le_of_not_gt hts) t.property.1)
      exact h0 (he ▸ ht)
  have hn := nonvanishing c J ⟨V, hJV⟩ hn0 hf
  have hn' := nonvanishing c' J' ⟨V', hJV'⟩ hn0' hfree
  let Q := lengthSquared c J
  let Q' := lengthSquared c' J'
  have hp (t : Icc (0 : ℝ) b) : 0 < Q t.val := by
    rw [show Q t.val = _ from lengthSquared_at c J t]
    exact h.positive _ _ (hn t)
  have hp' (t : Icc (0 : ℝ) b) : 0 < Q' t.val := by
    rw [show Q' t.val = _ from lengthSquared_at c' J' t]
    exact h'.positive _ _ (hn' t)
  let F := fun r => Q' r / Q r
  have hD (t : Icc (0 : ℝ) b) :
      HasDerivWithinAt F
        ((2 * pairing h' (c'.segment.phase t).1 (V' t) (J' t) * Q t.val -
          Q' t.val * (2 * pairing h (c.segment.phase t).1 (V t) (J t))) /
            Q t.val ^ 2) (Icc 0 b) t.val :=
    (lengthSquared_derivative c' J' V' hJV' t).div
      (lengthSquared_derivative c J V hJV t) (hp t).ne'
  have hanti : AntitoneOn F (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun r hr => (hD ⟨r, hr⟩).continuousWithinAt
    · rw [interior_Icc]
      exact fun r hr => ((hD ⟨r, Ioo_subset_Icc_self hr⟩).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      let t : Icc (0 : ℝ) b := ⟨r, Ioo_subset_Icc_self hr⟩
      rw [((hD t).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hle := logarithmic_rate_le c c' hdim hcomp hfree J V J' V' hJV hJV' t hr.1
        (hn t) (hn' t)
      have hcross := (div_le_div_iff₀ (hp' t) (hp t)).mp hle
      nlinarith only [hcross]
  have h0 : F 0 = 1 := by
    have he := congrArg (fun z : ℝ => z ^ 2) hinit
    simp only [fieldLength, Real.sq_sqrt (pairing_self_nonneg h _ _),
      Real.sq_sqrt (pairing_self_nonneg h' _ _)] at he
    change Q' c'.segment.left.val / Q c.segment.left.val = 1
    rw [show Q' c'.segment.left.val = _ from lengthSquared_at c' J' c'.segment.left,
      show Q c.segment.left.val = _ from lengthSquared_at c J c.segment.left, he]
    exact div_self (h'.positive _ _ hn0').ne'
  intro t
  have hle := hanti c.segment.left.property t.property t.property.1
  change Q' t.val / Q t.val ≤ F 0 at hle
  rw [h0] at hle
  have hlen := (div_le_iff₀ (hp t)).mp hle
  rw [one_mul] at hlen
  exact Real.sqrt_le_sqrt (by simpa only [Q, Q', lengthSquared_at] using hlen)

end Geo0702.Focal.RauchLength
