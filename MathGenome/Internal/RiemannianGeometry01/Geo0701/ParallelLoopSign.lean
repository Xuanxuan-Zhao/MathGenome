import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ParallelLoopSign
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0104
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopOrientation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Algebra.Group.Matrix

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0701.ParallelLoopSign

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData SmoothManifolds.OrientationData
open SmoothManifolds.OrientationCoverData SmoothManifolds.OrientationCover
open SmoothManifolds.OrientationResults SmoothManifolds.OrientationProductData
open SmoothManifolds.OrientationProducts
open P202.CurveData P202.ConnectionData P202.MetricData P202.ParallelData
open Set Module Filter
open scoped Topology unitInterval

universe u v

private theorem det_sign_of_preserves {V : Type u} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Basis (Fin n) ℝ V) (g : LinearMap.BilinForm ℝ V)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) (P : V →ₗ[ℝ] V)
    (hP : ∀ v w, g (P v) (P w) = g v w) :
    P.det = -1 ∨ P.det = 1 := by
  let G := LinearMap.BilinForm.toMatrix b g
  have hne : G.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    ⟨fun x hx => by by_contra h; exact (hpos x h).ne' (hx x),
      fun x hx => by by_contra h; exact (hpos x h).ne' (hx x)⟩
  have h : g.comp P P = g := by
    ext v w
    exact hP v w
  have hd : (LinearMap.BilinForm.toMatrix b (g.comp P P)).det = G.det :=
    congrArg (fun f => (LinearMap.BilinForm.toMatrix b f).det) h
  rw [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix b] at hd
  change P.det * G.det * P.det = G.det at hd
  have hsq : P.det * P.det = 1 := by
    apply mul_right_cancel₀ hne
    calc
      (P.det * P.det) * G.det = P.det * G.det * P.det := by ring
      _ = 1 * G.det := by simpa only [one_mul] using hd
  have hz : (P.det + 1) * (P.det - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hneg | hpos
  · left
    linarith
  · right
    linarith

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem pairing_identify {p q : M} (h : p = q) (g : RiemannianMetric S)
    (v w : TangentSpace S p) :
    pairing g q (Specs.identifyTangent h v) (Specs.identifyTangent h w) = pairing g p v w := by
  subst q
  rfl

private theorem continuous_of_coordinate_rays {X : Type v} [TopologicalSpace X]
    (f : X → M) (hf : Continuous f)
    (r : ∀ x, DeterminantRay S (f x))
    (h : ∀ (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val),
      IsLocallyConstant (fun x : {x // f x ∈ d.source} =>
        Module.Ray.map (determinantCoordinates (tangentStructure S).fiberCoordinates d hd
          ⟨f x, x.property⟩) (r x))) :
    Continuous (fun x => (⟨f x, r x⟩ : Space S)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨d, hd, hx⟩ := S.smoothStructure.property.1.1 (f x)
  let K := (tangentStructure S).fiberCoordinates
  let Q := coordinateLocal K d hd
  let U := f ⁻¹' d.source
  have hU : IsOpen U := d.open_source.preimage hf
  let z : U → d.source := fun y => ⟨f y, y.property⟩
  have hz : Continuous z := (hf.comp continuous_subtype_val).subtype_mk _
  let v := exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))
  have hv : v ≠ 0 := basisWedge_ne_zero _
  let ρ := rayOfNeZero ℝ v hv
  let r' (y : U) := Module.Ray.map (determinantCoordinates K d hd (z y)) (r y)
  let label (y : U) : Bool := if r' y = ρ then true else false
  have hl : IsLocallyConstant label := (h d hd).comp (fun w => if w = ρ then true else false)
  have he (y : U) : sheetPair Q (z y, label y) = ⟨f y, r y⟩ := by
    have hρ : Module.Ray.map (determinantCoordinates K d hd (z y)) (Q.ray (z y)) = ρ := by
      simp only [Q, coordinateLocal, Module.Ray.map_apply, determinantCoordinates_coordinateVector]
      rfl
    rcases determinant_ray_eq_or_neg S (f y) (r y) (Q.ray (z y)) with h₁ | h₂
    · have heq : r' y = ρ := by dsimp only [r']; rw [h₁, hρ]
      simp only [label, heq, ite_true, sheetPair]
      exact congrArg (Sigma.mk (f y)) h₁.symm
    · have heq : r' y ≠ ρ := by
        dsimp only [r']
        rw [h₂, Module.Ray.map_neg, hρ]
        exact (Module.Ray.ne_neg_self ρ).symm
      simp only [label, heq, ite_false, sheetPair]
      exact congrArg (Sigma.mk (f y)) h₂.symm
  have hcont : Continuous (fun y : U => (⟨f y, r y⟩ : Space S)) :=
    ((continuous_sheetPair Q).comp (hz.prodMk hl.continuous)).congr he
  exact (hU.continuousOn_iff.mp (continuousOn_iff_continuous_domRestrict.mpr hcont)) hx

private theorem continuous_coordinate_transport {a b : ℝ} (c : PiecewiseC1Curve S a b)
    (C : Connection (tangentBundle S)) (s : Icc a b)
    (E : ∀ t : Icc a b, TangentSpace S (c s) ≃ₗ[ℝ] TangentSpace S (c t))
    (hE : ∀ t ξ, E t ξ = transport C c s t ξ)
    (U : TangentSpace S (c s) ≃ₗ[ℝ] Euclidean n)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val) :
    Continuous (fun t : {t : Icc a b // c t ∈ d.source} =>
      ((U.symm.trans ((E t).trans ((tangentStructure S).fiberCoordinates.equiv
        d hd (c t) t.property))).toLinearMap).det) := by
  classical
  let X := {t : Icc a b // c t ∈ d.source}
  let T := (tangentBundle S).trivialization ⟨d, hd⟩
  let B := Pi.basisFun ℝ (Fin n)
  let A (t : X) := U.symm.trans ((E t).trans ((tangentStructure S).fiberCoordinates.equiv
    d hd (c t) t.property))
  simp only [← LinearMap.det_toMatrix B]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  let ξ := U.symm (B j)
  let V (t : Icc a b) : Bundle.TotalSpace (Euclidean n) (TangentSpace S) :=
    ⟨c t, transport C c s t ξ⟩
  have hV : Continuous V :=
    continuousOn_iff_continuous_domRestrict.mp (Geo0701.C0104.selectedField_parallel C c s ξ).1.1
  have hVT : Continuous (fun t : X => T (V t)) := by
    apply T.continuousOn.comp_continuous (hV.comp continuous_subtype_val)
    intro t
    apply T.mem_source.mpr
    change c t ∈ T.baseSet
    change c t ∈ ((tangentBundle S).trivialization ⟨d, hd⟩).baseSet
    rw [(tangentBundle S).trivialization_baseSet, (tangentRealization S).baseSet]
    exact t.property
  have hentry : Continuous (fun t : X => (T (V t)).2 i) :=
    (continuous_apply i).comp (continuous_snd.comp hVT)
  apply hentry.congr
  intro t
  change (T (V t)).2 i = LinearMap.toMatrix B B (A t).toLinearMap i j
  rw [LinearMap.toMatrix_apply]
  change (T (V t)).2 i = (A t (B j)) i
  change ((tangentBundle S).trivialization ⟨d, hd⟩
    ⟨c t, transport C c s t ξ⟩).2 i = (A t (B j)) i
  rw [(tangentRealization S).coordinates ⟨d, hd⟩ (c t) t.property]
  simp only [A, LinearEquiv.trans_apply, ξ, hE]


private theorem continuous_transported_ray {a b : ℝ} (c : PiecewiseC1Curve S a b)
    (C : Connection (tangentBundle S)) (s : Icc a b)
    (E : ∀ t : Icc a b, TangentSpace S (c s) ≃ₗ[ℝ] TangentSpace S (c t))
    (hE : ∀ t ξ, E t ξ = transport C c s t ξ)
    (U : TangentSpace S (c s) ≃ₗ[ℝ] Euclidean n) (r : DeterminantRay S (c s)) :
    Continuous (fun t : Icc a b =>
      @Sigma.mk M (DeterminantRay S) (c t)
        (Module.Ray.map (determinantMap (V := TangentSpace S (c s))
          (W := TangentSpace S (c t)) n (E t)) r)) := by
  have hf : Continuous (fun t : Icc a b => c t) := continuousOn_iff_continuous_domRestrict.mp c.continuousOn
  let K := (tangentStructure S).fiberCoordinates
  let r' (t : Icc a b) : DeterminantRay S (c t) := Module.Ray.map (determinantMap n (E t)) r
  apply continuous_of_coordinate_rays (fun t : Icc a b => c t) hf r'
  intro e he
  let A (y : {y : Icc a b // c y ∈ e.source}) :=
    U.symm.trans ((E y).trans (K.equiv e he (c y) y.property))
  have hA := continuous_coordinate_transport c C s E hE U e he
  let r0 : Module.Ray ℝ (⋀[ℝ]^n (Euclidean n)) := Module.Ray.map (determinantMap n U) r
  have hloc := coordinateRayTransport_locallyConstant A hA _ (IsLocallyConstant.const r0)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hcoord (y : {y : Icc a b // c y ∈ e.source}) :
      Module.Ray.map (determinantCoordinates K e he ⟨c y, y.property⟩) (r' y) =
        Module.Ray.map (determinantMap n (A y)) r0 := by
    let Z : TangentSpace S (c y) ≃ₗ[ℝ] Euclidean n := K.equiv e he (c y) y.property
    have hZ : determinantCoordinates K e he ⟨c y, y.property⟩ =
        determinantMap (V := TangentSpace S (c y)) (W := Euclidean n) n Z := rfl
    rw [hZ]
    have hh := determinantRay_conjugate (V := TangentSpace S (c s))
      (W := TangentSpace S (c (y : Icc a b))) U Z (E y) r
    change Module.Ray.map (determinantMap n Z) (r' y) =
      Module.Ray.map (determinantMap n (U.symm.trans ((E y).trans Z))) r0
    exact hh
  exact (hloc.eventually_eq x).mono fun y hy => (hcoord y).trans (hy.trans (hcoord x).symm)

private theorem ray_map_refl {V : Type u} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (r : Module.Ray ℝ (⋀[ℝ]^n V)) :
    Module.Ray.map (determinantMap n (LinearEquiv.refl ℝ V)) r = r := by
  have he : determinantMap n (LinearEquiv.refl ℝ V) = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.ext
    intro v
    change exteriorPower.map n LinearMap.id v = v
    rw [exteriorPower.map_id]
    rfl
  rw [he]
  induction r using Module.Ray.ind with
  | h v hv => rfl

private theorem terminal_ray {p q : M} (h : q = p)
    (U : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (E : TangentSpace S p ≃ₗ[ℝ] TangentSpace S q)
    (r : DeterminantRay S p) :
    let P := E.trans (Specs.identifyTangent h)
    (⟨q, Module.Ray.map (determinantMap n E) r⟩ : Space S) =
      if (0 : ℝ) < @LinearMap.det (TangentSpace S p) _ ℝ _ _ P.toLinearMap
      then ⟨p, r⟩ else deck S ⟨p, r⟩ := by
  subst q
  change (⟨p, Module.Ray.map (determinantMap n E) r⟩ : Space S) =
    if (0 : ℝ) < @LinearMap.det (TangentSpace S p) _ ℝ _ _
      (E.trans (LinearEquiv.refl ℝ _)).toLinearMap then ⟨p, r⟩ else ⟨p, -r⟩
  rw [LinearEquiv.trans_refl]
  let D := Module.Ray.map (determinantMap (V := TangentSpace S p) (W := Euclidean n) n U)
  have hconj :
      (U.symm.trans (E.trans U)).toLinearMap.det = @LinearMap.det (TangentSpace S p) _ ℝ _ _ E.toLinearMap := by
    have he := LinearEquiv.det_conj (M := TangentSpace S p) (M' := Euclidean n) E U
    rw [← LinearEquiv.trans_assoc]
    simpa only [LinearEquiv.coe_det] using
      congrArg (fun d : ℝˣ => (d : ℝ)) he
  have hr := determinantRay_conjugate (V := TangentSpace S p) (W := TangentSpace S p) U U E r
  change D (Module.Ray.map (determinantMap n E) r) = _ at hr
  rw [topExterior_ray_map, hconj] at hr
  split_ifs at hr ⊢ with hs
  · exact congrArg (Sigma.mk p) (D.injective hr)
  · exact congrArg (Sigma.mk p) (D.injective (hr.trans (Module.Ray.map_neg _ _).symm))

theorem transport_sign : Specs.transportSignType.{u} := by
  classical
  intro n M _ S g C hC a b hab c hc
  dsimp only
  let s : Icc a b := ⟨a, le_rfl, hab.le⟩
  let t : Icc a b := ⟨b, hab.le, le_rfl⟩
  let f : Icc a b → M := compactCurve c
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp c.continuousOn
  let γ : C(Icc a b, M) := ⟨f, hf⟩
  let α := Geo0701.FreeLoops.Specs.normalize hab γ hc
  have hExists (y : Icc a b) := P202.Geometry.ParallelTransport.transport_equiv C c s y
  let E (y : Icc a b) := (hExists y).choose
  have hE (y : Icc a b) (ξ : TangentSpace S (c s)) :
      E y ξ = transport C c s y ξ := (hExists y).choose_spec.1 ξ
  let P := (E t).trans (Specs.identifyTangent hc.symm)
  have hP (ξ η : TangentSpace S (c s)) :
      pairing g (c s) (P ξ) (P η) = pairing g (c s) ξ η := by
    calc
      _ = pairing g (c t) (E t ξ) (E t η) := pairing_identify hc.symm g _ _
      _ = _ := by
        rw [hE, hE]
        exact Geo0701.C0104.transport_isometry C g hC c s t ξ η
  change ∃ P : TangentSpace S (c s) ≃ₗ[ℝ] TangentSpace S (c s), _
  refine ⟨P, (fun ξ => congrArg (Specs.identifyTangent hc.symm) (hE t ξ)), hP, ?_⟩
  change (P.toLinearMap.det = -1 ↔ Geo0701.LoopOrientation.Reversing S α) ∧
    (P.toLinearMap.det = (1 : ℝ) ↔ ¬ Geo0701.LoopOrientation.Reversing S α)
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 (c s)
  let K := (tangentStructure S).fiberCoordinates
  let U := K.equiv d hd (c s) hp
  let B := (Pi.basisFun ℝ (Fin n)).map U.symm
  let r : DeterminantRay S (c s) := rayOfNeZero ℝ
    (coordinateVector K d hd ⟨c s, hp⟩) (coordinateVector_ne_zero K d hd ⟨c s, hp⟩)
  have hdet := det_sign_of_preserves B (pairing g (c s)) (g.positive (c s)) P.toLinearMap hP
  let r' (y : Icc a b) : DeterminantRay S (c y) := Module.Ray.map (determinantMap n (E y)) r
  let F (y : Icc a b) : Space S := ⟨c y, r' y⟩
  have hF : Continuous F := continuous_transported_ray c C s E hE U r
  have hEs : E s = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.ext
    intro ξ
    exact (hE s ξ).trans (Geo0701.C0104.selectedField_parallel C c s ξ).2
  have hrStart : F s = ⟨c s, r⟩ := by
    change Sigma.mk (c s) (Module.Ray.map (determinantMap n (E s)) r) = Sigma.mk (c s) r
    rw [hEs]
    exact congrArg (Sigma.mk (c s)) (ray_map_refl n r)
  let j := (iccHomeoI a b hab).symm
  let L : C(I, Space S) := ⟨F ∘ j, hF.comp j.continuous⟩
  have hL (x : I) : projection S (L x) = α.2 x := rfl
  have h₀ : j 0 = s := Subtype.ext (by simp [j, s])
  have h₁ : j 1 = t := Subtype.ext (by simp [j, t])
  have hEnd : L 1 = if (0 : ℝ) < P.toLinearMap.det then ⟨c s, r⟩ else deck S ⟨c s, r⟩ := by
    change F (j 1) = _
    rw [h₁]
    change (⟨c t, Module.Ray.map (determinantMap n (E t)) r⟩ : Space S) =
      if (0 : ℝ) < P.toLinearMap.det then ⟨c s, r⟩ else deck S ⟨c s, r⟩
    exact terminal_ray (S := S) (p := c s) (q := c t) hc.symm U (E t) r
  have hStart : L 0 = ⟨c s, r⟩ := by
    change F (j 0) = _
    rw [h₀]
    exact hrStart
  have hRev : Geo0701.LoopOrientation.Reversing S α ↔ L 1 = deck S (L 0) := by
    constructor
    · intro h
      obtain ⟨Q, hQ, hQ₀, hQ₁⟩ :=
        (Geo0701.LoopOrientation.reversing_iff_lift_from α (L 0) ((hL 0).trans α.2.source)).mp h
      have he := (isCovering_projection (S := S)).eq_of_comp_eq
        L.continuous Q.continuous (funext fun x => (hL x).trans (hQ x).symm) (0 : I) hQ₀.symm
      exact (congr_fun he 1).trans hQ₁
    · exact fun h => ⟨L, hL, h⟩
  rw [hRev, hStart, hEnd]
  rcases hdet with h | h
  · norm_num [h]
  · norm_num [h, Ne.symm (deck_fixedPointFree (⟨c s, r⟩ : Space S))]

end Geo0701.ParallelLoopSign
