import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import Batteries.Tactic.OpenPrivate

/-! Integration over the oriented compact regular fibers of a submersion. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.OrientedFiberIntegral

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.FormPullbackData
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Set Function Module Filter Bundle SmoothManifolds.ConstantRankData
open scoped Topology

universe u

abbrev VerticalOrientation : VerticalOrientationType.{u} := @VerticalOrientationValue
abbrev fiberRay : fiberRayType.{u} := @fiberRayValue
abbrev DegreeField : DegreeFieldType.{u} := @DegreeFieldValue
abbrev fiberIntegralInDegree : fiberIntegralInDegreeType.{u} := @fiberIntegralInDegreeValue
abbrev fiberIntegral : fiberIntegralType.{u} := @fiberIntegralValue

theorem fiber_geometry : fiber_geometryType.{u} := by
  intro m n a b E B _ _ S T p hp H V y
  obtain ⟨D, hD, hsub⟩ := H.boundary_submersion
  obtain ⟨_, hK, _, R, _, hbdry, _, htest, ⟨A⟩⟩ :=
    Geo06.BoundarySubmersionFibers.boundary_fibers S T p H.base_boundary hp H.submersion
      D hD hsub V y
  exact ⟨⟨R, A, hK H.proper, hbdry, htest⟩⟩

private theorem append_update_left {l r : ℕ} {M : Type*}
    [DecidableEq (Fin l)] [DecidableEq (Fin (l + r))]
    (v : Fin l → M) (w : Fin r → M) (i : Fin l) (z : M) :
    Fin.append (update v i z) w = update (Fin.append v w) (Fin.castAdd r i) z := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases h : k = i
    · subst k
      simp
    · have h' : Fin.castAdd r k ≠ Fin.castAdd r i := fun e => h (Fin.castAdd_injective l r e)
      simp [Function.update_of_ne h, Function.update_of_ne h']
  · have h : Fin.natAdd l k ≠ Fin.castAdd r i := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
      omega
    simp [Function.update_of_ne h]

private theorem append_update_right {l r : ℕ} {M : Type*}
    [DecidableEq (Fin r)] [DecidableEq (Fin (l + r))]
    (v : Fin l → M) (w : Fin r → M) (i : Fin r) (z : M) :
    Fin.append v (update w i z) = update (Fin.append v w) (Fin.natAdd l i) z := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have h : Fin.castAdd r k ≠ Fin.natAdd l i := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
      omega
    simp [Function.update_of_ne h]
  · by_cases h : k = i
    · subst k
      simp
    · have h' : Fin.natAdd l k ≠ Fin.natAdd l i := fun e => h (Fin.natAdd_injective r l e)
      simp [Function.update_of_ne h, Function.update_of_ne h']

private theorem append_horizontal_vertical_zero {l r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (K : Submodule ℝ M)
    [Module.Finite ℝ K] (hr : finrank ℝ K = r)
    (A : AlternatingMap ℝ M ℝ (Fin (l + r))) (v : Fin l → M)
    (w : Fin r → K) (i : Fin l) (hi : v i ∈ K) :
    A (Fin.append v (fun j => (w j).val)) = 0 := by
  apply A.map_linearDependent
  intro hindep
  let ix : Fin (r + 1) → Fin (l + r) := Fin.snoc (fun j => Fin.natAdd l j) (Fin.castAdd r i)
  have hix : Injective ix := by
    intro j k
    refine Fin.lastCases (fun k => ?_) (fun j k => ?_) j k
    · refine Fin.lastCases (fun _ => rfl) (fun k e => ?_) k
      exfalso
      have hh := congrArg Fin.val e
      simp [ix] at hh
      omega
    · refine Fin.lastCases (fun e => ?_) (fun k e => ?_) k
      · exfalso
        have hh := congrArg Fin.val e
        simp [ix] at hh
        omega
      · simpa [ix] using e
  let z : Fin (r + 1) → K := Fin.snoc w ⟨v i, hi⟩
  have hz : (fun j => (z j).val) = Fin.append v (fun j => (w j).val) ∘ ix := by
    funext j
    exact Fin.lastCases (by simp [z, ix]) (fun k => by simp [z, ix]) j
  have hzind : LinearIndependent ℝ z := by
    have h := hindep.comp ix hix
    rw [← hz] at h
    exact LinearIndependent.of_comp K.subtype h
  have hc := hzind.fintype_card_le_finrank
  simp only [Fintype.card_fin, hr] at hc
  omega

private theorem append_eq_of_lift_difference {l r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (K : Submodule ℝ M)
    [Module.Finite ℝ K] (hr : finrank ℝ K = r)
    (A : AlternatingMap ℝ M ℝ (Fin (l + r))) (v v' : Fin l → M)
    (w : Fin r → K) (hK : ∀ i, v i - v' i ∈ K) :
    A (Fin.append v (fun j => (w j).val)) = A (Fin.append v' (fun j => (w j).val)) := by
  classical
  let F (t : Fin l → M) := A (Fin.append t (fun j => (w j).val))
  change F v = F v'
  have hupdate (t : Fin l → M) (i : Fin l) :
      F (update t i (v i)) = F (update t i (v' i)) := by
    have hu : update t i (v i - v' i) i ∈ K := by rw [Function.update_self]; exact hK i
    have hz := append_horizontal_vertical_zero K hr A (update t i (v i - v' i)) w i hu
    rw [append_update_left, A.map_update_sub] at hz
    change A (Fin.append (update t i (v i)) (fun j => (w j).val)) =
      A (Fin.append (update t i (v' i)) (fun j => (w j).val))
    rw [append_update_left, append_update_left]
    exact sub_eq_zero.mp hz
  have hpieces (s : Finset (Fin l)) : F (s.piecewise v v') = F v' := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, ← ih]
      have hv : update (s.piecewise v v') i (v' i) = s.piecewise v v' := by
        apply Function.update_eq_self_iff.mpr
        simp [hi]
      exact (hupdate (s.piecewise v v') i).trans (congrArg F hv)
  simpa using hpieces Finset.univ

/-- Insertion of the fixed horizontal tuple into the first positions. -/
private def insertHorizontal {l r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (A : AlternatingMap ℝ M ℝ (Fin (l + r)))
    (v : Fin l → M) : AlternatingMap ℝ M ℝ (Fin r) where
  toFun w := A (Fin.append v w)
  map_update_add' w i x y := by
    change A (Fin.append v (update w i (x + y))) =
      A (Fin.append v (update w i x)) + A (Fin.append v (update w i y))
    simp only [append_update_right, AlternatingMap.map_update_add]
  map_update_smul' w i c x := by
    change A (Fin.append v (update w i (c • x))) = c • A (Fin.append v (update w i x))
    simp only [append_update_right, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' w i j h hne := by
    apply A.map_eq_zero_of_eq _ (i := Fin.natAdd l i) (j := Fin.natAdd l j)
    · simpa only [Fin.append_right] using h
    · exact fun e => hne (Fin.natAdd_injective r l e)

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p}
  {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

include V in
private theorem differential_transport_surjective (x : E) (y : B) (e : p x = y) :
    Surjective (Eq.rec (motive := fun z _ => TangentSpace S x →ₗ[ℝ] TangentSpace T z)
      (differentialValue S T p hp x) e) := by
  subst y
  letI := V.target.realization.space.topology
  letI := V.space.topology
  letI := V.source.realization.space.topology
  letI := V.pullback.space.topology
  have h := (V.exact x).2.2
  rw [V.differential_eq] at h
  exact h

include V in
private theorem fiberDifferential_surjective {y : B} (x : fiber p y) :
    Surjective (fiberDifferential (hp := hp) x) :=
  differential_transport_surjective (V := V) x.val y x.property

private theorem differential_transport_apply_eq_iff (x : E) (y : B) (e : p x = y)
    (v w : TangentSpace S x) :
    (Eq.rec (motive := fun z _ => TangentSpace S x →ₗ[ℝ] TangentSpace T z)
      (differentialValue S T p hp x) e) v =
    (Eq.rec (motive := fun z _ => TangentSpace S x →ₗ[ℝ] TangentSpace T z)
      (differentialValue S T p hp x) e) w ↔
      differentialValue S T p hp x v = differentialValue S T p hp x w := by
  subst y
  rfl

private theorem fiberDifferential_eq_iff {y : B} (x : fiber p y)
    (v w : TangentSpace S x.val) :
    fiberDifferential (hp := hp) x v = fiberDifferential (hp := hp) x w ↔
      differentialValue S T p hp x.val v = differentialValue S T p hp x.val w :=
  differential_transport_apply_eq_iff (hp := hp) x.val y x.property v w

private theorem sub_mem_kernel_of_eq {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (D : M →ₗ[ℝ] N) {v w : M} (h : D v = D w) :
    v - w ∈ D.ker := by
  rw [LinearMap.mem_ker, D.map_sub, h, sub_self]

set_option maxHeartbeats 1000000 in
theorem lift_independent : lift_independentType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V y G l ω x lift lift' w hlift
  let A := evaluate (TangentSpace S x.val) (l + (m - n)) (ω x.val)
  let K := verticalSpace S T p hp x.val
  letI := V.space.topology
  letI : Module.Finite ℝ K := SmoothManifolds.ConstantRankBundles.finite_fiber V.space.bundle x.val
  have hr : finrank ℝ K = m - n := SmoothManifolds.ConstantRankBundles.finrank_fiber V.space.bundle x.val
  let W : Fin (m - n) → K := fun j => G.tangent.equiv x (w j)
  have hK (i : Fin l) : lift i - lift' i ∈ K := by
    let D : TangentSpace S x.val →ₗ[ℝ] TangentSpace T (p x.val) :=
      differentialValue S T p hp x.val
    have he : D (lift i) = D (lift' i) := (fiberDifferential_eq_iff x _ _).mp (hlift i)
    change lift i - lift' i ∈ D.ker
    exact @sub_mem_kernel_of_eq (TangentSpace S x.val) (TangentSpace T (p x.val))
      _ _ _ _ D (lift i) (lift' i) he
  exact append_eq_of_lift_difference K hr A lift lift' W hK

/-- The evaluation specification determines the top form even before continuity
is established. -/
private theorem fiber_form_unique {y : B} (G : FiberGeometry V y) {l : ℕ}
    (ω : Field S (l + r)) (v : Fin l → TangentSpace T y)
    {η ξ : Field G.manifold r} (hη : IsFiberForm G ω v η) (hξ : IsFiberForm G ω v ξ) :
    η = ξ := by
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  funext x
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).injective
  ext w
  choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
  exact (hη x lift w hlift).trans (hξ x lift w hlift).symm

/-- The fiberwise form, prior to checking its smoothness in the fiber variable. -/
private theorem exists_fiber_form {y : B} (G : FiberGeometry V y) {l : ℕ}
    (ω : Field S (l + r)) (v : Fin l → TangentSpace T y) :
    ∃! η : Field G.manifold r, IsFiberForm G ω v η := by
  classical
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  let L (x : fiber p y) : TangentSpace G.manifold x →ₗ[ℝ] TangentSpace S x.val :=
    (verticalSpace S T p hp x.val).subtype.comp (G.tangent.equiv x).toLinearMap
  choose lift hlift using fun x : fiber p y => fun i =>
    fiberDifferential_surjective (V := V) x (v i)
  let W (x : fiber p y) :=
    (insertHorizontal (evaluate (TangentSpace S x.val) (l + r) (ω x.val)) (lift x)).compLinearMap (L x)
  choose η hη using fun x : fiber p y =>
    (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).surjective (W x)
  have hform : IsFiberForm G ω v η := by
    intro x lift' w hlift'
    rw [hη]
    exact lift_independent G ω x (lift x) lift' w (fun i => (hlift x i).trans (hlift' i).symm)
  exact ⟨η, hform, fun ξ hξ => fiber_form_unique G ω v hξ hform⟩

/-- Once the intrinsic evaluations have been established, the value is the
integral for every representative of the induced orientation and fiber form. -/
private theorem fiber_integral_eq {y : B} {l : ℕ} {o : VerticalOrientation V}
    {ω : Field S (l + r)} {β : Field T l} (hβ : IsFiberIntegralInDegree o ω β)
    (G : FiberGeometry V y) (v : Fin l → TangentSpace T y)
    (q : Orientation G.manifold) (η : CompactTopForm G.manifold)
    (hq : q.val = fiberRay G o) (hη : IsFiberForm G ω v η.field) :
    evaluate (TangentSpace T y) l (β y) v = integralValue q η := by
  obtain ⟨q', η', hq', hη', hval⟩ := hβ y G v
  have hqeq : q' = q := Subtype.ext (hq'.trans hq.symm)
  have hηeq : η' = η := by
    have h := fiber_form_unique G ω v hη' hη
    cases η'
    cases η
    cases h
    rfl
  simpa only [hqeq, hηeq] using hval

end

private theorem exteriorEquiv_trans {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    (k : ℕ) (A : X ≃ₗ[ℝ] Y) (D : Y ≃ₗ[ℝ] Z) :
    exteriorEquiv k (A.trans D) = (exteriorEquiv k A).trans (exteriorEquiv k D) := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (exteriorPower.map_comp (n := k) A.toLinearMap D.toLinearMap) x

private theorem ray_map_trans {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    (A : X ≃ₗ[ℝ] Y) (D : Y ≃ₗ[ℝ] Z) (ρ : Module.Ray ℝ X) :
    Module.Ray.map (A.trans D) ρ = Module.Ray.map D (Module.Ray.map A ρ) := by
  induction ρ using Module.Ray.ind with
  | h v hv => simp only [Module.Ray.map_apply, LinearEquiv.trans_apply]

private theorem exterior_ray_map_trans {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    (k : ℕ) (A : X ≃ₗ[ℝ] Y) (D : Y ≃ₗ[ℝ] Z) (ρ : Module.Ray ℝ (⋀[ℝ]^k X)) :
    Module.Ray.map (exteriorEquiv k (A.trans D)) ρ =
      Module.Ray.map (exteriorEquiv k D) (Module.Ray.map (exteriorEquiv k A) ρ) :=
  (congrArg (fun e => Module.Ray.map e ρ) (exteriorEquiv_trans k A D)).trans
    (ray_map_trans (exteriorEquiv k A) (exteriorEquiv k D) ρ)

private def modelLine (r : ℕ) : (⋀[ℝ]^r (Euclidean r)) ≃ₗ[ℝ] ℝ :=
  (Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates r r).trans (by
    rw [Nat.choose_self]
    exact LinearEquiv.funUnique (Fin 1) ℝ ℝ)

private theorem eventually_eq_ray_of_positive {X L : Type*} [TopologicalSpace X]
    [AddCommGroup L] [Module ℝ L] {x : X}
    (e : L ≃ₗ[ℝ] ℝ) (F : X → L) (ρ : X → Module.Ray ℝ L)
    (hF : ContinuousAt (fun z => e (F z)) x)
    (hρ : ∀ᶠ z in 𝓝 x, IsPositive (ρ z) (F z)) :
    ∀ᶠ z in 𝓝 x, ρ z = ρ x := by
  obtain ⟨hx, hex⟩ := hρ.self_of_nhds
  have hne := e.map_ne_zero_iff.mpr hx
  have hratio := (hF.div_const (e (F x))).eventually
    (lt_mem_nhds (show 0 < e (F x) / e (F x) by simp [hne]))
  filter_upwards [hρ, hratio] with z hz hpos
  obtain ⟨hnz, hez⟩ := hz
  have he : F z = (e (F z) / e (F x)) • F x := by
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  rw [← hex, ← hez]
  apply (ray_eq_iff hnz hx).mpr
  rw [he]
  exact SameRay.sameRay_pos_smul_left (F x) hpos

open private exteriorOperator exteriorOperator_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations

set_option maxHeartbeats 600000 in
private theorem continuousAt_modelLine_map {d r : ℕ} {a : ModelKind} {X : Type*}
    [TopologicalSpace X] {A : Set (ModelChart d a X)} {x : X}
    {M : X → Euclidean r →L[ℝ] Euclidean r}
    (hM : SmoothManifolds.FrameData.VectorSmoothAt A M x) (v : ⋀[ℝ]^r (Euclidean r)) :
    ContinuousAt (fun z => modelLine r (exteriorPower.map r (M z).toLinearMap v)) x := by
  let D := Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates r r
  let e := D.symm.trans (modelLine r)
  have hm := (exteriorOperator_smooth (k := r) hM).1
  have hv : ContinuousAt (fun z => exteriorOperator (k := r) (M z) (D v)) x :=
    hm.clm_apply continuousAt_const
  have he : Continuous e := e.toContinuousLinearEquiv.continuous
  refine (he.continuousAt.comp hv).congr (Eventually.of_forall ?_)
  intro z
  change e (D (exteriorPower.map r (M z).toLinearMap (D.symm (D v)))) = _
  rw [D.symm_apply_apply]
  change modelLine r (D.symm (D (exteriorPower.map r (M z).toLinearMap v))) = _
  rw [D.symm_apply_apply]

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
theorem fiber_ray_continuous : fiber_ray_continuousType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V y G o K c hc
  let r := m - n
  letI := V.space.topology
  let W := V.space.bundle
  let P := G.tangent.pullback
  let U := G.tangent.realization.space
  letI := P.space.topology
  letI := U.topology
  let A : SmoothBundleMorphism P.space.bundle U.bundle :=
    ⟨fun q => (G.tangent.equiv q).symm.toLinearMap, G.tangent.inverse_smooth⟩
  let j : TangentIndex G.manifold := ⟨c, hc⟩
  let ρ (z : c.source) := Module.Ray.map (determinantCoordinates K c hc z) (fiberRay G o z.val)
  change IsLocallyConstant ρ
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  obtain ⟨i, hi⟩ := W.covers z.val.val
  have hip : z.val ∈ P.space.bundle.baseSet i := by rw [P.baseSet]; exact hi
  have hj : z.val ∈ U.bundle.baseSet j := by rw [G.tangent.realization.baseSet]; exact z.property
  let σ (x : W.baseSet i) := Module.Ray.map (exteriorEquiv r (W.fiberCoordinates i x.val x.property))
    (o.val x.val)
  have hσ : IsLocallyConstant σ := o.property i
  let q : W.baseSet i := ⟨z.val.val, hi⟩
  have hWopen : IsOpen (W.baseSet i) :=
    W.trivialization_baseSet i ▸ (W.trivialization i).open_baseSet
  have hΩ : IsOpen (Subtype.val '' {w : W.baseSet i | σ w = σ q}) :=
    hWopen.isOpenMap_subtype_val _ (hσ.isOpen_fiber (σ q))
  have hzΩ : z.val.val ∈ Subtype.val '' {w : W.baseSet i | σ w = σ q} := ⟨q, rfl, rfl⟩
  have hevent : ∀ᶠ w : c.source in 𝓝 z, ∃ hw : w.val.val ∈ W.baseSet i, σ ⟨w.val.val, hw⟩ = σ q := by
    filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hzΩ)] with w hw
    obtain ⟨x, hx, h⟩ := hw
    change x.val = w.val.val at h
    exact ⟨h ▸ x.property, (congrArg σ (Subtype.ext h)).symm.trans hx⟩
  let M := SmoothManifolds.ConstantRankBundles.morphismMatrix P.space.bundle U.bundle A i j
  have hM := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt
    P.space.bundle U.bundle A i j z.val hip hj
  let v := (σ q).someVector
  have hv : v ≠ 0 := (σ q).someVector_ne_zero
  let F (w : c.source) := exteriorPower.map r (M w.val).toLinearMap v
  have hF : ContinuousAt (fun w => modelLine r (F w)) z :=
    (continuousAt_modelLine_map hM v).comp continuous_subtype_val.continuousAt
  apply eventually_eq_ray_of_positive (modelLine r) F ρ hF
  filter_upwards [hevent] with w hw
  obtain ⟨hiw, hσw⟩ := hw
  have hipw : w.val ∈ P.space.bundle.baseSet i := by rw [P.baseSet]; exact hiw
  have hjw : w.val ∈ U.bundle.baseSet j := by rw [G.tangent.realization.baseSet]; exact w.property
  let C := W.fiberCoordinates i w.val.val hiw
  let H := P.space.bundle.fiberCoordinates i w.val hipw
  let J := U.bundle.fiberCoordinates j w.val hjw
  let K' := K.equiv c hc w.val w.property
  have hH : H = C := by
    apply LinearEquiv.ext
    intro t
    exact P.coordinates i w.val hiw t
  have hJ : J = K' := by
    have he : G.tangent.tangent.fiberCoordinates.equiv c hc w.val w.property = K' :=
      SmoothManifolds.TangentBundle.chartCoordinates_unique
        (G.tangent.tangent.fiberCoordinates.isCoordinates c hc w.val w.property)
        (K.isCoordinates c hc w.val w.property)
    apply LinearEquiv.ext
    intro t
    exact (G.tangent.realization.coordinates j w.val w.property t).trans (LinearEquiv.congr_fun he t)
  let L := (C.symm.trans (G.tangent.equiv w.val).symm).trans K'
  have hL : (M w.val).toLinearMap = L.toLinearMap := by
    apply LinearMap.ext
    intro t
    have ht := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply
      P.space.bundle U.bundle A i j w.val hipw hjw t
    change M w.val t = J ((G.tangent.equiv w.val).symm (H.symm t)) at ht
    rw [hH, hJ] at ht
    exact ht
  have hFval : F w = exteriorEquiv r L v := by
    change exteriorPower.map r (M w.val).toLinearMap v = exteriorPower.map r L.toLinearMap v
    rw [hL]
  have hn : F w ≠ 0 := by
    rw [hFval]
    exact (exteriorEquiv r L).map_ne_zero_iff.mpr hv
  refine ⟨hn, ?_⟩
  have hCL : C.trans L = (G.tangent.equiv w.val).symm.trans K' := by
    apply LinearEquiv.ext
    intro t
    simp [L]
  let ρ₀ := o.val w.val.val
  have hmap₁ := (exterior_ray_map_trans r C L ρ₀).symm
  have hmap₂ := @exterior_ray_map_trans
    (verticalSpace S T p hp w.val.val) (TangentSpace G.manifold w.val) (Euclidean r)
    _ _ _ _ _ _ r (G.tangent.equiv w.val).symm K' ρ₀
  have hmap₃ := congrArg (fun e => Module.Ray.map (exteriorEquiv r e) ρ₀) hCL
  have hmap : Module.Ray.map (exteriorEquiv r L) (σ ⟨w.val.val, hiw⟩) = ρ w :=
    hmap₁.trans (hmap₃.trans hmap₂)
  have hvval : rayOfNeZero ℝ (F w) hn =
      rayOfNeZero ℝ (exteriorEquiv r L v) ((exteriorEquiv r L).map_ne_zero_iff.mpr hv) :=
    (ray_eq_iff _ _).mpr (by rw [hFval])
  calc
    _ = rayOfNeZero ℝ (exteriorEquiv r L v) ((exteriorEquiv r L).map_ne_zero_iff.mpr hv) := hvval
    _ = Module.Ray.map (exteriorEquiv r L) (σ q) := by
      rw [← Module.Ray.map_apply (exteriorEquiv r L) v hv, Module.Ray.someVector_ray]
    _ = Module.Ray.map (exteriorEquiv r L) (σ ⟨w.val.val, hiw⟩) := congrArg _ hσw.symm
    _ = _ := hmap

private def alongFiber {Q : Type*} (L : Q → Type*) {y z : Q} (h : z = y)
    (v : L y) : L z :=
  h.symm ▸ v

private theorem alongFiber_total {Q : Type*} {L : Q → Type*} {F : Type*}
    {y z : Q} (h : z = y) (v : L y) :
    (⟨z, alongFiber L h v⟩ : Bundle.TotalSpace F L) = ⟨y, v⟩ := by
  subst z
  rfl

open SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open SmoothManifolds.ExteriorDerivativeResults (locallySmoothAlong_chart_iff vectorSmoothAt_restrict)

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

private def tangentTransport {y z : B} (e : z = y) :
    TangentSpace T y ≃ₗ[ℝ] TangentSpace T z := by
  subst z
  exact LinearEquiv.refl ℝ (TangentSpace T y)

private theorem tangentTransport_apply {y z : B} (e : z = y) (v : TangentSpace T y) :
    tangentTransport (T := T) e v = alongFiber (TangentSpace T) e v := by
  subst z
  rfl

private theorem differential_transport_apply (x : E) (y : B) (e : p x = y)
    (v : TangentSpace T y) (w : TangentSpace S x)
    (he : differentialValue S T p hp x w = tangentTransport (T := T) e v) :
    (Eq.rec (motive := fun z _ => TangentSpace S x →ₗ[ℝ] TangentSpace T z)
      (differentialValue S T p hp x) e) w = v := by
  subst y
  exact he

private theorem exists_smooth_lift {y : B} (G : FiberGeometry V y) :
    letI := V.source.realization.space.topology
    ∃ L : (x : fiber p y) → TangentSpace T y →ₗ[ℝ] TangentSpace S x.val,
      (∀ x v, fiberDifferential (hp := hp) x (L x v) = v) ∧
      ∀ v, IsSmoothMap G.manifold V.source.realization.space.bundle.totalManifold
        (fun x => ⟨x.val, L x v⟩) := by
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  letI := V.space.topology
  letI := V.pullback.space.topology
  obtain ⟨H, hH, _⟩ := SmoothManifolds.MetricSplittings.shortExact_splitting
    V.space.bundle V.source.realization.space.bundle V.pullback.space.bundle V.inclusion V.differential
    (fun x => (V.exact x).1) (fun x => (V.exact x).2.2) (fun x => (V.exact x).2.1)
  let C (x : fiber p y) := tangentTransport (T := T) x.property
  refine ⟨fun x => (H.linearMap x.val).comp (C x).toLinearMap, ?_, ?_⟩
  · intro x v
    apply differential_transport_apply (hp := hp) x.val y x.property v
    rw [← V.differential_eq]
    exact LinearMap.congr_fun (hH x.val) (C x v)
  · intro v
    have hconst : (fun x : fiber p y =>
        (⟨p x.val, C x v⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace T))) =
        fun _ => ⟨y, v⟩ := by
      funext x
      rw [show C x v = alongFiber (TangentSpace T) x.property v from tangentTransport_apply _ _]
      exact alongFiber_total x.property v
    have hc : IsSmoothMap G.manifold V.target.realization.space.bundle.totalManifold
        (fun x : fiber p y => ⟨p x.val, C x v⟩) := by
      rw [hconst]
      intro x
      exact ⟨continuousAt_const, fun _ _ _ _ _ _ =>
        ⟨Set.univ, isOpen_univ, trivial, fun _ => _, contDiffOn_const, Filter.EventuallyEq.rfl⟩⟩
    have hs := SmoothManifolds.BundleOperations.pullback_smooth_lift
      V.target.realization.space.bundle V.pullback G.manifold Subtype.val (fun x => C x v)
      G.tangent.inclusion_smooth hc
    intro x
    exact SmoothManifolds.manifoldContDiffAt_comp
      V.pullback.space.bundle.totalManifold.smoothStructure.property.1.1 (hs x) (H.smooth _)

set_option maxHeartbeats 650000 in
private theorem evaluate_in_coordinates {k : ℕ} (C : CotangentBundle S)
    (c : ModelChart m a E) (hc : c ∈ S.smoothStructure.val) (ω : Field S k)
    (x : c.source) (w : Fin k → TangentSpace S x.val) :
    evaluate (TangentSpace S x.val) k (ω x.val) w =
      ∑ I : Index m k, coefficients C k c hc ω x I *
        (Matrix.of (fun i j => C.tangent.fiberCoordinates.equiv c hc x.val x.property
          (w j) (Set.powersetCard.ofFinEmbEquiv.symm I i))).det := by
  classical
  rw [SmoothManifolds.FormPullbackResults.evaluate_eq_pairing,
    Geo06.DifferentialForms.coefficient_expansion C k c hc ω x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

private theorem evaluation_smooth_along {d k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] (R : SmoothManifold d c X) (f : X → E) (hf : IsSmoothMap R S f)
    (C : CotangentBundle S) (ω : Field S k) (hω : IsRegularField C ⊤ k ω)
    (x : X) (w : ∀ z, Fin k → TangentSpace S (f z))
    (hw : letI := C.realization.space.topology; ∀ i,
      ManifoldSmoothAt R.smoothStructure.val C.realization.space.bundle.totalManifold.smoothStructure.val
        (fun z => ⟨f z, w z i⟩) x) :
    VectorSmoothAt R.smoothStructure.val
      (fun z => evaluate (TangentSpace S (f z)) k (ω (f z)) (w z)) x := by
  classical
  letI := C.realization.space.topology
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 (f x)
  let A (z : E) := totalize (fun q : e.source => fun I : Index m k => coefficients C k e he ω q I) z
  have hA : VectorSmoothAt S.smoothStructure.val A (f x) :=
    (((locallySmoothAlong_chart_iff e he _).mp (hω e he)) ⟨f x, hxe⟩).totalize e.open_source
  have hAf := Geo06.SmoothBundleOperations.VectorSmoothAt.comp S.smoothStructure.property.1.1 hA (hf x)
  let j : TangentIndex S := ⟨e, he⟩
  let C₀ := C.realization.space.bundle
  let Z (z : X) (i : Fin k) := ((C₀.trivialization j) ⟨f z, w z i⟩).2
  have hb : f x ∈ C₀.baseSet j := by rw [C.realization.baseSet]; exact hxe
  have hZ : VectorSmoothAt R.smoothStructure.val Z x := by
    apply Geo06.SmoothBundleOperations.VectorSmoothAt.pi
    intro i
    let wᵢ (z : X) : Bundle.TotalSpace (Euclidean m) (TangentSpace S) := ⟨f z, w z i⟩
    exact Geo06.SmoothBundleOperations.VectorSmoothAt.comp (g := wᵢ)
      C₀.totalManifold.smoothStructure.property.1.1
      (Geo06.SmoothBundleOperations.trivializationCoordinates_smoothAt C₀ j (wᵢ x) hb) (hw i)
  let P (q : (Index m k → ℝ) × (Fin k → Euclidean m)) :=
    ∑ I : Index m k, q.1 I *
      (Matrix.of (fun i j => q.2 j (Set.powersetCard.ofFinEmbEquiv.symm I i))).det
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := by
    dsimp only [P]
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop
  apply Geo06.SmoothBundleOperations.VectorSmoothAt.congr
    (Geo06.SmoothBundleOperations.VectorSmoothAt.postcomp
      (Geo06.SmoothBundleOperations.VectorSmoothAt.prod hAf hZ) hP)
  filter_upwards [(hf x).1.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with z hz
  have hAz : A (f z) = fun I => coefficients C k e he ω ⟨f z, hz⟩ I :=
    totalize_of_mem (fun q : e.source => fun I : Index m k => coefficients C k e he ω q I) (f z) hz
  change P (A (f z), Z z) = evaluate (TangentSpace S (f z)) k (ω (f z)) (w z)
  have hZz (i : Fin k) : Z z i = C.tangent.fiberCoordinates.equiv e he (f z) hz (w z i) :=
    C.realization.coordinates j (f z) hz (w z i)
  rw [evaluate_in_coordinates C e he ω ⟨f z, hz⟩, hAz]
  simp only [P, hZz]

/-- A chart vector of the fiber carried into the source by its actual inclusion. -/
private theorem fiber_frame_smooth_at {y : B} (G : FiberGeometry V y)
    (C : CotangentBundle G.manifold) (c : ModelChart r a (fiber p y))
    (hc : c ∈ G.manifold.smoothStructure.val) (x : c.source) (v : Euclidean r) :
    letI := V.source.realization.space.topology
    ∃ w : (z : fiber p y) → TangentSpace G.manifold z,
      (∀ z (hz : z ∈ c.source), w z = (C.tangent.fiberCoordinates.equiv c hc z hz).symm v) ∧
      ManifoldSmoothAt G.manifold.smoothStructure.val
        V.source.realization.space.bundle.totalManifold.smoothStructure.val
        (fun z => ⟨z.val, (G.tangent.equiv z (w z)).val⟩) x.val := by
  letI := V.space.topology
  letI := V.source.realization.space.topology
  let U := G.tangent.realization.space
  let P := G.tangent.pullback
  letI := U.topology
  letI := P.space.topology
  let j : TangentIndex G.manifold := ⟨c, hc⟩
  let t := U.bundle.trivialization j
  let w (z : fiber p y) := t.symm z v
  have hbase : U.bundle.baseSet j = c.source := G.tangent.realization.baseSet j
  have hw : ∀ z (hz : z ∈ c.source), w z = (C.tangent.fiberCoordinates.equiv c hc z hz).symm v := by
    intro z hz
    have hz' := hbase.symm ▸ hz
    let J := U.bundle.fiberCoordinates j z hz'
    have hJ : J = C.tangent.fiberCoordinates.equiv c hc z hz := by
      have he := SmoothManifolds.TangentBundle.chartCoordinates_unique
        (G.tangent.tangent.fiberCoordinates.isCoordinates c hc z hz)
        (C.tangent.fiberCoordinates.isCoordinates c hc z hz)
      apply LinearEquiv.ext
      intro u
      exact (G.tangent.realization.coordinates j z hz u).trans (LinearEquiv.congr_fun he u)
    exact LinearEquiv.congr_fun (congrArg LinearEquiv.symm hJ) v
  refine ⟨w, hw, ?_⟩
  have hs : ManifoldSmoothAt G.manifold.smoothStructure.val U.bundle.totalManifold.smoothStructure.val
      (fun z => ⟨z, w z⟩) x.val := by
    have hx : x.val ∈ U.bundle.baseSet j := hbase.symm ▸ x.property
    apply Geo06.SmoothBundleOperations.smoothAt_from_trivialization U.bundle
      G.manifold.smoothStructure.property.1 j hx
      ((SmoothManifolds.manifoldContDiff_id ⊤ _ G.manifold.smoothStructure.property.1) x.val)
      (Geo06.SmoothBundleOperations.VectorSmoothAt.const _ v x.val) (fun _ => rfl)
    filter_upwards [c.open_source.mem_nhds x.property] with z hz
    have hz' : z ∈ U.bundle.baseSet j := hbase.symm ▸ hz
    exact (U.bundle.fiberCoordinates j z hz').apply_symm_apply v
  have hs' := SmoothManifolds.manifoldContDiffAt_comp U.bundle.totalManifold.smoothStructure.property.1.1
    hs (G.tangent.smooth ⟨x.val, w x.val⟩)
  have hs'' := SmoothManifolds.manifoldContDiffAt_comp P.space.bundle.totalManifold.smoothStructure.property.1.1
    hs' (P.canonical_smooth ⟨x.val, G.tangent.equiv x.val (w x.val)⟩)
  have hs''' := SmoothManifolds.manifoldContDiffAt_comp V.space.bundle.totalManifold.smoothStructure.property.1.1
    hs'' (V.inclusion.smooth ⟨x.val.val, G.tangent.equiv x.val (w x.val)⟩)
  exact SmoothManifolds.manifoldContDiffAt_congr hs'''
    (Eventually.of_forall fun z => by
      change (⟨z.val, V.inclusion.linearMap z.val (G.tangent.equiv z (w z))⟩ :
        Bundle.TotalSpace (Euclidean m) (TangentSpace S)) = ⟨z.val, (G.tangent.equiv z (w z)).val⟩
      rw [V.inclusion_eq]
      rfl)

end

set_option maxHeartbeats 1200000 in
theorem smooth_fiber_form : smooth_fiber_formType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V y G l ω hω v
  let r := m - n
  obtain ⟨η, hη, huniq⟩ := exists_fiber_form G ω v
  refine ⟨η, ⟨hη, ?_⟩, fun ξ hξ => huniq ξ hξ.1⟩
  intro C c hc
  apply (locallySmoothAlong_chart_iff c hc _).mpr
  intro x
  apply Geo06.SmoothBundleOperations.VectorSmoothAt.pi
  intro I
  obtain ⟨L, hL, hLs⟩ := exists_smooth_lift G
  let vI (i : Fin r) : Euclidean r := Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1
  choose w hw hwsm using fun i => fiber_frame_smooth_at G C c hc x (vI i)
  let W (z : fiber p y) := Fin.append (fun i => L z (v i))
    (fun j => (G.tangent.equiv z (w j z)).val)
  have hW : letI := V.source.realization.space.topology
      ∀ i, ManifoldSmoothAt G.manifold.smoothStructure.val
        V.source.realization.space.bundle.totalManifold.smoothStructure.val
        (fun z => ⟨z.val, W z i⟩) x.val := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [W, Fin.append_left] using hLs (v j) x.val
    · simpa only [W, Fin.append_right] using hwsm j
  have h := evaluation_smooth_along G.manifold Subtype.val G.tangent.inclusion_smooth
    V.source ω hω x.val W hW
  have h' := vectorSmoothAt_restrict G.manifold.smoothStructure.val c.source c.open_source _ x h
  apply Geo06.SmoothBundleOperations.VectorSmoothAt.congr h'
  apply Eventually.of_forall
  intro z
  change evaluate (TangentSpace S z.val.val) (l + r) (ω z.val.val) (W z.val) =
    coefficients C r c hc η z I
  rw [Geo06.DifferentialForms.coefficients_evaluate]
  unfold W
  rw [← hη z.val (fun i => L z.val (v i)) (fun j => w j z.val) (fun i => hL z.val (v i))]
  simp only [hw _ z.val z.property, vI, r]

/-- Fixing the vertical tuple leaves an alternating map on the horizontal slots. -/
private def insertVertical {l r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (A : AlternatingMap ℝ M ℝ (Fin (l + r)))
    (w : Fin r → M) : AlternatingMap ℝ M ℝ (Fin l) where
  toFun v := A (Fin.append v w)
  map_update_add' v i x y := by
    change A (Fin.append (update v i (x + y)) w) =
      A (Fin.append (update v i x) w) + A (Fin.append (update v i y) w)
    simp only [append_update_left, AlternatingMap.map_update_add]
  map_update_smul' v i c x := by
    change A (Fin.append (update v i (c • x)) w) = c • A (Fin.append (update v i x) w)
    simp only [append_update_left, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' v i j h hne := by
    apply A.map_eq_zero_of_eq _ (i := Fin.castAdd r i) (j := Fin.castAdd r j)
    · simpa only [Fin.append_left] using h
    · exact fun e => hne (Fin.castAdd_injective l r e)

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

/-- A fixed compact oriented fiber gives an alternating scalar coefficient on base tuples. -/
private theorem exists_integrated_alternating {y : B} (G : FiberGeometry V y)
    {l : ℕ} (ω : Field S (l + r)) (q : Orientation G.manifold)
    (η : (Fin l → TangentSpace T y) → CompactTopForm G.manifold)
    (hη : ∀ v, IsFiberForm G ω v (η v).field) :
    ∃ A : AlternatingMap ℝ (TangentSpace T y) ℝ (Fin l), ∀ v, A v = integralValue q (η v) := by
  classical
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  have hIn := Geo06.OrientedIntegration.integral_spec q
  letI : Module.Free ℝ (TangentSpace T y) := Module.Free.of_divisionRing ℝ (TangentSpace T y)
  choose D hD using fun x : fiber p y =>
    (fiberDifferential (hp := hp) x).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (fiberDifferential_surjective (V := V) x))
  let F (x : fiber p y) (w : Fin r → TangentSpace G.manifold x) :
      AlternatingMap ℝ (TangentSpace T y) ℝ (Fin l) :=
    (insertVertical (evaluate (TangentSpace S x.val) (l + r) (ω x.val))
      (fun j => (G.tangent.equiv x (w j)).val)).compLinearMap (D x)
  have hF (x : fiber p y) (w : Fin r → TangentSpace G.manifold x)
      (v : Fin l → TangentSpace T y) :
      evaluate (TangentSpace G.manifold x) r ((η v).field x) w = F x w v :=
    hη v x (fun j => D x (v j)) w (fun j => LinearMap.congr_fun (hD x) (v j))
  refine ⟨{ toFun := fun v => integralValue q (η v)
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := ?_ }, fun _ => rfl⟩
  · intro _ v i z z'
    apply hIn.1
    funext x
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).injective
    apply AlternatingMap.ext
    intro w
    simp only [Pi.add_apply, map_add, add_apply, hF]
    exact (F x w).map_update_add v i z z'
  · intro _ v i c z
    apply hIn.2.1
    funext x
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).injective
    apply AlternatingMap.ext
    intro w
    simp only [Pi.smul_apply, map_smul, smul_apply, hF]
    exact (F x w).map_update_smul v i c z
  · intro v i j hv hij
    have hzero : (η v).field = (0 : ℝ) • (η v).field := by
      rw [zero_smul]
      funext x
      apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).injective
      apply AlternatingMap.ext
      intro w
      simp only [Pi.zero_apply, map_zero, zero_apply, hF]
      exact (F x w).map_eq_zero_of_eq v hv hij
    exact (hIn.2.1 0 _ _ hzero).trans (zero_mul _)

end

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

private theorem same_fiber_structure {y : B} (G G' : FiberGeometry V y) :
    G.manifold.smoothStructure = G'.manifold.smoothStructure := by
  have h₁ := (G'.smoothness G.manifold id).mpr G.tangent.inclusion_smooth
  have h₂ := (G.smoothness G'.manifold id).mpr G'.tangent.inclusion_smooth
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro c hc
    have hmax := G'.manifold.smoothStructure.property.2 _
      (SmoothManifolds.maximalExtension_isContDiffAtlas G'.manifold.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension G'.manifold.smoothStructure.property.1)
    rw [← hmax]
    intro d hd
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun x hxc hxd => (h₁ x).2 c hc d hd hxc hxd)
      (fun x hxd hxc => (h₂ x).2 d hd c hc hxd hxc)
  · intro c hc
    have hmax := G.manifold.smoothStructure.property.2 _
      (SmoothManifolds.maximalExtension_isContDiffAtlas G.manifold.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension G.manifold.smoothStructure.property.1)
    rw [← hmax]
    intro d hd
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun x hxc hxd => (h₂ x).2 c hc d hd hxc hxd)
      (fun x hxd hxc => (h₁ x).2 d hd c hc hxd hxc)

private def sameStructureTangent {d : ℕ} {a' : ModelKind} {X : Type u}
    [TopologicalSpace X] (R R' : SmoothManifold d a' X)
    (h : R.smoothStructure = R'.smoothStructure) (x : X) :
    TangentSpace R x ≃ₗ[ℝ] TangentSpace R' x := by
  cases R
  cases R'
  cases h
  exact LinearEquiv.refl ℝ _

private theorem sameStructureTangent_spec {d : ℕ} {a' : ModelKind} {X : Type u}
    [TopologicalSpace X] (R R' : SmoothManifold d a' X)
    (h : R.smoothStructure = R'.smoothStructure) (x : X) :
    SmoothManifolds.DifferentialData.IsDifferential R R' id x
      (sameStructureTangent R R' h x).toLinearMap := by
  cases R
  cases R'
  cases h
  exact SmoothManifolds.differential_id _ x

private theorem fiber_geometry_compatible {y : B} (G G' : FiberGeometry V y)
    (x : fiber p y) :
    (sameStructureTangent G.manifold G'.manifold (same_fiber_structure G G') x).trans
      (G'.tangent.equiv x) = G.tangent.equiv x := by
  let A := sameStructureTangent G.manifold G'.manifold (same_fiber_structure G G') x
  have hid := (G'.smoothness G.manifold id).mpr G.tangent.inclusion_smooth
  have hdiff := SmoothManifolds.differential_comp G.manifold G'.manifold S id Subtype.val
    hid G'.tangent.inclusion_smooth x A.toLinearMap
    (differentialValue G'.manifold S Subtype.val G'.tangent.inclusion_smooth x)
    (sameStructureTangent_spec G.manifold G'.manifold (same_fiber_structure G G') x)
    (Geo06.TangentDifferential.differential_spec G'.manifold S Subtype.val G'.tangent.inclusion_smooth x)
  have heq := (SmoothManifolds.differential_exists G.manifold S Subtype.val
    G.tangent.inclusion_smooth x).unique hdiff
      (Geo06.TangentDifferential.differential_spec G.manifold S Subtype.val G.tangent.inclusion_smooth x)
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  change (G'.tangent.equiv x (A v)).val = (G.tangent.equiv x v).val
  rw [G'.tangent.equiv_eq, G.tangent.equiv_eq]
  exact LinearMap.congr_fun heq v

end

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

set_option maxHeartbeats 500000 in
private theorem fiber_ray_preserved {y : B} (G G' : FiberGeometry V y)
    (o : VerticalOrientation V) (x : fiber p y)
    (A : TangentSpace G.manifold x ≃ₗ[ℝ] TangentSpace G'.manifold x)
    (hcompat : ∀ w, G'.tangent.equiv x (A w) = G.tangent.equiv x w) :
    Module.Ray.map (exteriorEquiv r A) (fiberRay G o x) = fiberRay G' o x := by
  have h : (G.tangent.equiv x).symm.trans (A) = (G'.tangent.equiv x).symm := by
    apply LinearEquiv.ext
    intro w
    apply (G'.tangent.equiv x).injective
    change G'.tangent.equiv x (A ((G.tangent.equiv x).symm w)) =
      G'.tangent.equiv x ((G'.tangent.equiv x).symm w)
    rw [hcompat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let ρ := o.val x.val
  have htrans := @exterior_ray_map_trans
    (verticalSpace S T p hp x.val) (TangentSpace G.manifold x) (TangentSpace G'.manifold x)
    _ _ _ _ _ _ r (G.tangent.equiv x).symm A ρ
  exact htrans.symm.trans (congrArg (fun e => Module.Ray.map (exteriorEquiv r e) ρ) h)

set_option maxHeartbeats 600000 in
private theorem evaluate_pullbackField {d d' k : ℕ} {c c' : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold d c X) (R' : SmoothManifold d' c' Y) (f : X → Y)
    (L : ∀ x, TangentSpace R x →ₗ[ℝ] TangentSpace R' (f x))
    (ω : Field R' k) (x : X) (w : Fin k → TangentSpace R x) :
    evaluate (TangentSpace R x) k (pullbackField R R' f L ω x) w =
      evaluate (TangentSpace R' (f x)) k (ω (f x)) (fun i => L x (w i)) := by
  have h := @SmoothManifolds.FormPullbackResults.evaluate_fiberPullback
    (TangentSpace R x) (TangentSpace R' (f x))
    (inferInstanceAs (AddCommGroup (TangentSpace R x))) (inferInstanceAs (Module ℝ (TangentSpace R x)))
    (inferInstanceAs (AddCommGroup (TangentSpace R' (f x)))) (inferInstanceAs (Module ℝ (TangentSpace R' (f x))))
    k (L x) (ω (f x)) w
  simpa only [pullbackField] using h


set_option maxHeartbeats 650000 in
private theorem fiber_integral_congr_geometry {y : B} (G G' : FiberGeometry V y)
    (o : VerticalOrientation V) (q : Orientation G.manifold) (q' : Orientation G'.manifold)
    (hq : q.val = fiberRay G o) (hq' : q'.val = fiberRay G' o)
    {l : ℕ} (ω : Field S (l + r)) (v : Fin l → TangentSpace T y)
    (η : CompactTopForm G.manifold) (η' : CompactTopForm G'.manifold)
    (hη : IsFiberForm G ω v η.field) (hη' : IsFiberForm G' ω v η'.field) :
    integralValue q η = integralValue q' η' := by
  classical
  let e : Diffeomorph G.manifold.smoothStructure.val G'.manifold.smoothStructure.val :=
    ⟨Equiv.refl _, (G'.smoothness G.manifold id).mpr G.tangent.inclusion_smooth,
      (G.smoothness G'.manifold id).mpr G'.tangent.inclusion_smooth⟩
  let A (x : fiber p y) := sameStructureTangent G.manifold G'.manifold (same_fiber_structure G G') x
  have hA : ∀ x, SmoothManifolds.DifferentialData.IsDifferential
      G.manifold G'.manifold e.toEquiv x (A x).toLinearMap :=
    sameStructureTangent_spec G.manifold G'.manifold (same_fiber_structure G G')
  have hcompat (x : fiber p y) (w : TangentSpace G.manifold x) :
      G'.tangent.equiv x (A x w) = G.tangent.equiv x w :=
    LinearEquiv.congr_fun (fiber_geometry_compatible G G' x) w
  have ho (x : fiber p y) : orientationSign q q' (f := e.toEquiv) A x = true := by
    have hpres := fiber_ray_preserved G G' o x (A x) (hcompat x)
    let fRay : DeterminantRay G.manifold x → DeterminantRay G'.manifold x :=
      Module.Ray.map (exteriorEquiv r (A x))
    have hqv : q.val x = fiberRay G o x := congrArg (fun f : RayField G.manifold => f x) hq
    have hqv' : q'.val x = fiberRay G' o x := congrArg (fun f : RayField G'.manifold => f x) hq'
    have hpres' : fRay (q.val x) = q'.val x := by
      calc
        fRay (q.val x) = fRay (fiberRay G o x) := congrArg fRay hqv
        _ = fiberRay G' o x := hpres
        _ = q'.val x := hqv'.symm
    change (if fRay (q.val x) = q'.val x then true else false) = true
    simp only [hpres', ite_true]
  obtain ⟨ξ, hξ⟩ := Geo06.OrientedIntegration.diffeomorphism_form G.manifold G'.manifold e A hA η'
  have hξform : IsFiberForm G ω v ξ.field := by
    intro x lift w hlift
    have hfval : ξ.field x = pullbackField G.manifold G'.manifold e.toEquiv
        (fun z => (A z).toLinearMap) η'.field x :=
      congrArg (fun ω : Field G.manifold r => ω x) hξ
    have hvalues := evaluate_pullbackField G.manifold G'.manifold e.toEquiv
      (fun z => (A z).toLinearMap) η'.field x w
    have heval := hη' x lift (fun i => A x (w i)) hlift
    exact (congrArg (fun φ : SmoothManifolds.ExteriorData.Fiber (TangentSpace G.manifold x) r =>
      evaluate (TangentSpace G.manifold x) r φ w) hfval).trans
      (hvalues.trans (heval.trans (by simp only [hcompat])))
  have heq : ξ = η := by
    have hi := fiber_form_unique G ω v hξform hη
    cases ξ
    cases η
    cases hi
    rfl
  have h := Geo06.OrientedIntegration.constant_sign_substitution G.manifold G'.manifold e q q' A hA
    true ho (integralValue q) (integralValue q') (Geo06.OrientedIntegration.integral_spec q)
    (Geo06.OrientedIntegration.integral_spec q') η' ξ hξ
  simpa [heq, signValue] using h

private theorem fiber_top_exists (hs : smooth_fiber_formType.{u})
    {y : B} (G : FiberGeometry V y) {l : ℕ}
    (ω : Field S (l + r)) (hω : IsRegularField V.source ⊤ (l + r) ω)
    (v : Fin l → TangentSpace T y) :
    ∃ η : CompactTopForm G.manifold, IsFiberForm G ω v η.field := by
  obtain ⟨η, ⟨hη, hreg⟩, _⟩ := hs G ω hω v
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
  have hr0 : IsRegularField C 0 r η := by
    intro c hc x
    obtain ⟨U, hU, hxU, F, hF, he⟩ := hreg C c hc x
    exact ⟨U, hU, hxU, F, hF.of_le bot_le, he⟩
  have hcont := (Geo06.OrientedIntegration.continuous_top_form_iff C η).mpr
    ((Geo06.DifferentialForms.regular_iff_continuous C r η).mp hr0)
  letI := isCompact_iff_compactSpace.mp G.compact
  exact ⟨⟨η, hcont, isClosed_closure.isCompact⟩, hη⟩

end

private theorem fiber_integral_spec_of_fiber_forms (ho : fiber_ray_continuousType.{u})
    (hs : smooth_fiber_formType.{u}) : fiber_integral_specType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V o H l ω hω
  let G (y : B) := Classical.choice (fiber_geometry hp H V y)
  let q (y : B) : Orientation (G y).manifold := ⟨fiberRay (G y) o, ho (G y) o⟩
  choose η hη using fun (y : B) (v : Fin l → TangentSpace T y) =>
    fiber_top_exists hs (G y) ω hω v
  choose A hA using fun y : B => exists_integrated_alternating (G y) ω (q y) (η y) (hη y)
  choose β hβ using fun y : B =>
    (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y l).surjective (A y)
  have hσ : IsFiberIntegralInDegree o ω β := by
    intro y F v
    obtain ⟨ξ, hξ⟩ := fiber_top_exists hs F ω hω v
    let t : Orientation F.manifold := ⟨fiberRay F o, ho F o⟩
    refine ⟨t, ξ, rfl, hξ, ?_⟩
    rw [hβ, hA]
    exact fiber_integral_congr_geometry (G y) F o (q y) t rfl rfl ω v (η y v) ξ (hη y v) hξ
  have hε : IsFiberIntegralInDegree o ω (fiberIntegralInDegree o ω) :=
    Classical.epsilon_spec ⟨β, hσ⟩
  refine ⟨hε, fun γ hγ => ?_⟩
  funext y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y l).injective
  apply AlternatingMap.ext
  intro v
  exact (fiber_integral_eq hγ (G y) v (q y) (η y v) rfl (hη y v)).trans
    (fiber_integral_eq hε (G y) v (q y) (η y v) rfl (hη y v)).symm

theorem fiber_integral_substitution_of_spec (hspec : fiber_integral_specType.{u}) :
    fiber_integral_substitutionType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω y G v q η hq hη c F _ R f t A hA hsign
  obtain ⟨ξ, hξ⟩ := Geo06.OrientedIntegration.diffeomorphism_form R G.manifold f A hA η
  refine ⟨ξ, hξ, ?_⟩
  have heq := fiber_integral_eq (hspec o H ω hω).1 G v q η hq hη
  have hc := Geo06.OrientedIntegration.constant_sign_substitution R G.manifold f t q A hA
    true hsign (integralValue t) (integralValue q)
    (Geo06.OrientedIntegration.integral_spec t) (Geo06.OrientedIntegration.integral_spec q)
    η ξ hξ
  simpa [signValue, heq] using hc.symm

theorem fiber_integral_empty_of_spec (hspec : fiber_integral_specType.{u}) :
    fiber_integral_emptyType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω y hy
  letI := hy
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y l).injective
  ext v
  obtain ⟨G⟩ := fiber_geometry hp H V y
  obtain ⟨q, η, _, _, heq⟩ := (hspec o H ω hω).1 y G v
  simp only [map_zero, zero_apply, heq]
  exact Geo06.OrientedIntegration.empty_integral G.manifold q (integralValue q)
    (Geo06.OrientedIntegration.integral_spec q) η

private theorem compact_zero_sum {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d a M} (hd : d = 0) [CompactSpace M]
    (q : Orientation R) (η : CompactTopForm R) :
    Finite M ∧ integralValue q η = signedZeroSum hd q η := by
  subst d
  letI := SmoothManifolds.LocalIntegrationResults.zero_manifold_discrete R
  exact ⟨finite_of_compact_of_discrete,
    SmoothManifolds.GlobalIntegrationResults.zero_dimension R q (integralValue q)
      (Geo06.OrientedIntegration.integral_spec q) η⟩

theorem fiber_integral_rank_zero_of_spec (hspec : fiber_integral_specType.{u}) :
    fiber_integral_rank_zeroType.{u} := by
  intro m n a b E B _ _ S T p hp V o H hr l ω hω y G v q η hq hη
  letI := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨hf, hsum⟩ := compact_zero_sum hr q η
  exact ⟨hf, (fiber_integral_eq (hspec o H ω hω).1 G v q η hq hη).trans hsum⟩

theorem fiber_integral_spec : fiber_integral_specType.{u} :=
  fiber_integral_spec_of_fiber_forms fiber_ray_continuous smooth_fiber_form

theorem fiber_integral_substitution : fiber_integral_substitutionType.{u} :=
  fiber_integral_substitution_of_spec fiber_integral_spec

theorem fiber_integral_empty : fiber_integral_emptyType.{u} :=
  fiber_integral_empty_of_spec fiber_integral_spec

theorem fiber_integral_rank_zero : fiber_integral_rank_zeroType.{u} :=
  fiber_integral_rank_zero_of_spec fiber_integral_spec

end Geo06.OrientedFiberIntegral
