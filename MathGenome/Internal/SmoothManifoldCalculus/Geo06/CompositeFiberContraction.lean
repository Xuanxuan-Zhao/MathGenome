import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompositeFiberContraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.ProductsAndSigns
import Batteries.Tactic.OpenPrivate

/-! Restriction and contraction over the intermediate fiber in GEO-06 D04.05. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.CompositeFiberContraction

open SmoothManifolds (ModelKind manifoldContDiffAt_comp)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.LocalIntegrationData
open Specs.Geo06.CompositeFiberContraction Specs.Geo06.CornerFiberProduct
  Specs.Geo06.FiberIntegralBaseChange Specs.Geo06.OrientedFiberIntegral
  Specs.Geo06.OrientedSubmersionFubini Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Set
open scoped Topology

universe u

open private fiberDifferential_surjective fiber_form_unique fiber_integral_eq
  exterior_ray_map_trans evaluate_pullbackField
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
open private tangent_rank from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

private theorem smooth_comp {m n d : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {U : SmoothManifold d c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g) :
    IsSmoothMap S U (g ∘ f) :=
  fun x => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hf x) (hg (f x))

/-- Rank comparison for a submersion at a specified point of its source. -/
private theorem dim_le_of_vertical {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {f : X → Y} {hf : IsSmoothMap S T f} (V : VerticalTangentBundle S T f hf)
    (x : X) : n ≤ m := by
  have he := fiberDifferential_surjective (V := V)
    (y := f x) (⟨x, rfl⟩ : fiber f (f x))
  letI := V.source.realization.space.topology
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber V.source.realization.space.bundle x
  have h := LinearMap.finrank_le_finrank_of_surjective he
  change Module.finrank ℝ (TangentSpace T (f x)) ≤ Module.finrank ℝ (TangentSpace S x) at h
  rw [tangent_rank V.target.tangent (f x), tangent_rank V.source.tangent x] at h
  exact h

private theorem evaluate_castFieldDegree
    {m : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {k l : ℕ} (h : k = l) (ω : Field S k)
    (x : E) (v : Fin l → TangentSpace S x) :
    evaluate (TangentSpace S x) l (castFieldDegree h ω x) v =
      evaluate (TangentSpace S x) k (ω x) (v ∘ Fin.cast h) := by
  subst l
  rfl

private theorem castFieldDegree_trans {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} {j k l : ℕ}
    (h : j = k) (h' : k = l) (ω : Field S j) :
    castFieldDegree h' (castFieldDegree h ω) = castFieldDegree (h.trans h') ω := by
  cases h
  cases h'
  rfl

private theorem castFieldDegree_eq_transport {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} {j k : ℕ}
    (h : j = k) (ω : Field S j) : castFieldDegree h ω = (h ▸ ω) := by
  cases h
  rfl

private theorem regular_castFieldDegree {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} (C : CotangentBundle S)
    {k l : ℕ} (h : k = l) {ω : Field S k} (hw : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ l (castFieldDegree h ω) := by
  subst l
  exact hw

private theorem regular_change_cotangent {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} {k : ℕ}
    {ω : Field S k} (C D : CotangentBundle S) (h : IsRegularField C ⊤ k ω) :
    IsRegularField D ⊤ k ω := by
  intro e he
  have heq : (fun p : e.source => fun I : Index m k => coefficients D k e he ω p I) =
      (fun p : e.source => fun I : Index m k => coefficients C k e he ω p I) := by
    funext p I
    have hcoord := SmoothManifolds.TangentBundle.chartCoordinates_unique
      (D.tangent.fiberCoordinates.isCoordinates e he p.val p.property)
      (C.tangent.fiberCoordinates.isCoordinates e he p.val p.property)
    exact congrArg (fun J : TangentSpace S p.val ≃ₗ[ℝ] Euclidean m =>
      (((Pi.basisFun ℝ (Fin m)).map J.symm).dualBasis.exteriorPower k).repr (ω p.val) I) hcoord
  exact Eq.mp (congrArg (LocallyContDiffAlong ⊤ (fun p : e.source => (e p.val).val))
    heq.symm) (h e he)

section NestedFiber

variable {m n s : ℕ} {a b c : ModelKind} {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {R : SmoothManifold s c Z}
  {p : X → Y} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {o : VerticalOrientation V} {f : Z → Y}

/-- On a fiber of the pullback projection, the second projection is the
canonical bijection with the original fiber. -/
private def pullbackFiberEquiv (z : Z) :
    fiber (pullbackFst (f := f) (p := p)) z ≃ fiber p (f z) where
  toFun x := ⟨x.val.val.2, x.val.property.symm.trans (congrArg f x.property)⟩
  invFun x := ⟨⟨(z, x.val), x.property.symm⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

private theorem pullbackFiberEquiv_smooth
    (P : OrientedPullback (T' := R) (V := V) f o) (z : Z)
    (G : FiberGeometry P.vertical z) (F : FiberGeometry V (f z)) :
    IsSmoothMap G.manifold F.manifold (pullbackFiberEquiv (f := f) (p := p) z) := by
  apply (F.smoothness G.manifold (pullbackFiberEquiv (f := f) (p := p) z)).mpr
  change IsSmoothMap G.manifold S (pullbackSnd (f := f) (p := p) ∘ Subtype.val)
  exact smooth_comp G.tangent.inclusion_smooth P.smooth_to_source

private theorem pullbackFiberEquiv_symm_smooth
    (P : OrientedPullback (T' := R) (V := V) f o) (z : Z)
    (G : FiberGeometry P.vertical z) (F : FiberGeometry V (f z)) :
    IsSmoothMap F.manifold G.manifold (pullbackFiberEquiv (f := f) (p := p) z).symm := by
  apply (G.smoothness F.manifold _).mpr
  apply (P.universal F.manifold _).mpr
  refine ⟨?_, F.tangent.inclusion_smooth⟩
  change IsSmoothMap F.manifold R (fun _ => z)
  intro x
  refine ⟨continuousAt_const, ?_⟩
  intro e he c hc hx hz
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => (c z).val, contDiff_const.contDiffOn,
    Filter.Eventually.of_forall (fun _ => rfl)⟩

end NestedFiber

private theorem differential_of_diffeomorph {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (S : SmoothManifold m a X) (T : SmoothManifold n b Y)
    (e : X ≃ Y) (he : IsSmoothMap S T e) (he' : IsSmoothMap T S e.symm) :
    ∃ (D : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (e x)),
      ∀ x, (D x).toLinearMap = differentialValue S T e he x := by
  let F : Diffeomorph S.smoothStructure.val T.smoothStructure.val := ⟨e, he, he'⟩
  choose D hD using fun x => Geo06.TangentDifferential.differential_diffeomorph S T F x
  refine ⟨D, fun x => ?_⟩
  obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists S T e he x
  exact (hL _ (hD x)).trans (hL _ (SmoothManifolds.differential_spec S T e he x)).symm

private theorem exteriorEquiv_refl {X : Type u} [AddCommGroup X] [Module ℝ X] (k : ℕ) :
    exteriorEquiv k (LinearEquiv.refl ℝ X) = LinearEquiv.refl ℝ (⋀[ℝ]^k X) := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (exteriorPower.map_id (n := k)) x

private theorem exterior_ray_roundtrip {X Y : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (k : ℕ) (A : X ≃ₗ[ℝ] Y) (ρ : Module.Ray ℝ (⋀[ℝ]^k Y)) :
    Module.Ray.map (exteriorEquiv k A) (Module.Ray.map (exteriorEquiv k A.symm) ρ) = ρ := by
  simp only [← exterior_ray_map_trans k A.symm A ρ, LinearEquiv.symm_trans_self,
    exteriorEquiv_refl, Module.Ray.map_refl, Equiv.refl_apply]

private theorem raysMatch_roundtrip {X Y : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (k : ℕ) (A : X ≃ₗ[ℝ] Y) (ρ : Module.Ray ℝ (⋀[ℝ]^k Y)) :
    RaysMatch (rfl : k = k) A (Module.Ray.map (exteriorEquiv k A.symm) ρ) ρ :=
  exterior_ray_roundtrip k A ρ

/-- Transport both the ray and top form by the actual differential, and
apply oriented substitution. -/
private theorem transport_top_form {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (S : SmoothManifold m a X) (T : SmoothManifold n b Y)
    (h : n = m) (e : X ≃ Y) (he : IsSmoothMap S T e) (he' : IsSmoothMap T S e.symm)
    (D : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (e x))
    (hD : ∀ x, (D x).toLinearMap = differentialValue S T e he x)
    (q : Orientation T) (η : CompactTopForm T) :
    ∃ (t : Orientation S) (ξ : CompactTopForm S),
      (∀ x, RaysMatch h.symm (D x) (t.val x) (q.val (e x))) ∧
      ξ.field = castFieldDegree h (smoothPullbackValue S T e he η.field) ∧
      integralValue t ξ = integralValue q η := by
  subst n
  let F : Diffeomorph S.smoothStructure.val T.smoothStructure.val := ⟨e, he, he'⟩
  have hED (x : X) : IsDifferential S T e x (D x).toLinearMap := by
    rw [hD]
    exact SmoothManifolds.differential_spec S T e he x
  let ρ : RayField S := fun x =>
    Module.Ray.map (determinantMap m (D x).symm) (q.val (e x))
  have hρ : IsContinuousRayField ρ :=
    SmoothManifolds.OrientationProducts.pullbackRayField_continuous S T e he q D hED
  let t : Orientation S := ⟨ρ, hρ⟩
  have ht (x : X) : RaysMatch rfl (D x) (t.val x) (q.val (e x)) := by
    have hr := @raysMatch_roundtrip (TangentSpace S x) (TangentSpace T (e x))
      (inferInstanceAs (AddCommGroup (TangentSpace S x)))
      (inferInstanceAs (Module ℝ (TangentSpace S x)))
      (inferInstanceAs (AddCommGroup (TangentSpace T (e x))))
      (inferInstanceAs (Module ℝ (TangentSpace T (e x))))
      m (D x) (q.val (e x))
    have hrho : t.val x = Module.Ray.map (exteriorEquiv m (D x).symm) (q.val (e x)) := rfl
    rw [hrho]
    exact hr
  have hs (x : X) : orientationSign t q D x = true := by
    classical
    unfold orientationSign
    exact ite_eq_left (ht x)
  obtain ⟨ξ, hξ⟩ := Geo06.OrientedIntegration.diffeomorphism_form S T F D hED η
  have hξ' := Geo06.OrientedIntegration.diffeomorphism_pullback_eq S T F D hED he η
  refine ⟨t, ξ, ht, hξ.trans hξ'.symm, ?_⟩
  simpa only [signValue, Bool.true_eq, ite_true, one_mul] using Geo06.OrientedIntegration.constant_sign_substitution S T F t q D hED
    true hs _ _ (Geo06.OrientedIntegration.integral_spec t)
    (Geo06.OrientedIntegration.integral_spec q) η ξ hξ

private theorem positive_map_iff {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (A : X ≃ₗ[ℝ] Y) (ρ : Module.Ray ℝ X) (v : X) :
    IsPositive (Module.Ray.map A ρ) (A v) ↔ IsPositive ρ v := by
  constructor
  · rintro ⟨hv, hr⟩
    have hne : v ≠ 0 := A.map_ne_zero_iff.mp hv
    refine ⟨hne, (Module.Ray.map A).injective ?_⟩
    rw [Module.Ray.map_apply]
    exact hr
  · rintro ⟨hv, rfl⟩
    exact ⟨A.map_ne_zero_iff.mpr hv, (Module.Ray.map_apply A v hv).symm⟩

private theorem exteriorEquiv_smul_wedge {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (A : X ≃ₗ[ℝ] Y) {r : ℕ} (c : ℝ) (v : Fin r → X) :
    exteriorEquiv r A (c • exteriorPower.ιMulti ℝ r v) =
      c • exteriorPower.ιMulti ℝ r (fun j => A (v j)) := by
  rw [map_smul]
  exact congrArg (c • ·) (exteriorPower.map_apply_ιMulti A.toLinearMap v)

private theorem append_map {X Y : Type*} {s r : ℕ} (f : X → Y)
    (v : Fin s → X) (w : Fin r → X) :
    (fun j => f (Fin.append v w j)) = Fin.append (fun i => f (v i)) (fun i => f (w i)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

private theorem transport_ordered_wedges
    {K L Q K' L' Q' : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L] [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup K'] [Module ℝ K'] [AddCommGroup L'] [Module ℝ L']
    [AddCommGroup Q'] [Module ℝ Q']
    (k : K' ≃ₗ[ℝ] K) (l : L' ≃ₗ[ℝ] L) (q : Q' ≃ₗ[ℝ] Q)
    (i : K →ₗ[ℝ] L) (j : L →ₗ[ℝ] Q) (i' : K' →ₗ[ℝ] L') (j' : L' →ₗ[ℝ] Q')
    (hi : ∀ v, l (i' v) = i (k v)) (hj : ∀ v, j (l v) = q (j' v))
    {s r t r' t' : ℕ} (h : s + r = t) (h' : s + r' = t')
    (hr : r' = r) (ht : t' = t)
    (rk : Module.Ray ℝ (⋀[ℝ]^r K)) (rl : Module.Ray ℝ (⋀[ℝ]^t L))
    (rq : Module.Ray ℝ (⋀[ℝ]^s Q))
    (rk' : Module.Ray ℝ (⋀[ℝ]^r' K')) (rl' : Module.Ray ℝ (⋀[ℝ]^t' L'))
    (rq' : Module.Ray ℝ (⋀[ℝ]^s Q'))
    (hk : RaysMatch hr k rk' rk) (hl : RaysMatch ht l rl' rl)
    (hq : RaysMatch rfl q rq' rq)
    (hordered : RespectsOrderedWedgeRays i j h rk rq rl) :
    RespectsOrderedWedgeRays i' j' h' rk' rq' rl' := by
  subst r' t' t
  intro v w lift a b hv hva hwb
  have hqv := (positive_map_iff (exteriorEquiv s q) rq' _).2 hva
  have hkw := (positive_map_iff (exteriorEquiv r k) rk' _).2 hwb
  rw [exteriorEquiv_smul_wedge, show Module.Ray.map (exteriorEquiv s q) rq' = rq from hq] at hqv
  rw [exteriorEquiv_smul_wedge, show Module.Ray.map (exteriorEquiv r k) rk' = rk from hk] at hkw
  have hp := hordered (fun z => q (v z)) (fun z => k (w z)) (fun z => l (lift z)) a b
    (fun z => (hj (lift z)).trans (congrArg q (hv z))) hqv hkw
  change IsPositive rl ((a * b) • exteriorPower.ιMulti ℝ (s + r) _) at hp
  change IsPositive rl' ((a * b) • exteriorPower.ιMulti ℝ (s + r) _)
  apply (positive_map_iff (exteriorEquiv (s + r) l) rl' _).1
  rw [exteriorEquiv_smul_wedge, append_map,
    show Module.Ray.map (exteriorEquiv (s + r) l) rl' = rl from hl]
  simpa only [hi] using hp

private theorem raysMatch_trans {X Y Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {r s t : ℕ} (h : r = s) (h' : s = t) (A : X ≃ₗ[ℝ] Y) (B : Y ≃ₗ[ℝ] Z)
    {ρ : Module.Ray ℝ (⋀[ℝ]^r X)} {σ : Module.Ray ℝ (⋀[ℝ]^s Y)} {τ : Module.Ray ℝ (⋀[ℝ]^t Z)}
    (hA : RaysMatch h A ρ σ) (hB : RaysMatch h' B σ τ) :
    RaysMatch (h.trans h') (A.trans B) ρ τ := by
  subst s t
  exact (exterior_ray_map_trans r A B ρ).trans
    ((congrArg (Module.Ray.map (exteriorEquiv r B)) hA).trans hB)

private theorem fiberRay_match
    {m n : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {p : X → Y} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) {y : Y} (G : FiberGeometry V y)
    (x : fiber p y) :
    @RaysMatch (TangentSpace G.manifold x) ↥(verticalSpace S T p hp x.val)
      inferInstance inferInstance inferInstance inferInstance (m - n) (m - n)
      rfl (G.tangent.equiv x) (fiberRay G o x) (o.val x.val) :=
  @raysMatch_roundtrip (TangentSpace G.manifold x) ↥(verticalSpace S T p hp x.val)
    inferInstance inferInstance inferInstance inferInstance (m - n)
    (G.tangent.equiv x) (o.val x.val)

private theorem differential_comp_eq
    {m n d : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {U : SmoothManifold d c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (hgf : IsSmoothMap S U (g ∘ f)) (x : X) (v : TangentSpace S x) :
    differentialValue S U (g ∘ f) hgf x v =
      differentialValue T U g hg (f x) (differentialValue S T f hf x v) := by
  obtain ⟨_, h⟩ := Geo06.TangentDifferential.differential_comp_eq S T U f g hf hg x
  exact LinearMap.congr_fun h v

private theorem differential_congr
    {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {f g : X → Y} (h : f = g) (hf : IsSmoothMap S T f) (hg : IsSmoothMap S T g)
    (x : X) (v : TangentSpace S x) :
    HEq (differentialValue S T f hf x v) (differentialValue S T g hg x v) := by
  subst g
  rfl

private theorem fiberDifferential_heq
    {m n : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {f : X → Y}
    {hf : IsSmoothMap S T f} (x : X) (y : Y) (hx : f x = y) (v : TangentSpace S x) :
    HEq (fiberDifferential (hp := hf) (⟨x, hx⟩ : fiber f y) v)
      (differentialValue S T f hf x v) := by
  subst y
  rfl

private theorem fiberDifferential_comp
    {m n d : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {U : SmoothManifold d c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (hgf : IsSmoothMap S U (g ∘ f)) (x : X) (y : Y) (z : Z)
    (hx : f x = y) (hy : g y = z) (v : TangentSpace S x) :
    fiberDifferential (hp := hgf) (⟨x, (congrArg g hx).trans hy⟩ : fiber (g ∘ f) z) v =
      fiberDifferential (hp := hg) (⟨y, hy⟩ : fiber g z)
        (fiberDifferential (hp := hf) (⟨x, hx⟩ : fiber f y) v) := by
  subst y z
  exact differential_comp_eq hf hg hgf x v

private theorem fiberDifferential_square
    {m n d k : ℕ} {a b c e : ModelKind} {X Y Z W : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {U : SmoothManifold d c Z} {V : SmoothManifold k e W}
    {f : X → Y} {g : Z → W} {A : X → Z} {B : Y → W}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap U V g)
    (hA : IsSmoothMap S U A) (hB : IsSmoothMap T V B)
    (h : g ∘ A = B ∘ f)
    (x : X) (y : Y) (hx : f x = y) (hy : g (A x) = B y) (v : TangentSpace S x) :
    fiberDifferential (hp := hg) (⟨A x, hy⟩ : fiber g (B y))
        (differentialValue S U A hA x v) =
      differentialValue T V B hB y
        (fiberDifferential (hp := hf) (⟨x, hx⟩ : fiber f y) v) := by
  subst y
  have hd := differential_congr h (smooth_comp hA hg) (smooth_comp hf hB) x v
  rw [differential_comp_eq hA hg, differential_comp_eq hf hB] at hd
  exact eq_of_heq ((fiberDifferential_heq (A x) (B (f x)) hy _).trans hd)

private theorem raysMatch_cancel_right {X Y Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {r s : ℕ} (h : r = s) (A : X ≃ₗ[ℝ] Y) (B : Y ≃ₗ[ℝ] Z)
    {ρ : Module.Ray ℝ (⋀[ℝ]^r X)} {σ : Module.Ray ℝ (⋀[ℝ]^s Y)}
    {τ : Module.Ray ℝ (⋀[ℝ]^s Z)}
    (hAB : RaysMatch h (A.trans B) ρ τ) (hB : RaysMatch rfl B σ τ) :
    RaysMatch h A ρ σ := by
  subst s
  apply (Module.Ray.map (exteriorEquiv r B)).injective
  change Module.Ray.map (exteriorEquiv r B) (Module.Ray.map (exteriorEquiv r A) ρ) =
    Module.Ray.map (exteriorEquiv r B) σ
  exact (exterior_ray_map_trans r A B ρ).symm.trans (hAB.trans hB.symm)

private theorem raysMatch_injective {X Y : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {r s : ℕ} (h : r = s) (A : X ≃ₗ[ℝ] Y)
    {ρ ρ' : Module.Ray ℝ (⋀[ℝ]^r X)} {σ : Module.Ray ℝ (⋀[ℝ]^s Y)}
    (hρ : RaysMatch h A ρ σ) (hρ' : RaysMatch h A ρ' σ) : ρ = ρ' := by
  subst s
  exact (Module.Ray.map (exteriorEquiv r A)).injective (hρ.trans hρ'.symm)

section NestedTangent

variable {m n s : ℕ} {a b c : ModelKind} {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : SmoothManifold m a X} {T : SmoothManifold n b Y} {R : SmoothManifold s c Z}
  {p : X → Y} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {o : VerticalOrientation V} {f : Z → Y}

private theorem pullbackFiber_tangent
    (P : OrientedPullback (T' := R) (V := V) f o) (z : Z)
    (G : FiberGeometry P.vertical z) (F : FiberGeometry V (f z))
    (D : ∀ x, TangentSpace G.manifold x ≃ₗ[ℝ]
      TangentSpace F.manifold (pullbackFiberEquiv (f := f) (p := p) z x))
    (hD : ∀ x, (D x).toLinearMap = differentialValue G.manifold F.manifold
      (pullbackFiberEquiv (f := f) (p := p) z) (pullbackFiberEquiv_smooth P z G F) x)
    (x : _) :
    (D x).trans (F.tangent.equiv (pullbackFiberEquiv (f := f) (p := p) z x)) =
      (G.tangent.equiv x).trans (P.verticalEquiv x.val) := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  change (F.tangent.equiv (pullbackFiberEquiv (f := f) (p := p) z x) (D x v)).val =
    (P.verticalEquiv x.val (G.tangent.equiv x v)).val
  rw [F.tangent.equiv_eq, P.verticalEquiv_apply, G.tangent.equiv_eq]
  have heq : (Subtype.val : fiber p (f z) → X) ∘ (pullbackFiberEquiv (f := f) (p := p) z : _ → _) =
      (pullbackSnd (f := f) (p := p)) ∘ (Subtype.val : fiber _ z → _) := rfl
  have hd := differential_congr heq (smooth_comp (pullbackFiberEquiv_smooth P z G F)
    F.tangent.inclusion_smooth) (smooth_comp G.tangent.inclusion_smooth P.smooth_to_source) x v
  rw [differential_comp_eq (pullbackFiberEquiv_smooth P z G F) F.tangent.inclusion_smooth,
    differential_comp_eq G.tangent.inclusion_smooth P.smooth_to_source] at hd
  rw [show D x v = _ from LinearMap.congr_fun (hD x) v]
  exact eq_of_heq hd

private theorem pullbackFiber_ray
    (P : OrientedPullback (T' := R) (V := V) f o) (hP : RespectsVerticalOrientation P) (z : Z)
    (G : FiberGeometry P.vertical z) (F : FiberGeometry V (f z))
    (D : ∀ x, TangentSpace G.manifold x ≃ₗ[ℝ]
      TangentSpace F.manifold (pullbackFiberEquiv (f := f) (p := p) z x))
    (hD : ∀ x, (D x).toLinearMap = differentialValue G.manifold F.manifold
      (pullbackFiberEquiv (f := f) (p := p) z) (pullbackFiberEquiv_smooth P z G F) x)
    (h : ((s + m - n) - s) = m - n) (x : _) :
    RaysMatch h (D x) (fiberRay G P.orientation x) (fiberRay F o (pullbackFiberEquiv (f := f) (p := p) z x)) := by
  let u := pullbackFiberEquiv (f := f) (p := p) z x
  let W := TangentSpace G.manifold x
  let W' := TangentSpace F.manifold u
  let K := ↥(verticalSpace S T p hp (pullbackSnd x.val))
  let K' := ↥(verticalSpace P.manifold R (pullbackFst (f := f) (p := p)) P.smooth_pr x.val)
  let A := G.tangent.equiv x
  let B := P.verticalEquiv x.val
  let C := F.tangent.equiv u
  have hpair := @raysMatch_trans W K' K
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((s + m - n) - s) ((s + m - n) - s) (m - n) rfl h A B
    (fiberRay G P.orientation x) (P.orientation.val x.val) (o.val (pullbackSnd x.val))
    (fiberRay_match P.orientation G x) (hP x.val)
  refine @raysMatch_cancel_right W W' K
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((s + m - n) - s) (m - n) h (D x) C
    (fiberRay G P.orientation x) (fiberRay F o u) (o.val (pullbackSnd x.val)) ?_
    (fiberRay_match o F u)
  exact Eq.mp (congrArg (fun e : W ≃ₗ[ℝ] K =>
    @RaysMatch W K inferInstance inferInstance inferInstance inferInstance _ _
      h e (fiberRay G P.orientation x) (o.val (pullbackSnd x.val)))
    (pullbackFiber_tangent P z G F D hD x).symm) hpair

end NestedTangent

section CompositeFiber

variable {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
  {p : E → B} {q : B → C}
  {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
  {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
  {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
  {op : VerticalOrientation Vp} {oq : VerticalOrientation Vq} {oqp : VerticalOrientation Vqp}
  {y : C} {Gq : FiberGeometry Vq y} {Gqp : FiberGeometry Vqp y}
  (P : OrientedPullback (T' := Gq.manifold) (V := Vp) Subtype.val op)
  {hf : IsSmoothMap P.manifold Gqp.manifold (compositeFiberEquiv p q y).symm}

local notation "R" => P.manifold
local notation "π" => (pullbackFst (f := (Subtype.val : fiber q y → B)) (p := p))
local notation "F" => (pullbackSnd (f := (Subtype.val : fiber q y → B)) (p := p))
local notation "e" => (compositeFiberEquiv p q y)
local notation "eInv" => (Equiv.symm (compositeFiberEquiv p q y))
local notation "s" => (n - d)
local notation "r" => (m - n)
local notation "t" => (m - d)
local notation "M" => (s + m - n)
local notation "r'" => (M - s)

/-- The inverse slice map followed by inclusion is the second pullback
projection, hence they have the same composite differential. -/
private theorem composite_inclusion_diff
    (D : ∀ z, TangentSpace R z ≃ₗ[ℝ] TangentSpace Gqp.manifold (eInv z))
    (hD : ∀ z, (D z).toLinearMap = differentialValue R Gqp.manifold eInv hf z)
    (z : _) (v : TangentSpace R z) :
    (Gqp.tangent.equiv (eInv z) (D z v)).val =
      differentialValue R S F P.smooth_to_source z v := by
  have h := differential_comp_eq hf Gqp.tangent.inclusion_smooth P.smooth_to_source z v
  rw [Gqp.tangent.equiv_eq]
  have hd := LinearMap.congr_fun (hD z) v
  rw [show D z v = _ from hd]
  exact h.symm

private theorem projection_diff (x : fiber (q ∘ p) y) (v : TangentSpace R (e x)) :
    differentialValue S T p hp x.val (differentialValue R S F P.smooth_to_source (e x) v) =
      (Gq.tangent.equiv (π (e x)) (differentialValue R Gq.manifold π P.smooth_pr (e x) v)).val := by
  have heq : p ∘ F = Subtype.val ∘ π := funext (fun z => z.property.symm)
  have hd := differential_congr heq (smooth_comp P.smooth_to_source hp)
    (smooth_comp P.smooth_pr Gq.tangent.inclusion_smooth) (e x) v
  rw [differential_comp_eq P.smooth_to_source hp,
    differential_comp_eq P.smooth_pr Gq.tangent.inclusion_smooth] at hd
  rw [Gq.tangent.equiv_eq]
  exact eq_of_heq hd

set_option cleanup.letToHave false in
set_option linter.all false in
private theorem baseFirst_of_composite
    (h : s + r = t) (hr : r' = r) (hDim : M = t) (hTop : s + r' = M)
    (i : ∀ x, verticalSpace S T p hp x →ₗ[ℝ] verticalSpace S U (q ∘ p) hqp x)
    (j : ∀ x, verticalSpace S U (q ∘ p) hqp x →ₗ[ℝ] verticalSpace T U q hq (p x))
    (hi : ∀ x w, (i x w).val = w.val)
    (hj : ∀ x w, (j x w).val = differentialValue S T p hp x w.val)
    (ho : ∀ x, RespectsOrderedWedgeRays (i x) (j x) h (op.val x) (oq.val (p x)) (oqp.val x))
    (hP : RespectsVerticalOrientation P)
    (aq : Orientation Gq.manifold) (haq : aq.val = fiberRay Gq oq)
    (aqp : Orientation Gqp.manifold) (haqp : aqp.val = fiberRay Gqp oqp)
    (oR : Orientation R)
    (D : ∀ z, TangentSpace R z ≃ₗ[ℝ] TangentSpace Gqp.manifold (eInv z))
    (hD : ∀ z, (D z).toLinearMap = differentialValue R Gqp.manifold eInv hf z)
    (hRay : ∀ z, @RaysMatch (TangentSpace R z) (TangentSpace Gqp.manifold (eInv z))
      inferInstance inferInstance inferInstance inferInstance M t hDim
      (D z) (oR.val z) (aqp.val (eInv z))) :
    @HasBaseFirstFiberOrientation M s P.kind b
      (fiberProduct (Subtype.val : fiber q y → B) p) (fiber q y)
      inferInstance inferInstance R Gq.manifold π P.smooth_pr P.vertical
      hTop oR aq P.orientation := by
  let goal (z : fiberProduct (Subtype.val : fiber q y → B) p) : Prop :=
    RespectsOrderedWedgeRays (verticalSpace R Gq.manifold π P.smooth_pr z).subtype
      (differentialValue R Gq.manifold π P.smooth_pr z) hTop
      (P.orientation.val z) (aq.val (π z)) (oR.val z)
  change ∀ z, goal z
  refine ((compositeFiberEquiv p q y).surjective.forall (p := goal)).mpr ?_
  intro x
  let k := P.verticalEquiv (e x)
  let l := (D (e x)).trans (Gqp.tangent.equiv x)
  let Q := Gq.tangent.equiv (π (e x))
  have hik (w : verticalSpace R Gq.manifold π P.smooth_pr (e x)) :
      l w.val = i x.val (k w) := by
    apply Subtype.ext
    exact (composite_inclusion_diff (Gq := Gq) (Gqp := Gqp) P D hD (e x) w.val).trans
      ((P.verticalEquiv_apply (e x) w).symm.trans (hi x.val (k w)).symm)
  have hjq (v : TangentSpace R (e x)) :
      j x.val (l v) = Q (differentialValue R Gq.manifold π P.smooth_pr (e x) v) := by
    apply Subtype.ext
    exact (hj x.val (l v)).trans
      ((congrArg (differentialValue S T p hp x.val)
        (composite_inclusion_diff (Gq := Gq) (Gqp := Gqp) P D hD (e x) v)).trans
        (projection_diff (Gq := Gq) P x v))
  let K := ↥(verticalSpace S T p hp x.val)
  let L := ↥(verticalSpace S U (q ∘ p) hqp x.val)
  let B := ↥(verticalSpace T U q hq (p x.val))
  let K' := ↥(verticalSpace R Gq.manifold π P.smooth_pr (e x))
  let W := TangentSpace Gqp.manifold x
  let L' := TangentSpace R (e x)
  let B' := TangentSpace Gq.manifold (π (e x))
  let baseMatch (ρ : Module.Ray ℝ (⋀[ℝ]^s B')) : Prop :=
    @RaysMatch B' B inferInstance inferInstance inferInstance inferInstance
      s s rfl Q ρ (oq.val (p x.val))
  have hQ : baseMatch (aq.val (π (e x))) :=
    Eq.mp (congrArg baseMatch (congrFun haq (π (e x))).symm)
      (fiberRay_match oq Gq (π (e x)))
  let totalMatch (ρ : Module.Ray ℝ (⋀[ℝ]^t W)) : Prop :=
    @RaysMatch W L inferInstance inferInstance inferInstance inferInstance
      t t rfl (Gqp.tangent.equiv x) ρ (oqp.val x.val)
  have hW : totalMatch (aqp.val x) :=
    Eq.mp (congrArg totalMatch (congrFun haqp x).symm) (fiberRay_match oqp Gqp x)
  let totalDiff : L' ≃ₗ[ℝ] W := D (e x)
  have hTotal : @RaysMatch L' W inferInstance inferInstance inferInstance inferInstance
      M t hDim totalDiff (oR.val (e x)) (aqp.val x) := hRay (e x)
  have hl : @RaysMatch L' L inferInstance inferInstance inferInstance inferInstance
      M t hDim l (oR.val (e x)) (oqp.val x.val) :=
    @raysMatch_trans L' W L
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      M t t hDim rfl totalDiff (Gqp.tangent.equiv x) (oR.val (e x)) (aqp.val x)
      (oqp.val x.val) hTotal hW
  let incl : K' →ₗ[ℝ] L' := (verticalSpace R Gq.manifold π P.smooth_pr (e x)).subtype
  let proj : L' →ₗ[ℝ] B' := differentialValue R Gq.manifold π P.smooth_pr (e x)
  have hKernel : @RaysMatch K' K inferInstance inferInstance inferInstance inferInstance
      r' r hr k (P.orientation.val (e x)) (op.val x.val) := hP (e x)
  have hOrdered : @RespectsOrderedWedgeRays K L B
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      r s t (i x.val) (j x.val) h (op.val x.val) (oq.val (p x.val)) (oqp.val x.val) :=
    ho x.val
  as_aux_lemma =>
    change @RespectsOrderedWedgeRays K' L' B'
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      r' s M incl proj hTop (P.orientation.val (e x)) (aq.val (π (e x))) (oR.val (e x))
    refine @transport_ordered_wedges K L B K' L' B'
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      k l Q (i x.val) (j x.val) incl proj ?_ ?_ s r t r' M
      h hTop hr hDim (op.val x.val) (oqp.val x.val) (oq.val (p x.val))
      (P.orientation.val (e x)) (oR.val (e x)) (aq.val (π (e x)))
      ?_ ?_ ?_ ?_
    · intro w
      change l w.val = i x.val (k w)
      exact hik w
    · intro v
      change j x.val (l v) = Q (differentialValue R Gq.manifold π P.smooth_pr (e x) v)
      exact hjq v
    · exact hKernel
    · exact hl
    · exact hQ
    · with_reducible_and_instances exact hOrdered

/-- The restriction of the contracted composite-fiber form uses the original
argument order: the base tuple, intermediate tuple, and vertical tuple. -/
private theorem composite_fiber_form_three_blocks
    {l : ℕ} (ω : Field S ((l + s) + r)) (h : s + r = t)
    (v : Fin l → TangentSpace U y) (η : Field Gqp.manifold t)
    (hη : IsFiberForm Gqp
      (castFieldDegree ((Nat.add_assoc _ _ _).trans (congrArg (l + ·) h)) ω) v η)
    (x : fiber (q ∘ p) y) (lift : Fin l → TangentSpace S x.val)
    (hlift : ∀ i, fiberDifferential (hp := hqp) x (lift i) = v i)
    (mid : Fin s → TangentSpace Gqp.manifold x)
    (vert : Fin r → TangentSpace Gqp.manifold x) :
    evaluate (TangentSpace Gqp.manifold x) t (η x)
      (Fin.append mid vert ∘ Fin.cast h.symm) =
    evaluate (TangentSpace S x.val) ((l + s) + r) (ω x.val)
      (Fin.append (Fin.append lift (fun i => (Gqp.tangent.equiv x (mid i)).val))
        (fun j => (Gqp.tangent.equiv x (vert j)).val)) := by
  rw [hη x lift _ hlift, evaluate_castFieldDegree]
  have he :
      (fun j => (Gqp.tangent.equiv x ((Fin.append mid vert ∘ Fin.cast h.symm) j)).val) =
        (Fin.append (fun i => (Gqp.tangent.equiv x (mid i)).val)
          (fun j => (Gqp.tangent.equiv x (vert j)).val)) ∘ Fin.cast h.symm := by
    simpa only [Function.comp_def] using congrArg (· ∘ Fin.cast h.symm)
      (append_map (fun u : TangentSpace Gqp.manifold x => (Gqp.tangent.equiv x u).val) mid vert)
  rw [he]
  apply congrArg (fun u : Fin ((l + s) + r) → TangentSpace S x.val =>
    evaluate (TangentSpace S x.val) ((l + s) + r) (ω x.val) u)
  rw [Fin.append_cast_right, Fin.append_assoc]
  rfl

private theorem evaluate_cast_pullback
    {m n k k' : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold n b Y) (f : X → Y)
    (A : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (h : k = k') (ω : Field T k) (x : X) (v : Fin k' → TangentSpace S x) :
    evaluate (TangentSpace S x) k' (castFieldDegree h (pullbackField S T f A ω) x) v =
      evaluate (TangentSpace T (f x)) k (ω (f x)) (fun i => A x (v (Fin.cast h i))) :=
  (evaluate_castFieldDegree h (pullbackField S T f A ω) x v).trans
    (evaluate_pullbackField S T f A ω x (v ∘ Fin.cast h))

private theorem contraction_pushforward
    (h : s + r = t) (hr : r' = r) (hDim : t = M) (hTop : s + r' = M)
    (H : IsFiberSubmersion S T p) (hP : RespectsVerticalOrientation P)
    {l : ℕ} (ω : Field S ((l + s) + r)) (hω : IsRegularField Vp.source ⊤ _ ω)
    (v : Fin l → TangentSpace U y) (α : CompactTopForm Gq.manifold)
    (η : CompactTopForm Gqp.manifold) (η' : CompactTopForm R)
    (hα : IsFiberForm Gq (fiberIntegralInDegree op (l := l + s) ω) v α.field)
    (hη : IsFiberForm Gqp
      (castFieldDegree ((Nat.add_assoc _ _ _).trans (congrArg (l + ·) h)) ω) v η.field)
    (hη' : η'.field = castFieldDegree hDim (smoothPullbackValue R Gqp.manifold eInv hf η.field))
    (hreg : IsRegularField P.vertical.source ⊤ M η'.field) :
    α.field = fiberIntegralInDegree P.orientation (l := s) (castFieldDegree hTop.symm η'.field) := by
  let θ := castFieldDegree hTop.symm η'.field
  have hθ : IsRegularField P.vertical.source ⊤ _ θ := regular_castFieldDegree _ _ hreg
  change α.field = fiberIntegralInDegree P.orientation (l := s) θ
  have hθpull : θ = castFieldDegree (hDim.trans hTop.symm)
      (smoothPullbackValue R Gqp.manifold eInv hf η.field) := by
    dsimp only [θ]
    rw [hη', castFieldDegree_trans]
  obtain ⟨Cs, _, _⟩ := Geo06.DifferentialForms.exists_formBundles Gq.manifold
  funext z
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective Cs z s).injective
  ext w
  change evaluate (TangentSpace Gq.manifold z) s (α.field z) w = _
  choose L hL using fun i => fiberDifferential_surjective (V := Vq) z (v i)
  let v' := Fin.append L (fun i => (Gq.tangent.equiv z (w i)).val)
  rw [hα z L w hL]
  change evaluate (TangentSpace T z.val) (l + s) (fiberIntegralInDegree op ω z.val) v' = _
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry P.smooth_pr P.submersion P.vertical z
  obtain ⟨Fp⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H Vp z.val
  let ep : fiber π z ≃ fiber p z.val :=
    pullbackFiberEquiv (f := (Subtype.val : fiber q y → B)) (p := p) z
  have hep : IsSmoothMap G.manifold Fp.manifold ep := pullbackFiberEquiv_smooth P z G Fp
  have hepInv : IsSmoothMap Fp.manifold G.manifold ep.symm :=
    pullbackFiberEquiv_symm_smooth P z G Fp
  obtain ⟨D, hD⟩ := differential_of_diffeomorph G.manifold Fp.manifold ep hep hepInv
  obtain ⟨ap, τ, hap, hτ, htval⟩ :=
    (Geo06.OrientedFiberIntegral.fiber_integral_spec op H ω hω).1 z.val Fp v'
  obtain ⟨a', τ', ha', hτ', hint⟩ :=
    @transport_top_form r' r P.kind a (fiber π z) (fiber p z.val)
      inferInstance inferInstance G.manifold Fp.manifold hr.symm ep hep hepInv D hD ap τ
  have hor : a'.val = fiberRay G P.orientation := by
    funext x
    let W := TangentSpace G.manifold x
    let W' := TangentSpace Fp.manifold (ep x)
    have hmatch : @RaysMatch W W' inferInstance inferInstance inferInstance inferInstance
        r' r hr (D x) (fiberRay G P.orientation x) (ap.val (ep x)) := by
      rw [hap]
      exact pullbackFiber_ray P hP z G Fp D hD hr x
    exact @raysMatch_injective W W' inferInstance inferInstance inferInstance inferInstance
      r' r hr (D x) (a'.val x) (fiberRay G P.orientation x) (ap.val (ep x)) (ha' x) hmatch
  have hform : IsFiberForm G θ w τ'.field := by
    intro x lift vertical hLift
    let u := ep x
    let xE := eInv x.val
    choose K hK using fun i => fiberDifferential_surjective (V := Vp) u (L i)
    let Lp := differentialValue R S F P.smooth_to_source x.val
    have hK' (i : Fin l) : fiberDifferential (hp := hqp) xE (K i) = v i := by
      exact (fiberDifferential_comp hp hq hqp u.val z.val y u.property z.property (K i)).trans
        ((congrArg (fiberDifferential (hp := hq) z) (hK i)).trans (hL i))
    have hM (i : Fin s) : fiberDifferential (hp := hp) u (Lp (lift i)) =
        (Gq.tangent.equiv z (w i)).val := by
      rw [Gq.tangent.equiv_eq, ← hLift i]
      exact fiberDifferential_square P.smooth_pr hp P.smooth_to_source Gq.tangent.inclusion_smooth
        (funext fun z0 => z0.property.symm) x.val z x.property u.property (lift i)
    let ambientLift : Fin (l + s) → TangentSpace S u.val :=
      Fin.append K (fun j : Fin s => Lp (lift j))
    have hLift' : ∀ i, fiberDifferential (hp := hp) u (ambientLift i) = v' i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact (congrArg (fun a₀ : TangentSpace S u.val => fiberDifferential (hp := hp) u a₀)
          (Fin.append_left K (fun j : Fin s => Lp (lift j)) j)).trans
          ((hK j).trans (Fin.append_left L (fun i => (Gq.tangent.equiv z (w i)).val) j).symm)
      · exact (congrArg (fun a₀ : TangentSpace S u.val => fiberDifferential (hp := hp) u a₀)
          (Fin.append_right K (fun j : Fin s => Lp (lift j)) j)).trans
          ((hM j).trans (Fin.append_right L (fun i => (Gq.tangent.equiv z (w i)).val) j).symm)
    let w' : Fin r → TangentSpace G.manifold x := vertical ∘ Fin.cast hr.symm
    have hw' (i : Fin r) :
        (Fp.tangent.equiv u (D x (w' i))).val =
          Lp (G.tangent.equiv x (w' i)).val := by
      have ht := pullbackFiber_tangent P z G Fp D hD x
      exact (congrArg Subtype.val (DFunLike.congr_fun ht (w' i))).trans
        (P.verticalEquiv_apply x.val (G.tangent.equiv x (w' i)))
    let A := differentialValue R Gqp.manifold eInv hf x.val
    let vertR : Fin r' → TangentSpace R x.val := fun i => (G.tangent.equiv x (vertical i)).val
    let midComp : Fin s → TangentSpace Gqp.manifold xE := fun i => A (lift i)
    let vertComp : Fin r → TangentSpace Gqp.manifold xE :=
      fun i => A (G.tangent.equiv x (w' i)).val
    have htuple :
        (fun j => A (Fin.append lift vertR (Fin.cast (hDim.trans hTop.symm) j))) =
          Fin.append midComp vertComp ∘ Fin.cast h.symm := by
      change _ = Fin.append (fun i => A (lift i))
        ((fun i => A (vertR i)) ∘ Fin.cast hr.symm) ∘ Fin.cast h.symm
      rw [Fin.append_cast_right, ← append_map]
      rfl
    let Dlin (u₀ : fiber π z) := (D u₀).toLinearMap
    have hτfield : τ'.field =
        castFieldDegree hr.symm (pullbackField G.manifold Fp.manifold ep Dlin τ.field) :=
      hτ'.trans (congrArg (fun A₀ =>
        castFieldDegree hr.symm (pullbackField G.manifold Fp.manifold ep A₀ τ.field))
        (funext hD).symm)
    let midAmbient : Fin s → TangentSpace S u.val := fun i => Lp (lift i)
    let vertAmbient : Fin r → TangentSpace S u.val :=
      fun i => (Fp.tangent.equiv u (D x (w' i))).val
    have hmid : midAmbient = fun i : Fin s => (Gqp.tangent.equiv xE (midComp i)).val := by
      funext i
      exact (differential_comp_eq hf Gqp.tangent.inclusion_smooth P.smooth_to_source x.val
        (lift i)).trans (Gqp.tangent.equiv_eq xE (midComp i)).symm
    have hvert : vertAmbient = fun i : Fin r => (Gqp.tangent.equiv xE (vertComp i)).val := by
      funext i
      exact (hw' i).trans
        ((differential_comp_eq hf Gqp.tangent.inclusion_smooth P.smooth_to_source x.val
          (G.tangent.equiv x (w' i)).val).trans (Gqp.tangent.equiv_eq xE (vertComp i)).symm)
    calc
      evaluate (TangentSpace G.manifold x) r' (τ'.field x) vertical =
          evaluate (TangentSpace Fp.manifold u) r (τ.field u) (fun i => D x (w' i)) :=
        (congrArg (fun ξ : Field G.manifold r' =>
          evaluate (TangentSpace G.manifold x) r' (ξ x) vertical) hτfield).trans
          (evaluate_cast_pullback G.manifold Fp.manifold ep Dlin hr.symm τ.field x vertical)
      _ = evaluate (TangentSpace S u.val) ((l + s) + r) (ω u.val)
          (Fin.append (Fin.append K midAmbient) vertAmbient) :=
        hτ u ambientLift (fun i => D x (w' i)) hLift'
      _ = evaluate (TangentSpace Gqp.manifold xE) t (η.field xE)
          (Fin.append midComp vertComp ∘ Fin.cast h.symm) :=
        (congrArg (fun args : Fin ((l + s) + r) → TangentSpace S u.val =>
          evaluate (TangentSpace S u.val) ((l + s) + r) (ω u.val) args)
          (congrArg₂ (fun a₀ b₀ => Fin.append (Fin.append K a₀) b₀) hmid hvert)).trans
          (composite_fiber_form_three_blocks (Gqp := Gqp) ω h v η.field hη xE K hK'
            midComp vertComp).symm
      _ = evaluate (TangentSpace R x.val) (s + r') (θ x.val) (Fin.append lift vertR) :=
        (congrArg (fun args : Fin t → TangentSpace Gqp.manifold xE =>
          evaluate (TangentSpace Gqp.manifold xE) t (η.field xE) args) htuple.symm).trans
          (((congrArg (fun ξ : Field R (s + r') =>
            evaluate (TangentSpace R x.val) (s + r') (ξ x.val) (Fin.append lift vertR))
              hθpull).trans
            (evaluate_cast_pullback R Gqp.manifold eInv (differentialValue R Gqp.manifold eInv hf)
              (hDim.trans hTop.symm) η.field x.val (Fin.append lift vertR))).symm)
  have hpull := (Geo06.OrientedFiberIntegral.fiber_integral_spec P.orientation P.submersion θ hθ).1
  exact htval.trans (hint.symm.trans (fiber_integral_eq hpull G w a' τ' hor hform).symm)

end CompositeFiber

/-- The slice comparison uses the supplied pullback geometry and the
intrinsic formula for integration along fibers. -/
theorem composite_fiber_contraction_conditional : composite_fiber_contractionType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp op oq oqp
    H Q R ps qs y Gq Gqp P hP he hf i j hi hj _ h hordered l ω hω v aq α aqp η haq haqp hα hη
  obtain ⟨z, _⟩ := qs y
  obtain ⟨x, _⟩ := ps z
  have hmn := dim_le_of_vertical Vp x
  have hnd := dim_le_of_vertical Vq z
  have hDim : m - d = (n - d) + m - n := by omega
  have hr : ((n - d) + m - n) - (n - d) = m - n := by omega
  have hTop : (n - d) + (((n - d) + m - n) - (n - d)) = (n - d) + m - n := by omega
  obtain ⟨D, hD⟩ := differential_of_diffeomorph P.manifold Gqp.manifold
    (compositeFiberEquiv p q y).symm hf he
  obtain ⟨t, η', ht, hη', hint⟩ := transport_top_form P.manifold Gqp.manifold hDim
    (compositeFiberEquiv p q y).symm hf he D hD aqp η
  letI : CompactSpace (fiber (q ∘ p) y) := isCompact_iff_compactSpace.mp Gqp.compact
  have hc : CompactSpace (fiberProduct (Subtype.val : fiber q y → B) p) :=
    Function.Surjective.compactSpace (continuous_iff_continuousAt.mpr fun x => (he x).1)
      (compositeFiberEquiv p q y).surjective
  have hωqp := regular_castFieldDegree Vqp.source
    ((Nat.add_assoc _ _ _).trans (congrArg (l + ·) h))
    (regular_change_cotangent Vp.source Vqp.source hω)
  obtain ⟨ξ, ⟨hξ, hξreg⟩, _⟩ := Geo06.OrientedFiberIntegral.smooth_fiber_form Gqp _ hωqp v
  have heq := fiber_form_unique Gqp _ v hξ hη
  obtain ⟨A⟩ := Geo06.CotangentBundles.exists_cotangent Gqp.manifold
  have hηreg : IsRegularField A ⊤ _ η.field := heq ▸ hξreg A
  have hη'reg : IsRegularField P.vertical.source ⊤ _ η'.field := by
    rw [hη']
    apply regular_castFieldDegree
    exact Geo06.FormPullback.pullback_regular P.manifold Gqp.manifold P.vertical.source A
      (compositeFiberEquiv p q y).symm hf _ (fun z => SmoothManifolds.differential_spec _ _ _ hf z)
      _ _ η.field hηreg
  refine ⟨hDim, hTop, t, η', D, hD, ht, isCompact_iff_compactSpace.mp Gq.compact, hc,
    hη', hη'reg, hint, ?_, ?_⟩
  · exact baseFirst_of_composite (Gq := Gq) (Gqp := Gqp) P h hr hDim.symm hTop i j hi hj hordered hP aq haq aqp haqp t D hD ht
  · simpa only [castFieldDegree_eq_transport] using
      contraction_pushforward (Gq := Gq) (Gqp := Gqp) P h hr hDim hTop H hP ω hω v α η η' hα hη hη' hη'reg

end Geo06.CompositeFiberContraction

universe v8_closure_8ff32842b79057e0_u0
theorem _root_.«Geo06».«CompositeFiberContraction».«composite_fiber_contraction» : _root_.«Specs».«Geo06».«CompositeFiberContraction».«composite_fiber_contractionType».{v8_closure_8ff32842b79057e0_u0} :=
  @_root_.«Geo06».«CompositeFiberContraction».«composite_fiber_contraction_conditional».{v8_closure_8ff32842b79057e0_u0}
