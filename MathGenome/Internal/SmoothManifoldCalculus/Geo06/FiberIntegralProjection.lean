import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralProjection
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension
import Batteries.Tactic.OpenPrivate

/-! The base-first projection formula for intrinsic fiber integration. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.FiberIntegralProjection

open SmoothManifolds (ModelKind scalarContDiff_const)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.FormPullbackData
  SmoothManifolds.OrientationData SmoothManifolds.GlobalIntegrationData
open SmoothManifolds.BundleData (SmoothVectorBundle)
open SmoothManifolds.CovectorData (cotangentSpace)
open SmoothManifolds.SectionExtensionData (SmoothSection)
open SmoothManifolds.SectionExtension (frame_member_extension section_smul_smoothAt section_finset_sum_smooth)
open Specs.Geo06.FiberIntegralProjection Specs.Geo06.OrientedFiberIntegral
  Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Geo06.OrientedFiberIntegral (fiber_geometry fiber_integral_spec)
open SmoothManifolds.ExteriorDerivativeResults (regularField_add regularField_smul regularField_zero)
open scoped BigOperators

universe u v w

open private fiberDifferential_surjective fiberDifferential_eq_iff fiber_form_unique
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

private theorem evaluate_injective (C : CotangentBundle S) {k : ℕ} (x : E) :
    Function.Injective (evaluate (TangentSpace S x) k) :=
  (Geo06.DifferentialForms.fiber_evaluation_bijective C x k).injective

set_option maxHeartbeats 500000 in
private theorem fiber_integral_add (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (ω θ : Field S (l + r))
    (hω : IsRegularField V.source ⊤ (l + r) ω) (hθ : IsRegularField V.source ⊤ (l + r) θ) :
    fiberIntegralInDegree o (ω + θ) = fiberIntegralInDegree o ω + fiberIntegralInDegree o θ := by
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, η, hq, hη, heη⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', ξ, hq', hξ, heξ⟩ := (fiber_integral_spec o H θ hθ).1 y G v
  obtain ⟨q'', ζ, hq'', hζ, heζ⟩ :=
    (fiber_integral_spec o H (ω + θ) (regularField_add V.source _ _ hω hθ)).1 y G v
  have heq' : q' = q := Subtype.ext (hq'.trans hq.symm)
  have heq'' : q'' = q := Subtype.ext (hq''.trans hq.symm)
  have hsum : ζ.field = η.field + ξ.field := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply evaluate_injective C x
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    have hηx := hη x lift w hlift
    have hξx := hξ x lift w hlift
    rw [hζ x lift w hlift]
    simp only [Pi.add_apply, map_add, add_apply, hηx, hξx]
  simpa only [Pi.add_apply, map_add, add_apply,
    heη, heξ, heζ, heq', heq''] using
    (Geo06.OrientedIntegration.integral_spec q).1 η ξ ζ hsum

private theorem fiber_integral_smul (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (t : ℝ) (ω : Field S (l + r)) (hω : IsRegularField V.source ⊤ (l + r) ω) :
    fiberIntegralInDegree o (t • ω) = t • fiberIntegralInDegree o ω := by
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, η, hq, hη, heη⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', ξ, hq', hξ, heξ⟩ :=
    (fiber_integral_spec o H (t • ω) (regularField_smul V.source _ _ t hω)).1 y G v
  have heq : q' = q := Subtype.ext (hq'.trans hq.symm)
  have hscale : ξ.field = t • η.field := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply evaluate_injective C x
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    rw [hξ x lift w hlift]
    simp only [Pi.smul_apply, map_smul, smul_apply, hη x lift w hlift]
  simpa only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul,
    heη, heξ, heq] using
    (Geo06.OrientedIntegration.integral_spec q).2.1 t η ξ hscale

end

private theorem regular_cast_field
    {d : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d c M} (C : CotangentBundle R) {k l : ℕ}
    (h : k = l) (α : Field R k) (hα : IsRegularField C ⊤ k α) :
    IsRegularField C ⊤ l (h ▸ α) := by
  subst l
  exact hα

private theorem cast_field_apply
    {d : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d c M} {k l : ℕ} (h : k = l) (α : Field R k) (x : M) :
    (h ▸ α : Field R l) x =
      cast (congrArg (fun j => ↥(Fiber (TangentSpace R x) j)) h) (α x) := by
  subst l
  rfl

/-- The value at a base point only uses the input field on its exact fiber. -/
private theorem fiber_integral_eq_at_of_eq_on_fiber
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (ω η : Field S (l + (m - n)))
    (hω : IsRegularField V.source ⊤ (l + (m - n)) ω)
    (hη : IsRegularField V.source ⊤ (l + (m - n)) η)
    (y : B) (he : ∀ x : fiber p y, ω x.val = η x.val) :
    fiberIntegralInDegree o ω y = fiberIntegralInDegree o η y := by
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, α, hq, hα, hvalα⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', β, hq', hβ, hvalβ⟩ := (fiber_integral_spec o H η hη).1 y G v
  have hqq' : q = q' := Subtype.ext (hq.trans hq'.symm)
  have hβ' : IsFiberForm G ω v β.field := by
    intro x lift w hlift
    rw [he x]
    exact hβ x lift w hlift
  have hαβ : α.field = β.field := fiber_form_unique G ω v hα hβ'
  have heq : α = β := by
    cases α
    cases β
    cases hαβ
    rfl
  rw [hvalα, hvalβ, hqq', heq]

private theorem regular_pullback_left_wedge
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} (C : CotangentBundle S) (D : CotangentBundle T)
    {j k : ℕ} (β : Field T j) (ω : Field S k)
    (hβ : IsRegularField D ⊤ j β) (hω : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ (j + k) (fieldWedge (smoothPullbackValue S T p hp β) ω) := by
  have hpβ := Geo06.FormPullback.pullback_regular S T C D p hp
    (differentialValue S T p hp) (Geo06.TangentDifferential.differential_spec S T p hp)
    j ⊤ β hβ
  exact Geo06.DifferentialForms.wedge_regular C ⊤ j k (smoothPullbackValue S T p hp β) ω hpβ hω

set_option maxHeartbeats 700000 in
/-- A pulled-back factor in a wedge depends at each base point only on the
value of that factor at the point. -/
private theorem fiber_integral_pullback_wedge_congr_at
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {j k l : ℕ} (h : j + k = l + (m - n))
    (β γ : Field T j) (ω : Field S k)
    (hβ : IsRegularField V.target ⊤ j β) (hγ : IsRegularField V.target ⊤ j γ)
    (hω : IsRegularField V.source ⊤ k ω) (y : B) (hy : β y = γ y) :
    fiberIntegralInDegree o (h ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) y =
      fiberIntegralInDegree o (h ▸ fieldWedge (smoothPullbackValue S T p hp γ) ω) y := by
  have hβ' := regular_cast_field V.source h _ (regular_pullback_left_wedge (hp := hp) V.source V.target β ω hβ hω)
  have hγ' := regular_cast_field V.source h _ (regular_pullback_left_wedge (hp := hp) V.source V.target γ ω hγ hω)
  apply fiber_integral_eq_at_of_eq_on_fiber o H _ _ hβ' hγ'
  intro x
  have he (z : B) (hz : z = y) : β z = γ z := by
    subst z
    exact hy
  rw [cast_field_apply h, cast_field_apply h]
  simp only [fieldWedge, smoothPullbackValue, pullbackField, he (p x.val) x.property]

private theorem wedge_degree_zero_left
    {X : Type u} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (a : Fiber X 0) (b : Fiber X k) :
    cast (congrArg (fun d => ↥(Fiber X d)) (Nat.zero_add k)) (wedge a b) =
      (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X) a) • b := by
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X)
  have ha : e.symm (e a) = a := e.symm_apply_apply a
  have hcast {i j : ℕ} (h : i = j) (z : Fiber X i) :
      (cast (congrArg (fun d => ↥(Fiber X d)) h) z : Fiber X j).val = z.val := by
    subst j
    rfl
  apply Subtype.ext
  rw [hcast (Nat.zero_add k)]
  change a.val * b.val = (e a) • b.val
  conv_lhs => rw [← ha]
  simp only [e, exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
  change (_ • ExteriorAlgebra.ιMulti ℝ 0 _) * b.val = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]

private theorem pullback_degree_zero
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (D : X →ₗ[ℝ] Y) (a : Fiber Y 0) :
    exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X) (fiberPullback 0 D a) =
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ Y) a :=
  LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality D.dualMap) a

set_option maxHeartbeats 750000 in
/-- The projection formula for multiplication by a smooth scalar field. -/
private theorem fiber_integral_scalar_projection
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (β : Field T 0) (ω : Field S (l + (m - n)))
    (hβ : IsRegularField V.target ⊤ 0 β)
    (hω : IsRegularField V.source ⊤ (l + (m - n)) ω) :
    fiberIntegralInDegree o
        (fun x => (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace T (p x)))
          (β (p x))) • ω x) =
      fun y => (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace T y)) (β y)) •
        fiberIntegralInDegree o ω y := by
  let r := m - n
  let t (y : B) := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace T y)) (β y)
  let θ : Field S (l + r) := fun x => t (p x) • ω x
  let pβ := smoothPullbackValue S T p hp β
  have hpβ : IsRegularField V.source ⊤ 0 pβ :=
    Geo06.FormPullback.pullback_regular S T V.source V.target p hp
      (differentialValue S T p hp) (Geo06.TangentDifferential.differential_spec S T p hp)
      0 ⊤ β hβ
  have hθeq : (Nat.zero_add (l + r) ▸ fieldWedge pβ ω : Field S (l + r)) = θ := by
    funext x
    rw [cast_field_apply]
    have hw := @wedge_degree_zero_left (TangentSpace S x) _ _ (l + r) (pβ x) (ω x)
    have he := @pullback_degree_zero (TangentSpace S x) (TangentSpace T (p x))
      _ _ _ _ (differentialValue S T p hp x) (β (p x))
    simpa only [θ, t, fieldWedge] using hw.trans (congrArg (fun s : ℝ => s • ω x) he)
  have hθ : IsRegularField V.source ⊤ (l + r) θ := by
    rw [← hθeq]
    exact regular_cast_field V.source (Nat.zero_add (l + r)) _
      (Geo06.DifferentialForms.wedge_regular V.source ⊤ 0 (l + r) pβ ω hpβ hω)
  change fiberIntegralInDegree o θ = (fun y => t y • fiberIntegralInDegree o ω y)
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, η, hq, hη, heη⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', ξ, hq', hξ, heξ⟩ := (fiber_integral_spec o H θ hθ).1 y G v
  have heq : q' = q := Subtype.ext (hq'.trans hq.symm)
  have hscale : ξ.field = t y • η.field := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply evaluate_injective C x
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    rw [hξ x lift w hlift]
    have ht : t (p x.val) = t y := congrArg t x.property
    change evaluate (TangentSpace S x.val) (l + r) (t (p x.val) • ω x.val) _ = _
    simp only [ht, Pi.smul_apply, map_smul, smul_apply, hη x lift w hlift]
    rfl
  simpa only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul, heη, heξ, heq] using
    (Geo06.OrientedIntegration.integral_spec q).2.1 (t y) η ξ hscale

private theorem evaluate_one_wedge
    {X : Type u} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (α : Module.Dual ℝ X) (η : Fiber X k) (v : Fin (k + 1) → X) :
    evaluate X (k + 1)
      (Nat.add_comm 1 k ▸ wedge ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α) η) v =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * α (v i)) *
        evaluate X k η (i.removeNth v) := by
  classical
  let L₀ {d : ℕ} (hd : d = k + 1) : Fiber X d →ₗ[ℝ] ℝ := {
    toFun := fun x => evaluate X (k + 1) (hd ▸ x) v
    map_add' := by subst d; intros; simp
    map_smul' := by subst d; intros; simp }
  let L := L₀ (Nat.add_comm 1 k)
  let ev (i : Fin (k + 1)) : Fiber X k →ₗ[ℝ] ℝ := {
    toFun := fun x => evaluate X k x (i.removeNth v)
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  let A := L.comp (wedge ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α))
  let B : Fiber X k →ₗ[ℝ] ℝ :=
    ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * α (v i)) •
      ev i
  have he : A = B := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span ℝ k _)).2
    rintro ⟨_, ⟨w, rfl⟩⟩
    have hw : ((Nat.add_comm 1 k) ▸
      wedge ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α)
        (exteriorPower.ιMulti ℝ k w) : Fiber X (k+1)) =
        exteriorPower.ιMulti ℝ (k+1) (Fin.cons α w) := by
      have hcast {i j : ℕ} (h : i = j) (z : Fiber X i) :
          (h ▸ z : Fiber X j).val = z.val := by subst j; rfl
      apply Subtype.ext
      rw [hcast]
      change ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α).val *
        (exteriorPower.ιMulti ℝ k w).val = _
      have hα : (exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α =
          exteriorPower.ιMulti ℝ 1 (fun _ => α) := by
        apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).injective
        simp [exteriorPower.oneEquiv_ιMulti]
      rw [hα]
      change ExteriorAlgebra.ιMulti ℝ 1 (fun _ => α) * ExteriorAlgebra.ιMulti ℝ k w =
        ExteriorAlgebra.ιMulti ℝ (k+1) (Fin.cons α w)
      simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
    simp only [A, L, L₀, B, ev, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hw,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [SmoothManifolds.FormPullbackResults.evaluate_eq_pairing,
      exteriorPower.pairingDual_ιMulti_ιMulti]
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    conv_rhs => rw [← Matrix.det_transpose]
    rfl
  simpa only [A, L, L₀, B, ev, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun he η

private theorem removeNth_append_cast
    {X : Type u} {l r : ℕ} (a : Fin (l + 1) → X) (b : Fin r → X) (i : Fin (l + 1)) :
    (Fin.cast ((by omega) : (l + 1) + r = (l + r) + 1) (Fin.castAdd r i)).removeNth
      (fun j => Fin.append a b (Fin.cast ((by omega) : (l + r) + 1 = (l + 1) + r) j)) =
      Fin.append (i.removeNth a) b := by
  funext j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · simp only [Fin.append_left, Fin.removeNth]
    suffices hidx : Fin.cast ((by omega) : (l + r) + 1 = (l + 1) + r)
        ((Fin.cast ((by omega) : (l + 1) + r = (l + r) + 1) (Fin.castAdd r i)).succAbove
          (Fin.castAdd r x)) = Fin.castAdd r (i.succAbove x) by
      rw [hidx, Fin.append_left]
    by_cases h : x.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt]
      · apply Fin.ext
        rfl
      · exact h
    · have h' : i ≤ x.castSucc := le_of_not_gt h
      rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.succAbove_of_le_castSucc]
      · apply Fin.ext
        rfl
      · exact h'
  · simp only [Fin.append_right, Fin.removeNth]
    have he : Fin.cast ((by omega) : (l + r) + 1 = (l + 1) + r)
        ((Fin.cast ((by omega) : (l + 1) + r = (l + r) + 1) (Fin.castAdd r i)).succAbove
          (Fin.natAdd l x)) = Fin.natAdd (l + 1) x := by
      rw [Fin.succAbove_of_le_castSucc]
      · apply Fin.ext
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
        omega
      · change i.val ≤ l + x.val
        have hi := i.isLt
        omega
    rw [he, Fin.append_right]

private theorem evaluate_cast_fiber
    {X : Type u} [AddCommGroup X] [Module ℝ X] {d e : ℕ} (h : d = e)
    (η : Fiber X d) (v : Fin e → X) :
    evaluate X e (cast (congrArg (fun s => ↥(Fiber X s)) h) η) v =
      evaluate X d η (fun i => v (Fin.cast h i)) := by
  subst e
  rfl

private theorem evaluate_one_wedge_append
    {X : Type u} [AddCommGroup X] [Module ℝ X] {l r : ℕ}
    (α : Module.Dual ℝ X) (η : Fiber X (l + r))
    (a : Fin (l + 1) → X) (b : Fin r → X) (hb : ∀ i, α (b i) = 0) :
    evaluate X ((l + 1) + r)
      (cast (congrArg (fun d => ↥(Fiber X d)) (show 1 + (l + r) = (l + 1) + r by omega))
        (wedge ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α) η)) (Fin.append a b) =
      ∑ i : Fin (l + 1), ((-1 : ℝ) ^ i.val * α (a i)) *
        evaluate X (l + r) η (Fin.append (i.removeNth a) b) := by
  let h : (l + r) + 1 = (l + 1) + r := by omega
  let φ := wedge ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ X)).symm α) η
  let w := Fin.append a b
  have hcast {d e c : ℕ} (h₁ : d = e) (h₂ : e = c) (x : Fiber X d) :
      cast (congrArg (fun i => ↥(Fiber X i)) (h₁.trans h₂)) x =
        cast (congrArg (fun i => ↥(Fiber X i)) h₂) (h₁ ▸ x) := by subst e; subst c; rfl
  change evaluate X ((l + 1) + r) (cast (congrArg (fun i => ↥(Fiber X i))
    ((Nat.add_comm 1 (l + r)).trans h)) φ) w = _
  rw [hcast (Nat.add_comm 1 (l+r)) h, evaluate_cast_fiber h, evaluate_one_wedge]
  rw [← (finCongr h.symm).sum_comp, Fin.sum_univ_add]
  have hright : (∑ i : Fin r,
      ((-1 : ℝ) ^ (finCongr h.symm (Fin.natAdd (l + 1) i)).val *
        α (w (Fin.cast h (finCongr h.symm (Fin.natAdd (l + 1) i))))) *
          evaluate X (l + r) η
            ((finCongr h.symm (Fin.natAdd (l + 1) i)).removeNth (fun j => w (Fin.cast h j)))) =
        0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [w, hb]
  rw [hright, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  change ((-1 : ℝ) ^ i.val *
      α (w (Fin.cast h (Fin.cast h.symm (Fin.castAdd r i))))) *
      evaluate X (l+r) η
        ((Fin.cast h.symm (Fin.castAdd r i)).removeNth (fun j => w (Fin.cast h j))) = _
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, w, Fin.append_left]
  rw [removeNth_append_cast a b i]

private theorem integral_weighted_sum
    {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d a M} (o : Orientation R) {ι : Type v}
    (s : Finset ι) (α : ι → CompactTopForm R) (t : ι → ℝ) (ζ : CompactTopForm R)
    (hζ : ζ.field = ∑ i ∈ s, t i • (α i).field) :
    integralValue o ζ = ∑ i ∈ s, t i * integralValue o (α i) := by
  classical
  have halg := SmoothManifolds.GlobalIntegrationResults.algebra R
  have hex (w : Finset ι) : ∃ τ : CompactTopForm R, τ.field = ∑ j ∈ w, t j • (α j).field := by
    induction w using Finset.induction_on with
    | empty =>
      obtain ⟨τ, hτ⟩ := (halg ζ ζ).2 (fun _ => (0 : ℝ)) continuous_const
      refine ⟨τ, ?_⟩
      rw [hτ, Finset.sum_empty]
      funext x
      simp
    | insert j v hj ih =>
      obtain ⟨τ, hτ⟩ := ih
      obtain ⟨ξ, hξ⟩ := (halg (α j) (α j)).2 (fun _ => t j) continuous_const
      obtain ⟨υ, hυ⟩ := (halg ξ τ).1
      have hξ' : ξ.field = t j • (α j).field := hξ
      exact ⟨υ, by rw [hυ, hξ', hτ, Finset.sum_insert hj]⟩
  induction s using Finset.induction_on generalizing ζ with
  | empty =>
    simp only [Finset.sum_empty] at hζ ⊢
    have h : ζ.field = (0 : ℝ) • ζ.field := by simp [hζ]
    rw [(Geo06.OrientedIntegration.integral_spec o).2.1 0 ζ ζ h, zero_mul]
  | insert i s hi ih =>
    obtain ⟨χ, hχ⟩ := (halg (α i) (α i)).2 (fun _ => t i) continuous_const
    have hχ' : χ.field = t i • (α i).field := hχ
    obtain ⟨τ, hτ⟩ := hex s
    have hsum : ζ.field = χ.field + τ.field := by
      rw [hζ, Finset.sum_insert hi, hχ', hτ]
    rw [(Geo06.OrientedIntegration.integral_spec o).1 χ τ ζ hsum,
      (Geo06.OrientedIntegration.integral_spec o).2.1 (t i) (α i) χ hχ',
      ih τ hτ, Finset.sum_insert hi]

private theorem one_pullback_evaluation
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} (hp : IsSmoothMap S T p) (β : Field T 1)
    (x : E) (y : B) (he : p x = y) (v : TangentSpace S x) :
    (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace S x))
      (smoothPullbackValue S T p hp β x)) v =
      (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y)) (β y))
        (Eq.rec (motive := fun z _ => TangentSpace S x →ₗ[ℝ] TangentSpace T z)
          (differentialValue S T p hp x) he v) := by
  subst y
  have h := Geo06.FormPullback.pullback_one S T p (differentialValue S T p hp) β x
  exact LinearMap.congr_fun h v

set_option maxHeartbeats 3000000 in
/-- The projection formula for a smooth one-form on the base. -/
private theorem fiber_integral_one_projection
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (β : Field T 1) (ω : Field S (l + (m - n)))
    (hβ : IsRegularField V.target ⊤ 1 β)
    (hω : IsRegularField V.source ⊤ (l + (m - n)) ω) :
    fiberIntegralInDegree o
        ((show 1 + (l + (m - n)) = (l + 1) + (m - n) by omega) ▸
          fieldWedge (smoothPullbackValue S T p hp β) ω) =
      (Nat.add_comm 1 l) ▸ fieldWedge β (fiberIntegralInDegree o ω) := by
  classical
  let r := m - n
  let h : 1 + (l + r) = (l + 1) + r := by omega
  let pβ := smoothPullbackValue S T p hp β
  let θ : Field S ((l + 1) + r) := h ▸ fieldWedge pβ ω
  have hpβ : IsRegularField V.source ⊤ 1 pβ :=
    Geo06.FormPullback.pullback_regular S T V.source V.target p hp
      (differentialValue S T p hp) (Geo06.TangentDifferential.differential_spec S T p hp)
      1 ⊤ β hβ
  have hθ : IsRegularField V.source ⊤ ((l + 1) + r) θ :=
    regular_cast_field V.source h _ (Geo06.DifferentialForms.wedge_regular
      V.source ⊤ 1 (l + r) pβ ω hpβ hω)
  change fiberIntegralInDegree o θ = (Nat.add_comm 1 l) ▸ fieldWedge β (fiberIntegralInDegree o ω)
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  let α : Module.Dual ℝ (TangentSpace T y) :=
    exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y)) (β y)
  let t (i : Fin (l + 1)) := (-1 : ℝ) ^ i.val * α (v i)
  obtain ⟨q, ζ, hq, hζ, heζ⟩ := (fiber_integral_spec o H θ hθ).1 y G v
  choose qi ηi hqi hηi hei using fun i : Fin (l + 1) =>
    (fiber_integral_spec o H ω hω).1 y G (i.removeNth v)
  have hsum_form : IsFiberForm G θ v (∑ i, t i • (ηi i).field) := by
    intro x lift w hlift
    symm
    change evaluate (TangentSpace S x.val) ((l + 1) + r)
      ((h ▸ fieldWedge pβ ω : Field S ((l + 1) + r)) x.val) _ = _
    rw [cast_field_apply h]
    let α' : Module.Dual ℝ (TangentSpace S x.val) :=
      exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace S x.val)) (pβ x.val)
    have ha (u : TangentSpace S x.val) :
        α' u = α (fiberDifferential (hp := hp) x u) :=
      one_pullback_evaluation hp β x.val y x.property u
    let W : Fin r → TangentSpace S x.val := fun i => (G.tangent.equiv x (w i)).val
    have hW : ∀ i, α' (W i) = 0 := by
      intro i
      have hK : differentialValue S T p hp x.val (W i) = 0 :=
        LinearMap.mem_ker.mp (G.tangent.equiv x (w i)).property
      have hzero := (fiberDifferential_eq_iff (hp := hp) x (W i) 0).mpr (by simpa using hK)
      rw [ha, hzero, map_zero, map_zero]
    have h1 := @evaluate_one_wedge_append (TangentSpace S x.val) _ _ l r α' (ω x.val) lift W hW
    have hα' : (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace S x.val))).symm α' =
        pβ x.val := LinearEquiv.symm_apply_apply _ _
    rw [hα'] at h1
    simp only [fieldWedge]
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha, hlift]
    have hv : ∀ j, fiberDifferential (hp := hp) x (i.removeNth lift j) = i.removeNth v j :=
      fun j => hlift (i.succAbove j)
    rw [hηi i x (i.removeNth lift) w hv]
  have hsum := fiber_form_unique G θ v hζ hsum_form
  have hsumI := integral_weighted_sum q Finset.univ ηi t ζ hsum
  have hqi_eq (i) : qi i = q := Subtype.ext ((hqi i).trans hq.symm)
  rw [heζ, hsumI]
  have hvβ : (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y))).symm α =
      β y := LinearEquiv.symm_apply_apply _ _
  have heval := @evaluate_one_wedge (TangentSpace T y) _ _ l α (fiberIntegralInDegree o ω y) v
  rw [hvβ] at heval
  rw [cast_field_apply]
  have hcast {d e : ℕ} (h : d = e) (u : Fiber (TangentSpace T y) d) :
      cast (congrArg (fun k => ↥(Fiber (TangentSpace T y) k)) h) u =
        (h ▸ u : Fiber (TangentSpace T y) e) := by
    subst e
    rfl
  have hbaseCast := @hcast (1 + l) (l + 1) (Nat.add_comm 1 l)
    (@wedge (TangentSpace T y) _ _ 1 l (β y) (fiberIntegralInDegree o ω y))
  have heval' :=
    (congrArg (fun η : Fiber (TangentSpace T y) (l + 1) =>
      evaluate (TangentSpace T y) (l + 1) η v) hbaseCast).trans heval
  refine Eq.trans ?_ heval'.symm
  apply Finset.sum_congr rfl
  intro i _
  rw [hei, hqi_eq]

set_option maxHeartbeats 600000 in
private theorem exists_smooth_section_at
    {d k : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d c M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    (D : SmoothVectorBundle R k ι E) (x : M) (a : E x) :
    ∃ s : (p : M) → E p, SmoothSection D s ∧ s x = a := by
  classical
  obtain ⟨U, hU, hx, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame D x
  let xU : U := ⟨x, hx⟩
  have hsection (i : Fin k) :
      ∃ s : (p : M) → E p, SmoothSection D s ∧ s x = b.basis xU i := by
    obtain ⟨s, hs, _, W, _, hxW, _, hW⟩ := frame_member_extension D U hU b xU i
    exact ⟨s, hs, (hW xU hxW).trans (b.basis_eq xU i).symm⟩
  choose s hs hval using hsection
  let t := (b.basis xU).equivFun a
  let γ (i : Fin k) (p : M) : E p := t i • s i p
  have hγ (i : Fin k) : SmoothSection D (γ i) := fun p =>
    section_smul_smoothAt D (scalarContDiff_const ⊤ _ (t i) p) (hs i p)
  refine ⟨fun p => ∑ i, γ i p, section_finset_sum_smooth D Finset.univ γ (fun i _ => hγ i), ?_⟩
  simp only [γ, hval]
  exact (b.basis xU).sum_equivFun a

set_option linter.style.haveILetI false in
private theorem exists_regular_field_at {d : ℕ} {c : ModelKind} {M : Type u}
    [TopologicalSpace M] {R : SmoothManifold d c M} (C : CotangentBundle R)
    {k : ℕ} (x : M) (a : Fiber (TangentSpace R x) k) :
    ∃ α : Field R k, IsRegularField C ⊤ k α ∧ α x = a := by
  obtain ⟨D, _⟩ := Geo06.DifferentialForms.exists_formBundle C k
  letI := (cotangentSpace C).topology
  letI := D.space.topology
  obtain ⟨α, hα, he⟩ := exists_smooth_section_at D.space.bundle x a
  exact ⟨α, (Geo06.DifferentialForms.smooth_iff_regular C k D α).mp hα, he⟩

section Grading

variable {d : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
  {R : SmoothManifold d c M}

private def regrade {j k : ℕ} (h : j = k) (α : Field R j) : Field R k := h ▸ α

private theorem regrade_injective {i j : ℕ} (h : i = j) :
    Function.Injective (regrade (R := R) h) := by
  subst j
  exact fun _ _ he => he

private theorem regrade_apply_eq {i j : ℕ} (h : i = j) (x : M) {α β : Field R i}
    (he : regrade h α x = regrade h β x) : α x = β x := by
  subst j
  exact he

private theorem regrade_regrade {j k l : ℕ} (h : j = k) (g : k = l) (α : Field R j) :
    regrade g (regrade h α) = regrade (h.trans g) α := by subst k; subst l; rfl

private theorem regrade_add {j k : ℕ} (h : j = k) (α β : Field R j) :
    regrade h (α + β) = regrade h α + regrade h β := by subst k; rfl

private theorem regrade_smul {j k : ℕ} (h : j = k) (t : ℝ) (α : Field R j) :
    regrade h (t • α) = t • regrade h α := by subst k; rfl

private theorem regrade_wedge_right {i j k : ℕ} (h : j = k) (α : Field R i)
    (β : Field R j) :
    fieldWedge α (regrade h β) = regrade (congrArg (i + ·) h) (fieldWedge α β) := by
  subst k
  rfl

private theorem regrade_value {j k : ℕ} (h : j = k) (α : Field R j) (x : M) :
    ((regrade h α x : Fiber (TangentSpace R x) k) :
        ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace R x))) = (α x).val := by
  subst k
  rfl

private theorem fieldWedge_assoc {i j k : ℕ} (α : Field R i) (β : Field R j) (γ : Field R k) :
    regrade (Nat.add_assoc i j k) (fieldWedge (fieldWedge α β) γ) =
      fieldWedge α (fieldWedge β γ) := by
  funext x
  apply Subtype.ext
  rw [regrade_value]
  exact mul_assoc (α x).val (β x).val (γ x).val

end Grading

section Projection

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

local notation "r" => (m - n)

private theorem regrade_integral (o : VerticalOrientation V) {j k : ℕ}
    (h : j = k) (ω : Field S (j + r)) :
    regrade h (fiberIntegralInDegree o ω) =
      fiberIntegralInDegree o (regrade (congrArg (· + r) h) ω) := by
  subst k
  rfl

/-- A pulled-back left wedge, indexed by the degree that remains after integration. -/
private def pullbackWedge {j l : ℕ} (β : Field T j) (ω : Field S (l + r)) :
    Field S ((j + l) + r) :=
  regrade (Nat.add_assoc j l r).symm (fieldWedge (smoothPullbackValue S T p hp β) ω)

private theorem pullbackWedge_regular {j l : ℕ} (β : Field T j) (ω : Field S (l + r))
    (hβ : IsRegularField V.target ⊤ j β) (hω : IsRegularField V.source ⊤ (l + r) ω) :
    IsRegularField V.source ⊤ ((j + l) + r) (pullbackWedge (hp := hp) β ω) :=
  regular_cast_field V.source _ _
    (regular_pullback_left_wedge V.source V.target β ω hβ hω)

private theorem pullbackWedge_add {j l : ℕ} (β γ : Field T j) (ω : Field S (l + r)) :
    pullbackWedge (hp := hp) (β + γ) ω =
      pullbackWedge (hp := hp) β ω + pullbackWedge (hp := hp) γ ω := by
  unfold pullbackWedge
  rw [← regrade_add]
  congr 1
  funext x
  simp [fieldWedge, smoothPullbackValue, pullbackField]

private theorem pullbackWedge_smul {j l : ℕ} (t : ℝ) (β : Field T j) (ω : Field S (l + r)) :
    pullbackWedge (hp := hp) (t • β) ω = t • pullbackWedge (hp := hp) β ω := by
  unfold pullbackWedge
  rw [← regrade_smul]
  congr 1
  funext x
  simp [fieldWedge, smoothPullbackValue, pullbackField]

private theorem pullbackWedge_assoc {i j l : ℕ}
    (α : Field T i) (β : Field T j) (ω : Field S (l + r)) :
    regrade (congrArg (· + r) (Nat.add_assoc i j l))
        (pullbackWedge (hp := hp) (fieldWedge α β) ω) =
      pullbackWedge (hp := hp) α (pullbackWedge (hp := hp) β ω) := by
  have hpw : smoothPullbackValue S T p hp (fieldWedge α β) =
      fieldWedge (smoothPullbackValue S T p hp α) (smoothPullbackValue S T p hp β) :=
    Geo06.FormPullback.pullback_wedge S T p (differentialValue S T p hp) i j α β
  unfold pullbackWedge
  rw [hpw, regrade_wedge_right, regrade_regrade, regrade_regrade, ← fieldWedge_assoc,
    regrade_regrade]

set_option maxHeartbeats 800000 in
private theorem projection_scalar (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (β : Field T 0) (ω : Field S (l + r))
    (hβ : IsRegularField V.target ⊤ 0 β) (hω : IsRegularField V.source ⊤ (l + r) ω) :
    fiberIntegralInDegree o (pullbackWedge (hp := hp) β ω) =
      fieldWedge β (fiberIntegralInDegree o ω) := by
  let t (y : B) := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace T y)) (β y)
  have hsrc : regrade (congrArg (· + r) (Nat.zero_add l))
      (pullbackWedge (hp := hp) β ω) = fun x => t (p x) • ω x := by
    unfold pullbackWedge
    rw [regrade_regrade]
    funext x
    change ((Nat.zero_add (l + r) ▸
      fieldWedge (smoothPullbackValue S T p hp β) ω : Field S (l + r)) x) = _
    rw [cast_field_apply]
    have hw := @wedge_degree_zero_left (TangentSpace S x) _ _ (l + r)
      (smoothPullbackValue S T p hp β x) (ω x)
    have he := @pullback_degree_zero (TangentSpace S x) (TangentSpace T (p x))
      _ _ _ _ (differentialValue S T p hp x) (β (p x))
    simpa only [fieldWedge, t] using hw.trans (congrArg (fun s : ℝ => s • ω x) he)
  have htgt : regrade (Nat.zero_add l) (fieldWedge β (fiberIntegralInDegree o ω)) =
      fun y => t y • fiberIntegralInDegree o ω y := by
    funext y
    change ((Nat.zero_add l ▸ fieldWedge β (fiberIntegralInDegree o ω) : Field T l) y) = _
    rw [cast_field_apply]
    exact @wedge_degree_zero_left (TangentSpace T y) _ _ l (β y) (fiberIntegralInDegree o ω y)
  apply regrade_injective (Nat.zero_add l)
  rw [regrade_integral, hsrc, htgt]
  exact fiber_integral_scalar_projection o H β ω hβ hω

private theorem projection_one (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (β : Field T 1) (ω : Field S (l + r))
    (hβ : IsRegularField V.target ⊤ 1 β) (hω : IsRegularField V.source ⊤ (l + r) ω) :
    fiberIntegralInDegree o (pullbackWedge (hp := hp) β ω) =
      fieldWedge β (fiberIntegralInDegree o ω) := by
  have h := congrArg (regrade (Nat.add_comm l 1)) (fiber_integral_one_projection o H β ω hβ hω)
  change regrade _ (fiberIntegralInDegree o (regrade _ (fieldWedge (smoothPullbackValue S T p hp β) ω))) =
    regrade _ (regrade _ (fieldWedge β (fiberIntegralInDegree o ω))) at h
  rw [regrade_integral, regrade_regrade, regrade_regrade] at h
  exact h

private def ProjectionAt (o : VerticalOrientation V) (y : B) {j l : ℕ}
    (β : Field T j) (ω : Field S (l + r)) : Prop :=
  fiberIntegralInDegree o (pullbackWedge (hp := hp) β ω) y =
    fieldWedge β (fiberIntegralInDegree o ω) y

private theorem projectionAt_regrade (o : VerticalOrientation V) (y : B) {i j l : ℕ}
    (h : i = j) (β : Field T i) (ω : Field S (l + r))
    (hβ : ProjectionAt o y β ω) : ProjectionAt o y (regrade h β) ω := by
  subst j
  exact hβ

set_option maxHeartbeats 800000 in
private theorem projectionAt_wedge (o : VerticalOrientation V)
    (H : IsFiberSubmersion S T p) (y : B) {j l : ℕ}
    (α : Field T 1) (β : Field T j) (ω : Field S (l + r))
    (hα : IsRegularField V.target ⊤ 1 α) (hβ : IsRegularField V.target ⊤ j β)
    (hω : IsRegularField V.source ⊤ (l + r) ω)
    (hpβ : ProjectionAt o y β ω) :
    ProjectionAt o y (fieldWedge α β) ω := by
  let h := Nat.add_assoc 1 j l
  have he := congrFun (projection_one o H α (pullbackWedge (hp := hp) β ω) hα
      (pullbackWedge_regular β ω hβ hω)) y
  have he' :
      fieldWedge α (fiberIntegralInDegree o (pullbackWedge (hp := hp) β ω)) y =
        fieldWedge α (fieldWedge β (fiberIntegralInDegree o ω)) y :=
    congrArg (fun z => wedge (V := TangentSpace T y) (k := 1) (l := j + l) (α y) z) hpβ
  rw [he'] at he
  rw [← pullbackWedge_assoc, ← regrade_integral o h,
    ← fieldWedge_assoc α β (fiberIntegralInDegree o ω)] at he
  exact regrade_apply_eq h y he

private def projectingValues (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    (y : B) (j : ℕ) {l : ℕ} (ω : Field S (l + r))
    (hω : IsRegularField V.source ⊤ (l + r) ω) :
    Submodule ℝ (Fiber (TangentSpace T y) j) where
  carrier := {ξ | ∃ β : Field T j, IsRegularField V.target ⊤ j β ∧
    β y = ξ ∧ ProjectionAt o y β ω}
  zero_mem' := by
    let β : Field T j := 0
    have hβ : IsRegularField V.target ⊤ j β := regularField_zero V.target ⊤ j
    refine ⟨β, hβ, rfl, ?_⟩
    have h := congrFun (fiber_integral_smul o H (l := j + l) 0
      (pullbackWedge (hp := hp) β ω) (pullbackWedge_regular β ω hβ hω)) y
    rw [← pullbackWedge_smul] at h
    simpa [ProjectionAt, β, fieldWedge] using h
  add_mem' := by
    rintro _ _ ⟨β, hβ, rfl, hpβ⟩ ⟨γ, hγ, rfl, hpγ⟩
    refine ⟨β + γ, regularField_add V.target j ⊤ hβ hγ, rfl, ?_⟩
    unfold ProjectionAt at *
    rw [pullbackWedge_add, fiber_integral_add o H _ _
      (pullbackWedge_regular β ω hβ hω) (pullbackWedge_regular γ ω hγ hω)]
    simp [fieldWedge, hpβ, hpγ]
  smul_mem' := by
    rintro t _ ⟨β, hβ, rfl, hpβ⟩
    refine ⟨t • β, regularField_smul V.target j ⊤ t hβ, rfl, ?_⟩
    unfold ProjectionAt at *
    rw [pullbackWedge_smul, fiber_integral_smul o H _ _
      (pullbackWedge_regular β ω hβ hω)]
    simp [fieldWedge, hpβ]

set_option maxHeartbeats 1200000 in
private theorem projectionAt_all (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    (y : B) (j : ℕ) {l : ℕ} (ω : Field S (l + r))
    (hω : IsRegularField V.source ⊤ (l + r) ω) (β : Field T j)
    (hβ : IsRegularField V.target ⊤ j β) : ProjectionAt o y β ω := by
  induction j with
  | zero => exact congrFun (projection_scalar o H β ω hβ hω) y
  | succ j ih =>
    let P := projectingValues o H y (j + 1) ω hω
    have htop : P = ⊤ := by
      apply top_unique
      rw [← exteriorPower.ιMulti_span ℝ (j + 1) (Module.Dual ℝ (TangentSpace T y))]
      apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      obtain ⟨α, hα, ha⟩ := exists_regular_field_at V.target y
        ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y))).symm (v 0))
      obtain ⟨γ, hγ, hg⟩ := exists_regular_field_at V.target y
        (exteriorPower.ιMulti ℝ j (fun i => v i.succ))
      let h := Nat.add_comm 1 j
      let δ := regrade h (fieldWedge α γ)
      refine ⟨δ, regular_cast_field V.target h _
        (Geo06.DifferentialForms.wedge_regular V.target ⊤ 1 j α γ hα hγ), ?_,
        projectionAt_regrade o y h _ ω (projectionAt_wedge o H y α γ ω hα hγ hω (ih γ hγ))⟩
      apply Subtype.ext
      rw [regrade_value, fieldWedge, ha, hg]
      have hhead : (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y))).symm (v 0) =
          exteriorPower.ιMulti ℝ 1 (fun _ => v 0) := by
        apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T y))).injective
        simp [exteriorPower.oneEquiv_ιMulti]
      rw [hhead]
      change ExteriorAlgebra.ιMulti ℝ 1 (fun _ => v 0) *
        ExteriorAlgebra.ιMulti ℝ j (fun i => v i.succ) = ExteriorAlgebra.ιMulti ℝ (j + 1) v
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp [Matrix.vecTail, Function.comp_def]
    have hval : β y ∈ P := by rw [htop]; exact Submodule.mem_top
    obtain ⟨γ, hγ, he, hproj⟩ := hval
    unfold ProjectionAt at *
    have hcongr := fiber_integral_pullback_wedge_congr_at o H (Nat.add_assoc (j + 1) l r).symm
      β γ ω hβ hγ hω y he.symm
    change fiberIntegralInDegree o (pullbackWedge (hp := hp) β ω) y =
      fiberIntegralInDegree o (pullbackWedge (hp := hp) γ ω) y at hcongr
    rw [hcongr, hproj]
    simp only [fieldWedge, he]

end Projection

/-- Integration over an oriented fiber commutes with wedging a pulled-back
base form on the left, with no sign in the base-first convention. -/
theorem fiber_integral_projection : fiber_integral_projectionType.{u} := by
  intro m n a b E B _ _ S T p hp V o H j l β ω hβ hω
  funext y
  exact projectionAt_all o H y j ω hω β hβ

end Geo06.FiberIntegralProjection
