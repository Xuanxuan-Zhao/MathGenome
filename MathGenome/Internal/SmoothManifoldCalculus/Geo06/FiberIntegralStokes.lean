import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesBoundaryGeometry
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCalculus
/-! D04.05, exterior differentiation of the base-first fiber integral. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.FiberIntegralStokes

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.BoundaryData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.MapClassData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.FiberIntegralStokes
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.VerticalBundle
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BoundaryOrientationData
open Set

universe u v w

theorem boundary_fiber_submersion_conditional
    (boundary : Specs.Geo06.FiberStokesBoundaryGeometry.boundary_fiber_submersionFullType.{u}) :
    boundary_fiber_submersionType.{u} := by
  intro m n a b E B _ _ S T p hp H
  exact boundary hp H

theorem rank_zero_boundary_empty_conditional : rank_zero_boundary_emptyType.{u} := by
  intro m n a b E B _ _ S T p hp H hr
  obtain ⟨D, hD, hsubD⟩ := H.boundary_submersion
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hdim :=
    SmoothManifolds.BoundaryRegularLevels.regular_fiber_dimension S T p D hD
      H.base_boundary hp (p x) (fun z _ => H.submersion z) (fun z _ => hsubD z)
  have h := hdim.2.2 ⟨x, rfl, hx⟩
  omega

private theorem degree_eq_zero_of_negative
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B]
    {T : SmoothManifold n b B} {j : ℤ} (hj : j < 0) (v : DegreeField T j) :
    v = degreeZero T j := by
  have hsub : Subsingleton (DegreeField T j) := by
    simpa only [DegreeField, ite_eq_right (not_le.mpr hj)] using (inferInstance : Subsingleton PUnit)
  exact hsub.elim _ _

theorem fiber_stokes_below_rank_conditional : fiber_stokes_below_rankType.{u} := by
  intro m n a b E B _ _ S T p hp V o hr D k ω hk
  exact ⟨degree_eq_zero_of_negative (by omega) _,
    degree_eq_zero_of_negative (by omega) _, degree_eq_zero_of_negative (by omega) _⟩

section LocalBranches

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

open private smooth_open_inclusion smooth_const smooth_comp local_trivialization
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary

/-- Smooth inverse branches from a local product trivialization, with their
canonical indexing by the central fiber. -/
theorem local_inverse_branches (V : VerticalTangentBundle S T p hp) (H : IsFiberSubmersion S T p) (y : B) :
    ∃ (U : Set B) (hU : IsOpen U) (_ : y ∈ U) (R : SmoothManifold n b U)
      (s : fiber p y → U → E),
      R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas T.smoothStructure.val U hU) ∧
      (∀ i, IsSmoothMap R S (s i)) ∧
      (∀ i z, p (s i z) = z.val) ∧
      (∀ z, ∃ e : fiber p y ≃ fiber p z.val, ∀ i, (e i).val = s i z) := by
  obtain ⟨D, hD, hsubD⟩ := H.boundary_submersion
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y
  have hF : Specs.Geo06.SubmersionCoordinateTransport.FiberMapProperty S p y G.manifold := by
    refine ⟨⟨G.tangent.inclusion_smooth, ?_⟩, fun Q f hf => (G.smoothness Q f).mpr hf⟩
    intro x v w he
    apply (G.tangent.equiv x).injective
    apply Subtype.ext
    exact (G.tangent.equiv_eq x v).trans (he.trans (G.tangent.equiv_eq x w).symm)
  obtain ⟨U, hU, hy, hW, U₀, W₀, hU₀, hW₀, l, P, hP, Φ, hΦ, _, _⟩ :=
    local_trivialization S T p hp H.base_boundary H.proper H.submersion D hD hsubD
      y G.manifold hF G.boundary
  let s (i : fiber p y) (z : U) := (Φ.toEquiv (z, i)).val
  refine ⟨U, hU, hy, U₀, s, hU₀, ?_, ?_, ?_⟩
  · intro i
    have hpair : IsSmoothMap U₀ P (fun z => (z, i)) :=
      (hP.2.2 U₀ _).mpr
        ⟨SmoothManifolds.manifoldContDiff_id _ _ U₀.smoothStructure.property.1,
          smooth_const U₀ G.manifold i⟩
    exact smooth_comp (f := Φ.toEquiv ∘ fun z => (z, i)) (g := Subtype.val)
      (smooth_comp (f := fun z => (z, i)) (g := Φ.toEquiv) hpair Φ.contDiff_toFun)
      (smooth_open_inclusion hW₀)
  · exact fun i z => hΦ (z, i)
  · intro z
    let embed (w : fiber p z.val) : p ⁻¹' U :=
      ⟨w.val, by change p w.val ∈ U; rw [w.property]; exact z.property⟩
    let e : fiber p y ≃ fiber p z.val :=
      { toFun := fun i => ⟨s i z, hΦ (z, i)⟩
        invFun := fun w => (Φ.toEquiv.symm (embed w)).2
        left_inv := fun i => by
          change (Φ.toEquiv.symm (Φ.toEquiv (z, i))).2 = i
          rw [Equiv.symm_apply_apply]
        right_inv := fun w => by
          have hfst : (Φ.toEquiv.symm (embed w)).1 = z := by
            apply Subtype.ext
            have he := hΦ (Φ.toEquiv.symm (embed w))
            rw [Equiv.apply_symm_apply] at he
            exact he.symm.trans w.property
          have hpair : Φ.toEquiv.symm (embed w) = (z, (Φ.toEquiv.symm (embed w)).2) :=
            Prod.ext hfst rfl
          have hval := congrArg (fun a => (Φ.toEquiv a).val) hpair
          rw [Equiv.apply_symm_apply] at hval
          exact Subtype.ext hval.symm }
    exact ⟨e, fun _ => rfl⟩

private theorem differential_cast_of_eq
    {j : ℕ} {c : ModelKind} {Q : Type u} [TopologicalSpace Q]
    (R : SmoothManifold j c Q) {f g : Q → B}
    (hf : IsSmoothMap R T f) (hg : IsSmoothMap R T g) (h : f = g) (z : Q)
    (v : TangentSpace R z) :
    (congrArg (TangentSpace T) (congrFun h z)).mp (differentialValue R T f hf z v) =
      differentialValue R T g hg z v := by
  subst g
  rfl

private theorem cast_tangent_linear_apply
    {X : Type u} [AddCommGroup X] [Module ℝ X] {y z : B}
    (h : y = z) (L : X →ₗ[ℝ] TangentSpace T y) (v : X) :
    (Eq.rec (motive := fun b _ => X →ₗ[ℝ] TangentSpace T b) L h) v =
      (congrArg (TangentSpace T) h).mp (L v) := by
  subst z
  rfl

theorem fiberDifferential_of_section
    {U : Set B} {R : SmoothManifold n b U} (hi : IsSmoothMap R T Subtype.val)
    (s : U → E) (hs : IsSmoothMap R S s) (hf : ∀ z, p (s z) = z.val)
    (z : U) (v : TangentSpace R z) :
    fiberDifferential (hp := hp) (⟨s z, hf z⟩ : fiber p z.val)
        (differentialValue R S s hs z v) = differentialValue R T Subtype.val hi z v := by
  obtain ⟨hcomp, hchain⟩ :=
    Geo06.TangentDifferential.differential_comp_eq R S T s p hs hp z
  have he := differential_cast_of_eq R hcomp hi (funext hf) z v
  rw [hchain] at he
  change (congrArg (TangentSpace T) (hf z)).mp
    ((differentialValue S T p hp (s z) ∘ₗ differentialValue R S s hs z) v) = _ at he
  change (Eq.rec (motive := fun y _ => TangentSpace S (s z) →ₗ[ℝ] TangentSpace T y)
    (differentialValue S T p hp (s z)) (hf z)) (differentialValue R S s hs z v) = _
  exact (cast_tangent_linear_apply (hf z) (differentialValue S T p hp (s z))
    (differentialValue R S s hs z v)).trans he

end LocalBranches
section RankZero

open SmoothManifolds.TangentData SmoothManifolds.OrientationData
  SmoothManifolds.BundleData SmoothManifolds.LocalIntegrationData
open scoped Classical

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

/-- The distinguished element 1 in the zeroth exterior power. -/
def exteriorUnit (X : Type u) [AddCommGroup X] [Module ℝ X]
    {d : ℕ} (h : d = 0) : ⋀[ℝ]^d X :=
  h.symm ▸ (exteriorPower.zeroEquiv ℝ X).symm 1

theorem exteriorEquiv_exteriorUnit
    {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {d : ℕ} (h : d = 0) (A : X ≃ₗ[ℝ] Y) :
    exteriorEquiv d A (exteriorUnit X h) = exteriorUnit Y h := by
  subst d
  apply (exteriorPower.zeroEquiv ℝ Y).injective
  change exteriorPower.zeroEquiv ℝ Y (exteriorPower.map 0 A.toLinearMap (exteriorUnit X rfl)) =
    exteriorPower.zeroEquiv ℝ Y (exteriorUnit Y rfl)
  calc
    _ = exteriorPower.zeroEquiv ℝ X (exteriorUnit X rfl) :=
      LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality A.toLinearMap) (exteriorUnit X rfl)
    _ = _ := by simp only [exteriorUnit, LinearEquiv.apply_symm_apply]

/-- The sign of the vertical ray in the canonical real line in rank zero. -/
def verticalZeroSign (o : VerticalOrientation V) (hr : m - n = 0) (x : E) : ℝ :=
  if IsPositive (o.val x) (exteriorUnit _ hr) then 1 else -1

theorem verticalZeroSign_locallyConstant (o : VerticalOrientation V) (hr : m - n = 0) :
    IsLocallyConstant (verticalZeroSign o hr) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let := V.space.topology
  let W := V.space.bundle
  obtain ⟨i, hi⟩ := W.covers x
  let x' : W.baseSet i := ⟨x, hi⟩
  let σ (z : W.baseSet i) :=
    Module.Ray.map (exteriorEquiv (m - n) (W.fiberCoordinates i z.val z.property)) (o.val z.val)
  have hσ : IsLocallyConstant σ := o.property i
  let U : Set E := Subtype.val '' {z : W.baseSet i | σ z = σ x'}
  have hWopen : IsOpen (W.baseSet i) :=
    W.trivialization_baseSet i ▸ (W.trivialization i).open_baseSet
  have hU : IsOpen U := hWopen.isOpenMap_subtype_val _ (hσ.isOpen_fiber (σ x'))
  have hsign (z : W.baseSet i) :
      verticalZeroSign o hr z.val = (if IsPositive (σ z) (exteriorUnit _ hr) then 1 else -1) := by
    let J := W.fiberCoordinates i z.val z.property
    let A := exteriorEquiv (m - n) J
    have hmap : A (exteriorUnit _ hr) = exteriorUnit (Euclidean (m - n)) hr :=
      exteriorEquiv_exteriorUnit hr J
    have hpos' := (SmoothManifolds.BoundaryOrientations.positive_map_iff A (o.val z.val) (exteriorUnit _ hr)).symm
    have hpos : IsPositive (o.val z.val) (exteriorUnit _ hr) ↔
        IsPositive (σ z) (exteriorUnit _ hr) :=
      hpos'.trans (iff_of_eq (congrArg (IsPositive (σ z)) hmap))
    exact congrArg (fun q : Prop => if q then (1 : ℝ) else -1) (propext hpos)
  refine ⟨U, hU, ⟨x', rfl, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  change verticalZeroSign o hr z.val = verticalZeroSign o hr x'.val
  rw [hsign z, hsign x', hz]

open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open SmoothManifolds.ExteriorDerivativeResults

private theorem exteriorDerivative_weighted_sum
    {d : ℕ} {c : ModelKind} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold d c A} (C : CotangentBundle R) {k : ℕ}
    {I : Type u} (s : Finset I) (weight : I → ℝ) (η : I → Field R k)
    (hη : ∀ i, IsRegularField C 1 k (η i)) :
    IsRegularField C 1 k (∑ i ∈ s, weight i • η i) ∧
    exteriorDerivativeValue C k (∑ i ∈ s, weight i • η i) =
      ∑ i ∈ s, weight i • exteriorDerivativeValue C k (η i) := by
  classical
  have hd := Geo06.ExteriorDerivative.chart_formula (S := R) C k
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨regularField_zero C 1 k, ?_⟩
    apply derivative_unique C k (0 : Field R k) _ _ (hd _ (regularField_zero C 1 k))
    intro e he z hz
    exact (coordinateDerivative_zero C k e he z hz).symm
  | insert i s hi ih =>
    obtain ⟨hreg, heq⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← heq]
    have hs := regularField_smul C k 1 (weight i) (hη i)
    have ha := regularField_add C k 1 hs hreg
    refine ⟨ha, ?_⟩
    exact derivative_unique C k _ _ _ (hd _ ha)
      (derivative_add C k _ _ _ _ hs hreg
        (derivative_smul C k (weight i) _ _ (hη i) (hd _ (hη i))) (hd _ hreg))

private theorem rankZero_derivative_regular
    {d : ℕ} {c : ModelKind} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold d c A} (C : CotangentBundle R) {k : ℕ}
    (ω : Field R k) (hω : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ (k + 1) (exteriorDerivativeValue C k ω) :=
  derivative_regular C k ⊤ ⊤ le_top _ _ hω
    (Geo06.ExteriorDerivative.chart_formula C k ω (regularField_mono C k le_top hω))

open private d_degree from MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralStokes

private def signedPushAtRank
    (r : ℕ) (push : ∀ l, Field S (l + r) → Field T l) (k : ℕ) (ω : Field S k) :
    DegreeField T ((k : ℤ) - (r : ℤ)) := by
  classical
  unfold DegreeField
  split
  · rename_i h
    have hdeg : ((k : ℤ) - (r : ℤ)).toNat + r = k := by omega
    exact push _ (hdeg.symm ▸ ω)
  · exact PUnit.unit

private theorem signedPushAtRank_zero_commutes
    (A : CotangentBundle S) (C : CotangentBundle T)
    (r : ℕ) (hr : r = 0) (push : ∀ l, Field S (l + r) → Field T l)
    (k : ℕ) (ω : Field S k)
    (hcomm :
      let h₁ : k = k + r := by omega
      let h₂ : k + 1 = (k + 1) + r := by omega
      push (k + 1) (h₂ ▸ exteriorDerivativeValue A k ω) =
        exteriorDerivativeValue C k (push k (h₁ ▸ ω))) :
    signedPushAtRank r push (k + 1) (exteriorDerivativeValue A k ω) =
      (d_degree k r).symm ▸ degreeDerivative C (signedPushAtRank r push k ω) := by
  subst r
  change push (k + 1) (exteriorDerivativeValue A k ω) =
    exteriorDerivativeValue C k (push k ω) at hcomm
  exact hcomm

/-- The ordinary-degree rank-zero calculation implies the signed-degree
version for the shared pointwise fiber integral. -/
theorem fiberIntegral_rank_zero_commutes_of_inDegree
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (hr : m - n = 0) {k : ℕ} (ω : Field S k)
    (hcomm :
      let push : ∀ {l : ℕ}, Field S l → Field T l :=
        fun {l} η => fiberIntegralInDegree o ((show l = l + (m - n) by omega) ▸ η)
      push (exteriorDerivativeValue V.source k ω) =
        exteriorDerivativeValue V.target k (push ω)) :
    fiberIntegral o (exteriorDerivativeValue V.source k ω) =
      (d_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω) :=
  signedPushAtRank_zero_commutes V.source V.target (m - n) hr
    (fun _ => fiberIntegralInDegree o) k ω hcomm

open Filter
open scoped Topology

/-- Differentiate a local finite sum of pullbacks with constant weights.
The germ equality suffices, as in the rank-zero sheet calculation. -/
theorem pullback_derivative_of_local_sum
    {m n d : ℕ} {a b c : ModelKind} {E B U : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace U]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {R : SmoothManifold d c U}
    (A : CotangentBundle S) (C : CotangentBundle T) (D : CotangentBundle R)
    (incl : U → B) (hi : IsSmoothMap R T incl)
    {I : Type u} [Fintype I] (s : I → U → E) (hs : ∀ i, IsSmoothMap R S (s i))
    (weight : I → ℝ) {k : ℕ} (ω : Field S k) (hω : IsRegularField A 1 k ω)
    (β : Field T k) (hβ : IsRegularField C 1 k β) (z : U)
    (hnear : ∀ᶠ z' in 𝓝 z, smoothPullbackValue R T incl hi β z' =
      ∑ i, weight i • smoothPullbackValue R S (s i) (hs i) ω z') :
    smoothPullbackValue R T incl hi (exteriorDerivativeValue C k β) z =
      ∑ i, weight i • smoothPullbackValue R S (s i) (hs i) (exteriorDerivativeValue A k ω) z := by
  let η (i : I) := smoothPullbackValue R S (s i) (hs i) ω
  let α : Field R k := ∑ i, weight i • η i
  have hnat (i : I) := Geo06.ExteriorDerivative.c1_naturality D A (s i) (hs i) k ω hω
  obtain ⟨hα, hdα⟩ := exteriorDerivative_weighted_sum D Finset.univ weight η (fun i => (hnat i).1)
  obtain ⟨hβ', hdβ⟩ := Geo06.ExteriorDerivative.c1_naturality D C incl hi k β hβ
  have hnear' : ∀ᶠ z' in 𝓝 z, smoothPullbackValue R T incl hi β z' = α z' := by
    filter_upwards [hnear] with z' hz'
    simpa only [α, η, Finset.sum_apply, Pi.smul_apply] using hz'
  have hdloc := Geo06.ExteriorDerivative.locality D k _ α hβ' hα z hnear'
  rw [congrFun hdβ z, hdloc, congrFun hdα z]
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show exteriorDerivativeValue D k (η i) =
      smoothPullbackValue R S (s i) (hs i) (exteriorDerivativeValue A k ω) from (hnat i).2.symm]

set_option maxHeartbeats 350000 in
private theorem signedZeroSum_eval {d : ℕ} {c : ModelKind} {F : Type u} [TopologicalSpace F]
    {R : SmoothManifold d c F} (hd : d = 0)
    (q : Orientation R) (η : CompactTopForm R) :
    signedZeroSum hd q η =
      ∑ᶠ x, (if IsPositive (q.val x) (exteriorUnit _ hd) then (1 : ℝ) else -1) *
        evaluate (TangentSpace R x) d (η.field x) (fun _ => 0) := by
  subst d
  change (∑ᶠ x, zeroSign q x * zeroCoefficient η.field x) =
    ∑ᶠ x, zeroSign q x * evaluate (TangentSpace R x) 0 (η.field x) (fun _ => 0)
  apply congrArg (fun f : F → ℝ => ∑ᶠ x, f x)
  funext x
  apply congrArg (fun t : ℝ => zeroSign q x * t)
  exact (Geo06.ExteriorAlgebra.degreeZero_evaluation (TangentSpace R x) (η.field x) (fun _ => 0)).symm

private theorem cast_regular_field {k l : ℕ} (h : k = l) {C : CotangentBundle S}
    (ω : Field S k) (hω : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ l (Eq.rec (motive := fun j _ => Field S j) ω h) := by
  subst l
  exact hω

private theorem evaluate_degree_cast {X : Type u} [AddCommGroup X] [Module ℝ X]
    {k l : ℕ} (h : k = l) (ω : Fiber X k) (v : Fin l → X) :
    evaluate X l (h ▸ ω) v = evaluate X k ω (v ∘ Fin.cast h) := by
  subst l
  rfl

private theorem fieldCast_apply {k l : ℕ} (h : k = l) (ω : Field S k) (x : E) :
    (Eq.rec (motive := fun j _ => Field S j) ω h) x =
      Eq.rec (motive := fun j _ => Fiber (TangentSpace S x) j) (ω x) h := by
  subst l
  rfl

set_option maxHeartbeats 500000 in
/-- Rank-zero integration evaluates as the signed finite sum of the
evaluations on the unique tangent lifts. -/
theorem rank_zero_evaluation
    (H : IsFiberSubmersion S T p) (o : VerticalOrientation V) (hr : m - n = 0)
    {k : ℕ} (ω : Field S k) (hω : IsRegularField V.source ⊤ k ω)
    (y : B) (v : Fin k → TangentSpace T y)
    (lift : (x : fiber p y) → Fin k → TangentSpace S x.val)
    (hlift : ∀ x i, fiberDifferential (hp := hp) x (lift x i) = v i) :
    let hdeg : k = k + (m - n) := by omega
    evaluate (TangentSpace T y) k (fiberIntegralInDegree o (hdeg ▸ ω) y) v =
      ∑ᶠ x, verticalZeroSign o hr x.val * evaluate (TangentSpace S x.val) k (ω x.val) (lift x) := by
  dsimp only
  let hdeg : k = k + (m - n) := by omega
  let ω' : Field S (k + (m - n)) := hdeg ▸ ω
  have hω' : IsRegularField V.source ⊤ (k + (m - n)) ω' :=
    cast_regular_field hdeg ω hω
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y
  obtain ⟨q, η, hq, hη, _⟩ :=
    (Geo06.OrientedFiberIntegral.fiber_integral_spec o H ω' hω').1 y G v
  change evaluate (TangentSpace T y) k (fiberIntegralInDegree o ω' y) v = _
  rw [(Geo06.OrientedFiberIntegral.fiber_integral_rank_zero o H hr ω' hω' y G v q η hq hη).2,
    signedZeroSum_eval]
  apply congrArg (fun f : (fiber p y) → ℝ => ∑ᶠ x, f x)
  funext x
  have hpos : IsPositive (q.val x) (exteriorUnit _ hr) ↔
      IsPositive (o.val x.val) (exteriorUnit _ hr) := by
    let X := ↥(verticalSpace S T p hp x.val)
    let Y := TangentSpace G.manifold x
    let J : X ≃ₗ[ℝ] Y := (G.tangent.equiv x).symm
    have hunit := @exteriorEquiv_exteriorUnit X Y _ _ _ _ (m - n) hr J
    let A := @exteriorEquiv X Y _ _ _ _ (m - n) J
    have hqx : q.val x = Module.Ray.map A (o.val x.val) := congrFun hq x
    have hmap := @SmoothManifolds.BoundaryOrientations.positive_map_iff _ _ _ _ _ _ A (o.val x.val) (exteriorUnit X hr)
    have h₁ := congrArg₂ (fun r v => IsPositive r v) hqx hunit.symm
    exact (iff_of_eq h₁).trans hmap
  have hsign :
      (if IsPositive (q.val x) (exteriorUnit _ hr) then (1 : ℝ) else -1) =
        verticalZeroSign o hr x.val :=
    congrArg (fun Q : Prop => if Q then (1 : ℝ) else -1) (propext hpos)
  rw [hsign, hη x (lift x) (fun _ => 0) (hlift x)]
  apply congrArg (fun v : ℝ => verticalZeroSign o hr x.val * v)
  have hcast := fieldCast_apply hdeg ω x.val
  have heval := evaluate_degree_cast hdeg (ω x.val)
    (Fin.append (lift x) (fun j => (G.tangent.equiv x (0 : TangentSpace G.manifold x)).val))
  refine (congrArg (fun t => evaluate (TangentSpace S x.val) (k + (m - n)) t _) hcast).trans
    (heval.trans ?_)
  apply congrArg (fun t => evaluate (TangentSpace S x.val) k (ω x.val) t)
  funext i
  change Fin.append (lift x) (fun j => (G.tangent.equiv x (0 : TangentSpace G.manifold x)).val)
    (Fin.cast hdeg i) = lift x i
  rw [show Fin.cast hdeg i = Fin.castAdd (m - n) i from Fin.ext rfl, Fin.append_left]

set_option maxHeartbeats 600000 in
/-- The local pullback of the rank-zero fiber integral is a finite sum of
pullbacks by the inverse branches, weighted by the sheet orientations. -/
theorem rank_zero_sheet_formula
    (H : IsFiberSubmersion S T p) (o : VerticalOrientation V) (hr : m - n = 0)
    {U : Set B} {R : SmoothManifold n b U} (C : CotangentBundle R)
    (hi : IsSmoothMap R T Subtype.val) {y : B} [Fintype (fiber p y)]
    (s : fiber p y → U → E) (hs : ∀ i, IsSmoothMap R S (s i))
    (hf : ∀ i z, p (s i z) = z.val)
    (he : ∀ z, ∃ e : fiber p y ≃ fiber p z.val, ∀ i, (e i).val = s i z)
    {k : ℕ} (ω : Field S k) (hω : IsRegularField V.source ⊤ k ω) (z : U) :
    let hdeg : k = k + (m - n) := by omega
    smoothPullbackValue R T Subtype.val hi (fiberIntegralInDegree o (hdeg ▸ ω)) z =
      ∑ i, verticalZeroSign o hr (s i z) • smoothPullbackValue R S (s i) (hs i) ω z := by
  dsimp only
  obtain ⟨e, he⟩ := he z
  let f (i : fiber p y) : fiber p z.val := ⟨s i z, hf i z⟩
  have hfe : f = e := funext fun i => Subtype.ext (he i).symm
  let d := Equiv.ofBijective f (hfe.symm ▸ e.bijective)
  let := Fintype.ofEquiv (fiber p y) d
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C z k).injective
  apply AlternatingMap.ext
  intro v
  let v' : Fin k → TangentSpace T z.val := fun j =>
    differentialValue R T Subtype.val hi z (v j)
  let lift (x : fiber p z.val) (j : Fin k) : TangentSpace S x.val :=
    (congrArg (TangentSpace S) (congrArg Subtype.val (d.apply_symm_apply x))).mp
      (differentialValue R S (s (d.symm x)) (hs _) z (v j))
  have hlift (i : fiber p y) (j : Fin k) :
      lift (d i) j = differentialValue R S (s i) (hs i) z (v j) := by
    simp only [lift]
    have heq (i' : fiber p y) (h : i' = i) :
        (congrArg (fun t => TangentSpace S (s t z)) h).mp
          (differentialValue R S (s i') (hs i') z (v j)) =
            differentialValue R S (s i) (hs i) z (v j) := by
      subst i'
      rfl
    exact heq _ (d.symm_apply_apply i)
  have hflift (x : fiber p z.val) (j : Fin k) :
      fiberDifferential (hp := hp) x (lift x j) = v' j := by
    obtain ⟨i, rfl⟩ := d.surjective x
    rw [hlift]
    exact fiberDifferential_of_section hi (s i) (hs i) (hf i) z (v j)
  let ω' : Field S (k + (m - n)) := (show k = k + (m - n) by omega) ▸ ω
  have hpb :
      evaluate (TangentSpace R z) k
        (smoothPullbackValue R T Subtype.val hi (fiberIntegralInDegree o ω') z) v =
      evaluate (TangentSpace T z.val) k (fiberIntegralInDegree o ω' z.val) v' :=
    Geo06.FormPullback.pullback_apply R T Subtype.val
      (differentialValue R T Subtype.val hi) k (fiberIntegralInDegree o ω') z v
  rw [hpb, rank_zero_evaluation H o hr ω hω z.val v' lift hflift, finsum_eq_sum_of_fintype]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  refine (Fintype.sum_equiv d.symm _ _ ?_ )
  intro x
  obtain ⟨i, rfl⟩ := d.surjective x
  simp only [d.symm_apply_apply, smul_eq_mul]
  apply congrArg (fun t : ℝ => verticalZeroSign o hr (s i z) * t)
  change evaluate (TangentSpace S (s i z)) k (ω (s i z)) (lift (d i)) = _
  have hl : lift (d i) = fun j => differentialValue R S (s i) (hs i) z (v j) :=
    funext (hlift i)
  exact (congrArg (fun w => evaluate (TangentSpace S (s i z)) k (ω (s i z)) w) hl).trans
    (Geo06.FormPullback.pullback_apply R S (s i)
      (differentialValue R S (s i) (hs i)) k ω z v).symm

open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open SmoothManifolds.ExteriorDerivativeResults Filter
open private smooth_open_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open scoped Topology

private theorem zero_dimensional_discrete {d : ℕ} {c : ModelKind} {M : Type u}
    [TopologicalSpace M] (R : SmoothManifold d c M) (hd : d = 0) :
    DiscreteTopology M := by
  subst d
  exact SmoothManifolds.LocalIntegrationResults.zero_manifold_discrete R

theorem rank_zero_stokes_in_degree
    (hsmooth : Specs.Geo06.SmoothFiberIntegration.fiber_integral_smoothType.{u})
    (H : IsFiberSubmersion S T p) (o : VerticalOrientation V) (hr : m - n = 0)
    {k : ℕ} (ω : Field S k) (hω : IsRegularField V.source ⊤ k ω) :
    let push : ∀ {l : ℕ}, Field S l → Field T l :=
      fun {l} η => fiberIntegralInDegree o ((show l = l + (m - n) by omega) ▸ η)
    push (exteriorDerivativeValue V.source k ω) =
      exteriorDerivativeValue V.target k (push ω) := by
  dsimp only
  let push : ∀ {l : ℕ}, Field S l → Field T l :=
    fun {l} η => fiberIntegralInDegree o ((show l = l + (m - n) by omega) ▸ η)
  let δω := exteriorDerivativeValue V.source k ω
  have hδω : IsRegularField V.source ⊤ (k + 1) δω := rankZero_derivative_regular _ _ hω
  have hβ : IsRegularField V.target 1 k (push ω) := by
    exact regularField_mono V.target k le_top (hsmooth o H (l := k) _
      (cast_regular_field (C := V.source) (by omega) ω hω) V.target)
  change push δω = exteriorDerivativeValue V.target k (push ω)
  funext y
  obtain ⟨U, hU, hy, R, s, hR, hs, hf, he⟩ := local_inverse_branches V H y
  let z : U := ⟨y, hy⟩
  have hi : IsSmoothMap R T Subtype.val := smooth_open_inclusion hR
  obtain ⟨C, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus R
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y
  let : CompactSpace (fiber p y) := isCompact_iff_compactSpace.mp G.compact
  let : DiscreteTopology (fiber p y) := zero_dimensional_discrete G.manifold hr
  let : Finite (fiber p y) := finite_of_compact_of_discrete
  let := Fintype.ofFinite (fiber p y)
  let σ (i : fiber p y) := verticalZeroSign o hr (s i z)
  have hσ : ∀ᶠ z' in 𝓝 z, ∀ i, verticalZeroSign o hr (s i z') = σ i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hs i z).1.tendsto.eventually ((verticalZeroSign_locallyConstant o hr).eventually_eq (s i z))
  have hnear : ∀ᶠ z' in 𝓝 z, smoothPullbackValue R T Subtype.val hi (push ω) z' =
      ∑ i, σ i • smoothPullbackValue R S (s i) (hs i) ω z' := by
    filter_upwards [hσ] with z' hz'
    exact (rank_zero_sheet_formula H o hr C hi s hs hf he ω hω z').trans
      (Finset.sum_congr rfl (fun i _ => congrArg (fun c => c •
        smoothPullbackValue R S (s i) (hs i) ω z') (hz' i)))
  have hδ := pullback_derivative_of_local_sum V.source V.target C Subtype.val hi s hs σ ω
    (regularField_mono V.source k le_top hω) (push ω) hβ z hnear
  have hpull : smoothPullbackValue R T Subtype.val hi (push δω) z =
      smoothPullbackValue R T Subtype.val hi (exteriorDerivativeValue V.target k (push ω)) z :=
    (rank_zero_sheet_formula H o hr C hi s hs hf he δω hδω z).trans hδ.symm
  exact Geo06.FiberStokesLocalTransport.open_pullback_detects_equality
    T hU R hR hi z (push δω) (exteriorDerivativeValue V.target k (push ω)) hpull

theorem fiber_stokes_rank_zero_conditional : fiber_stokes_rank_zeroType.{u} := by
  intro m n a b E B _ _ S T p hp V o H _ hr k ω hω
  exact fiberIntegral_rank_zero_commutes_of_inDegree o hr ω
    (rank_zero_stokes_in_degree Geo06.SmoothFiberIntegration.fiber_integral_smooth H o hr ω hω)

end RankZero

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.FormPullbackData SmoothManifolds.TangentData
open Specs.Geo06.FiberIntegralStokes Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.FiberStokesLocalTransport
open Specs.Geo06.FiberStokesProductCalculus
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)

section SignedPullback

variable {n m : ℕ} {a b : ModelKind} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  {Q : SmoothManifold n a X} {R : SmoothManifold m b Y}
  {f : X → Y} (hf : IsSmoothMap Q R f)

private def degreeToField {j : ℤ} (h : 0 ≤ j) (α : DegreeField Q j) : Field Q j.toNat :=
  (ite_eq_left h).mp α

private theorem degreeToField_regular_fiberIntegral {p : X → Y} {hp : IsSmoothMap Q R p}
    {V : VerticalTangentBundle Q R p hp} (o : VerticalOrientation V)
    (H : IsFiberSubmersion Q R p) (C : CotangentBundle R) {k : ℕ} (ω : Field Q k)
    (hω : IsRegularField V.source ⊤ k ω) (h : 0 ≤ (k : ℤ) - ((n - m : ℕ) : ℤ)) :
    IsRegularField C 1 _ (degreeToField h (fiberIntegral o ω)) := by
  have hk : k = ((k : ℤ) - ((n - m : ℕ) : ℤ)).toNat + (n - m) := by omega
  have hcast {d : ℕ} (h : k = d) :
      IsRegularField V.source ⊤ d (h ▸ ω) := by
    subst d
    exact hω
  have hreg := Geo06.SmoothFiberIntegration.fiber_integral_smooth o H (hk ▸ ω) (hcast hk) C
  apply regularField_mono C _ le_top
  have hd : DegreeField R ((k : ℤ) - ((n - m : ℕ) : ℤ)) = Field R
      ((k : ℤ) - ((n - m : ℕ) : ℤ)).toNat := ite_eq_left h
  simp only [degreeToField, fiberIntegral, dite_eq_left h]
  change IsRegularField C ⊤ _ (hd.mp (hd.mpr (fiberIntegralInDegree o (hk ▸ ω))))
  have roundtrip {A B : Type u} (e : A = B) (b : B) : e.mp (e.mpr b) = b := by
    cases e
    rfl
  rw [roundtrip]
  exact hreg

private theorem degreePullback_add {j : ℤ} (α β : DegreeField R j) :
    degreePullback Q R f hf (degreeAdd α β) =
      degreeAdd (degreePullback Q R f hf α) (degreePullback Q R f hf β) := by
  cases j with
  | ofNat l =>
    change smoothPullbackValue Q R f hf (HAdd.hAdd (α := Field R l) (β := Field R l) (γ := Field R l) α β) =
      smoothPullbackValue Q R f hf α + smoothPullbackValue Q R f hf β
    funext x
    exact map_add _ _ _
  | negSucc l => rfl

private theorem degreePullback_smul {j : ℤ} (t : ℝ) (α : DegreeField R j) :
    degreePullback Q R f hf (degreeSmul t α) = degreeSmul t (degreePullback Q R f hf α) := by
  cases j with
  | ofNat l =>
    change smoothPullbackValue Q R f hf (HSMul.hSMul (β := Field R l) (γ := Field R l) t α) = t • smoothPullbackValue Q R f hf α
    funext x
    let L := fiberPullback (V := TangentSpace Q x) (W := TangentSpace R (f x)) l
      (Specs.Geo06.TangentDifferential.differentialValue Q R f hf x)
    let w : Fiber (TangentSpace R (f x)) l := α (f x)
    exact map_smul L t w
  | negSucc l => rfl

private theorem degreePullback_zero (j : ℤ) :
    degreePullback Q R f hf (degreeZero R j) = degreeZero Q j := by
  cases j with
  | ofNat l =>
    change smoothPullbackValue Q R f hf 0 = 0
    funext x
    exact map_zero _
  | negSucc l => rfl

private theorem degreePullback_cast {j j' : ℤ} (h : j = j') (α : DegreeField R j) :
    degreePullback Q R f hf (h ▸ α) = (h ▸ degreePullback Q R f hf α : DegreeField Q j') := by
  subst j'
  rfl

private theorem degreePullback_derivative (A : CotangentBundle Q) (C : CotangentBundle R)
    {j : ℤ} (α : DegreeField R j)
    (hα : ∀ hj : 0 ≤ j, IsRegularField C 1 _ (degreeToField hj α)) :
    degreePullback Q R f hf (degreeDerivative C α) =
      degreeDerivative A (degreePullback Q R f hf α) := by
  cases j with
  | ofNat l =>
    change smoothPullbackValue Q R f hf (exteriorDerivativeValue C l α) =
      exteriorDerivativeValue A l (smoothPullbackValue Q R f hf α)
    exact (Geo06.ExteriorDerivative.c1_naturality A C f hf l α (hα (Int.natCast_nonneg l))).2
  | negSucc l =>
    change degreePullback Q R f hf (signedDerivative C α) =
      signedDerivative A (degreePullback Q R f hf α)
    have hneg := Int.negSucc_lt_zero l
    rw [Geo06.FiberStokesProductCalculus.signedDerivative_of_negative C hneg,
      Geo06.FiberStokesProductCalculus.signedDerivative_of_negative A hneg]
    exact degreePullback_zero hf _

end SignedPullback

private theorem signed_local_eq
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B]
    {T : SmoothManifold n b B} (j : ℤ) (α β : DegreeField T j)
    (h : ∀ y : B, ∃ (W : Set B) (hW : IsOpen W) (_hy : y ∈ W)
      (R : SmoothManifold n b W) (_hR : IsOpenRestriction T hW R) (hj : IsSmoothMap R T Subtype.val),
      degreePullback R T Subtype.val hj α = degreePullback R T Subtype.val hj β) :
    α = β := by
  cases j with
  | ofNat l =>
    funext y
    obtain ⟨W, hW, hy, R, hR, hj, he⟩ := h y
    exact Geo06.FiberStokesLocalTransport.open_pullback_detects_equality
      T hW R hR hj ⟨y, hy⟩ α β (congrFun he ⟨y, hy⟩)
  | negSucc l => exact @Subsingleton.elim PUnit _ α β

section LocalStokes

variable {n m : ℕ} {a b : ModelKind} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  {Q : SmoothManifold n a X} {R : SmoothManifold m b Y}
  {f : X → Y} (hf : IsSmoothMap Q R f)

/-- Use the three local integral comparisons and commute the base exterior derivative
through the chart restriction. The two degree equalities also cover input degree -1. -/
private theorem local_stokes_of_transport (A : CotangentBundle Q) (C : CotangentBundle R)
    {j jD l : ℤ} (hd : j + 1 = l) (hb : jD = l) (sign : ℝ)
    (α : DegreeField R j) (β : DegreeField R l) (δ : DegreeField R jD)
    (α' : DegreeField Q j) (β' : DegreeField Q l) (δ' : DegreeField Q jD)
    (hαreg : ∀ h : 0 ≤ j, IsRegularField C 1 _ (degreeToField h α))
    (hα : degreePullback Q R f hf α = α')
    (hβ : degreePullback Q R f hf β = β')
    (hδ : degreePullback Q R f hf δ = δ')
    (hStokes : β' = degreeAdd (hd ▸ degreeDerivative A α') (degreeSmul sign (hb ▸ δ'))) :
    degreePullback Q R f hf β =
      degreePullback Q R f hf
        (degreeAdd (hd ▸ degreeDerivative C α) (degreeSmul sign (hb ▸ δ))) := by
  rw [degreePullback_add, degreePullback_cast, degreePullback_smul, degreePullback_cast,
    degreePullback_derivative hf A C _ hαreg, hα, hβ, hδ]
  exact hStokes

end LocalStokes

open SmoothManifolds.BoundaryData
open private d_degree boundary_degree from MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralStokes

section ParentLocalStokes

variable {m n : ℕ} {a b c : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {W : Set B} {R : SmoothManifold n b W}
  {K : Type u} [TopologicalSpace K]
  {P : SmoothManifold m c K}
  {q : K → W} {hq : IsSmoothMap P R q} {V' : VerticalTangentBundle P R q hq}

/-- Recover a restricted Stokes identity from its local equation in the chart and
the bulk, derivative and boundary integral comparisons. -/
private theorem fiber_stokes_restrict
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {hr : 0 < m - n} (D : OrientedBoundary o hr)
    (hj : IsSmoothMap R T Subtype.val)
    (o' : VerticalOrientation V') {F : K → E} (hF : IsSmoothMap P S F)
    {k : ℕ} (ω : Field S k) (hω : IsRegularField V.source ⊤ k ω)
    (β : DegreeField R ((k : ℤ) - ((m - 1 - n : ℕ) : ℤ)))
    (hbase : degreePullback R T Subtype.val hj (fiberIntegral o ω) =
      fiberIntegral o' (smoothPullbackValue P S F hF ω))
    (hderivative : degreePullback R T Subtype.val hj
        (fiberIntegral o (exteriorDerivativeValue V.source k ω)) =
      fiberIntegral o' (smoothPullbackValue P S F hF (exteriorDerivativeValue V.source k ω)))
    (hboundary : degreePullback R T Subtype.val hj
        (fiberIntegral D.orientation (smoothPullbackValue D.manifold S Subtype.val D.natural.1 ω)) = β)
    (hStokes :
      fiberIntegral o' (exteriorDerivativeValue V'.source k (smoothPullbackValue P S F hF ω)) =
        degreeAdd
          ((d_degree k (m - n)).symm ▸
            degreeDerivative V'.target (fiberIntegral o' (smoothPullbackValue P S F hF ω)))
          (degreeSmul ((-1 : ℝ) ^ (((k : ℤ) - ((m - n : ℕ) : ℤ) + 1).toNat))
            (boundary_degree hr k ▸ β))) :
    degreePullback R T Subtype.val hj
        (fiberIntegral o (exteriorDerivativeValue V.source k ω)) =
      degreePullback R T Subtype.val hj
        (degreeAdd
          ((d_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω))
          (degreeSmul ((-1 : ℝ) ^ (((k : ℤ) - ((m - n : ℕ) : ℤ) + 1).toNat))
            (boundary_degree hr k ▸
              fiberIntegral D.orientation (smoothPullbackValue D.manifold S Subtype.val D.natural.1 ω)))) := by
  have hn := (Geo06.ExteriorDerivative.c1_naturality V'.source V.source F hF k ω
    (regularField_mono V.source k le_top hω)).2
  rw [hn] at hderivative
  exact local_stokes_of_transport hj V'.target V.target (d_degree k (m - n)).symm
    (boundary_degree hr k) _ _ _ _ _ _ _
    (degreeToField_regular_fiberIntegral o H V.target ω hω) hbase hderivative hboundary hStokes

end ParentLocalStokes

open private productSplitting from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
open private smooth_const from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private rightBoundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation

private theorem smoothProductOfMapProperty
    {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    (R : SmoothManifold n a U) (F : SmoothManifold r b K)
    (P : SmoothManifold (n + r) c (U × K))
    (h : ProductMapProperty.{u,u,u} R F P) : IsSmoothProduct R F P :=
  ⟨h.1, h.2.1, fun S f g hf hg => (h.2.2 S (fun x => (f x, g x))).mpr ⟨hf, hg⟩,
    productSplitting R F P h⟩

private theorem productProjectionSubmersion
    {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    (R : SmoothManifold n a U) (F : SmoothManifold r b K)
    (P : SmoothManifold (n + r) c (U × K))
    (hR : intrinsicBoundary R = ∅) (h : IsSmoothProduct R F P) :
    IsFiberSubmersion P R Prod.fst := by
  refine ⟨hR, ?_, ?_, ?_⟩
  · intro z
    apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants P R Prod.fst h.1 z).2.2.mpr
    let f : U → U × K := fun y => (y, z.2)
    have hf : IsSmoothMap R P f := h.2.2.1 R id (fun _ => z.2)
      (SmoothManifolds.manifoldContDiff_id _ _ R.smoothStructure.property.1)
      (smooth_const R F z.2)
    obtain ⟨_, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq R P R
      f Prod.fst hf h.1 z.1
    obtain ⟨hi, hident⟩ := Geo06.TangentDifferential.differential_id_eq R z.1
    have hchain' : differentialValue R R id hi z.1 =
        (differentialValue P R Prod.fst h.1 z).comp (differentialValue R P f hf z.1) := hchain
    rw [hident] at hchain'
    exact fun v => ⟨differentialValue R P f hf z.1 v,
      DFunLike.congr_fun hchain'.symm v⟩
  · obtain ⟨D, hD⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists P
    refine ⟨D, hD, ?_⟩
    intro z
    have hb := rightBoundary R F P h hR
    have hz : z.val ∈ (univ : Set U) ×ˢ intrinsicBoundary F :=
      Eq.mp (congrArg (fun s : Set (U × K) => z.val ∈ s) hb) z.property
    let f : U → intrinsicBoundary P := fun y =>
      ⟨(y, z.val.2), Eq.mpr (congrArg (fun s : Set (U × K) => (y, z.val.2) ∈ s) hb)
        ⟨mem_univ _, hz.2⟩⟩
    have hf₀ : IsSmoothMap R P (Subtype.val ∘ f) := h.2.2.1 R id (fun _ => z.val.2)
      (SmoothManifolds.manifoldContDiff_id _ _ R.smoothStructure.property.1)
      (smooth_const R F z.val.2)
    have hf : IsSmoothMap R D f := Geo06.FiberStokesBoundaryGeometry.smoothIntoNaturalBoundary R P D hD f hf₀
    have hg : IsSmoothMap D R (fun x => x.val.1) :=
      SmoothManifolds.manifoldContDiff_comp _ _ _ _ P.smoothStructure.property.1.1
        Subtype.val Prod.fst hD.1 h.1
    apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants D R _ hg z).2.2.mpr
    obtain ⟨_, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq R D R
      f (fun x => x.val.1) hf hg z.val.1
    obtain ⟨hi, hident⟩ := Geo06.TangentDifferential.differential_id_eq R z.val.1
    have hchain' : differentialValue R R id hi z.val.1 =
        (differentialValue D R (fun x => x.val.1) hg z).comp
          (differentialValue R D f hf z.val.1) := hchain
    rw [hident] at hchain'
    exact fun v => ⟨differentialValue R D f hf z.val.1 v,
      DFunLike.congr_fun hchain'.symm v⟩
  · intro s hs
    rw [show Prod.fst ⁻¹' s = s ×ˢ (univ : Set K) by ext z; simp]
    exact hs.prod isCompact_univ

private theorem productProjectionSubmersionOfProperty
    {n r m : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    (R : SmoothManifold n a U) (F : SmoothManifold r b K)
    (P : SmoothManifold m c (U × K)) (hm : m = n + r)
    (hR : intrinsicBoundary R = ∅) (h : ProductMapProperty.{u,u,u} R F P) :
    IsFiberSubmersion P R Prod.fst := by
  subst m
  exact productProjectionSubmersion R F P hR (smoothProductOfMapProperty R F P h)

open SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData

private theorem chart_smooth_comp
    {i j k : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : SmoothManifold i a X} {B : SmoothManifold j b Y} {C : SmoothManifold k c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap A B f) (hg : IsSmoothMap B C g) :
    IsSmoothMap A C (g ∘ f) :=
  Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ B.smoothStructure.property.1.1 f g hf hg

private theorem fiber_face_orientation_induced
    {r : ℕ} {a : ModelKind} {K : Type u} [TopologicalSpace K]
    {G : SmoothManifold (r + 1) a K}
    {F : SmoothManifold r .euclidean (intrinsicBoundary G)}
    (q : Orientation G) (qF : Orientation F)
    (hf : IsFaceOrientation rfl G F Subtype.val
      (fun x => Specs.Geo06.OutwardFirstOrientation.OutwardVelocity G x.val) q qF.val) :
    IsInducedOrientation q qF := by
  intro x L hL v hv η
  exact hf x L hL v
    ((Geo06.FiberStokesBoundaryGeometry.outwardVelocity_iff_isOutward G x v).mpr hv) η

/-- Re-express the product of the base with the boundary fiber using the
intrinsic boundary of the central bulk fiber. -/
private theorem reparametrize_boundary_product
    {n d e l : ℕ} {a b c : ModelKind} {U X Y : Type u}
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold n a U) (hR : intrinsicBoundary R = ∅)
    (F : SmoothManifold d .euclidean X) (D : SmoothManifold e b Y)
    (PD : SmoothManifold l c (U × Y)) (hPD : ProductMapProperty.{u,u,u} R D PD)
    (g : X ≃ Y) (hg : IsSmoothMap F D g) (hgi : IsSmoothMap D F g.symm) :
    ∃ Q : SmoothManifold (n + d) .euclidean (U × X),
      ProductMapProperty.{u,u,u} R F Q ∧
      ∃ J : Diffeomorph Q.smoothStructure.val PD.smoothStructure.val,
        ∀ z, J.toEquiv z = (z.1, g z.2) := by
  have hF := Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean F
  obtain ⟨_, _, _, _, _, _, _, Q, _, _, _, hQ⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_boundaryless.{u,u,u} R F hR hF
  let J := (Equiv.refl U).prodCongr g
  have hJ : IsSmoothMap Q PD J :=
    (hPD.2.2 Q J).mpr ⟨hQ.1, chart_smooth_comp (f := Prod.snd) (g := g) hQ.2.1 hg⟩
  have hJi : IsSmoothMap PD Q J.symm :=
    (hQ.2.2 PD J.symm).mpr ⟨hPD.1, chart_smooth_comp (f := Prod.snd) (g := g.symm) hPD.2.1 hgi⟩
  exact ⟨Q, hQ, ⟨J, hJ, hJi⟩, fun _ => rfl⟩

open private exterior_ray_map_trans from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

private theorem exterior_equiv_refl
    {X : Type u} [AddCommGroup X] [Module ℝ X] (d : ℕ) :
    exteriorEquiv d (LinearEquiv.refl ℝ X) =
      LinearEquiv.refl ℝ (⋀[ℝ]^d X) := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorPower.map_id

private theorem ray_transport_of_eq_id
    {d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (A : SmoothManifold d a X) (q : RayField A) {f : X → X}
    (hf : IsSmoothMap A A f) (he : f = id)
    (L : ∀ x, TangentSpace A x ≃ₗ[ℝ] TangentSpace A (f x))
    (hL : ∀ x, IsDifferential A A f x (L x).toLinearMap) (x : X) :
    Module.Ray.map
      (exteriorEquiv (E := TangentSpace A x) (F := TangentSpace A (f x)) d (L x))
      (q x) = q (f x) := by
  subst f
  have hId := (Geo06.TangentDifferential.differential_id_eq A x).choose_spec
  have hEq : L x = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.toLinearMap_injective
    exact ((Geo06.TangentDifferential.differential_exists A A id hf x).unique (hL x)
      (Geo06.TangentDifferential.differential_spec A A id hf x)).trans hId
  simp only [hEq, exterior_equiv_refl, Module.Ray.map_refl, Equiv.refl_apply, id_eq]

private theorem exterior_ray_map_of_positive_iff
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (d : ℕ) (L : X ≃ₗ[ℝ] Y) (r : Module.Ray ℝ (⋀[ℝ]^d X)) (s : Module.Ray ℝ (⋀[ℝ]^d Y))
    (h : ∀ v : ⋀[ℝ]^d X,
      IsPositive r v ↔ IsPositive s (exteriorPower.map d L.toLinearMap v)) :
    Module.Ray.map (exteriorEquiv d L) r = s := by
  apply SmoothManifolds.BoundaryOrientations.ray_ext_positive
  intro η
  obtain ⟨v, rfl⟩ := (exteriorEquiv d L).surjective η
  rw [SmoothManifolds.BoundaryOrientations.positive_map_iff]
  exact h v

set_option maxHeartbeats 200000 in
private theorem inverse_diffeomorphism_ray
    {d : ℕ} {a c : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold d a X} {C : SmoothManifold d c Y}
    (qA : RayField A) (qC : RayField C)
    (g : X ≃ Y) (hg : IsSmoothMap A C g) (hgi : IsSmoothMap C A g.symm)
    (L : ∀ x, TangentSpace A x ≃ₗ[ℝ] TangentSpace C (g x))
    (J : ∀ y, TangentSpace C y ≃ₗ[ℝ] TangentSpace A (g.symm y))
    (hL : ∀ x, IsDifferential A C g x (L x).toLinearMap)
    (hJ : ∀ y, IsDifferential C A g.symm y (J y).toLinearMap)
    (hLR : ∀ x, Module.Ray.map
      (exteriorEquiv (E := TangentSpace A x) (F := TangentSpace C (g x)) d (L x))
      (qA x) = qC (g x)) (y : Y) :
    Module.Ray.map
      (exteriorEquiv (E := TangentSpace C y) (F := TangentSpace A (g.symm y)) d (J y))
      (qC y) = qA (g.symm y) := by
  obtain ⟨x, rfl⟩ := g.surjective y
  let I (z : X) : TangentSpace A z ≃ₗ[ℝ] TangentSpace A (g.symm (g z)) := (L z).trans (J (g z))
  have hI (z : X) : IsDifferential A A (g.symm ∘ g) z (I z).toLinearMap :=
    Geo06.TangentDifferential.differential_comp A C A g g.symm hg hgi z
      (L z).toLinearMap (J (g z)).toLinearMap (hL z) (hJ (g z))
  have hII := ray_transport_of_eq_id A qA (chart_smooth_comp (f := g) (g := g.symm) hg hgi)
    (funext g.symm_apply_apply) I hI x
  let step (r : Module.Ray ℝ (⋀[ℝ]^d (TangentSpace C (g x)))) :=
    Module.Ray.map (exteriorEquiv (E := TangentSpace C (g x))
      (F := TangentSpace A (g.symm (g x))) d (J (g x))) r
  have htrans := @exterior_ray_map_trans (TangentSpace A x) (TangentSpace C (g x))
    (TangentSpace A (g.symm (g x))) _ _ _ _ _ _ d (L x) (J (g x)) (qA x)
  exact (congrArg step (hLR x).symm).trans (htrans.symm.trans hII)

set_option maxHeartbeats 300000 in
/-- A change of parameter on a slice preserves its ray compatibility when
the tangent and exterior maps of that change preserve the specified rays. -/
private theorem reparametrize_slice_ray_same_rank
    {m n : ℕ} {a b c : ModelKind} {E B X Y : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V)
    {A : SmoothManifold (m - n) a X} {C : SmoothManifold (m - n) c Y}
    (qA : RayField A) (qC : RayField C) {f : X → E}
    (hf : Specs.Geo06.FiberStokesBoundaryGeometry.CarriesVerticalRay qA o f)
    (g : X ≃ Y) (hg : IsSmoothMap A C g) (hgi : IsSmoothMap C A g.symm)
    (hRay : ∀ x (η : ⋀[ℝ]^(m - n) (TangentSpace A x)),
      IsPositive (qA x) η ↔ IsPositive (qC (g x))
        (exteriorPower.map (m - n) (differentialValue A C g hg x) η)) :
    ∃ hfg : IsSmoothMap C S (f ∘ g.symm), ∀ y : Y,
      ∃ W : TangentSpace C y ≃ₗ[ℝ] verticalSpace S T p hp ((f ∘ g.symm) y),
        (∀ w, (W w).val = differentialValue C S (f ∘ g.symm) hfg y w) ∧
        Module.Ray.map (exteriorEquiv (E := TangentSpace C y)
          (F := ↥(verticalSpace S T p hp ((f ∘ g.symm) y))) (m - n) W)
          (qC y) = o.val ((f ∘ g.symm) y) := by
  let hfs : IsSmoothMap A S f := hf.choose
  have hfL := hf.choose_spec
  let D : Diffeomorph A.smoothStructure.val C.smoothStructure.val := ⟨g, hg, hgi⟩
  let hLex := Geo06.TangentDifferential.differential_diffeomorph A C D
  let L (x : X) : TangentSpace A x ≃ₗ[ℝ] TangentSpace C (g x) := (hLex x).choose
  have hL (x : X) : IsDifferential A C g x (L x).toLinearMap := (hLex x).choose_spec
  have hLval (x : X) : (L x).toLinearMap = differentialValue A C g hg x :=
    (Geo06.TangentDifferential.differential_exists A C g hg x).unique
      (hL x) (Geo06.TangentDifferential.differential_spec A C g hg x)
  have hLR (x : X) :
      Module.Ray.map (exteriorEquiv (m - n) (L x)) (qA x) = qC (g x) := by
    apply exterior_ray_map_of_positive_iff
    intro ξ
    have hm := congrArg (fun D : TangentSpace A x →ₗ[ℝ] TangentSpace C (g x) =>
      exteriorPower.map (M := TangentSpace A x) (N := TangentSpace C (g x)) (m - n) D)
      (hLval x)
    have hξη := LinearMap.congr_fun hm ξ
    exact (hRay x ξ).trans (iff_of_eq (congrArg (IsPositive (qC (g x))) hξη.symm))
  let D' : Diffeomorph C.smoothStructure.val A.smoothStructure.val := ⟨g.symm, hgi, hg⟩
  let hJex := Geo06.TangentDifferential.differential_diffeomorph C A D'
  let J (y : Y) : TangentSpace C y ≃ₗ[ℝ] TangentSpace A (g.symm y) := (hJex y).choose
  have hJ (y : Y) : IsDifferential C A g.symm y (J y).toLinearMap := (hJex y).choose_spec
  have hfg := chart_smooth_comp (f := g.symm) (g := f) hgi hfs
  refine ⟨hfg, ?_⟩
  intro y
  let x := g.symm y
  let W : TangentSpace A x ≃ₗ[ℝ] verticalSpace S T p hp (f x) := (hfL x).choose
  have hW := (hfL x).choose_spec.1
  have hWR := (hfL x).choose_spec.2
  refine ⟨(J y).trans W, ?_, ?_⟩
  · intro v
    have hJval : (J y).toLinearMap = differentialValue C A g.symm hgi y :=
      (Geo06.TangentDifferential.differential_exists C A g.symm hgi y).unique
        (hJ y) (Geo06.TangentDifferential.differential_spec C A g.symm hgi y)
    have hcomp := (Geo06.TangentDifferential.differential_comp_eq C A S g.symm f hgi hfs y).choose_spec
    calc
      (((J y).trans W) v).val = differentialValue A S f hfs x (J y v) := hW _
      _ = differentialValue A S f hfs x (differentialValue C A g.symm hgi y v) :=
        congrArg (differentialValue A S f hfs x) (LinearMap.congr_fun hJval v)
      _ = differentialValue C S (f ∘ g.symm) hfg y v :=
        LinearMap.congr_fun hcomp.symm v
  · have hRayJ := inverse_diffeomorphism_ray qA qC g hg hgi L J hL hJ hLR y
    let step (r : Module.Ray ℝ (⋀[ℝ]^(m - n) (TangentSpace A x))) :=
      Module.Ray.map (exteriorEquiv (m - n) W) r
    have hTrans := @exterior_ray_map_trans
      (TangentSpace C y) (TangentSpace A x) ↥(verticalSpace S T p hp (f x)) _ _ _ _ _ _
      (m - n) (J y) W (qC y)
    exact hTrans.trans ((congrArg step hRayJ).trans hWR)

private theorem reparametrize_slice_ray
    {m n d : ℕ} {a b c : ModelKind} {E B X Y : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V)
    {A : SmoothManifold (m - n) a X} {C : SmoothManifold d c Y}
    (hDim : m - n = d) (qA : RayField A) (qC : RayField C) {f : X → E}
    (hf : Specs.Geo06.FiberStokesBoundaryGeometry.CarriesVerticalRay qA o f)
    (g : X ≃ Y) (hg : IsSmoothMap A C g) (hgi : IsSmoothMap C A g.symm)
    (hRay : ∀ x (η : ⋀[ℝ]^(m - n) (TangentSpace A x)),
      IsPositive (qA x) η ↔ IsPositive (qC (g x))
        (castExterior hDim (exteriorPower.map (m - n) (differentialValue A C g hg x) η))) :
    ∃ hfg : IsSmoothMap C S (f ∘ g.symm), ∀ y : Y,
      ∃ W : TangentSpace C y ≃ₗ[ℝ] verticalSpace S T p hp ((f ∘ g.symm) y),
        (∀ w, (W w).val = differentialValue C S (f ∘ g.symm) hfg y w) ∧
        Module.Ray.map (exteriorEquiv (E := TangentSpace C y)
          (F := ↥(verticalSpace S T p hp ((f ∘ g.symm) y))) (m - n) W)
          (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j (TangentSpace C y))) hDim.symm)
            (qC y)) = o.val ((f ∘ g.symm) y) := by
  subst d
  exact reparametrize_slice_ray_same_rank o qA qC hf g hg hgi hRay

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.DifferentialData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.BundleData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FiberStokesProductCalculus (IsSecondFactorOrientation)
open Specs.Geo06.FiberStokesLocalTransport (PreservesFiberRays IsOpenRestriction)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Geo06.ProductOrientations (coordinateRayTransport_locallyConstant determinantRay_conjugate)
open Set Filter
open scoped Topology Classical
open private continuousCoordinateDerivative eventually_eq_of_openSubtype
  continuousInverseDeterminant
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
open private chartFiberDiffeomorph chart_maps_vertical from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
open private differentialConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

private theorem projectionKernelEquiv
    {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {R : SmoothManifold n a U} {Q : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    (hm : m = n + r) (hP : ProductMapProperty.{u,u,u} R Q P) (z : U × K) :
    ∃ A : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace Q z.2,
      ∀ w, A w = differentialValue P Q Prod.snd hP.2.1 z w.val := by
  subst m
  obtain ⟨E, hE⟩ := productSplitting R Q P hP z
  have hfst := (Geo06.TangentDifferential.differential_exists P R Prod.fst hP.1 z).unique
    (Geo06.TangentDifferential.differential_spec P R Prod.fst hP.1 z) hE.1
  have hsnd := (Geo06.TangentDifferential.differential_exists P Q Prod.snd hP.2.1 z).unique
    (Geo06.TangentDifferential.differential_spec P Q Prod.snd hP.2.1 z) hE.2
  let F := (differentialValue P Q Prod.snd hP.2.1 z).comp
    (verticalSpace P R Prod.fst hP.1 z).subtype
  have hF : Function.Bijective F := by
    constructor
    · intro v w h
      apply Subtype.ext
      apply E.injective
      apply Prod.ext
      · have hv : (E v.val).1 = 0 := by
          change ((LinearMap.fst ℝ _ _).comp E.toLinearMap) v.val = 0
          rw [← hfst]
          exact v.property
        have hw : (E w.val).1 = 0 := by
          change ((LinearMap.fst ℝ _ _).comp E.toLinearMap) w.val = 0
          rw [← hfst]
          exact w.property
        exact hv.trans hw.symm
      · change ((LinearMap.snd ℝ _ _).comp E.toLinearMap) v.val =
          ((LinearMap.snd ℝ _ _).comp E.toLinearMap) w.val
        rw [← hsnd]
        exact h
    · intro w
      let v := E.symm (0, w)
      have hv : v ∈ verticalSpace P R Prod.fst hP.1 z := by
        change differentialValue P R Prod.fst hP.1 z v = 0
        rw [hfst]
        change (E (E.symm (0,w))).1 = 0
        rw [E.apply_symm_apply]
      refine ⟨⟨v,hv⟩, ?_⟩
      change differentialValue P Q Prod.snd hP.2.1 z v = w
      rw [hsnd]
      change (E (E.symm (0,w))).2 = w
      rw [E.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective F hF, fun _ => rfl⟩

set_option maxHeartbeats 110000 in
set_option backward.isDefEq.respectTransparency false in
private theorem verticalOrientationOfDifferential
    {m n : ℕ} {a b c : ModelKind} {X Y K : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {p : X → Y} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (F : SmoothManifold (m - n) c K) (g : X → K) (hg : IsSmoothMap S F g)
    (hgc : Continuous g) (q : Orientation F) (J : FiberCoordinates F)
    (A : ∀ x, ↥(verticalSpace S T p hp x) ≃ₗ[ℝ] TangentSpace F (g x))
    (hA : ∀ x v, A x v = differentialValue S F g hg x v.val) :
    ∃ o : VerticalOrientation V, ∀ x,
      o.val x = Module.Ray.map (determinantMap (m - n) (A x).symm) (q.val (g x)) := by
  classical
  let s := m - n
  let o x := Module.Ray.map (determinantMap s (A x).symm) (q.val (g x))
  refine ⟨⟨o, ?_⟩, fun _ => rfl⟩
  · let := V.space.topology
    let := V.source.realization.space.topology
    let B := V.space.bundle
    let C := V.source.realization.space.bundle
    let K₀ := V.source.tangent.fiberCoordinates
    intro i
    let rho (x : B.baseSet i) :=
      Module.Ray.map (determinantMap s (B.fiberCoordinates i x.val x.property)) (o x.val)
    change IsLocallyConstant rho
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨c₀, hc₀, hcx⟩ := S.smoothStructure.property.1.1 x.val
    obtain ⟨d, hd, hdx⟩ := F.smoothStructure.property.1.1 (g x.val)
    obtain ⟨O, hO, hxO, hs, ht, M, hM, hM_apply⟩ :=
      continuousCoordinateDerivative S F g hg (differentialValue S F g hg)
        (Geo06.TangentDifferential.differential_spec S F g hg)
        K₀ J c₀ d hc₀ hd x.val hcx hdx
    let O' := (Subtype.val : B.baseSet i → X) ⁻¹' O
    have hO' : IsOpen O' := hO.preimage continuous_subtype_val
    let j : TangentIndex S := ⟨c₀, hc₀⟩
    let H := SmoothManifolds.ConstantRankBundles.morphismMatrix B C V.inclusion i j
    let ι (y : O') : O := ⟨y.val.val, y.property⟩
    have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hH : Continuous (fun y : O' => H y.val.val) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hyC : y.val.val ∈ C.baseSet j :=
        (V.source.realization.baseSet j).symm ▸ hs y.property
      have h := (SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt B C V.inclusion
        i j y.val.val y.val.property hyC).1
      exact h.comp (f := fun y : O' => y.val.val) (x := y)
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    let U₀ (y : O') := B.fiberCoordinates i y.val.val y.val.property
    let Z (y : O') := J.equiv d hd (g y.val.val) (ht y.property)
    let N (y : O') := (U₀ y).symm.trans ((A y.val.val).trans (Z y))
    have hN (y : O') : (N y).toLinearMap = ((M (ι y)).comp (H y.val.val)).toLinearMap := by
      apply LinearMap.ext
      intro v
      let w := (U₀ y).symm v
      have hyC : y.val.val ∈ C.baseSet j :=
        (V.source.realization.baseSet j).symm ▸ hs y.property
      have hMatrix : H y.val.val v =
          C.fiberCoordinates j y.val.val hyC (V.inclusion.linearMap y.val.val w) :=
        SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B C V.inclusion
          i j y.val.val y.val.property hyC v
      have hIncl : V.inclusion.linearMap y.val.val w = w.val :=
        LinearMap.congr_fun (V.inclusion_eq y.val.val) w
      have hCoord : C.fiberCoordinates j y.val.val hyC w.val =
          K₀.equiv c₀ hc₀ y.val.val (hs y.property) w.val :=
        V.source.realization.coordinates j y.val.val (hs y.property) w.val
      have hHv : H y.val.val v = K₀.equiv c₀ hc₀ y.val.val (hs y.property) w.val :=
        hMatrix.trans ((congrArg (fun v => C.fiberCoordinates j y.val.val hyC v) hIncl).trans hCoord)
      change Z y (A y.val.val w) = M (ι y) (H y.val.val v)
      exact (congrArg (fun t => Z y t) (hA y.val.val w)).trans
        ((hM_apply (ι y) w.val).trans (congrArg (fun v => M (ι y) v) hHv.symm))
    have hdet : Continuous (fun y => (N y).toLinearMap.det) := by
      simp_rw [hN]
      exact ContinuousLinearMap.continuous_det.comp ((hM.comp hι).clm_comp hH)
    have hinv := continuousInverseDeterminant N hdet
    let sigma (y : O') :=
      Module.Ray.map (determinantMap s (Z y)) (q.val (g y.val.val))
    have hσ : IsLocallyConstant sigma :=
      (q.property J d hd).comp_continuous
        (f := fun y : O' => (⟨g y.val.val, ht y.property⟩ : d.source))
        ((hgc.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    have hloc := coordinateRayTransport_locallyConstant
      (fun y => (N y).symm) hinv sigma hσ
    have heq (y : O') :
        Module.Ray.map (determinantMap s (N y).symm) (sigma y) = rho y.val := by
      let W := (Z y).symm.trans ((A y.val.val).symm.trans (U₀ y))
      have hW : (N y).symm = W := LinearEquiv.ext (fun _ => rfl)
      have hconj := @Geo06.ProductOrientations.determinantRay_conjugate.{u}
        (TangentSpace F (g y.val.val)) ↥(verticalSpace S T p hp y.val.val)
        inferInstance inferInstance inferInstance inferInstance s
        (Z y) (U₀ y) (A y.val.val).symm (q.val (g y.val.val))
      have he : Module.Ray.map (determinantMap s (N y).symm) (sigma y) =
          Module.Ray.map (determinantMap s W) (sigma y) :=
        congrArg (fun e : Euclidean s ≃ₗ[ℝ] Euclidean s =>
          Module.Ray.map (determinantMap s e) (sigma y)) hW
      exact he.trans hconj.symm
    have hloc' : IsLocallyConstant (fun y : O' => rho y.val) :=
      Eq.mp (congrArg (fun f : O' → Module.Ray ℝ (⋀[ℝ]^s (Euclidean s)) =>
        IsLocallyConstant f) (funext heq)) hloc
    exact eventually_eq_of_openSubtype (f := rho) hO' (show x ∈ O' from hxO) hloc'

private theorem verticalRayFromProjection_continuous
    {m n : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [hK : TopologicalSpace K]
    {R : SmoothManifold n a U} {Q : SmoothManifold (m - n) b K}
    {P : SmoothManifold m c (U × K)} {hf : IsSmoothMap P R Prod.fst}
    (V : VerticalTangentBundle P R Prod.fst hf)
    (hg : IsSmoothMap P Q Prod.snd)
    (A : ∀ z : U × K, ↥(verticalSpace P R Prod.fst hf z) ≃ₗ[ℝ] TangentSpace Q z.2)
    (hA : ∀ z w, A z w = differentialValue P Q Prod.snd hg z w.val)
    (o : Orientation Q) :
    ∃ q : VerticalOrientation V,
      ∀ z, q.val z = Module.Ray.map (exteriorEquiv (m - n) (A z).symm) (o.val z.2) := by
  let J : FiberCoordinates Q := Classical.choice
    (@Geo06.TangentBundleStructure.fiberCoordinates_exists (m - n) b K hK Q)
  exact verticalOrientationOfDifferential Q Prod.snd hg continuous_snd o J A hA

private theorem projectionOrientationInRank
    {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {R : SmoothManifold n a U} {Q : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    (hP : ProductMapProperty.{u,u,u} R Q P) (hm : m = n + r)
    (hr : m - n = r)
    (V : VerticalTangentBundle P R Prod.fst hP.1) (o : Orientation Q) :
    ∃ q : VerticalOrientation V,
      ∀ z, ∃ A : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace Q z.2,
        (∀ w, A w = differentialValue P Q Prod.snd hP.2.1 z w.val) ∧
        Module.Ray.map (exteriorEquiv r A)
          (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace P R Prod.fst hP.1 z)))
            hr) (q.val z)) = o.val z.2 := by
  subst r
  let A (z : U × K) : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace Q z.2 :=
    (projectionKernelEquiv hm hP z).choose
  have hA (z : U × K) (w : ↥(verticalSpace P R Prod.fst hP.1 z)) :
      A z w = differentialValue P Q Prod.snd hP.2.1 z w.val :=
    (projectionKernelEquiv hm hP z).choose_spec w
  have hex := verticalRayFromProjection_continuous V hP.2.1 A hA o
  let q : VerticalOrientation V := hex.choose
  have hq := hex.choose_spec
  refine ⟨q, fun z => ⟨A z, hA z, ?_⟩⟩
  change Module.Ray.map (exteriorEquiv (m - n) (A z)) (q.val z) = o.val z.2
  rw [hq z, ← exterior_ray_map_trans, LinearEquiv.symm_trans_self]
  have hId : exteriorEquiv (m - n) (LinearEquiv.refl ℝ (TangentSpace Q z.2)) =
      LinearEquiv.refl ℝ (⋀[ℝ]^(m - n) (TangentSpace Q z.2)) := by
    apply LinearEquiv.toLinearMap_injective
    exact exteriorPower.map_id
  rw [hId, Module.Ray.map_refl]
  rfl

private theorem exteriorRayInverse
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (r : ℕ) (A : X ≃ₗ[ℝ] Y) (ρ : Module.Ray ℝ (⋀[ℝ]^r Y)) :
    Module.Ray.map (exteriorEquiv r A) (Module.Ray.map (exteriorEquiv r A.symm) ρ) = ρ := by
  rw [← exterior_ray_map_trans, LinearEquiv.symm_trans_self]
  have hId : exteriorEquiv r (LinearEquiv.refl ℝ Y) = LinearEquiv.refl ℝ (⋀[ℝ]^r Y) := by
    apply LinearEquiv.toLinearMap_injective
    exact exteriorPower.map_id
  rw [hId, Module.Ray.map_refl]
  rfl

private theorem productSliceInverse
    {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {R : SmoothManifold n a U} {Q : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    (hP : ProductMapProperty.{u,u,u} R Q P) (x : U) (z : K)
    (hi : IsSmoothMap Q P (fun t => (x, t)))
    (A : ↥(verticalSpace P R Prod.fst hP.1 (x,z)) ≃ₗ[ℝ] TangentSpace Q z)
    (hA : ∀ w, A w = differentialValue P Q Prod.snd hP.2.1 (x,z) w.val)
    (w : ↥(verticalSpace P R Prod.fst hP.1 (x,z))) :
    differentialValue Q P (fun t => (x,t)) hi z (A w) = w.val := by
  let ι : K → U × K := fun t => (x,t)
  let dι := differentialValue Q P ι hi z
  obtain ⟨hf, hdf⟩ := Geo06.TangentDifferential.differential_comp_eq
    Q P R ι Prod.fst hi hP.1 z
  have hc : differentialValue Q R (Prod.fst ∘ ι) hf z = 0 :=
    differentialConstant Geo06.TangentDifferential.differential_germ_formula Q R x z hf
  have hv : dι (A w) ∈ verticalSpace P R Prod.fst hP.1 (x,z) := by
    change ((differentialValue P R Prod.fst hP.1 (x,z)).comp dι) (A w) = 0
    rw [← hdf, hc]
    rfl
  let v : ↥(verticalSpace P R Prod.fst hP.1 (x,z)) := ⟨dι (A w),hv⟩
  obtain ⟨hs, hds⟩ := Geo06.TangentDifferential.differential_comp_eq
    Q P Q ι Prod.snd hi hP.2.1 z
  have hdi : differentialValue Q Q (Prod.snd ∘ ι) hs z = LinearMap.id := by
    obtain ⟨_, h⟩ := Geo06.TangentDifferential.differential_id_eq Q z
    exact h
  have h : A v = A w := by
    rw [hA v]
    change ((differentialValue P Q Prod.snd hP.2.1 (x,z)).comp dι) (A w) = A w
    rw [← hds, hdi]
    rfl
  exact congrArg Subtype.val (A.injective h)

private theorem diffeomorphEqOfApply
    {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    {e f : Diffeomorph S.smoothStructure.val T.smoothStructure.val}
    (h : ∀ x, e.toEquiv x = f.toEquiv x) : e = f := by
  have h' : e.toEquiv = f.toEquiv := Equiv.ext h
  cases e
  cases f
  cases h'
  rfl

private theorem exteriorRayTransfer
    {X Y Z X' Y' : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X'] [Module ℝ X']
    [AddCommGroup Y'] [Module ℝ Y']
    (r : ℕ) (D : X ≃ₗ[ℝ] Y) (A : Y ≃ₗ[ℝ] X') (J : X' ≃ₗ[ℝ] Y')
    (L : X ≃ₗ[ℝ] Z) (C : Z ≃ₗ[ℝ] Y')
    (hlin : (D.trans A).trans J = L.trans C)
    (α : Module.Ray ℝ (⋀[ℝ]^r Y)) (β : Module.Ray ℝ (⋀[ℝ]^r X'))
    (γ : Module.Ray ℝ (⋀[ℝ]^r Y'))
    (hA : Module.Ray.map (exteriorEquiv r A) α = β)
    (hJ : Module.Ray.map (exteriorEquiv r J) β = γ) :
    Module.Ray.map (exteriorEquiv r L) (Module.Ray.map (exteriorEquiv r D.symm) α) =
      Module.Ray.map (exteriorEquiv r C.symm) γ := by
  apply (Module.Ray.map (exteriorEquiv r C)).injective
  rw [← exterior_ray_map_trans, ← hlin, exterior_ray_map_trans, exterior_ray_map_trans,
    exteriorRayInverse, exteriorRayInverse, hA, hJ]

set_option maxHeartbeats 800000 in
private theorem projectionChart_preservesFiberRays
    {m n : ℕ} {a b c d : ModelKind} {E B K : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {W : Set B} {R : SmoothManifold n b W}
    {Q : SmoothManifold (m - n) d K} {P : SmoothManifold m c (W × K)}
    (hP : ProductMapProperty.{u,u,u} R Q P)
    {VP : VerticalTangentBundle P R Prod.fst hP.1}
    (o : VerticalOrientation V) (oP : VerticalOrientation VP) (oK : Orientation Q)
    (hori : ∀ z, ∃ A : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace Q z.2,
      (∀ w, A w = differentialValue P Q Prod.snd hP.2.1 z w.val) ∧
      Module.Ray.map (exteriorEquiv (m - n) A) (oP.val z) = oK.val z.2)
    {hAS : IsOpen (p ⁻¹' W)} {S' : SmoothManifold m a (p ⁻¹' W)}
    (hS' : IsOpenRestriction S hAS S')
    (e : Diffeomorph P.smoothStructure.val S'.smoothStructure.val)
    (hF : IsSmoothMap P S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ z, p (e.toEquiv z).val = z.1.val)
    (hslices : ∀ x : W, ∃ hs : IsSmoothMap Q S (fun z => (e.toEquiv (x,z)).val),
      ∀ z, ∃ L : TangentSpace Q z ≃ₗ[ℝ] verticalSpace S T p hp (e.toEquiv (x,z)).val,
        (∀ w, (L w).val = differentialValue Q S (fun t => (e.toEquiv (x,t)).val) hs z w) ∧
        Module.Ray.map (exteriorEquiv (m - n) L) (oK.val z) = o.val (e.toEquiv (x,z)).val) :
    PreservesFiberRays o oP (Subtype.val ∘ e.toEquiv) := by
  intro y G GP e' he'
  let e₀ := chartFiberDiffeomorph hS' e hF hover y G GP
  have he : e' = e₀ := diffeomorphEqOfApply (S := GP.manifold) (T := G.manifold)
    (fun t => Subtype.ext (he' t))
  subst e'
  intro z L hL
  let x := z.val.1
  let t := z.val.2
  let F : W × K → E := Subtype.val ∘ e.toEquiv
  let ι : K → W × K := fun s => (x,s)
  have hi : IsSmoothMap Q P ι :=
    (hP.2.2 Q ι).mpr ⟨smooth_const Q R x,
      SmoothManifolds.manifoldContDiff_id _ _ Q.smoothStructure.property.1⟩
  let A : ↥(verticalSpace P R Prod.fst hP.1 z.val) ≃ₗ[ℝ] TangentSpace Q t :=
    (hori z.val).choose
  have hAdata := (hori z.val).choose_spec
  have hJall := (hslices x).choose_spec
  let J : TangentSpace Q t ≃ₗ[ℝ] verticalSpace S T p hp (e₀.toEquiv z).val := by
    change TangentSpace Q t ≃ₗ[ℝ] verticalSpace S T p hp (e.toEquiv z.val).val
    exact (hJall t).choose
  have hJdata := (hJall t).choose_spec
  have hcomp := (Geo06.TangentDifferential.differential_comp_eq Q P S ι F hi hF t).choose_spec
  have hj (v : TangentSpace Q t) :
      (J v).val = differentialValue P S F hF z.val
        (differentialValue Q P ι hi t v) :=
    (hJdata.1 v).trans (LinearMap.congr_fun hcomp v)
  let D := GP.tangent.equiv z
  let C := G.tangent.equiv (e₀.toEquiv z)
  have hlin : (D.trans A).trans J = L.trans C := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change (J (A (D v))).val = (C (L v)).val
    have hSlice := productSliceInverse hP x t hi A hAdata.1 (D v)
    have hChart := chart_maps_vertical G GP hS' e hF hover z L hL v
    exact (hj (A (D v))).trans
      ((congrArg (differentialValue P S F hF z.val) hSlice).trans hChart)
  have hresult := @exteriorRayTransfer
    (TangentSpace GP.manifold z) (↥(verticalSpace P R Prod.fst hP.1 z.val))
    (TangentSpace G.manifold (e₀.toEquiv z)) (TangentSpace Q t)
    (↥(verticalSpace S T p hp (e₀.toEquiv z).val))
    _ _ _ _ _ _ _ _ _ _ (m - n) D A J L C hlin
    (oP.val z.val) (oK.val t) (o.val (e₀.toEquiv z).val) hAdata.2 hJdata.2
  exact hresult

private theorem projectionChart_preservesFiberRaysInRank
    {m n r : ℕ} {a b c d : ModelKind} {E B K : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {W : Set B} {R : SmoothManifold n b W}
    {Q : SmoothManifold r d K} {P : SmoothManifold m c (W × K)}
    (hP : ProductMapProperty.{u,u,u} R Q P) (hr : m - n = r)
    {VP : VerticalTangentBundle P R Prod.fst hP.1}
    (o : VerticalOrientation V) (oP : VerticalOrientation VP) (oK : Orientation Q)
    (hori : ∀ z, ∃ A : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace Q z.2,
      (∀ w, A w = differentialValue P Q Prod.snd hP.2.1 z w.val) ∧
      Module.Ray.map (exteriorEquiv r A)
        (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace P R Prod.fst hP.1 z)))
          hr) (oP.val z)) = oK.val z.2)
    {hAS : IsOpen (p ⁻¹' W)} {S' : SmoothManifold m a (p ⁻¹' W)}
    (hS' : IsOpenRestriction S hAS S')
    (e : Diffeomorph P.smoothStructure.val S'.smoothStructure.val)
    (hF : IsSmoothMap P S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ z, p (e.toEquiv z).val = z.1.val)
    (hslices : ∀ x : W, ∃ hs : IsSmoothMap Q S (fun z => (e.toEquiv (x,z)).val),
      ∀ z, ∃ L : TangentSpace Q z ≃ₗ[ℝ] verticalSpace S T p hp (e.toEquiv (x,z)).val,
        (∀ w, (L w).val = differentialValue Q S (fun t => (e.toEquiv (x,t)).val) hs z w) ∧
        Module.Ray.map (exteriorEquiv (m - n) L)
          (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j (TangentSpace Q z))) hr.symm)
            (oK.val z)) = o.val (e.toEquiv (x,z)).val) :
    PreservesFiberRays o oP (Subtype.val ∘ e.toEquiv) := by
  subst r
  exact projectionChart_preservesFiberRays hP o oP oK hori hS' e hF hover hslices

open private rightBoundary rightBoundaryIdentification from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation

private theorem retag_product_chart
    {n d m l : ℕ} {a b c k : ModelKind} {U K X : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [TopologicalSpace X]
    {R : SmoothManifold n a U} {G : SmoothManifold d b K} {S : SmoothManifold m c X}
    (hm : l = m) (P : SmoothManifold l k (U × K)) (hP : ProductMapProperty.{u,u,u} R G P)
    (e : Diffeomorph P.smoothStructure.val S.smoothStructure.val) :
    ∃ Q : SmoothManifold m k (U × K), ProductMapProperty.{u,u,u} R G Q ∧
      ∃ f : Diffeomorph Q.smoothStructure.val S.smoothStructure.val, f.toEquiv = e.toEquiv := by
  subst l
  exact ⟨P, hP, e, rfl⟩

private theorem product_inclusion_smooth
    {n d e m m' : ℕ} {a b c c' : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {R : SmoothManifold n a U} {G : SmoothManifold d b K}
    {F : SmoothManifold e .euclidean (intrinsicBoundary G)}
    {P : SmoothManifold m c (U × K)} {Q : SmoothManifold m' c' (U × intrinsicBoundary G)}
    (hP : ProductMapProperty.{u,u,u} R G P) (hQ : ProductMapProperty.{u,u,u} R F Q)
    (hF : IsSmoothMap F G Subtype.val) :
    IsSmoothMap Q P (fun z => (z.1, z.2.val)) :=
  (hP.2.2 Q (fun z => (z.1, z.2.val))).mpr
    ⟨hQ.1, chart_smooth_comp (f := Prod.snd) (g := Subtype.val) hQ.2.1 hF⟩

private theorem product_stokes_in_dimensions
    (productStokes : Specs.Geo06.FiberStokesProductCalculus.product_stokesType.{u})
    {n d e m m' : ℕ} {a b c c' : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    (R : SmoothManifold n a U) (hR : intrinsicBoundary R = ∅)
    (G : SmoothManifold d b K) (F : SmoothManifold e .euclidean (intrinsicBoundary G))
    (hDim : e + 1 = d) (hFdim : e = d - 1)
    (hPdim : m = n + d) (hQdim : m' = n + e)
    (hF : IsNaturalBoundaryStructure G (hFdim ▸ F))
    (qG : Orientation G) (qF : Orientation F)
    (hFO : IsFaceOrientation hDim G F Subtype.val
      (fun x => Specs.Geo06.OutwardFirstOrientation.OutwardVelocity G x.val) qG qF.val)
    (P : SmoothManifold m c (U × K)) (Q : SmoothManifold m' c' (U × intrinsicBoundary G))
    (hP : ProductMapProperty.{u,u,u} R G P) (hQ : ProductMapProperty.{u,u,u} R F Q)
    (hι : IsSmoothMap Q P (fun z => (z.1, z.2.val)))
    (H : IsFiberSubmersion P R Prod.fst) (HD : IsFiberSubmersion Q R Prod.fst)
    {V : VerticalTangentBundle P R Prod.fst hP.1}
    {VD : VerticalTangentBundle Q R Prod.fst hQ.1}
    (o : VerticalOrientation V) (oD : VerticalOrientation VD)
    (ho : ∀ z : U × K, ∃ A : ↥(verticalSpace P R Prod.fst hP.1 z) ≃ₗ[ℝ] TangentSpace G z.2,
      (∀ w, A w = differentialValue P G Prod.snd hP.2.1 z w.val) ∧
      Module.Ray.map (exteriorEquiv d A)
        (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace P R Prod.fst hP.1 z)))
          (show m - n = d by omega)) (o.val z)) = qG.val z.2)
    (hoD : ∀ z : U × intrinsicBoundary G,
      ∃ A : ↥(verticalSpace Q R Prod.fst hQ.1 z) ≃ₗ[ℝ] TangentSpace F z.2,
      (∀ w, A w = differentialValue Q F Prod.snd hQ.2.1 z w.val) ∧
      Module.Ray.map (exteriorEquiv e A)
        (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace Q R Prod.fst hQ.1 z)))
          (show m' - n = e by omega)) (oD.val z)) = qF.val z.2)
    {k : ℕ} (ω : Field P k) (hω : IsRegularField V.source ⊤ k ω) :
    fiberIntegral o (exteriorDerivativeValue V.source k ω) =
      degreeAdd
        ((d_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω))
        (degreeSmul ((-1 : ℝ) ^ (((k : ℤ) - ((m - n : ℕ) : ℤ) + 1).toNat))
          ((show (k : ℤ) - ((m' - n : ℕ) : ℤ) =
              ((k + 1 : ℕ) : ℤ) - ((m - n : ℕ) : ℤ) by omega) ▸
            fiberIntegral oD (smoothPullbackValue Q P (fun z => (z.1, z.2.val)) hι ω))) := by
  subst m m' d
  have hPG := smoothProductOfMapProperty R G P hP
  have hQF := smoothProductOfMapProperty R F Q hQ
  have hFace := rightBoundaryIdentification R G F P Q hF hPG hQF
    (rightBoundary R G P hPG hR)
  have hOri := fiber_face_orientation_induced qG qF hFO
  have hdef : Specs.Geo06.FiberStokesProductCalculus.ProductPushforwardC1 o ω :=
    Geo06.FiberStokesProductCalculus.productPushforwardC1_of_smooth o
      (fun η hη C => Geo06.SmoothFiberIntegration.fiber_integral_smooth o H η hη C) ω hω
  exact productStokes R G F hF qG qF hOri P Q hPG hQF hFace hι H HD o oD ho hoD ω hω hdef

open private regular_smoothPullback from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
open private smooth_open_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary

private theorem boundaryless_open_restriction
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B]
    {T : SmoothManifold n b B} {U : Set B} (hU : IsOpen U) (R : SmoothManifold n b U)
    (hR : IsOpenRestriction T hU R) (hT : intrinsicBoundary T = ∅) :
    intrinsicBoundary R = ∅ := by
  obtain ⟨R', _, hR', _, hR'empty⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U hU
  unfold IsOpenRestriction at hR
  have h := hR.trans hR'.symm
  unfold intrinsicBoundary
  rw [h]
  change intrinsicBoundary R' = ∅
  rw [hR'empty, hT, preimage_empty]

set_option maxHeartbeats 650000 in
theorem fiber_stokes_conditional
    (boundary_exists : Specs.Geo06.FiberStokesBoundaryGeometry.oriented_boundary_existsFullType.{u})
    (boundary_identification : Specs.Geo06.FiberStokesBoundaryGeometry.boundary_fiber_identificationFullType.{u})
    (boundary_orientation : Specs.Geo06.FiberStokesBoundaryGeometry.boundary_fiber_orientationFullType.{u})
    (product_charts : Specs.Geo06.FiberStokesBoundaryGeometry.oriented_product_chartsFullType.{u})
    (productStokes : Specs.Geo06.FiberStokesProductCalculus.product_stokesType.{u}) :
    fiber_stokesType.{u} := by
  intro m n a b E B _ _ S T p hp V o H onto hr
  obtain ⟨D, hD, hpD, VD, oD, HD, hoD⟩ := boundary_exists o hr onto H
  let D₀ : OrientedBoundary o hr := ⟨D, hD, hpD, HD, VD, oD, hoD⟩
  refine ⟨D₀, ?_⟩
  intro k ω hω
  apply signed_local_eq
  intro y
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y
  obtain ⟨GD⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hpD HD VD y
  let : CompactSpace (fiber p y) := isCompact_iff_compactSpace.mp G.compact
  let : CompactSpace (intrinsicBoundary G.manifold) :=
    isCompact_iff_compactSpace.mp (SmoothManifolds.isClosed_intrinsicBoundary G.manifold).isCompact
  obtain ⟨F, hF⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists G.manifold
  let g := Specs.Geo06.FiberStokesBoundaryGeometry.boundaryFiberHomeomorphValue G
  obtain ⟨hg, hgi, _⟩ := boundary_identification hD G GD F hF
  obtain ⟨qG, qF, hg', hqG, hqF, hRay⟩ := boundary_orientation o hr hD oD hoD G GD F hF
  obtain ⟨U, hU, hy, hw, hwD, R, W, WD, _, _, hR, hW, hWD,
    c, cD, P₀, PD, hP₀, hPD, Φ₀, ΦD, hbase₀, _, _, hPair₀, hSl₀, hSlD⟩ :=
    product_charts o hr hD oD onto H HD hoD y G GD
  have hj := smooth_open_inclusion hR
  have hR₀ := boundaryless_open_restriction hU R hR H.base_boundary
  obtain ⟨P, hP, Φ, hΦ⟩ := retag_product_chart (show n + (m - n) = m by omega) P₀ hP₀ Φ₀
  obtain ⟨Q₀, hQ₀, J, hJ⟩ := reparametrize_boundary_product R hR₀ F GD.manifold PD hPD
    g.toEquiv.symm hgi hg
  let Ψ₀ : Diffeomorph Q₀.smoothStructure.val WD.smoothStructure.val :=
    ⟨J.toEquiv.trans ΦD.toEquiv,
      chart_smooth_comp (f := J.toEquiv) (g := ΦD.toEquiv) J.contDiff_toFun ΦD.contDiff_toFun,
      chart_smooth_comp (f := ΦD.toEquiv.symm) (g := J.toEquiv.symm)
        ΦD.contDiff_invFun J.contDiff_invFun⟩
  obtain ⟨Q, hQ, Ψ, hΨ⟩ :=
    retag_product_chart (show n + (m - n - 1) = m - 1 by omega) Q₀ hQ₀ Ψ₀
  have hbase (z : U × fiber p y) : p (Φ.toEquiv z).val = z.1.val := by
    rw [hΦ]
    exact hbase₀ z
  have hPair (z : U × intrinsicBoundary G.manifold) :
      (Ψ.toEquiv z).val.val = (Φ.toEquiv (z.1, z.2.val)).val := by
    rw [hΨ, hΦ]
    change (ΦD.toEquiv (J.toEquiv z)).val.val = _
    rw [hJ]
    have hpairs := hPair₀ (z.1, g.symm z.2)
    change _ = (Φ₀.toEquiv (z.1, (g (g.symm z.2)).val)).val at hpairs
    rw [g.apply_symm_apply] at hpairs
    exact hpairs
  have hbaseD (z : U × intrinsicBoundary G.manifold) :
      p (Ψ.toEquiv z).val.val = z.1.val :=
    (congrArg p (hPair z)).trans (hbase _)
  have hSl (x : U) : Specs.Geo06.FiberStokesBoundaryGeometry.CarriesVerticalRay
      qG.val o (fun z => (Φ.toEquiv (x,z)).val) := by
    rw [hqG, hΦ]
    exact hSl₀ x
  have hDimD : (m - 1) - n = m - n - 1 := by omega
  have hSlQ (x : U) := reparametrize_slice_ray oD hDimD (fiberRay GD oD) qF.val
    (hSlD x) g.toEquiv hg' hgi hRay
  have hHP := productProjectionSubmersionOfProperty R G.manifold P
    (show m = n + (m - n) by omega) hR₀ hP
  have hHQ := productProjectionSubmersionOfProperty R F Q
    (show m - 1 = n + (m - n - 1) by omega) hR₀ hQ
  obtain ⟨VP⟩ := Geo06.VerticalBundle.exists_verticalBundle P R Prod.fst hR₀ hP.1 hHP.submersion
  obtain ⟨VQ⟩ := Geo06.VerticalBundle.exists_verticalBundle Q R Prod.fst hR₀ hQ.1 hHQ.submersion
  obtain ⟨oP, hOP⟩ := projectionOrientationInRank hP (show m = n + (m - n) by omega) rfl VP qG
  obtain ⟨oQ, hOQ⟩ := projectionOrientationInRank hQ
    (show m - 1 = n + (m - n - 1) by omega) hDimD VQ qF
  let f : U × fiber p y → E := Subtype.val ∘ Φ.toEquiv
  have hf : IsSmoothMap P S f := chart_smooth_comp (f := Φ.toEquiv) (g := Subtype.val) Φ.contDiff_toFun (smooth_open_inclusion hW)
  let fD : U × intrinsicBoundary G.manifold → intrinsicBoundary S := Subtype.val ∘ Ψ.toEquiv
  have hfD : IsSmoothMap Q D fD := chart_smooth_comp (f := Ψ.toEquiv) (g := Subtype.val) Ψ.contDiff_toFun (smooth_open_inclusion hWD)
  have hChart : IsOrientedOpenFiberChart o oP f :=
    ⟨hbase, projectionChart_preservesFiberRays hP o oP qG hOP hW Φ hf hbase hSl,
      hw, W, hW, Φ, fun _ => rfl⟩
  have hChartD : IsOrientedOpenFiberChart oD oQ fD := by
    refine ⟨hbaseD, ?_, hwD, WD, hWD, Ψ, fun _ => rfl⟩
    apply projectionChart_preservesFiberRaysInRank hQ hDimD oD oQ qF hOQ hWD Ψ hfD hbaseD
    intro x
    have heq : (fun z : intrinsicBoundary G.manifold => (Ψ.toEquiv (x,z)).val) =
        (fun z => (ΦD.toEquiv (x,z)).val) ∘ g.toEquiv.symm := by
      funext z
      rw [hΨ]
      change (ΦD.toEquiv (J.toEquiv (x,z))).val = _
      rw [hJ]
      rfl
    let transports (s : intrinsicBoundary G.manifold → intrinsicBoundary S) : Prop :=
      ∃ hs : IsSmoothMap F D s, ∀ z,
        ∃ L : TangentSpace F z ≃ₗ[ℝ]
          verticalSpace D T (fun x => p x.val) hpD (s z),
          (∀ w, (L w).val = differentialValue F D s hs z w) ∧
          Module.Ray.map (exteriorEquiv (m - 1 - n) L)
            (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j (TangentSpace F z))) hDimD.symm)
              (qF.val z)) = oD.val (s z)
    exact (congrArg transports heq).mpr (hSlQ x)
  have hι := product_inclusion_smooth hP hQ hF.1
  have hωP : IsRegularField VP.source ⊤ k (smoothPullbackValue P S f hf ω) :=
    regular_smoothPullback hf ω hω
  have hProd := product_stokes_in_dimensions productStokes R hR₀ G.manifold F
    (by omega) rfl (by omega) (by omega) hF qG qF hqF P Q hP hQ hι hHP hHQ oP oQ hOP hOQ
    (smoothPullbackValue P S f hf ω) hωP
  have hpair := Geo06.FiberStokesLocalTransport.fiber_integral_local_pair hU hR hj
    G.manifold F hF P Q hP hQ D hD o oP oD oQ H hHP HD hHQ f hf fD hfD hChart hChartD
    hι hPair ω hω
  have hlocd := Geo06.FiberStokesLocalTransport.fiber_integral_local hU hR hj o oP H hHP
    f hf hChart (exteriorDerivativeValue V.source k ω)
    (rankZero_derivative_regular V.source ω hω)
  refine ⟨U, hU, hy, R, hR, hj, ?_⟩
  exact fiber_stokes_restrict o H D₀ hj oP hf ω hω _ hpair.1 hlocd hpair.2 hProd

theorem boundary_fiber_submersion : boundary_fiber_submersionType.{u} :=
  boundary_fiber_submersion_conditional Geo06.FiberStokesBoundaryGeometry.boundary_fiber_submersion

theorem fiber_stokes : fiber_stokesType.{u} :=
  fiber_stokes_conditional Geo06.FiberStokesBoundaryGeometry.oriented_boundary_exists
    Geo06.FiberStokesBoundaryGeometry.boundary_fiber_identification
    Geo06.FiberStokesBoundaryGeometry.boundary_fiber_orientation
    Geo06.FiberStokesBoundaryGeometry.oriented_product_charts
    Geo06.FiberStokesProductCalculus.product_stokes

theorem fiber_stokes_below_rank : fiber_stokes_below_rankType.{u} :=
  fiber_stokes_below_rank_conditional

theorem fiber_stokes_rank_zero : fiber_stokes_rank_zeroType.{u} :=
  fiber_stokes_rank_zero_conditional

theorem rank_zero_boundary_empty : rank_zero_boundary_emptyType.{u} :=
  rank_zero_boundary_empty_conditional

end Geo06.FiberIntegralStokes
