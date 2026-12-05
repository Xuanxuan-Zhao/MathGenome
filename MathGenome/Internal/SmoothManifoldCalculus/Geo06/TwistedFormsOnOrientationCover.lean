import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientationDoubleCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DensityLine
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Geo06.TwistedFormsOnOrientationCover

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationCoverData
  SmoothManifolds.CoveringData SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.FormPullbackData SmoothManifolds.MetricVolumeData
open SmoothManifolds.TangentBundleData (FiberCoordinates)
open Specs.Geo06.TwistedFormsOnOrientationCover
open Set Module
open scoped TensorProduct Topology
open private differential_unique from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

universe u v
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n a M}

abbrev orientationLine : orientationLineType.{u} := @orientationLineValue
abbrev twistedFiber : twistedFiberType.{u} := @twistedFiberValue
abbrev lift : liftType.{u} := @liftValue

theorem exists_cover : exists_coverType.{u} := by
  intro n a M _ S
  obtain ⟨_, _, T, _, hT, hlocal, _, _⟩ := Geo06.OrientationDoubleCover.construction S
  obtain ⟨E, hE, _⟩ := SmoothManifolds.OrientationProducts.local_differential T S
    (projection S) hlocal
  obtain ⟨o, ho, _⟩ := Geo06.OrientationDoubleCover.canonical_orientation S T hT
  exact ⟨⟨T, hT, E, hE⟩, o, ho⟩

private theorem projection_surjective (S : SmoothManifold n a M) :
    Function.Surjective (projection S) := by
  intro p
  obtain ⟨e⟩ := Geo06.OrientationDoubleCover.two_sheets S p
  exact ⟨(e.symm true).val, (e.symm true).property⟩

theorem projection_proper : projection_properType.{u} := by
  intro n a M _ S
  have hc := SmoothManifolds.OrientationCover.isCovering_projection (S := S)
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hc.continuous, ?_, ?_⟩
  · intro F hF
    rw [← (hc.isQuotientMap (projection_surjective S)).isClosed_preimage]
    have he : projection S ⁻¹' (projection S '' F) = F ∪ deck S ⁻¹' F := by
      ext z
      constructor
      · rintro ⟨y, hy, heq⟩
        rcases SmoothManifolds.OrientationCover.fiber_eq_or_deck z y heq.symm with h | h
        · exact Or.inl (h ▸ hy)
        · exact Or.inr (show deck S z ∈ F by
            rw [h, SmoothManifolds.OrientationCover.deck_involutive y]
            exact hy)
      · rintro (hz | hz)
        · exact ⟨z, hz, rfl⟩
        · exact ⟨deck S z, hz, rfl⟩
    rw [he]
    exact hF.union (hF.preimage SmoothManifolds.OrientationCover.continuous_deck)
  · intro p
    obtain ⟨e⟩ := Geo06.OrientationDoubleCover.two_sheets S p
    letI : Finite (projection S ⁻¹' {p}) := Finite.of_injective e e.injective
    exact (Set.toFinite _).isCompact

private theorem eval_injective {p : M} {F : Type v} [AddCommGroup F] [Module ℝ F]
    (r : DeterminantRay S p) :
    Function.Injective (fun f : oddFiber (DeterminantRay S p) F => f.val r) := by
  intro f g h
  change f.val r = g.val r at h
  apply Subtype.ext
  funext s
  rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S p s r with h' | h'
  · rwa [h']
  · rw [h', f.property r, g.property r, h]

private def evalEquiv {p : M} (r : DeterminantRay S p) (F : Type v)
    [AddCommGroup F] [Module ℝ F] : (oddFiber (DeterminantRay S p) F) ≃ₗ[ℝ] F := by
  classical
  apply LinearEquiv.ofBijective
    { toFun := fun f => f.val r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨eval_injective r, ?_⟩
  intro x
  refine ⟨⟨fun s => if s = r then x else -x, ?_⟩, ite_eq_left rfl⟩
  intro s
  rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S p s r with h | h
  · subst s
    simp [Ne.symm (Module.Ray.ne_neg_self r)]
  · dsimp only
    subst s
    simp [show -(-r) = r from InvolutiveNeg.neg_neg r, (Module.Ray.ne_neg_self r).symm]

theorem tensor_fiber : tensor_fiberType.{u} := by
  intro n a M _ S k p
  obtain ⟨z, hz⟩ := projection_surjective S p
  rcases z with ⟨q, r⟩
  change q = p at hz
  subst q
  let e := evalEquiv r ℝ
  let f := evalEquiv r (Fiber (TangentSpace S p) k)
  refine ⟨((TensorProduct.congr (LinearEquiv.refl ℝ _) e).trans
    (TensorProduct.rid ℝ _)).trans f.symm, ?_⟩
  intro α t s
  let w := f.symm (((TensorProduct.congr (LinearEquiv.refl ℝ _) e).trans
    (TensorProduct.rid ℝ _)) (TensorProduct.tmul ℝ α t))
  change w.val s = t.val s • α
  have hw : w.val r = t.val r • α := by
    change f (f.symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [e, evalEquiv]
  rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S p s r with h | h
  · subst s
    exact hw
  · subst s
    rw [w.property r, t.property r, hw]
    exact (neg_smul (R := ℝ) (t.val r) α).symm

open SmoothManifolds.OrientationResults
  (coordinateVector_ne_zero determinant_eq_coefficient_smul
    coefficient_coordinateVector_transition positive_iff_pos_smul topIndex
    top_exterior_expansion pairing_top_eq_coefficient coordinateTopForm
    pairing_coordinateTopForm_self)

theorem frame_transition : frame_transitionType.{u} := by
  classical
  intro n a M _ S K c d hc hd
  let L := SmoothManifolds.OrientationCover.coordinateLocal K c hc
  let Q := SmoothManifolds.OrientationCover.coordinateLocal K d hd
  let δ (p : ↥(c.source ∩ d.source)) :=
    transitionDeterminant K d c hd hc ⟨p.val, p.property.2, p.property.1⟩
  have hr (p : ↥(c.source ∩ d.source)) :
      chartRay K d hd ⟨p.val, p.property.2⟩ =
        if 0 < δ p then chartRay K c hc ⟨p.val, p.property.1⟩
        else -chartRay K c hc ⟨p.val, p.property.1⟩ := by
    let vc := coordinateVector K c hc ⟨p.val, p.property.1⟩
    let vd := coordinateVector K d hd ⟨p.val, p.property.2⟩
    have hvd : vd = δ p • vc := by
      have h := determinant_eq_coefficient_smul K c hc ⟨p.val, p.property.1⟩ vd
      rwa [coefficient_coordinateVector_transition K d c hd hc
        ⟨p.val, p.property.2, p.property.1⟩] at h
    have hn : δ p ≠ 0 := by
      intro h
      exact coordinateVector_ne_zero K d hd _ (by simpa [h] using hvd)
    by_cases hp : 0 < δ p
    · rw [ite_eq_left hp]
      unfold chartRay
      apply (ray_eq_iff _ _).mpr
      change SameRay ℝ vd vc
      rw [hvd]
      exact SameRay.sameRay_pos_smul_left vc hp
    · rw [ite_eq_right hp]
      unfold chartRay
      rw [neg_rayOfNeZero]
      apply (ray_eq_iff _ _).mpr
      change SameRay ℝ vd (-vc)
      rw [hvd]
      have hpos : 0 < -δ p := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)
      simpa using (SameRay.sameRay_pos_smul_left (R := ℝ) (-vc) hpos)
  dsimp only
  constructor
  · have heq : (fun p : ↥(c.source ∩ d.source) => if 0 < δ p then (1 : ℝ) else -1) =
          signValue ∘ SmoothManifolds.OrientationCover.localComparison L Q := by
      funext p
      change (if 0 < δ p then 1 else -1) = signValue (if
        chartRay K c hc ⟨p.val, p.property.1⟩ = chartRay K d hd ⟨p.val, p.property.2⟩
        then true else false)
      rw [hr]
      by_cases hp : 0 < δ p
      · simp [hp, signValue]
      · simp [hp, signValue, Module.Ray.ne_neg_self]
    change IsLocallyConstant (fun p => if 0 < δ p then (1 : ℝ) else -1)
    rw [heq]
    exact (SmoothManifolds.OrientationCover.localComparison_locallyConstant L Q).comp signValue
  · intro p t
    rw [hr]
    split_ifs with hp
    · simp
    · rw [t.property, neg_one_mul]

private theorem density_fiber (S : SmoothManifold n a M) (K : FiberCoordinates S) (p : M) :
    ∃ e : DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p),
      ∀ (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
        IsPositive r v → pairing p ((e ρ).val r) v = ρ.val v := by
  classical
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let q : c.source := ⟨p, hp⟩
  let r₀ := chartRay K c hc q
  let v₀ := coordinateVector K c hc q
  let w₀ := SmoothManifolds.OrientationResults.coordinateTopForm K c hc q
  let b : Basis (Fin n) ℝ (TangentSpace S p) :=
    (Pi.basisFun ℝ (Fin n)).map (K.equiv c hc p hp).symm
  obtain ⟨eρ, heρ, _⟩ := @Geo06.DensityLine.fiber_evaluation n (TangentSpace S p) _ _ b
  let L : Fiber (TangentSpace S p) n →ₗ[ℝ] ℝ :=
    (exteriorPower.pairingDual ℝ (TangentSpace S p) n).flip v₀
  have hL (w : Fiber (TangentSpace S p) n) : w = L w • w₀ := by
    have h := @top_exterior_expansion (TangentSpace S p) _ _ n b w
    rw [← @pairing_top_eq_coefficient (TangentSpace S p) _ _ n b w] at h
    exact h
  let e₀ := LinearEquiv.ofBijective L ⟨by
    intro x y h
    rw [hL x, hL y, h], by
    intro t
    refine ⟨t • w₀, ?_⟩
    have hw : L w₀ = 1 := pairing_coordinateTopForm_self K c hc q
    rw [map_smul, hw, smul_eq_mul, mul_one]⟩
  let f := evalEquiv r₀ (Fiber (TangentSpace S p) n)
  let e : DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p) := (eρ.trans e₀.symm).trans f.symm
  refine ⟨e, ?_⟩
  intro ρ r v hv
  let w := e ρ
  have hw : pairing p (w.val r₀) v₀ = ρ.val v₀ := by
    change e₀ (f (f.symm (e₀.symm (eρ ρ)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, heρ]
    rfl
  change pairing p (w.val r) v = _
  rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S p r r₀ with h | h
  · subst r
    obtain ⟨t, ht, rfl⟩ := (positive_iff_pos_smul v₀ (coordinateVector_ne_zero K c hc q) v).mp hv
    change (exteriorPower.pairingDual ℝ (TangentSpace S p) n (w.val r₀)) (t • v₀) = _
    rw [map_smul, ρ.property, abs_of_pos ht]
    exact congrArg (fun x : ℝ => t * x) hw
  · subst r
    rw [show -r₀ = rayOfNeZero ℝ (-v₀)
      (neg_ne_zero.mpr (coordinateVector_ne_zero K c hc q)) from rfl] at hv
    obtain ⟨t, ht, htv⟩ := (positive_iff_pos_smul (-v₀)
      (neg_ne_zero.mpr (coordinateVector_ne_zero K c hc q)) v).mp hv
    rw [w.property r₀, htv]
    let D := exteriorPower.pairingDual ℝ (TangentSpace S p) n
    change (D (-w.val r₀)) (t • (-v₀)) = _
    have hz : (-1 : ℝ) • v₀ = -v₀ :=
      neg_one_smul ℝ v₀
    have hneg : ρ.val (-v₀) = ρ.val v₀ := by
      simpa only [hz, abs_neg, abs_one, one_mul] using ρ.property (-1) v₀
    calc
      (D (-w.val r₀)) (t • (-v₀)) = t * (D (w.val r₀)) v₀ := by
        rw [(D (-w.val r₀)).map_smul, D.map_neg, LinearMap.neg_apply,
          (D (w.val r₀)).map_neg, neg_neg]
        rfl
      _ = t * ρ.val v₀ := congrArg (fun x : ℝ => t * x) hw
      _ = ρ.val (t • (-v₀)) := by
        have hρ : ρ.val (t • (-v₀)) = |t| * ρ.val (-v₀) :=
          ρ.property (t : ℝ) (-v₀ : DeterminantLine S p)
        calc
          t * ρ.val v₀ = t * ρ.val (-v₀) := congrArg (fun x : ℝ => t * x) hneg.symm
          _ = |t| * ρ.val (-v₀) :=
            congrArg (fun x : ℝ => x * ρ.val (-v₀)) (abs_of_pos ht).symm
          _ = _ := hρ.symm

theorem density_identification : density_identificationType.{u} := by
  intro n a M _ S
  let K : FiberCoordinates S := Classical.choice (@Geo06.TangentBundleStructure.fiberCoordinates_exists n a M _ S)
  let he := density_fiber S K
  let e (p : M) : DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p) := Classical.choose (he p)
  refine ⟨e, fun p => Classical.choose_spec (he p), ?_⟩
  intro J c hc p ρ
  exact Classical.choose_spec (he p.val) ρ (chartRay J c hc p)
    (coordinateVector J c hc p) ⟨coordinateVector_ne_zero J c hc p, rfl⟩

private theorem pullback_comp {V W Q : Type u}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup Q]
    [Module ℝ V] [Module ℝ W] [Module ℝ Q] (k : ℕ)
    (L : V →ₗ[ℝ] W) (K : W →ₗ[ℝ] Q) (ω : Fiber Q k) :
    fiberPullback k L (fiberPullback k K ω) = fiberPullback k (K.comp L) ω := by
  exact LinearMap.congr_fun (exteriorPower.map_comp _ _).symm ω

private theorem pullback_injective {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (k : ℕ) (L : V ≃ₗ[ℝ] W) :
    Function.Injective (fiberPullback k L.toLinearMap) :=
  exteriorPower.map_injective_field (LinearMap.dualMap_injective_of_surjective L.surjective)

private theorem pullback_inverse {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (k : ℕ) (L : V ≃ₗ[ℝ] W) (w : Fiber W k) :
    fiberPullback k L.symm.toLinearMap (fiberPullback k L.toLinearMap w) = w := by
  rw [pullback_comp]
  have h : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
  simp [h, fiberPullback, exteriorPower.map_id]

private theorem deck_diff (P : Cover S)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) (z : Space S) :
    (P.tangent (deck S z)).toLinearMap.comp
      (Specs.Geo06.TangentDifferential.differentialValue P.manifold P.manifold
        (deck S) hτ z) = (P.tangent z).toLinearMap := by
  let D := Specs.Geo06.TangentDifferential.differentialValue P.manifold P.manifold (deck S) hτ z
  have hD : IsDifferential P.manifold P.manifold (deck S) z D :=
    Geo06.TangentDifferential.differential_spec _ _ _ hτ z
  have h := Geo06.TangentDifferential.differential_comp _ _ _ (deck S) (projection S)
    hτ P.covering.2.1 z D (P.tangent (deck S z)).toLinearMap hD (P.differential (deck S z))
  exact differential_unique Geo06.TangentDerivations.mem_smoothGermAlgebra_iff
    P.manifold S (projection S) P.covering.2.1 z _ _ h (P.differential z)

private def fiberPullbackEquiv {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (k : ℕ) (L : V ≃ₗ[ℝ] W) : Fiber W k ≃ₗ[ℝ] Fiber V k :=
  LinearEquiv.ofLinearMap (fiberPullback k L.toLinearMap) (fiberPullback k L.symm.toLinearMap)
    (LinearMap.ext (fun v => pullback_inverse k L.symm v))
    (LinearMap.ext (fun v => pullback_inverse k L v))

private def projectionPullback (P : Cover S) (z : Space S) (k : ℕ) :
    Fiber (TangentSpace S z.1) k ≃ₗ[ℝ] Fiber (TangentSpace P.manifold z) k :=
  fiberPullbackEquiv (V := TangentSpace P.manifold z) (W := TangentSpace S z.1) k (P.tangent z)

private def deckPullback (P : Cover S) (z : Space S) (k : ℕ)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) :
    Fiber (TangentSpace P.manifold (deck S z)) k →ₗ[ℝ] Fiber (TangentSpace P.manifold z) k :=
  fiberPullback (V := TangentSpace P.manifold z) (W := TangentSpace P.manifold (deck S z)) k
    (Specs.Geo06.TangentDifferential.differentialValue P.manifold P.manifold (deck S) hτ z)

private theorem projectionPullback_eq (P : Cover S) (z : Space S) (k : ℕ)
    {v w : Fiber (TangentSpace S z.1) k}
    (h : projectionPullback P z k v = projectionPullback P z k w) : v = w :=
  (projectionPullback P z k).injective h

private theorem deck_projection_pullback (P : Cover S) (z : Space S) (k : ℕ)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S))
    (v : Fiber (TangentSpace S z.1) k) :
    deckPullback P z k hτ (projectionPullback P (deck S z) k v) =
      projectionPullback P z k v := by
  let D := Specs.Geo06.TangentDifferential.differentialValue P.manifold P.manifold (deck S) hτ z
  change fiberPullback (V := TangentSpace P.manifold z) (W := TangentSpace P.manifold (deck S z))
    k D (fiberPullback (V := TangentSpace P.manifold (deck S z)) (W := TangentSpace S z.1)
      k (P.tangent (deck S z)).toLinearMap v) =
    fiberPullback (V := TangentSpace P.manifold z) (W := TangentSpace S z.1)
      k (P.tangent z).toLinearMap v
  rw [pullback_comp (V := TangentSpace P.manifold z) (W := TangentSpace P.manifold (deck S z))
    (Q := TangentSpace S z.1), deck_diff P hτ z]

private theorem lift_injective (P : Cover S) (k : ℕ) : Function.Injective (liftValue P (k := k)) := by
  intro ω η h
  funext p
  apply Subtype.ext
  funext r
  let z : Space S := ⟨p, r⟩
  have hz : projectionPullback P z k ((ω p).val r) =
      projectionPullback P z k ((η p).val r) := congrFun h z
  exact projectionPullback_eq P z k hz

private theorem lift_antiInvariant (P : Cover S)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) (k : ℕ)
    (ω : TwistedField S k) : AntiInvariant P hτ (liftValue P ω) := by
  unfold AntiInvariant
  funext z
  change deckPullback P z k hτ (projectionPullback P (deck S z) k ((ω z.1).val (-z.2))) =
    -(projectionPullback P z k ((ω z.1).val z.2))
  rw [deck_projection_pullback, (ω z.1).property z.2, map_neg]

private theorem descend_antiInvariant (P : Cover S)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) (k : ℕ)
    (α : Field P.manifold k) (hα : AntiInvariant P hτ α) :
    α ∈ Set.range (liftValue P (k := k)) := by
  let v (z : Space S) : Fiber (TangentSpace S z.1) k := (projectionPullback P z k).symm (α z)
  have hv (z : Space S) : projectionPullback P z k (v z) = α z :=
    (projectionPullback P z k).apply_symm_apply (α z)
  have hvneg (z : Space S) : v (deck S z) = -v z := by
    apply projectionPullback_eq P z k
    calc
      projectionPullback P z k (v (deck S z)) =
          deckPullback P z k hτ (projectionPullback P (deck S z) k (v (deck S z))) :=
        (deck_projection_pullback P z k hτ _).symm
      _ = -α z := by rw [hv]; exact congrFun hα z
      _ = projectionPullback P z k (-v z) := by rw [map_neg, hv]
  refine ⟨fun p => ⟨fun r => v ⟨p, r⟩, fun r => hvneg ⟨p, r⟩⟩, ?_⟩
  exact funext hv

theorem cover_equiv : cover_equivType.{u} := by
  intro n a M _ S P hτ k
  refine ⟨lift_injective P k, Set.ext ?_⟩
  intro α
  exact ⟨fun ⟨ω, he⟩ => he ▸ lift_antiInvariant P hτ k ω, descend_antiInvariant P hτ k α⟩

theorem support : supportType.{u} := by
  intro n a M _ S P k ω
  have hp := P.covering.1
  have hn : {z | liftValue P ω z ≠ 0} = projection S ⁻¹' {p | ω p ≠ 0} := by
    ext z
    change fiberPullback (V := TangentSpace P.manifold z) (W := TangentSpace S z.1) k
      (P.tangent z).toLinearMap ((ω z.1).val z.2) ≠ 0 ↔ ω z.1 ≠ 0
    have h₁ := (pullback_injective (V := TangentSpace P.manifold z)
      (W := TangentSpace S z.1) k (P.tangent z)).eq_iff
      (a := (ω z.1).val z.2) (b := 0)
    have h₂ := (eval_injective (F := Fiber (TangentSpace S z.1) k) z.2).eq_iff
      (a := ω z.1) (b := 0)
    rw [map_zero] at h₁
    exact not_congr (h₁.trans h₂)
  have he : Specs.Geo06.DifferentialForms.supportValue (liftValue P ω) =
      projection S ⁻¹' twistedSupport ω := by
    unfold Specs.Geo06.DifferentialForms.supportValue twistedSupport SmoothManifolds.ModelData.sectionSupport
    rw [hn, hp.isOpenMap.preimage_closure_eq_closure_preimage hp.continuous]
  refine ⟨he, ?_⟩
  rw [he]
  constructor
  · intro h
    have hi := h.image hp.continuous
    rwa [Set.image_preimage_eq _ (projection_surjective S)] at hi
  · exact (projection_proper S).isCompact_preimage


open SmoothManifolds.OrientationCover (coordinateLocal negateLocal lifted_chart_mem)
open SmoothManifolds.CoveringStructure (lifted_chart_germ)
open SmoothManifolds.CovectorData (coordinateCovector)

private theorem projection_injOn_sheet (L : LocalOrientation S) :
    Set.InjOn (projection S) (Set.range L.lift) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact congrArg L.lift (Subtype.ext h)

private def sheetBranch [Nonempty (Space S)] (L : LocalOrientation S) : OpenPartialHomeomorph (Space S) M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (projection_injOn_sheet L).toPartialEquiv
    SmoothManifolds.OrientationCover.continuous_projection.continuousOn
    (SmoothManifolds.OrientationCover.isCovering_projection.isOpenMap.comp
      (SmoothManifolds.OrientationCover.isOpen_range_lift L).isOpenMap_subtype_val)
    (SmoothManifolds.OrientationCover.isOpen_range_lift L)

private theorem sheetBranch_target [Nonempty (Space S)] (L : LocalOrientation S) :
    (sheetBranch L).target = L.domain := by
  change projection S '' Set.range L.lift = _
  rw [← Set.image_univ (f := L.lift), Set.image_image]
  ext p
  exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.property, fun hp => ⟨⟨p, hp⟩, trivial, rfl⟩⟩

private theorem sheetChart_target [Nonempty (Space S)] (L : LocalOrientation S) (c : ModelChart n a M)
    (hL : L.domain = c.source) :
    ((sheetBranch L).trans c).target = c.target := by
  rw [OpenPartialHomeomorph.trans_target, sheetBranch_target, hL]
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, c.map_target h⟩⟩

private theorem chart_jacobian (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (q : OpenPartialHomeomorph (Space S) M)
    (hq : EqOn q (projection S) q.source) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (z : Space S)
    (hz : z ∈ (q.trans c).source) (hp : z.1 ∈ c.source)
    (v : TangentSpace P.manifold z) :
    C.tangent.fiberCoordinates.equiv c hc z.1 hp (P.tangent z v) =
      A.tangent.fiberCoordinates.equiv (q.trans c)
        (lifted_chart_mem P.manifold P.covering q hq c hc) z hz v := by
  have he := lifted_chart_mem P.manifold P.covering q hq c hc
  have h := Geo06.TangentDifferential.differential_jacobian P.manifold S (projection S)
    P.covering.2.1 z (P.tangent z).toLinearMap (P.differential z)
    (q.trans c) c he hc hz hp (A.tangent.fiberCoordinates.equiv _ he _ hz)
    (C.tangent.fiberCoordinates.equiv _ hc _ hp)
    (A.tangent.fiberCoordinates.isCoordinates _ he _ hz)
    (C.tangent.fiberCoordinates.isCoordinates _ hc _ hp)
    univ id isOpen_univ (mem_univ _) contDiffOn_id
    (lifted_chart_germ (projection S) hq c hz.1) v
  rw [fderiv_id, ContinuousLinearMap.id_apply] at h
  exact h

private theorem lifted_coefficients (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (q : OpenPartialHomeomorph (Space S) M)
    (hq : EqOn q (projection S) q.source) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (z : Space S)
    (hz : z ∈ (q.trans c).source) (hp : z.1 ∈ c.source)
    {k : ℕ} (α : Field P.manifold k) (β : Field S k)
    (h : α z = fiberPullback (V := TangentSpace P.manifold z)
      (W := TangentSpace S z.1) k (P.tangent z).toLinearMap (β z.1)) (I : Index n k) :
    coefficients A k (q.trans c) (lifted_chart_mem P.manifold P.covering q hq c hc)
      α ⟨z, hz⟩ I = coefficients C k c hc β ⟨z.1, hp⟩ I := by
  let he := lifted_chart_mem P.manifold P.covering q hq c hc
  let E := A.tangent.fiberCoordinates.equiv (q.trans c) he z hz
  let F := C.tangent.fiberCoordinates.equiv c hc z.1 hp
  let w (i : Fin k) : Euclidean n := Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1
  let u (i : Fin k) : TangentSpace P.manifold z := E.symm (w i)
  let v (i : Fin k) : TangentSpace S z.1 := F.symm (w i)
  have huv : (fun i => P.tangent z (u i)) = v := by
    funext i
    apply F.injective
    change F (P.tangent z (E.symm (w i))) = F (F.symm (w i))
    rw [chart_jacobian C P A q hq c hc z hz hp, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  let γ := SmoothManifolds.FormPullbackData.pullbackField P.manifold S
    (projection S) (fun x => (P.tangent x).toLinearMap) β
  calc
    _ = evaluate (TangentSpace P.manifold z) k (α z) u :=
      Geo06.DifferentialForms.coefficients_evaluate A k (q.trans c) he α ⟨z, hz⟩ I
    _ = evaluate (TangentSpace P.manifold z) k (γ z) u :=
      congrArg (fun A : Fiber (TangentSpace P.manifold z) k =>
        evaluate (TangentSpace P.manifold z) k A u) h
    _ = evaluate (TangentSpace S z.1) k (β z.1) (fun i => P.tangent z (u i)) :=
      Geo06.FormPullback.pullback_apply P.manifold S (projection S)
        (fun x => (P.tangent x).toLinearMap) k β z u
    _ = evaluate (TangentSpace S z.1) k (β z.1) v :=
      congrArg (fun w => evaluate (TangentSpace S z.1) k (β z.1) w) huv
    _ = _ := (Geo06.DifferentialForms.coefficients_evaluate C k c hc β ⟨z.1, hp⟩ I).symm

private theorem frame_lift_coefficients (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val)
    (p : c.source) {k : ℕ} (ω : TwistedField S k) (I : Index n k) :
    letI : Nonempty (Space S) := ⟨⟨p.val, chartRay C.tangent.fiberCoordinates c hc p⟩⟩
    let L := coordinateLocal C.tangent.fiberCoordinates c hc
    let q := sheetBranch L
    let e := q.trans c
    let he := lifted_chart_mem P.manifold P.covering q
      (fun _ _ => rfl) c hc
    let z : e.source := ⟨L.lift p, ⟨mem_range_self p, p.property⟩⟩
    coefficients A k e he (liftValue P ω) z I =
      coefficients C k c hc (inFrame C.tangent.fiberCoordinates c hc ω) p I := by
  dsimp only
  apply lifted_coefficients C P A _ (fun _ _ => rfl) c hc _ _ p.property
  change projectionPullback P (coordinateLocal C.tangent.fiberCoordinates c hc |>.lift p) k
      ((ω p.val).val (chartRay C.tangent.fiberCoordinates c hc p)) =
    projectionPullback P (coordinateLocal C.tangent.fiberCoordinates c hc |>.lift p) k
      (inFrame C.tangent.fiberCoordinates c hc ω p.val)
  rw [inFrame, dite_eq_left p.property]

private theorem regular_of_cover (S : SmoothManifold n a M) (C : CotangentBundle S)
    (P : Cover S) (A : CotangentBundle P.manifold) (r : ℕ∞) (k : ℕ)
    (ω : TwistedField S k) (h : IsRegularField A r k (liftValue P ω)) :
    IsTwistedRegular C r k ω := by
  intro c hc p
  letI : Nonempty (Space S) := ⟨⟨p.val, chartRay C.tangent.fiberCoordinates c hc p⟩⟩
  let L := coordinateLocal C.tangent.fiberCoordinates c hc
  let q := sheetBranch L
  let e := q.trans c
  have he := lifted_chart_mem P.manifold P.covering q (fun _ _ => rfl) c hc
  let z (x : c.source) : e.source := ⟨L.lift x, ⟨mem_range_self x, x.property⟩⟩
  obtain ⟨U, hU, hpU, G, hG, hEq⟩ := h e he (z p)
  refine ⟨U, hU, hpU, G, hG, ?_⟩
  intro x hx
  funext I
  exact (congrFun (hEq (z x) hx) I).trans (frame_lift_coefficients C P A c hc x ω I)

open Filter
open SmoothManifolds.ExteriorDerivativeResults
  (smooth_pullback_coordinate_matrix contDiff_coefficientPullback coefficientPullback)

private theorem extend_of_germ {X : Type u} [TopologicalSpace X]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℕ∞) (c : ModelChart n a X) (f : c.source → V) (p : c.source)
    (F : Euclidean n → V) (U : Set (Euclidean n)) (hU : IsOpen U)
    (hpU : (c p.val).val ∈ U) (hF : ContDiffOn ℝ r F U)
    (he : (fun y => F (c y).val) =ᶠ[𝓝 p.val] SmoothManifolds.FrameData.totalize f) :
    HasLocalContDiffExtensionAt r (fun q : c.source => (c q.val).val) f p := by
  obtain ⟨O, hOsub, hO, hpO⟩ := mem_nhds_iff.mp he
  obtain ⟨W, hW, hWT⟩ := isOpen_induced_iff.mp (c.symm.isOpen_inter_preimage hO)
  have hpW : (c p.val).val ∈ W := by
    change c p.val ∈ Subtype.val ⁻¹' W
    rw [hWT]
    refine ⟨c.map_source p.property, ?_⟩
    change c.symm (c p.val) ∈ O
    rwa [c.left_inv p.property]
  refine ⟨U ∩ W, hU.inter hW, ⟨hpU, hpW⟩, F, hF.mono inter_subset_left, ?_⟩
  · intro q hq
    have hqO : q.val ∈ O := by
      have hh : c q.val ∈ c.symm.source ∩ c.symm ⁻¹' O := by
        rw [← hWT]
        exact hq.2
      exact c.left_inv q.property ▸ hh.2
    have h : F (c q.val).val = SmoothManifolds.FrameData.totalize f q.val := hOsub hqO
    simpa only [SmoothManifolds.FrameData.totalize_of_mem f q.val q.property] using h

/-- The regularity test for a pullback is local in a single chart of its target. -/
private theorem regular_pullback_germ (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (r : ℕ∞) (k : ℕ)
    (e : ModelChart n a (Space S)) (he : e ∈ P.manifold.smoothStructure.val)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (z : e.source) (hz : z.val.1 ∈ c.source) (β : Field S k) (α : Field P.manifold k)
    (hβ : HasLocalContDiffExtensionAt r (fun x : c.source => (c x.val).val)
      (fun x => fun I : Index n k => coefficients C k c hc β x I) ⟨z.val.1, hz⟩)
    (hα : ∀ᶠ y in 𝓝 z.val, α y = SmoothManifolds.FormPullbackData.pullbackField
      P.manifold S (projection S) (fun x => (P.tangent x).toLinearMap) β y) :
    HasLocalContDiffExtensionAt r (fun x : e.source => (e x.val).val)
      (fun x => fun I : Index n k => coefficients A k e he α x I) z := by
  classical
  obtain ⟨J, hJ, heJ⟩ := smooth_pullback_coordinate_matrix P.manifold S A C
    (projection S) P.covering.2.1 (fun x => (P.tangent x).toLinearMap) P.differential
    e he c hc z.val z.property hz k
  obtain ⟨U, hU, hzU, JF, hJF, heJF⟩ := hJ.2 e he z.property
  obtain ⟨V, hV, hzV, F, hF, heF⟩ := hβ
  obtain ⟨W, hW, hzW, G, hG, heG⟩ := (P.covering.2.1 z.val).2 e he c hc z.property hz
  have hGz : G (e z.val).val = (c z.val.1).val := heG.eq_of_nhds
  let K : Euclidean n → Index n k → ℝ := fun x => coefficientPullback n n k (JF x) (F (G x))
  have hGmem : G (e z.val).val ∈ V := hGz.symm ▸ hzV
  obtain ⟨W', hW'G, hW', hzW'⟩ := mem_nhds_iff.mp
    ((hG.contDiffAt (hW.mem_nhds hzW)).continuousAt.preimage_mem_nhds (hV.mem_nhds hGmem))
  have hK : ContDiffOn ℝ r K (U ∩ W ∩ W') := by
    have hJU : ContDiffOn ℝ r JF (U ∩ W ∩ W') :=
      (hJF.of_le (by simp)).mono (fun _ hx => hx.1.1)
    have hGW : ContDiffOn ℝ r G (U ∩ W ∩ W') :=
      (hG.of_le (by simp)).mono (fun _ hx => hx.1.2)
    exact (contDiff_coefficientPullback n n k r).comp_contDiffOn
      (hJU.prodMk (hF.comp hGW (fun _ hx => hW'G hx.2)))
  apply extend_of_germ r e _ z K _ ((hU.inter hW).inter hW') ⟨⟨hzU, hzW⟩, hzW'⟩ hK
  have hπ : Continuous (projection S) := P.covering.1.continuous
  have htarget : ContinuousAt (fun y : Space S => (c y.1).val) z.val :=
    continuous_subtype_val.continuousAt.comp ((c.continuousAt hz).comp hπ.continuousAt)
  filter_upwards [e.open_source.mem_nhds z.property,
    hπ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz),
    htarget.preimage_mem_nhds (hV.mem_nhds hzV), heJF, heG, hα] with y hy hyc hyV hyJ hyG hyα
  change y.1 ∈ c.source at hyc
  change (c y.1).val ∈ V at hyV
  rw [SmoothManifolds.FrameData.totalize_of_mem _ y hy]
  dsimp only [K]
  have hyG' : G (e y).val = (c y.1).val := hyG
  have hyF : F (c y.1).val = (fun I => coefficients C k c hc β ⟨y.1, hyc⟩ I) :=
    heF ⟨y.1, hyc⟩ hyV
  rw [hyJ, hyG', hyF]
  calc
    _ = (fun I => coefficients A k e he
        (SmoothManifolds.FormPullbackData.pullbackField P.manifold S (projection S)
          (fun x => (P.tangent x).toLinearMap) β) ⟨y, hy⟩ I) :=
      (heJ y hy hyc β).symm
    _ = _ := by
      funext I
      unfold coefficients
      rw [hyα]

theorem regular_iff : regular_iffType.{u} := by
  intro n a M _ S C P A r k ω
  refine ⟨?_, regular_of_cover S C P A r k ω⟩
  intro h e he z
  obtain ⟨c, hc, hz⟩ := S.smoothStructure.property.1.1 z.val.1
  let K := C.tangent.fiberCoordinates
  let L := coordinateLocal K c hc
  let β := inFrame K c hc ω
  have hβ := h c hc ⟨z.val.1, hz⟩
  rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S z.val.1
    z.val.2 (chartRay K c hc ⟨z.val.1, hz⟩) with hr | hr
  · apply regular_pullback_germ C P A r k e he c hc z hz β _ hβ
    have hm : z.val ∈ Set.range L.lift := ⟨⟨z.val.1, hz⟩, Sigma.ext rfl (heq_of_eq hr.symm)⟩
    filter_upwards [(SmoothManifolds.OrientationCover.isOpen_range_lift L).mem_nhds hm]
      with y hy
    obtain ⟨p, rfl⟩ := hy
    let x : c.source := ⟨p.val, p.property⟩
    have hx : inFrame K c hc ω x.val = (ω x.val).val (chartRay K c hc x) := by
      rw [inFrame, dite_eq_left x.property]
    exact congrArg (fun v : Fiber (TangentSpace S x.val) k =>
      projectionPullback P (L.lift p) k v) hx.symm
  · let Q := negateLocal L
    have hβneg : HasLocalContDiffExtensionAt r (fun x : c.source => (c x.val).val)
        (fun x => fun I : Index n k => coefficients C k c hc (-β) x I) ⟨z.val.1, hz⟩ := by
      obtain ⟨U, hU, hzU, F, hF, hEq⟩ := hβ
      refine ⟨U, hU, hzU, -F, hF.neg, ?_⟩
      intro x hx
      funext I
      change -F (c x.val).val I = _
      rw [congrFun (hEq x hx) I]
      simp [coefficients, β, K]
    apply regular_pullback_germ C P A r k e he c hc z hz (-β) _ hβneg
    have hm : z.val ∈ Set.range Q.lift := ⟨⟨z.val.1, hz⟩, Sigma.ext rfl (heq_of_eq hr.symm)⟩
    filter_upwards [(SmoothManifolds.OrientationCover.isOpen_range_lift Q).mem_nhds hm]
      with y hy
    obtain ⟨p, rfl⟩ := hy
    let x : c.source := ⟨p.val, p.property⟩
    have hx : inFrame K c hc ω x.val = (ω x.val).val (chartRay K c hc x) := by
      rw [inFrame, dite_eq_left x.property]
    have heval : (ω x.val).val (-chartRay K c hc x) = -inFrame K c hc ω x.val :=
      ((ω x.val).property (chartRay K c hc x)).trans
        (congrArg (fun v : Fiber (TangentSpace S x.val) k => -v) hx.symm)
    exact congrArg (fun v : Fiber (TangentSpace S x.val) k =>
      projectionPullback P (Q.lift p) k v) heval


open SmoothManifolds.ExteriorDerivativeResults
  (coordinateExpression_coefficients derivative_regular derivative_smul regularField_mono)

private theorem lifted_ambient_coefficients [Nonempty (Space S)] (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) {k : ℕ} (ω : TwistedField S k) (I : Index n k) :
    let L := coordinateLocal C.tangent.fiberCoordinates c hc
    let q := sheetBranch L
    let e := q.trans c
    let he := lifted_chart_mem P.manifold P.covering q (fun _ _ => rfl) c hc
    ambientCoefficient A k e he (liftValue P ω) I =
      ambientCoefficient C k c hc (inFrame C.tangent.fiberCoordinates c hc ω) I := by
  classical
  dsimp only
  let L := coordinateLocal C.tangent.fiberCoordinates c hc
  let q := sheetBranch L
  let e := q.trans c
  have he := lifted_chart_mem P.manifold P.covering q (fun _ _ => rfl) c hc
  have ht : e.target = c.target := sheetChart_target L c rfl
  funext x
  unfold ambientCoefficient
  by_cases hx : x ∈ modelSet n a
  · rw [dite_eq_left hx, dite_eq_left hx]
    by_cases hcx : (⟨x, hx⟩ : ModelSpace n a) ∈ c.target
    · have hex : (⟨x, hx⟩ : ModelSpace n a) ∈ e.target := ht.symm ▸ hcx
      rw [dite_eq_left hex, dite_eq_left hcx]
      let p : c.source := ⟨c.symm ⟨x, hx⟩, c.map_target hcx⟩
      have hp : L.lift p ∈ e.source := ⟨mem_range_self p, p.property⟩
      have hEq : e.symm ⟨x, hx⟩ = L.lift p := by
        apply e.injOn (e.map_target hex) hp
        rw [e.right_inv hex]
        exact (c.right_inv hcx).symm
      have hEq' : (⟨e.symm ⟨x, hx⟩, e.map_target hex⟩ : e.source) = ⟨L.lift p, hp⟩ :=
        Subtype.ext hEq
      rw [hEq']
      exact frame_lift_coefficients C P A c hc p ω I
    · have hne : (⟨x, hx⟩ : ModelSpace n a) ∉ e.target := by rwa [ht]
      rw [dite_eq_right hne, dite_eq_right hcx]
  · rw [dite_eq_right hx, dite_eq_right hx]

private theorem has_twisted_derivative (S : SmoothManifold n a M) (C : CotangentBundle S)
    (P : Cover S) (A : CotangentBundle P.manifold) (k : ℕ) (ω : TwistedField S k)
    (η : TwistedField S (k+1))
    (hω : IsRegularField A 1 k (liftValue P ω))
    (hη : liftValue P η = Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A k (liftValue P ω)) :
    IsTwistedDerivative C ω η := by
  intro c hc p
  letI : Nonempty (Space S) := ⟨⟨p.val, chartRay C.tangent.fiberCoordinates c hc p⟩⟩
  let L := coordinateLocal C.tangent.fiberCoordinates c hc
  let q := sheetBranch L
  let e := q.trans c
  have he := lifted_chart_mem P.manifold P.covering q (fun _ _ => rfl) c hc
  let z : e.source := ⟨L.lift p, ⟨mem_range_self p, p.property⟩⟩
  let B := (((Pi.basisFun ℝ (Fin n)).map
    (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm).dualBasis.exteriorPower (k+1)).equivFun
  apply B.injective
  funext I
  have h := (frame_lift_coefficients C P A c hc p η I).symm
  rw [hη] at h
  have hd := Geo06.ExteriorDerivative.chart_formula A k (liftValue P ω) hω e he z.val z.property
  change B ((η p.val).val (chartRay C.tangent.fiberCoordinates c hc p)) I =
    B (coordinateDerivative C k c hc (inFrame C.tangent.fiberCoordinates c hc ω) p.val p.property) I
  calc
    _ = coefficients A (k+1) e he
        (Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A k (liftValue P ω)) z I := by
      have hf : inFrame C.tangent.fiberCoordinates c hc η p.val =
          (η p.val).val (chartRay C.tangent.fiberCoordinates c hc p) := by
        rw [inFrame, dite_eq_left p.property]
      change B (inFrame C.tangent.fiberCoordinates c hc η p.val) I = _ at h
      exact (congrArg (fun w : Fiber (TangentSpace S p.val) (k+1) => B w I) hf).symm.trans h
    _ = _ := by
      have hA : (fun J => fderivWithin ℝ (ambientCoefficient A k e he (liftValue P ω) J)
          (Subtype.val '' e.target) (e z.val).val) =
          (fun J => fderivWithin ℝ
            (ambientCoefficient C k c hc (inFrame C.tangent.fiberCoordinates c hc ω) J)
            (Subtype.val '' c.target) (c p.val).val) := by
        funext J
        rw [lifted_ambient_coefficients C P A c hc ω J, sheetChart_target L c rfl]
        rfl
      let B' := (((Pi.basisFun ℝ (Fin n)).map
        (A.tangent.fiberCoordinates.equiv e he z.val z.property).symm).dualBasis.exteriorPower (k+1)).equivFun
      change B' ((Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A k (liftValue P ω)) z.val) I = _
      rw [hd]
      apply congrFun
      unfold coordinateDerivative B' B
      rw [coordinateExpression_coefficients, coordinateExpression_coefficients, hA]

theorem exterior_derivative : exterior_derivativeType.{u} := by
  intro n a M _ S C P A k ω hω
  let α := liftValue P ω
  let d := Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A k
  have hx := (regular_iff S C P A ⊤ k ω).mp hω
  have hx1 := regularField_mono A k (show (1 : ℕ∞) ≤ ⊤ from le_top) hx
  obtain ⟨_, _, _, hτ, _⟩ := Geo06.OrientationDoubleCover.deck S P.manifold P.covering
  have hα : AntiInvariant P hτ α := lift_antiInvariant P hτ k ω
  have hδα : AntiInvariant P hτ (d α) := by
    let pb (j : ℕ) := Specs.Geo06.FormPullback.smoothPullbackValue P.manifold P.manifold (deck S) hτ (k := j)
    change pb (k+1) (d α) = -d α
    have hpb : pb k α = -α := hα
    have hn := (Geo06.ExteriorDerivative.c1_naturality A A (deck S) hτ k α hx1).2
    change pb (k+1) (d α) = d (pb k α) at hn
    rw [hn, hpb]
    have hs := derivative_smul A k (-1 : ℝ) α (d α) hx1
      (Geo06.ExteriorDerivative.chart_formula A k α hx1)
    have hr : IsRegularField A 1 k (pb k α) :=
      (Geo06.ExteriorDerivative.c1_naturality A A (deck S) hτ k α hx1).1
    rw [hpb] at hr
    have ha : (-1 : ℝ) • α = -α := by
      funext z
      exact neg_one_smul ℝ (α z)
    have hd : (-1 : ℝ) • d α = -d α := by
      funext z
      exact neg_one_smul ℝ (d α z)
    rw [ha, hd] at hs
    have hs' := hs
    funext z
    obtain ⟨e, he, hz⟩ := P.manifold.smoothStructure.property.1.1 z
    exact (Geo06.ExteriorDerivative.chart_formula A k (-α) hr e he z hz).trans (hs' e he z hz).symm
  have hy : d α ∈ Set.range (liftValue P (k := k+1)) := by
    rw [(cover_equiv S P hτ (k+1)).2]
    exact hδα
  obtain ⟨η, hη⟩ := hy
  have hyreg : IsRegularField A ⊤ (k+1) (liftValue P η) := by
    rw [hη]
    exact derivative_regular A k ⊤ ⊤ (by simp) α (d α) hx
      (Geo06.ExteriorDerivative.chart_formula A k α hx1)
  refine ⟨η, ⟨has_twisted_derivative S C P A k ω η hx1 hη,
    regular_of_cover S C P A ⊤ (k+1) η hyreg, hη⟩, ?_⟩
  intro η' hη'
  exact (cover_equiv S P hτ (k+1)).1 (hη'.2.2.trans hη.symm)


/-- The boundary of this cover is the inverse image of the intrinsic ordinary boundary. -/
theorem intrinsicBoundary_eq_preimage (P : Cover S) :
    SmoothManifolds.BoundaryData.intrinsicBoundary P.manifold =
      projection S ⁻¹' SmoothManifolds.BoundaryData.intrinsicBoundary S := by
  obtain ⟨_, _, T, _, _, _, hb, hu⟩ := Geo06.OrientationDoubleCover.construction S
  have h := hu P.manifold P.covering
  unfold SmoothManifolds.BoundaryData.intrinsicBoundary at hb ⊢
  rw [h]
  exact hb

/-- The canonical twisted differential on regular fields, characterized in coordinate rays. -/
def twistedExteriorDerivative (C : CotangentBundle S)
    (P : Cover S) (A : CotangentBundle P.manifold)
    (k : ℕ) (ω : TwistedField S k) (hω : IsTwistedRegular C ⊤ k ω) :
    TwistedField S (k+1) :=
  Classical.choose (exterior_derivative S C P A k ω hω).exists

theorem twistedExteriorDerivative_spec (C : CotangentBundle S)
    (P : Cover S) (A : CotangentBundle P.manifold)
    (k : ℕ) (ω : TwistedField S k) (hω : IsTwistedRegular C ⊤ k ω) :
    IsTwistedDerivative C ω (twistedExteriorDerivative C P A k ω hω) ∧
    IsTwistedRegular C ⊤ (k+1) (twistedExteriorDerivative C P A k ω hω) ∧
    liftValue P (twistedExteriorDerivative C P A k ω hω) =
      Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A k (liftValue P ω) :=
  Classical.choose_spec (exterior_derivative S C P A k ω hω).exists

theorem twistedDerivative_unique (C : CotangentBundle S) {k : ℕ}
    (ω : TwistedField S k) (α β : TwistedField S (k+1))
    (hα : IsTwistedDerivative C ω α) (hβ : IsTwistedDerivative C ω β) : α = β := by
  funext p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let r := chartRay C.tangent.fiberCoordinates c hc ⟨p, hp⟩
  apply eval_injective (F := Fiber (TangentSpace S p) (k+1)) r
  exact (hα c hc ⟨p, hp⟩).trans (hβ c hc ⟨p, hp⟩).symm


open private continuous_chart_extension from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms

private theorem top_density_coefficient (C : CotangentBundle S)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : DensityField S) (J : FiberCoordinates S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : c.source) (I : Index n n) :
    coefficients C n c hc (inFrame C.tangent.fiberCoordinates c hc (fun x => e x (ρ x))) p I =
      densityCoefficient J c hc p (ρ p.val) := by
  let K := C.tangent.fiberCoordinates
  let ω : TwistedField S n := fun x => e x (ρ x)
  let β := inFrame K c hc ω
  have h := SmoothManifolds.OrientationResults.pairing_coordinateVector_eq_coefficients C c hc β p
  have hb : β p.val = (ω p.val).val (chartRay K c hc p) := by
    change inFrame K c hc ω p.val = _
    rw [inFrame, dite_eq_left p.property]
  rw [hb] at h
  rw [SmoothManifolds.OrientationResults.topIndex_unique I]
  calc
    _ = _ := h.symm
    _ = (ρ p.val).val (coordinateVector K c hc p) :=
      he p.val (ρ p.val) _ _ ⟨coordinateVector_ne_zero K c hc p, rfl⟩
    _ = _ := congrArg (ρ p.val).val
      (SmoothManifolds.OrientationResults.coordinateVector_independent K J c hc p)

theorem density_top_forms : density_top_formsType.{u} := by
  intro n a M _ S e he C P A ρ
  let ω : TwistedField S n := fun p => e p (ρ p)
  let α := liftValue P ω
  let K := C.tangent.fiberCoordinates
  have hc_eq (J : FiberCoordinates S) (c : ModelChart n a M)
      (hc : c ∈ S.smoothStructure.val) (p : c.source) (I : Index n n) :
      coefficients C n c hc (inFrame K c hc ω) p I = densityCoefficient J c hc p (ρ p.val) :=
    top_density_coefficient C e he ρ J c hc p I
  change (IsSmoothDensity ρ ↔ IsRegularField A ⊤ n α) ∧
    (SmoothManifolds.DensityIntegrationData.IsContinuousDensity ρ ↔ IsContinuousField A n α)
  rw [← regular_iff S C P A ⊤ n ω, ← Geo06.DifferentialForms.regular_iff_continuous A n α,
    ← regular_iff S C P A 0 n ω]
  constructor
  · constructor
    · intro hs c hc p
      obtain ⟨U, hU, hpU, F, hF, hEq⟩ :=
        (SmoothManifolds.ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc
          (fun q => densityCoefficient K c hc q (ρ q.val))).mpr (hs K c hc) p
      refine ⟨U, hU, hpU, fun x _ => F x, contDiffOn_pi.mpr (fun _ => hF), ?_⟩
      intro q hq
      funext I
      exact (hEq q hq).trans (hc_eq K c hc q I).symm
    · intro hs J c hc
      apply (SmoothManifolds.ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc _).mp
      intro p
      obtain ⟨U, hU, hpU, F, hF, hEq⟩ := hs c hc p
      refine ⟨U, hU, hpU, fun x => F x (topIndex n), contDiffOn_pi.mp hF (topIndex n), ?_⟩
      intro q hq
      exact (congrFun (hEq q hq) (topIndex n)).trans (hc_eq J c hc q (topIndex n))
  · constructor
    · intro h c hc
      apply continuous_chart_extension c
      apply continuous_pi
      intro I
      exact (h K c hc).congr (fun p => (hc_eq K c hc p I).symm)
    · intro h J c hc
      apply continuous_iff_continuousAt.mpr
      intro p
      obtain ⟨U, hU, hpU, F, hF, hEq⟩ := h c hc p
      have hcoord : ContinuousAt (fun q : c.source => (c q.val).val) p :=
        (continuous_subtype_val.continuousAt.comp (c.continuousAt p.property)).comp
          continuousAt_subtype_val
      have hFI : ContinuousOn (fun z => F z (topIndex n)) U :=
        (continuous_apply (topIndex n)).comp_continuousOn hF.continuousOn
      apply ((hFI.continuousAt (hU.mem_nhds hpU)).comp
        (f := fun q : c.source => (c q.val).val) hcoord).congr
      filter_upwards [hcoord.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq
      exact (congrFun (hEq q hq) (topIndex n)).trans (hc_eq J c hc q (topIndex n))

end Geo06.TwistedFormsOnOrientationCover
