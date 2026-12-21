import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TwistedRightAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InducedModel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BochnerTranslations
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

namespace GeoEleven.D03

open AN06.Groups AN06.Groups.Haar MeasureTheory BochnerTranslations

noncomputable section

variable {L E : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Subgroup L} (τ : UnitaryRepresentation J E)

local notation "μ" => compactHaar L

omit [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] in
private theorem continuous_unitary_eval : Continuous (fun p : J × E => τ p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun j => (τ j).isometry.lipschitzWith) τ.continuous_orbit

private def twistedRightLinear (j : J) : HaarL2 L E →ₗ[ℂ] HaarL2 L E :=
  ((τ j).toLinearIsometry.toContinuousLinearMap.compLpₗ 2 μ).comp
    (rightRegular (j : L) : _ ≃ₗᵢ[ℂ] _).toLinearMap

private theorem twistedRightLinear_ae (j : J) (a : HaarL2 L E) :
    (twistedRightLinear τ j a : L → E) =ᵐ[μ] fun x => τ j (a (x * (j : L))) := by
  filter_upwards
    [(τ j).toLinearIsometry.toContinuousLinearMap.coeFn_compLp (rightRegular (j : L) a),
      rightRegular_ae (j : L) a] with x hx hright
  exact hx.trans (congrArg (τ j) hright)

private def twistedRightIsometry (j : J) : HaarL2 L E →ₗᵢ[ℂ] HaarL2 L E where
  toLinearMap := twistedRightLinear τ j
  norm_map' a := by
    have hnorm : ∀ᵐ x ∂μ, ‖twistedRightLinear τ j a x‖ = ‖rightRegular (j : L) a x‖ := by
      filter_upwards [twistedRightLinear_ae τ j a, rightRegular_ae (j : L) a] with x h₁ h₂
      rw [h₁, h₂, (τ j).norm_map]
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.ge))).trans
      ((rightRegular (j : L)).norm_map a)

private theorem twistedRightIsometry_one (a : HaarL2 L E) :
    twistedRightIsometry τ 1 a = a := by
  apply Lp.ext
  filter_upwards [twistedRightLinear_ae τ 1 a] with x hx
  change twistedRightLinear τ 1 a x = a x
  rw [hx]
  simp only [Subgroup.coe_one, mul_one]
  rw [map_one]
  rfl

private theorem twistedRightIsometry_mul (j k : J) (a : HaarL2 L E) :
    twistedRightIsometry τ (j * k) a =
      twistedRightIsometry τ j (twistedRightIsometry τ k a) := by
  apply Lp.ext
  have hk := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving.ae_eq_comp
    (twistedRightLinear_ae τ k a)
  filter_upwards [twistedRightLinear_ae τ (j * k) a,
    twistedRightLinear_ae τ j (twistedRightLinear τ k a), hk] with x hmul hj hk
  change twistedRightLinear τ (j * k) a x =
    twistedRightLinear τ j (twistedRightLinear τ k a) x
  change twistedRightLinear τ k a (x * (j : L)) =
    τ k (a ((x * (j : L)) * (k : L))) at hk
  rw [hmul, hj, hk, Subgroup.coe_mul, mul_assoc]
  rw [map_mul]
  rfl

/-- Twisted right translation on continuous representatives. -/
def twistedRightContinuous (f : C(L, E)) (j : J) : C(L, E) :=
  ⟨fun x => τ j (f (x * (j : L))),
    (τ j).continuous.comp (f.continuous.comp (continuous_id.mul continuous_const))⟩

omit [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L]
  [BorelSpace L] in
theorem continuous_twistedRightContinuous (f : C(L, E)) :
    Continuous (twistedRightContinuous τ f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_unitary_eval τ).comp
    (continuous_fst.prodMk (f.continuous.comp
      (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))))

private theorem twistedRightIsometry_continuousToL2 (f : C(L, E)) (j : J) :
    twistedRightIsometry τ j (continuousToL2 L E f) =
      continuousToL2 L E (twistedRightContinuous τ f j) := by
  apply Lp.ext
  have hf := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)
  filter_upwards [twistedRightLinear_ae τ j (continuousToL2 L E f), hf,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (twistedRightContinuous τ f j)]
    with x hj hf hout
  change continuousToL2 L E f (x * (j : L)) = f (x * (j : L)) at hf
  change twistedRightLinear τ j (continuousToL2 L E f) x =
    continuousToL2 L E (twistedRightContinuous τ f j) x
  change continuousToL2 L E (twistedRightContinuous τ f j) x =
    twistedRightContinuous τ f j x at hout
  rw [hj, hf, hout]
  rfl

private theorem continuous_twistedRightIsometry :
    Continuous (fun p : HaarL2 L E × J => twistedRightIsometry τ p.2 p.1) := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (continuousToL2_denseRange L E) ?_ (fun j => (twistedRightIsometry τ j).isometry.lipschitzWith)
  rintro _ ⟨f, rfl⟩
  simp only [twistedRightIsometry_continuousToL2]
  exact (continuousToL2 L E).continuous.comp (continuous_twistedRightContinuous τ f)

private theorem continuous_twistedRightOrbit (a : HaarL2 L E) :
    Continuous (fun j : J => twistedRightIsometry τ j a) := by
  have h : Continuous (fun j : J => (a, j)) := continuous_const.prodMk continuous_id
  exact Continuous.comp (g := fun p : HaarL2 L E × J => twistedRightIsometry τ p.2 p.1)
    (f := fun j : J => (a, j)) (continuous_twistedRightIsometry τ) h

set_option maxHeartbeats 600000 in
/-- Right translation twisted by the given subgroup action on values. -/
def twistedRightAction : UnitaryRepresentation J (HaarL2 L E) where
  toMonoidHom :=
    { toFun := fun j => LinearIsometryEquiv.ofLinearIsometry
        (twistedRightIsometry τ j) (twistedRightIsometry τ j⁻¹).toLinearMap
        (LinearMap.ext fun a => show twistedRightIsometry τ j (twistedRightIsometry τ j⁻¹ a) = a by
          rw [← twistedRightIsometry_mul, mul_inv_cancel, twistedRightIsometry_one])
        (LinearMap.ext fun a => show twistedRightIsometry τ j⁻¹ (twistedRightIsometry τ j a) = a by
          rw [← twistedRightIsometry_mul, inv_mul_cancel, twistedRightIsometry_one])
      map_one' := LinearIsometryEquiv.ext (twistedRightIsometry_one τ)
      map_mul' := fun j k => LinearIsometryEquiv.ext (twistedRightIsometry_mul τ j k) }
  continuous_orbit := continuous_twistedRightOrbit τ

theorem twistedRightAction_ae (j : J) (a : HaarL2 L E) :
    (twistedRightAction τ j a : L → E) =ᵐ[μ] fun x => τ j (a (x * (j : L))) :=
  twistedRightLinear_ae τ j a

theorem twistedRightAction_continuousToL2 (f : C(L, E)) (j : J) :
    twistedRightAction τ j (continuousToL2 L E f) =
      continuousToL2 L E (twistedRightContinuous τ f j) :=
  twistedRightIsometry_continuousToL2 τ f j

theorem leftRegular_twistedRightAction_commute (l : L) (j : J) (a : HaarL2 L E) :
    leftRegular l (twistedRightAction τ j a) = twistedRightAction τ j (leftRegular l a) := by
  apply Lp.ext
  have hleft := (compactHaar_measurePreserving_mul_left L l⁻¹).quasiMeasurePreserving.ae_eq_comp
    (twistedRightAction_ae τ j a)
  have hright := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving.ae_eq_comp
    (leftRegular_ae l a)
  filter_upwards [leftRegular_ae l (twistedRightAction τ j a),
    twistedRightAction_ae τ j (leftRegular l a), hleft, hright] with x h₁ h₂ h₃ h₄
  change twistedRightAction τ j a (l⁻¹ * x) = τ j (a ((l⁻¹ * x) * (j : L))) at h₃
  change leftRegular l a (x * (j : L)) = a (l⁻¹ * (x * (j : L))) at h₄
  rw [h₁, h₂, h₃, h₄, mul_assoc]

set_option maxHeartbeats 600000 in
theorem mem_inducedSubspace_iff_fixed (a : HaarL2 L E) :
    a ∈ inducedSubspace J τ ↔ ∀ j, twistedRightAction τ j a = a := by
  change (∀ j : J, (fun x => τ j (a (x * (j : L)))) =ᵐ[μ] a) ↔ _
  constructor
  · intro h j
    exact Lp.ext ((twistedRightAction_ae τ j a).trans (h j))
  · intro h j
    exact (twistedRightAction_ae τ j a).symm.trans
      (Filter.EventuallyEq.of_eq (congrArg (fun b : HaarL2 L E => (b : L → E)) (h j)))

theorem inducedSubspace_isClosed : IsClosed (inducedSubspace J τ : Set (HaarL2 L E)) := by
  have hset : (inducedSubspace J τ : Set (HaarL2 L E)) =
      ⋂ j : J, {a | twistedRightAction τ j a = a} := by
    ext a
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe] using
      mem_inducedSubspace_iff_fixed τ a
  rw [hset]
  exact isClosed_iInter fun j => isClosed_eq (twistedRightAction τ j).continuous continuous_id

instance inducedSubspace_completeSpace [CompleteSpace E] : CompleteSpace (inducedSubspace J τ) :=
  (inducedSubspace_isClosed τ).isComplete.completeSpace_coe

private theorem leftRegular_mem_inducedSubspace (l : L) (a : HaarL2 L E)
    (ha : a ∈ inducedSubspace J τ) : leftRegular l a ∈ inducedSubspace J τ := by
  rw [mem_inducedSubspace_iff_fixed] at ha ⊢
  intro j
  rw [← leftRegular_twistedRightAction_commute, ha j]

private def inducedLeftEquiv (l : L) : inducedSubspace J τ ≃ₗᵢ[ℂ] inducedSubspace J τ where
  toLinearEquiv :=
    { (leftRegular l).toLinearMap.restrict (leftRegular_mem_inducedSubspace τ l) with
      invFun := fun a => ⟨leftRegular l⁻¹ (a : HaarL2 L E),
        leftRegular_mem_inducedSubspace τ l⁻¹ _ a.property⟩
      left_inv := fun a => Subtype.ext <| show leftRegular l⁻¹ (leftRegular l (a : HaarL2 L E)) = a by
        change ((leftRegular (E := E)).toMonoidHom l⁻¹ * (leftRegular (E := E)).toMonoidHom l) _ = _
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun a => Subtype.ext <| show leftRegular l (leftRegular l⁻¹ (a : HaarL2 L E)) = a by
        change ((leftRegular (E := E)).toMonoidHom l * (leftRegular (E := E)).toMonoidHom l⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl }
  norm_map' a := (leftRegular l).norm_map (a : HaarL2 L E)

/-- The left regular representation restricted to the equivariant subspace. -/
def inducedLeft : UnitaryRepresentation L (inducedSubspace J τ) where
  toMonoidHom :=
    { toFun := inducedLeftEquiv τ
      map_one' := LinearIsometryEquiv.ext fun a => Subtype.ext <| by
        change (leftRegular (E := E)).toMonoidHom 1 (a : HaarL2 L E) = a
        rw [map_one]
        rfl
      map_mul' := fun l k => LinearIsometryEquiv.ext fun a => Subtype.ext <| by
        change (leftRegular (E := E)).toMonoidHom (l * k) (a : HaarL2 L E) =
          ((leftRegular (E := E)).toMonoidHom l * (leftRegular (E := E)).toMonoidHom k) (a : HaarL2 L E)
        rw [map_mul] }
  continuous_orbit a := (leftRegular.continuous_orbit (a : HaarL2 L E)).subtype_mk _

theorem inducedLeft_coe (l : L) (a : inducedSubspace J τ) :
    (inducedLeft τ l a : HaarL2 L E) = leftRegular l (a : HaarL2 L E) := rfl

theorem inducedLeft_ae (l : L) (a : inducedSubspace J τ) :
    ((inducedLeft τ l a : HaarL2 L E) : L → E) =ᵐ[μ] fun x => (a : HaarL2 L E) (l⁻¹ * x) :=
  leftRegular_ae l (a : HaarL2 L E)

theorem hilbertInductionActions : Specs.GeoEleven.D03.TwistedRightAction.hilbertInductionActions := by
  intro L E _ _ _ _ _ _ _ _ _ _ _ J _ τ
  exact ⟨twistedRightAction τ, leftRegular, inducedLeft τ, twistedRightAction_ae τ, leftRegular_ae,
    leftRegular_twistedRightAction_commute τ, mem_inducedSubspace_iff_fixed τ,
    inducedSubspace_isClosed τ, inducedSubspace_completeSpace τ, inducedLeft_coe τ⟩

end

end GeoEleven.D03
