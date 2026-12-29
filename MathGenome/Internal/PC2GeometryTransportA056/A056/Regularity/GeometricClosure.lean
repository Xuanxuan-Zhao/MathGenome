import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GeometricClosure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CycleDensity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerCycleTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegralPointClosure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CycleReduction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableCycleWeight
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.OrientedCycleTangent

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CycleDensity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerCycleTangent
noncomputable section
open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal Topology
namespace A056.GeometricClosure
variable {N m : ℕ}

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {n : ℕ} {k : ℤ} : ContinuousENorm (ExteriorVector n k) :=
  normInst (ExteriorVector n k)

/-- Absorb the orientation sign into one basis vector. -/
private lemma coordinates (hm : 1 ≤ m) {P : G N m} {ξ : ExteriorVector N m}
    (ho : OrientsPlane (m := m) ξ P) :
    ∃ i : E m →ₗᵢ[ℝ] E N,
      (H m).restrict (planeSubspace P : Set (E N)) = volume.map i ∧
      ∀ a : Covector N m, ξ a = standardOrientation m (exteriorPullback i.toContinuousLinearMap m a) := by
  let V := planeSubspace P
  have hd : Module.finrank ℝ V = m := P.property.2
  let B := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  let v : Fin m → E N := V.subtypeₗᵢ ∘ B
  have hv : Orthonormal ℝ v := B.orthonormal.comp_linearIsometry _
  have hvp (k) : v k ∈ planeSubspace P := (B k).property
  have orient : OrientsPlane (m := m) (frameVector v) P := by
    refine ⟨orthonormal_unit hv,v,?_,rfl⟩
    change Submodule.span ℝ (range v) = V
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hvp k)
    · rw [finrank_span_eq_card hv.linearIndependent,Fintype.card_fin,hd]
  obtain ⟨s,hs,hξ⟩ : ∃ s : ℝ, |s| = 1 ∧ ξ = s • frameVector v := by
    rcases OrientedSuperposition.orientation_sign ho orient with h|h
    · exact ⟨1,abs_one,h.trans (one_smul ℝ _).symm⟩
    · exact ⟨-1,by simp,h.trans (neg_one_smul ℝ (frameVector v)).symm⟩
  let j : Fin m := ⟨0, hm⟩
  let u := Function.update v j (s • v j)
  have hu : Orthonormal ℝ u := by
    constructor
    · intro i
      by_cases hi : i = j
      · subst i
        simp [u,norm_smul, Real.norm_eq_abs,hs,hv.1]
      simp [u,hi,hv.1]
    · intro i k h
      by_cases hi : i = j
      · subst i
        simp [u,Ne.symm h,real_inner_smul_left,hv.2 h]
      by_cases hk : k = j
      · subst k
        simp [u,hi,real_inner_smul_right,hv.2 h]
      simp [u,hi,hk,hv.2 h]
  have span : Submodule.span ℝ (range u) = planeSubspace P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i = j
      · subst i
        simpa [u] using (planeSubspace P).smul_mem s (hvp j)
      simpa [u,hi] using hvp i
    · rw [finrank_span_eq_card hu.linearIndependent,Fintype.card_fin]
      exact P.property.2.symm
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let L := b.constr ℝ u
  have e : L ∘ b = u := by ext i : 1; simp [L]
  let i := L.isometryOfOrthonormal (v := b)
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal (e.symm ▸ hu)
  refine ⟨i,?_,?_⟩
  · have hi : range i = (planeSubspace P : Set (E N)) := by
      change (LinearMap.range L : Set (E N)) = _
      rw [show LinearMap.range L = _ from b.constr_range ℝ (f := u),span]
    ext A hA
    rw [Measure.restrict_apply hA, ← hi, ← image_preimage_eq_inter_range,
      Measure.map_apply i.continuous.measurable hA]
    exact (H_affineIsometry_image i.toAffineIsometry _).trans (lebesgueVolume_apply _)
  · intro a
    rw [hξ]
    change E N [⋀^Fin m]→L[ℝ] ℝ at a
    change s • a.toAlternatingMap v = a.toAlternatingMap (L ∘ b)
    rw [e]
    unfold u
    rw [AlternatingMap.map_update_smul,Function.update_eq_self]

private lemma pairing {T : AmbientCurrent N m} {μ : Measure (E N)}
    {ξ : E N → ExteriorVector N m} (ht : IsNormalCurrent T)
    (rep : RepresentsCurrent T μ ξ) (x : E N) {χ : E N → ℝ}
    (hc : IsPushCutoff T (η x 1) χ) (α : AmbientTest N m) {r : ℝ} (hr : 0 < r) :
    smoothPushPairing T (η x r) χ α = (r ^ m)⁻¹ * ∫ y, ξ y (α (η x r y)) ∂μ := by
  let β : AmbientTest N m :=
    ⟨α ∘ η x r, α.contDiff.comp (by unfold η; fun_prop),
      α.hasCompactSupport.comp_homeomorph
        ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))),
      subset_univ _⟩
  change _ = (r ^ m)⁻¹ * ∫ y, ξ y (β y) ∂μ
  rw [← rep.2 β, ← smul_eq_mul, ← map_smul]
  apply SmoothPush.congr_on ht.1
  intro y hy
  have hc' : IsPushCutoff T (η x r) χ :=
    ⟨hc.1,hc.2.1,hc.2.2.1,fun z _ => by unfold η; fun_prop⟩
  rw [(SmoothPush.near hc' α hy).eq_of_nhds,formPullback]
  have d : HasFDerivAt (η x r) (r⁻¹ • ContinuousLinearMap.id ℝ (E N)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
  rw [d.fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  change Fin m → E N at v
  let a : E N [⋀^Fin m]→L[ℝ] ℝ := α (η x r y)
  change a.toAlternatingMap (fun j => r⁻¹ • v j) = (r ^ m)⁻¹ • a.toAlternatingMap v
  rw [AlternatingMap.map_smul_univ a.toAlternatingMap (fun _ => r⁻¹) v]
  simp

/-- Convert the scalar and vector blow-ups to the same oriented coordinates. -/
private lemma multiplicity (integer : IntegerCycleTangentSpec.integer)
    {S : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m} (data : CycleLimitData S T)
    (hm : 1 ≤ m) (ht : HasLocallyFiniteMass T)
    {ξ : E N → ExteriorVector N m}
    (rep : RepresentsCurrent T ((currentMeasure T ht).map Subtype.val) ξ)
    (x : E N) (P : G N m) (h : ℝ) (hp : 0 < h)
    (ho : OrientsPlane (m := m) (ξ x) P)
    (mass : tendstoOnCompactTests
      (blowUp m ((currentMeasure T ht).map Subtype.val) x) (𝓝[>] 0)
      (ENNReal.ofReal h • (H m).restrict (planeSubspace P : Set (E N))))
    (vec : ∀ α : AmbientTest N m,
      Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y, ξ y (α (η x r y))
        ∂((currentMeasure T ht).map Subtype.val))
        (𝓝[>] 0) (𝓝 (∫ z, ξ x (α z) ∂(ENNReal.ofReal h •
          (H m).restrict (planeSubspace P : Set (E N)))))) :
    ∃ n : ℕ, 0 < n ∧ h = n := by
  obtain ⟨i,hi,he⟩ := coordinates hm ho
  rw [hi] at mass vec
  have hz : ∃ z : ℤ, h = z := by
    apply integer data hm ht x i h hp mass
    intro χ hc α
    have lim := vec α
    rw [integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul,
      i.isometry.isClosedEmbedding.integral_map] at lim
    simp_rw [he] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (pairing data.1.2.2.2.2.1 rep x hc α hr).symm
  obtain ⟨z,rfl⟩ := hz
  have hpos : 0 < z := by exact_mod_cast hp
  exact ⟨z.toNat,by omega,by exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm⟩

private lemma cycle (bound : CycleDensity.boundSpec)
    (integer : IntegerCycleTangentSpec.integer) (hm : 1 ≤ m) (hn : m ≤ N)
    (ih : ClosureInDegree N (↑m - 1))
    (S : ℕ → AmbientCurrent N m) (T : AmbientCurrent N m) (data : CycleLimitData S T) :
    IsIntegerRectifiable T := by
  obtain ⟨ht,hk⟩ := data.1.2.2.2.2
  have hl := CycleReduction.localMass ht.1
  let μ := (currentMeasure T hl).map Subtype.val
  obtain ⟨b,hb,hd⟩ := bound N m (by omega)
  obtain ⟨M,w,hM,hr,hfin,hσ,hw,hwpos,hμ⟩ :=
    RectifiableCycleWeight.weight hm T ⟨hk,ht⟩ hl b hb (hd ih S T data hl).2
  let ν := (H m).restrict M
  let h := fun x => (w x).toReal
  have ha : AEMeasurable h ν := hw.ennreal_toReal.aemeasurable
  have hp : ∀ᵐ x ∂ν, 0 < h x :=
    hwpos.mono fun _ hx => ENNReal.toReal_pos hx.1.ne' hx.2.ne
  have he : μ = ν.withDensity (fun x => ENNReal.ofReal (h x)) := by
    refine hμ.trans (withDensity_congr_ae ?_)
    exact hwpos.mono fun _ hx => (ENNReal.ofReal_toReal hx.2.ne).symm
  have ac : ν ≪ μ := by
    rw [he]
    exact withDensity_absolutelyContinuous' ha.ennreal_ofReal
      (hp.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  obtain ⟨_,P,ξ,hP,rep,lim⟩ :=
    OrientedCycleTangent.tangent hm hn T ht hk data.2.2 hl M h
      hM.nullMeasurableSet hr hσ ha hp he
  have lim' := lim.filter_mono ac.ae_le
  have hz : ∀ᵐ x ∂ν, ∃ n : ℕ, 0 < n ∧ h x = n := by
    filter_upwards [lim',hp] with x hx hx'
    exact multiplicity integer data hm hl rep x (P x) (h x) hx' hx.2.1 hx.2.2.1 hx.2.2.2
  have : IsFiniteMeasure μ := (OrientedCycleTangent.polar T hl ht).1
  have hi : Integrable h ν := by
    have i : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
    rw [he,integrable_withDensity_iff_integrable_smul₀' ha.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at i
    apply i.congr
    filter_upwards [hp] with y hy
    simp [ENNReal.toReal_ofReal hy.le]
  have hξ : AEStronglyMeasurable ξ ν :=
    (locallyIntegrableOn_univ.mp rep.1).aestronglyMeasurable.mono_ac ac
  have carrier : OrientedCarrier true (⊤ : Opens (E N)) m M h ξ := by
    refine ⟨by omega,by omega,subset_univ _,hM.nullMeasurableSet,hr,
      hi.locallyIntegrable.locallyIntegrableOn _,hξ,fun _ => hz,P,?_,lim'.mono fun _ hx => hx.2.1⟩
    have : IsFiniteMeasure ((H m).restrict M) := isFiniteMeasure_restrict.mpr hfin.ne
    exact (ae_restrict_iff' hM).mpr
      (OrientedSuperposition.chart_to_approx hm hn hr hP inferInstance)
  refine Or.inr (Or.inr ⟨M,h,ξ,carrier,?_⟩)
  apply ContinuousLinearMap.ext
  intro α
  rw [orientedCurrent_apply carrier α,rep.2 α]
  change (∫ y, ξ y (α y) ∂μ) = _
  rw [he,OrientedCycleTangent.weightIntegral hi hp]
  rfl

theorem closure_conditional (bound : CycleDensity.boundSpec)
    (integer : IntegerCycleTangentSpec.integer) : GeometricClosureSpec.closure := by
  intro N k
  cases k with
  | negSucc j =>
    intro S T data
    have ht := data.2.2.2.2.1
    exact ⟨⟨CycleReduction.localNormal ht,
      Or.inl ((current_outside (.inl (by omega))).elim _ _),
      Or.inl ((current_outside (.inl (by omega))).elim _ _)⟩,ht⟩
  | ofNat m =>
    change ClosureInDegree N (↑m)
    induction m with
    | zero => exact IntegralPointClosure.pointClosure N
    | succ m ih =>
      have prev : ClosureInDegree N (↑(m+1 : ℕ) - 1) := by simpa using ih
      apply CycleReduction.reduction (by omega) prev
      by_cases hn : m+1 ≤ N
      · exact cycle bound integer (by omega) hn prev
      intro S T _
      exact Or.inl ((current_outside (.inr (by omega))).elim _ _)

end A056.GeometricClosure

theorem _root_.«A056».«GeometricClosure».«closure» : _root_.«A056».«GeometricClosureSpec».«closure» :=
  @_root_.«A056».«GeometricClosure».«closure_conditional» (@_root_.«A056».«CycleDensity».«bound») (@_root_.«A056».«IntegerCycleTangent».«integer»)
