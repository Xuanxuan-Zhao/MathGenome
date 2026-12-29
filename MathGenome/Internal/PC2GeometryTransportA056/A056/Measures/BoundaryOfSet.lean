import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BoundaryOfSet
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_DE_GIORGI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped RealInnerProductSpace ENNReal
namespace A056.BoundaryOfSet
open BoundaryOfSetSpec
set_option maxHeartbeats 1200000
variable {N k : ℕ}
private lemma dx_eval (v : Fin (k+1) → E (k+1)) :
    dx k v = (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis.det v :=
  DFunLike.congr_fun ((forgetContinuityEquiv (k+1) (k+1)).apply_symm_apply
    (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis.det) v

private def flux (k : ℕ) : E (k+1) ≃L[ℝ] Covector (k+1) k := by
  let f : E (k+1) →L[ℝ] Covector (k+1) k := (dx k).curryLeft
  have hi : Function.Injective f := by
    intro x y h
    ext i
    have hh := congrArg (fun a : Covector (k+1) k =>
      a (i.removeNth (EuclideanSpace.basisFun (Fin (k+1)) ℝ))) h
    dsimp only [f] at hh
    erw [contraction_component, contraction_component, dx_eval,
      show (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis.det
        (EuclideanSpace.basisFun (Fin (k+1)) ℝ) = 1 from Module.Basis.det_self _] at hh
    simpa using hh
  have hd : Module.finrank ℝ (E (k+1)) = Module.finrank ℝ (Covector (k+1) k) := by
    change _ = Module.finrank ℝ (E (k+1) [⋀^Fin k]→L[ℝ] ℝ)
    rw [(exteriorDualEquiv (k+1) k).finrank_eq, Module.finrank_linearMap,
      exteriorPower.finrank_eq]
    simp [Nat.choose_succ_self_right]
  exact (LinearEquiv.ofBijective f.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hd).mp hi⟩).toContinuousLinearEquiv

private def normalVector (k : ℕ) : E (k+1) →L[ℝ] ExteriorVector (k+1) k :=
  LinearMap.toContinuousLinearMap {
    toFun v := (InnerProductSpace.toDual ℝ (E (k+1)) v).comp (flux k).symm.toContinuousLinearMap
    map_add' := by intros; simp [ContinuousLinearMap.add_comp]
    map_smul' := by intros; simp [ContinuousLinearMap.smul_comp] }

private lemma pair (v X : E (k+1)) :
    normalVector k v (flux k X) = ⟪X,v⟫ := by
  change ⟪v,(flux k).symm (flux k X)⟫ = _
  rw [ContinuousLinearEquiv.symm_apply_apply, real_inner_comm]

private lemma frame (v : E (k+1)) (hv : ‖v‖ = 1) :
    ∃ (w : Fin k → E (k+1)) (t : ℝ), Orthonormal ℝ w ∧ |t| = 1 ∧
      normalVector k v = t • frameVector w ∧ ∀ i, ⟪w i,v⟫ = 0 := by
  have hu : Orthonormal ℝ (({0} : Set (Fin (k+1))).domRestrict (fun _ => v)) :=
    ⟨fun _ => hv, fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨b,hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = v := hb 0 rfl
  let w := fun i : Fin k => b i.succ
  let e := EuclideanSpace.basisFun (Fin (k+1)) ℝ
  let t := e.toBasis.det b
  have ht : t = 1 ∨ t = -1 := e.det_to_matrix_orthonormalBasis_real b
  refine ⟨w,t,b.orthonormal.comp Fin.succ (Fin.succ_injective k),by rcases ht with h|h <;> simp [h],
    ?_,fun i => by rw [← hb0]; exact b.orthonormal.2 (Fin.succ_ne_zero i)⟩
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨X,rfl⟩ := (flux k).surjective a
  rw [pair]
  let L := (frameVector w).comp (flux k).toContinuousLinearMap
  change _ = t * L X
  have hz (i : Fin k) : L (b i.succ) = 0 := by
    apply (dx k).toAlternatingMap.map_eq_zero_of_eq
      (Matrix.vecCons (b i.succ) w) (i := (0 : Fin (k+1))) (j := i.succ) _ (Fin.succ_ne_zero i).symm
    simp [w]
  have h0 : L (b 0) = t := by
    change dx k (Matrix.vecCons (b 0) w) = _
    rw [show Matrix.vecCons (b 0) w = ⇑b by funext i; cases i using Fin.cases <;> simp [w],dx_eval]
  conv_rhs => rw [← b.sum_repr' X, map_sum, Fin.sum_univ_succ]
  simp [hz,h0]
  rw [hb0]
  rw [real_inner_comm]
  rcases ht with h|h <;> rw [h] <;> ring

private lemma orient (v : E (k+1)) (hv : ‖v‖ = 1) (hk : 0 < k)
    (P : G (k+1) k) (hp : (planeSubspace P : Set _) = {z | ⟪z,v⟫ = 0}) :
    OrientsPlane (m := k) (normalVector k v) P := by
  obtain ⟨w,t,hw,ht,he,ho⟩ := frame v hv
  rw [he]
  have hu := signed_unit hw ht
  let i : Fin k := ⟨0,hk⟩
  let u := Function.update w i (t • w i)
  have eq : t • frameVector w = frameVector u := by
    apply ContinuousLinearMap.ext
    intro a
    change t • a.toAlternatingMap w = a.toAlternatingMap (Function.update w i (t • w i))
    erw [AlternatingMap.map_update_smul, Function.update_eq_self]
  refine ⟨hu,u,?_,eq⟩
  have hi : LinearIndependent ℝ u := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    intro e
    have h := hu.2
    rw [eq, exteriorLength_frame,frameLength,e,Real.sqrt_zero] at h
    exact zero_ne_one h
  change Submodule.span ℝ (range u) = planeSubspace P
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have ha (l) : w l ∈ planeSubspace P := by
      change w l ∈ (planeSubspace P : Set _)
      rw [hp]
      exact ho l
    by_cases h : j = i
    · subst j; simpa [u] using (planeSubspace P).smul_mem t (ha i)
    · simpa [u,h] using ha j
  · rw [finrank_span_eq_card hi, Fintype.card_fin,planeSubspace,P.property.2]

private lemma points {M : Set (E N)} (hm : MeasurableSet M)
    [IsLocallyFiniteMeasure ((H 0).restrict M)] (T : Current (N := N) ⊤ 0)
    (ξ : E N → ExteriorVector N 0) (hu : ∀ x ∈ M, IsUnitSimple (m := 0) (ξ x))
    (he : ∀ α : TestForm (N := N) ⊤ 0, T α = ∫ x in M, ξ x (α x) ∂H 0) :
    IsIntegerRectifiable T := by
  classical
  have hf (K : Set (E N)) (hc : IsCompact K) : (K ∩ M).Finite := by
    have h := hc.measure_lt_top (μ := (H 0).restrict M)
    rwa [H_zero,Measure.restrict_apply hc.measurableSet,Measure.count_apply_lt_top] at h
  have hc : M.Countable := by
    apply (Measure.countable_meas_level_set_pos (μ := (H 0).restrict M) measurable_id).mono
    intro x hx
    change 0 < (H 0).restrict M {x}
    simp [H_zero,Measure.restrict_apply,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx)]
  let w := M.indicator (fun x => ξ x (scalarCovector N 1))
  have hw : Function.support w ⊆ M := support_indicator_subset
  have eq (x) (hx : x ∈ M) : |w x| = 1 ∧ ∀ a : Covector N 0, ξ x a = w x * a (fun _ => 0) := by
    obtain ⟨v,t,_,ht,h⟩ := unit_frame (k := 0) (hu x hx)
    have h0 : v = fun _ => 0 := Subsingleton.elim _ _
    have h1 : w x = t := by
      unfold w
      rw [indicator_of_mem hx,h]
      change t * 1 = t
      rw [mul_one]
    rw [h1,h,h0]
    exact ⟨ht,fun _ => rfl⟩
  refine Or.inr (Or.inl ⟨rfl,w,subset_univ _,hc.mono hw,?_,?_⟩)
  · simp only [ite_true]
    refine ⟨fun x => ?_,fun K hK _ => (hf K hK).subset (inter_subset_inter_right K hw)⟩
    by_cases hx : x ∈ M
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (eq x hx).1 with h|h
      · exact ⟨1,by simp [h]⟩
      · exact ⟨-1,by simp [h]⟩
    · exact ⟨0,by simp [w,hx]⟩
  intro α
  let F := (hf _ α.hasCompactSupport).toFinset
  have hF (x) : x ∈ F ↔ x ∈ tsupport α ∧ x ∈ M := Set.Finite.mem_toFinset _
  have hz (x) (hx : x ∈ M) (hn : x ∉ F) : α x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn ((hF x).mpr ⟨h,hx⟩))
  rw [he,H_zero,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := (F : Set _)) hm
    (fun x hx => ((hF x).mp hx).2) (fun x hx => by rw [hz x hx.1 hx.2,map_zero]),
    setIntegral_finset F (by
      rw [← integrable_indicator_iff F.measurableSet,integrable_count_iff]
      exact summable_of_ne_finset_zero (s := F) (fun x hx => by simp [hx]))]
  convert hasSum_sum_of_ne_finset_zero (s := F)
    (f := fun x => w x * α x (fun _ => 0)) (fun x hn => by
      by_cases hx : x ∈ M
      · rw [hz x hx hn]; simp
      · simp [w,hx]) using 1
  apply Finset.sum_congr rfl
  intro x hx
  simp [measureReal_def,(eq x ((hF x).mp hx).2).2]
  infer_instance

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

private lemma action {M : Set (E N)} [IsLocallyFiniteMeasure ((H k).restrict M)]
    (ξ : E N → ExteriorVector N k) (hm : AEStronglyMeasurable ξ ((H k).restrict M))
    (hu : ∀ᵐ x ∂(H k).restrict M, IsUnitSimple (m := k) (ξ x)) (α : TestForm (N := N) ⊤ k) :
    orientedCurrent ⊤ k M (fun _ => 1) ξ α = ∫ x in M, ξ x (α x) ∂H k := by
  have hi : LocallyIntegrableOn ξ (univ : Set (E N)) ((H k).restrict M) := by
    apply (locallyIntegrableOn_univ.mpr (locallyIntegrable_const (μ := (H k).restrict M) (1:ℝ))).mono (g := ξ) hm
    filter_upwards [hu] with x hx
    rw [norm_one]
    exact unit_norm_le hx
  unfold orientedCurrent
  simp only [one_smul]
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hi]
  rfl

theorem top : BoundaryOfSetSpec.top := by
  intro N s hs T
  rw [← H_eq_euclideanVolume] at hs
  have : IsLocallyFiniteMeasure ((H N).restrict s) := by
    rw [H_eq_euclideanVolume]; infer_instance
  have hu : IsUnitSimple (m := N) (standardOrientation N) :=
    orthonormal_unit (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal
  have he := action (M := s) (k := N) (fun _ => standardOrientation N)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => hu)
  refine ⟨?_,by rw [← H_eq_euclideanVolume]; exact he,?_⟩
  · by_cases hn : N = 0
    · subst N
      simp only [Nat.cast_zero] at he this
      exact points (Set.toFinite s).measurableSet T _ (fun _ _ => hu) he
    have hr : CountablyRectifiable N s :=
      ⟨fun _ => univ,fun _ => id,fun _ => ⟨1,LipschitzWith.id.lipschitzOnWith⟩,by simp [Set.iUnion_const]⟩
    obtain ⟨P,_,hp,_⟩ := flatBlowup (Nat.one_le_iff_ne_zero.mpr hn) le_rfl hs hr inferInstance
    refine Or.inr (Or.inr ⟨s,fun _ => 1,fun _ => standardOrientation N,?_,rfl⟩)
    refine ⟨by omega,le_rfl,subset_univ _,hs,hr,
      locallyIntegrableOn_univ.mpr (locallyIntegrable_const (μ := (H N).restrict s) (1:ℝ)),aestronglyMeasurable_const,
      fun _ => Filter.Eventually.of_forall fun _ => ⟨1,by norm_num,by simp⟩,
      P,hp.mono fun _ h => h.2.2.2.1,Filter.Eventually.of_forall fun x =>
      ⟨hu,EuclideanSpace.basisFun (Fin N) ℝ,?_,rfl⟩⟩
    change Submodule.span ℝ (range ⇑(EuclideanSpace.basisFun (Fin N) ℝ).toBasis) = _
    rw [Module.Basis.span_eq]
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le le_top
    change Module.finrank ℝ (⊤ : Submodule ℝ (E N)) ≤ Module.finrank ℝ (planeSubspace (P x))
    rw [finrank_top,finrank_euclideanSpace_fin,planeSubspace,(P x).property.2]
  · intro h; subst N; exact currentBoundary_degreeZero T

private lemma polar {s : Set (E N)} (hs : HasLocallyFinitePerimeter univ s) :
    ∃ (μ : Measure (univ : Set (E N))) (ν : ↥(univ : Set (E N)) → E N), IsOutwardPolar s μ ν := by
  obtain ⟨he,hp,_⟩ := bvVariation_theorem isOpen_univ hs.2.2.1
  obtain ⟨D,hD⟩ := he.mp hs.2.2
  obtain ⟨hr,⟨σ,ha,hb,hd⟩,_⟩ := hp D hD
  have := hr.2.1
  refine ⟨D.variation,-σ,ha.neg.aemeasurable,by simpa using hb,D,hD,rfl,?_⟩
  intro W A hA
  have : IsFiniteMeasure (D.variation.restrict W.val) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) W.property.2.measure_lt_top⟩
  rw [hd,withDensityᵥ_apply (BV.unitInt ha (ae_restrict_of_ae hb)) hA,
    Measure.restrict_restrict hA]
  simp only [Pi.neg_apply, integral_neg, neg_neg]

private lemma castApply {i j : ℤ} (h : i = j) (g : i+1 = j+1)
    (T : Current (N := N) ⊤ (j+1)) (α : TestForm (N := N) ⊤ j) :
    cast (congrArg (Current (N := N) ⊤) h)
      (T.comp (Eq.mp (congrArg (fun r => TestForm (N := N) ⊤ i →L[ℝ] TestForm ⊤ r) g)
        (formD ⊤ i))) α = T (formD ⊤ j α) := by
  subst i
  rfl

private lemma differential (β : TestForm (N := k+1) ⊤ k) :
    ∃ X, IsBVTest univ X ∧ (∀ x, β x = flux k (X x)) ∧
      ∀ x, standardOrientation (k+1) (formD ⊤ k β x) = divergence X x := by
  let X := (flux k).symm ∘ β
  have h : ContDiff ℝ 1 X := (flux k).symm.contDiff.comp (β.contDiff.of_le (by simp))
  have he (x) : β x = flux k (X x) := ((flux k).apply_symm_apply _).symm
  refine ⟨X,⟨h,β.hasCompactSupport.comp_left (map_zero (flux k).symm),subset_univ _⟩,he,?_⟩
  intro x
  let e := EuclideanSpace.basisFun (Fin (k+1)) ℝ
  rw [formD_apply (k := k)]
  erw [show ⇑β = fun y => (dx k).curryLeft (X y) from funext he,
    contraction_divergence (dx k) (h.differentiable (by simp) x)]
  change (∑ i, fderiv ℝ X x (e i) i) * dx k e = _
  rw [dx_eval, show e.toBasis.det e = 1 from e.toBasis.det_self, mul_one,
    divergence, LinearMap.trace_eq_sum_inner _ e]
  simp_rw [← e.repr_apply_apply]
  rfl

private lemma integer {M : Set (E N)} (hm : MeasurableSet M)
    [IsLocallyFiniteMeasure ((H k).restrict M)]
    (ξ : E N → ExteriorVector N k) (hu : ∀ x ∈ M, IsUnitSimple (m := k) (ξ x))
    (hc : 0 < k → OrientedCarrier true ⊤ k M (fun _ => 1) ξ)
    (he : ∀ β : TestForm (N := N) ⊤ k,
      orientedCurrent ⊤ k M (fun _ => 1) ξ β = ∫ x in M, ξ x (β x) ∂H k) :
    IsIntegerRectifiable (orientedCurrent ⊤ k M (fun _ => 1) ξ) := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero] at *
    exact points hm _ ξ hu he
  exact Or.inr (Or.inr ⟨M,_,ξ,hc (Nat.pos_of_ne_zero hk),rfl⟩)

private lemma intCast {i j : ℤ} (h : i = j) (T : Current (N := N) ⊤ i)
    (ht : IsIntegerRectifiable (cast (congrArg (Current (N := N) ⊤) h) T)) :
    IsIntegerRectifiable T := by subst i; exact ht

theorem boundary : BoundaryOfSetSpec.boundary := by
  classical
  intro k s hs
  refine ⟨polar hs,?_⟩
  intro μ ν hp M T
  have : IsLocallyFiniteMeasure μ := by
    obtain ⟨D,hD,e,_⟩ := hp.2.2
    rw [e]
    exact ((bvVariation_theorem isOpen_univ hD.1).2.1 D hD).1.2.1
  obtain ⟨hm,hn,_⟩ := reducedBorel isOpen_univ hs hp
  obtain ⟨hr,ht,he,hg⟩ := deGiorgi isOpen_univ hs hp
  change CountablyRectifiable k M at hr
  change μ.map Subtype.val = (H k).restrict M at he
  have : IsFiniteMeasureOnCompacts ((H k).restrict M) := by
    rw [← he]
    constructor
    intro K hK
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet]
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (fun y _ => ⟨⟨y,mem_univ _⟩,rfl⟩)).measure_lt_top
  let ξ := fun x => normalVector k (reducedNormal μ ν x)
  have hv (x) (hx : x ∈ M) : ‖reducedNormal μ ν x‖ = 1 := by
    obtain ⟨v,t,h⟩ := hx.2
    rw [reducedNormal,ite_eq_left hx,t.limUnder_eq]
    exact h
  have hu (x) (hx : x ∈ M) : IsUnitSimple (m := k) (ξ x) := by
    obtain ⟨w,t,hw,hh,eq,_⟩ := frame _ (hv x hx)
    unfold ξ
    rw [eq]
    exact signed_unit hw hh
  have hξ : StronglyMeasurable ξ :=
    (normalVector k).continuous.comp_stronglyMeasurable hn.stronglyMeasurable
  have hc (hk : 0 < k) : OrientedCarrier true ⊤ k M (fun _ => 1) ξ := by
    have : Nonempty (G (k+1) k) := FlatProof.planeDefault (Nat.le_succ _)
    have ha : ∀ᵐ x ∂(H k).restrict M, ∃ P : G (k+1) k,
        HasApproxTangent M x P ∧ OrientsPlane (m := k) (ξ x) P := by
      filter_upwards [ht, ae_restrict_mem hm] with x hx hx'
      obtain ⟨P,hP,hp',_⟩ := hx
      exact ⟨P,hP,orient _ (hv x hx') hk P hp'⟩
    let P := fun x => Classical.epsilon (fun Q : G (k+1) k =>
      HasApproxTangent M x Q ∧ OrientsPlane (m := k) (ξ x) Q)
    have hb : ∀ᵐ x ∂(H k).restrict M, HasApproxTangent M x (P x) ∧
        OrientsPlane (m := k) (ξ x) (P x) := ha.mono fun _ h => Classical.epsilon_spec h
    exact ⟨by omega,by omega,subset_univ _,hm.nullMeasurableSet,hr,
      locallyIntegrableOn_univ.mpr (locallyIntegrable_const (μ := (H k).restrict M) (1:ℝ)),
      hξ.aestronglyMeasurable,fun _ => Filter.Eventually.of_forall fun _ =>
        ⟨1,by norm_num,by simp⟩,P,hb.mono fun _ h => h.1,hb.mono fun _ h => h.2⟩
  have ha := action (k := k) (M := M) ξ hξ.aestronglyMeasurable
    ((ae_restrict_mem hm).mono hu)
  let B := cast (congrArg (Current (N := k+1) ⊤) (add_sub_cancel_right (k : ℤ) 1))
    (currentBoundary T)
  have eval (β : TestForm (N := k+1) ⊤ k) : B β = ∫ x in M, ξ x (β x) ∂H k := by
    obtain ⟨X,hX,hβ,hd⟩ := differential β
    have eq : B β = T (formD ⊤ k β) :=
      castApply (add_sub_cancel_right (k : ℤ) 1) (sub_add_cancel _ _) T β
    rw [eq]
    exact ((top hs.2.1).2.1 _).trans ((integral_congr_ae
      (Filter.Eventually.of_forall hd)).trans ((hg X hX).trans (integral_congr_ae
        (Filter.Eventually.of_forall fun x => by dsimp only; rw [hβ]; exact (pair _ _).symm))))
  have eq : B = orientedCurrent ⊤ k M (fun _ => 1) ξ :=
    ContinuousLinearMap.ext fun β => (eval β).trans (ha β).symm
  refine ⟨ξ,?_,?_,hc,intCast (add_sub_cancel_right (k : ℤ) 1) (currentBoundary T) ?_,eq,eval⟩
  · let := borel (ExteriorVector (k+1) k)
    let : BorelSpace (ExteriorVector (k+1) k) := ⟨rfl⟩
    exact hξ.measurable
  · intro x hx
    refine ⟨hu x hx,fun η => ⟨fun h X => h.symm ▸ pair _ X,fun h => ?_⟩⟩
    apply ContinuousLinearMap.ext
    intro a
    obtain ⟨X,rfl⟩ := (flux k).surjective a
    exact (h X).trans (pair _ X).symm
  · change IsIntegerRectifiable B
    rw [eq]
    exact integer hm ξ hu hc ha

end A056.BoundaryOfSet
