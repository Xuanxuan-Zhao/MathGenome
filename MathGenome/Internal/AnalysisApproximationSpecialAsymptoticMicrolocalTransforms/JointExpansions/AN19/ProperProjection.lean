import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProperProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrongKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WaveClosed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
open TopologicalSpace JointAnalysis.AN07 Set Filter
open scoped Topology
namespace JointExpansions.AN19.ProperProjection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} {X : Opens (E m)} {Y : Opens (E n)}
  {w : DistributionSpace (productOpen X Y)}

private theorem cut {K : Set (E m)} (hc : IsCompact K) (hs : K ⊆ X) :
    ∃ a : TestSpace X, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, a y = 1 := by
  obtain ⟨a, _, W, hw, _, ha⟩ := P102.U4.cutoff m X ⟨K,hc⟩ hs
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM a, fun x hx => ?_⟩
  filter_upwards [W.isOpen.mem_nhds (hw hx)] with y hy
  change (a y : ℂ) = 1
  rw [ha y hy, Complex.ofReal_one]

private def Lifts (w : DistributionSpace (productOpen X Y)) (φ : TestSpace X)
    (ψ : TestSpace (productOpen X Y)) : Prop :=
  ∀ z ∈ relativeSupport w, ∀ᶠ t in 𝓝 z, ψ t = φ (splitCoords m n t).1

private lemma liftOn (hp : ProperOverFirst w) {K : Set (E m)} (hc : IsCompact K)
    (hs : K ⊆ X) : ∃ b : TestSpace Y, ∀ φ : TestSpace X, tsupport φ ⊆ K →
      Lifts w φ (productTest φ b) := by
  obtain ⟨b,hb⟩ := cut (X := Y) ((hp K hs hc).image (splitCoords m n).continuous.snd)
    (by rintro _ ⟨z,hz,rfl⟩; exact hz.1.1.2)
  refine ⟨b, fun φ hφ z hz => ?_⟩
  by_cases h : (splitCoords m n z).1 ∈ tsupport φ
  · filter_upwards [((splitCoords m n).continuous.snd.tendsto z).eventually
      (hb _ ⟨z,⟨hz,hφ h⟩,rfl⟩)] with t ht
    exact (congrArg (φ (splitCoords m n t).1 * ·) ht).trans (mul_one _)
  · filter_upwards [((splitCoords m n).continuous.fst.tendsto z).eventually
      ((isClosed_tsupport φ).isOpen_compl.eventually_mem h)] with t ht
    change φ (splitCoords m n t).1 * b _ = _
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

private lemma construct (hp : ProperOverFirst w) :
    ∃ v : DistributionSpace X, Pushes w v ∧ ∀ u, Pushes w u → u = v := by
  have ex (φ : TestSpace X) : ∃ ψ, Lifts w φ ψ := by
    obtain ⟨b,hb⟩ := liftOn hp φ.hasCompactSupport φ.tsupport_subset
    exact ⟨_,hb φ Subset.rfl⟩
  choose f hf using ex
  have eq (φ : TestSpace X) (ψ) (h : Lifts w φ ψ) : w (f φ) = w ψ := by
    apply P102.U4.supportLocality _ ℂ _ w _ _ (interior {z | f φ z = ψ z}) isOpen_interior
    · intro z hz
      exact mem_interior_iff_mem_nhds.mpr (((hf φ z hz).and (h z hz)).mono
        fun _ ht => ht.1.trans ht.2.symm)
    · exact fun _ ht => (interior_subset (s := {z | f φ z = ψ z})) ht
  let A : TestSpace X →ₗ[ℂ] ℂ := {
    toFun := fun φ => w (f φ)
    map_add' := by
      intro φ ψ
      rw [← map_add]
      apply eq
      intro z hz
      filter_upwards [hf φ z hz, hf ψ z hz] with t ht hu
      exact congrArg₂ (· + ·) ht hu
    map_smul' := by
      intro c φ
      change w _ = c • w _
      rw [← map_smul]
      apply eq
      intro z hz
      filter_upwards [hf φ z hz] with t ht
      exact congrArg (c • ·) ht }
  have cont : Continuous A := by
    apply (TestFunction.continuous_iff_continuous_comp A).mpr
    intro K hK
    obtain ⟨b,hb⟩ := liftOn hp K.isCompact hK
    have h := (operatorSeparate m n X Y (kernelOperator w)).1 b
    apply (h.comp (P102.U4.stageInclusion ℂ hK).continuous).congr
    intro φ
    exact (eq _ _ (hb (P102.U4.stageInclusion ℂ hK φ) φ.tsupport_subset)).symm
  refine ⟨⟨A,cont⟩,eq, fun u hu => ?_⟩
  ext φ
  exact hu φ _ (hf φ)

private abbrev base (m n : ℕ) (z : E (m+n)) := (splitCoords m n z).1
private abbrev hor (m n : ℕ) (ξ : E m) := (splitCoords m n).symm (ξ,0)

private lemma localLift (hp : ProperOverFirst w) {x : E m} (hx : x ∈ X)
    {U : Set (E (m+n))} (ho : IsOpen U)
    (hf : relativeSupport w ∩ base m n ⁻¹' {x} ⊆ U) :
    ∃ (φ : TestSpace X) (ψ : TestSpace (productOpen X Y)),
      (∀ᶠ y in 𝓝 x, φ y = 1) ∧ Lifts w φ ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨K,hK,hxK,hKX⟩ := exists_compact_between isCompact_singleton X.isOpen
    (singleton_subset_iff.mpr hx)
  let B := base m n '' ((relativeSupport w ∩ base m n ⁻¹' K) ∩ Uᶜ)
  have hc : IsCompact B := ((hp K hKX hK).inter_right ho.isClosed_compl).image
    (splitCoords m n).continuous.fst
  have hn : x ∉ B := by
    rintro ⟨z,⟨⟨hz,_⟩,hu⟩,he⟩
    exact hu (hf ⟨hz,he⟩)
  let V : Opens (E m) := ⟨interior K ∩ Bᶜ,isOpen_interior.inter hc.isClosed.isOpen_compl⟩
  obtain ⟨a,ha⟩ := cut (X := V) isCompact_singleton
    (singleton_subset_iff.mpr (show x ∈ V from ⟨hxK rfl,hn⟩))
  have sub : tsupport a ⊆ K := fun _ h => interior_subset (a.tsupport_subset h).1
  let φ : TestSpace X := ⟨a,a.contDiff,a.hasCompactSupport,sub.trans hKX⟩
  let W : Opens (E (m+n)) := ⟨U ∩ productOpen X Y,ho.inter (productOpen X Y).isOpen⟩
  obtain ⟨b,hb⟩ := cut (X := W) (hp _ φ.tsupport_subset φ.hasCompactSupport) (by
    intro z hz
    exact ⟨by_contra fun hu => (a.tsupport_subset hz.2).2 ⟨z,⟨⟨hz.1,sub hz.2⟩,hu⟩,rfl⟩,hz.1.1⟩)
  let ψ : TestSpace (productOpen X Y) :=
    ⟨fun t => φ (base m n t) * b t,
      (φ.contDiff.comp (splitCoords m n).contDiff.fst).mul b.contDiff,
      b.hasCompactSupport.mul_left,tsupport_mul_subset_right.trans
        (b.tsupport_subset.trans inter_subset_right)⟩
  refine ⟨φ,ψ,ha x rfl,?_,tsupport_mul_subset_right.trans
    (b.tsupport_subset.trans inter_subset_left)⟩
  intro z hz
  by_cases h : base m n z ∈ tsupport φ
  · filter_upwards [hb z ⟨hz,h⟩] with t ht
    exact (congrArg (φ (base m n t) * ·) ht).trans (mul_one _)
  · filter_upwards [((splitCoords m n).continuous.fst.tendsto z).eventually
      ((isClosed_tsupport φ).isOpen_compl.eventually_mem h)] with t ht
    change φ (splitCoords m n t).1 * b t = _
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

private lemma norm_hor (ξ : E m) : ‖hor m n ξ‖ = ‖ξ‖ := by
  have aux (z : E (m+n)) : ‖z‖ = Real.sqrt
      ((∑ i, ‖(splitCoords m n z).1 i‖ ^ 2) + (∑ i, ‖(splitCoords m n z).2 i‖ ^ 2)) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_add]
    rfl
  rw [aux, hor, ContinuousLinearEquiv.apply_symm_apply]
  simp [EuclideanSpace.norm_eq]

private lemma phase (ξ : E m) (z : E (m+n)) :
    (∑ i, (z i : ℂ) * (hor m n ξ i : ℂ)) =
      ∑ i, (base m n z i : ℂ) * (ξ i : ℂ) := by
  have aux (v : E (m+n)) :
      (∑ i, (z i : ℂ) * (v i : ℂ)) =
        (∑ i, (base m n z i : ℂ) * ((splitCoords m n v).1 i : ℂ)) +
        (∑ i, ((splitCoords m n z).2 i : ℂ) * ((splitCoords m n v).2 i : ℂ)) := by
    rw [Fin.sum_univ_add]
    rfl
  rw [aux,hor,ContinuousLinearEquiv.apply_symm_apply]
  simp

open JointAnalysis.AN11 (wavefrontSet wavefrontSet_conic wavefrontSet_isClosed
  IsOpenCone RapidDecayOn wavefrontCutoffDecay)
local notation "FT" => JointAnalysis.AN11.localizedFourier

private lemma restrictFT {v : DistributionSpace X} (hv : Pushes w v)
    {φ : TestSpace X} {ψ : TestSpace (productOpen X Y)} (hl : Lifts w φ ψ) (ξ : E m) :
    FT v φ ξ = FT w ψ (hor m n ξ) := by
  unfold JointAnalysis.AN11.localizedFourier JointAnalysis.AN11.Expected.localizedFourierValue
  dsimp only
  apply hv
  intro z hz
  filter_upwards [hl z hz] with t ht
  change Complex.exp (-2 * Real.pi * Complex.I * ∑ i, (t i : ℂ) * (hor m n ξ i : ℂ)) * ψ t =
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i, (base m n t i : ℂ) * (ξ i : ℂ)) * φ _
  rw [phase,ht]

open NormedSpace (normalize norm_normalize norm_smul_normalize normalize_smul_of_pos)

private lemma hor_smul (r : ℝ) (ξ : E m) :
    hor m n (r • ξ) = r • hor m n ξ := by
  unfold hor
  rw [← map_smul]
  simp

private lemma patch {ξ : E m} (hξ : ξ ≠ 0) {V : Set (E (m+n))}
    (ho : IsOpen V) (hv : normalize (hor m n ξ) ∈ V) :
    ∃ (L Γ : Set (E (m+n))), IsClosed L ∧ L ⊆ Metric.sphere 0 1 ∧ L ⊆ V ∧
      IsOpenCone Γ ∧ hor m n ξ ∈ Γ ∧
      ∀ η ∈ Γ, ∃ v ∈ L, ∃ t : ℝ, 0 < t ∧ η = t • v := by
  obtain ⟨B,hb,hc,hs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hv)
  let Γ := {η : E (m+n) | η ≠ 0 ∧ normalize η ∈ interior B}
  have hn : hor m n ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_hor]; exact norm_ne_zero_iff.mpr hξ)
  refine ⟨B ∩ Metric.sphere 0 1,Γ,hc.inter Metric.isClosed_sphere,inter_subset_right,
    inter_subset_left.trans hs, ⟨?_,fun h => h.1 rfl,?_⟩,
    ⟨hn,mem_interior_iff_mem_nhds.mpr hb⟩,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro η hη
    have h : ContinuousAt (normalize : E (m+n) → E (m+n)) η :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hη.1)).smul continuousAt_id
    exact inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hη.1)
      (h (isOpen_interior.mem_nhds hη.2))
  · intro η hη t ht
    exact ⟨smul_ne_zero ht.ne' hη.1, by rw [normalize_smul_of_pos ht]; exact hη.2⟩
  · intro η hη
    refine ⟨normalize η,⟨interior_subset hη.2,?_⟩,‖η‖,norm_pos_iff.mpr hη.1,
      (norm_smul_normalize η).symm⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_normalize hη.1]

theorem pushforward_conditional : Expected.pushforward := by
  intro m n X Y w hp
  obtain ⟨v,hv,hu⟩ := construct hp
  refine ⟨v,hv,hu,?_⟩
  intro x ξ hw
  have hx : x ∈ X := hw.1
  have hξ : ξ ≠ 0 := hw.2.1
  by_contra hn
  let K := relativeSupport w ∩ base m n ⁻¹' {x}
  have hk : IsCompact K := hp _ (singleton_subset_iff.mpr hx) isCompact_singleton
  let ω := normalize (hor m n ξ)
  have hpos : 0 < ‖hor m n ξ‖ := by rw [norm_hor]; exact norm_pos_iff.mpr hξ
  have hω : ω ≠ 0 := smul_ne_zero (inv_pos.mpr hpos).ne' (norm_pos_iff.mp hpos)
  let D := {q : E (m+n) × E (m+n) // q.1 ∈ productOpen X Y ∧ q.2 ≠ 0}
  obtain ⟨G,hG,he⟩ := isOpen_induced_iff.mp (wavefrontSet_isClosed w).isOpen_compl
  have sub : K ×ˢ {ω} ⊆ G := by
    rintro ⟨z,η⟩ ⟨hz,hη⟩
    change η = ω at hη
    subst η
    change (⟨(z,ω),hz.1.1,hω⟩ : D) ∈ Subtype.val ⁻¹' G
    rw [he]
    intro bad
    have hz' : (splitCoords m n z).1 = x := hz.2
    apply hn
    refine ⟨(splitCoords m n z).2,hz.1.1.2,?_⟩
    rw [← hz',Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
    exact (wavefrontSet_conic w z (hor m n ξ) _ (inv_pos.mpr hpos)).mp bad
  obtain ⟨U,V,ho,ho',hkU,hωV,hsub⟩ :=
    generalized_tube_lemma hk isCompact_singleton hG sub
  obtain ⟨φ,ψ,hφ,hl,hs⟩ := localLift hp hx ho hkU
  obtain ⟨L,Γ,hc,hsp,hLV,hΓ,hmem,hr⟩ := patch hξ ho' (hωV rfl)
  have hd : Disjoint (tsupport ψ ×ˢ L) (wavefrontSet w) := by
    apply disjoint_left.mpr
    intro p h hw'
    have h' : (⟨p,hw'.1,hw'.2.1⟩ : D) ∈ Subtype.val ⁻¹' G :=
      hsub ⟨hs h.1,hLV h.2⟩
    rw [he] at h'
    exact h' hw'
  have decay := wavefrontCutoffDecay w _ _ ψ.hasCompactSupport ψ.tsupport_subset
    hc hsp hd ψ Subset.rfl
  apply hw.2.2
  refine ⟨φ,hφ,hor m n ⁻¹' Γ,⟨hΓ.1.preimage ?_,?_,?_⟩,hmem,?_⟩
  · exact (splitCoords m n).symm.continuous.comp (continuous_id.prodMk continuous_const)
  · intro h
    apply hΓ.2.1
    have e : hor m n 0 = 0 := map_zero (splitCoords m n).symm
    exact e ▸ (show hor m n 0 ∈ Γ from h)
  · intro η hη t ht
    change hor m n (t • η) ∈ Γ
    rw [hor_smul]
    exact hΓ.2.2 _ hη t ht
  · intro N
    obtain ⟨C,hC⟩ := decay N
    refine ⟨C,fun η hη => ?_⟩
    have h := hC (hor m n η) (hr _ hη)
    rw [norm_hor] at h
    rw [restrictFT hv hl]
    exact h

end JointExpansions.AN19.ProperProjection

theorem _root_.«JointExpansions».«AN19».«ProperProjection».«pushforward» : _root_.«JointExpansions».«AN19».«ProperProjection».«Expected».«pushforward» :=
  @_root_.«JointExpansions».«AN19».«ProperProjection».«pushforward_conditional»
