import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder

noncomputable section
open TopologicalSpace Set Filter Topology P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.Push
variable {d e f : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {U : Opens (Space d)} {V : Opens (Space e)} {W : Opens (Space f)}
  {F : Space d → Space e} {u : DistributionSpace 𝕜 U} {v : DistributionSpace 𝕜 V}

lemma bump {S : Set (Space d)} (hc : IsCompact S) (hs : S ⊆ U) :
    ∃ χ : TestSpace 𝕜 U, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨χ, _, A, hA, _, hχ⟩ := cutoff d U ⟨S, hc⟩ hs
  refine ⟨TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) χ, fun x hx => ?_⟩
  filter_upwards [A.isOpen.mem_nhds (hA hx)] with y hy
  change (χ y : 𝕜) = 1
  simp [hχ y hy]

lemma smoothMul (hF : ContDiffOn ℝ ∞ F U) (χ : TestSpace 𝕜 U)
    {g : Space e → 𝕜} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => χ x * g (F x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact χ.contDiff.contDiffAt.mul (hg.contDiffAt.comp x
      (hF.contDiffAt (U.isOpen.mem_nhds (χ.tsupport_subset hx))))
  · apply (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show χ y = 0 from hy]

def pull (hF : ContDiffOn ℝ ∞ F U) (χ : TestSpace 𝕜 U) (φ : TestSpace 𝕜 V) :
    TestSpace 𝕜 U :=
  ⟨fun x => χ x * φ (F x), smoothMul hF χ φ.contDiff,
   χ.hasCompactSupport.mul_right (f' := φ ∘ F),
   (tsupport_mul_subset_left (g := φ ∘ F)).trans χ.tsupport_subset⟩

lemma derivativeBound (hF : ContDiffOn ℝ ∞ F U) (χ : TestSpace 𝕜 U) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ tsupport χ, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i F U x‖ ≤ D ^ i := by
  have h (i : ℕ) := (show IsCompact (tsupport χ) from χ.hasCompactSupport).exists_bound_of_continuousOn
    ((hF.continuousOn_iteratedFDerivWithin (m := i) (by simp) U.isOpen.uniqueDiffOn).mono
      χ.tsupport_subset)
  choose C hc using h
  obtain ⟨D,hD⟩ := ((Finset.Iic n).finite_toSet.image C).bddAbove
  refine ⟨max 1 D, le_max_left _ _, fun x hx i hi hin => ?_⟩
  exact (hc i x hx).trans (((hD (mem_image_of_mem C (Finset.mem_Iic.mpr hin))).trans
    (le_max_right 1 D)).trans (le_self_pow₀ (le_max_left _ _) (by omega)))

set_option maxHeartbeats 800000 in
def stagePull (hF : ContDiffOn ℝ ∞ F U) (χ : TestSpace 𝕜 U) (K : Compacts (Space e)) :
    FixedSupport e 𝕜 K →L[𝕜] FixedSupport d 𝕜 ⟨tsupport χ, χ.hasCompactSupport⟩ := by
  let L : FixedSupport e 𝕜 K →ₗ[𝕜] FixedSupport d 𝕜 ⟨tsupport χ, χ.hasCompactSupport⟩ :=
    { toFun := fun φ => ⟨fun x => χ x * φ (F x), smoothMul hF χ φ.contDiff, by
        intro x hx
        exact (congrArg (· * φ (F x)) (image_eq_zero_of_notMem_tsupport hx)).trans (zero_mul _)⟩
      map_add' := fun φ ψ => ContDiffMapSupportedIn.ext fun x => mul_add _ _ _
      map_smul' := fun c φ => ContDiffMapSupportedIn.ext fun x => mul_left_comm _ _ _ }
  refine ⟨L, ?_⟩
  change Continuous L
  apply WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
    (ContDiffMapSupportedIn.withSeminorms ..)
  intro n
  obtain ⟨M,hM,hm⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff n
  obtain ⟨D,hD,hd⟩ := derivativeBound hF χ n
  have hD0 : 0 ≤ D := by linarith
  refine ⟨Finset.Iic n, ⟨∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * M * ((n-i).factorial * D^(n-i)), by positivity⟩, ?_⟩
  intro φ
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff 𝕜 (mul_nonneg (NNReal.coe_nonneg _) (apply_nonneg _ _)) n (L φ)).mpr
  intro x hx
  let p := ContDiffMapSupportedIn.seminorm 𝕜 (Space e) 𝕜 ⊤ K
  let C := ((Finset.Iic n).sup p) φ
  have hC : 0 ≤ C := apply_nonneg _ _
  have hu := χ.tsupport_subset hx
  have hb := norm_iteratedFDerivWithin_mul_le χ.contDiff.contDiffOn
    (φ.contDiff.comp_contDiffOn hF) U.isOpen.uniqueDiffOn hu (n := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ U.isOpen hu] at hb
  apply hb.trans
  change _ ≤ (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * M * ((n-i).factorial * D^(n-i))) * C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hg : ‖iteratedFDerivWithin ℝ (n-i) (φ ∘ F) U x‖ ≤
      (↑(n-i).factorial : ℝ) * C * D^(n-i) := by
    apply norm_iteratedFDerivWithin_comp_le φ.contDiff.contDiffOn hF (by simp)
      uniqueDiffOn_univ U.isOpen.uniqueDiffOn (mapsTo_univ _ _) hu
    · intro j hj
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜).trans
        ((show p j ≤ (Finset.Iic n).sup p from Finset.le_sup (Finset.mem_Iic.mpr (by omega))) φ)
    · exact fun j hj hj' => hd x hx j hj (by omega)
  rw [iteratedFDerivWithin_of_isOpen _ U.isOpen hu]
  calc
    _ ≤ (n.choose i : ℝ) * M * ((↑(n-i).factorial : ℝ) * C * D^(n-i)) := by
      gcongr
      · exact hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x
    _ = _ := by ring

lemma germ (hF : ContDiffOn ℝ ∞ F U) (χ : TestSpace 𝕜 U) (φ : TestSpace 𝕜 V)
    (hχ : ∀ x ∈ relativeSupport u ∩ F ⁻¹' tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1) :
    ∀ x ∈ relativeSupport u, pull hF χ φ =ᶠ[𝓝 x] (φ ∘ F) := by
  intro x hx
  by_cases h : F x ∈ tsupport φ
  · filter_upwards [hχ x ⟨hx,h⟩] with y hy
    exact (congrArg (· * φ (F y)) hy).trans (one_mul _)
  · have hc := hF.continuousOn.continuousAt (U.isOpen.mem_nhds hx.1)
    filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
    change χ y * φ (F y) = φ (F y)
    rw [show φ (F y) = 0 from hy, mul_zero]

lemma localEq {ψ ξ : TestSpace 𝕜 U}
    (h : ∀ x ∈ relativeSupport u, ψ =ᶠ[𝓝 x] ξ) : u ψ = u ξ := by
  apply AN07.supportLocality d 𝕜 U u ψ ξ (interior {y | ψ y = ξ y}) isOpen_interior
  · exact fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  · exact fun _ hy => interior_subset (s := {y | ψ y = ξ y}) hy

lemma existsGraph (hF : ContDiffOn ℝ ∞ F U) (hp : ProperOn (relativeSupport u) F V) :
    ∃ v : DistributionSpace 𝕜 V, Graph F u v := by
  have ex (φ : TestSpace 𝕜 V) : ∃ ψ : TestSpace 𝕜 U,
      ∀ x ∈ relativeSupport u, ψ =ᶠ[𝓝 x] (φ ∘ F) := by
    obtain ⟨χ,hχ⟩ := bump (𝕜 := 𝕜) (hp _ φ.hasCompactSupport φ.tsupport_subset)
      (show relativeSupport u ∩ F ⁻¹' tsupport φ ⊆ U from fun _ hx => hx.1.1)
    exact ⟨_, germ hF χ φ hχ⟩
  choose P hP using ex
  have eq (φ : TestSpace 𝕜 V) (ψ : TestSpace 𝕜 U)
      (h : ∀ x ∈ relativeSupport u, ψ =ᶠ[𝓝 x] (φ ∘ F)) : u (P φ) = u ψ :=
    localEq fun x hx => (hP φ x hx).trans (h x hx).symm
  let L : TestSpace 𝕜 V →ₗ[𝕜] 𝕜 :=
    { toFun := fun φ => u (P φ)
      map_add' := by
        intro φ ψ
        rw [← map_add]
        apply eq
        intro x hx
        filter_upwards [hP φ x hx, hP ψ x hx] with y hy hz
        exact congrArg₂ (· + ·) hy hz
      map_smul' := by
        intro c φ
        change u _ = c • u _
        rw [← map_smul]
        apply eq
        intro x hx
        filter_upwards [hP φ x hx] with y hy
        exact congrArg (c • ·) hy }
  refine ⟨⟨L, ?_⟩, eq⟩
  apply (finalTopology e 𝕜 V 𝕜 L).mpr
  intro K hK
  obtain ⟨χ,hχ⟩ := bump (𝕜 := 𝕜) (hp _ K.isCompact hK)
    (show relativeSupport u ∩ F ⁻¹' (K : Set (Space e)) ⊆ U from fun _ hx => hx.1.1)
  let J : Compacts (Space d) := ⟨tsupport χ, χ.hasCompactSupport⟩
  have H : L ∘ stageInclusion 𝕜 hK =
      u ∘ stageInclusion 𝕜 (K := J) χ.tsupport_subset ∘ stagePull hF χ K := by
    funext φ
    exact eq _ _ (germ hF χ (stageInclusion 𝕜 hK φ)
      (fun x hx => hχ x ⟨hx.1, φ.tsupport_subset hx.2⟩))
  rw [H]
  exact u.continuous.comp ((stageInclusion 𝕜 (K := J) χ.tsupport_subset).continuous.comp
    (stagePull hF χ K).continuous)

lemma openDiff (hF : ContDiffOn ℝ ∞ F U) (hp : ProperOn (relativeSupport u) F V) :
    IsOpen ((V : Set (Space e)) \ F '' relativeSupport u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨K,hK,hyK,hKV⟩ := exists_compact_subset V.isOpen hy.1
  have hc := ((hp K hK hKV).image_of_continuousOn
    (hF.continuousOn.mono fun _ hx => hx.1.1)).isClosed
  have hn : y ∉ F '' (relativeSupport u ∩ F ⁻¹' K) :=
    fun h => hy.2 (image_mono inter_subset_left h)
  filter_upwards [mem_interior_iff_mem_nhds.mp hyK, hc.isOpen_compl.mem_nhds hn] with z hz hz'
  refine ⟨hKV hz, ?_⟩
  rintro ⟨x,hx,rfl⟩
  exact hz' ⟨x,⟨hx,hz⟩,rfl⟩

lemma support (hF : ContDiffOn ℝ ∞ F U) (hp : ProperOn (relativeSupport u) F V)
    (hv : Graph F u v) : relativeSupport v ⊆ F '' relativeSupport u := by
  have hvan : VanishesOn v ((V : Set (Space e)) \ F '' relativeSupport u) := by
    intro φ hφ
    rw [hv φ 0, map_zero]
    intro x hx
    have h : F x ∉ tsupport φ := fun h => (hφ h).2 ⟨x,hx,rfl⟩
    have hc := hF.continuousOn.continuousAt (U.isOpen.mem_nhds hx.1)
    exact ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hc).symm
  intro y hy
  by_contra hn
  exact hy.2 ((largestVanishing e 𝕜 V v).2.2.2 _ (openDiff hF hp) sdiff_subset hvan
    ⟨hy.1,hn⟩)

theorem pushforward : Expected.pushforward := by
  intro d e 𝕜 _ U V F u hF _ hp
  obtain ⟨v,hv⟩ := existsGraph hF hp
  refine ⟨?_,v,hv,support hF hp hv,fun φ => ⟨?_,?_⟩⟩
  · rw [← isOpen_compl_iff]
    convert (openDiff hF hp).preimage (continuous_subtype_val (p := fun x => x ∈ V)) using 1
    ext x
    exact iff_of_eq (propext ⟨fun h => ⟨x.property,h⟩, fun h => h.2⟩)
  · exact bump (hp _ φ.hasCompactSupport φ.tsupport_subset) fun _ hx => hx.1.1
  · intro χ hχ
    exact ⟨_, fun _ => rfl, hv φ _ (germ hF χ φ hχ)⟩

theorem compact : Expected.compact := by
  intro d e 𝕜 _ U V F u hF hf hc
  apply pushforward F u hF hf
  intro K hK _
  exact hc.of_isClosed_subset
    ((hF.continuousOn.mono (show relativeSupport u ⊆ U from sdiff_subset)).preimage_isClosed_of_isClosed
      hc.isClosed hK.isClosed) inter_subset_left

theorem composition : Expected.composition := by
  intro d e f 𝕜 _ U V W F G u v hF hf hp hG hg hq hv
  refine ⟨?_,?_,?_⟩
  · intro K hK hk
    have ho := (largestVanishing e 𝕜 V v).1
    have h : relativeSupport v ∩ G ⁻¹' K =
        (F '' relativeSupport u ∩ G ⁻¹' K) ∩ (vanishingRegion v)ᶜ := by
      ext y
      constructor
      · exact fun hy => ⟨⟨support hF hp hv hy.1,hy.2⟩,hy.1.2⟩
      · rintro ⟨⟨⟨x,hx,rfl⟩,hk'⟩,hn⟩
        exact ⟨⟨hf hx.1,hn⟩,hk'⟩
    rw [h]
    exact (hq K hK hk).inter_right ho.isClosed_compl
  · intro K hK hk
    have h : relativeSupport u ∩ (G ∘ F) ⁻¹' K =
        relativeSupport u ∩ F ⁻¹' (F '' relativeSupport u ∩ G ⁻¹' K) := by
      ext x
      exact ⟨fun hx => ⟨hx.1,⟨x,hx.1,rfl⟩,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
    rw [h]
    apply hp _ (hq K hK hk)
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩
    exact hf hx.1
  intro w z hw hz
  apply ContinuousLinearMap.ext
  intro φ
  have hs : F '' relativeSupport u ∩ G ⁻¹' tsupport φ ⊆ V := by
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩
    exact hf hx.1
  obtain ⟨β,hβ⟩ := bump (𝕜 := 𝕜) (hq _ φ.hasCompactSupport φ.tsupport_subset) hs
  let ψ := pull hG β φ
  have he : ∀ y ∈ F '' relativeSupport u, ψ =ᶠ[𝓝 y] (φ ∘ G) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : G (F x) ∈ tsupport φ
    · filter_upwards [hβ _ ⟨⟨x,hx,rfl⟩,h⟩] with y hy
      exact (congrArg (· * φ (G y)) hy).trans (one_mul _)
    · have hc := hG.continuousOn.continuousAt (V.isOpen.mem_nhds (hf hx.1))
      filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
      change β y * φ (G y) = φ (G y)
      rw [show φ (G y) = 0 from hy, mul_zero]
  obtain ⟨χ,hχ⟩ := bump (𝕜 := 𝕜) (hp _ ψ.hasCompactSupport ψ.tsupport_subset)
    (show relativeSupport u ∩ F ⁻¹' tsupport ψ ⊆ U from fun _ hx => hx.1.1)
  rw [hw φ ψ (fun y hy => he y (support hF hp hv hy)), hv ψ _ (germ hF χ ψ hχ)]
  symm
  apply hz
  intro x hx
  exact (germ hF χ ψ hχ x hx).trans ((he _ ⟨x,hx,rfl⟩).comp_tendsto
    (hF.continuousOn.continuousAt (U.isOpen.mem_nhds hx.1)))

end JointAnalysis.AN11.Push
