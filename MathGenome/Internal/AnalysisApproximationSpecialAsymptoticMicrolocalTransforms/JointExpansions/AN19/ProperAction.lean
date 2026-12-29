import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.FspaceOpenGraph
import MathGenome.Internal.FourierSobolev.P102.U4.StrictLF
import MathGenome.Internal.FourierSobolev.P102.U4.CompactSupportExtension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.OperatorData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionOrder

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.ProperAction
open KernelLimit AmplitudeReduction
variable {n : ℕ} {U : Opens (E n)} {m : ℝ}

theorem dual (T : TestSpace U →L[ℂ] TestSpace U) :
    ∃ A : DistributionSpace U →L[ℂ] DistributionSpace U, ∀ u v, A u v = u (T v) :=
  ⟨T.precomp ℂ, fun _ _ => rfl⟩

theorem cutoff : Expected.cutoff := by
  intro n U
  obtain ⟨r,hr,hd,hrange⟩ := U.isOpen.exists_contDiff_support_eq (n := ⊤)
  have pos (x : E n) (hx : x ∈ U) : 0 < r x := by
    have hn : x ∈ Function.support r := hr.symm ▸ hx
    exact lt_of_le_of_ne (hrange ⟨x,rfl⟩).1 (Ne.symm hn)
  let F := fun x => ‖x‖ ^ 2 + (r x)⁻¹
  have hF : ContDiffOn ℝ ∞ F (U : Set _) :=
    (contDiff_norm_sq ℝ).contDiffOn.add (hd.contDiffOn.inv fun x hx => (pos x hx).ne')
  let g := fun z : E n × E n => F z.1 - F z.2
  have hg : ContDiffOn ℝ ∞ g (kernelDomain U : Set _) :=
    (hF.comp contDiffOn_fst (fun _ h => h.1)).sub
      (hF.comp contDiffOn_snd (fun _ h => h.2))
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  refine ⟨fun z => (b (g z) : ℂ),
    Complex.ofRealCLM.contDiff.comp_contDiffOn (b.contDiff.comp_contDiffOn hg),?_,?_⟩
  · intro x hx
    have hc := hg.continuousOn.continuousAt
      ((kernelDomain U).isOpen.mem_nhds (show (x,x) ∈ kernelDomain U from ⟨hx,hx⟩))
    have ht : Tendsto g (𝓝 (x,x)) (𝓝 0) := by simpa [g] using hc.tendsto
    filter_upwards [ht.eventually b.eventuallyEq_one] with z hz
    simp [show b (g z) = 1 from hz]
  intro C hCU hC
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn (hF.continuousOn.mono hCU)
  let R := |M| + 3
  have hR : 0 < R := by unfold R; positivity
  let D := Metric.closedBall (0 : E n) R ∩ {x | 1 ≤ R * r x}
  have sub : D ⊆ U := by
    rw [← hr]
    intro x hx
    have h : 1 ≤ R * r x := hx.2
    exact fun e => by norm_num [e] at h
  have mem (x : E n) (hx : x ∈ U) (h : F x ≤ R) : x ∈ D := by
    have hp := pos x hx
    unfold F at h
    constructor
    · rw [Metric.mem_closedBall,dist_zero_right]
      have : 3 ≤ R := by unfold R; linarith [abs_nonneg M]
      nlinarith [inv_pos.mpr hp]
    · change 1 ≤ R * r x
      rw [← div_le_iff₀ hp,one_div]
      linarith [sq_nonneg ‖x‖]
  refine ⟨D,sub,(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul hd.continuous)),?_⟩
  intro z hz hn
  have h : dist (g z) 0 < 2 := lt_of_not_ge fun e => hn (by simp [b.zero_of_le_dist e])
  rw [Real.dist_eq,sub_zero,abs_lt] at h
  unfold g at h
  have bound (x) (hx : x ∈ C) : F x ≤ |M| :=
    (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))
  exact ⟨fun hx => mem _ hz.2 (by unfold R; linarith [bound _ hx]),
    fun hy => mem _ hz.1 (by unfold R; linarith [bound _ hy])⟩

private theorem tested {k : E n × E n → ℂ}
    (hk : ContDiffOn ℝ ∞ k (kernelDomain U : Set _)) (φ : KernelTest U) :
    Integrable (fun z => k z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ tsupport φ
    · exact (hk.continuousOn.continuousAt ((kernelDomain U).isOpen.mem_nhds
        (φ.tsupport_subset h))).mul φ.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  · exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

theorem unique : Expected.unique := by
  rintro n U m a K L ⟨_,A,hA,k,hk,ek⟩ ⟨_,B,hB,l,hl,el⟩
  obtain rfl := KernelLimit.unique hA hB
  refine ⟨k-l,hk.sub hl,fun φ => ?_⟩
  rw [show K - L = (K - A) - (L - A) by abel, sub_apply, ek, el]
  unfold kernelPairing
  rw [← integral_sub (tested hk φ) (tested hl φ)]
  simp only [Pi.sub_apply,sub_mul]

theorem cut_amp {b : Base n → ℂ} (hb : ContDiffOn ℝ ∞ b (kernelDomain U : Set _))
    {a : Sym n} (ha : IsSymbol U m a) : IsAmplitude U m (cut b a) := by
  have hp := leftAmplitude ha
  refine ⟨hp.1,(hb.comp (xy n).contDiff.contDiffOn (fun _ h => ⟨h.1,h.2.1⟩)).mul hp.2.1,?_⟩
  intro X hxu hx Y hyu hy α γ β
  obtain ⟨S,hS,hXS,hSU⟩ := exists_compact_between (hx.prod hy)
    (kernelDomain U).isOpen (Set.prod_mono hxu hyu)
  obtain ⟨T,hT,hST,hTU⟩ := exists_compact_between hS (kernelDomain U).isOpen hSU
  obtain ⟨c,hc,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hS.isClosed hST
  let d := fun z => (c z : ℂ) * b z
  have hd : ContDiff ℝ ∞ d := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ T
    · exact (Complex.ofRealCLM.contDiff.comp hc).contDiffAt.mul
        (hb.contDiffAt ((kernelDomain U).isOpen.mem_nhds (hTU hz)))
    have eq : d =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hz] with w hw
      have hw' : w ∉ Function.support c := by rw [hs]; exact fun h => hw (interior_subset h)
      simp [d,not_not.mp (show ¬ c w ≠ 0 from hw')]
    exact contDiffAt_const.congr_of_eventuallyEq eq
  obtain ⟨C,hC,bd⟩ := (scale_amp hd hp).2.2 X hxu hx Y hyu hy α γ β
  refine ⟨C,hC,?_⟩
  intro x hx' y hy' ξ
  have eq : cut b a =ᶠ[𝓝 (x,y,ξ)] scaleBase d (left a) := by
    filter_upwards [(isOpen_interior.preimage (xy n).continuous).mem_nhds
      (show xy n (x,y,ξ) ∈ interior S from hXS ⟨hx',hy'⟩)] with w hw
    change b (xy n w) * left a w = d (xy n w) * left a w
    simp [d,(he (xy n w)).mp (interior_subset hw)]
  rw [partials_congr eq]
  exact bd x hx' y hy' ξ

theorem support_meets {b : Base n → ℂ} {a : Sym n} {K : Kernel U}
    (hK : IsAmplitudeKernel (cut b a) K) {z} (hz : z ∈ kernelSupport K)
    {W : Set (Base n)} (ho : IsOpen W) (hw : z ∈ W) :
    ∃ w ∈ W, w ∈ kernelDomain U ∧ b w ≠ 0 := by
  by_contra! h
  apply hz.2
  refine ⟨W ∩ (kernelDomain U : Set _),⟨ho.inter (kernelDomain U).isOpen,
    Set.inter_subset_right,?_⟩,hw,hz.1⟩
  intro φ hφ
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hK χ hχ φ)
  apply tendsto_const_nhds.congr'
  filter_upwards with ε
  symm
  apply integral_eq_zero_of_ae
  filter_upwards with w
  by_cases wh : w ∈ tsupport φ
  · simp [cutoffKernel,inverseFourier,cut,h w (hφ wh).1 (hφ wh).2]
  · simp [image_eq_zero_of_notMem_tsupport wh]

theorem compact_support_piece {K : Kernel U} {S : Set (Base n)}
    (hs : IsCompact S) (hu : S ⊆ kernelDomain U) : IsCompact (kernelSupport K ∩ S) := by
  unfold kernelSupport
  rw [Set.sdiff_eq,Set.inter_assoc,Set.inter_eq_self_of_subset_right
    (Set.Subset.trans Set.inter_subset_right hu)]
  exact hs.inter_left (isOpen_sUnion (fun _ h => h.1)).isClosed_compl

theorem proper_cut {b : Base n → ℂ} {a : Sym n} {K : Kernel U}
    (hb : DiagonalCutoff U b) (hK : IsAmplitudeKernel (cut b a) K) : ProperlySupported K := by
  intro C hcu hc
  obtain ⟨X,hx,hcx,hxu⟩ := exists_compact_between hc U.isOpen hcu
  obtain ⟨D,hdu,hd,bd⟩ := hb.2.2 X hxu hx
  constructor
  · have e : kernelSupport K ∩ Prod.fst ⁻¹' C = kernelSupport K ∩ C ×ˢ D := by
      ext z
      refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
      by_contra he
      obtain ⟨w,hw,hu,hn⟩ := support_meets hK h.1
        (isOpen_interior.prod hd.isClosed.isOpen_compl) ⟨hcx h.2,he⟩
      exact hw.2 ((bd w hu hn).1 (interior_subset hw.1))
    rw [e]
    exact compact_support_piece (hc.prod hd) (Set.prod_mono hcu hdu)
  · have e : kernelSupport K ∩ Prod.snd ⁻¹' C = kernelSupport K ∩ D ×ˢ C := by
      ext z
      refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      by_contra he
      obtain ⟨w,hw,hu,hn⟩ := support_meets hK h.1
        (hd.isClosed.isOpen_compl.prod isOpen_interior) ⟨he,hcx h.2⟩
      exact hw.1 ((bd w hu hn).2 (interior_subset hw.2))
    rw [e]
    exact compact_support_piece (hd.prod hc) (Set.prod_mono hdu hcu)

theorem quantize : Expected.quantize := by
  intro n U m a ha b hb
  have hp := cut_amp hb.1 ha
  obtain ⟨K,hK,_⟩ := distributionLimit hp
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude ha)
  obtain ⟨k,hk,hpair,_⟩ := regular hp hK
  refine ⟨K,hK,⟨⟨⟨k,hk,hpair⟩,fun x hx =>
    ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,cut b a,hp,hK⟩⟩,proper_cut hb hK⟩,ha,A,hA,?_⟩
  have hq : IsAmplitude U m (cut b a - left a) := by
    have e : cut b a - left a = cut (fun z => b z - 1) a := by
      funext z
      simp [cut,left,sub_mul]
    rw [e]
    exact cut_amp (hb.1.sub contDiffOn_const) ha
  apply away hq (kernel_sub hp (leftAmplitude ha) hK hA)
  intro x hx
  rw [baseSupport,mem_closure_iff_frequently]
  rw [not_frequently]
  filter_upwards [hb.2.1 x hx] with z hz
  simp [cut,left,hz]

open scoped Manifold

theorem vanish {K : Kernel U} (φ : KernelTest U)
    (h : ∀ z ∈ kernelSupport K, ∀ᶠ w in 𝓝 z, φ w = 0) : K φ = 0 := by
  classical
  let I := {W : Set (Base n) // IsOpen W ∧ W ⊆ kernelDomain U ∧
    ∀ ψ : KernelTest U, tsupport ψ ⊆ W → K ψ = 0}
  have cover : tsupport φ ⊆ ⋃ i : I, i.val := by
    intro z hz
    by_contra hn
    have mem : z ∈ kernelSupport K := by
      refine ⟨φ.tsupport_subset hz,?_⟩
      rintro ⟨W,hW,hw⟩
      exact hn (Set.mem_iUnion.mpr ⟨⟨W,hW⟩,hw⟩)
    exact (mem_closure_iff_frequently.mp hz) (by simpa using h z mem)
  obtain ⟨s,hs⟩ := φ.hasCompactSupport.elim_finite_subcover (fun i : I => i.val)
    (fun i => i.property.1) cover
  have cov : tsupport φ ⊆ ⋃ i : s, i.val.val := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Base n))
    (isClosed_tsupport φ) (fun i : s => i.val.val) (fun i => i.val.property.1) cov
  let ψ : s → KernelTest U := fun i =>
    ⟨fun w => (ρ i w : ℂ) * φ w,
      (Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff).mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
      tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have eq : φ = ∑ i, ψ i := by
    ext w
    change φ w = (FunLike.coeAddMonoidHom (KernelTest U) (Base n) ℂ (∑ i, ψ i)) w
    rw [map_sum,Finset.sum_apply]
    change φ w = ∑ i : s, (ρ i w : ℂ) * φ w
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hw : w ∈ tsupport φ
    · have e : ∑ i : s, ρ i w = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hw
      rw [e,Complex.ofReal_one,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply i.val.property.2.2
  change tsupport (fun w => (ρ i w : ℂ) * φ w) ⊆ _
  exact tsupport_mul_subset_left.trans
    ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ i)).trans (hρ i))

theorem compact_cutoff {C : Set (E n)} (hc : IsCompact C) (hu : C ⊆ U) :
    ∃ ψ : TestSpace U, ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ψ y = 1 := by
  obtain ⟨X,hX,hCX,hU⟩ := exists_compact_between hc U.isOpen hu
  obtain ⟨Y,hY,hCY,hYX⟩ := exists_compact_between hc isOpen_interior hCX
  obtain ⟨b,hb,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hY.isClosed hYX
  have sub : tsupport (fun x => (b x : ℂ)) ⊆ X := by
    apply closure_minimal _ hX.isClosed
    intro x hx
    have h : x ∈ Function.support b := fun e => hx (by simp [e])
    rw [hs] at h
    exact interior_subset h
  refine ⟨⟨_,Complex.ofRealCLM.contDiff.comp hb,
    hX.of_isClosed_subset (isClosed_tsupport _) sub, sub.trans hU⟩,fun x hx => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hCY hx)] with y hy
  change (b y : ℂ) = 1
  simp [(he y).mp (interior_subset hy)]

open P102.U4 (smoothCutoffProduct testToSmooth)
theorem insert_cutoff {K : Kernel U} (hp : ProperlySupported K) (χ : TestSpace U) :
    ∃ ψ : TestSpace U,
      (∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1) ∧
      (∀ z ∈ Prod.swap ⁻¹' kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1) ∧
      ∀ u v : TestSpace U,
        let w := smoothCutoffProduct χ (testToSmooth ℂ v)
        let t := smoothCutoffProduct ψ (testToSmooth ℂ u)
        kernelAction K u w = kernelAction K t w ∧ kernelAction K w u = kernelAction K w t := by
  obtain ⟨h₁,h₂⟩ := hp _ χ.tsupport_subset χ.hasCompactSupport
  obtain ⟨ψ,hψ⟩ := compact_cutoff (U := U)
    ((h₁.image continuous_snd).union (h₂.image continuous_fst)) (by
      rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      · exact hz.1.1.2
      · exact hz.1.1.1)
  have left (z) (hz : z ∈ kernelSupport K) (hx : z.1 ∈ tsupport χ) :
      ∀ᶠ y in 𝓝 z.2, ψ y = 1 := hψ _ (.inl ⟨z,⟨hz,hx⟩,rfl⟩)
  have right (z) (hz : z ∈ kernelSupport K) (hy : z.2 ∈ tsupport χ) :
      ∀ᶠ x in 𝓝 z.1, ψ x = 1 := hψ _ (.inr ⟨z,⟨hz,hy⟩,rfl⟩)
  refine ⟨ψ,left,fun z hz => right z.swap hz,?_⟩
  intro u v w t
  constructor
  · unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    change ∀ᶠ p : Base n in 𝓝 z, v p.1 * χ p.1 * u p.2 -
      v p.1 * χ p.1 * (u p.2 * ψ p.2) = 0
    by_cases h : z.1 ∈ tsupport χ
    · filter_upwards [continuous_snd.continuousAt.eventually (left z hz h)] with p e
      simp [e]
    · filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds h]
        with p e
      simp [image_eq_zero_of_notMem_tsupport (show p.1 ∉ tsupport χ from e)]
  · unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    change ∀ᶠ p : Base n in 𝓝 z, u p.1 * (v p.2 * χ p.2) -
      u p.1 * ψ p.1 * (v p.2 * χ p.2) = 0
    by_cases h : z.2 ∈ tsupport χ
    · filter_upwards [continuous_fst.continuousAt.eventually (right z hz h)] with p e
      simp [e]
    · filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds h]
        with p e
      simp [image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport χ from e)]

open CompactSymbolTransform

theorem localized_amplitude {K : Kernel U} {p : Amplitude n} (hp : IsAmplitude U m p)
    (hK : IsAmplitudeKernel p K) (χ ψ : TestSpace U) :
    ∃ a : Sym n, IsSymbol Set.univ m a ∧
      (∀ x ∉ tsupport χ, ∀ ξ, a (x,ξ) = 0) ∧
      ∀ u v : TestSpace (n := n) ⊤,
        kernelAction K (P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ)
          (P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ) =
          testPairing (Op a u) v := by
  let b := fun z : Base n => χ z.1 * ψ z.2
  let q := scaleBase b p
  have hb : ContDiff ℝ ∞ b :=
    (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  have hs : Function.support b ⊆ tsupport χ ×ˢ tsupport ψ := by
    intro z hz
    change χ z.1 * ψ z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hq : Supported (tsupport χ) (tsupport ψ) m q :=
    ⟨(scale_supported hb (IsCompact.union χ.hasCompactSupport ψ.hasCompactSupport)
      (Set.union_subset χ.tsupport_subset ψ.tsupport_subset)
      (hs.trans (Set.prod_mono Set.subset_union_left Set.subset_union_right)) hp).1,
      fun x y ξ h => hs (show (x,y) ∈ Function.support b from left_ne_zero_of_mul h)⟩
  obtain ⟨_,_,ha,haX,act⟩ := reduction χ.hasCompactSupport ψ.hasCompactSupport hq
  obtain ⟨Q,hQ,_⟩ := distributionLimit (U := ⊤) hq.1
  refine ⟨symbol q,ha,fun x hx ξ => Classical.byContradiction fun h => hx (haX x ξ h),?_⟩
  intro u v
  rw [← act Q hQ u v]
  obtain ⟨c,hc⟩ := exists_cutoff n
  unfold kernelAction
  apply tendsto_nhds_unique (hK c hc _)
  apply (hQ c hc _).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have e : cutoffKernel q c ε z = b z * cutoffKernel p c ε z := by
    unfold cutoffKernel inverseFourier
    change _ * (∫ ξ, _ * (b z * p (z.1,z.2,ξ) * c (ε • ξ)) ∂euclideanVolume n) = _
    rw [mul_left_comm (b z),← integral_const_mul (b z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  change cutoffKernel q c ε z * (v z.1 * u z.2) =
    cutoffKernel p c ε z * (v z.1 * χ z.1 * (u z.2 * ψ z.2))
  rw [e]
  unfold b
  ring

theorem localizes_of_amplitude {K : Kernel U} {p : Amplitude n} (hp : IsAmplitude U m p)
    (hK : IsAmplitudeKernel p K) (h : ProperlySupported K) :
    Localizes m (kernelSupport K) (kernelAction K) := by
  intro χ
  obtain ⟨ψ,hψ,_,eq⟩ := insert_cutoff h χ
  exact ⟨ψ,hψ,fun u v => (eq u v).1,localized_amplitude hp hK χ ψ⟩


def reflect (n : ℕ) : Triple n →L[ℝ] Triple n :=
  let x : Triple n →L[ℝ] E n := .fst ℝ _ _
  let t : Triple n →L[ℝ] Base n := .snd ℝ _ _
  let y := (ContinuousLinearMap.fst ℝ (E n) (E n)).comp t
  let ξ := (ContinuousLinearMap.snd ℝ (E n) (E n)).comp t
  y.prod (x.prod (-ξ))

private theorem signed_word (p : Amplitude n) (s t : List (Triple n)) :
    partials (s ++ t.map Neg.neg) p = partials (s ++ t) p ∨
    partials (s ++ t.map Neg.neg) p = -partials (s ++ t) p := by
  induction s with
  | nil =>
    simp only [List.nil_append]
    induction t with
    | nil => exact Or.inl rfl
    | cons v t ih =>
      change (fun z => fderiv ℝ (partials (t.map Neg.neg) p) z (-v)) =
        (fun z => fderiv ℝ (partials t p) z v) ∨
        (fun z => fderiv ℝ (partials (t.map Neg.neg) p) z (-v)) =
        -(fun z => fderiv ℝ (partials t p) z v)
      rcases ih with e|e
      · right; funext z; simp [e]
      · left; funext z; simp [e,fderiv_neg]
  | cons v s ih =>
    change (fun z => fderiv ℝ (partials (s ++ t.map Neg.neg) p) z v) =
      (fun z => fderiv ℝ (partials (s ++ t) p) z v) ∨
      (fun z => fderiv ℝ (partials (s ++ t.map Neg.neg) p) z v) =
      -(fun z => fderiv ℝ (partials (s ++ t) p) z v)
    rcases ih with e|e
    · left; rw [e]
    · right; funext z; simp [e,fderiv_neg]

theorem transpose_amp {p : Amplitude n} (hp : IsAmplitude U m p) :
    IsAmplitude U m (p ∘ reflect n) := by
  refine ⟨hp.1,hp.2.1.comp (reflect n).contDiff.contDiffOn
    (fun z hz => ⟨hz.2.1,hz.1,trivial⟩),?_⟩
  intro X hX hx Y hY hy α γ β
  obtain ⟨C,hC,bd⟩ := hp.2.2 Y hY hy X hX hx γ α β
  refine ⟨C,hC,?_⟩
  intro x ax y ay ξ
  let r := (coords α).map fun v => ((0 : E n),v,(0 : E n))
  let s := (coords γ).map fun v => (v,(0 : E n),(0 : E n))
  let t := (coords β).map fun v => ((0 : E n),(0 : E n),v)
  have ho := hp.1.prod (hp.1.prod (isOpen_univ (X := E n)))
  have hw : reflect n (x,y,ξ) ∈ (U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ :=
    ⟨hY ay,hX ax,trivial⟩
  rw [pull_partials ho hp.2.1 _ _ _ hw]
  have em : (((coords α).map (fun v => (v,0,0)) ++
      (coords γ).map (fun v => (0,v,0)) ++ (coords β).map (fun v => (0,0,v))).map
        (reflect n)) = (r ++ s) ++ t.map Neg.neg := by
    simp [r,s,t,List.map_map,Function.comp_def,reflect]
  have en : ‖partials ((r ++ s) ++ t.map Neg.neg) p (reflect n (x,y,ξ))‖ =
      ‖partials ((r ++ s) ++ t) p (reflect n (x,y,ξ))‖ := by
    rcases signed_word p (r ++ s) t with e|e <;> simp only [e,Pi.neg_apply,norm_neg]
  rw [em,en,partials_perm ho hp.2.1 ((List.perm_append_comm (l₁ := r) (l₂ := s)).append_right t) hw]
  have h := bd y ay x ax (-ξ)
  rw [show rho (-ξ) = rho ξ by simp [rho]] at h
  exact h

theorem transpose_action {K L : Kernel U} {p : Amplitude n}
    (hK : IsAmplitudeKernel p K) (hL : IsAmplitudeKernel (p ∘ reflect n) L) :
    flip (kernelAction K) = kernelAction L := by
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ := fun x => (b x : ℂ)
  have hc : FrequencyCutoff χ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),?_⟩
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [χ,show b x = 1 from hx]
  funext u v
  apply tendsto_nhds_unique (hK χ hc (kernelTensor u v))
  apply (hL χ hc (kernelTensor v u)).congr'
  filter_upwards with ε
  unfold kernelPairing euclideanVolume
  rw [← integral_prod_swap (fun z => cutoffKernel p χ ε z * kernelTensor u v z)]
  apply integral_congr_ae
  filter_upwards with z
  have e : cutoffKernel (p ∘ reflect n) χ ε z = cutoffKernel p χ ε z.swap := by
    unfold cutoffKernel inverseFourier euclideanVolume
    congr 1
    rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with ξ
    change Complex.exp (Complex.I * (dot (z.1 - z.2) (-ξ) : ℂ)) *
      (p (z.2,z.1,- -ξ) * χ (ε • -ξ)) = _
    simp [χ,smul_neg,b.neg,dot,inner_neg_right,inner_sub_left,neg_sub]
  rw [e]
  change _ * (v z.1 * u z.2) = _ * (u z.2 * v z.1)
  rw [mul_comm (v z.1)]

theorem localization_of_amplitude {K : Kernel U} {p : Amplitude n} (hp : IsAmplitude U m p)
    (hK : IsAmplitudeKernel p K) (h : ProperlySupported K) :
    Localizes m (kernelSupport K) (kernelAction K) ∧
      Localizes m (Prod.swap ⁻¹' kernelSupport K) (flip (kernelAction K)) := by
  refine ⟨localizes_of_amplitude hp hK h,?_⟩
  intro χ
  obtain ⟨ψ,_,hψ,eq⟩ := insert_cutoff h χ
  refine ⟨ψ,hψ,fun u v => (eq u v).2,?_⟩
  obtain ⟨L,hL,_⟩ := distributionLimit (transpose_amp hp)
  rw [transpose_action hK hL]
  exact localized_amplitude (transpose_amp hp) hL χ ψ


private theorem freq_compact_amp {p : Amplitude n} (hd : ContDiff ℝ ∞ p)
    {S : Set (E n)} (hc : IsCompact S) (hs : ∀ z : Triple n, z.2.2 ∉ S → p z = 0) :
    IsAmplitude U m p := by
  refine ⟨U.isOpen,hd.contDiffOn,?_⟩
  intro X _ hx Y _ hy α γ β
  let ds : List (Triple n) := (coords α).map (fun v => (v,0,0)) ++
    (coords γ).map (fun v => (0,v,0)) ++ (coords β).map (fun v => (0,0,v))
  let r := m - (∑ i, β i : ℕ)
  have hρ : Continuous (fun z : Triple n => rho z.2.2 ^ r) := by
    apply Continuous.rpow_const _ (fun z => .inl (rho_pos _).ne')
    unfold rho
    fun_prop
  have hd' := (smooth_partials isOpen_univ hd.contDiffOn ds).continuousOn
  have cont : Continuous (fun z : Triple n => ‖partials ds p z‖ / rho z.2.2 ^ r) :=
    (continuousOn_univ.mp hd').norm.div hρ (fun z => (Real.rpow_pos_of_pos (rho_pos _) _).ne')
  obtain ⟨C,hC⟩ := (hx.prod (hy.prod hc)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro x ax y ay ξ
  change ‖partials ds p (x,y,ξ)‖ ≤ |C| * rho ξ ^ r
  by_cases h : ξ ∈ S
  · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (rho_pos _) _)]
    exact (le_abs_self _).trans ((hC (x,y,ξ) ⟨ax,ay,h⟩).trans (le_abs_self _))
  have e : p =ᶠ[𝓝 (x,y,ξ)] 0 := by
    filter_upwards [(hc.isClosed.isOpen_compl.preimage
      (continuous_snd.comp (continuous_snd (X := E n)))).mem_nhds h] with z hz using hs z hz
  have ez : partials ds (0 : Amplitude n) = 0 := by
    clear e
    induction ds with
    | nil => rfl
    | cons v t ih =>
      change (fun z => fderiv ℝ (partials t (0 : Amplitude n)) z v) = 0
      rw [ih]
      ext; simp
  rw [partials_congr e,ez,Pi.zero_apply,norm_zero]
  exact mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (rho_pos _) _).le

theorem smooth_amplitude {g : Base n → ℂ} (hg : ContDiff ℝ ∞ g) (U : Opens (E n)) (m : ℝ) :
    ∃ p, IsAmplitude U m p ∧ ∀ L : Kernel U, IsAmplitudeKernel p L →
      ∀ φ : KernelTest U, L φ = kernelPairing g φ := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let c := fun ξ => (b.normed volume ξ : ℂ)
  have hd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have hi : Integrable c := b.integrable_normed.ofReal
  have he : ∫ ξ, c ξ = 1 := by simp [c,integral_complex_ofReal,b.integral_normed]
  let d := (2 * (Real.pi : ℂ)) ^ n
  have hn : d ≠ 0 := by unfold d; exact pow_ne_zero _ (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  let p := fun w : Triple n => Complex.exp (-(Complex.I * (dot (w.1-w.2.1) w.2.2 : ℂ))) *
    (d * g (w.1,w.2.1) * c w.2.2)
  have hp : IsAmplitude U m p := by
    apply freq_compact_amp _ (b.hasCompactSupport_normed (μ := volume))
    · intro w hw
      simp [p,c,image_eq_zero_of_notMem_tsupport hw]
    · unfold p dot
      apply ContDiff.mul _ (by fun_prop)
      apply ContDiff.cexp
      apply ContDiff.neg
      apply ContDiff.mul contDiff_const
      exact Complex.ofRealCLM.contDiff.comp (by apply ContDiff.inner ℝ <;> fun_prop : ContDiff ℝ ∞ (fun w : Triple n => inner ℝ (w.1-w.2.1) w.2.2))
  refine ⟨p,hp,?_⟩
  intro L hL φ
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hL χ hχ φ)
  have ht := (remove_cutoff hχ hi).mul_const (kernelPairing g φ)
  rw [he,one_mul] at ht
  apply ht.congr'
  filter_upwards with ε
  let J := ∫ ξ, c ξ * χ (ε • ξ)
  have eq (z : Base n) : cutoffKernel p χ ε z = J * g z := by
    change d⁻¹ * (∫ ξ, Complex.exp (Complex.I * (dot (z.1-z.2) ξ : ℂ)) *
      (p (z.1,z.2,ξ) * χ (ε • ξ))) = _
    rw [inv_mul_eq_iff_eq_mul₀ hn,mul_left_comm d]
    unfold J
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold p
    rw [← mul_assoc,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    ring
  unfold kernelPairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [eq,mul_assoc]

private theorem add_amp {p q : Amplitude n} (hp : IsAmplitude U m p)
    (hq : IsAmplitude U m q) : IsAmplitude U m (p+q) := by
  refine ⟨hp.1,hp.2.1.add hq.2.1,?_⟩
  intro X hx cx Y hy cy α γ β
  obtain ⟨A,ha,ba⟩ := hp.2.2 X hx cx Y hy cy α γ β
  obtain ⟨B,hb,bb⟩ := hq.2.2 X hx cx Y hy cy α γ β
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  intro x ax y ay ξ
  rw [add_partials hp.1 hp.2.1 hq.2.1 _ (show (x,y,ξ) ∈
    (U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ from ⟨hx ax,hy ay,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ba x ax y ay ξ) (bb x ax y ay ξ))

private def Realized (m : ℝ) (L : Kernel U) := ∃ p, IsAmplitude U m p ∧ IsAmplitudeKernel p L

private theorem realized_zero (m : ℝ) (U : Opens (E n)) : Realized m (0 : Kernel U) := by
  have hp : IsAmplitude U m (0 : Amplitude n) :=
    freq_compact_amp contDiff_const (isCompact_empty (X := E n)) (fun _ _ => rfl)
  obtain ⟨K,hK,_⟩ := distributionLimit hp
  exact ⟨0,hp,by simpa using kernel_sub hp hp hK hK⟩

private theorem realized_add {K L : Kernel U} (hK : Realized m K) (hL : Realized m L) :
    Realized m (K + L) := by
  obtain ⟨p,hp,ep⟩ := hK
  obtain ⟨q,hq,eq⟩ := hL
  have hz : IsAmplitude U m (0 : Amplitude n) :=
    freq_compact_amp contDiff_const (isCompact_empty (X := E n)) (fun _ _ => rfl)
  have ez : IsAmplitudeKernel (0 : Amplitude n) (0 : Kernel U) := by
    simpa using kernel_sub hp hp ep ep
  have hn : IsAmplitude U m (-q) := by
    have e : -q = scaleBase (fun _ => -1) q := by funext z; simp [scaleBase]
    rw [e]
    exact scale_amp contDiff_const hq
  have en : IsAmplitudeKernel (-q) (-L) := by simpa using kernel_sub hz hq ez eq
  exact ⟨p+q,add_amp hp hq,by simpa using kernel_sub hp hn ep en⟩

private def Patch (m : ℝ) (K : Kernel U) (W : Set (Base n)) : Prop :=
  IsOpen W ∧ ∃ L : Kernel U, Realized m L ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = L φ

private theorem patch_cover {K : Kernel U} (h : IsPsi m K) (z : Base n)
    (hz : z ∈ kernelDomain U) : ∃ W, Patch m K W ∧ z ∈ W := by
  rcases z with ⟨x,y⟩
  by_cases he : x = y
  · subst y
    obtain ⟨V,hx,L,⟨hv,eq⟩,p,hp,hL⟩ := h.2 x hz.1
    obtain ⟨S,hS,hxS,hSV⟩ := exists_compact_between (isCompact_singleton (x := x))
      V.isOpen (Set.singleton_subset_iff.mpr hx)
    obtain ⟨X,q,hX,_,hq,agree,_⟩ := AmplitudeReduction.localization hp S hSV hS
    have ha : IsAmplitude U m q := by
      refine ⟨U.isOpen,hq.1.2.1.mono (Set.prod_mono (Set.subset_univ _)
        (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)),?_⟩
      exact fun C _ hc D _ hd => hq.1.2.2 C (Set.subset_univ _) hc D (Set.subset_univ _) hd
    obtain ⟨Q,hQ,_⟩ := distributionLimit ha
    refine ⟨interior S ×ˢ interior S,⟨isOpen_interior.prod isOpen_interior,Q,⟨q,ha,hQ⟩,?_⟩,
      hxS rfl,hxS rfl⟩
    intro φ hφ
    have sub : tsupport φ ⊆ S ×ˢ S := hφ.trans (Set.prod_mono interior_subset interior_subset)
    let ψ : KernelTest V := ⟨φ,φ.contDiff,φ.hasCompactSupport,sub.trans (Set.prod_mono hSV hSV)⟩
    change K (extendKernelTest hv ψ) = _
    rw [eq]
    obtain ⟨χ,hχ⟩ := exists_cutoff n
    apply tendsto_nhds_unique (hL χ hχ ψ)
    apply (hQ χ hχ φ).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with w
    change cutoffKernel q χ ε w * φ w = cutoffKernel p χ ε w * φ w
    by_cases hw : w ∈ tsupport φ
    · have e : ∀ ξ, q (w.1,w.2,ξ) = p (w.1,w.2,ξ) := subset_of_mem_nhdsSet agree (sub hw)
      simp only [cutoffKernel,e]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨k,hk,ek⟩ := h.1
  have hw : (x,y) ∈ offDiag U := ⟨hz,he⟩
  obtain ⟨S,hS,hxS,hSU⟩ := exists_compact_between (isCompact_singleton (x := (x,y)))
    (open_offDiag U) (Set.singleton_subset_iff.mpr hw)
  obtain ⟨T,hT,hST,hTU⟩ := exists_compact_between hS (open_offDiag U) hSU
  obtain ⟨c,hc,_,hs,ec⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hS.isClosed hST
  let g := fun z => (c z : ℂ) * k z
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzt : z ∈ T
    · exact (Complex.ofRealCLM.contDiff.comp hc).contDiffAt.mul
        (hk.contDiffAt ((open_offDiag U).mem_nhds (hTU hzt)))
    have e : g =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hzt] with w hw'
      have h0 : w ∉ Function.support c := by rw [hs]; exact fun ha => hw' (interior_subset ha)
      simp [g,not_not.mp (show ¬ c w ≠ 0 from h0)]
    exact contDiffAt_const.congr_of_eventuallyEq e
  obtain ⟨p,hp,ep⟩ := smooth_amplitude hg U m
  obtain ⟨Q,hQ,_⟩ := distributionLimit hp
  refine ⟨interior S,⟨isOpen_interior,Q,⟨p,hp,hQ⟩,?_⟩,hxS rfl⟩
  intro φ hφ
  rw [ek φ (hφ.trans (interior_subset.trans hSU)),ep Q hQ]
  apply integral_congr_ae
  filter_upwards with w
  by_cases wh : w ∈ tsupport φ
  · simp [g,(ec w).mp (interior_subset (hφ wh))]
  · simp [image_eq_zero_of_notMem_tsupport wh]

private def weightedTest (b : Base n → ℂ) (hb : ContDiff ℝ ∞ b) (φ : KernelTest U) :
    KernelTest U :=
  ⟨fun w => b w * φ w,hb.mul φ.contDiff,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩

private theorem weighted_patch {K : Kernel U} {W : Set (Base n)} (h : Patch m K W)
    (b : Base n → ℂ) (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ W) :
    ∃ L : Kernel U, Realized m L ∧ ∀ φ, L φ = K (weightedTest b hb φ) := by
  obtain ⟨_,Q,⟨p,hp,hQ⟩,eq⟩ := h
  obtain ⟨L,hL,_⟩ := distributionLimit (scale_amp hb hp)
  refine ⟨L,⟨_,scale_amp hb hp,hL⟩,?_⟩
  intro φ
  rw [eq _ (tsupport_mul_subset_left.trans hs)]
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hL χ hχ φ)
  apply (hQ χ hχ (weightedTest b hb φ)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have e : cutoffKernel (scaleBase b p) χ ε z = b z * cutoffKernel p χ ε z := by
    unfold cutoffKernel inverseFourier
    change _ * (∫ ξ, _ * (b z * p (z.1,z.2,ξ) * χ (ε • ξ)) ∂euclideanVolume n) = _
    rw [mul_left_comm (b z),← integral_const_mul (b z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  rw [e]
  change _ * (b z * φ z) = _
  ring

theorem compact_representation {K : Kernel U} (h : IsPsi m K)
    {S : Set (Base n)} (hc : IsCompact S) (hu : S ⊆ kernelDomain U) :
    ∃ (p : Amplitude n) (L : Kernel U), IsAmplitude U m p ∧ IsAmplitudeKernel p L ∧
      ∀ φ : KernelTest U, tsupport φ ⊆ S → K φ = L φ := by
  classical
  let I := {W : Set (Base n) // Patch m K W}
  have cover : S ⊆ ⋃ i : I, i.val := by
    intro z hz
    obtain ⟨W,hW,hw⟩ := patch_cover h z (hu hz)
    exact Set.mem_iUnion.mpr ⟨⟨W,hW⟩,hw⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i : I => i.val) (fun i => i.property.1) cover
  have cov : S ⊆ ⋃ i : s, i.val.val := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Base n))
    hc.isClosed (fun i : s => i.val.val) (fun i => i.val.property.1) cov
  let b := fun (i : s) w => (ρ i w : ℂ)
  have hb (i : s) : ContDiff ℝ ∞ (b i) :=
    Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff
  choose Q hQ eQ using fun i : s => weighted_patch i.val.property (b i) (hb i)
    ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ i)).trans (hρ i))
  have sumQ (t : Finset s) : Realized m (∑ i ∈ t, Q i) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact realized_zero m U
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact realized_add (hQ i) ih
  obtain ⟨p,hp,ep⟩ := sumQ Finset.univ
  refine ⟨p,_,hp,ep,?_⟩
  intro φ hφ
  have eq : φ = ∑ i, weightedTest (b i) (hb i) φ := by
    ext w
    change φ w = (FunLike.coeAddMonoidHom (KernelTest U) (Base n) ℂ
      (∑ i, weightedTest (b i) (hb i) φ)) w
    rw [map_sum,Finset.sum_apply]
    change φ w = ∑ i : s, (ρ i w : ℂ) * φ w
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hw : w ∈ tsupport φ
    · have e : ∑ i : s, ρ i w = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (hφ hw)
      rw [e,Complex.ofReal_one,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  conv_lhs => rw [eq,map_sum]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => (eQ i φ).symm

theorem tensor_support (u v : TestSpace U) :
    tsupport (kernelTensor v u) ⊆ tsupport v ×ˢ tsupport u := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  change v z.1 * u z.2 ≠ 0 at hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩

theorem local_rectangle {K : Kernel U} (h : IsPsi m K) (χ ψ : TestSpace U) :
    ∃ (p : Amplitude n) (L : Kernel U), IsAmplitude U m p ∧ IsAmplitudeKernel p L ∧
      ∀ u v : TestSpace (n := n) ⊤,
        let a := P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ
        let b := P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ
        kernelAction K a b = kernelAction L a b ∧ kernelAction K b a = kernelAction L b a := by
  have hc : IsCompact (tsupport χ ∪ tsupport ψ) := IsCompact.union χ.hasCompactSupport ψ.hasCompactSupport
  have hu := Set.union_subset χ.tsupport_subset ψ.tsupport_subset
  obtain ⟨p,L,hp,hL,eq⟩ := compact_representation h (hc.prod hc) (Set.prod_mono hu hu)
  refine ⟨p,L,hp,hL,?_⟩
  intro u v a b
  have ha : tsupport a ⊆ tsupport χ ∪ tsupport ψ :=
    tsupport_mul_subset_right.trans Set.subset_union_right
  have hb : tsupport b ⊆ tsupport χ ∪ tsupport ψ :=
    tsupport_mul_subset_right.trans Set.subset_union_left
  exact ⟨eq _ ((tensor_support a b).trans (Set.prod_mono hb ha)),
    eq _ ((tensor_support b a).trans (Set.prod_mono ha hb))⟩

theorem localization : Expected.localization := by
  intro n U m K h
  constructor
  · intro χ
    obtain ⟨ψ,hψ,_,eq⟩ := insert_cutoff h.2 χ
    obtain ⟨p,L,hp,hL,e⟩ := local_rectangle h.1 χ ψ
    obtain ⟨a,ha,hs,act⟩ := localized_amplitude hp hL χ ψ
    exact ⟨ψ,hψ,fun u v => (eq u v).1,a,ha,hs,fun u v => (e u v).1.trans (act u v)⟩
  · intro χ
    obtain ⟨ψ,_,hψ,eq⟩ := insert_cutoff h.2 χ
    obtain ⟨p,L,hp,hL,e⟩ := local_rectangle h.1 χ ψ
    obtain ⟨Q,hQ,_⟩ := distributionLimit (transpose_amp hp)
    obtain ⟨a,ha,hs,act⟩ := localized_amplitude (transpose_amp hp) hQ χ ψ
    rw [← transpose_action hL hQ] at act
    exact ⟨ψ,hψ,fun u v => (eq u v).2,a,ha,hs,fun u v => (e u v).2.trans (act u v)⟩

private theorem continuous_meas {V : Type} [NormedAddCommGroup V] {f : E n → V} (h : Continuous f) :
    AEStronglyMeasurable f volume := h.aestronglyMeasurable

set_option maxHeartbeats 600000 in
theorem smooth_op {a : Sym n} (ha : IsSymbol Set.univ m a)
    (u : TestSpace (n := n) ⊤) : ContDiff ℝ ∞ (Op a u) := by
  let F := phaseInput a u
  let G := fun (j : ℕ) (x : E n) => ∫ ξ, iteratedFDeriv ℝ j (F ξ) x
  have step (j : ℕ) (x : E n) :
      HasFDerivAt (G j) (∫ ξ, fderiv ℝ (iteratedFDeriv ℝ j (F ξ)) x) x := by
    obtain ⟨B,hB,bd⟩ := absolute ha u (j+1) (Metric.closedBall x 1)
      (Set.subset_univ _) (isCompact_closedBall _ _)
    have meas : Continuous (fun ξ => fderiv ℝ (iteratedFDeriv ℝ j (F ξ)) x) := by
      have h : Continuous (fun ξ => iteratedFDeriv ℝ (j+1) (F ξ) x) :=
        continuous_iff_continuousAt.mpr fun ξ =>
          (phase_smooth ha u (j+1) (show x ∈ (⊤ : Opens (E n)) from trivial) ξ).continuousAt.comp
            (f := fun η => (η,x)) (by fun_prop)
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E n) ℂ
      exact (show (fun ξ => fderiv ℝ (iteratedFDeriv ℝ j (F ξ)) x) =
        (fun ξ => e (iteratedFDeriv ℝ (j+1) (F ξ) x)) by
          funext ξ; exact (e.apply_symm_apply _).symm) ▸ (e.continuous.comp h)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y ξ => iteratedFDeriv ℝ j (F ξ) y)
      (F' := fun y ξ => fderiv ℝ (iteratedFDeriv ℝ j (F ξ)) y)
      (Metric.closedBall_mem_nhds x one_pos) _ (phase_integrable_all ha u j trivial)
      (by exact continuous_meas (V := E n →L[ℝ] (E n [×j]→L[ℝ] ℂ)) meas) _ hB
    · filter_upwards with ξ y _
      have h : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j (F ξ)) y :=
        (phase_smooth ha u j (show y ∈ (⊤ : Opens (E n)) from trivial) ξ).comp y
          (f := fun t => (ξ,t)) (by fun_prop)
      exact (h.differentiableAt (by simp)).hasFDerivAt
    · filter_upwards with y
      exact (phase_integrable_all ha u j (x := y) trivial).aestronglyMeasurable
    · filter_upwards with ξ y hy
      simpa only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,
        LinearIsometryEquiv.norm_map] using bd ξ y hy
  let f := fun x => ∫ ξ, F ξ x
  have eq (j : ℕ) : iteratedFDeriv ℝ j f = G j := by
    induction j with
    | zero =>
      funext x
      exact ((continuousMultilinearCurryFin0 ℝ (E n) ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun ξ => F ξ x)).symm
    | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply,(step j x).fderiv]
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E n) ℂ).symm
      exact (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (E := E n →L[ℝ] (E n [×j]→L[ℝ] ℂ))
        (F := E n [×(j+1)]→L[ℝ] ℂ) e.toLinearIsometry
        (fun ξ => fderiv ℝ (iteratedFDeriv ℝ j (F ξ)) x)).symm
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro j _
    rw [eq]
    exact fun x => (step j x).differentiableAt
  exact (contDiff_const (c := coeff n)).mul hf

private def pairCLM (v : TestSpace U) : DistributionSpace U :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume v

private theorem pair_apply (v u : TestSpace U) : pairCLM v u = testPairing u v :=
  TestFunction.integralAgainstBilinCLM_eq_integral (B := ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (f := u) (φ := v)
    (v.continuous.locallyIntegrable.locallyIntegrableOn _)

private theorem pair_comm (u v : TestSpace U) : pairCLM v u = pairCLM u v := by
  rw [pair_apply,pair_apply]
  exact integral_congr_ae (.of_forall fun x => mul_comm (u x) (v x))

private theorem pair_ext {u v : TestSpace U} (h : ∀ w : TestSpace U, pairCLM w u = pairCLM w v) :
    u = v := by
  let f := u - v
  let w : TestSpace U :=
    ⟨fun x => starRingEnd ℂ (f x),Complex.conjCLE.contDiff.comp f.contDiff,
      f.hasCompactSupport.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero (starRingEnd ℂ)) f).trans f.tsupport_subset⟩
  have hz : pairCLM w f = 0 := by rw [show f = u-v from rfl,map_sub,h,sub_self]
  rw [pair_apply] at hz
  have eq : (∫ x, ‖f x‖ ^ 2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← hz,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    change (↑(‖f x‖ ^ 2) : ℂ) = f x * starRingEnd ℂ (f x)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply sub_eq_zero.mp
  ext x
  change f x = 0
  by_contra hx
  have hc : Continuous (fun x => ‖f x‖ ^ 2) := f.continuous.norm.pow 2
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    hc.integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left
      (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  exact (integral_pos_of_integrable_nonneg_nonzero hc hi (fun _ => sq_nonneg _)
    (x := x) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).ne' eq

variable {B : TestSpace U → TestSpace U → ℂ} {R R' : Set (Base n)}

private def times (χ u : TestSpace U) := smoothCutoffProduct χ (testToSmooth ℂ u)

private theorem times_one {C : Set (E n)} {χ u : TestSpace U}
    (hχ : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1) (hu : tsupport u ⊆ C) :
    times χ u = u := by
  ext x
  change u x * χ x = u x
  by_cases hx : x ∈ tsupport u
  · rw [(hχ _ (hu hx)).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem test_output (h : Localizes m R B) (ht : Localizes m R' (flip B))
    {C : Set (E n)} (hc : IsCompact C) (hu : C ⊆ U) :
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧ ∀ u : TestSpace U, tsupport u ⊆ C →
      ∃ w : TestSpace U, tsupport w ⊆ D ∧ ∀ v : TestSpace U, B u v = pairCLM v w := by
  obtain ⟨η,hη⟩ := compact_cutoff hc hu
  obtain ⟨χ,_,ins,_⟩ := ht η
  obtain ⟨ψ,_,ins',a,ha,hs,act⟩ := h χ
  refine ⟨tsupport χ,χ.tsupport_subset,χ.hasCompactSupport,?_⟩
  intro u huc
  let extU := fun u : TestSpace U => (⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩ :
    TestSpace (n := n) ⊤)
  have sub : tsupport (Op a (extU u)) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    simp [Op,inverseFourier,hs x e]
  let w : TestSpace U := ⟨_,smooth_op ha (extU u),IsCompact.of_isClosed_subset
    χ.hasCompactSupport (isClosed_tsupport _) sub,sub.trans χ.tsupport_subset⟩
  refine ⟨w,sub,?_⟩
  intro v
  have e := ins v u
  change B (times η u) v = B (times η u) (times χ v) at e
  rw [times_one hη huc] at e
  rw [pair_apply,e]
  exact (ins' u v).trans (act (extU u) (extU v))

private def TestBound (T : TestSpace U → TestSpace U) :=
  ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ u : TestSpace U, tsupport u ⊆ C → tsupport (T u) ⊆ D

private theorem test_map (h : Localizes m R B) (ht : Localizes m R' (flip B))
    (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hs : ∀ (c : ℂ) u w, B (c • u) w = c • B u w) :
    ∃ T : TestSpace U →ₗ[ℂ] TestSpace U, TestBound T ∧ ∀ u v, B u v = pairCLM v (T u) := by
  have ex (u : TestSpace U) : ∃ w : TestSpace U, ∀ v, B u v = pairCLM v w := by
    obtain ⟨_,_,_,e⟩ := test_output h ht u.hasCompactSupport u.tsupport_subset
    obtain ⟨w,_,hw⟩ := e u Set.Subset.rfl
    exact ⟨w,hw⟩
  choose T e using ex
  let L : TestSpace U →ₗ[ℂ] TestSpace U :=
    { toFun := T
      map_add' := fun u v => pair_ext fun w => by rw [map_add,← e,← e,← e,ha]
      map_smul' := fun c u => pair_ext fun w => by rw [map_smul,← e,← e,hs,RingHom.id_apply] }
  refine ⟨L,?_,e⟩
  intro C hu hc
  obtain ⟨D,hd,cd,bd⟩ := test_output h ht hc hu
  refine ⟨D,hd,cd,?_⟩
  intro u hu
  obtain ⟨w,hw,ew⟩ := bd u hu
  have eq : L u = w := pair_ext fun v => (e u v).symm.trans (ew v)
  rw [eq]
  exact hw

open P102.U4 (FixedSupport stageInclusion SmoothFunctions smoothSeminormFamily
  smoothFunctions_withSeminorms smoothSeminorm_le_iff smoothCutoffStage
  smoothCutoffStage_continuous)

private theorem stage_space (C : Compacts (E n)) :
    ExpandedFA.P1.FSpace ℂ (FixedSupport n ℂ C) := by
  refine ⟨inferInstance,inferInstance,P102.U4.fixedSupportMetrizable _ _,?_⟩
  unfold ExpandedFA.P1.TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact P102.U4.fixedSupportComplete _ _

private theorem test_continuity (T S : TestSpace U →ₗ[ℂ] TestSpace U)
    (bd : TestBound T) (adj : ∀ u v, pairCLM v (T u) = pairCLM (S v) u) :
    Continuous T := by
  apply (TestFunction.continuous_iff_continuous_comp T).mpr
  intro C hu
  obtain ⟨D,hd,cd,h⟩ := bd C hu C.isCompact
  let Y : Compacts (E n) := ⟨D,cd⟩
  let i := stageInclusion ℂ hu
  let j := stageInclusion ℂ (K := Y) hd
  let L : FixedSupport n ℂ C →ₗ[ℂ] FixedSupport n ℂ Y := {
    toFun := fun f => ⟨T (i f),(T (i f)).contDiff, fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun he => hx (h _ f.tsupport_subset he))⟩
    map_add' := by
      intro f g
      ext x
      change T (i (f+g)) x = T (i f) x + T (i g) x
      rw [map_add,map_add]; rfl
    map_smul' := by
      intro c f
      ext x
      change T (i (c • f)) x = c • T (i f) x
      rw [map_smul,map_smul]; rfl }
  have eq (f) : j (L f) = T (i f) := by ext; rfl
  have cont : Continuous L := by
    apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space C) (stage_space Y)
    have graph : {p : FixedSupport n ℂ C × FixedSupport n ℂ Y | p.2 = L p.1} =
        ⋂ v : TestSpace U, {p | pairCLM v (j p.2) = pairCLM (S v) (i p.1)} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro he v
        rw [he,eq,adj]
      · intro he
        have e : j p.2 = j (L p.1) := pair_ext fun v => by rw [eq,adj,he]
        exact ContDiffMapSupportedIn.ext fun x => DFunLike.congr_fun e x
    rw [graph]
    exact isClosed_iInter fun v => isClosed_eq
      ((pairCLM v).continuous.comp (j.continuous.comp continuous_snd))
      ((pairCLM (S v)).continuous.comp (i.continuous.comp continuous_fst))
  exact (j.continuous.comp cont).congr (fun f => eq f)

private theorem local_extension (T S : TestSpace U →L[ℂ] TestSpace U)
    (bd : TestBound S) (adj : ∀ u v, pairCLM v (T u) = pairCLM (S v) u)
    (χ : TestSpace U) :
    ∃ A : SmoothFunctions ℂ U →L[ℂ] TestSpace U, ∀ f v,
      pairCLM (times χ v) (A f) = testPairing f.val (S (times χ v)) := by
  obtain ⟨D,hd,cd,hs⟩ := bd _ χ.tsupport_subset χ.hasCompactSupport
  obtain ⟨ψ,hψ⟩ := compact_cutoff cd hd
  let Y : Compacts (E n) := ⟨tsupport ψ,ψ.hasCompactSupport⟩
  let i := stageInclusion ℂ (K := Y) ψ.tsupport_subset
  let j : SmoothFunctions ℂ U →L[ℂ] FixedSupport n ℂ Y :=
    ⟨smoothCutoffStage ψ,smoothCutoffStage_continuous ψ⟩
  refine ⟨T.comp (i.comp j),?_⟩
  intro f v
  change pairCLM _ (T (i (j f))) = _
  rw [adj,pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  let w := S (times χ v)
  change f.val x * ψ x * w x = f.val x * w x
  by_cases hx : x ∈ tsupport w
  · have hw : tsupport w ⊆ D := hs _ tsupport_mul_subset_right
    rw [(hψ _ (hw hx)).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem pair_times (χ u v : TestSpace U) :
    pairCLM v (times χ u) = pairCLM (times χ v) u := by
  rw [pair_apply,pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  change u x * χ x * v x = u x * (v x * χ x)
  ring

private theorem compatible {S : TestSpace U →L[ℂ] TestSpace U}
    {A : TestSpace U → SmoothFunctions ℂ U →L[ℂ] TestSpace U}
    (e : ∀ χ f v, pairCLM (times χ v) (A χ f) = testPairing f.val (S (times χ v)))
    (χ ψ : TestSpace U) (f : SmoothFunctions ℂ U) (x : E n)
    (hx : χ x = 1) (hy : ψ x = 1) : A χ f x = A ψ f x := by
  have eq : times ψ (times χ (A χ f)) = times χ (times ψ (A ψ f)) := by
    apply pair_ext
    intro w
    have h : times χ (times ψ w) = times ψ (times χ w) := by
      ext t
      change w t * ψ t * χ t = w t * χ t * ψ t
      ring
    rw [pair_times,pair_times,pair_times,pair_times,e,e,h]
  have eq' := DFunLike.congr_fun eq x
  change A χ f x * χ x * ψ x = A ψ f x * ψ x * χ x at eq'
  simpa [hx,hy] using eq'

private theorem smooth_continuity (P : SmoothFunctions ℂ U →ₗ[ℂ] SmoothFunctions ℂ U)
    (loc : ∀ C : Set (E n), C ⊆ U → IsCompact C →
      ∃ A : SmoothFunctions ℂ U →L[ℂ] TestSpace U,
      ∀ f x, x ∈ C → (P f).val =ᶠ[𝓝 x] ⇑(A f)) :
    Continuous P := by
  let : IsTopologicalAddGroup (SmoothFunctions ℂ U) :=
    (smoothFunctions_withSeminorms (Ω := U) (𝕜 := ℂ)).isTopologicalAddGroup
  apply WithSeminorms.continuous_of_continuous_comp smoothFunctions_withSeminorms
  rintro ⟨⟨C,hu⟩,r⟩
  obtain ⟨A,hA⟩ := loc C hu C.isCompact
  let L := (P102.U4.schwartzToSmooth n ℂ).comp ((P102.U4.testToSchwartzCLM n ℂ).comp
    ((P102.U4.zeroExtension ℂ (V := U) le_top).comp A))
  let ht : (C : Set (E n)) ⊆ (⊤ : Opens (E n)) := Set.subset_univ _
  have he (f) : (L f).val = ⇑(A f) := by
    change ⇑(TestFunction.monoCLM ℂ (A f) : TestSpace (n := n) ⊤) = _
    simp [TestFunction.monoCLM_apply]
  have hcont := ((smoothFunctions_withSeminorms (Ω := (⊤ : Opens (E n))) (𝕜 := ℂ)).continuous_seminorm
    (⟨C,ht⟩,r)).comp L.continuous
  apply hcont.congr
  intro f
  change P102.U4.smoothSeminorm ℂ C ht r (L f) = P102.U4.smoothSeminorm ℂ C hu r (P f)
  have eq (x) (hx : x ∈ C) (j : ℕ) :
      iteratedFDeriv ℝ j (P f).val x = iteratedFDeriv ℝ j (L f).val x := by
    rw [he]
    exact ((hA f x hx).iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds
  apply le_antisymm
  · apply (smoothSeminorm_le_iff C ht r _ _ (apply_nonneg _ _)).mpr
    intro k hk a x hx
    rw [← eq x hx]
    exact (smoothSeminorm_le_iff C hu r _ _ (apply_nonneg _ _)).mp le_rfl k hk a x hx
  · apply (smoothSeminorm_le_iff C hu r _ _ (apply_nonneg _ _)).mpr
    intro k hk a x hx
    rw [eq x hx]
    exact (smoothSeminorm_le_iff C ht r _ _ (apply_nonneg _ _)).mp le_rfl k hk a x hx

private theorem extend_action (T S : TestSpace U →L[ℂ] TestSpace U)
    (bd : TestBound S) (adj : ∀ u v, pairCLM v (T u) = pairCLM (S v) u) :
    ∃ P : SmoothFunctions ℂ U →L[ℂ] SmoothFunctions ℂ U,
      (∀ u, P (testToSmooth ℂ u) = testToSmooth ℂ (T u)) ∧
      ∀ f (v : TestSpace U), testPairing (P f).val v = testPairing f.val (S v) := by
  choose A hA using local_extension T S bd adj
  have ex (x : E n) : ∃ χ : TestSpace U, x ∈ U → ∀ᶠ y in 𝓝 x, χ y = 1 := by
    by_cases hx : x ∈ U
    · obtain ⟨χ,hχ⟩ := compact_cutoff isCompact_singleton (Set.singleton_subset_iff.mpr hx)
      exact ⟨χ,fun _ => hχ _ rfl⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose b hb using ex
  let g := fun (f : SmoothFunctions ℂ U) x => A (b x) f x
  have loc (χ : TestSpace U) (f : SmoothFunctions ℂ U) (x : E n)
      (hx : x ∈ U) (hχ : ∀ᶠ y in 𝓝 x, χ y = 1) : g f =ᶠ[𝓝 x] ⇑(A χ f) := by
    filter_upwards [U.isOpen.mem_nhds hx,hχ] with y hy he
    exact compatible hA (b y) χ f y (hb y hy).self_of_nhds he
  have smooth (f) : ContDiffOn ℝ ∞ (g f) (U : Set _) := by
    intro x hx
    exact ((A (b x) f).contDiff.contDiffAt.congr_of_eventuallyEq
      (loc (b x) f x hx (hb x hx))).contDiffWithinAt
  let P : SmoothFunctions ℂ U →ₗ[ℂ] SmoothFunctions ℂ U := {
    toFun := fun f => ⟨g f,smooth f,fun x hx => (A (b x) f).zero_on_compl hx⟩
    map_add' := by
      intro f f'
      apply Subtype.ext
      funext x
      change A (b x) (f + f') x = A (b x) f x + A (b x) f' x
      rw [map_add]; rfl
    map_smul' := by
      intro c f
      apply Subtype.ext
      funext x
      change A (b x) (c • f) x = c • A (b x) f x
      rw [map_smul]; rfl }
  have hc : Continuous P := by
    apply smooth_continuity
    intro C hu hc
    obtain ⟨χ,hχ⟩ := compact_cutoff hc hu
    exact ⟨A χ,fun f x hx => loc χ f x (hu hx) (hχ x hx)⟩
  have duality (f) (v : TestSpace U) : testPairing (P f).val v = testPairing f.val (S v) := by
    obtain ⟨χ,hχ⟩ := compact_cutoff v.hasCompactSupport v.tsupport_subset
    have e := hA χ f v
    rw [times_one hχ Set.Subset.rfl,pair_apply] at e
    rw [← e]
    apply integral_congr_ae
    filter_upwards with x
    change g f x * v x = A χ f x * v x
    by_cases hx : x ∈ tsupport v
    · rw [(loc χ f x (v.tsupport_subset hx) (hχ x hx)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨⟨P,hc⟩,?_,duality⟩
  intro u
  let f := testToSmooth ℂ u
  have e (χ : TestSpace U) : times χ (A χ f) = times χ (T u) := by
    apply pair_ext
    intro v
    rw [pair_times,pair_times,hA,adj,pair_apply]
    rfl
  apply Subtype.ext
  funext x
  change g f x = T u x
  by_cases hx : x ∈ U
  · have he := DFunLike.congr_fun (e (b x)) x
    change g f x * b x x = T u x * b x x at he
    simpa only [(hb x hx).self_of_nhds,mul_one] using he
  · exact ((A (b x) f).zero_on_compl hx).trans ((T u).zero_on_compl hx).symm

theorem actions : Expected.actions := by
  intro n U m K h
  obtain ⟨h₁,h₂⟩ := localization h
  have add₁ (u v w : TestSpace U) : kernelAction K (u+v) w =
      kernelAction K u w + kernelAction K v w := by
    unfold kernelAction
    rw [← map_add]
    congr 1
    ext z
    exact mul_add (w z.1) (u z.2) (v z.2)
  have smul₁ (c : ℂ) (u w : TestSpace U) : kernelAction K (c • u) w =
      c • kernelAction K u w := by
    unfold kernelAction
    rw [← map_smul]
    congr 1
    ext z
    exact mul_left_comm (w z.1) c (u z.2)
  have add₂ (u v w : TestSpace U) : kernelAction K w (u+v) =
      kernelAction K w u + kernelAction K w v := by
    unfold kernelAction
    rw [← map_add]
    congr 1
    ext z
    exact add_mul (u z.1) (v z.1) (w z.2)
  have smul₂ (c : ℂ) (u w : TestSpace U) : kernelAction K w (c • u) =
      c • kernelAction K w u := by
    unfold kernelAction
    rw [← map_smul]
    congr 1
    ext z
    exact mul_assoc c (u z.1) (w z.2)
  obtain ⟨t,bt,et⟩ := test_map h₁ h₂ add₁ smul₁
  obtain ⟨s,bs,es⟩ := test_map h₂ h₁ add₂ smul₂
  have adj (u v) : pairCLM v (t u) = pairCLM (s v) u :=
    (et u v).symm.trans ((es v u).trans (pair_comm _ _))
  have adj' (u v) : pairCLM v (s u) = pairCLM (t v) u :=
    (es u v).symm.trans ((et v u).trans (pair_comm _ _))
  let T : TestSpace U →L[ℂ] TestSpace U := ⟨t,test_continuity t s bt adj⟩
  let S : TestSpace U →L[ℂ] TestSpace U := ⟨s,test_continuity s t bs adj'⟩
  obtain ⟨P,hP,dP⟩ := extend_action T S bs adj
  obtain ⟨Q,hQ,dQ⟩ := extend_action S T bt adj'
  obtain ⟨A,hA⟩ := dual S
  obtain ⟨B,hB⟩ := dual T
  exact ⟨P,Q,T,S,⟨fun u v => (et u v).trans (pair_apply _ _),hP,bt⟩,
    ⟨fun u v => (es u v).trans (pair_apply _ _),hQ,bs⟩,dP,dQ,A,B,hA,hB⟩

end JointExpansions.AN19.ProperAction
