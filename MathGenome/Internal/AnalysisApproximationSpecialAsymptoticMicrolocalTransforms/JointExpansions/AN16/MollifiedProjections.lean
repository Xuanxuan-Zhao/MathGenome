import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MollifiedProjections
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ConvexSeparation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_02
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set Filter Metric
open JointAnalysis.AN11 (compactExtension compactExtension_spec regularize complexKernel RealKernel)
open P102.U4 (localConvolution convolutionDomain supportLocality smoothCutoffProduct testToSmooth)
open P102.U4.Mollification
open scoped Pointwise Topology
namespace JointExpansions.AN16.MollifiedProjections
open ProjectionFamily
variable {n : ℕ}

private lemma tube {A C U : Set (E n)} (hc : IsCompact C) (hu : IsOpen U)
    (hs : A + C ⊆ U) :
    ∃ V : Set (E n), IsOpen V ∧ A ⊆ V ∧ ∀ x ∈ V, ∀ z ∈ C, x + z ∈ U := by
  refine ⟨(Uᶜ + Neg.neg '' C)ᶜ,
    (hu.isClosed_compl.add_right_of_isCompact (hc.image continuous_neg)).isOpen_compl, ?_, ?_⟩
  · rintro x hx ⟨y, hy, _, ⟨z,hz,rfl⟩, rfl⟩
    exact hy (hs ⟨y + -z,hx,z,hz,by simp⟩)
  · intro x hx z hz
    by_contra hn
    exact hx ⟨x+z,hn,-z,⟨z,hz,rfl⟩,by simp⟩

private lemma onTop (r : Test n) (x : E n) : x ∈ convolutionDomain ⊤ r :=
  fun _ _ => trivial

private lemma convSupport (T : Dist n) (h : IsCompact (relativeSupport T)) (r : Test n) :
    tsupport (localConvolution T r) ⊆ relativeSupport T + tsupport r := by
  refine closure_minimal ?_ (h.add r.hasCompactSupport).isClosed
  intro x hx
  by_contra hn
  apply hx
  rw [P102.U4.localConvolution_pairing n ℂ ⊤ T r x (onTop r x)]
  refine (supportLocality n ℂ ⊤ T _ 0 ((fun y => x - y) ⁻¹' (tsupport r)ᶜ)
    ((isClosed_tsupport r).isOpen_compl.preimage (continuous_const.sub continuous_id))
    (fun y hy hz => hn ⟨y,hy,x-y,hz,by abel⟩) ?_).trans (map_zero T)
  intro y hy
  change r (x-y) = 0
  exact image_eq_zero_of_notMem_tsupport (show x-y ∉ tsupport r from hy)

private lemma smoothConv (T : Dist n) (r : Test n) :
    ContDiff ℝ (⊤ : ℕ∞) (localConvolution T r) :=
  contDiffOn_univ.mp ((P102.U4.localConvolution_smooth n ℂ ⊤ T r).mono
    (fun x _ => onTop r x))

private lemma regularSupport {f : E n → ℂ} {T : Dist n} {h : IsCompact (relativeSupport T)}
    (ht : Represents f T h) : relativeSupport T ⊆ tsupport f := by
  intro x hx
  by_contra hn
  refine P102.U4.notMem_relativeSupport_of_vanishes T
    (isClosed_tsupport f).isOpen_compl (subset_univ _) ?_ hn hx
  intro φ hφ
  refine ((compactExtension_spec T h).1 φ).symm.trans ((ht (testToSmooth ℂ φ)).trans ?_)
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (hφ hy)) _
  · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private lemma transpose (T : Dist n) (h : IsCompact (relativeSupport T)) (r : Test n)
    (u v : Smooth n) (hv : ∀ y, v.val y = ∫ z, r z * u.val (y + z)) :
    (∫ x, localConvolution T r x * u.val x) = compactExtension T h v := by
  have hc : IsCompact (tsupport r) := r.hasCompactSupport
  obtain ⟨b,_,U,hU,_,hb⟩ := P102.U4.cutoff n ⊤
    ⟨relativeSupport T + tsupport r, h.add hc⟩ (subset_univ _)
  let χ : Test n := TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] ℂ) b
  have hχ (x) (hx : x ∈ U) : χ x = 1 := by
    change (b x : ℂ) = 1
    rw [hb x hx, Complex.ofReal_one]
  obtain ⟨V,ho,hs,ht⟩ := tube hc U.isOpen (show relativeSupport T + tsupport r ⊆ U from hU)
  let φ := smoothCutoffProduct χ u
  obtain ⟨ψ,hψ,_,he⟩ := integralPairing n ℂ ⊤ T r φ (fun x _ => onTop r x)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [] with x
    change _ = localConvolution T r x * (u.val x * χ x)
    by_cases hx : x ∈ tsupport (localConvolution T r)
    · rw [hχ x (hU (convSupport T h r hx)), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  obtain ⟨η,W,hw,hη⟩ := P102.U4.exists_supportCutoff T h
  refine Eq.trans ?_ ((compactExtension_spec T h).2.2 η ⟨W,hw,hη⟩ v).symm
  apply supportLocality n ℂ ⊤ T _ _ (V ∩ W) (ho.inter W.isOpen) (subset_inter hs hw)
  intro y hy
  change ψ y = v.val y * η y
  rw [hη y hy.2, mul_one, hv, hψ, reflectedSmoothing,
    ← integral_add_left_eq_self (fun x => r (x-y) * φ x) y]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [add_sub_cancel_left]
  change r z * (u.val (y+z) * χ (y+z)) = _
  by_cases hz : z ∈ tsupport r
  · rw [hχ _ (ht y hy.1 z hz), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]

private lemma projectedTest {T : Dist n} {h : IsCompact (relativeSupport T)}
    {D : Direction n → Dist 1} (hd : Data T h D) (ω : Direction n) (φ : Test 1) :
    ∃ u : Smooth n, (∀ x, u.val x = φ (project ω x)) ∧
      D ω φ = compactExtension T h u := by
  obtain ⟨k,_,hp,_⟩ := hd ω
  obtain ⟨u,hu,he,_⟩ := hp (testToSmooth ℂ φ)
  exact ⟨u,hu,((compactExtension_spec _ k).1 φ).symm.trans he⟩

private lemma commutation {T S F : Dist n} {h : IsCompact (relativeSupport T)}
    {a : IsCompact (relativeSupport S)} {b : IsCompact (relativeSupport F)}
    {D Q B : Direction n → Dist 1} (r : Test n) (hr : Represents r S a)
    (hf : Represents (localConvolution T r) F b)
    (hd : Data T h D) (hq : Data S a Q) (hb : Data F b B) (ω : Direction n) :
    Commutes (D ω) (Q ω) (B ω) := by
  intro φ
  let k := reflectedKernel φ
  let g : Smooth 1 := ⟨fun s => localConvolution (Q ω) k (-s),
    ((smoothConv _ k).comp contDiff_neg).contDiffOn, fun _ hx => (hx trivial).elim⟩
  have hg (s : E 1) : ∃ τ : Test 1, (∀ t, τ t = φ (s+t)) ∧ g.val s = Q ω τ := by
    refine ⟨P102.U4.convolutionTest k (-s) (onTop k _), ?_,
      P102.U4.localConvolution_pairing 1 ℂ ⊤ (Q ω) k _ _⟩
    intro t
    change φ (-(-s-t)) = _
    congr 1
    abel
  refine ⟨g,hg,?_⟩
  intro j
  obtain ⟨u,hu,he⟩ := projectedTest hb ω φ
  obtain ⟨_,_,hp,_⟩ := hd ω
  obtain ⟨v,hv,hv',_⟩ := hp g
  rw [he,hf,hv']
  apply transpose T h r u v
  intro y
  obtain ⟨τ,ht,ht'⟩ := hg (project ω y)
  obtain ⟨w,hw,hw'⟩ := projectedTest hq ω τ
  rw [hv,ht',hw',hr]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [hw,ht,hu,show project ω (y+z) = project ω y + project ω z from map_add (projection ω) y z]

lemma Commutes.support {D Q B : Dist 1} (c : Commutes D Q B)
    (hd : IsCompact (relativeSupport D)) (hq : IsCompact (relativeSupport Q)) :
    relativeSupport B ⊆ relativeSupport D + relativeSupport Q := by
  intro x hx
  by_contra hn
  refine P102.U4.notMem_relativeSupport_of_vanishes B
    (hd.add hq).isClosed.isOpen_compl (subset_univ _) ?_ hn hx
  intro φ hφ
  obtain ⟨g,hg,he⟩ := c φ
  obtain ⟨V,ho,hs,ht⟩ := tube hq (isClosed_tsupport φ).isOpen_compl
    (show relativeSupport D + relativeSupport Q ⊆ (tsupport φ)ᶜ from
      fun _ hy hz => hφ hz hy)
  obtain ⟨χ,hχ⟩ := P102.U4.exists_supportCutoff D hd
  refine (he hd).trans (((compactExtension_spec D hd).2.2 χ hχ g).trans ?_)
  refine (supportLocality 1 ℂ ⊤ D _ 0 V ho hs ?_).trans (map_zero D)
  intro s h
  obtain ⟨τ,hτ,he'⟩ := hg s
  change g.val s * χ s = 0
  rw [he']
  apply mul_eq_zero_of_left
  refine (supportLocality 1 ℂ ⊤ Q τ 0 ((fun t => s+t) ⁻¹' (tsupport φ)ᶜ)
    ((isClosed_tsupport φ).isOpen_compl.preimage (continuous_const.add continuous_id))
    (ht s h) ?_).trans (map_zero Q)
  intro t ht'
  exact (hτ t).trans (image_eq_zero_of_notMem_tsupport ht')

private lemma intervalAdd {K : Set (E n)} (hk : IsSupportSet K)
    (ω : Direction n) {ε : ℝ} (he : 0 < ε) :
    line '' supportInterval K ω.val + line '' Icc (-ε) ε ⊆
      line '' supportInterval (K + closedBall 0 ε) ω.val := by
  have H : IsSupportSet (K + closedBall 0 ε) :=
    ⟨hk.1.add (nonempty_closedBall.mpr he.le), hk.2.1.add (isCompact_closedBall _ _),
      hk.2.2.add (convex_closedBall _ _)⟩
  rw [← ConvexSeparation.projectionImage hk, ← ConvexSeparation.projectionImage H]
  rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩
  have hw : ‖ω.val‖ = 1 := norm_eq_of_mem_sphere ω
  have hz : s • ω.val ∈ closedBall (0 : E n) ε := by
    simpa [mem_closedBall, norm_smul, hw] using abs_le.mpr hs
  refine ⟨_,⟨x+s • ω.val,⟨x,hx,_,hz,rfl⟩,rfl⟩,?_⟩
  simp [line_eq, dot, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hw, add_smul]

private lemma kernelExists (n : ℕ) :
    ∃ ρ : RealKernel n, (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧
      tsupport ρ ⊆ closedBall 0 1 := by
  let b : ContDiffBump (0 : E n) := ⟨1/2,1,by norm_num,by norm_num⟩
  let ρ : RealKernel n := ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    subset_univ _⟩
  exact ⟨ρ,b.nonneg_normed,b.integral_normed,b.tsupport_normed_eq.subset⟩

theorem mollify : Expected.mollify := by
  intro n T h
  obtain ⟨ρ,hn,hi,hs⟩ := kernelExists n
  refine ⟨ρ,hn,hi,hs,(JointAnalysis.AN11.regularization ⊤ T ρ hn hi hs).2.1,?_⟩
  intro ε he
  let r := scaledKernel (complexKernel ρ) ε
  let f := localConvolution T r
  have hr : tsupport r ⊆ closedBall 0 ε := by
    unfold r
    rw [scalingSupport n ℂ _ ε he]
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ tsupport ρ := by
      refine closure_mono (s := Function.support (complexKernel ρ))
        (t := Function.support ρ) ?_ hx
      intro y hy hz
      exact hy (show Complex.ofReal (ρ y) = 0 by rw [hz, Complex.ofReal_zero])
    have hy : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hs hx'
    simpa [mem_closedBall,norm_smul,abs_of_pos he] using mul_le_mul_of_nonneg_left hy he.le
  have hm : (∫ x, r x) = 1 := by
    refine (scalingIntegrals n ℂ (complexKernel ρ) ε he).1.trans ?_
    change (∫ x, Complex.ofReal (ρ x)) = 1
    rw [integral_complex_ofReal,hi,Complex.ofReal_one]
  have hf := smoothConv T r
  have hsf : tsupport f ⊆ relativeSupport T + closedBall 0 ε :=
    (convSupport T h r).trans (Set.add_subset_add_left hr)
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset (h.add (isCompact_closedBall _ _)) (isClosed_tsupport f) hsf
  obtain ⟨S,a,hS,_⟩ := ProjectionFamily.regular r r.contDiff r.hasCompactSupport
  obtain ⟨F,b,hF,_⟩ := ProjectionFamily.regular f hf hc
  refine ⟨hm,hr,hf,hsf,hc,S,F,a,b,hS,hF,?_⟩
  intro D Q B hd hq hb ω
  obtain ⟨j,hj,_,_⟩ := hq ω
  have hQ : relativeSupport (Q ω) ⊆ line '' Icc (-ε) ε := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hj hx
    have hz' : z ∈ tsupport r := regularSupport (show Represents r S a from hS) hz
    have hz'' : ‖z‖ ≤ ε := by simpa [mem_closedBall] using hr hz'
    exact ⟨_,abs_le.mp ((dot_bound ω z).trans hz''),rfl⟩
  have c := commutation r hS hF hd hq hb ω
  refine ⟨hQ,c,?_⟩
  intro K hk hD
  obtain ⟨i,_⟩ := hd ω
  refine (c.support i j).trans (Subset.trans ?_ (intervalAdd hk ω he))
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,hD hx,y,hQ hy,rfl⟩

end JointExpansions.AN16.MollifiedProjections
