import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartFourierSum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.ChartFourierSum
open KernelLimit AmplitudeReduction
open private cutTest cutTest_int cutTest_pairing from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
variable {n : ℕ} {U : Opens (E n)}

private theorem oneSymbol (U : Opens (E n)) : IsSymbol (U : Set (E n)) 0 (fun _ => 1) := by
  refine ⟨U.isOpen, contDiffOn_const, ?_⟩
  intro X _ _ α β
  let ds := (coords α).map (fun v => (v, (0 : E n))) ++
    (coords β).map (fun v => ((0 : E n), v))
  by_cases h : ds = []
  · have hb : coords β = [] := by simpa [ds] using (List.append_eq_nil_iff.mp h).2
    have he : β = 0 := by
      funext i
      have := (List.flatMap_eq_nil_iff.mp hb) i (by simp)
      simpa using this
    refine ⟨1,zero_le_one, fun x _ ξ => ?_⟩
    unfold mixed
    rw [show (coords α).map (fun v => (v, (0 : E n))) ++
      (coords β).map (fun v => ((0 : E n), v)) = [] from h]
    simp [he,partials]
  · have hz (l : List (E n × E n)) (hl : l ≠ []) :
        partials l (fun _ => 1) = 0 := by
      induction l with
      | nil => contradiction
      | cons a l ih =>
        change (fun z => fderiv ℝ (partials l (fun _ => 1)) z a) = _
        by_cases e : l = []
        · subst l; ext z; simp [partials]
        · rw [ih e]; ext z; simp
    refine ⟨0,le_rfl, fun x _ ξ => ?_⟩
    unfold mixed
    rw [hz ds h]
    simp

private theorem diagonalInt (φ : KernelTest U) :
    Integrable (fun x => φ (x,x)) := by
  apply (φ.contDiff.continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image φ.hasCompactSupport continuous_fst)
    (fun x hx => ⟨(x,x),subset_tsupport φ hx,rfl⟩)

private def diagonal (U : Opens (E n)) : Kernel U := by
  refine TestFunction.mkCLM ℂ (fun φ => ∫ x, φ (x,x)) ?_ ?_ ?_
  · intro φ ψ
    rw [← integral_add (diagonalInt φ) (diagonalInt ψ)]
    rfl
  · intro c φ
    rw [← integral_smul]
    rfl
  · intro C hs
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (μ := volume)
      (f := fun φ x => TestFunction.ofSupportedIn hs φ (x,x))
      (C.isCompact.image continuous_fst)
    · have hv := (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ
          (K := C) (F := ℂ) (n := ⊤)).continuous
      exact ((hv.comp continuous_fst).eval (continuous_snd.prodMk continuous_snd)).continuousOn
    · intro φ x _ hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(x,x),φ.tsupport_subset h,rfl⟩)

private theorem diagonalKernel (U : Opens (E n)) :
    IsAmplitudeKernel (left (fun _ => 1)) (diagonal U) := by
  have ha := oneSymbol U
  obtain ⟨K,hK,_⟩ := distributionLimit (leftAmplitude ha)
  have e : K = diagonal U := by
    apply Adjoint.kernel_ext
    intro u v
    rw [agreement ha hK]
    have eq : Op (fun _ => 1) u = ⇑u := by
      funext x
      change inverseFourier (fun ξ => 1 * fourier u ξ) x = u x
      simp only [one_mul]
      exact congrFun (FourierScale.schwartz (n := n)
        (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1 x
    rw [eq]
    exact integral_congr_ae (.of_forall fun x => mul_comm (u x) (v x))
  exact e ▸ hK

private theorem stabilize {g η : E n → ℂ} (hg : HasCompactSupport g)
    (hη : FrequencyCutoff η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ξ, g ξ * η (ε • ξ) = g ξ := by
  obtain ⟨V,hV,ho,h0⟩ := mem_nhds_iff.mp hη.2.2
  have h : IsOpen ((fun w : ℝ × E n => w.1 • w.2) ⁻¹' V) :=
    ho.preimage (continuous_fst.smul continuous_snd)
  obtain ⟨A,B,ha,_,ha0,hb,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hg h (by
      rintro ⟨ε,ξ⟩ ⟨he,_⟩
      change ε = 0 at he
      change ε • ξ ∈ V
      simpa [he] using h0)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ha.mem_nhds (ha0 (Set.mem_singleton 0)))]
    with ε he ξ
  by_cases hx : ξ ∈ tsupport g
  · have e : η (ε • ξ) = 1 := hV (hsub (show (ε,ξ) ∈ A ×ˢ B from ⟨he,hb hx⟩))
    rw [e,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem finitePairing {ι : Type} [Fintype ι] {C : Set (E n)}
    {b : ι → Sym n} (hb : ∀ r, IsSymbol (U : Set (E n)) 0 (b r))
    {χ : E n → ℂ} (hs : ∀ x ∈ C, ∀ ξ, ∑ r, b r (x,ξ) = χ ξ)
    (φ : KernelTest U) (hφ : ∀ z : E n × E n, z.1 ∉ C → φ z = 0)
    {η : E n → ℂ} (hη : FrequencyCutoff η) {ε : ℝ} (he : ε ≠ 0) :
    (∑ r, kernelPairing (cutoffKernel (left (b r)) η ε) φ) -
      kernelPairing (cutoffKernel (left (fun _ => 1)) η ε) φ =
      kernelPairing (cutoffKernel (fun w => χ w.2.2 - 1) η ε) φ := by
  let f := fun r => cutTest (left (b r)) φ η ε
  let d := cutTest (left (fun _ => 1)) φ η ε
  have hi (r) : Integrable (f r) := cutTest_int (leftAmplitude (hb r)) φ hη he
  have hd : Integrable d := cutTest_int (leftAmplitude (oneSymbol U)) φ hη he
  have eq : cutTest (fun w => χ w.2.2 - 1) φ η ε = (∑ r, f r) - d := by
    funext w
    simp only [Pi.sub_apply, Finset.sum_apply, f, d, cutTest, tested, left]
    by_cases hx : w.1.1 ∈ C
    · rw [← hs _ hx]
      simp only [sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
    · simp [hφ w.1 hx]
  have hsum := integrable_finsetSum Finset.univ (fun r _ => hi r)
  have hl : Integrable (cutTest (fun w => χ w.2.2 - 1) φ η ε) := by
    rw [eq]
    simpa only [Pi.sub_def,Finset.sum_apply] using hsum.sub hd
  rw [cutTest_pairing φ hl,eq,cutTest_pairing φ hd]
  simp_rw [fun r => cutTest_pairing φ (hi r)]
  simp only [Pi.sub_apply,Finset.sum_apply]
  rw [integral_sub hsum hd,integral_finsetSum _ (fun r _ => hi r),mul_sub,Finset.mul_sum]

theorem realize : Expected.realize := by
  intro n _ U C _ _ ι _ _ b hb χ hχ hs
  have hu (r) : IsSymbol (U : Set (E n)) 0 (b r) :=
    ⟨U.isOpen,(hb r).2.1.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
      fun X _ hx => (hb r).2.2 X (Set.subset_univ _) hx⟩
  choose K hK using fun r => (distributionLimit (leftAmplitude (hu r))).exists
  let g := fun ξ => χ ξ - 1
  have hg : HasCompactSupport g := by
    obtain ⟨R,hR⟩ := hχ.2.2
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro ξ hξ
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hξ (sub_eq_zero.mpr (hR ξ h))
  let k := fun z : Base n => inverseFourier g (z.1-z.2)
  have hk : ContDiffOn ℝ ∞ k (kernelDomain U : Set _) := by
    obtain ⟨a,ha⟩ := (FourierScale.schwartz (n := n)
      (hg.toSchwartzMap (hχ.1.sub contDiff_const))).2.1
    have e : ⇑a = inverseFourier g := ha
    unfold k
    rw [← e]
    exact ((a.smooth ⊤).comp (contDiff_fst.sub contDiff_snd)).contDiffOn
  obtain ⟨S,hS⟩ := Adjoint.smooth_distribution hk
  refine ⟨K,S,fun r => ⟨hK r,?_⟩,⟨k,hk,hS⟩,?_⟩
  · obtain ⟨a,ha,eq,_⟩ := regular (leftAmplitude (hu r)) (hK r)
    exact ⟨a,ha,eq⟩
  intro φ hφ
  obtain ⟨η,hη⟩ := exists_cutoff n
  have ht := (tendsto_finsetSum Finset.univ (fun r _ => hK r η hη φ)).sub
    (diagonalKernel U η hη φ)
  apply sub_eq_iff_eq_add.mp
  apply tendsto_nhds_unique ht
  rw [hS]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,stabilize hg hη] with ε he heq
  rw [finitePairing hu hs φ hφ hη (ne_of_gt he)]
  have e : cutoffKernel (fun w => χ w.2.2 - 1) η ε = k := by
    funext z
    change inverseFourier (fun ξ => g ξ * η (ε • ξ)) _ = inverseFourier g _
    rw [funext heq]
  rw [e]

end JointExpansions.AN19.ChartFourierSum
