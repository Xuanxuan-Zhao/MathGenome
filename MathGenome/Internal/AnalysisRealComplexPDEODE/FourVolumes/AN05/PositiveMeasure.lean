import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PositiveMeasure
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
open MeasureTheory TopologicalSpace Filter Set
open scoped Topology ContDiff CompactlySupported
namespace FourVolumes.AN05.PositiveMeasure
variable {n : ℕ} {U : Opens (Cn n)}

theorem cutoff {K : Set (Cn n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : SmoothTest U ℝ, (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK U.isOpen hKU
  obtain ⟨f,hf,df,bf⟩ := isOpen_interior.exists_contDiff_support_eq (s := interior L) (n := ⊤)
  obtain ⟨g,hg,dg,bg⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have pos (x) : 0 < f x + g x := by
    by_cases hx : x ∈ K
    · have hn : x ∈ Function.support f := hf.symm ▸ hKL hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (bf (mem_range_self x)).1 (Ne.symm hn))
        (bg (mem_range_self x)).1
    · have hn : x ∈ Function.support g := by rw [hg]; exact hx
      exact add_pos_of_nonneg_of_pos (bf (mem_range_self x)).1
        (lt_of_le_of_ne (bg (mem_range_self x)).1 (Ne.symm hn))
  have hs : tsupport (fun x => f x / (f x + g x)) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    apply interior_subset
    rw [← hf]
    exact fun h => hx (by simp [show f x = 0 from h])
  refine ⟨⟨_, df.div (df.add dg) (fun x => (pos x).ne'),
    hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLU⟩, ?_, ?_⟩
  · intro x
    exact ⟨div_nonneg (bf (mem_range_self x)).1 (pos x).le,
      (div_le_one (pos x)).2 (le_add_of_nonneg_right (bg (mem_range_self x)).1)⟩
  · intro x hx
    have hz : g x = 0 := by
      by_contra hn
      exact (show x ∈ Kᶜ by rw [← hg]; exact hn) hx
    exact (div_eq_one_iff_eq (pos x).ne').2 (by rw [hz,add_zero])

private def restrictTest (U : Opens (Cn n)) : SmoothTest U ℝ →ₗ[ℝ] C_c(U, ℝ) where
  toFun φ := ⟨⟨fun x => φ x, φ.contDiff.continuous.comp continuous_subtype_val⟩, by
    have hc := Topology.IsInducing.subtypeVal.isCompact_preimage' (f := ((↑) : U → Cn n))
      φ.hasCompactSupport (by simpa using φ.tsupport_subset)
    exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage φ continuous_subtype_val)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem restrict_injective (U : Opens (Cn n)) : Function.Injective (restrictTest U) := by
  intro φ ψ h
  ext x
  by_cases hx : x ∈ U
  · exact DFunLike.congr_fun h (⟨x,hx⟩ : U)
  · exact (φ.zero_on_compl hx).trans (ψ.zero_on_compl hx).symm

private theorem majorize (y : C_c(U, ℝ)) :
    ∃ φ : SmoothTest U ℝ, 0 ≤ restrictTest U φ + y := by
  have hc : IsCompact (tsupport y) := y.hasCompactSupport
  obtain ⟨χ,hχ,h1⟩ := cutoff (U := U) (hc.image continuous_subtype_val)
    (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn y.continuous.continuousOn
  refine ⟨max C 0 • χ, fun x => ?_⟩
  change 0 ≤ max C 0 * χ x + y x
  by_cases hx : x ∈ tsupport y
  · rw [h1 _ ⟨x,hx,rfl⟩, mul_one]
    have h := (neg_le_abs (y x)).trans (by simpa [Real.norm_eq_abs] using hC x hx : |y x| ≤ C)
    linarith [le_max_left C (0 : ℝ)]
  · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]
    exact mul_nonneg (le_max_right _ _) (hχ x).1

theorem positiveMeasure : Expected.positiveMeasure := by
  intro n U T hT
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e := LinearEquiv.ofInjective (restrictTest U) (restrict_injective U)
  let p : C_c(U, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range (restrictTest U), T.toLinearMap.comp e.symm.toLinearMap⟩
  have hp : ∀ x : p.domain, 0 ≤ (x : C_c(U, ℝ)) → 0 ≤ p x := by
    intro x hx
    apply hT (e.symm x)
    intro z
    by_cases hz : z ∈ U
    · have he : restrictTest U (e.symm x) = x.val :=
        congrArg Subtype.val (e.apply_symm_apply x)
      change 0 ≤ restrictTest U (e.symm x) ⟨z,hz⟩
      rw [he]
      exact hx ⟨z,hz⟩
    · exact le_of_eq ((e.symm x).zero_on_compl hz).symm
  let s : PointedCone ℝ C_c(U, ℝ) :=
    { carrier := {y | 0 ≤ y}
      zero_mem' := le_refl (0 : C_c(U, ℝ))
      add_mem' := by intro a b ha hb; exact (show 0 ≤ a + b from add_nonneg ha hb)
      smul_mem' := fun a _ h x => mul_nonneg a.property (h x) }
  obtain ⟨g,hg,hn⟩ := riesz_extension s p hp (by
    intro y
    obtain ⟨φ,hφ⟩ := majorize y
    exact ⟨e φ,hφ⟩)
  let G := PositiveLinearMap.mk₀ g hn
  refine ⟨RealRMK.rieszMeasure G, inferInstance, inferInstance, fun φ => ?_⟩
  refine (RealRMK.integral_rieszMeasure G (restrictTest U φ)).trans ?_
  refine (hg (e φ)).trans ?_
  change T (e.symm (e φ)) = T φ
  rw [e.symm_apply_apply]

theorem weakContinuousTests : Expected.weakContinuousTests := by
  intro n U E _ _ _ Y _ ι l A B hbound hw f hf hc hu
  obtain ⟨χ,hχ,h1⟩ := cutoff hc hu
  have hsub : tsupport f ⊆ tsupport χ := by
    intro x hx
    exact subset_tsupport χ (show χ x ≠ 0 by rw [h1 x hx]; exact one_ne_zero)
  obtain ⟨C,hC,bound⟩ := hbound _ χ.hasCompactSupport χ.tsupport_subset
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 3 / C
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,dg,hg⟩ := (hc.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hd
  let φ := fun x => χ x • g x
  have dφ : ContDiff ℝ ∞ φ := χ.contDiff.smul dg
  have hs : tsupport φ ⊆ tsupport χ := tsupport_smul_subset_left χ g
  have ha : ∀ x, dist (f x) (φ x) ≤ δ := by
    intro x
    have eq : χ x • f x = f x := by
      by_cases hx : x ∈ tsupport f
      · rw [h1 x hx, one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
    change dist (f x) (χ x • g x) ≤ δ
    rw [dist_eq_norm, ← eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2).trans
      (by rw [← dist_eq_norm, dist_comm]; exact (hg x).le)
  obtain ⟨hA,hB⟩ := bound f φ hf dφ.continuous hsub hs δ hd ha
  have ht := hw φ dφ (IsCompact.of_isClosed_subset χ.hasCompactSupport
    (isClosed_tsupport _) hs) (hs.trans χ.tsupport_subset)
  filter_upwards [hA, Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with i hi hi'
  have he : C * δ = ε / 3 := mul_div_cancel₀ _ hC.ne'
  rw [dist_comm] at hB
  exact lt_of_le_of_lt (dist_triangle (A i f) (A i φ) (B f))
    (by linarith [dist_triangle (A i φ) (B φ) (B f)])

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace Y]

/-- Integral domination by a variation measure on the open set. -/
def DominatedOnTests (U : Opens (Cn n)) (A : (Cn n → E) → Y) (ν : Measure U) : Prop :=
  ∀ f g : Cn n → E, Continuous f → Continuous g → HasCompactSupport f →
    HasCompactSupport g → tsupport f ⊆ U → tsupport g ⊆ U →
    dist (A f) (A g) ≤ ∫ x : U, dist (f x) (g x) ∂ν

theorem weakOfVariation {ι : Type} {l : Filter ι}
    (A : ι → (Cn n → E) → Y) (B : (Cn n → E) → Y)
    (ν : ι → Measure U) (μ : Measure U) [∀ i, IsLocallyFiniteMeasure (ν i)]
    [IsLocallyFiniteMeasure μ] (ha : ∀ i, DominatedOnTests U (A i) (ν i))
    (hb : DominatedOnTests U B μ)
    (hm : ∀ L : Set U, IsCompact L → ∃ M : ℝ, ∀ᶠ i in l, (ν i).real L ≤ M)
    (hw : ∀ φ : Cn n → E, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Tendsto (fun i => A i φ) l (𝓝 (B φ))) :
    ∀ f : Cn n → E, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun i => A i f) l (𝓝 (B f)) := by
  refine weakContinuousTests (U := U) A B ?_ hw
  intro K hK hU
  let L := ((↑) : U → Cn n) ⁻¹' K
  have hL : IsCompact L := Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (by simpa using hU)
  obtain ⟨M,hM⟩ := hm L hL
  let C := max M (μ.real L) + 1
  have hμ : μ.real L ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, add_pos_of_nonneg_of_pos ((measureReal_nonneg (μ := μ) (s := L)).trans
    (le_max_right _ _)) one_pos, ?_⟩
  intro f g hf hg sf sg δ hd hdg
  have bound (D : (Cn n → E) → Y) (ρ : Measure U) [IsLocallyFiniteMeasure ρ]
      (hD : DominatedOnTests U D ρ) (hρ : ρ.real L ≤ C) : dist (D f) (D g) ≤ C * δ := by
    apply (hD f g hf hg (hK.of_isClosed_subset (isClosed_tsupport _) sf)
      (hK.of_isClosed_subset (isClosed_tsupport _) sg) (sf.trans hU) (sg.trans hU)).trans
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hx (sf h)),
        image_eq_zero_of_notMem_tsupport (f := g) (fun h => hx (sg h)), dist_self])]
    apply (le_trans (Real.le_norm_self _))
    rw [mul_comm C]
    refine (norm_setIntegral_le_of_norm_le_const hL.measure_lt_top ?_).trans
      (mul_le_mul_of_nonneg_left hρ hd.le)
    intro x _
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hdg x
  refine ⟨?_, bound B μ hb hμ⟩
  filter_upwards [hM] with i hi
  exact bound _ _ (ha i) (hi.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))

end FourVolumes.AN05.PositiveMeasure
