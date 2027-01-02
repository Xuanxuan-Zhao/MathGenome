import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Kernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HaarIntegration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CcApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms

noncomputable section
namespace IndexGeometry.AN10.D02.Kernels
open MeasureTheory Haar.Spec Set Filter
open scoped InnerProductSpace ComplexConjugate
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

variable {G : Type u} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {A : Type v} [NonUnitalCStarAlgebra A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "Ker" => CompactlySupportedContinuousMap (G × G) A
local notation "V" => Lp H 2 μ

private theorem contract (a : A) : ‖π a‖ ≤ ‖a‖ :=
  C02.Homomorphisms.quotientAndControl.2.1 A _ π a

private theorem cont : Continuous π := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa [dist_eq_norm, map_sub] using contract π (a-b)

omit [T2Space G] [LocallyCompactSpace G] in
private theorem off (K : Ker) {z : G × G} (hz : z ∉ tsupport K) : K z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

private theorem row (K : Ker) (ξ : V) (x : G) :
    Integrable (fun y => π (K (x,y)) (ξ y)) μ := by
  let D := Prod.snd '' tsupport K
  have hd : IsCompact D := K.hasCompactSupport.image continuous_snd
  have hc : Continuous (fun y => π (K (x,y))) := (cont π).comp (K.continuous.comp (continuous_const.prodMk continuous_id))
  have hz (y : G) (hy : y ∉ D) : π (K (x,y)) = 0 := by
    rw [off K (fun h => hy ⟨_, h, rfl⟩), map_zero]
  have hk := hc.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.intro hd hz)
  obtain ⟨M,hM⟩ := (HasCompactSupport.intro hd hz).exists_bound_of_continuous hc
  have hi := integrableOn_Lp_of_measure_ne_top ξ (by norm_num : (1 : ENNReal) ≤ 2)
    (hd.measure_lt_top (μ := μ)).ne
  apply ((integrable_indicator_iff hd.measurableSet).mpr (hi.norm.const_mul M)).mono'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk (Lp.memLp ξ).aestronglyMeasurable)
  filter_upwards with y
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    exact ((π _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
  · simp [hz y hy, hy]

private def output (K : Ker) (ξ : V) (x : G) := ∫ y, π (K (x,y)) (ξ y) ∂μ

omit [IsFiniteMeasureOnCompacts μ] [T2Space G] [LocallyCompactSpace G] in
private theorem output_zero (K : Ker) (ξ : V) (x : G)
    (hx : ∀ y, (x,y) ∉ tsupport K) : output π K ξ x = 0 := by
  simp [output, fun y => off K (hx y)]

private theorem output_mem (K : Ker) (ξ : V) : MemLp (output π K ξ) 2 μ := by
  have hd := K.hasCompactSupport.image continuous_snd
  have hc : Continuous (output π K ξ) := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (ContinuousLinearMap.apply ℂ H) (f := fun x y => π (K (x,y))) (g := ⇑ξ) hd
      ?_ ?_ (integrableOn_Lp_of_measure_ne_top ξ (by norm_num) hd.measure_lt_top.ne)
    · exact (show Continuous (fun z => π (K z)) from (cont π).comp K.continuous).continuousOn
    · intro x y _ hy
      rw [off K (fun h => hy ⟨_, h, rfl⟩), map_zero]
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (K.hasCompactSupport.image continuous_fst)
  exact fun x hx => output_zero π K ξ x fun y h => hx ⟨_, h, rfl⟩

omit [LocallyCompactSpace G] [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem cs (ξ : V) {D : Set G} (hd : IsCompact D) :
    (∫ y in D, ‖ξ y‖ ∂μ) ≤ Real.sqrt (μ.real D) * ‖ξ‖ := by
  let g := (Lp.memLp ξ).norm.toLp _
  have hg : g =ᵐ[μ] fun y => ‖ξ y‖ := (Lp.memLp ξ).norm.coeFn_toLp
  have hn : ‖g‖ ≤ ‖ξ‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg] with y hy
    simp [hy]
  rw [← integral_congr_ae (ae_restrict_of_ae hg),
    ← L2.inner_indicatorConstLp_one hd.measurableSet hd.measure_lt_top.ne]
  apply le_trans (le_abs_self _) 
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_inner_le_norm _ _)
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simpa [Real.sqrt_eq_rpow] using mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (μ.real D))

private def value (K : Ker) (ξ : V) : V := (output_mem π K ξ).toLp _

private theorem val_ae (K : Ker) (ξ : V) : value π K ξ =ᵐ[μ] output π K ξ :=
  (output_mem π K ξ).coeFn_toLp

private theorem estimate (K : Ker) {C D : Set G} (hc : IsCompact C) (hd : IsCompact D)
    (hs : tsupport K ⊆ C ×ˢ D) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ z, ‖K z‖ ≤ M) (ξ : V) :
    ‖value π K ξ‖ ≤ Real.sqrt (μ.real C * μ.real D) * M * ‖ξ‖ := by
  let B := M * (Real.sqrt (μ.real D) * ‖ξ‖)
  have hB : 0 ≤ B := by unfold B; positivity
  let b := indicatorConstLp 2 hc.measurableSet (hc.measure_lt_top (μ := μ)).ne B
  have he : b =ᵐ[μ] C.indicator (fun _ => B) := indicatorConstLp_coeFn
  apply le_trans (b := ‖b‖)
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [val_ae π K ξ, he] with x hx hx'
    rw [hx, hx']
    by_cases h : x ∈ C
    · rw [indicator_of_mem h, Real.norm_of_nonneg hB, output,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
      · apply le_trans (norm_integral_le_integral_norm _)
        have hi := integrableOn_Lp_of_measure_ne_top ξ (by norm_num) hd.measure_lt_top.ne
        calc
          _ ≤ ∫ y in D, M * ‖ξ y‖ ∂μ := by
            apply integral_mono (row π K ξ x).norm.integrableOn (hi.norm.const_mul M)
            intro y
            exact ((π _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              ((contract π _).trans (hb _)) (norm_nonneg _))
          _ ≤ B := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (cs ξ hd) hm
      · intro y hy
        simp [off K (z := (x,y)) (fun ht => hy (hs ht).2)]
    · rw [indicator_of_notMem h, output_zero π K ξ x (fun _ ht => h (hs ht).1)]
      simp
  · unfold b
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg hB,
      Real.sqrt_mul (by positivity)]
    simp only [B, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
    exact le_of_eq (by ring)

private def action (K : Ker) : V →ₗ[ℂ] V where
  toFun := value π K
  map_add' ξ η := by
    apply Lp.ext
    refine (val_ae π K (ξ + η)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [val_ae π K ξ, val_ae π K η] with x h₁ h₂
    rw [Pi.add_apply, h₁, h₂, output, output, output, ← integral_add (row π K ξ x) (row π K η x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add ξ η] with y hy
    rw [hy, Pi.add_apply, map_add]
  map_smul' c ξ := by
    apply Lp.ext
    refine (val_ae π K (c • ξ)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [val_ae π K ξ] with x hx
    rw [Pi.smul_apply, hx, output, output, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c ξ] with y hy
    simp [hy]

private def operator (K : Ker) : V →L[ℂ] V :=
  (action (μ := μ) π K).mkContinuousOfExistsBound (by
    obtain ⟨M,hM⟩ := K.hasCompactSupport.exists_bound_of_continuous K.continuous
    exact ⟨_, estimate π K (K.hasCompactSupport.image continuous_fst)
      (K.hasCompactSupport.image continuous_snd)
      (fun z hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩) (abs_nonneg M)
      (fun z => (hM z).trans (le_abs_self _))⟩)

def kernelMap : Ker →ₗ[ℂ] (V →L[ℂ] V) where
  toFun := operator π
  map_add' K L := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Lp.ext
    refine (val_ae π (K + L) ξ).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (value π K ξ) (value π L ξ)).symm)
    filter_upwards [val_ae π K ξ, val_ae π L ξ] with x hx hy
    rw [Pi.add_apply, hx, hy, output, output, output, ← integral_add (row π K ξ x) (row π L ξ x)]
    simp
  map_smul' c K := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Lp.ext
    refine (val_ae π (c • K) ξ).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (value π K ξ)).symm)
    filter_upwards [val_ae π K ξ] with x hx
    rw [Pi.smul_apply, hx, output, output, ← integral_smul]
    simp

theorem kernel_bound (K : Ker) (C D : Set G) (hc : IsCompact C) (hd : IsCompact D)
    (hs : tsupport K ⊆ C ×ˢ D) (M : ℝ) (hm : 0 ≤ M) (hb : ∀ z, ‖K z‖ ≤ M) :
    ‖kernelMap (μ := μ) π K‖ ≤ Real.sqrt (μ.real C * μ.real D) * M :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (estimate π K hc hd hs hm hb)


private def sep (a : A) (f g : Cc G) : Ker :=
  ⟨⟨fun z => (f z.1 * g z.2) • a, by fun_prop⟩, by
    apply HasCompactSupport.intro (f.hasCompactSupport.prod g.hasCompactSupport)
    intro z hz
    change (f z.1 * g z.2) • a = 0
    by_cases h : z.1 ∈ tsupport f
    · simp [image_eq_zero_of_notMem_tsupport (show z.2 ∉ tsupport g from fun hh => hz ⟨h,hh⟩)]
    · simp [image_eq_zero_of_notMem_tsupport h]⟩

omit [T2Space G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [CompleteSpace H] in
private theorem insert_ae (f : Lp ℂ 2 μ) (v : H) :
    insertVector μ H f v =ᵐ[μ] fun x => f x • v :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).flip v).coeFn_compLp f
/- Simple tensors have the product inner product in this realization. -/
omit [T2Space G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [CompleteSpace H] in
theorem insert_inner (f g : Lp ℂ 2 μ) (v w : H) :
    ⟪insertVector μ H f v, insertVector μ H g w⟫_ℂ = ⟪f,g⟫_ℂ * ⟪v,w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [insert_ae f v, insert_ae g w] with x hx hy
  rw [hx, hy, inner_smul_left, inner_smul_right, RCLike.inner_apply', mul_assoc]

omit [T2Space G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem generator_apply (a : A) (f h g : Lp ℂ 2 μ) (v : H) :
    ((insertVector μ H f).comp ((π a).comp (insertVector μ H h).adjoint))
      (insertVector μ H g v) = insertVector μ H (⟪h,g⟫_ℂ • f) (π a v) := by
  have he : (insertVector μ H h).adjoint (insertVector μ H g v) = ⟪h,g⟫_ℂ • v := by
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, insert_inner, inner_smul_right]
  simp only [ContinuousLinearMap.comp_apply, he, map_smul, smul_apply]

theorem insert_dense [Group G] [IsTopologicalGroup G] (hμ : LeftHaar μ) :
    Dense (Submodule.span ℂ {ξ : V | ∃ (g : Lp ℂ 2 μ) (v : H), ξ = insertVector μ H g v} :
      Set V) := by
  apply (HaarIntegration.tensorDense μ hμ H).mono
  apply Submodule.span_mono
  rintro ξ ⟨g,v,h⟩
  have hg : MemLp (⇑g) 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  refine ⟨hg.toLp _, v, Lp.ext (h.trans (EventuallyEq.trans ?_ (insert_ae _ v).symm))⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]


private theorem separated (a : A) (f g : Cc G) (p q : Lp ℂ 2 μ)
    (hp : p =ᵐ[μ] (f : G → ℂ)) (hq : q =ᵐ[μ] fun y => conj (g y)) :
    kernelMap π (sep a f g) =
      (insertVector μ H p).comp ((π a).comp (insertVector μ H q).adjoint) := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hi : Integrable (fun y => g y • ξ y) μ :=
    memLp_one_iff_integrable.mp
      ((g.continuous.memLp_of_hasCompactSupport (p := 2) g.hasCompactSupport).smul (Lp.memLp ξ))
  have he : (insertVector μ H q).adjoint ξ = ∫ y, g y • ξ y ∂μ := by
    refine ext_inner_left ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← integral_inner hi]
    apply integral_congr_ae
    filter_upwards [insert_ae q v, hq] with y hy hq'
    rw [hy, hq', inner_smul_left, inner_smul_right, starRingEnd_self_apply]
  apply Lp.ext
  refine (val_ae π (sep a f g) ξ).trans (EventuallyEq.trans ?_
    (insert_ae p (π a ((insertVector μ H q).adjoint ξ))).symm)
  filter_upwards [hp] with x hx
  rw [hx, he, ← (π a).integral_comp_comm hi, ← integral_smul]
  unfold output
  apply integral_congr_ae
  filter_upwards with y
  change π ((f x * g y) • a) (ξ y) = _
  rw [map_smul, smul_apply, mul_smul, map_smul]

private def generators : Set (V →L[ℂ] V) :=
  {T | ∃ (a : A) (f h : Lp ℂ 2 μ),
    T = (insertVector μ H f).comp ((π a).comp (insertVector μ H h).adjoint)}

private theorem approx (K : Ker) : kernelMap π K ∈ spatial μ π := by
  obtain ⟨C,hc,hs,ha⟩ := CcApprox.rectangle K K.continuous K.hasCompactSupport
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R := Real.sqrt (μ.real C * μ.real C)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  let δ := ε / (R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,t,f,g,hf,hg,hfg⟩ := ha δ hd
  let L := ∑ i ∈ s, ∑ j ∈ t, sep (K (i,j)) (f i) (g j)
  have hl (x y : G) : L (x,y) = ∑ i ∈ s, ∑ j ∈ t, (f i x * g j y) • K (i,j) := by
    simp only [L, CompactlySupportedContinuousMap.sum_apply]
    rfl
  have hsub : tsupport (K - L) ⊆ C ×ˢ C := by
    apply closure_minimal _ (hc.isClosed.prod hc.isClosed)
    rintro ⟨x,y⟩ h
    by_contra hn
    apply h
    have hz := off K (z := (x,y)) (fun ht => hn (hs ht))
    change K (x,y) - L (x,y) = 0
    rw [hz, hl, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hx : x ∈ C
    · have hy : y ∉ tsupport (g j) := fun ht => hn ⟨hx,hg j hj ht⟩
      simp [image_eq_zero_of_notMem_tsupport hy]
    · have hx' : x ∉ tsupport (f i) := fun ht => hx (hf i hi ht)
      simp [image_eq_zero_of_notMem_tsupport hx']
  refine ⟨kernelMap π L, ?_, ?_⟩
  · change kernelMap π L ∈ Submodule.span ℂ (generators (μ := μ) π)
    simp only [L, map_sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
    apply Submodule.subset_span
    have hp : MemLp (⇑(f i)) 2 μ := (f i).continuous.memLp_of_hasCompactSupport
      (f i).hasCompactSupport
    have hq : MemLp (⇑(star (g j))) 2 μ := (star (g j)).continuous.memLp_of_hasCompactSupport
      (star (g j)).hasCompactSupport
    exact ⟨K (i,j), hp.toLp _, hq.toLp _, separated π _ _ _ _ _ hp.coeFn_toLp hq.coeFn_toLp⟩
  · rw [dist_eq_norm, ← map_sub]
    apply lt_of_le_of_lt (kernel_bound π _ C C hc hc hsub δ hd.le ?_)
    · change R * δ < ε
      have h : δ * (R + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    · rintro ⟨x,y⟩
      change ‖K (x,y) - L (x,y)‖ ≤ δ
      rw [hl]
      exact (hfg x y).le

private theorem reverseInclusion [Group G] [IsTopologicalGroup G] (hμ : LeftHaar μ) :
    spatial μ π ⊆ closure (Set.range (kernelMap (μ := μ) π)) := by
  let T := kernelMap (μ := μ) π
  change (Submodule.span ℂ (generators (μ := μ) π)).topologicalClosure ≤
    (LinearMap.range T).topologicalClosure
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨a,p,q,rfl⟩
  let R (x y : Lp ℂ 2 μ) := (insertVector μ H x).comp ((π a).comp (insertVector μ H y).adjoint)
  have d := HaarIntegration.scalarDense μ hμ 2 (by norm_num)
  have cr (x : Lp ℂ 2 μ) : Continuous (R x) := by unfold R; fun_prop
  have cl (y : Lp ℂ 2 μ) : Continuous (fun x => R x y) := by unfold R; fun_prop
  change R p q ∈ closure (Set.range T)
  refine closure_minimal (s := {x : Lp ℂ 2 μ | ∃ f : Cc G, x =ᵐ[μ] (f : G → ℂ)})
    ?_ (isClosed_closure.preimage (cl q)) (d p)
  rintro x ⟨f,hf⟩
  refine closure_minimal (s := {y : Lp ℂ 2 μ | ∃ g : Cc G, y =ᵐ[μ] (g : G → ℂ)})
    ?_ (isClosed_closure.preimage (cr x)) (d q)
  rintro y ⟨g,hg⟩
  apply subset_closure
  refine ⟨sep a f (star g), separated π a f (star g) x y hf ?_⟩
  filter_upwards [hg] with z hz
  simp [hz]

theorem compactKernels : Spec.compactKernels.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ A _ H _ _ _ π
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  refine ⟨kernelMap π, val_ae π, kernel_bound π, Set.Subset.antisymm ?_ (reverseInclusion π hμ)⟩
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨K,rfl⟩
  exact approx π K

end IndexGeometry.AN10.D02.Kernels
