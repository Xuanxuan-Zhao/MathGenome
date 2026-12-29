import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LinkIntegration
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology Manifold
namespace A056.SmoothLink.Integration

theorem parts : IntegrationSpec.parts := by
  intro d f g hf hc hg v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right)
  · exact (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun x _ => hf.differentiable one_ne_zero x
  · exact fun x _ => hg.differentiable one_ne_zero x

theorem partition : IntegrationSpec.partition := by
  classical
  intro m S T h hK
  have charts : ∀ i : S, ∃ c : LinkChart S T, i.val ∈ c.O := by
    intro i
    obtain ⟨D,O,p,hd,ho,hi,he,hb,hs,ht⟩ := h.2.2 i i.property
    exact ⟨⟨D,O,p,hd,ho,he,hb,hs,ht⟩,hi⟩
  choose c hc using charts
  obtain ⟨L,hL,hSL,hLU⟩ := exists_compact_between hK
    (isOpen_iUnion fun i => (c i).target) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hc _⟩)
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E (m+1))
    hL.isClosed (fun i => (c i).O) (fun i => (c i).target) hLU
  have fin := w.locallyFinite.finite_nonempty_inter_compact hL
  have sm : ∀ i, ContDiff ℝ ∞ (w i) := fun i => contMDiff_iff_contDiff.mp (w i).contMDiff
  refine ⟨fin.toFinset,c,fun i => w i,fun i _ => ⟨sm i,w.nonneg i,hw i⟩,?_⟩
  intro x hx
  have eq : (fun y => ∑ i ∈ fin.toFinset, w i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hSL hx)] with y hy
    exact (finsum_eq_sum_of_support_subset _ (fun i hi =>
      fin.mem_toFinset.mpr ⟨y,hi,hy⟩)).symm.trans (w.sum_eq_one hy)
  refine ⟨eq, ?_⟩
  rw [← fderiv_fun_sum (A := fun i => ⇑(w i)) (fun i _ => (sm i).differentiable (by simp) x),
    eq.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

theorem chart_area {d n : ℕ} (hd : d ≤ n) {U : Set (E d)} (ho : IsOpen U)
    {p : E d → E n} (hs : ContDiffOn ℝ ∞ p U) (hi : InjOn p U)
    (hr : ∀ x ∈ U, Function.Injective (fderiv ℝ p x)) :
    H (d : ℝ) (p '' U) = ∫⁻ x in U, columnJacobianAtENNReal p x ∂euclideanVolume d := by
  have diff : ∀ x ∈ U, DifferentiableAt ℝ p x :=
    fun x hx => (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  by_cases hz : d = 0
  · subst d
    rcases U.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    have hu : U = {0} := by
      ext z
      exact iff_of_true ((Subsingleton.elim x z) ▸ hx) (Subsingleton.elim z 0)
    have h0 := diff 0 (hu.symm ▸ mem_singleton _)
    rw [hu, Nat.cast_zero, H_zero, image_singleton, Measure.count_singleton,
      euclideanVolume_zero]
    simp [columnJacobianAtENNReal, columnJacobianAt, h0]
  have hl : LocallyLipschitzOn U p := by
    intro x hx
    obtain ⟨K,t,ht,hK⟩ := ((hs.contDiffAt (ho.mem_nhds hx)).of_le
      (by simp)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  have eq := (fullColumnArea (Nat.one_le_iff_ne_zero.mpr hz) hd ho hl
    ho.measurableSet.nullMeasurableSet (fun x hx => ⟨⟨hx,diff x hx⟩,hr x hx⟩)).2
  have me : MeasurableSet (p '' U) :=
    ho.measurableSet.image_of_continuousOn_injOn hs.continuousOn hi
  rw [eq, ← setLIntegral_one (p '' U), ← lintegral_indicator me]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ p '' U
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    have he : fiber U p (p x) = {x} := by
      ext z
      exact ⟨fun h => hi h.1 hx h.2, fun h => by rw [mem_singleton_iff.mp h]; exact ⟨hx,rfl⟩⟩
    simp [he]
  · have he : fiber U p y = ∅ := eq_empty_of_forall_notMem fun z h => hy ⟨z,h.1,h.2⟩
    simp [he,hy]


theorem density : IntegrationSpec.density := by
  intro m S T _ c U ho hu
  apply chart_area (by omega) ho (c.smooth.mono hu)
  · intro x hx y hy he
    exact congrArg Subtype.val (c.embedding.injective
      (show c.D.domRestrict c.p ⟨x,hu hx⟩ = c.D.domRestrict c.p ⟨y,hu hy⟩ from he))
  · exact fun x hx => (c.tangent x (hu hx)).1

open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA

theorem positive : IntegrationSpec.positive := by
  intro m S T h O ho hn
  obtain ⟨x,hx,hxo⟩ := hn
  obtain ⟨D,P,p,hd,hp,hxp,he,hb,hs,ht⟩ := h.2.2 x hx
  let c : LinkChart S T := ⟨D,P,p,hd,hp,he,hb,hs,ht⟩
  let U := D ∩ p ⁻¹' O
  have hu : IsOpen U := hs.continuousOn.isOpen_inter_preimage hd ho
  have ne : U.Nonempty := by
    obtain ⟨a,ha,rfl⟩ := (show x ∈ p '' D from he.symm ▸ ⟨hx,hxp⟩)
    exact ⟨a,ha,hxo⟩
  rw [linkArea,Measure.restrict_apply ho.measurableSet]
  have sub : p '' U ⊆ O ∩ S := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨ha.2, (show p a ∈ S ∩ P from he ▸ mem_image_of_mem p ha.1).1⟩
  apply lt_of_lt_of_le _ (measure_mono sub)
  change 0 < H ((m-1 : ℕ) : ℝ) (c.p '' U)
  rw [density h c U hu inter_subset_left]
  have hl : LocallyLipschitzOn U p := by
    intro a ha
    obtain ⟨K,t,ht',hK⟩ := ((hs.contDiffAt (hd.mem_nhds ha.1)).of_le
      (by simp)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht',hK⟩
  have hm : AEMeasurable (columnJacobianAtENNReal p) ((euclideanVolume (m-1)).restrict U) :=
    (A056.Area.jac_meas hu hl).ennreal_ofReal
  apply pos_iff_ne_zero.mpr
  intro hz
  have hnz := (hu.measure_pos (euclideanVolume (m-1)) ne).ne'
  have : NeZero ((euclideanVolume (m-1)).restrict U) :=
    ⟨mt Measure.restrict_eq_zero.mp hnz⟩
  obtain ⟨a,ha,heq⟩ := ((ae_restrict_mem hu.measurableSet).and
    ((lintegral_eq_zero_iff' hm).mp hz)).exists
  have df := (hs.contDiffAt (hd.mem_nhds ha.1)).differentiableAt (by simp)
  have hpos : 0 < columnJacobianAt p a := by
    rw [columnJacobianAt, ite_eq_left df, GramVolumes.column_eq]
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm fun hh =>
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hh)
        (LinearMap.ker_eq_bot.mpr (ht a ha.1).1))
  exact (ENNReal.ofReal_pos.mpr hpos).ne' heq

variable {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}

theorem sum_local_integrals (h : IsLink S T) (hk : IsCompact S)
    (l : E (m+1) → ℝ) (Y : E (m+1) → E (m+1))
    (hl : ∀ (c : LinkChart S T) (w : E (m+1) → ℝ), ContDiff ℝ ∞ w →
      tsupport w ⊆ c.O →
      Integrable (fun x => w x * l x + fderiv ℝ w x (Y x)) (linkArea S) ∧
      linkIntegral S (fun x => w x * l x + fderiv ℝ w x (Y x)) = 0) :
    Integrable l (linkArea S) ∧ linkIntegral S l = 0 := by
  obtain ⟨s,c,w,hw,hs⟩ := partition h hk
  let F := fun i x => w i x * l x + fderiv ℝ (w i) x (Y x)
  have hi : ∀ i ∈ s, Integrable (F i) (linkArea S) :=
    fun i h' => (hl (c i) (w i) (hw i h').1 (hw i h').2.2).1
  have he : (fun x => ∑ i ∈ s, F i x) =ᵐ[linkArea S] l := by
    filter_upwards [ae_restrict_mem (μ := H ((m-1 : ℕ) : ℝ)) hk.measurableSet] with x hx
    obtain ⟨h1,h2⟩ := hs x hx
    simp only [F, Finset.sum_add_distrib, ← Finset.sum_mul, ← sum_apply,
      h1.self_of_nhds, h2, zero_apply, one_mul, add_zero]
  refine ⟨(integrable_finsetSum s hi).congr he, ?_⟩
  rw [linkIntegral, ← integral_congr_ae he, integral_finsetSum s hi]
  exact Finset.sum_eq_zero fun i h' => (hl (c i) (w i) (hw i h').1 (hw i h').2.2).2

theorem smooth_pullback {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : LinkChart S T) {u : E (m+1) → F} (hu : Smooth S u) :
    ContDiffOn ℝ ∞ (u ∘ c.p) c.D := by
  intro a ha
  have maps : MapsTo c.p c.D S := fun b hb =>
    (show c.p b ∈ S ∩ c.O from c.image ▸ mem_image_of_mem c.p hb).1
  obtain ⟨g,hg,he⟩ := hu _ (maps ha)
  have hp := c.smooth.contDiffAt (c.domain.mem_nhds ha)
  have ht := tendsto_nhdsWithin_iff.mpr
    ⟨hp.continuousAt, (c.domain.eventually_mem ha).mono fun b hb => maps hb⟩
  exact ((hg.comp a hp).congr_of_eventuallyEq (he.comp_tendsto ht)).contDiffWithinAt

theorem chart_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : LinkChart S T) {u : E (m+1) → F} {a : E (m-1)} (ha : a ∈ c.D)
    (hu : DifferentiableWithinAt ℝ u S (c.p a)) :
    fderiv ℝ (u ∘ c.p) a =
      (fderivWithin ℝ u S (c.p a)).comp (fderiv ℝ c.p a) := by
  have hp := (c.smooth.contDiffAt (c.domain.mem_nhds ha)).differentiableAt (by simp)
  refine (hu.hasFDerivWithinAt.comp_hasFDerivAt a hp.hasFDerivAt ?_).fderiv
  filter_upwards [c.domain.mem_nhds ha] with b hb
  exact (show c.p b ∈ S ∩ c.O from c.image ▸ mem_image_of_mem c.p hb).1

theorem integral_partial {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E d) :
    Integrable (fun x => fderiv ℝ f x v) (euclideanVolume d) ∧
    (∫ x, fderiv ℝ f x v ∂euclideanVolume d) = 0 := by
  refine ⟨((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v), ?_⟩
  simpa using (parts hf hc (contDiff_const (c := (1 : ℝ))) v).symm

theorem integral_trace {d : ℕ} {F : E d → E d} (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    Integrable (fun x => LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap) (euclideanVolume d) ∧
    (∫ x, LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap ∂euclideanVolume d) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Fin d → E d →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let G := fun i x => fderiv ℝ (L i ∘ F) x (b i)
  have hG : ∀ i, Integrable (G i) (euclideanVolume d) ∧
      (∫ x, G i x ∂euclideanVolume d) = 0 := fun i =>
    integral_partial ((L i).contDiff.comp hf) (hc.comp_left (map_zero (L i))) (b i)
  have he : (fun x => LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap) =
      fun x => ∑ i, G i x := by
    funext x
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [G]
    rw [fderiv_comp x (L i).differentiableAt (hf.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv, LinearMap.toMatrix_apply]
    rfl
  change Integrable (fun x => LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap) _ ∧
    (∫ x, (fun x => LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap) x ∂euclideanVolume d) = 0
  simp_rw [he]
  have hi : ∀ i ∈ Finset.univ, Integrable (G i) (euclideanVolume d) := fun i _ => (hG i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => (hG i).2

theorem tangent_zero {S : Set (E (1+1))} {T : E (1+1) → Submodule ℝ (E (1+1))}
    (h : IsLink (m := 1) S T) {x} (hx : x ∈ S) : T x = ⊥ := by
  obtain ⟨D,O,p,_,_,ho,he,_,_,hr⟩ := h.2.2 x hx
  obtain ⟨a,ha,rfl⟩ := (show x ∈ p '' D from he.symm ▸ ⟨hx,ho⟩)
  rw [← (hr a ha).2]
  apply eq_bot_iff.mpr
  rintro y ⟨b,rfl⟩
  have : Subsingleton (E (1-1)) := by norm_num; infer_instance
  rw [Subsingleton.elim b 0, map_zero]
  exact Submodule.zero_mem _

theorem integral_dim_one {S : Set (E (1+1))} {T : E (1+1) → Submodule ℝ (E (1+1))}
    (h : IsLink (m := 1) S T) (hk : IsCompact S) (u : E (1+1) → ℝ) :
    Integrable (scalarLaplacian S T u) (linkArea S) ∧
    linkIntegral S (scalarLaplacian S T u) = 0 := by
  have he : scalarLaplacian S T u =ᵐ[linkArea S] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (μ := H ((1-1 : ℕ) : ℝ)) hk.measurableSet] with x hx
    have hz : Module.finrank ℝ (T x) = 0 := by rw [tangent_zero h hx]; simp
    have : IsEmpty (Fin (Module.finrank ℝ (T x))) := by rw [hz]; infer_instance
    simp [scalarLaplacian,laplacian]
  exact ⟨(integrable_zero _ _ _).congr he.symm, (integral_congr_ae he).trans (integral_zero _ _)⟩

theorem divergence_dim_one {S : Set (E (1+1))} {T : E (1+1) → Submodule ℝ (E (1+1))}
    (h : IsLink (m := 1) S T) (u : E (1+1) → ℝ) (c : LinkChart S T) :
    ∃ v : E (1-1) → E (1-1), ContDiffOn ℝ ∞ v c.D ∧ ∀ a ∈ c.D,
      fderiv ℝ c.p a (v a) = gradient S T u (c.p a) ∧
      columnJacobianAt c.p a * scalarLaplacian S T u (c.p a) =
        LinearMap.trace ℝ _ (fderiv ℝ (fun b => columnJacobianAt c.p b • v b) a).toLinearMap := by
  refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
  intro a ha
  have hx : c.p a ∈ S := (show c.p a ∈ S ∩ c.O from c.image ▸ mem_image_of_mem c.p ha).1
  have hz : Module.finrank ℝ (T (c.p a)) = 0 := by rw [tangent_zero h hx]; simp
  have : IsEmpty (Fin (Module.finrank ℝ (T (c.p a)))) := by rw [hz]; infer_instance
  simp [gradient,scalarLaplacian,laplacian]


theorem jac_positive (c : LinkChart S T) {x} (hx : x ∈ c.D) :
    0 < columnJacobianAt c.p x := by
  have df := (c.smooth.contDiffAt (c.domain.mem_nhds hx)).differentiableAt (by simp)
  rw [columnJacobianAt, ite_eq_left df, GramVolumes.column_eq]
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm fun hh =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hh)
      (LinearMap.ker_eq_bot.mpr (c.tangent x hx).1))

theorem signed_chart (c : LinkChart S T) (g : E (m+1) → ℝ)
    (hg : ∀ y ∈ S, y ∉ c.O → g y = 0) :
    signedMultiplicity c.D c.p (g ∘ c.p) = S.indicator g := by
  funext y
  by_cases hy : y ∈ c.p '' c.D
  · have hS : y ∈ S := (c.image ▸ hy : y ∈ S ∩ c.O).1
    obtain ⟨x,hx,rfl⟩ := hy
    have hw (w : E (m-1) → ℝ≥0∞) : weightedMultiplicity c.D c.p w (c.p x) = w x := by
      rw [Area.weighted_tsum]
      let a : fiber c.D c.p (c.p x) := ⟨x,hx,rfl⟩
      rw [tsum_eq_single a]
      intro b hb
      exact (hb (Subtype.ext (congrArg (fun u : c.D => u.val) (c.embedding.injective
        (show c.D.domRestrict c.p ⟨b.val,b.property.1⟩ =
          c.D.domRestrict c.p ⟨x,hx⟩ from b.property.2))))).elim
    simp only [signedMultiplicity, hw, ENNReal.ofReal_lt_top, ↓reduceIte, indicator_of_mem hS,
      Function.comp_apply, ENNReal.toReal_ofReal']
    grind
  · have hem : IsEmpty (fiber c.D c.p y) :=
      ⟨fun z => hy ⟨z,z.property.1,z.property.2⟩⟩
    have hz : S.indicator g y = 0 := by
      by_cases h : y ∈ S
      · exact (indicator_of_mem h g).trans (hg y h (fun ho => hy (c.image.symm ▸ ⟨h,ho⟩)))
      exact indicator_of_notMem h _
    simp [signedMultiplicity, Area.weighted_tsum, hz]

theorem transfer (hm : 2 ≤ m) (hk : IsCompact S) (c : LinkChart S T)
    (g : E (m+1) → ℝ) (hg : ∀ y ∈ S, y ∉ c.O → g y = 0)
    (hi : Integrable (fun x => g (c.p x) * columnJacobianAt c.p x)
      ((euclideanVolume (m-1)).restrict c.D))
    (hz : (∫ x in c.D, g (c.p x) * columnJacobianAt c.p x ∂euclideanVolume (m-1)) = 0) :
    Integrable g (linkArea S) ∧ linkIntegral S g = 0 := by
  have hl : LocallyLipschitzOn c.D c.p := by
    intro a ha
    obtain ⟨K,t,ht,hK⟩ := ((c.smooth.contDiffAt (c.domain.mem_nhds ha)).of_le
      (by simp)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  have me : AEMeasurable (g ∘ c.p) ((euclideanVolume (m-1)).restrict c.D) := by
    apply (hi.aemeasurable.div (A056.Area.jac_meas c.domain hl)).congr
    filter_upwards [ae_restrict_mem c.domain.measurableSet] with x hx
    exact mul_div_cancel_right₀ _ (jac_positive c hx).ne'
  have ha := (Area.signed (by omega) (by omega) c.domain hl me (by
    apply hi.abs.congr
    filter_upwards [ae_restrict_mem c.domain.measurableSet] with x hx
    simp [abs_mul, abs_of_pos (jac_positive c hx)])).2
  rw [signed_chart c g hg, integral_indicator hk.measurableSet] at ha
  exact ⟨(integrable_indicator_iff hk.measurableSet).mp ha.1, ha.2.symm.trans hz⟩


theorem flux_extension (hk : IsCompact S) (c : LinkChart S T)
    {w : E (m+1) → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ c.O)
    {F : E (m-1) → E (m-1)} (hf : ContDiffOn ℝ 1 F c.D) :
    ∃ G : E (m-1) → E (m-1), ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      tsupport G ⊆ c.D ∧ EqOn G ((w ∘ c.p) • F) c.D := by
  let G := c.D.indicator ((w ∘ c.p) • F)
  have sub : S ∩ tsupport w ⊆ range (c.D.domRestrict c.p) := by
    rw [range_domRestrict, c.image]
    exact inter_subset_inter_right _ hs
  have hk' := (c.embedding.isInducing.isCompact_preimage'
    (hk.inter_right (isClosed_tsupport w)) sub).image continuous_subtype_val
  have hsub : tsupport G ⊆ Subtype.val '' ((c.D.domRestrict c.p) ⁻¹' (S ∩ tsupport w)) := by
    apply closure_minimal _ hk'.isClosed
    intro x hx
    by_cases hd : x ∈ c.D
    · have hm : c.p x ∈ S ∩ c.O := c.image ▸ mem_image_of_mem c.p hd
      refine ⟨⟨x,hd⟩, ⟨hm.1,subset_tsupport w ?_⟩,rfl⟩
      intro he
      exact hx (by simp [G,hd,show w (c.p x) = 0 from he])
    exact (hx (indicator_of_notMem hd _)).elim
  have hD : tsupport G ⊆ c.D := hsub.trans (fun _ ⟨x,_,hx⟩ => hx ▸ x.property)
  have eq : EqOn G ((w ∘ c.p) • F) c.D := fun x hx => indicator_of_mem hx _
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, hk'.of_isClosed_subset
    (isClosed_tsupport _) hsub, hD, eq⟩
  intro x
  by_cases hd : x ∈ c.D
  · have he := c.domain.mem_nhds hd
    exact ((((hw.of_le (by simp)).comp_contDiffOn (c.smooth.of_le (by simp))).smul hf
      ).contDiffAt he).congr_of_eventuallyEq (eq.eventuallyEq_of_mem he)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hD x) hd))

theorem trace_smul {d : ℕ} {w : E d → ℝ} {F : E d → E d} {x}
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ _ (fderiv ℝ (w • F) x).toLinearMap =
      w x * LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap + fderiv ℝ w x (F x) := by
  rw [fderiv_smul hw hf]
  change LinearMap.trace ℝ _ (w x • (fderiv ℝ F x).toLinearMap +
    (fderiv ℝ w x).toLinearMap.smulRight (F x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl


theorem smooth_det {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : W → E d →L[ℝ] E d} {x : W}
    (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => LinearMap.det (A y).toLinearMap) x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  suffices ∀ s : Finset (Fin d), ContDiffAt ℝ ∞
      (fun y => ∏ i ∈ s, b.repr (A y (b i)) (σ i)) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact contDiffAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (((b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp x
      (ha.clm_apply contDiffAt_const))).mul ih

theorem smooth_jac (c : LinkChart S T) {a} (ha : a ∈ c.D) :
    ContDiffAt ℝ ∞ (columnJacobianAt c.p) a := by
  have hp : ContDiffAt ℝ ∞ (fderiv ℝ c.p) a :=
    (c.smooth.contDiffAt (c.domain.mem_nhds ha)).fderiv_right (by simp)
  let A := fderiv ℝ c.p
  let adj : (E (m-1) →L[ℝ] E (m+1)) →L[ℝ] (E (m+1) →L[ℝ] E (m-1)) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have h := smooth_det ((adj.contDiff.contDiffAt.comp a hp).clm_comp hp)
  have eq : columnJacobianAt c.p =ᶠ[𝓝 a] fun y =>
      Real.sqrt (LinearMap.det ((adj (A y)).comp (A y)).toLinearMap) := by
    filter_upwards [c.domain.mem_nhds ha] with y hy
    rw [columnJacobianAt, ite_eq_left
      ((c.smooth.contDiffAt (c.domain.mem_nhds hy)).differentiableAt (by simp)),
      columnJacobian, ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  refine (h.sqrt ?_).congr_of_eventuallyEq eq
  have pos := jac_positive c ha
  rw [eq.self_of_nhds,Real.sqrt_pos] at pos
  exact pos.ne'


theorem integral_of_divergence (hd : IntegrationSpec.divergence) : IntegrationSpec.integral := by
  intro m S T h hk u hu
  by_cases hm : m = 1
  · subst m
    exact integral_dim_one h hk u
  have hm' : 2 ≤ m := by have := h.1; omega
  apply sum_local_integrals h hk _ (gradient S T u)
  intro c w hw hs
  obtain ⟨v,hv,hdiv⟩ := hd h hk hu c
  let F := fun b => columnJacobianAt c.p b • v b
  have hf : ContDiffOn ℝ 1 F c.D := by
    intro a ha
    exact (((smooth_jac c ha).contDiffWithinAt.smul (hv a ha)).of_le (by simp))
  obtain ⟨G,hG,hc,hD,he⟩ := flux_extension hk c hw hs hf
  let g := fun x => w x * scalarLaplacian S T u x + fderiv ℝ w x (gradient S T u x)
  have hg : ∀ x ∈ S, x ∉ c.O → g x = 0 := by
    intro x _ hx
    have h0 := mt (@hs x) hx
    have hz : w x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h0).self_of_nhds
    simp [g,hz,fderiv_of_notMem_tsupport ℝ h0]
  let tr := fun a => LinearMap.trace ℝ _ (fderiv ℝ G a).toLinearMap
  have eq : tr =ᵐ[(euclideanVolume (m-1)).restrict c.D]
      fun a => g (c.p a) * columnJacobianAt c.p a := by
    filter_upwards [ae_restrict_mem c.domain.measurableSet] with a ha
    have nh := c.domain.mem_nhds ha
    have dp := (c.smooth.contDiffAt nh).differentiableAt (by simp)
    have dw := hw.differentiable (by simp) (c.p a)
    have df := (hf.contDiffAt nh).differentiableAt one_ne_zero
    have eq' : G =ᶠ[𝓝 a] (w ∘ c.p) • F := he.eventuallyEq_of_mem nh
    dsimp only [tr,g]
    rw [eq'.fderiv_eq, trace_smul (dw.comp a dp) df,
      ← (hdiv a ha).2, fderiv_comp a dw dp, ContinuousLinearMap.comp_apply]
    simp only [F, map_smul, smul_eq_mul, (hdiv a ha).1, Function.comp_apply]
    ring
  have it := integral_trace hG hc
  refine transfer hm' hk c g hg (it.1.restrict.congr eq) ?_
  rw [← integral_congr_ae eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact it.2
  intro a ha
  simp [tr, fderiv_of_notMem_tsupport ℝ (mt (@hD a) ha)]


open scoped InnerProductSpace
open ContinuousLinearMap

variable {d n : ℕ}

def gram (A : E d →L[ℝ] E n) := (adjoint A).comp A
def pinv (A : E d →L[ℝ] E n) := (gram A).inverse.comp (adjoint A)

theorem gram_unit {A : E d →L[ℝ] E n} (ha : Function.Injective A) :
    (gram A).IsInvertible := by
  have hk : (gram A).toLinearMap.ker = ⊥ := by
    have eq := LinearMap.ker_adjoint_comp_self A.toLinearMap
    rw [adjoint_toLinearMap] at eq
    exact eq.trans (LinearMap.ker_eq_bot.mpr ha)
  exact ⟨ContinuousLinearEquiv.ofBijective (gram A) hk
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))),rfl⟩

theorem gram_cancel {A : E d →L[ℝ] E n} (ha : Function.Injective A) (v : E d) :
    gram A ((gram A).inverse v) = v :=
  ((gram_unit ha).inverse_apply_eq.mp rfl).symm

theorem pinv_left {A : E d →L[ℝ] E n} (ha : Function.Injective A) (x : E d) :
    pinv A (A x) = x := (gram_unit ha).inverse_apply_eq.mpr rfl

theorem pinv_right {A : E d →L[ℝ] E n} (ha : Function.Injective A) (x : E n) :
    A (pinv A x) = A.range.starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_,rfl⟩ ?_
  rintro _ ⟨y,rfl⟩
  change ⟪x - A (pinv A x), A y⟫_ℝ = 0
  rw [← adjoint_inner_left, map_sub]
  change ⟪adjoint A x - gram A ((gram A).inverse (adjoint A x)),y⟫_ℝ = 0
  rw [gram_cancel ha,sub_self,inner_zero_left]

def coordGrad (c : LinkChart S T) (u : E (m+1) → ℝ) (a : E (m-1)) :=
  (gram (fderiv ℝ c.p a)).inverse ((InnerProductSpace.toDual ℝ (E (m-1))).symm
    (fderiv ℝ (u ∘ c.p) a))

theorem smooth_inverse_gram (c : LinkChart S T) {a} (ha : a ∈ c.D) :
    ContDiffAt ℝ ∞ (fun b => (gram (fderiv ℝ c.p b)).inverse) a := by
  have hp : ContDiffAt ℝ ∞ (fderiv ℝ c.p) a :=
    (c.smooth.contDiffAt (c.domain.mem_nhds ha)).fderiv_right (by simp)
  let L : (E (m-1) →L[ℝ] E (m+1)) →L[ℝ] (E (m+1) →L[ℝ] E (m-1)) :=
    adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (gram_unit (c.tangent a ha).1).contDiffAt_map_inverse.comp a
    ((L.contDiff.contDiffAt.comp a hp).clm_comp hp)

theorem smooth_coordGrad (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u) :
    ContDiffOn ℝ ∞ (coordGrad c u) c.D := by
  intro a ha
  let R := (InnerProductSpace.toDual ℝ (E (m-1))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.p)) a :=
    ((smooth_pullback c hu).contDiffAt (c.domain.mem_nhds ha)).fderiv_right (by simp)
  exact ((smooth_inverse_gram c ha).clm_apply
    (R.contDiff.contDiffAt.comp a hq)).contDiffWithinAt

theorem coordGrad_spec (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    {a} (ha : a ∈ c.D) :
    fderiv ℝ c.p a (coordGrad c u a) = gradient S T u (c.p a) := by
  let A := fderiv ℝ c.p a
  let v := coordGrad c u a
  have ht := c.tangent a ha
  have hx : c.p a ∈ S := (show c.p a ∈ S ∩ c.O from c.image ▸ mem_image_of_mem c.p ha).1
  obtain ⟨g,hg,he⟩ := hu (c.p a) hx
  have df := (hg.differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq
    he (he.eq_of_nhdsWithin hx)
  have pair (z : E (m+1)) (hz : z ∈ T (c.p a)) :
      ⟪A v,z⟫_ℝ = fderivWithin ℝ u S (c.p a) z := by
    rw [← ht.2] at hz
    obtain ⟨b,rfl⟩ := hz
    change ⟪A v,A b⟫_ℝ = _
    rw [← adjoint_inner_left]
    change ⟪gram A ((gram A).inverse _),b⟫_ℝ = _
    rw [gram_cancel ht.1,InnerProductSpace.toDual_symm_apply,chart_derivative c ha df]
    rfl
  let V := T (c.p a)
  let y : V := ⟨A v,by rw [show V = A.range from ht.2.symm]; exact ⟨_,rfl⟩⟩
  let B := stdOrthonormalBasis ℝ V
  have eq := congrArg V.subtype (B.sum_repr y)
  rw [map_sum] at eq
  refine eq.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [map_smul, B.repr_apply_apply, real_inner_comm]
  exact congrArg (fun t : ℝ => t • (B i : E (m+1))) (pair _ (B i).property)


theorem chart_nhds (c : LinkChart S T) {a} (ha : a ∈ c.D) :
    Filter.map c.p (𝓝 a) = 𝓝[S] (c.p a) := by
  have hx : c.p a ∈ S ∩ c.O := c.image ▸ mem_image_of_mem c.p ha
  have h := c.embedding.isInducing.map_nhds_eq (⟨a,ha⟩ : c.D)
  rw [range_domRestrict,c.image] at h
  change Filter.map (c.p ∘ Subtype.val) (𝓝 (⟨a,ha⟩ : c.D)) =
    𝓝[S ∩ c.O] (c.p a) at h
  rw [← Filter.map_map, Topology.IsInducing.subtypeVal.map_nhds_eq, Subtype.range_val,
    c.domain.nhdsWithin_eq ha,nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (c.target.mem_nhds hx.2))] at h
  exact h

theorem within_of_chart (c : LinkChart S T) {a} (ha : a ∈ c.D)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E (m+1) → F}
    (hf : DifferentiableAt ℝ (f ∘ c.p) a) : DifferentiableWithinAt ℝ f S (c.p a) := by
  let B := pinv (fderiv ℝ c.p a)
  let e := ContinuousLinearEquiv.refl ℝ (E (m-1))
  have hi : HasStrictFDerivAt (B ∘ c.p) e.toContinuousLinearMap a := by
    have he : e.toContinuousLinearMap = B.comp (fderiv ℝ c.p a) :=
      ContinuousLinearMap.ext fun x => (pinv_left (c.tangent a ha).1 x).symm
    rw [he]
    exact B.hasStrictFDerivAt.comp a
      ((c.smooth.contDiffAt (c.domain.mem_nhds ha)).hasStrictFDerivAt (by simp))
  let r := HasStrictFDerivAt.localInverse (B ∘ c.p) e a hi
  have hr : DifferentiableAt ℝ (r ∘ B) (c.p a) :=
    (show DifferentiableAt ℝ r (B (c.p a)) from hi.to_localInverse.hasFDerivAt.differentiableAt).comp (c.p a) B.differentiableAt
  have he : (r ∘ B) (c.p a) = a := hi.eventually_left_inverse.self_of_nhds
  have hf' : DifferentiableAt ℝ (f ∘ c.p) ((r ∘ B) (c.p a)) := he.symm ▸ hf
  apply (hf'.comp _ hr).differentiableWithinAt.congr_of_eventuallyEq
  · rw [← chart_nhds c ha]
    exact Filter.eventually_map.mpr (hi.eventually_left_inverse.mono fun x hx =>
      congrArg (f ∘ c.p) hx.symm)
  · exact congrArg (f ∘ c.p) he.symm

theorem smooth_project_chart (c : LinkChart S T) {a} (ha : a ∈ c.D) (z : E (m+1)) :
    ContDiffAt ℝ ∞ ((fun x => project T x z) ∘ c.p) a := by
  have hp : ContDiffAt ℝ ∞ (fderiv ℝ c.p) a :=
    (c.smooth.contDiffAt (c.domain.mem_nhds ha)).fderiv_right (by simp)
  let L : (E (m-1) →L[ℝ] E (m+1)) →L[ℝ] (E (m+1) →L[ℝ] E (m-1)) :=
    adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  refine (hp.clm_apply ((smooth_inverse_gram c ha).clm_apply
    ((L.contDiff.contDiffAt.comp a hp).clm_apply (contDiffAt_const (c := z))))).congr_of_eventuallyEq ?_
  filter_upwards [c.domain.mem_nhds ha] with b hb
  simp only [Function.comp_apply, project, ← (c.tangent b hb).2]
  exact (pinv_right (c.tangent b hb).1 z).symm


theorem gradient_pair {X : Set (E n)} {U : E n → Submodule ℝ (E n)}
    (u : E n → ℝ) (x z : E n) :
    fderivWithin ℝ u X x (project U x z) = ⟪gradient X U u x,z⟫_ℝ := by
  let V := U x
  let B := stdOrthonormalBasis ℝ V
  let y : V := V.orthogonalProjectionOnto z
  have he := congrArg V.subtype (B.sum_repr y)
  rw [map_sum] at he
  change fderivWithin ℝ u X x (V.subtype y) = _
  rw [← he, map_sum,gradient,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  have ht : V.starProjection (B i) = B i := Submodule.starProjection_eq_self_iff.mpr (B i).property
  have h : B.repr y i = ⟪frame U x i,z⟫_ℝ := by
    rw [B.repr_apply_apply]
    change ⟪(B i : E n), V.starProjection z⟫_ℝ = _
    rw [← V.inner_starProjection_left_eq_right,ht]
    rfl
  rw [map_smul,map_smul,h,real_inner_smul_left,smul_eq_mul,mul_comm]
  rfl

theorem gradient_project_pair {X : Set (E n)} {U : E n → Submodule ℝ (E n)}
    (u : E n → ℝ) (x z : E n) :
    ⟪gradient X U u x,project U x z⟫_ℝ = ⟪gradient X U u x,z⟫_ℝ := by
  rw [← gradient_pair,← gradient_pair]
  exact congrArg _ (Submodule.starProjection_eq_self_iff.mpr
    ((U x).starProjection_apply_mem z))

theorem grad_chart_smooth (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    {a} (ha : a ∈ c.D) : ContDiffAt ℝ ∞ (gradient S T u ∘ c.p) a := by
  have hp : ContDiffAt ℝ ∞ (fderiv ℝ c.p) a :=
    (c.smooth.contDiffAt (c.domain.mem_nhds ha)).fderiv_right (by simp)
  refine (hp.clm_apply ((smooth_coordGrad c hu).contDiffAt
    (c.domain.mem_nhds ha))).congr_of_eventuallyEq ?_
  filter_upwards [c.domain.mem_nhds ha] with b hb
  exact (coordGrad_spec c hu hb).symm

theorem hessian_diag (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    {a} (ha : a ∈ c.D) (z : E (m+1)) (hz : z ∈ T (c.p a)) :
    covariant S T (covariant (k := 0) S T (fun y _ => u y)) (c.p a)
      (Fin.cons z (Fin.cons z Fin.elim0)) =
      ⟪fderiv ℝ (gradient S T u ∘ c.p) a (pinv (fderiv ℝ c.p a) z),z⟫_ℝ := by
  let Y := gradient S T u
  let Z := fun x => project T x z
  let b := pinv (fderiv ℝ c.p a) z
  have hZ : Z (c.p a) = z := Submodule.starProjection_eq_self_iff.mpr hz
  have hb : fderiv ℝ c.p a b = z := by
    exact (pinv_right (c.tangent a ha).1 z).trans (Submodule.starProjection_eq_self_iff.mpr (by rw [(c.tangent a ha).2]; exact hz))
  have dy : DifferentiableAt ℝ (Y ∘ c.p) a :=
    (grad_chart_smooth c hu ha).differentiableAt (by simp)
  have dz : DifferentiableAt ℝ (Z ∘ c.p) a :=
    (smooth_project_chart c ha z).differentiableAt (by simp)
  let q := fun x => fderivWithin ℝ u S x (Z x)
  have eq : q ∘ c.p = fun t => ⟪(Y ∘ c.p) t,(Z ∘ c.p) t⟫_ℝ := by
    funext t
    exact (gradient_pair u _ _).trans (gradient_project_pair u _ _).symm
  have dq : DifferentiableAt ℝ (q ∘ c.p) a := eq.symm ▸ dy.inner ℝ dz
  have main := fderiv_inner_apply ℝ dy dz b
  rw [← eq, chart_derivative c ha (within_of_chart c ha dq),
    chart_derivative c ha (within_of_chart c ha dz), comp_apply,comp_apply,hb,
    Function.comp_apply,Function.comp_apply,hZ] at main
  have pp (x : E (m+1)) (y : E (m+1)) : project T x (project T x y) = project T x y := Submodule.starProjection_eq_self_iff.mpr ((T x).starProjection_apply_mem y)
  simp only [covariant,Fin.cons_zero,Fin.cons_succ,Finset.univ_eq_empty,Finset.sum_empty,
    sub_zero,pp,connection]
  rw [Finset.sum_eq_single (0 : Fin (0+1)) (fun i _ hi => (hi (by omega)).elim) (by simp)]
  simp only [Function.update_self,Fin.cons_zero,pp]
  change fderivWithin ℝ q S (c.p a) (Z (c.p a)) -
    fderivWithin ℝ u S (c.p a) (project T (c.p a) (fderivWithin ℝ Z S (c.p a) (Z (c.p a)))) = _
  rw [hZ, main, gradient_pair,add_sub_cancel_left]


theorem laplacian_trace (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    {a} (ha : a ∈ c.D) :
    scalarLaplacian S T u (c.p a) =
    LinearMap.trace ℝ _ ((pinv (fderiv ℝ c.p a)).comp
      (fderiv ℝ (gradient S T u ∘ c.p) a)).toLinearMap := by
  let V := T (c.p a)
  let B := stdOrthonormalBasis ℝ V
  let A := fderiv ℝ c.p a
  let D := fderiv ℝ (gradient S T u ∘ c.p) a
  let L := V.orthogonalProjectionOnto.toLinearMap.comp D.toLinearMap
  let R := (pinv A).toLinearMap.comp V.subtype
  have he : ((pinv A).comp D).toLinearMap = R.comp L := by
    apply LinearMap.ext
    intro b
    change pinv A (D b) = pinv A (V.starProjection (D b))
    have h : V.starProjection (D b) = A (pinv A (D b)) := by
      simp only [show V = A.range from (c.tangent a ha).2.symm]
      exact (pinv_right (c.tangent a ha).1 _).symm
    rw [h,pinv_left (c.tangent a ha).1]
  rw [he,LinearMap.trace_comp_comm',LinearMap.trace_eq_matrix_trace ℝ B.toBasis, Matrix.trace]
  unfold scalarLaplacian laplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine (hessian_diag c hu ha (B i) (B i).property).trans ?_
  change ⟪D (pinv A (B i)),(B i : E (m+1))⟫_ℝ =
    B.repr (V.orthogonalProjectionOnto (D (pinv A (B i)))) i
  rw [B.repr_apply_apply,real_inner_comm]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm

theorem laplacian_split (c : LinkChart S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    {a} (ha : a ∈ c.D) :
    scalarLaplacian S T u (c.p a) =
      LinearMap.trace ℝ _ (fderiv ℝ (coordGrad c u) a).toLinearMap +
      LinearMap.trace ℝ _ ((pinv (fderiv ℝ c.p a)).comp
        (fderiv ℝ (fderiv ℝ c.p) a (coordGrad c u a))).toLinearMap := by
  let v := coordGrad c u
  let A := fderiv ℝ c.p
  have hp := c.smooth.contDiffAt (c.domain.mem_nhds ha)
  have sym := hp.isSymmSndFDerivAt (by simp)
  have da : DifferentiableAt ℝ A a :=
    (hp.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dv := ((smooth_coordGrad c hu).contDiffAt (c.domain.mem_nhds ha)).differentiableAt (by simp)
  have he : gradient S T u ∘ c.p =ᶠ[𝓝 a] fun b => A b (v b) :=
    (c.domain.eventually_mem ha).mono fun b hb => (coordGrad_spec c hu hb).symm
  rw [laplacian_trace c hu ha,he.fderiv_eq,fderiv_clm_apply da dv,← map_add]
  congr 1
  apply LinearMap.ext
  intro x
  change pinv (A a) (A a (fderiv ℝ v a x) + fderiv ℝ A a x (v a)) =
    fderiv ℝ v a x + pinv (A a) (fderiv ℝ A a (v a) x)
  rw [map_add,pinv_left (c.tangent a ha).1]
  exact congrArg (fun z => fderiv ℝ v a x + pinv (A a) z) (sym x (v a))


open Polynomial

theorem det_line_one (B : E d →L[ℝ] E d) :
    HasDerivAt (fun t : ℝ => LinearMap.det (1 + t • B.toLinearMap))
      (LinearMap.trace ℝ _ B.toLinearMap) 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b B.toLinearMap
  let p := Matrix.det (1 + (Polynomial.X : ℝ[X]) • M.map Polynomial.C)
  have hp := p.hasDerivAt 0
  rw [show p.derivative.eval 0 = M.trace from Matrix.derivative_det_one_add_X_smul M] at hp
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp_rw [← LinearMap.det_toMatrix b, map_add, map_smul,LinearMap.toMatrix_one]
  simpa [p,eval_det,← Matrix.smul_eq_mul_diagonal,M] using hp

def detCL (A : E d →L[ℝ] E d) := LinearMap.det A.toLinearMap

theorem jacobi {G : E d →L[ℝ] E d} (hg : G.IsInvertible) (H : E d →L[ℝ] E d) :
    fderiv ℝ detCL G H = detCL G *
      LinearMap.trace ℝ _ (G.inverse.comp H).toLinearMap := by
  let B := G.inverse.comp H
  have he : (fun t : ℝ => detCL (G + t • H)) =
      fun t : ℝ => detCL G * LinearMap.det (1 + t • B.toLinearMap) := by
    funext t
    have hm : (G + t • H).toLinearMap = G.toLinearMap.comp (1 + t • B.toLinearMap) := by
      apply LinearMap.ext
      intro x
      change G x + t • H x = G (x + t • G.inverse (H x))
      rw [map_add,map_smul,show G (G.inverse (H x)) = H x from
        (hg.inverse_apply_eq.mp rfl).symm]
    rw [detCL,hm,LinearMap.det_comp]
    rfl
  have hs : DifferentiableAt ℝ detCL G :=
    (smooth_det (A := fun x => x) (x := G) contDiffAt_id).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => G + t • H) H 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add G)
  have hzero : G + (0 : ℝ) • H = G := by ext; simp
  have hd := (show DifferentiableAt ℝ detCL (G + (0 : ℝ) • H) by rw [hzero]; exact hs).hasFDerivAt.comp_hasDerivAt 0 hl
  have ht := (det_line_one B).const_mul (detCL G)
  rw [← he] at ht
  simpa only [hzero] using hd.unique ht


theorem trace_adj (C : E d →L[ℝ] E d) :
    LinearMap.trace ℝ _ (adjoint C).toLinearMap =
      LinearMap.trace ℝ _ C.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    Matrix.trace,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diag_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  change b.repr (adjoint C (b i)) i = b.repr (C (b i)) i
  rw [b.repr_apply_apply,b.repr_apply_apply,adjoint_inner_right,real_inner_comm]

theorem gram_inv_adj {A : E d →L[ℝ] E n} (ha : Function.Injective A) :
    adjoint (gram A).inverse = (gram A).inverse := by
  have eq : (gram A).comp (gram A).inverse = ContinuousLinearMap.id ℝ (E d) := by
    apply ContinuousLinearMap.ext
    intro x
    exact gram_cancel ha x
  have eq' := congrArg adjoint eq
  rw [adjoint_comp, show adjoint (gram A) = gram A by
    rw [gram,adjoint_comp,adjoint_adjoint]] at eq'
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L : E d →L[ℝ] E d => L ((gram A).inverse x)) eq'
  change adjoint (gram A).inverse (gram A ((gram A).inverse x)) = _ at h
  rw [gram_cancel ha,adjoint_id] at h
  exact h

theorem trace_gram {A : E d →L[ℝ] E n} (ha : Function.Injective A)
    (H : E d →L[ℝ] E n) :
    LinearMap.trace ℝ _ ((gram A).inverse.comp
      ((adjoint A).comp H + (adjoint H).comp A)).toLinearMap =
      2 * LinearMap.trace ℝ _ ((pinv A).comp H).toLinearMap := by
  let B := (gram A).inverse
  let C := (adjoint H).comp A
  rw [ContinuousLinearMap.comp_add]
  change LinearMap.trace ℝ _ (((pinv A).comp H).toLinearMap +
    (B.comp C).toLinearMap) = _
  rw [map_add,two_mul]
  congr 1
  change LinearMap.trace ℝ _ (B.toLinearMap.comp C.toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace ℝ _ (C.comp B).toLinearMap = _
  rw [← trace_adj,adjoint_comp,show adjoint B = B from gram_inv_adj ha,
    show adjoint C = (adjoint A).comp H by unfold C; rw [adjoint_comp,adjoint_adjoint]]
  rfl


theorem gram_deriv {A : E d → E d →L[ℝ] E n} {x : E d}
    (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (gram ∘ A) x ∧ ∀ v,
    fderiv ℝ (gram ∘ A) x v =
      (adjoint (A x)).comp (fderiv ℝ A x v) + (adjoint (fderiv ℝ A x v)).comp (A x) := by
  let L : (E d →L[ℝ] E n) →L[ℝ] (E n →L[ℝ] E d) :=
    adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.differentiableAt.comp x ha
  refine ⟨h.clm_comp ha, fun v => ?_⟩
  change fderiv ℝ (fun y => ((⇑L ∘ A) y).comp (A y)) x v = _
  rw [fderiv_clm_comp h ha,fderiv_comp x L.differentiableAt ha,L.fderiv]
  rfl

theorem jac_direction (c : LinkChart S T) {a} (ha : a ∈ c.D) (v : E (m-1)) :
    fderiv ℝ (columnJacobianAt c.p) a v =
      columnJacobianAt c.p a * LinearMap.trace ℝ _
        ((pinv (fderiv ℝ c.p a)).comp (fderiv ℝ (fderiv ℝ c.p) a v)).toLinearMap := by
  let J := columnJacobianAt c.p
  let A := fderiv ℝ c.p
  let G := gram ∘ A
  have hA : DifferentiableAt ℝ A a :=
    ((c.smooth.contDiffAt (c.domain.mem_nhds ha)).fderiv_right
      (m := 1) (by simp)).differentiableAt one_ne_zero
  have hj : DifferentiableAt ℝ J a := (smooth_jac c ha).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G a := (gram_deriv hA).1
  have hd : DifferentiableAt ℝ detCL (G a) :=
    (smooth_det (A := fun x => x) (x := G a) contDiffAt_id).differentiableAt (by simp)
  have eq : (fun b => J b * J b) =ᶠ[𝓝 a] detCL ∘ G := by
    filter_upwards [c.domain.mem_nhds ha] with b hb
    dsimp only [J]
    rw [← sq,columnJacobianAt,ite_eq_left
      ((c.smooth.contDiffAt (c.domain.mem_nhds hb)).differentiableAt (by simp)),
      GramVolumes.column_eq]
    have h := (A b).toLinearMap.normDet_sq
    rw [adjoint_toLinearMap] at h
    exact h
  have he := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hj hj,fderiv_comp a hd hg] at he
  have hv := DFunLike.congr_fun he v
  have hu : (G a).IsInvertible := gram_unit (c.tangent a ha).1
  change J a * fderiv ℝ J a v + J a * fderiv ℝ J a v =
    fderiv ℝ detCL (G a) (fderiv ℝ G a v) at hv
  rw [jacobi hu,show detCL (G a) = J a * J a from eq.self_of_nhds.symm,
    (gram_deriv hA).2 v,show G a = gram (A a) from rfl,trace_gram (A := A a) (c.tangent a ha).1] at hv
  apply mul_left_cancel₀ (show 2 * J a ≠ 0 from mul_ne_zero two_ne_zero (jac_positive c ha).ne')
  change 2 * J a * fderiv ℝ J a v = 2 * J a * (J a *
    LinearMap.trace ℝ _ ((pinv (A a)).comp (fderiv ℝ A a v)).toLinearMap)
  linear_combination hv


theorem divergence : IntegrationSpec.divergence := by
  intro m S T _ _ u hu c
  refine ⟨coordGrad c u, smooth_coordGrad c hu, fun a ha => ⟨coordGrad_spec c hu ha, ?_⟩⟩
  have hj := (smooth_jac c ha).differentiableAt (by simp)
  have hv := ((smooth_coordGrad c hu).contDiffAt
    (c.domain.mem_nhds ha)).differentiableAt (by simp)
  rw [laplacian_split c hu ha, mul_add]
  refine Eq.trans ?_ (trace_smul hj hv).symm
  rw [jac_direction c ha]

theorem integral : IntegrationSpec.integral := integral_of_divergence divergence

end A056.SmoothLink.Integration
