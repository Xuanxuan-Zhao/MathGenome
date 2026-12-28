import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ZeroEndpoints
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalH1
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PrimitiveSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
noncomputable section
open MeasureTheory Set Filter VariationalNotes.Sobolev
open scoped ContDiff Interval unitInterval RealInnerProductSpace
namespace FourVolumeAnalysis.AN17.ZeroEndpoints
open IntervalH1 PrimitiveSpace
open private lp pulled mp back pull from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalH1
abbrev L := Lp ℝ 2 μ
abbrev H := WithLp 2 (L × L)
set_option maxHeartbeats 800000
private abbrev p := Exponent.two
private abbrev S := smoothSubmodule unitOpen 1 p

private def readField {ι : Type} [Fintype ι] (i : ι) :
    Lp (EuclideanSpace ℝ ι) p.ennreal (domainMeasure unitOpen) →ₗ[ℝ] L where
  toFun u := (lp i u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (lp i (u+v)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_add _ _).symm)
    filter_upwards [(Lp.coeFn_add u v).comp_tendsto back.quasiMeasurePreserving.tendsto_ae,
      (lp i u).coeFn_toLp, (lp i v).coeFn_toLp] with t ht hu hv
    change (u+v) (coord.symm t) i = _ + _
    simp only [Function.comp_apply] at ht
    rw [ht, hu, hv]
    rfl
  map_smul' c u := by
    apply Lp.ext
    refine (lp i (c • u)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul c _).symm)
    filter_upwards [(Lp.coeFn_smul c u).comp_tendsto back.quasiMeasurePreserving.tendsto_ae,
      (lp i u).coeFn_toLp] with t ht hu
    change (c • u) (coord.symm t) i = c • _
    simp only [Function.comp_apply] at ht
    rw [ht, hu]
    rfl

private def J : Space →ₗ[ℝ] H :=
  (WithLp.linearEquiv 2 ℝ (L × L)).symm.toLinearMap.comp
    (((readField 0).comp (value unitOpen 1 p).toLinearMap).prod
      ((readField (0,0)).comp (gradient unitOpen 1 p).toLinearMap))

private lemma coords {u : Space} {f} (hf : Represents u f) :
    ⇑(J u).fst =ᵐ[μ] f ∧ ⇑(J u).snd =ᵐ[μ] deriv f :=
  ⟨(lp 0 (value unitOpen 1 p u)).coeFn_toLp.trans hf.2.2.1,
    (lp (0,0) (gradient unitOpen 1 p u)).coeFn_toLp.trans hf.2.2.2⟩

private lemma square {α : Type} [MeasurableSpace α] {m : Measure α}
    (v : Lp ℝ 2 m) {f : α → ℝ} (h : ⇑v =ᵐ[m] f) :
    ‖v‖^2 = ∫ x, (f x)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, Real.inner_apply, sq]

-- Transfer closure to the Hilbert product via the isometric graph embedding.
private lemma testCriterion (u : Space) :
    u ∈ zeroSpace ↔ ∀ z : H, (∀ w ∈ S, ⟪J w,z⟫ = 0) → ⟪J u,z⟫ = 0 := by
  have hi : Isometry J := by
    apply AddMonoidHomClass.isometry_of_norm
    intro w
    obtain ⟨f,hf⟩ := identification.1 w
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      square _ (coords hf).1, square _ (coords hf).2]
    exact (identification.2.2.2.1 w f hf).symm
  change u ∈ closure (S : Set Space) ↔ _
  rw [hi.isEmbedding.closure_eq_preimage_closure_image, mem_preimage]
  change J u ∈ (S.map J).topologicalClosure ↔ _
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  constructor
  · intro h z hz
    rw [real_inner_comm]
    apply h
    rintro _ ⟨w,hw,rfl⟩
    exact hz w hw
  · intro h z hz
    rw [real_inner_comm]
    exact h z fun w hw => hz _ ⟨w,hw,rfl⟩

private lemma smoothEnds {u : Space} {f} (hf : Represents u f) (hu : u ∈ S) :
    f 0 = 0 ∧ f 1 = 0 := by
  simp only [S, smoothSubmodule, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range] at hu
  obtain ⟨φ,hφ⟩ := hu (0 : Fin 1)
  change P102.U4.testToDomainLp unitOpen p.ennreal φ =
    coordinateLp unitOpen p 0 (value unitOpen 1 p u) at hφ
  have e := P102.U4.testToDomainLp_ae unitOpen p.ennreal φ
  rw [hφ] at e
  have E : f =ᵐ[μ] φ ∘ coord.symm :=
    hf.2.2.1.symm.trans ((pulled 0 _).symm.trans
      (e.comp_tendsto back.quasiMeasurePreserving.tendsto_ae))
  unfold μ at E
  rw [restrict_Ioo_eq_restrict_Icc] at E
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one E
    (by simpa only [uIcc_of_le zero_le_one] using hf.1.continuousOn)
    (φ.continuous.comp coord.symm.continuous).continuousOn
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hn : x ∉ Ioo (0:ℝ) 1) : f x = 0 := by
    rw [he hx]
    change φ (coord.symm x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh : coord (coord.symm x) ∈ Ioo 0 1 := φ.tsupport_subset ht
    exact hn (by simpa using hh)
  exact ⟨h _ (by simp) (by simp), h _ (by simp) (by simp)⟩

private lemma realize (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioo 0 1) : ∃ u ∈ S, Represents u f := by
  have hd : MemLp (deriv f) 2 μ :=
    (hf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hk.deriv
  obtain ⟨u,hu,_⟩ := identification.2.1 f
    (hf.contDiffOn.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) |>.absolutelyContinuousOnInterval) hd
  refine ⟨u,?_,hu⟩
  simp only [S, smoothSubmodule, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range]
  intro i
  rw [Subsingleton.elim i 0]
  let φ : P102.U4.TestSpace ℝ unitOpen :=
    ⟨f ∘ coord, hf.comp coord.toContinuousLinearEquiv.contDiff,
      hk.comp_homeomorph coord.toHomeomorph, by
        change tsupport (f ∘ coord.toHomeomorph) ⊆ _
        rw [tsupport_comp_eq_preimage f coord.toHomeomorph]
        exact preimage_mono hs⟩
  refine ⟨φ,Lp.ext ((P102.U4.testToDomainLp_ae unitOpen p.ennreal φ).trans ?_)⟩
  have e := ((pulled 0 (value unitOpen 1 p u)).trans hu.2.2.1).symm.comp_tendsto
    mp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [e] with x hx
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using! hx

private lemma pair {u : Space} {f} (hf : Represents u f) (z : H) :
    ⟪J u,z⟫ = ∫ t, (z.fst t * f t + z.snd t * deriv f t) ∂μ := by
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def, ← integral_add
    (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(coords hf).1,(coords hf).2] with t ht ht'
  change ⟪(J u).fst t,z.fst t⟫ + ⟪(J u).snd t,z.snd t⟫ = _
  rw [ht,ht',Real.inner_apply,Real.inner_apply]
  ring

private lemma boundary {u : Space} {f} (hf : Represents u f) (z : H) {g}
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (ha : ⇑z.fst =ᵐ[μ] deriv g) (hb : ⇑z.snd =ᵐ[μ] g) :
    ⟪J u,z⟫ = f 1 * g 1 - f 0 * g 0 := by
  have h := hf.1.integral_deriv_mul_eq_sub hg
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at h
  rw [pair hf]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ha,hb] with t ht ht'
  rw [ht,ht']
  ring

private lemma primitiveDeriv {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (k : ℝ) :
    q =ᵐ[μ] deriv (fun x => k + ∫ t in (0:ℝ)..x, q t) := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hq.ae_hasDerivAt_integral] with x hx h
  have hx' : x ∈ [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self h
  exact ((hx hx' 0 (by simp)).const_add k).deriv.symm

-- Affine functions detect both traces. Conversely each pair orthogonal to
-- the smooth graph has first component the weak derivative of the second,
-- so the boundary formula annihilates it whenever both traces vanish.
theorem endpoints (u : Space) (f : ℝ → ℝ) (hf : Represents u f) :
    u ∈ zeroSpace ↔ f 0 = 0 ∧ f 1 = 0 := by
  rw [testCriterion]
  constructor
  · intro h
    have aux (c : ℝ) : f 1 * (1-c) - f 0 * (0-c) = 0 := by
      let g := fun x : ℝ => x - c
      have hc : ContDiff ℝ 1 g := contDiff_id.sub contDiff_const
      have hg : MemLp g 2 μ := by
        refine MemLp.of_bound hc.continuous.aestronglyMeasurable (1 + ‖c‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (norm_sub_le t c).trans (add_le_add_left (by
          rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le) _)
      have hd : MemLp (deriv g) 2 μ := by
        have e : deriv g = fun _ => 1 := funext fun x => ((hasDerivAt_id' x).sub_const c).deriv
        rw [e]; exact memLp_const _
      let z : H := WithLp.toLp 2 (hd.toLp _,hg.toLp _)
      have B {w : Space} {a} (ha : Represents w a) :
          ⟪J w,z⟫ = a 1 * (1-c) - a 0 * (0-c) :=
        boundary ha z hc.contDiffOn.absolutelyContinuousOnInterval hd.coeFn_toLp hg.coeFn_toLp
      rw [← B hf]
      apply h
      intro w hw
      obtain ⟨a,ha⟩ := identification.1 w
      obtain ⟨h0,h1⟩ := smoothEnds ha hw
      rw [B ha,h0,h1]; ring
    exact ⟨by simpa using aux 1, by simpa using aux 0⟩
  · rintro ⟨h0,h1⟩ z hz
    have hw : WeakIntervalDerivative 0 1 z.snd z.fst := by
      intro φ hφ hk hs
      obtain ⟨w,hS,hw⟩ := realize φ hφ hk hs
      refine Eq.trans ?_ (hz w hS)
      rw [pair hw]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by simp only [Real.inner_apply]; ring
    have hi : IntegrableOn (⇑z.snd) (Ioo 0 1) := (Lp.memLp _).integrable (by norm_num)
    have hj : IntegrableOn (⇑z.fst) (Ioo 0 1) := (Lp.memLp _).integrable (by norm_num)
    have hq := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hj
    obtain ⟨k,hk,hac⟩ := (intervalPrimitive zero_lt_one hi.locallyIntegrableOn
      hj.locallyIntegrableOn hw).2.1 hq
    rw [boundary hf z hac (primitiveDeriv hq k) hk,h0,h1]
    ring

private lemma incl : MeasurePreserving ((↑) : I → ℝ) volume μ := by
  unfold μ
  rw [restrict_Ioo_eq_restrict_Icc]
  exact unitInterval.measurePreserving_coe

private lemma asInterval (q : ℝ → ℝ) (x : I) :
    (∫ t in Iic x, q (t : ℝ)) = ∫ t in (0:ℝ)..(x:ℝ), q t := by
  have h := (MeasurableEmbedding.subtype_coe measurableSet_Icc).setIntegral_map
    (μ := (volume : Measure I)) q (Iic (x:ℝ))
  rw [incl.map_eq, μ, restrict_Ioo_eq_restrict_Icc,
    Measure.restrict_restrict measurableSet_Iic] at h
  have e : Iic (x : ℝ) ∩ Icc 0 1 = Icc 0 (x : ℝ) := by
    ext y; simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun a => ⟨a.2.1,a.1⟩, fun a => ⟨a.2,a.1,a.2.trans x.property.2⟩⟩
  rw [e] at h
  rw [intervalIntegral.integral_of_le x.property.1, ← integral_Icc_eq_integral_Ioc]
  exact h.symm

private lemma formula {u : Space} {f} (hf : Represents u f) (h0 : f 0 = 0) (t : I) :
    (∫ x in Iic t, deriv f (x : ℝ)) = f t := by
  have ht := hf.1.mono (c := 0) (d := t) (by
    rw [uIcc_of_le t.property.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl t.property.2)
  rw [asInterval,ht.integral_deriv_eq_sub,h0,sub_zero]

theorem matches_iff (u : Space) : u ∈ zeroSpace ↔ ∃ v : X, Matches u v := by
  constructor
  · intro hu
    obtain ⟨f,hf⟩ := identification.1 u
    obtain ⟨h0,h1⟩ := (endpoints u f hf).mp hu
    have hd := hf.2.1.comp_measurePreserving incl
    let v : Velocity := hd.toLp _
    have e : ⇑v =ᵐ[volume] fun t : I => deriv f t := hd.coeFn_toLp
    have hv : v ∈ meanZero := by
      rw [mem_meanZero, integral_congr_ae e]
      have h := formula hf h0 1
      have he : Iic (1 : I) = univ := eq_univ_of_forall fun x => x.property.2
      rw [he,setIntegral_univ] at h
      exact h.trans h1
    refine ⟨⟨v,hv⟩,f,hf,fun t => ?_,e.symm⟩
    exact (formula hf h0 t).symm.trans (integral_congr_ae (ae_restrict_of_ae e.symm))
  · rintro ⟨v,f,hf,hv,_⟩
    have h := PrimitiveSpace.space.2.2.2 v
    exact (endpoints u f hf).mpr ⟨(hv 0).trans h.2.1,(hv 1).trans h.2.2⟩

theorem fromVelocity (v : X) : ∃ u : Space, Matches u v := by
  let q := Function.extend ((↑) : I → ℝ) (⇑v.val) (fun _ => 0)
  have e : q ∘ ((↑) : I → ℝ) = ⇑v.val :=
    funext fun t => Subtype.val_injective.extend_apply (⇑v.val) (fun _ => 0) t
  have hq : MemLp q 2 μ := by
    rw [← incl.map_eq, (MeasurableEmbedding.subtype_coe measurableSet_Icc).memLp_map_measure_iff,
      e]
    exact Lp.memLp _
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hq.integrable (by norm_num))
  let f := fun x => ∫ t in (0:ℝ)..x, q t
  have ha : AbsolutelyContinuousOnInterval f 0 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : q =ᵐ[μ] deriv f := by simpa only [zero_add] using primitiveDeriv hi 0
  obtain ⟨u,hu,_⟩ := identification.2.1 f ha (hq.ae_eq hd)
  refine ⟨u,f,hu,fun t => ?_,?_⟩
  · unfold primitive
    rw [← e]
    exact (asInterval q t).symm
  · rw [← e]
    exact hd.symm.comp_tendsto incl.quasiMeasurePreserving.tendsto_ae

theorem normBounds (u : Space) (v : X) (h : Matches u v) :
    ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * ‖v‖ := by
  obtain ⟨f,hf,hv,hd⟩ := h
  have he := identification.2.2.2.1 u f hf
  have hm : MeasurableEmbedding ((↑) : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hs : ‖v‖^2 = ∫ t : I, (deriv f t)^2 := square v.val hd.symm
  rw [← incl.integral_comp hm, ← incl.integral_comp hm (fun t => (deriv f t)^2), ← hs] at he
  have h₁ : 0 ≤ ∫ t : I, (f t)^2 := integral_nonneg fun _ => sq_nonneg _
  have h₂ : (∫ t : I, (f t)^2) ≤ ‖v‖^2 := by
    calc
      _ ≤ ∫ _ : I, ‖v‖^2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrable_const _)
        refine Eventually.of_forall fun t => ?_
        change (f t)^2 ≤ ‖v‖^2
        rw [hv t, ← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact (point_bound v t).trans (mul_le_of_le_one_right (norm_nonneg _)
          (by simpa using Real.sqrt_le_sqrt t.property.2))
      _ = _ := by simp
  constructor
  · nlinarith [norm_nonneg u, norm_nonneg v]
  · nlinarith [norm_nonneg u, norm_nonneg v]

theorem characterization : characterizationSpec :=
  ⟨endpoints, matches_iff, fromVelocity, normBounds⟩

end FourVolumeAnalysis.AN17.ZeroEndpoints
