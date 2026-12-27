import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorSobolev
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4
open scoped ENNReal NNReal ContDiff
namespace JointAnalysis.AN11.Weak
variable {d k l : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Reassemble the finite family of absolutely continuous components in Euclidean norm. -/
lemma vectorAC {a b : ℝ} {g : ℝ → Space k}
    (h : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b) :
    AbsolutelyContinuousOnInterval g a b := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  have aux (s : Finset (Fin k)) :
      AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, g t i • e i) a b := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : Space k))).contDiffOn.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).lipschitzWith.comp_absolutelyContinuousOnInterval (h i)).add ih
  convert aux Finset.univ using 1
  exact funext fun t => (e.sum_repr (g t)).symm

lemma vectorDeriv {g : ℝ → Space k} {v : Space k} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => g s i) (v i) t) : HasDerivAt g v t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have H : HasDerivAt (fun s => (g s).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t H

local notation "μ[" U "]" => volume.restrict (U : Set (Space _))

/-- Use a common full-measure family of lines for all input coordinates. On each
compact subinterval the continuous representative has compact image, so the
outer map is Lipschitz there even without a global bound. -/
lemma chainCoord (u : VectorSobolev k Ω 1 p) (F : Space k → Space l)
    (hF : ContDiff ℝ 1 F) (r : Fin l)
    (w : DomainLp ℝ Ω p) (D : Fin d → DomainLp ℝ Ω p)
    (hw : w =ᵐ[μ[Ω]] fun x => F (vectorUnderlying u x) r)
    (hD : ∀ j, D j =ᵐ[μ[Ω]] fun x =>
      fderiv ℝ F (vectorUnderlying u x) (vectorDerivative u (firstSobolevIndex j) x) r)
    (j : Fin d) :
    distributionPartial {j} (regularDistribution Ω w) = regularDistribution Ω (D j) := by
  have hd := Nat.zero_lt_of_lt j.isLt
  have H (i : Fin k) := (acl_characterization d hd ℝ Ω j (sobolevUnderlying (u i))
    (firstWeakDerivative (u i) j) (domainLp_locallyIntegrable Ω p _)
    (domainLp_locallyIntegrable Ω p _)).mp
    (P102.U4.sobolev_derivative_distribution Ω 1 p (u i) (firstSobolevIndex j))
  unfold ACL.HasRepresentative at H
  choose f he hf using H
  let g : Space d → Space k := fun x => WithLp.toLp 2 fun i => f i x
  have hg : vectorUnderlying u =ᵐ[μ[Ω]] g := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact PiLp.ext fun i => hx i
  let L : Space l →L[ℝ] ℝ := EuclideanSpace.proj r
  apply acl_converse d hd ℝ Ω j w (D j) (domainLp_locallyIntegrable Ω p _)
    (domainLp_locallyIntegrable Ω p _)
  refine ⟨L ∘ F ∘ g, hw.trans (hg.fun_comp (L ∘ F)), ?_⟩
  filter_upwards [ae_all_iff.mpr hf, acl_ae_on_fibers Ω j hg,
    acl_ae_on_fibers Ω j (hD j)] with z hz hgz hDz
  let G := g ∘ ACL.line j z
  constructor
  · intro a b hab
    have hc : AbsolutelyContinuousOnInterval G a b :=
      vectorAC fun i => (hz i).1 a b hab
    obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc.image_of_continuousOn hc.continuousOn)
      hF.locallyLipschitz.locallyLipschitzOn
    exact L.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hc)
  · filter_upwards [ae_all_iff.mpr (fun i => (hz i).2), hgz, hDz] with t ht hut hdt
    rw [hdt, hut]
    have Ht : HasDerivAt G (vectorDerivative u (firstSobolevIndex j) (ACL.line j z t)) t :=
      vectorDeriv ht
    exact L.hasFDerivAt.comp_hasDerivAt t
      (((hF.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t Ht)

/-- A bound along the essential range suffices for integrability of the differential. -/
lemma buildChain (u : VectorSobolev k Ω 1 p) (F : Space k → Space l)
    (hF : ContDiff ℝ 1 F) (hm : MemLp (F ∘ vectorUnderlying u) p μ[Ω])
    (C : ℝ) (hc : ∀ᵐ x ∂μ[Ω], ‖fderiv ℝ F (vectorUnderlying u x)‖ ≤ C) :
    ∃ w, Expected.ChainGraph u F w := by
  let G (j : Fin d) (x : Space d) :=
    fderiv ℝ F (vectorUnderlying u x) (vectorDerivative u (firstSobolevIndex j) x)
  have hk (j : Fin d) : MemLp (G j) p μ[Ω] := by
    have hv := vectorDerivative_memLp u (firstSobolevIndex j)
    apply hv.of_le_mul (c := C)
    · exact (hF.continuous_fderiv_apply (by decide)).comp_aestronglyMeasurable
        ((vectorDerivative_memLp u (zeroSobolevIndex d 1)).aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
    · filter_upwards [hc] with x hx
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have H (r : Fin l) : ∃ w : Sobolev ℝ Ω 1 p,
      sobolevUnderlying w =ᵐ[μ[Ω]] (fun x => F (vectorUnderlying u x) r) ∧
      ∀ j, firstWeakDerivative w j =ᵐ[μ[Ω]] (fun x => G j x r) := by
    let L : Space l →L[ℝ] ℝ := EuclideanSpace.proj r
    let v : DomainLp ℝ Ω p := (hm.continuousLinearMap_comp L).toLp _
    let D : Fin d → DomainLp ℝ Ω p := fun j => ((hk j).continuousLinearMap_comp L).toLp _
    have hv : v =ᵐ[μ[Ω]] (fun x => F (vectorUnderlying u x) r) :=
      (hm.continuousLinearMap_comp L).coeFn_toLp
    have hD (j) : D j =ᵐ[μ[Ω]] (fun x => G j x r) :=
      ((hk j).continuousLinearMap_comp L).coeFn_toLp
    obtain ⟨w, hw, hd⟩ := firstOrder_graph Ω p v D (chainCoord u F hF r v D hv hD)
    exact ⟨w, hw.symm ▸ hv, fun j => (hd j).symm ▸ hD j⟩
  choose w hw hd using H
  refine ⟨w, ?_, fun j => ?_⟩
  · filter_upwards [ae_all_iff.mpr hw] with x hx
    exact PiLp.ext fun i => hx i
  · filter_upwards [ae_all_iff.mpr (fun i => hd i j)] with x hx
    exact PiLp.ext fun i => hx i

lemma boundReal {E : Type} [NormedAddCommGroup E] {x : E} {C : ℝ≥0∞}
    (hc : C ≠ ⊤) (h : ‖x‖ₑ ≤ C) : ‖x‖ ≤ C.toReal := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hc).mp h

lemma lip {F : Space k → Space l} (hF : ContDiff ℝ 1 F) (hb : derivativeSup F ≠ ⊤) :
    LipschitzWith (derivativeSup F).toNNReal F := by
  apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by decide))
  intro z
  exact NNReal.coe_le_coe.mp (boundReal hb (le_iSup (fun x => ‖fderiv ℝ F x‖ₑ) z))

theorem localChain : Expected.localChain := by
  intro d k l Ω p _ _ f F hf hF hb
  suffices H : ∀ V : Opens (Space d), IsCompact (closure (V : Set (Space d))) →
      closure (V : Set (Space d)) ⊆ (Ω : Set (Space d)) → ∀ u : VectorSobolev k V 1 p,
      f =ᵐ[μ[V]] vectorUnderlying u → ∃ w, Expected.ChainGraph u F w by
    refine ⟨fun V hc hv => ?_, H⟩
    obtain ⟨u, hu⟩ := hf V hc hv
    obtain ⟨w, hw, _⟩ := H V hc hv u hu
    exact ⟨w, (hu.fun_comp F).trans hw.symm⟩
  intro V hc hv u hu
  have hvol : volume (V : Set (Space d)) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top
  let : IsFiniteMeasure (volume.restrict (V : Set (Space d))) :=
    isFiniteMeasure_restrict.mpr hvol.ne
  have hm := vectorDerivative_memLp u (zeroSobolevIndex d 1)
  rcases hb with hb | hb
  · have hL := lip hF hb
    have hL' : LipschitzWith (derivativeSup F).toNNReal (fun x => F x - F 0) :=
      fun x y => by simpa only [edist_sub_right] using hL x y
    apply buildChain u F hF _ (derivativeSup F).toReal
    · exact Eventually.of_forall fun x => boundReal hb
        (le_iSup (fun z => ‖fderiv ℝ F z‖ₑ) (vectorUnderlying u x))
    · have h := (hL'.comp_memLp (sub_self _) hm).add (memLp_const (F 0))
      simpa only [Pi.add_def, Function.comp_def, sub_add_cancel] using h
  · let B := Metric.closedBall (0 : Space k) (vectorEssSup V f).toReal
    have hB : IsCompact B := isCompact_closedBall _ _
    have hin : ∀ᵐ x ∂μ[V], vectorUnderlying u x ∈ B := by
      filter_upwards [hu, ae_le_eLpNormEssSup (f := f) (μ := μ[V])] with x hx h
      rw [← hx, Metric.mem_closedBall, dist_zero_right]
      exact boundReal (hb V hc hv) h
    obtain ⟨A, hA⟩ := hB.exists_bound_of_continuousOn hF.continuous.continuousOn
    obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn
      (hF.continuous_fderiv (by decide)).continuousOn
    exact buildChain u F hF (MemLp.of_bound
      (hF.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable) A (hin.mono fun x hx => hA _ hx))
      C (hin.mono fun x hx => hC _ hx)

lemma indexCases (α : SobolevIndex d 1) :
    α = zeroSobolevIndex d 1 ∨ ∃ j, α = firstSobolevIndex j := by
  by_cases h : α.val = 0
  · exact Or.inl (Subtype.ext h)
  have h1 := α.property
  have h2 := Multiset.card_eq_zero.not.mpr h
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp (show α.val.card = 1 by omega)
  exact Or.inr ⟨j, Subtype.ext hj⟩

theorem globalChain : Expected.globalChain := by
  intro d k l p _ _ u F hF hz hb
  have hL := lip hF hb
  have hC (z) := boundReal hb (le_iSup (fun x => ‖fderiv ℝ F x‖ₑ) z)
  obtain ⟨w, hw⟩ := buildChain u F hF
    (hL.comp_memLp hz (vectorDerivative_memLp u (zeroSobolevIndex d 1)))
    _ (Eventually.of_forall fun x => hC (vectorUnderlying u x))
  refine ⟨w, hw, ?_⟩
  unfold Expected.vectorSobolevNormValue
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  let μ := volume.restrict ((⊤ : Opens (Space d)) : Set (Space d))
  have H : ∀ᵐ x ∂μ, ‖vectorDerivative w α x‖ ≤
      (derivativeSup F).toReal * ‖vectorDerivative u α x‖ := by
    rcases indexCases α with rfl | ⟨j, rfl⟩
    · change ∀ᵐ x ∂μ, ‖vectorUnderlying w x‖ ≤
        (derivativeSup F).toReal * ‖vectorUnderlying u x‖
      filter_upwards [hw.1] with x hx
      change vectorUnderlying w x = (F ∘ vectorUnderlying u) x at hx
      rw [hx, Function.comp_apply]
      simpa only [hz, sub_zero] using! hL.norm_sub_le (vectorUnderlying u x) 0
    · filter_upwards [hw.2 j] with x hx
      change vectorDerivative w (firstSobolevIndex j) x = _ at hx
      rw [hx]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (vectorDerivative_memLp w α).aestronglyMeasurable H p
  rw [ENNReal.ofReal_toReal hb] at he
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb (vectorDerivative_memLp u α).ne) he

theorem boundedProduct : Expected.boundedProduct := by
  intro d 𝕜 _ Ω p hp _ u v hu hv
  obtain ⟨w, hw, hd⟩ := product_rule 𝕜 Ω p u v hu hv
  refine ⟨w, hw, hd, ?_⟩
  rw [P102.U4.sobolev_norm Ω 1 p w, P102.U4.sobolev_norm Ω 1 p u,
    P102.U4.sobolev_norm Ω 1 p v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α _
  let μ := volume.restrict (Ω : Set (Space d))
  have h1 := ENNReal.mul_ne_top hu.ne (Lp.memLp (sobolevDerivative v α)).ne
  have h2 := ENNReal.mul_ne_top hv.ne (Lp.memLp (sobolevDerivative u α)).ne
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_add h1 h2]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
  have A := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm
    (f := (sobolevDerivative v α : Space d → 𝕜)) p hu.aestronglyMeasurable
  have B := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm
    (f := (sobolevDerivative u α : Space d → 𝕜)) p hv.aestronglyMeasurable
  rcases indexCases α with rfl | ⟨j, rfl⟩
  · exact (eLpNorm_congr_ae hw).le.trans (A.trans le_self_add)
  · rw [add_comm]
    refine (eLpNorm_congr_ae (hd j)).le.trans (le_trans ?_ (add_le_add B A))
    exact eLpNorm_add_le hp.out

end JointAnalysis.AN11.Weak
