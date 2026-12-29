import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PoissonMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

noncomputable section
open MeasureTheory Filter Set P102.U4 P102.Trace TopologicalSpace
open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace JointExpansions.AN19.Flat
variable {n : ℕ} {k : ℝ}

theorem massPoint : Expected.massPoint := by
  intro k hk a η
  have h : η = 0 := Subsingleton.elim _ _
  have e : massRoot k η = k := by simp [massRoot,h,Real.sqrt_sq hk.le]
  exact ⟨h, by simp [massFlux,e], by simp [massProfile,e]⟩

private abbrev HS (n : ℕ) := HalfSobolev n ℂ 2
private def proj (i : SobolevIndex (n+1) 1) : HS n →L[ℂ] L2 n :=
  (PiLp.proj 1 _ i).comp (sobolevSubmodule ℂ (halfSpace n) 1 2).subtypeL

private lemma trace_eq {u : H1 n} {S : ℝ → ySpace n} (hs : representsSlices u S)
    {w : HS n} (hw : sobolevUnderlying w = u.val.1)
    {B : ℝ → BoundaryLp n ℂ 2} (hb : IsSliceRepresentative w B) :
    ⇑(S 0) =ᵐ[volume] fun y => B 0 (boundaryChange n y) := by
  have he : MeasurePreserving (boundaryChange n) volume volume :=
    (boundaryCoordinates_measurePreserving n).comp (PiLp.volume_preserving_ofLp (Fin n))
  let L : BoundaryLp n ℂ 2 →ₗᵢ[ℂ] ySpace n := Lp.compMeasurePreservingₗᵢ ℂ _ he
  have ha : S =ᵐ[halfLine] L ∘ B := by
    filter_upwards [hs.2,hb.2] with t ht h
    apply Lp.ext
    refine ht.trans (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (B t) he).symm)
    filter_upwards [he.quasiMeasurePreserving.ae h] with y hy
    rw [boundaryChange_point,hw] at hy
    exact hy.symm
  have hc := L.continuous.comp_continuousOn hb.1
  have hp := Measure.eqOn_open_of_ae_eq ha isOpen_Ioi
    (hs.1.mono Ioi_subset_Ici_self) (hc.mono Ioi_subset_Ici_self)
  have hz : S 0 = L (B 0) :=
    hp.of_subset_closure hs.1 hc Ioi_subset_Ici_self (by rw [closure_Ioi]) (show (0 : ℝ) ∈ Ici 0 by simp)
  rw [hz]
  exact Lp.coeFn_compMeasurePreserving _ he

private lemma density {u : HS n} (h : HasZeroFlatTrace u) : IsHalfSpaceTestLimit u := by
  by_cases hn : 1 ≤ n
  · exact flat_zero_trace_density n hn ℂ 2 (by simp) u h
  obtain ⟨w,hw⟩ := zero_trace_extension_tuple (by simp) u h
  have e : sobolevUnderlying w = flatZeroExtension (sobolevUnderlying u) :=
    hw (zeroSobolevIndex _ _)
  have neg : ∀ᵐ x ∂volume, x (Fin.last n) < 0 → sobolevUnderlying w x = 0 := by
    rw [e]
    filter_upwards [flatZeroExtension_ae (sobolevUnderlying u)] with x hx hneg
    rw [hx]
    apply indicator_of_notMem
    exact not_lt.mpr hneg.le
  have ap (j : ℕ) := halfSpace_approximation_of_wholeSpace (by simp) w neg
    (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  choose φ v hr hv using ap
  refine ⟨φ, fun j => restrictWholeSobolev (halfSpace n) (v j), ?_, ?_⟩
  · intro j i
    exact (restrictWholeLp_ae _ (sobolevDerivative (v j) i)).trans
      ((hr j i).filter_mono (ae_mono Measure.restrict_le_self))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun j => norm_nonneg _) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro j
    rw [← restrict_flatZeroExtension u w e]
    exact (restrictWholeSobolev_norm_sub_le _ (v j) w).trans (hv j).le

private def D (i : Fin (n+1)) : HS n →L[ℂ] L2 n := proj ⟨{i},by simp⟩
private def Z (n : ℕ) : HS n →L[ℂ] L2 n := proj (zeroSobolevIndex _ _)

private def pairMass (k : ℝ) (u : H1 n) (w : HS n) : ℂ :=
  (∑ i, ⟪D i w, u.val.2 i⟫_ℂ) + (k : ℂ)^2 * ⟪Z n w, u.val.1⟫_ℂ

private lemma vanish {T : ySpace n ≃L[ℂ] ySpace n} {a : E n → ℂ}
    {u : H1 n} (h : solvesMass k T a u) {w : HS n} (hw : IsHalfSpaceTestLimit w) :
    pairMass k u w = 0 := by
  obtain ⟨φ,v,hr,hv⟩ := hw
  have hc : Continuous (pairMass k u) := by unfold pairMass; fun_prop
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hv)
  apply tendsto_const_nhds.congr'
  filter_upwards with j
  change 0 = pairMass k u (v j)
  rw [← h.2 (φ j) (φ j).contDiff (φ j).hasCompactSupport (φ j).tsupport_subset]
  unfold massForm pairMass
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi : ⇑(D i (v j)) =ᵐ[volumeX n] coordDeriv i (φ j) := by
      have hh := hr j ⟨{i},by simp⟩
      simp only [multiPartial,Multiset.sort_singleton,partialWord,coordinateVector,
        EuclideanSpace.basisFun_apply] at hh
      exact hh
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    simp [RCLike.inner_apply,hx]
  · have hz : ⇑(Z n (v j)) =ᵐ[volumeX n] ⇑(φ j) := by
      have hh := hr j (zeroSobolevIndex _ _)
      simp only [multiPartial,zeroSobolevIndex,Multiset.sort_zero,partialWord] at hh
      exact hh
    rw [MeasureTheory.L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    simp [RCLike.inner_apply,hx]

private lemma uniqueMass (hk : 0 < k) {T : ySpace n ≃L[ℂ] ySpace n} {a : E n → ℂ}
    {u v : H1 n} (hu : solvesMass k T a u) (hv : solvesMass k T a v) : u = v := by
  obtain ⟨S,hS,hs⟩ := hu.1
  obtain ⟨R,hR,hr⟩ := hv.1
  obtain ⟨w,hw,dw⟩ := halfTuple u
  obtain ⟨z,hz,dz⟩ := halfTuple v
  obtain ⟨B,hB,_⟩ := exists_slice_representative_with_control (by simp) w
  obtain ⟨C,hC,_⟩ := exists_slice_representative_with_control (by simp) z
  have e : S 0 = R 0 := T.injective (Lp.ext (hs.trans hr.symm))
  have he : MeasurePreserving (boundaryChange n) volume volume :=
    (boundaryCoordinates_measurePreserving n).comp (PiLp.volume_preserving_ofLp (Fin n))
  let L : BoundaryLp n ℂ 2 →ₗᵢ[ℂ] ySpace n := Lp.compMeasurePreservingₗᵢ ℂ _ he
  have eb : B 0 = C 0 := by
    apply L.injective
    apply Lp.ext
    have eq := trace_eq hS hw hB
    rw [e] at eq
    exact (Lp.coeFn_compMeasurePreserving _ he).trans
      (eq.symm.trans ((trace_eq hR hz hC).trans (Lp.coeFn_compMeasurePreserving _ he).symm))
  have hbc : IsSliceRepresentative (w-z) (B-C) := by
    simpa [sub_eq_add_neg] using hB.add (hC.smul (-1 : ℂ))
  have h0 := slice_hasVerticalBoundaryValues (by simp) hbc
  rw [Pi.sub_apply,eb,sub_self] at h0
  have hd := density h0
  have hp := sub_eq_zero.mpr ((vanish hu hd).trans (vanish hv hd).symm)
  have hD (i) : D i (w-z) = u.val.2 i - v.val.2 i := by
    rw [map_sub, show D i w = _ from dw i, show D i z = _ from dz i]
  have hZ : Z n (w-z) = u.val.1 - v.val.1 := by
    rw [map_sub, show Z n w = _ from hw, show Z n z = _ from hz]
  unfold pairMass at hp
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub] at hp
  simp only [← inner_sub_right, hD,hZ,inner_self_eq_norm_sq_to_K] at hp
  have hreal : (∑ i, ‖u.val.2 i - v.val.2 i‖ ^ 2) + k^2 * ‖u.val.1 - v.val.1‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    exact hp
  have hn : 0 ≤ ∑ i, ‖u.val.2 i - v.val.2 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ k^2 * ‖u.val.1 - v.val.1‖ ^ 2 := by positivity
  have h1 := le_antisymm (by linarith : (∑ i, ‖u.val.2 i - v.val.2 i‖ ^ 2) ≤ 0) hn
  have h2 := le_antisymm (by linarith : k^2 * ‖u.val.1 - v.val.1‖ ^ 2 ≤ 0) hm
  apply Subtype.ext
  apply Prod.ext
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (mul_eq_zero.mp h2 |>.resolve_left (by positivity))))
  · funext i
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 i (Finset.mem_univ _))))

theorem massDirichlet : Expected.massDirichlet := by
  intro n k hk
  obtain ⟨T,hT,H⟩ := poissonMass n k hk
  refine ⟨T,hT,?_⟩
  intro f a ha
  obtain ⟨u,S,W,N,hs,ht,cw,hw,hd,cn,hn,hg,hG⟩ := H f a ha
  have hu : solvesMass k T a u := by
    refine ⟨⟨S,hs,?_⟩,fun φ hc hp => (hG φ hc hp).1⟩
    filter_upwards [ht 0 le_rfl] with x hx using by simpa [massProfile] using hx
  exact ⟨u,S,W,N,hu,fun _ hv => uniqueMass hk hv hu,hs,ht,cw,hw,hd,cn,hn,hg,hG⟩

private def radialRoot (k t : ℝ) := Real.sqrt (1 + (k*t)^2)
private def invRoot (k t : ℝ) := (radialRoot k t + 1)⁻¹

private inductive Germ (k : ℝ) : (ℝ → ℝ) → Prop
| const (c : ℝ) : Germ k (fun _ => c)
| arg : Germ k (fun t => t)
| root : Germ k (radialRoot k)
| inv : Germ k (invRoot k)
| add {f g} : Germ k f → Germ k g → Germ k (fun t => f t + g t)
| mul {f g} : Germ k f → Germ k g → Germ k (fun t => f t * g t)

private lemma rootSmooth (k : ℝ) : ContDiff ℝ ∞ (radialRoot k) := by
  unfold radialRoot
  exact ContDiff.sqrt (by fun_prop) (fun t => by positivity)

private lemma Germ.smooth {f} (h : Germ k f) : ContDiff ℝ ∞ f := by
  induction h with
  | const => exact contDiff_const
  | arg => exact contDiff_id
  | root => exact rootSmooth k
  | inv => exact ((rootSmooth k).add contDiff_const).inv (fun t => by unfold radialRoot; positivity)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

private lemma root_sub (k t : ℝ) :
    radialRoot k t - 1 = (k*t)^2 * invRoot k t := by
  have he : radialRoot k t ^ 2 = 1 + (k*t)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < radialRoot k t + 1 := by unfold radialRoot; positivity
  rw [invRoot,← div_eq_mul_inv,eq_div_iff hp.ne']
  nlinarith

private lemma Germ.next {f} (h : Germ k f) :
    ∃ g, Germ k g ∧ ∀ t, f t = f 0 + t * g t := by
  induction h with
  | const => exact ⟨_,.const 0,by simp⟩
  | arg => exact ⟨_,.const 1,by simp⟩
  | root =>
    refine ⟨_, ((Germ.const (k^2)).mul .arg).mul .inv, fun t => ?_⟩
    rw [show radialRoot k 0 = 1 by simp [radialRoot]]
    linarith [root_sub k t]
  | inv =>
    refine ⟨_, (((Germ.const (-(k^2)/2)).mul .arg).mul .inv).mul .inv, fun t => ?_⟩
    have hp : 0 < radialRoot k t + 1 := by unfold radialRoot; positivity
    have he : radialRoot k t ^ 2 = 1 + (k*t)^2 := Real.sq_sqrt (by positivity)
    rw [show invRoot k 0 = 1/2 by norm_num [invRoot,radialRoot],invRoot]
    field_simp
    nlinarith
  | add _ _ a b =>
    obtain ⟨_,ha,ea⟩ := a
    obtain ⟨_,hb,eb⟩ := b
    exact ⟨_,ha.add hb,fun t => by dsimp only; rw [ea t,eb t]; ring⟩
  | @mul f g hf hg a b =>
    obtain ⟨_,ha,ea⟩ := a
    obtain ⟨_,hb,eb⟩ := b
    refine ⟨_,(ha.mul hg).add ((Germ.const (f 0)).mul hb),fun t => ?_⟩
    dsimp only
    rw [ea t,eb t]
    ring

private def Scaled (m : ℝ) (a : Sym n) : Prop :=
  ContDiff ℝ ∞ a ∧ ∃ F : ℝ × E n → ℂ,
    (∀ p, p.2 ≠ 0 → ContDiffAt ℝ ∞ F p) ∧
    ∀ z, 2 < ‖z.2‖ → ∀ r : ℝ, 0 < r →
      a z = r ^ m • F (r⁻¹,r⁻¹ • z.2)

private lemma Scaled.step {m : ℝ} {a : Sym n} (h : Scaled m a) (v : E n × E n)
    (d : ℝ) (hd : d = 1 ∨ v.2 = 0) :
    Scaled (m-d) (fun z => fderiv ℝ a z v) := by
  obtain ⟨ha,F,hF,he⟩ := h
  refine ⟨(ha.fderiv_right (by simp)).clm_apply contDiff_const,
    fun p => fderiv ℝ F p (0,v.2),fun p hp =>
      ((hF p hp).fderiv_right (by simp)).clm_apply contDiffAt_const,?_⟩
  intro z hz r hr
  let L : E n × E n → ℝ × E n := fun w => (r⁻¹,r⁻¹ • w.2)
  have hl : HasFDerivAt L ((0 : (E n × E n) →L[ℝ] ℝ).prod
      (r⁻¹ • ContinuousLinearMap.snd ℝ (E n) (E n))) z :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul (r⁻¹))
  have hn : (L z).2 ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne')
    (norm_pos_iff.mp (by linarith : 0 < ‖z.2‖))
  have H := (((hF _ hn).differentiableAt (by simp)).hasFDerivAt.comp z hl).const_smul (r ^ m)
  have eq : a =ᶠ[𝓝 z] fun w => r ^ m • F (L w) := by
    filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hz)] with w hw
    exact he w hw r hr
  dsimp only
  rw [(H.congr_of_eventuallyEq eq).fderiv]
  change r ^ m • fderiv ℝ F (L z) (0, r⁻¹ • v.2) =
    r ^ (m-d) • fderiv ℝ F (L z) (0,v.2)
  rcases hd with rfl|hv
  · rw [show ((0 : ℝ), r⁻¹ • v.2) = r⁻¹ • ((0 : ℝ),v.2) by simp,
      map_smul,smul_smul,Real.rpow_sub hr,Real.rpow_one,div_eq_mul_inv]
  · simp [hv,show ((0 : ℝ),(0 : E n)) = 0 from rfl]

private lemma Scaled.words {m : ℝ} {a : Sym n} (h : Scaled m a) (α β : MI n) :
    Scaled (m - (∑ i, β i : ℕ)) (mixed α β a) := by
  have aux (l : List (E n)) : Scaled (m - l.length)
      (partials (l.map (fun v => (0,v))) a) := by
    induction l with
    | nil => simpa [partials] using h
    | cons v l ih =>
      simpa [partials,sub_add_eq_sub_sub] using ih.step (0,v) 1 (Or.inl rfl)
  have len : (coords β).length = ∑ i, β i := by
    simp only [coords,List.length_flatMap,List.length_replicate]
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    simp
  unfold mixed
  rw [← len]
  generalize coords α = l
  induction l with
  | nil => exact aux _
  | cons v l ih => simpa [partials] using ih.step (v,0) 0 (Or.inr rfl)

private lemma Scaled.symbol {m : ℝ} {a : Sym n} (h : Scaled m a) :
    IsSymbol univ m a := by
  refine ⟨isOpen_univ,h.1.contDiffOn,?_⟩
  intro K _ hc α β
  let s := m - (∑ i, β i : ℕ)
  obtain ⟨ha,F,hF,he⟩ := h.words α β
  have pos (ξ : E n) : 0 < rho ξ := by unfold rho; positivity
  have cw : Continuous (fun z : E n × E n => rho z.2 ^ s) := by
    have c : Continuous (fun z : E n × E n => rho z.2) := by unfold rho; fun_prop
    exact c.rpow_const fun z => Or.inl (pos _).ne'
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall (0 : E n) 2)).exists_bound_of_continuousOn
    (ha.continuous.norm.div cw (fun z => (Real.rpow_pos_of_pos (pos z.2) s).ne')).continuousOn
  let A := Metric.closedBall (0 : E n) 1 \ Metric.ball 0 (1/2)
  have hA : IsCompact A := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have cf : ContinuousOn F (Icc 0 1 ×ˢ A) := by
    intro p hp
    apply (hF p ?_).continuousAt.continuousWithinAt
    intro e
    exact hp.2.2 (by simp [e])
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hA).exists_bound_of_continuousOn cf
  refine ⟨max (max C D) 0,le_max_right _ _,?_⟩
  intro x hx ξ
  have hr := pos ξ
  have hs := Real.rpow_pos_of_pos hr s
  by_cases hξ : 2 < ‖ξ‖
  · have e : rho ξ ^ 2 = 1 + ‖ξ‖^2 := Real.sq_sqrt (by positivity)
    have h1 : 1 ≤ rho ξ := by nlinarith
    have h2 : ‖ξ‖ ≤ rho ξ := by nlinarith
    have h3 : rho ξ ≤ 2 * ‖ξ‖ := by nlinarith
    have hp : ((rho ξ)⁻¹,(rho ξ)⁻¹ • ξ) ∈ Icc 0 1 ×ˢ A := by
      refine ⟨⟨by positivity,inv_le_one_of_one_le₀ h1⟩,?_⟩
      simp only [A,Set.mem_sdiff,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),not_lt,inv_mul_eq_div]
      exact ⟨(div_le_iff₀ hr).mpr (by linarith),(le_div_iff₀ hr).mpr (by linarith)⟩
    rw [he (x,ξ) hξ _ hr,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD _ hp).trans
      ((le_max_right _ _).trans (le_max_left _ _))) hs.le
  · apply (div_le_iff₀ hs).mp
    have hcξ : ξ ∈ Metric.closedBall (0 : E n) 2 := by simpa [Metric.mem_closedBall] using (le_of_not_gt hξ)
    exact (le_abs_self _).trans ((hC (x,ξ) ⟨hx,hcξ⟩).trans ((le_max_left _ _).trans (le_max_left _ _)))

private lemma radialScaled {m : ℝ} {a : Sym n} {g : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (he : ∀ z, 2 < ‖z.2‖ → a z = ((‖z.2‖ ^ m * g ‖z.2‖⁻¹ : ℝ) : ℂ)) :
    Scaled m a := by
  refine ⟨ha,fun p => ((‖p.2‖ ^ m * g (p.1 / ‖p.2‖) : ℝ) : ℂ),?_,?_⟩
  · intro p hp
    have h := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := p)).norm ℝ hp
    have hn := norm_ne_zero_iff.mpr hp
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((h.rpow_const_of_ne hn).mul (hg.contDiffAt.comp p (contDiffAt_fst.div h hn)))
  · intro z hz r hr
    have hn : 0 < ‖z.2‖ := by linarith
    rw [he z hz]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    rw [show r⁻¹ / (r⁻¹ * ‖z.2‖) = ‖z.2‖⁻¹ by field_simp,
      Real.mul_rpow (by positivity) hn.le,Real.inv_rpow hr.le]
    have := Real.rpow_pos_of_pos hr m
    field_simp

private def tailRoot (k : ℝ) : ℕ → {g // Germ k g}
  | 0 => ⟨radialRoot k,.root⟩
  | j+1 => ⟨(tailRoot k j).property.next.choose,(tailRoot k j).property.next.choose_spec.1⟩

private def term (k : ℝ) (j : ℕ) : Sym n :=
  fun z => ((‖z.2‖ ^ (1-(j:ℝ)) * (tailRoot k j).val 0 : ℝ) : ℂ)

private lemma termSmooth (k : ℝ) (j : ℕ) {z : E n × E n} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (term k j) z := by
  have h := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := z)).norm ℝ hz
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((h.rpow_const_of_ne (norm_ne_zero_iff.mpr hz)).mul contDiffAt_const)

private lemma cutoff (n : ℕ) : ∃ χ : E n → ℂ, SymbolCutoff χ ∧ ∀ ξ, 2 < ‖ξ‖ → χ ξ = 1 := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,by norm_num,by norm_num⟩
  let χ : E n → ℂ := fun ξ => 1 - (b ξ : ℂ)
  have ht : ∀ ξ, 2 < ‖ξ‖ → χ ξ = 1 := by
    intro ξ h
    have e := b.zero_of_le_dist (x := ξ) (by simpa [b] using h.le)
    simp [χ,e]
  refine ⟨χ,⟨contDiff_const.sub (Complex.ofRealCLM.contDiff.comp b.contDiff),?_,2,ht⟩,ht⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : E n) b.rIn_pos] with ξ hξ
  simp [χ,b.one_of_mem_closedBall hξ]

private lemma rootLarge (k : ℝ) (ξ : E n) (h : 2 < ‖ξ‖) :
    massRoot k ξ = ‖ξ‖ * radialRoot k ‖ξ‖⁻¹ := by
  have hp : 0 < ‖ξ‖ := by linarith
  unfold massRoot radialRoot
  conv_rhs => lhs; rw [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

private lemma largeRemainder (k : ℝ) {χ : E n → ℂ} (hχ : ∀ ξ, 2 < ‖ξ‖ → χ ξ = 1)
    (N : ℕ) (z : E n × E n) (hz : 2 < ‖z.2‖) :
    remainderSym (fun w => massRoot k w.2) χ (term k) N z =
      ((‖z.2‖ ^ (1-(N:ℝ)) * (tailRoot k N).val ‖z.2‖⁻¹ : ℝ) : ℂ) := by
  have hp : 0 < ‖z.2‖ := by linarith
  induction N with
  | zero => simp [remainderSym,tailRoot,rootLarge k z.2 hz]
  | succ j ih =>
    have e : ∀ t, (tailRoot k j).val t =
        (tailRoot k j).val 0 + t * (tailRoot k (j+1)).val t :=
      (tailRoot k j).property.next.choose_spec.2
    unfold remainderSym at *
    rw [Finset.sum_range_succ,← sub_sub,ih,hχ _ hz,one_mul,e ‖z.2‖⁻¹]
    unfold term
    rw [Nat.cast_succ,← sub_sub,Real.rpow_sub hp (1 - (j:ℝ)) 1,Real.rpow_one]
    push_cast
    ring

theorem massSymbol : Expected.massSymbol := by
  intro n k hk
  let a : Sym n := fun z => massRoot k z.2
  have ha : ContDiff ℝ ∞ a := by
    have hs : ContDiff ℝ ∞ (fun z : E n × E n => Real.sqrt (‖z.2‖^2 + k^2)) :=
      ((contDiff_snd.norm_sq ℝ).add contDiff_const).sqrt fun z => by positivity
    exact Complex.ofRealCLM.contDiff.comp hs
  obtain ⟨χ,hχ,hlarge⟩ := cutoff n
  refine ⟨χ,term k,⟨?_,hχ,?_,?_⟩,?_⟩
  · apply Scaled.symbol
    apply radialScaled ha (rootSmooth k)
    intro z hz
    simp [a,rootLarge k z.2 hz]
  · intro j
    refine ⟨?_,fun z hz => (termSmooth k j hz.2).contDiffWithinAt⟩
    intro x _ ξ _ r hr
    simp only [term,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      Real.mul_rpow hr.le (norm_nonneg ξ),Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  · intro N _
    apply Scaled.symbol
    apply radialScaled _ (tailRoot k N).property.smooth (largeRemainder k hlarge N)
    apply ha.sub
    apply ContDiff.sum
    intro j _
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.2 = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have ht : Tendsto Prod.snd (𝓝 z) (𝓝 (0 : E n)) := hz ▸ continuousAt_snd
      filter_upwards [ht.eventually hχ.2.1] with w hw
      simp [hw]
    · exact (hχ.1.contDiffAt.comp z contDiffAt_snd).mul (termSmooth k j hz)
  · intro x _ ξ _
    simp [term,tailRoot,radialRoot]

theorem halfLineODE : Expected.halfLineODE := by
  intro k _ c u
  have h (t : ℝ) : HasDerivAt u (-(k : ℂ) * u t) t := by
    have hd := (((hasDerivAt_id' t).const_mul (-k)).exp.ofReal_comp.mul_const c)
    convert hd using 1
    · simp [u,Complex.real_smul]
      ring
  have e : deriv u = fun t => -(k : ℂ) * u t := funext fun t => (h t).deriv
  have hz : u 0 = c := by simp [u]
  refine ⟨hz,by simp [e,hz,Complex.real_smul],?_⟩
  intro t
  rw [e, ((h t).const_mul (-(k : ℂ))).deriv]
  ring

end JointExpansions.AN19.Flat
