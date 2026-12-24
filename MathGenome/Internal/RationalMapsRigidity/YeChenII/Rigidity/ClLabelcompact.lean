import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLabelcompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Hurwitz

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace YeChenII

open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn IsHolomorphicMotion)
open ClLabelcompactSpec
open DiskSpec (S PlaneSphereHolomorphicOn)
open D12Complex (SphereCoordinate sphereCoordinate PlaneSphereHolomorphicAt)
open NormalitySpec (restrictedFamily)

open private parameterSphereContinuousAt parameterSphereChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti
open private coordinate_open coordinate_continuousAt coordinate_exists from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private standardTriple standardFamily standardNormal normalizer_omits
  continuous_denormalizer from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
open private sphericalSpace sphericalSpace_dist compactOpen_iff extendMap extendMap_apply from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem parameterHolomorphic_comp {n : ℕ} {U : Set (ParameterSpace n)}
    {V : Set ℂ} {f : ParameterSpace n → S} {L : ℂ → ParameterSpace n}
    (hf : ParameterSphereHolomorphicOn U f) (hV : IsOpen V)
    (hL : Differentiable ℂ L) (hm : MapsTo L V U) :
    PlaneSphereHolomorphicOn V (f ∘ L) := by
  refine ⟨hV, fun z hz => ?_⟩
  obtain ⟨d, W, hW, hmem, _, hmap, hd⟩ := hf.2 (L z) (hm hz)
  exact ⟨(parameterSphereContinuousAt hf (hm hz)).comp (hL z).continuousAt,
    d, hmap hmem, L ⁻¹' W, hmem, hW.preimage hL.continuous, fun w hw =>
      (hd.differentiableAt (hW.mem_nhds hw)).comp w (hL w)⟩

private def complexLine {n : ℕ} (t v : ParameterSpace n) (z : ℂ) : ParameterSpace n :=
  t + z • v

private theorem differentiable_complexLine {n : ℕ} (t v : ParameterSpace n) :
    Differentiable ℂ (complexLine t v) :=
  Differentiable.add (differentiable_const _) (differentiable_id.smul_const v)

private theorem complexLine_mapsTo {n : ℕ} (t v : ParameterSpace n) (r : ℝ)
    (hv : ‖v‖ ≤ 1) : MapsTo (complexLine t v) (ball 0 r) (ball t r) := by
  intro z hz
  simp only [mem_ball, complexLine, dist_zero_right] at hz ⊢
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt hz

private theorem tendsto_distance_zero {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {x : X} (hu : ∀ j, dist (u j) x < 1 / ((j : ℝ) + 1)) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))]
    with j hj
  exact (hu j).trans hj

section Equicontinuity

local instance : MetricSpace S := sphericalSpace
local instance : CompactSpace S := D12Complex.sphere_compact

/-- A failure of equicontinuity gives line restrictions on a common disk. Their normalized
subsequence converges at both the origin and the parameter tending to the origin. -/
private theorem labelEquicontinuous {n : ℕ} {U : Set (ParameterSpace n)} {E : Set S}
    (hU : IsOpen U) {h : ParameterSpace n → E → S}
    (hi : ∀ t ∈ U, Injective (h t))
    (hh : ∀ x, ParameterSphereHolomorphicOn U (fun t => h t x))
    {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equicontinuous (fun x : E => fun t : U => h t x) := by
  classical
  let T : ParameterSpace n → MobiusTriple := fun t =>
    if ht : t ∈ U then ⟨(h t a, h t b, h t c),
      fun e => hab (hi t ht e), fun e => hac (hi t ht e), fun e => hbc (hi t ht e)⟩
    else standardTriple
  have hT (t : ParameterSpace n) (ht : t ∈ U) :
      (T t).val = (h t a, h t b, h t c) := by simp [T, ht]
  intro t
  have hTc : ContinuousAt T t.val := by
    rw [ContinuousAt, tendsto_subtype_rng]
    apply (((parameterSphereContinuousAt (hh a) t.2).prodMk
      ((parameterSphereContinuousAt (hh b) t.2).prodMk
        (parameterSphereContinuousAt (hh c) t.2)))).congr
    filter_upwards [hU.mem_nhds t.2] with p hp using (hT p hp).symm
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds t.2)
  obtain ⟨da, hda, ha⟩ := Metric.continuousAt_iff.mp (parameterSphereContinuousAt (hh a) t.2) ε hε
  obtain ⟨db, hdb, hb⟩ := Metric.continuousAt_iff.mp (parameterSphereContinuousAt (hh b) t.2) ε hε
  obtain ⟨dc, hdc, hc⟩ := Metric.continuousAt_iff.mp (parameterSphereContinuousAt (hh c) t.2) ε hε
  by_contra! hfail
  have hbad (j : ℕ) : ∃ p : U, ∃ x : E,
      dist p t < min (r / 2) (1 / ((j : ℝ) + 1)) ∧
      ε ≤ dist (h t x) (h p x) ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    let δ := min (min (r / 2) (1 / ((j : ℝ) + 1))) (min da (min db dc))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨p, hp, x, hx⟩ := hfail δ hδ
    have hp' : dist p.val t.val < min da (min db dc) := hp.trans_le (min_le_right _ _)
    refine ⟨p, x, hp.trans_le (min_le_left _ _), hx, ?_, ?_, ?_⟩
    · rintro rfl
      exact (not_lt_of_ge hx) (by rw [dist_comm]; exact ha (hp'.trans_le (min_le_left _ _)))
    · rintro rfl
      exact (not_lt_of_ge hx) (by
        rw [dist_comm]
        exact hb (hp'.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    · rintro rfl
      exact (not_lt_of_ge hx) (by
        rw [dist_comm]
        exact hc (hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  choose p x hp hsep hxa hxb hxc using hbad
  let s (j : ℕ) : ℂ := (dist (p j).val t.val : ℝ)
  have hs0 (j) : s j ≠ 0 := by
    have hne : (p j).val ≠ t.val := by
      intro eq
      exact (not_le_of_gt hε) (by simpa [eq] using hsep j)
    simpa only [s, Complex.ofReal_ne_zero] using (dist_pos.mpr hne).ne'
  let v (j : ℕ) := (s j)⁻¹ • ((p j).val - t.val)
  let L (j : ℕ) := complexLine t.val (v j)
  have hnorm (j) : ‖v j‖ = 1 := by
    rw [show v j = (s j)⁻¹ • ((p j).val - t.val) from rfl, norm_smul, norm_inv]
    rw [show ‖s j‖ = ‖(p j).val - t.val‖ by
      dsimp [s]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fun he => hs0 j (by simp [s, dist_eq_norm, he])))
  have hL0 (j) : L j 0 = t.val := by simp [L, complexLine]
  have hLs (j) : L j (s j) = (p j).val := by
    simp [L, complexLine, v, smul_smul, hs0 j, add_sub_cancel]
  let D := ball (0 : ℂ) r
  have hL (j) : MapsTo (L j) D U :=
    (complexLine_mapsTo _ _ _ (hnorm j).le).mono_right hrU
  have hcomp (j) (y : E) : PlaneSphereHolomorphicOn D ((fun u => h u y) ∘ L j) :=
    parameterHolomorphic_comp (hh y) isOpen_ball (differentiable_complexLine _ _) (hL j)
  let F (j : ℕ) (z : ℂ) := mobiusNormalization (T (L j z)) standardTriple (h (L j z) (x j))
  have hF (j) : F j ∈ standardFamily (M := .plane) D := by
    refine ⟨⟨isOpen_ball, fun z hz => ?_⟩, normalizer_omits (t := T ∘ L j) ?_⟩
    · have he : (fun w => (T (L j w)).val) =ᶠ[𝓝 z]
          (fun w => (h (L j w) a, h (L j w) b, h (L j w) c)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hT _ (hL j hw)
      have hconst (w : S) : PlaneSphereHolomorphicAt (fun _ => w) z :=
        (Germs.holomorphic_const (M := .plane) (N := .sphere) D w isOpen_ball).2 z hz
      exact mobiusNormalization_holomorphic (T ∘ L j) (fun _ => standardTriple) _ z
        (((hcomp j a).2 z hz).congr (he.symm.fun_comp Prod.fst))
        (((hcomp j b).2 z hz).congr (he.symm.fun_comp fun p => p.2.1))
        (((hcomp j c).2 z hz).congr (he.symm.fun_comp fun p => p.2.2))
        (hconst _) (hconst _) (hconst _) ((hcomp j (x j)).2 z hz)
    · intro z hz
      have hinj := hi _ (hL j hz)
      change h (L j z) (x j) ≠ (T (L j z)).val.1 ∧
        h (L j z) (x j) ≠ (T (L j z)).val.2.1 ∧
        h (L j z) (x j) ≠ (T (L j z)).val.2.2
      rw [hT _ (hL j hz)]
      exact ⟨fun e => hxa j (hinj e), fun e => hxb j (hinj e), fun e => hxc j (hinj e)⟩
  obtain ⟨σ, g, hσ, hgc, hlim⟩ := (standardNormal (M := .plane) (U := D) isOpen_ball).2 F hF
  have hK : closedBall (0 : ℂ) (r / 2) ⊆ D := closedBall_subset_ball (half_lt_self hr)
  have hs (j) : dist (s j) 0 = dist (p j) t := by
    simp [s, Complex.norm_real, abs_of_nonneg dist_nonneg, dist_zero_right, Subtype.dist_eq]
  have hsK (j) : s j ∈ closedBall (0 : ℂ) (r / 2) := by
    rw [mem_closedBall, hs]
    exact (hp j).le.trans (min_le_left _ _)
  have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) (r / 2) := mem_closedBall_self (half_pos hr).le
  have hlimK : TendstoUniformlyOn (F ∘ σ) g atTop (closedBall (0 : ℂ) (r / 2)) :=
    Metric.tendstoUniformlyOn_iff.mpr (fun e he => by
      filter_upwards [hlim.2 _ (isCompact_closedBall _ _) hK e he] with j hj z hz
      rw [dist_comm (g z), sphericalSpace_dist]
      exact hj z hz)
  have hzero := hlimK.tendsto_at h0K
  have hst := tendsto_distance_zero (fun j => (hs j).trans_lt
    ((hp j).trans_le (min_le_right _ _)))
  have hst' := hst.comp hσ.tendsto_atTop
  have hgst : Tendsto (g ∘ s ∘ σ) atTop (𝓝 (g 0)) :=
    ((hgc 0 (hK h0K)).continuousAt (isOpen_ball.mem_nhds (hK h0K))).tendsto.comp hst'
  have hvalue : Tendsto (fun j => F (σ j) (s (σ j))) atTop (𝓝 (g 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlimK (e / 2) (half_pos he),
      Metric.tendsto_nhds.mp hgst (e / 2) (half_pos he)] with j hj hj'
    have hb' := hj (s (σ j)) (hsK (σ j))
    have ht' := dist_triangle (F (σ j) (s (σ j))) (g (s (σ j))) (g 0)
    dsimp [Function.comp_def] at hb' hj'
    rw [dist_comm (g (s (σ j))) (F (σ j) (s (σ j)))] at hb'
    linarith
  have hpt : Tendsto (fun j => (p j).val) atTop (𝓝 t.val) :=
    tendsto_distance_zero fun j => (hp j).trans_le (min_le_right _ _)
  have hTpt := hTc.tendsto.comp (hpt.comp hσ.tendsto_atTop)
  have hundo (u : ParameterSpace n) (y : E) :
      mobiusNormalization standardTriple (T u)
          (mobiusNormalization (T u) standardTriple (h u y)) = h u y :=
    (mobiusNormalization_inverse (T u) standardTriple).2.2.1 _
  have hleft : Tendsto (fun j => h t (x (σ j))) atTop
      (𝓝 (mobiusNormalization standardTriple (T t) (g 0))) := by
    have ht := continuous_denormalizer.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := T t.val)).prodMk_nhds hzero)
    convert ht using 1
    ext j
    simp [F, hL0, hundo]
  have hright : Tendsto (fun j => h (p (σ j)) (x (σ j))) atTop
      (𝓝 (mobiusNormalization standardTriple (T t) (g 0))) := by
    have ht := continuous_denormalizer.continuousAt.tendsto.comp
      (hTpt.prodMk_nhds hvalue)
    convert ht using 1
    ext j
    simp [F, hLs, hundo]
  have hdist := hleft.dist hright
  rw [dist_self] at hdist
  obtain ⟨j, hj⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hsep (σ j))) hj

private theorem compactClosure_of_equicontinuous
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {I : Type*} {f : I → C(X, S)}
    (hf : Equicontinuous (fun i x => f i x)) :
    IsCompact (closure (range f)) := by
  have he := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := X) (β := S)
  let : T2Space (UniformOnFun X S {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) (show {x} ∈ {K | IsCompact K} from
        isCompact_singleton))
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hk => hk)
    (F := fun f : C(X, S) => (f : X → S))
  · exact he.isClosedEmbedding
  · intro K hK
    exact ((equicontinuous_iff_range.mp hf).comp
      (fun g : range f => (⟨g.val, by
        obtain ⟨i, hi⟩ := g.2
        exact ⟨i, congrArg (fun u : C(X, S) => (u : X → S)) hi⟩⟩ :
        range (fun i x => f i x)))).equicontinuousOn K
  · exact fun _ _ _ _ => ⟨univ, isCompact_univ, fun _ _ => mem_univ _⟩

end Equicontinuity


section Limits

open private sphereMetric dist_chordal from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.SphericalLimits

local instance : MetricSpace S := sphereMetric
local instance : CompactSpace S := D12Complex.sphere_compact

private theorem approximateLabel {n : ℕ} {U : Set (ParameterSpace n)} {E : Set S}
    (hU : IsOpen U) {h : ParameterSpace n → E → S}
    (hh : ∀ x, ParameterSphereHolomorphicOn U (fun t => h t x))
    {g : C(U, S)} (hg : g ∈ labelClosure U h) :
    ∃ (x : ℕ → E) (G : ParameterSpace n → S),
      ParameterSphereHolomorphicOn U G ∧ (∀ t : U, G t = g t) ∧
      ∀ K ⊆ U, IsCompact K →
        TendstoUniformlyOn (fun j t => h t (x j)) G atTop K := by
  let := hU.locallyCompactSpace
  let := UniformSpace.pseudoMetricSpace C(U, S)
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.mp hg
  have hx (j) : ∃ x : E, ∀ t : U, f j t = h t x := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hf j
    exact ⟨x, hx⟩
  choose x hx using hx
  let G := extendMap g
  have hG : ∀ t : U, G t = g t := extendMap_apply g
  have hlocal := (compactOpen_iff (F := fun j t => h t (x j)) (f := G)
    (Eventually.of_forall hx) (fun t => (hG t).symm)).mp hfg
  have hchord (K) (hKU : K ⊆ U) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ t ∈ K, D12Complex.Chordal.chordal (h t (x j)) (G t) < ε := by
    filter_upwards [hlocal.2 K hK hKU ε hε] with j hj t ht
    exact (sphericalChordalBounds _ _).2.2.trans_lt (hj t ht)
  exact ⟨x, G, (parameterSphereHolomorphicLimit hU (fun j => hh (x j)) hchord).1,
    hG, fun K hKU hK => Metric.tendstoUniformlyOn_iff.mpr
      (by simpa only [dist_chordal, dist_comm] using hchord K hKU hK)⟩

/-- A common chart near a contact reduces separation to scalar Hurwitz. -/
private theorem locally_eq_of_contact {n : ℕ} {U : Set (ParameterSpace n)}
    {A B : ℕ → ParameterSpace n → S} {F G : ParameterSpace n → S}
    (hF : ParameterSphereHolomorphicOn U F) (hG : ParameterSphereHolomorphicOn U G)
    (hA : ∀ j, ParameterSphereHolomorphicOn U (A j))
    (hB : ∀ j, ParameterSphereHolomorphicOn U (B j))
    (hAF : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn A F atTop K)
    (hBG : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn B G atTop K)
    (hne : ∀ᶠ j in atTop, ∀ t ∈ U, A j t ≠ B j t)
    {t : ParameterSpace n} (ht : t ∈ U) (heq : F t = G t) :
    F =ᶠ[𝓝 t] G := by
  obtain ⟨d, hd⟩ := coordinate_exists (F t)
  have hd' : G t ∈ (sphereCoordinate d).source := heq ▸ hd
  let W := (sphereCoordinate d).source
  have hW : IsOpen W := coordinate_open d
  have hn : U ∩ (F ⁻¹' W ∩ G ⁻¹' W) ∈ 𝓝 t :=
    inter_mem (hF.1.mem_nhds ht)
      (inter_mem (parameterSphereContinuousAt hF ht (hW.mem_nhds hd))
        (parameterSphereContinuousAt hG ht (hW.mem_nhds hd')))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let K := closedBall t r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKW : K ⊆ U ∩ (F ⁻¹' W ∩ G ⁻¹' W) :=
    (closedBall_subset_ball (half_lt_self hR)).trans hsub
  have hKU : K ⊆ U := hKW.trans inter_subset_left
  have hFM : MapsTo F K W := fun _ hp => (hKW hp).2.1
  have hGM : MapsTo G K W := fun _ hp => (hKW hp).2.2
  have hcont {f : ParameterSpace n → S} (hf : ParameterSphereHolomorphicOn U f) :
      ContinuousOn f K :=
    fun p hp => (parameterSphereContinuousAt hf (hKU hp)).continuousWithinAt
  have hc : ContinuousOn (sphereCoordinate d) W :=
    fun p hp => (coordinate_continuousAt d p hp).continuousWithinAt
  obtain ⟨⟨_, _, _, hAM⟩, hAc⟩ :=
    D12Complex.SphericalLimits.uniform_chart_convergence hK (hcont hF) hW hFM hc (hAF K hKU hK)
  obtain ⟨⟨_, _, _, hBM⟩, hBc⟩ :=
    D12Complex.SphericalLimits.uniform_chart_convergence hK (hcont hG) hW hGM hc (hBG K hKU hK)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAM.and (hBM.and hne))
  filter_upwards [ball_mem_nhds t (half_pos hr)] with q hq
  let L := complexLine t (q - t)
  let D := ball (0 : ℂ) 2
  have hdom : D12Complex.IsDomain D :=
    ⟨⟨0, mem_ball_self (by norm_num)⟩, isOpen_ball, isPreconnected_ball⟩
  have hL : MapsTo L D (ball t r) := by
    intro z hz
    have hq' : ‖q - t‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using hq
    have hz' : ‖z‖ < 2 := by simpa only [D, mem_ball, dist_zero_right] using hz
    simp only [mem_ball, L, complexLine, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc
      ‖z‖ * ‖q - t‖ ≤ 2 * ‖q - t‖ := mul_le_mul_of_nonneg_right hz'.le (norm_nonneg _)
      _ < r := by linarith
  have hLK : MapsTo L D K := hL.mono_right ball_subset_closedBall
  have hhol {f : ParameterSpace n → S} (hf : ParameterSphereHolomorphicOn U f)
      (hm : MapsTo f K W) : D12Complex.HolomorphicOn D (sphereCoordinate d ∘ f ∘ L) := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    have hdiff := parameterSphereChart hf (V := ball t r) isOpen_ball
      (ball_subset_closedBall.trans hKU) (hm.mono_left ball_subset_closedBall)
    exact ((hdiff (L z) (hL hz)).differentiableAt (isOpen_ball.mem_nhds (hL hz))).comp z
      (differentiable_complexLine _ _ z)
  let ψ (j : ℕ) (z : ℂ) := sphereCoordinate d (A (j + N) (L z)) -
    sphereCoordinate d (B (j + N) (L z))
  let φ (z : ℂ) := sphereCoordinate d (F (L z)) - sphereCoordinate d (G (L z))
  have hψ : ∀ j, D12Complex.HolomorphicOn D (ψ j) := by
    intro j
    obtain ⟨h₁, h₂, _⟩ := hN (j + N) (by omega)
    exact ⟨isOpen_ball, fun z hz =>
      ((hhol (hA _) (fun p hp => (h₁ p hp).1)).2 z hz).sub
        ((hhol (hB _) (fun p hp => (h₂ p hp).1)).2 z hz)⟩
  have hφ : D12Complex.HolomorphicOn D φ :=
    ⟨isOpen_ball, fun z hz => ((hhol hF hFM).2 z hz).sub ((hhol hG hGM).2 z hz)⟩
  have hfree (j : ℕ) (z : ℂ) (hz : z ∈ D) : ψ j z ≠ 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hN (j + N) (by omega)
    intro hz'
    exact h₃ (L z) (hKU (hLK hz)) ((sphereCoordinate d).injOn
      (h₁ (L z) (hLK hz)).1 (h₂ (L z) (hLK hz)).1 (sub_eq_zero.mp hz'))
  have hlim : TendstoUniformlyOn ψ φ atTop D := by
    have htN : Tendsto (fun j : ℕ => j + N) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
    have ha := ((hAc.comp L).mono hLK)
    have hb := ((hBc.comp L).mono hLK)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [htN.eventually (Metric.tendstoUniformlyOn_iff.mp ha (ε / 2) (half_pos hε)),
      htN.eventually (Metric.tendstoUniformlyOn_iff.mp hb (ε / 2) (half_pos hε))] with j hj hj' z hz
    have h₁ := hj z hz
    have h₂ := hj' z hz
    simp only [Function.comp_apply, dist_eq_norm] at h₁ h₂
    dsimp [φ, ψ]
    rw [dist_eq_norm, show ∀ a b c d : ℂ, a - b - (c - d) = (a - c) - (b - d) by
      intros; abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have h0 : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have h1 : (1 : ℂ) ∈ D := by simp [D, mem_ball, dist_zero_right]
  have hφ0 : φ 0 = 0 := by simp [φ, L, complexLine, heq]
  have hφ1 := (D12Complex.Hurwitz.zero_free D ψ φ hdom hψ hφ
    (fun _ hsub _ => hlim.mono hsub) hfree).resolve_left (fun hn => hn 0 h0 hφ0) h1
  have hL1 : L 1 = q := by simp [L, complexLine, add_sub_cancel]
  apply (sphereCoordinate d).injOn (hFM (show q ∈ K from hL1 ▸ hLK h1))
    (hGM (show q ∈ K from hL1 ▸ hLK h1))
  exact sub_eq_zero.mp (by simpa only [φ, hL1] using hφ1)

private theorem labelClosure_eval_inj {n : ℕ} {center : ParameterSpace n}
    {R : ℝ} {E : Set S} {h : ParameterSpace n → E → S}
    (hi : ∀ t ∈ ball center R, Injective (h t))
    (hh : ∀ x, ParameterSphereHolomorphicOn (ball center R) (fun t => h t x))
    (t : ball center R) :
    InjOn (fun g : C(ball center R, S) => g t) (labelClosure (ball center R) h) := by
  intro f hf g hg hcontact
  by_contra hfg
  have hne : ∃ s : ball center R, f s ≠ g s := by
    by_contra! he
    exact hfg (ContinuousMap.ext he)
  obtain ⟨s, hs⟩ := hne
  obtain ⟨x, F, hF, hFf, hFx⟩ := approximateLabel isOpen_ball hh hf
  obtain ⟨y, G, hG, hGg, hGy⟩ := approximateLabel isOpen_ball hh hg
  have hpt {Z : ParameterSpace n → S} {w : ℕ → E}
      (hl : ∀ K ⊆ ball center R, IsCompact K →
        TendstoUniformlyOn (fun j t => h t (w j)) Z atTop K) :
      Tendsto (fun j => h s (w j)) atTop (𝓝 (Z s)) :=
    (hl {s.val} (singleton_subset_iff.mpr s.2) isCompact_singleton).tendsto_at (mem_singleton _)
  have hse : ∀ᶠ j in atTop, h s (x j) ≠ h s (y j) := by
    have hoc : IsOpen {p : S × S | p.1 ≠ p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.isOpen_compl
    exact ((hpt hFx).prodMk_nhds (hpt hGy)).eventually (hoc.mem_nhds (by
      simpa only [mem_ofPred_eq, hFf s, hGg s] using hs))
  have hfree : ∀ᶠ j in atTop, ∀ p ∈ ball center R, h p (x j) ≠ h p (y j) :=
    hse.mono fun j hj p hp he => hj (congrArg (h s) (hi p hp he))
  have heq : F t = G t := (hFf t).trans (hcontact.trans (hGg t).symm)
  have hl := locally_eq_of_contact hF hG (fun j => hh (x j)) (fun j => hh (y j))
    hFx hGy hfree t.2 heq
  have hall := parameterSphereIdentity isPreconnected_ball t.2 hF hG hl
  exact hs ((hFf s).symm.trans ((hall s.2).trans (hGg s)))

end Limits

theorem labelClosure_properties : labelClosure_properties_type := by
  intro n center base R E h hthree hm
  let U := ball center R
  change IsCompact (labelClosure U h) ∧ _ ∧ _
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hthree
  let f (x : E) : C(U, S) :=
    ⟨fun t => h t x, continuousOn_iff_continuous_domRestrict.mp
      (fun t ht => (parameterSphereContinuousAt (hm.2.2.2 x) ht).continuousWithinAt)⟩
  have hfamily : restrictedFamily U (range fun x : E => fun t => h t x) = range f := by
    ext g
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, ContinuousMap.ext (fun t => (hx t).symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_range_self x, fun _ => rfl⟩
  have hU : IsOpen U := isOpen_ball
  let := hU.locallyCompactSpace
  refine ⟨?_, ?_, labelClosure_eval_inj hm.2.1 hm.2.2.2⟩
  · unfold labelClosure
    rw [hfamily]
    exact compactClosure_of_equicontinuous
      (labelEquicontinuous isOpen_ball hm.2.1 hm.2.2.2 hab hac hbc)
  · intro g hg
    obtain ⟨_, G, hG, hGg, _⟩ := approximateLabel isOpen_ball hm.2.2.2 hg
    exact ⟨G, hG, hGg⟩

end YeChenII
