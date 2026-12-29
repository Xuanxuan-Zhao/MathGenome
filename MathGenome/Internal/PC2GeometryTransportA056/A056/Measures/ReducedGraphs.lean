import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ReducedGraphs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_BLOWUP
open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace CompactlySupported ENNReal NNReal
namespace A056
variable {n d : ℕ}
open scoped InnerProductSpace
namespace ReducedGraphs
private lemma chart (hn : 2 ≤ n) {e : E n} (he : ‖e‖ = 1)
    (S : Set (E n)) (h : ∀ x ∈ S, ∀ y ∈ S, |⟪x-y,e⟫| ≤ dist x y / 2) :
    ∃ (u : E (n-1) →ₗᵢ[ℝ] E n) (g : E (n-1) → ℝ),
      ((∀ z, ⟪u z,e⟫ = 0) ∧ LipschitzWith 1 g) ∧
      S ⊆ Set.range (fun z => u z + g z • e) := by
  let V := (ℝ ∙ e)ᗮ
  have : Fact (Module.finrank ℝ (E n) = n-1+1) := ⟨by simp [E]; omega⟩
  have hd : Module.finrank ℝ V = n-1 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by rw [he]; norm_num))
  let L : V ≃ₗᵢ[ℝ] E (n-1) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  let u := V.subtypeₗᵢ.comp L.symm.toLinearIsometry
  let t := fun x : E n => ⟪x,e⟫
  let p : E n → V := fun x => ⟨x - t x • e, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp [t]⟩
  let q := fun x => L (p x)
  have eq (x) : u (q x) + t x • e = x := by
    change (L.symm (L (p x))).val + _ = _
    rw [L.symm_apply_apply]
    exact sub_add_cancel _ _
  have est (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      dist x y ≤ dist (q x) (q y) + dist (t x) (t y) := by
    have a := dist_add_add_le (u (q x)) (t x • e) (u (q y)) (t y • e)
    rw [eq, eq, u.isometry.dist_eq, dist_eq_norm_sub (t x • e), ← sub_smul,
      norm_smul, he, mul_one, ← dist_eq_norm_sub] at a
    exact a
  have ht (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist (t x) (t y) ≤ dist x y / 2 := by
    simpa [Real.dist_eq, t, inner_sub_left] using
      (show |⟪x,e⟫ - ⟪y,e⟫| ≤ dist x y / 2 by rw [← inner_sub_left]; exact h x hx y hy)
  have hi : InjOn q S := by
    intro x hx y hy hxy
    have a := est x hx y hy
    rw [hxy, dist_self] at a
    exact dist_le_zero.mp (by linarith [ht x hx y hy])
  let f := t ∘ Function.invFunOn q S
  have hf (x) (hx : x ∈ S) : f (q x) = t x :=
    congrArg t (hi.leftInvOn_invFunOn hx)
  have lip : LipschitzOnWith 1 f (q '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hf x hx,hf y hy,NNReal.coe_one,one_mul]
    linarith [est x hx y hy, ht x hx y hy]
  obtain ⟨g,hg,ha,-⟩ := LipschitzExtension.extendScalar lip
  refine ⟨u,g,⟨fun z => Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (L.symm z).property,hg⟩,fun x hx => ⟨q x,?_⟩⟩
  dsimp only
  rw [ha (mem_image_of_mem q hx),hf x hx,eq]

-- Use the same threshold on both sides, with strict inequalities from the limits.
private noncomputable def c (d : ℕ) : ℝ≥0∞ :=
  1 / 2 * (ω d * ENNReal.ofReal (1/8) ^ d)

private lemma wpos (d : ℕ) : 0 < ω d := measure_ball_pos _ _ one_pos
private lemma wfin (d : ℕ) : ω d < ∞ := measure_ball_lt_top

private lemma rescale (a : ℝ) (ha : 0 < a) :
    Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds (x := a)).mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))
  · exact eventually_mem_nhdsWithin.mono fun _ hr => mul_pos ha hr

variable {M : Measure (E n)} {x e v : E n}

private lemma lower (h : hasDensity d M x 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, c d * ENNReal.ofReal r ^ d < M (ball x (1/8*r)) := by
  have a := (show Tendsto (densityRatio d M x) _ _ from h).comp
    (rescale (1/8) (by norm_num))
  filter_upwards [a.eventually (lt_mem_nhds (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))]
    with r hr
  change (1:ℝ≥0∞)/2 < M (ball x (1/8*r)) / (ω d * ENNReal.ofReal (1/8*r)^d) at hr
  rw [ENNReal.lt_div_iff_mul_lt (Or.inr (by norm_num)) (Or.inr (by norm_num)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/8), mul_pow, ← mul_assoc,
    ← mul_assoc] at hr
  simpa only [c,mul_assoc] using hr

private def slab (e : E n) := closedBall (0 : E n) 2 ∩ {z | 1/4 ≤ |⟪z,e⟫|}

-- Localize the integrability argument to avoid any global finiteness assumption.
private lemma finite (h : hasDensity d M x 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, blowUp d M x r (ball 0 3) < ∞ := by
  have a := (show Tendsto (densityRatio d M x) _ _ from h).comp
    (rescale 3 (by norm_num))
  filter_upwards [a.eventually (gt_mem_nhds ENNReal.one_lt_top),
    self_mem_nhdsWithin] with r hr hp
  change 0 < r at hp
  change M (ball x (3*r)) / (ω d * ENNReal.ofReal (3*r)^d) < ∞ at hr
  have hn : ω d * ENNReal.ofReal (3*r)^d ≠ 0 := mul_ne_zero (wpos d).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have ht : ω d * ENNReal.ofReal (3*r)^d < ∞ := ENNReal.mul_lt_top (wfin d) (by finiteness)
  rw [ENNReal.div_lt_iff (Or.inl hn) (Or.inl ht.ne)] at hr
  have hf := hr.trans_le le_top
  unfold blowUp
  rw [Measure.smul_apply,smul_eq_mul, Measure.map_apply
    (show Measurable (η x r) by unfold η; fun_prop) measurableSet_ball]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hp).ne')))
    ((measure_mono ?_).trans_lt hf)
  intro z hz
  simp only [mem_preimage,mem_ball,dist_zero_right,η,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp] at hz
  rw [mem_ball,dist_eq_norm_sub,mul_comm]
  exact hz

-- Separate the compact slab from the limiting plane and the exterior of the test ball.
private lemma upper (h : hasDensity d M x 1) (hv : dist v e < 1/32)
    (lim : A056.VaguelyConverges (𝓝[>] 0) (blowUp d M x)
      ((H d).restrict {z | ⟪z,v⟫ = 0})) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, M (η x r ⁻¹' slab e) < c d * ENNReal.ofReal r ^ d := by
  let P := {z : E n | ⟪z,v⟫ = 0}
  have hp : IsClosed P := isClosed_eq (by fun_prop) continuous_const
  have hk : IsCompact (slab e) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hb : slab e ⊆ ball 0 3 :=
    fun z hz => lt_of_le_of_lt (mem_closedBall.mp hz.1) (by norm_num : (2:ℝ) < 3)
  have hd : Disjoint (slab e) (P ∪ (ball 0 3)ᶜ) := by
    apply disjoint_left.mpr
    rintro z hz (ha|ha)
    · change ⟪z,v⟫ = 0 at ha
      have h1 : ‖z‖ ≤ 2 := by simpa using mem_closedBall.mp hz.1
      have h2 : ‖e-v‖ < 1/32 := by rw [← dist_eq_norm_sub,dist_comm]; exact hv
      have b := (abs_real_inner_le_norm z (e-v)).trans
        (mul_le_mul h1 h2.le (norm_nonneg _) (by norm_num))
      rw [inner_sub_right,ha,sub_zero] at b
      linarith [show 1/4 ≤ |⟪z,e⟫| from hz.2]
    · exact ha (hb hz)
  obtain ⟨f, h1, h0, hc, hf⟩ := exists_continuous_one_zero_of_isCompact hk
    (hp.union isOpen_ball.isClosed_compl) hd
  have ht := lim ⟨f,hc⟩
  change Tendsto (fun r => ∫ z, f z ∂blowUp d M x r) _
    (𝓝 (∫ z, f z ∂(H d).restrict P)) at ht
  have hz : (∫ z, f z ∂(H d).restrict P) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem hp.measurableSet).mono fun z hZ =>
      h0 (Or.inl hZ))
  rw [hz] at ht
  have cp : 0 < (c d).toReal := by
    apply ENNReal.toReal_pos
    · have := wpos d
      unfold c
      exact mul_ne_zero (by norm_num) (mul_ne_zero (wpos d).ne' (pow_ne_zero _ (by norm_num)))
    · have := wfin d
      unfold c
      finiteness
  filter_upwards [ht.eventually_lt_const cp, finite h, self_mem_nhdsWithin] with r hr hfin hr0
  change 0 < r at hr0
  let N := blowUp d M x r
  have hK : N (slab e) < ∞ := (measure_mono hb).trans_lt hfin
  have hi : Integrable f N := by
    apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support f ⊆ ball 0 3 from fun z hz =>
        by_contra fun hZ => hz (h0 (Or.inr hZ)))).mp
    apply IntegrableOn.of_bound hfin f.continuous.aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hf z).1]; exact (hf z).2
  have b : N (slab e) < c d := by
    have hm : (slab e).indicator (fun _ => (1:ℝ)) ≤ f :=
      indicator_le' (fun z hz => le_of_eq (h1 hz).symm) (fun z _ => (hf z).1)
    have a := integral_mono ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hK.ne)) hi hm
    rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at a
    exact (ENNReal.toReal_lt_toReal hK.ne (ENNReal.toReal_pos_iff.mp cp).2.ne).mp (a.trans_lt hr)
  unfold N blowUp at b
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply
    (show Measurable (η x r) by unfold η; fun_prop) hk.measurableSet,
    mul_comm,← div_eq_mul_inv,ENNReal.div_lt_iff
      (Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne')) (Or.inl (by finiteness))] at b
  exact b
private lemma cone {y : E n} {r : ℝ} (hr : 0 < r) (hxy : dist x y = r)
    (he : ‖e‖ = 1) (hh : r/2 ≤ |⟪x-y,e⟫|) :
    ball x (1/8*r) ⊆ η y r ⁻¹' slab e := by
  intro z hz
  change dist z x < _ at hz
  have a := dist_triangle z x y
  have b := abs_real_inner_le_norm (z-x) e
  rw [he,mul_one,← dist_eq_norm_sub] at b
  have t := abs_sub_le ⟪z-y,e⟫ 0 ⟪z-x,e⟫
  rw [sub_zero,zero_sub,abs_neg,← inner_sub_left,sub_sub_sub_cancel_left] at t
  change r⁻¹ • (z-y) ∈ slab e
  constructor
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← dist_eq_norm_sub,inv_mul_le_iff₀ hr]
    linarith
  · change 1/4 ≤ |⟪r⁻¹ • (z-y),e⟫|
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hr),
      inv_mul_eq_div,le_div_iff₀ hr]
    linarith

private def Good (d : ℕ) (M : Measure (E n)) (e x : E n) (r : ℝ) :=
  M (η x r ⁻¹' slab e) < c d * ENNReal.ofReal r ^ d ∧
  c d * ENNReal.ofReal r ^ d < M (ball x (1/8*r))

private lemma piece {R : ℝ} {a : E n} (he : ‖e‖ = 1) (S : Set (E n))
    (hs : ∀ x ∈ S, dist x a < R / 2 ∧ ∀ r ∈ Ioo 0 R, Good d M e x r) :
    ∀ x ∈ S, ∀ y ∈ S, |⟪x-y,e⟫| ≤ dist x y / 2 := by
  intro x hx y hy
  by_cases eq : x = y
  · simp [eq]
  have hr := dist_pos.mpr eq
  have hR : dist x y < R := by
    linarith [dist_triangle_right x y a,(hs x hx).1,(hs y hy).1]
  have h1 := ((hs x hx).2 _ ⟨hr,hR⟩).2
  have h2 := ((hs y hy).2 _ ⟨hr,hR⟩).1
  apply le_of_not_gt
  intro h
  exact (h2.trans h1).not_ge (measure_mono (cone hr rfl he h.le))

private lemma rect {S : Set (E n)} (e : ℕ → E n)
    (u : ℕ → E d →ₗᵢ[ℝ] E n) (g : ℕ → E d → ℝ)
    (he : ∀ i, ‖e i‖ = 1) (hg : ∀ i, LipschitzWith 1 (g i))
    (hc : S ⊆ ⋃ i, Set.range (fun z => u i z + g i z • e i)) :
    CountablyRectifiable d S := by
  refine ⟨fun _ => univ,fun i z => u i z + g i z • e i,fun i => ?_,?_⟩
  · exact ⟨1+1, ((u i).lipschitzWith.add
      ((LinearIsometry.toSpanSingleton ℝ (E n) (he i)).lipschitzWith.comp (hg i)
        |>.weaken (by simp : (1:ℝ≥0)*1 ≤ 1))).lipschitzOnWith⟩
  · simp only [image_univ,sdiff_eq_empty.mpr hc,measure_empty]

open TopologicalSpace

-- Index the pieces by a dense normal, a dense spatial center and a scale.
private lemma cover (hn : 2 ≤ n) (S : Set (E n))
    (h : ∀ x ∈ S, ∃ v : E n, ‖v‖ = 1 ∧
      ∀ e : E n, dist v e < 1/32 → ∀ᶠ r in 𝓝[>] 0, Good d M e x r) :
    ∃ (e : ℕ → E n) (u : ℕ → E (n-1) →ₗᵢ[ℝ] E n) (g : ℕ → E (n-1) → ℝ),
      (∀ i, ‖e i‖ = 1 ∧ (∀ z, ⟪u i z, e i⟫ = 0) ∧ LipschitzWith 1 (g i)) ∧
      S ⊆ ⋃ i, Set.range (fun z => u i z + g i z • e i) := by
  have : NeZero n := ⟨by omega⟩
  let T := sphere (0 : E n) 1
  have : Nonempty T := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨j,hj⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let e := fun i => (denseSeq T (j i).1).val
  let a := fun i => denseSeq (E n) (j i).2.1
  let b := fun k : ℕ => 1 / ((k : ℝ) + 1)
  let R := fun i => b (j i).2.2
  let A := fun i => {x | dist x (a i) < R i / 2 ∧ ∀ r ∈ Ioo 0 (R i), Good d M (e i) x r}
  have he (i) : ‖e i‖ = 1 := by
    simpa only [T,e,mem_sphere,dist_zero_right] using (denseSeq T (j i).1).property
  choose u g hu using fun i => chart hn (he i) (A i)
    (piece (d := d) (M := M) (R := R i) (a := a i) (he i) (A i) (fun _ hx => hx))
  refine ⟨e,u,g,fun i => ⟨he i,(hu i).1⟩,fun x hx => ?_⟩
  obtain ⟨v,hv,hgood⟩ := h x hx
  obtain ⟨l,hl⟩ := (denseRange_denseSeq T).exists_dist_lt
    ⟨v,by simpa [T] using hv⟩ (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hgood (denseSeq T l) hl)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
  obtain ⟨m,hm⟩ := (denseRange_denseSeq (E n)).exists_dist_lt x
    (show 0 < b k / 2 by unfold b; positivity)
  obtain ⟨i,hi⟩ := hj (l,m,k)
  apply mem_iUnion.mpr
  refine ⟨i,(hu i).2 ?_⟩
  simp only [A,mem_ofPred_eq,a,e,R,hi]
  exact ⟨hm,fun r hr => hD ⟨hr.1,hr.2.trans hk⟩⟩

end ReducedGraphs

theorem reducedGraphs_conditional : perimeterBlowupSpec → reducedGraphsSpec := by
  intro blow n hn Ω s ho hs μ ν hp
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e,u,g,hg,hc⟩ := ReducedGraphs.cover (M := μ.map Subtype.val) (d := n-1)
    hn (reducedBoundary μ ν) (by
      intro x hx
      have h := blow ho hs hp x hx
      refine ⟨reducedNormal μ ν x,?_,fun e he =>
        (ReducedGraphs.upper h.2.2.2.1 he h.2.1).and (ReducedGraphs.lower h.2.2.2.1)⟩
      obtain ⟨v,hv,hv1⟩ := hx.2
      simpa only [reducedNormal,ite_eq_left hx,hv.limUnder_eq] using hv1)
  exact ⟨ReducedGraphs.rect e u g (fun i => (hg i).1) (fun i => (hg i).2.2) hc,
    e,u,g,hg,hc⟩

end A056

theorem _root_.«A056».«reducedGraphs» : _root_.«A056».«reducedGraphsSpec» :=
  @_root_.«A056».«reducedGraphs_conditional» (@_root_.«A056».«perimeterBlowup»)
