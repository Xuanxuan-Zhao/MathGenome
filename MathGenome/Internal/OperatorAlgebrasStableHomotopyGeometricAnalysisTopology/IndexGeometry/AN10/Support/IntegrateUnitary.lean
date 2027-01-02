import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IntegrateUnitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.Convolution
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.IntegrateUnitary
open MeasureTheory Haar HaarIntegration Filter
open scoped Topology InnerProductSpace
open private kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Convolution
universe u v
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryRep G H) (hc : StronglyContinuous U)

include hμ hc in
private lemma compactInt (f : Cc G) (x : H) :
    Integrable (fun t => f t • U t x) μ :=
  (vectorIntegral.{u,v,0} μ hμ _ (f.continuous.smul (hc x))
    (f.hasCompactSupport.smul_right (f' := fun t => U t x))).1

include hμ hc in
private lemma orbitInt (f : ScalarLp μ 1) (x : H) :
    Integrable (fun t => f t • U t x) μ := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (scalarDense μ hμ 1 (by simp) f)
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hi := memLp_one_iff_integrable.mp (Lp.memLp f)
  refine (hi.norm.mul_const ‖x‖).mono' ?_ (Eventually.of_forall fun t => by
    simp only [norm_smul, LinearIsometryEquiv.norm_map, le_refl])
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k t => g (n k) t • U t x)
  · intro k
    obtain ⟨b,hb⟩ := hg (n k)
    exact (compactInt μ hμ U hc b x).aestronglyMeasurable.congr
      (by filter_upwards [hb] with t e; rw [e])
  · filter_upwards [hn] with t h
    exact h.smul tendsto_const_nhds

include hμ hc in
private lemma construct :
    ∃ R : ScalarLp μ 1 →L[ℂ] H →L[ℂ] H,
    (∀ (f : ScalarLp μ 1) x, R f x = ∫ t, f t • U t x ∂μ) ∧
    ∀ f, ‖R f‖ ≤ ‖f‖ := by
  have hi := orbitInt μ hμ U hc
  let B : ScalarLp μ 1 →ₗ[ℂ] H →ₗ[ℂ] H := {
    toFun := fun f => {
      toFun := fun x => ∫ t, f t • U t x ∂μ
      map_add' := fun x y => by
        simp only [map_add, smul_add, integral_add (hi f x) (hi f y)]
      map_smul' := fun r x => by
        simp only [map_smul, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun t => smul_comm _ _ _)
    }
    map_add' := fun f g => by
      ext x
      change (∫ t, (f+g) t • U t x ∂μ) = (∫ t, f t • U t x ∂μ) + ∫ t, g t • U t x ∂μ
      rw [← integral_add (hi f x) (hi g x)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with t e
      rw [e, Pi.add_apply, add_smul]
    map_smul' := fun r f => by
      ext x
      change (∫ t, (r • f) t • U t x ∂μ) = r • ∫ t, f t • U t x ∂μ
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul r f] with t e
      rw [e, Pi.smul_apply, smul_assoc]
  }
  have hb (f : ScalarLp μ 1) (x : H) : ‖B f x‖ ≤ ‖f‖ * ‖x‖ := by
    change ‖∫ t, f t • U t x ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const,
      L1.norm_eq_integral_norm]
  exact ⟨B.mkContinuous₂ 1 (by simpa only [one_mul] using hb), fun _ _ => rfl,
    fun f => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (hb f)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma action (s t : G) (x : H) : U (s*t) x = U s (U t x) := by
  rw [map_mul]; rfl

include hμ hc in
private lemma product (f g b : Cc G)
    (he : ∀ s, b s = ∫ t, f t * g (t⁻¹*s) ∂μ) (x : H) :
    (∫ s, b s • U s x ∂μ) =
      ∫ t, f t • U t (∫ y, g y • U y x ∂μ) ∂μ := by
  let F := fun p : G × G => (f p.2 * g (p.2⁻¹*p.1)) • U p.1 x
  have hF : Continuous F :=
    ((f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).smul
        ((hc x).comp continuous_fst)
  have hs := kernel f g F (fun s t h => by simp [F,h])
  have h := (fubini μ hμ μ hμ F hF hs).2.2.2.2
  simp only [he, ← integral_smul_const]
  refine h.trans (integral_congr_ae ?_)
  filter_upwards with t
  rw [← (changes μ hμ (fun s => F (s,t))).1 t]
  have e := (U t).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (compactInt μ hμ U hc g x)
  change (∫ y, U t (g y • U y x) ∂μ) = U t _ at e
  rw [← e, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp [F,map_smul,mul_smul]

include hμ hc in
private lemma starLaw (f b : Cc G)
    (he : ∀ s, b s = (delta μ s)⁻¹ • star (f s⁻¹)) (x y : H) :
    ⟪y, ∫ t, b t • U t x ∂μ⟫_ℂ = ⟪∫ t, f t • U t y ∂μ, x⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) (∫ t, f t • U t y ∂μ) x]
  have hi (g : Cc G) (z w : H) :
      ⟪w, ∫ t, g t • U t z ∂μ⟫_ℂ = ∫ t, ⟪w, g t • U t z⟫_ℂ ∂μ :=
    ((innerSL ℂ w).integral_comp_comm (compactInt μ hμ U hc g z)).symm
  rw [hi,hi, ← integral_conj]
  have e := (changes μ hμ (fun s => starRingEnd ℂ ⟪x, f s⁻¹ • U s⁻¹ y⟫_ℂ)).2.2
  simp only [inv_inv] at e
  rw [e]
  apply integral_congr_ae
  filter_upwards with s
  have h : ⟪U s⁻¹ y, x⟫_ℂ = ⟪y, U s x⟫_ℂ := by
    rw [← (U s).inner_map_map, ← action, mul_inv_cancel, map_one]
    rfl
  rw [he, inner_smul_right, smul_mul_assoc,
    inner_conj_symm, inner_smul_left, h]
  rfl

include hμ hc in
private lemma approx
    (w : OrderDual {V : Set G // V ∈ 𝓝 (1 : G)} → Cc G)
    (hw : ∀ V, tsupport (w V) ⊆ (OrderDual.ofDual V).val ∧
      (∀ t, ∃ r : ℝ, 0 ≤ r ∧ w V t = (r : ℂ)) ∧
      (∫ t, w V t ∂μ) = 1) (x : H) :
    Tendsto (fun V => ∫ t, w V t • U t x ∂μ) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 2 := half_pos hε
  have h : {t | dist (U t x) x < ε / 2} ∈ 𝓝 (1 : G) :=
    (hc x).continuousAt.preimage_mem_nhds (by
      rw [map_one]
      exact Metric.ball_mem_nhds x hp)
  filter_upwards [eventually_ge_atTop (OrderDual.toDual
    (⟨_,h⟩ : {V : Set G // V ∈ 𝓝 (1 : G)}))] with V hv
  have hs : (OrderDual.ofDual V).val ⊆ {t | dist (U t x) x < ε / 2} := hv
  have hi := (vectorIntegral.{u,0,0} μ hμ (w V) (w V).continuous (w V).hasCompactSupport).1
  have hn : (∫ t, ‖w V t‖ ∂μ) = 1 := by
    refine (integral_congr_ae (g := fun t => RCLike.re (w V t)) ?_).trans ?_
    · filter_upwards with t
      obtain ⟨r,hr,e⟩ := (hw V).2.1 t
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      rfl
    · rw [integral_re hi,(hw V).2.2,RCLike.one_re]
  have he : (∫ t, w V t • x ∂μ) = x := by
    rw [integral_smul_const, (hw V).2.2, one_smul]
  have ha := compactInt μ hμ U hc (w V) x
  have hb := hi.smul_const x
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub ha hb]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (ha.sub hb).norm (hi.norm.mul_const (ε/2)) ?_).trans_eq ?_)
  · intro t
    simp only [Pi.sub_apply]
    rw [← smul_sub, norm_smul]
    by_cases ht : w V t = 0
    · simp [ht]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact le_of_lt (hs ((hw V).1 (subset_tsupport _ ht)))
  · rw [integral_mul_const, hn, one_mul]

include hμ hc in
private lemma translate (t : G) (f : ScalarLp μ 1) (x : H) :
    U t (∫ s, f s • U s x ∂μ) =
      ∫ s, leftTranslation μ hμ 1 t f s • U s x ∂μ := by
  have e := (U t).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (orbitInt μ hμ U hc f x)
  refine e.symm.trans ?_
  have ha : (∫ s, leftTranslation μ hμ 1 t f s • U s x ∂μ) =
      ∫ s, f (t⁻¹*s) • U s x ∂μ := by
    apply integral_congr_ae
    filter_upwards [leftTranslation_ae μ hμ 1 t f] with s hs
    rw [hs]
  rw [ha, ← (changes μ hμ (fun s => f (t⁻¹*s) • U s x)).1 t]
  apply integral_congr_ae
  filter_upwards with s
  change U t (f s • U s x) = _
  rw [map_smul, inv_mul_cancel_left, action]

set_option maxHeartbeats 800000 in
theorem integrate : Spec.integrate.{u,v} := by
  intro G _ _ _ _ _ μ hμ i c a m j hd rep cv ad mi ji H _ _ _ U hc
  obtain ⟨R,hr,bound⟩ := construct μ hμ U hc
  have hcc (f : Cc G) (x : H) : R (i f) x = ∫ t, f t • U t x ∂μ := by
    rw [hr]
    apply integral_congr_ae
    filter_upwards [rep f] with t ht
    rw [ht]
  have lim (w : OrderDual {V : Set G // V ∈ 𝓝 (1 : G)} → Cc G)
      (hw : ∀ V, tsupport (w V) ⊆ (OrderDual.ofDual V).val ∧
        (∀ t, ∃ r : ℝ, 0 ≤ r ∧ w V t = (r : ℂ)) ∧
        (∫ t, w V t ∂μ) = 1) (x : H) :
      Tendsto (fun V => R (i (w V)) x) atTop (𝓝 x) := by
    simp only [hcc]
    exact approx μ hμ U hc w hw x
  refine ⟨R, fun f x => ⟨orbitInt μ hμ U hc f x, hr f x⟩, hcc, ?_, ?_, ?_, bound, lim, ?_⟩
  · intro t f x
    rw [hr,hr]
    exact translate μ hμ U hc t f x
  · intro f
    induction f using hd.induction with
    | mem f hf =>
      obtain ⟨g,rfl⟩ := hf
      rw [ji]
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right, hcc, hcc]
      exact starLaw μ hμ U hc g _ (ad g) x y
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro f g
    induction f using hd.induction with
    | mem f hf =>
      obtain ⟨b,rfl⟩ := hf
      induction g using hd.induction with
      | mem g hg =>
        obtain ⟨d,rfl⟩ := hg
        rw [mi]
        apply ContinuousLinearMap.ext
        intro x
        rw [ContinuousLinearMap.comp_apply, hcc, hcc d, hcc]
        exact product μ hμ U hc b d _ (cv b d) x
      | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    obtain ⟨w,hw⟩ := Translations.cutoffs μ hμ
    letI : (atTop : Filter (OrderDual {V : Set G // V ∈ 𝓝 (1 : G)})).NeBot := by
      refine atTop_neBot_iff.mpr ⟨⟨OrderDual.toDual ⟨Set.univ, univ_mem⟩⟩, ⟨?_⟩⟩
      intro V W
      exact ⟨OrderDual.toDual ⟨_, inter_mem (OrderDual.ofDual V).property
        (OrderDual.ofDual W).property⟩, Set.inter_subset_left, Set.inter_subset_right⟩
    apply mem_closure_of_tendsto (lim w hw x)
    exact Eventually.of_forall fun V => Submodule.subset_span ⟨(i (w V), x), rfl⟩

end IndexGeometry.AN10.IntegrateUnitary
