import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LocalBVCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVTranslation
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.KolmogorovRiesz
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set Filter Topology ExpandedFA.Sobolev
open scoped ENNReal ContDiff
namespace A056.BV
variable {n : ℕ} {Ω K : Set (E n)}

private abbrev VolL1 (n : ℕ) := Lp ℝ 1 (euclideanVolume n)

private lemma norm_rep {μ : Measure (E n)} {f : Lp ℝ 1 μ} {g : E n → ℝ}
    (h : f =ᵐ[μ] g) : ‖f‖ = ∫ x, ‖g x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (h.mono fun _ e => congrArg norm e)

set_option maxHeartbeats 800000 in
private lemma globalCompact (f : ℕ → VolL1 n) (g : ℕ → E n → ℝ)
    (rep : ∀ j, f j =ᵐ[volume] g j) (ig : ∀ j, Integrable (g j))
    (hk : IsCompact K) (supp : ∀ j x, x ∉ K → g j x = 0)
    (C D : ℝ) (b : ∀ j, ‖f j‖ ≤ C)
    (var : ∀ j, bvVariation (g j) univ ≤ ENNReal.ofReal D) :
    IsCompact (closure (range f)) := by
  let P : (Fin n → ℝ) → E n := WithLp.toLp 2
  have mp : MeasurePreserving P volume volume := PiLp.volume_preserving_toLp (Fin n)
  let T : VolL1 n →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure (Fin n → ℝ)) :=
    Lp.compMeasurePreservingₗᵢ ℝ P mp
  have rt (j) : T (f j) =ᵐ[volume] g j ∘ P :=
    (Lp.coeFn_compMeasurePreserving (f j) mp).trans (mp.quasiMeasurePreserving.ae_eq_comp (rep j))
  have bd : Bornology.IsBounded (range (T ∘ f)) :=
    isBounded_iff_forall_norm_le.mpr ⟨C,forall_mem_range.mpr fun j => by
      rw [Function.comp_apply,T.norm_map]; exact b j⟩
  suffices hc : IsCompact (closure (range (T ∘ f))) by
    have ht : TotallyBounded (range f) := by
      apply (totallyBounded_image_iff T.isometry.isUniformInducing).mp
      rw [← range_comp]
      exact hc.totallyBounded.subset subset_closure
    exact ht.closure.isCompact_of_isClosed isClosed_closure
  apply (kolmogorovRiesz n 1 ENNReal.one_ne_top _ bd).mpr
  constructor
  · intro ε he
    let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
    obtain ⟨R,hr,hb⟩ := (hk.image Q.continuous).isBounded.exists_pos_norm_le
    refine ⟨R,hr,forall_mem_range.mpr fun j => ?_⟩
    let S := (Metric.closedBall (0 : Fin n → ℝ) R)ᶜ
    have hz : lpRestrict 1 volume S (T (f j)) = 0 := by
      apply Lp.ext
      filter_upwards [lpRestrict_representative S (T (f j)), ae_restrict_of_ae (rt j),
        ae_restrict_mem (show MeasurableSet S from Metric.isClosed_closedBall.measurableSet.compl),
        Lp.coeFn_zero ℝ 1 (volume.restrict S)] with x hx hxs ho hzero
      rw [hx,hxs,hzero]
      apply supp
      intro hin
      have h : ‖x‖ ≤ R := hb _ (mem_image_of_mem Q hin)
      exact ho (by simpa using h)
    change ‖lpRestrict 1 volume S (T (f j))‖ < ε
    rwa [hz,norm_zero]
  intro ε he
  have hcont : Continuous P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  have ht : Tendsto (fun x => ‖-P x‖ * (ENNReal.ofReal D).toReal) (𝓝 0) (𝓝 0) := by
    simpa [P,Pi.mul_def] using (hcont.neg.norm.mul (continuous_const (y := (ENNReal.ofReal D).toReal))).tendsto (0 : Fin n → ℝ)
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨δ,hd,fun h hh => forall_mem_range.mpr fun j => ?_⟩
  let a := -P h
  have ma := measurePreserving_add_right (euclideanVolume n) a
  let F := Lp.compMeasurePreserving _ ma (f j)
  have rf : F =ᵐ[volume] fun x => g j (x + a) :=
    (Lp.coeFn_compMeasurePreserving _ ma).trans (ma.quasiMeasurePreserving.ae_eq_comp (rep j))
  have eq : ExpandedFA.Distributions.LpTranslationContinuitySpec.LpTranslationValue 1 h
      (T (f j)) = T F := by
    apply Lp.ext
    filter_upwards [ExpandedFA.Distributions.lpTranslation_representative 1 h (T (f j)),
      (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae_eq_comp (rt j),
      Lp.coeFn_compMeasurePreserving F mp, mp.quasiMeasurePreserving.ae_eq_comp rf]
      with x h1 h2 h3 h4
    exact h1.trans (h2.trans (by simpa [P,a,sub_eq_add_neg,Function.comp_def] using! (h3.trans h4).symm))
  simp only [Function.comp_apply,eq,← map_sub,T.norm_map]
  rw [norm_rep ((Lp.coeFn_sub F (f j)).trans (rf.sub (rep j)))]
  exact (translation (ig j) ((var j).trans_lt ENNReal.ofReal_lt_top) a).trans_lt
    ((mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top (var j))
      (norm_nonneg a)).trans_lt (hδ (by simpa using hh)))

private lemma localFamily (ho : IsOpen Ω) (v : ℕ → E n → ℝ)
    (hv : ∀ j, L1Loc Ω (v j))
    (hb : ∀ U : Set (E n), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∃ C : ℝ, ∀ j, (∫ x in U, ‖v j x‖ ∂euclideanVolume n) ≤ C ∧
        bvVariation (v j) U ≤ ENNReal.ofReal C)
    (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ f : ℕ → VolL1 n, IsCompact (closure (range f)) ∧
      ∀ j, f j =ᵐ[volume.restrict K] v j := by
  obtain ⟨U,ou,ku,su,cu⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨W,ow,kw,sw,cw⟩ := exists_open_between_and_isCompact_closure hk ou ku
  obtain ⟨η,he,be,se,oe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ow hk.isClosed kw
  have et : tsupport η = closure W := congrArg closure se
  have ke : HasCompactSupport η := show IsCompact (tsupport η) from et.symm ▸ cw
  have es : tsupport η ⊆ U := et.symm ▸ sw
  have bη (x) : ‖η x‖ ≤ 1 := by
    obtain ⟨h1,h2⟩ := be (mem_range_self x)
    rwa [Real.norm_of_nonneg h1]
  obtain ⟨B,bB⟩ := (ke.fderiv ℝ).exists_bound_of_continuous (he.continuous_fderiv (by simp))
  have bp := (norm_nonneg _).trans (bB 0)
  obtain ⟨C,hC⟩ := hb U ou cu su
  have loc (j) : L1Loc U (v j) := fun A ha h => hv j A ha (h.trans (subset_closure.trans su))
  have cut (j) := cutoff ou (loc j) he ke es
  let g := fun j => η * v j
  have ig (j) : Integrable (g j) := (cut j).1
  let f := fun j => (ig j).toL1 (g j)
  have rep (j) : f j =ᵐ[volume] g j := (ig j).coeFn_toL1
  refine ⟨f,?_,fun j => ?_⟩
  · apply globalCompact f g rep ig cu (fun j x hx => (cut j).2.1 x (mt (@subset_closure _ _ U x) hx))
      C ((ENNReal.ofReal C).toReal + B * C)
    · intro j
      rw [norm_rep (rep j), ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := U) (fun x hx => by rw [show g j x = 0 from (cut j).2.1 x hx,norm_zero])]
      apply le_trans _ (hC j).1
      refine integral_mono (ig j).norm.integrableOn ((hv j _ cu su).mono_set subset_closure).norm ?_
      intro x
      simp only [g,Pi.mul_apply,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bη x)
    · intro j
      refine ((cut j).2.2.2 ((hC j).2.trans_lt ENNReal.ofReal_lt_top) 1 B
        one_pos bp bη bB).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [one_mul]
      exact add_le_add (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC j).2)
        (mul_le_mul_of_nonneg_left ((setIntegral_mono_set
          ((hv j _ cu su).mono_set subset_closure).norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall es)).trans (hC j).1) bp)
  · filter_upwards [ae_restrict_of_ae (rep j),ae_restrict_mem hk.measurableSet] with x e hx
    simp [e,g,(oe x).mp hx]

private lemma exhaustion (ho : IsOpen Ω) :
    ∃ S : ℕ → Set (E n), Monotone S ∧ (∀ i, IsCompact (S i)) ∧
      (⋃ i, S i) = Ω ∧ ∀ A : Set (E n), IsCompact A → A ⊆ Ω → ∃ i, A ⊆ S i := by
  let := ho.locallyCompactSpace
  let D := CompactExhaustion.choice Ω
  let S := fun i => Subtype.val '' D i
  have cover (A : Set (E n)) (ha : IsCompact A) (hs : A ⊆ Ω) : ∃ i, A ⊆ S i := by
    have e : Subtype.val '' ((Subtype.val : Ω → E n) ⁻¹' A) = A := by
      rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_self_of_subset_left hs]
    obtain ⟨i,hi⟩ := D.exists_superset_of_isCompact
      (IsEmbedding.subtypeVal.isCompact_iff.mpr (e.symm ▸ ha : IsCompact ((Subtype.val : Ω → E n) ''
        (Subtype.val ⁻¹' A))))
    exact ⟨i,e ▸ image_mono hi⟩
  refine ⟨S,fun _ _ h => image_mono (D.subset h),fun i =>
    (D.isCompact i).image continuous_subtype_val,?_,cover⟩
  ext x
  exact ⟨fun h => by obtain ⟨i,y,_,rfl⟩ := mem_iUnion.mp h; exact y.property,
    fun hx => mem_iUnion.mpr (by obtain ⟨i,hi⟩ := cover _ isCompact_singleton (singleton_subset_iff.mpr hx)
                                 exact ⟨i,hi (mem_singleton x)⟩)⟩

private lemma restrictLim {w : ℕ → E n → ℝ} {f : ℕ → VolL1 n} {a : VolL1 n}
    (hf : Tendsto f atTop (𝓝 a)) (hw : ∀ j, f j =ᵐ[volume.restrict K] w j)
    {u : E n → ℝ} (hu : a =ᵐ[volume.restrict K] u) :
    Tendsto (fun j => ∫ x in K, ‖w j x - u x‖) atTop (𝓝 0) := by
  let R := lpRestrict (E := ℝ) 1 (euclideanVolume n) K
  have hR : Continuous R := (lpRestrict_lipschitz K).continuous
  refine (tendsto_iff_norm_sub_tendsto_zero.mp ((hR.tendsto a).comp hf)).congr'
    (Eventually.of_forall fun j => ?_)
  exact norm_rep ((Lp.coeFn_sub (R (f j)) (R a)).trans
    (((lpRestrict_representative K (f j)).trans (hw j)).sub
      ((lpRestrict_representative K a).trans hu)))

theorem compactness : LocalBVCompactSpec.compactness := by
  intro n Ω ho v hv hb
  obtain ⟨S,hm,hk,he,cover⟩ := exhaustion ho
  have sub (i) : S i ⊆ Ω := he ▸ subset_iUnion S i
  choose f hc hr using fun i => localFamily ho v hv hb (hk i) (sub i)
  obtain ⟨a,_,φ,hφ,ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (x := fun j i => f i j) (fun j i => subset_closure (mem_range_self j))
  have lim (i) : Tendsto (fun j => f i (φ j)) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp ht i
  have agree (i k : ℕ) (h : i ≤ k) : a k =ᵐ[volume.restrict (S i)] a i := by
    let R := lpRestrict (E := ℝ) 1 (euclideanVolume n) (S i)
    have hR : Continuous R := (lpRestrict_lipschitz _).continuous
    have eq (j) : R (f k j) = R (f i j) := by
      apply Lp.ext
      exact ((lpRestrict_representative _ _).trans
        (ae_restrict_of_ae_restrict_of_subset (hm h) (hr k j))).trans
          ((lpRestrict_representative _ _).trans (hr i j)).symm
    have e : R (a k) = R (a i) := tendsto_nhds_unique
      (((hR.tendsto _).comp (lim k)).congr' (Eventually.of_forall fun j => eq (φ j)))
      ((hR.tendsto _).comp (lim i))
    have ek : R (a k) =ᵐ[volume.restrict (S i)] a k := lpRestrict_representative _ _
    rw [e] at ek
    exact ek.symm.trans (lpRestrict_representative _ _)
  let u := fun x => limUnder atTop (fun i => a i x)
  have rep (i) : a i =ᵐ[volume.restrict (S i)] u := by
    have all : ∀ᵐ x ∂volume.restrict (S i), ∀ k, a (max i k) x = a i x :=
      ae_all_iff.mpr fun k => agree i _ (le_max_left i k)
    filter_upwards [all] with x hx
    symm
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with k hk'
    exact (max_eq_right hk' ▸ hx k : a k x = a i x).symm
  refine ⟨φ,u,hφ,fun j => hv _,?_,?_⟩
  · intro A ha hs
    obtain ⟨i,hi⟩ := cover A ha hs
    exact (L1.integrable_coeFn (a i)).integrableOn.congr
      (ae_restrict_of_ae_restrict_of_subset hi (rep i))
  · intro A ha hs
    obtain ⟨i,hi⟩ := cover A ha hs
    exact restrictLim (lim i) (fun j => ae_restrict_of_ae_restrict_of_subset hi (hr i (φ j)))
      (ae_restrict_of_ae_restrict_of_subset hi (rep i))

private lemma binary {v : ℕ → E n → ℝ} {u : E n → ℝ}
    (iv : ∀ j, IntegrableOn (v j) K) (iu : IntegrableOn u K)
    (ht : Tendsto (fun j => ∫ x in K, ‖v j x - u x‖) atTop (𝓝 0))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict K, v j x = 0 ∨ v j x = 1) :
    ∀ᵐ x ∂volume.restrict K, u x = 0 ∨ u x = 1 := by
  let F := fun j => (iv j).toL1 (v j)
  let a := iu.toL1 u
  have t : Tendsto F atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    exact (norm_rep ((Lp.coeFn_sub (F j) a).trans
      ((iv j).coeFn_toL1.sub iu.coeFn_toL1))).symm
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  have closed : IsClosed {x : ℝ | x = 0 ∨ x = 1} :=
    (isClosed_singleton (x := (0 : ℝ))).union (isClosed_singleton (x := (1 : ℝ)))
  filter_upwards [hφ,ae_all_iff.mpr hb,iu.coeFn_toL1,
    ae_all_iff.mpr (show ∀ j, ∀ᵐ x ∂volume.restrict K, F j x = v j x from
      fun j => (iv j).coeFn_toL1)] with x hx bx ex fx
  rw [← ex]
  exact closed.mem_of_tendsto hx (Eventually.of_forall fun j => by
    rw [fx]; exact bx _)

theorem indicatorLimit : LocalBVCompactSpec.indicatorLimit := by
  intro n Ω ho v u h hb
  obtain ⟨S,_,hk,he,_⟩ := exhaustion ho
  have sub (i) : S i ⊆ Ω := he ▸ subset_iUnion S i
  have hu : AEStronglyMeasurable u (volume.restrict Ω) := by
    rw [← he]
    exact AEStronglyMeasurable.iUnion fun i => (h.2.1 _ (hk i) (sub i)).aestronglyMeasurable
  have bu : ∀ᵐ x ∂volume.restrict Ω, u x = 0 ∨ u x = 1 := by
    rw [← he,ae_restrict_iUnion_iff]
    intro i
    exact binary (fun j => h.1 j _ (hk i) (sub i)) (h.2.1 _ (hk i) (sub i))
      (h.2.2 _ (hk i) (sub i)) (fun j => ae_restrict_of_ae_restrict_of_subset (sub i) (hb j))
  refine ⟨Ω ∩ (hu.mk u ⁻¹' {1}),ho.measurableSet.inter
    (hu.stronglyMeasurable_mk.measurable (measurableSet_singleton 1)),inter_subset_left,?_⟩
  filter_upwards [bu,hu.ae_eq_mk,ae_restrict_mem ho.measurableSet] with x hx ex ox
  rcases hx with e | e <;> simp [indicator,ox,← ex,e]

end A056.BV
