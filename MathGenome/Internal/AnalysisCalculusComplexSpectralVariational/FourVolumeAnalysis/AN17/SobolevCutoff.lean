import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev P102.U4 Filter Set
open scoped NNReal ENNReal Topology
namespace FourVolumeAnalysis.AN17.SobolevCutoff
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent)

private theorem assemble
    (a : Fin m → Domain d → ℝ) (b : Fin m → Fin d → Domain d → ℝ)
    (ha : ∀ i, MemLp (a i) p.ennreal (domainMeasure Ω))
    (hb : ∀ i j, MemLp (b i j) p.ennreal (domainMeasure Ω))
    (hc : ∀ i j, ACL.HasRepresentative Ω j (a i) (b i j)) :
    ∃ u : W1p Ω m p, ∀ᵐ x ∂domainMeasure Ω,
      (∀ i, value Ω m p u x i = a i x) ∧
      ∀ i j, gradient Ω m p u x (i,j) = b i j x := by
  let A := assembleLp Ω p (fun i => (ha i).toLp _)
  let B := assembleLp Ω p (fun ij : Fin m × Fin d => (hb ij.1 ij.2).toLp _)
  have hA (i) : coordinateLp Ω p i A =ᵐ[domainMeasure Ω] a i := by
    unfold A
    rw [coordinate_assemble]
    exact (ha i).coeFn_toLp
  have hB (i j) : coordinateLp Ω p (i,j) B =ᵐ[domainMeasure Ω] b i j := by
    unfold B
    rw [coordinate_assemble]
    exact (hb i j).coeFn_toLp
  have hz : WithLp.toLp p.ennreal (A,B) ∈ weakDerivativeGraph Ω m p := by
    apply (mem_weakDerivativeGraph_iff Ω p _).mpr
    intro i j
    apply acl_converse d (Nat.zero_lt_of_lt j.isLt) ℝ Ω j
      (coordinateLp Ω p i A) (coordinateLp Ω p (i,j) B)
      (domainLp_locallyIntegrable Ω p.ennreal _) (domainLp_locallyIntegrable Ω p.ennreal _)
    obtain ⟨f,hf,hd⟩ := hc i j
    refine ⟨f,(hA i).trans hf,?_⟩
    filter_upwards [hd, ae_on_acl_fibers Ω j (hB i j)] with z hz' he
    refine ⟨hz'.1, ?_⟩
    filter_upwards [hz'.2, he] with t ht heq
    rw [heq]
    exact ht
  refine ⟨⟨_,hz⟩, Eventually.and ?_ ?_⟩
  · exact eventually_all.mpr fun i => (coordinateLp_ae Ω p i A).symm.trans (hA i)
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (coordinateLp_ae Ω p (i,j) B).symm.trans (hB i j)

private theorem lip_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Domain d → E} {L : ℝ≥0}
    (h : LipschitzOnWith L f Ω) :
    ∀ᵐ x ∂domainMeasure Ω, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L := by
  filter_upwards [h.ae_differentiableWithinAt Ω.isOpen.measurableSet,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact ⟨hx.differentiableAt (Ω.isOpen.mem_nhds hxΩ),
    norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hxΩ) h⟩

theorem multiplier : Spec.Multiplier := by
  intro d m Ω p _ η L h B hB u
  let a := fun i => coordinateLp Ω p i (value Ω m p u)
  let b := fun i j => coordinateLp Ω p (i,j) (gradient Ω m p u)
  let D := fun j x => fderiv ℝ η x (coordinateVector d j)
  have hη : MemLp η ∞ (domainMeasure Ω) :=
    memLp_top_of_bound (h.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono hB)
  have hD (j) : MemLp (D j) ∞ (domainMeasure Ω) := by
    apply memLp_top_of_bound _ (L * ‖coordinateVector d j‖ : ℝ)
    · filter_upwards [lip_ae Ω h] with x hx
      exact ((fderiv ℝ η x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
    · have ct : Continuous (fun T : Domain d →L[ℝ] ℝ => T (coordinateVector d j)) :=
        continuous_id.clm_apply continuous_const
      exact (ct.measurable.comp (measurable_fderiv ℝ η)).aestronglyMeasurable
  have hc (i j) : ACL.HasRepresentative Ω j (fun x => η x * a i x)
      (fun x => η x * b i j x + D j x * a i x) := by
    obtain ⟨f,hf,hd⟩ := (acl_characterization d (Nat.zero_lt_of_lt j.isLt) ℝ Ω j
      (a i) (b i j) (domainLp_locallyIntegrable Ω p.ennreal _)
      (domainLp_locallyIntegrable Ω p.ennreal _)).mp
        ((mem_weakDerivativeGraph_iff Ω p u.val).mp u.property i j)
    refine ⟨fun x => η x * f x, EventuallyEq.rfl.mul hf, ?_⟩
    filter_upwards [hd, ae_on_acl_fibers Ω j hf, ae_on_acl_fibers Ω j (lip_ae Ω h)]
      with z hz he hl
    refine ⟨?_,?_⟩
    · have he' := scalar_locallyAC_on_fiber (V := Ω) (f := η)
        (fun _ _ => ⟨L, Ω, self_mem_nhdsWithin, h⟩) j z
      intro s t hst
      exact (he' s t hst).smul (hz.1 s t hst)
    · filter_upwards [hz.2, he, hl] with t ht het hlt
      rw [het, add_comm]
      exact (hlt.1.hasFDerivAt.comp_hasDerivAt t (acl_line_hasDerivAt j z t)).mul ht
  obtain ⟨v,hv⟩ := assemble Ω p _ _ (fun i => hη.mul (Lp.memLp (a i)))
    (fun i j => (hη.mul (Lp.memLp (b i j))).add ((hD j).mul (Lp.memLp (a i)))) hc
  refine ⟨v, ?_⟩
  filter_upwards [hv, lip_ae Ω h,
    eventually_all.mpr (fun i => coordinateLp_ae Ω p i (value Ω m p u)),
    eventually_all.mpr (fun ij => coordinateLp_ae Ω p ij (gradient Ω m p u))]
    with x hx hl ha hb
  refine ⟨hl.1,hl.2,PiLp.ext fun i => ?_,fun i j => ?_⟩
  · rw [hx.1 i, Pi.mul_apply, show a i x = _ from ha i]
    rfl
  · rw [hx.2 i j, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, show a i x = _ from ha i, show b i j x = _ from hb (i,j), mul_comm (D j x)]

private theorem compact_mem (K : Set (Domain d)) (hK : IsCompact K)
    (g : Domain d → ℝ) (hg : AEStronglyMeasurable g (domainMeasure Ω)) (C : ℝ)
    (h : ∀ x ∈ Ω, x ∈ K → ‖g x‖ ≤ C) (hz : ∀ x ∈ Ω, x ∉ K → g x = 0) :
    MemLp g p.ennreal (domainMeasure Ω) := by
  have hfin : domainMeasure Ω K ≠ ∞ := hK.measure_lt_top.ne
  apply (memLp_indicator_const p.ennreal hK.measurableSet.nullMeasurableSet C
    (Or.inr hfin)).mono' hg
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]
    exact h x hx hxK
  · rw [indicator_of_notMem hxK, hz x hx hxK, norm_zero]

theorem compact_lipschitz : Spec.Compact := by
  intro d m Ω p _ f L h K hK hz
  have hl : LocallyLipschitzOn (Ω : Set (Domain d)) f :=
    fun _ _ => ⟨L, Ω, self_mem_nhdsWithin, h⟩
  have hb : Bornology.IsBounded (f '' ((Ω : Set (Domain d)) ∩ K)) := by
    obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hK.isBounded
    refine Metric.isBounded_iff.mpr ⟨L * C, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (h.dist_le_mul x hx.1 y hy.1).trans
      (mul_le_mul_of_nonneg_left (hC hx.2 hy.2) L.coe_nonneg)
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  have ha (i : Fin m) : MemLp (fun x => f x i) p.ennreal (domainMeasure Ω) := by
    apply compact_mem Ω p K hK _
      ((locallyLipschitzOn_component (U := Ω) hl i).continuousOn.aestronglyMeasurable
        Ω.isOpen.measurableSet) C
    · exact fun x hx hk => (PiLp.norm_apply_le _ _).trans (hC _ ⟨x,⟨hx,hk⟩,rfl⟩)
    · intro x hx hk
      rw [hz x hx hk]
      rfl
  have hd (i : Fin m) (j : Fin d) :
      MemLp (fun x => fderiv ℝ f x (coordinateVector d j) i) p.ennreal (domainMeasure Ω) := by
    have ct : Continuous (fun T : Domain d →L[ℝ] Space m => T (coordinateVector d j) i) :=
      (EuclideanSpace.proj i : Space m →L[ℝ] ℝ).continuous.comp
        (continuous_id.clm_apply continuous_const)
    apply compact_mem Ω p K hK _
      (ct.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
      (L * ‖coordinateVector d j‖)
    · intro x hx _
      exact (PiLp.norm_apply_le _ _).trans (((fderiv ℝ f x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) h) (norm_nonneg _)))
    · intro x hx hk
      have he : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ω.isOpen.mem_nhds hx, hK.isClosed.isOpen_compl.mem_nhds hk]
          with y hy hyK
        exact hz y hy hyK
      change fderiv ℝ f x (coordinateVector d j) i = 0
      rw [he.fderiv_eq, fderiv_const_apply]
      rfl
  obtain ⟨u,hu⟩ := assemble Ω p _ _ ha hd (component_has_acl_representative (U := Ω) hl)
  refine ⟨u, ?_⟩
  filter_upwards [hu, lip_ae Ω h] with x hx hdiff
  exact ⟨hdiff.1,hdiff.2,PiLp.ext hx.1,hx.2⟩

end FourVolumeAnalysis.AN17.SobolevCutoff
