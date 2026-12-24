import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
import Mathlib.Topology.Algebra.Module.PerfectSpace

open Filter Set Function D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open private locallyUniformly_of_holomorphicConvergesOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
open private rescaled_entire from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

section
attribute [local instance] sphereMetric

private theorem sphericalLocallyUniformly
    {U : FreeUltrafilter} {A : Set ℂ} {F : ℕ → ℂ → ℂ} {P : ℂ → Sphere}
    (hA : IsOpen A)
    (hP : Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn (freeFilter U)
      (fun _ => univ) A (fun n => sphereFinite ∘ F n) P) :
    TendstoLocallyUniformlyOn (fun n => sphereFinite ∘ F n) P (freeFilter U) A := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mpr
  intro K hKA hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  simpa only [sphere_dist, Specs.YeChenExp.Base.chordal] using (hP K hK hKA).2

private theorem effectiveTime_lt_return
    {c U r} {d j : ℕ → ℕ} (hr : IsScale U r)
    (hd : Tendsto (fun n => b c (d n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0))
    (hj : j ∈ effectiveTimes c U r) :
    ∀ᶠ n in freeFilter U, j n < d n := by
  obtain ⟨δ, hδ, hj⟩ := hj
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  filter_upwards [hd.eventually (gt_mem_nhds hδ'), hj] with n hn hjn
  by_contra! hnd
  have hb : b c (j n) ≤ b c (d n) := by
    unfold b
    exact Finset.antitone_inf _ (Finset.Icc_subset_Icc_right hnd)
  have hnr : ENNReal.ofReal (r n) ≠ 0 := (ENNReal.ofReal_pos.mpr (hr.1 n)).ne'
  have hle := (ENNReal.le_div_iff_mul_le (.inl hnr) (.inl ENNReal.ofReal_ne_top)).2
    (show ENNReal.ofReal δ * ENNReal.ofReal (r n) ≤ b c (d n) from
      (ENNReal.ofReal_mul hδ.le).symm.le.trans (hjn.trans hb))
  exact (not_lt_of_ge hle) hn

theorem intermediateIterate_returnLimit_conditional :
    Specs.YeChenExp.LIntermediate.intermediateIterate_returnLimit_type := by
  intro c μ U r d a j z x y hdata hj A hx hy hz hzy
  obtain ⟨hreg, hr, _, hd, ha, hb, _⟩ := hdata
  have hc : c ≠ 0 := hreg.1.1
  have hA : IsOpen A := (returnComponent_isDomain ha).2.1
  let l := freeFilter U
  have : l.NeBot := U.1.neBot
  have hD : TendstoLocallyUniformlyOn (rescaledIterate c r d) id l A :=
    (tendsto_identityConvergenceSet c U r d).mono (connectedComponentIn_subset _ _)
  have hcases : PositiveTime U j ∨ (j =ᶠ[l] fun _ => 0) := by
    apply U.1.eventually_or.mp
    exact Eventually.of_forall fun n => (Nat.eq_zero_or_pos (j n)).symm
  rcases hcases with hjpos | hjzero
  · have hjd := (effectiveTime_lt_return hr hb hj).mono fun _ hn => hn.le
    obtain ⟨P, hP, ⟨p, hp⟩ | ⟨H, hH, _, _, hconv⟩⟩ :=
      initialIterate_limit hc hr hd ha hjd
    · -- The moving output forces the constant spherical limit to be finite.
      have hPloc := sphericalLocallyUniformly hA hP
      have hPconst := hPloc.congr_right hp
      have hzA : Tendsto z l (𝓝[A] x) := by rwa [hA.nhdsWithin_eq hx]
      have hpval : p = sphereFinite y := tendsto_nhds_unique
        (hPconst.tendsto_comp continuousWithinAt_const hx hzA)
        (continuous_sphereFinite.continuousAt.tendsto.comp hzy)
      let k : ℕ → ℕ := fun n => d n - j n
      obtain ⟨Q, hQ, _⟩ := initialIterate_limit (j := k) hc hr hd ha
        (Eventually.of_forall fun n => Nat.sub_le (d n) (j n))
      have hQloc := sphericalLocallyUniformly hA hQ
      have hQc : ContinuousOn Q A := hQloc.continuousOn <|
        (Eventually.of_forall fun n =>
          (continuous_sphereFinite.comp (rescaled_entire c r k n).continuous).continuousOn).frequently
      -- The complementary iterate would send every input to the same limit.
      have heq (w : ℂ) (hw : w ∈ A) : sphereFinite w = Q y := by
        have hfw : Tendsto (fun n => rescaledIterate c r j n w) l (𝓝[A] y) := by
          rw [hA.nhdsWithin_eq hy]
          have hfin : Topology.IsEmbedding sphereFinite :=
            OnePoint.isOpenEmbedding_coe.isEmbedding
          apply hfin.tendsto_nhds_iff.mpr
          change Tendsto (fun n => sphereFinite (rescaledIterate c r j n w)) l (𝓝 (sphereFinite y))
          rw [← hpval]
          exact hPconst.tendsto_at hw
        have hk := hQloc.tendsto_comp (hQc y hy) hy hfw
        have hS := continuous_sphereFinite.continuousAt.tendsto.comp (hD.tendsto_at hw)
        apply tendsto_nhds_unique hS
        apply hk.congr'
        exact (rescaledIterate_sub_comp c U r j d hr hjd).mono fun n hn =>
          (congrFun (congrArg (fun F : ℂ → ℂ => sphereFinite ∘ F) hn) w).symm
      obtain ⟨w, hw, hne⟩ := accPt_iff_nhds.mp (hA.preperfect x hx) A (hA.mem_nhds hx)
      exact (hne (sphereFinite_injective ((heq w hw.2).trans (heq x hx).symm))).elim
    · have hloc := locallyUniformly_of_holomorphicConvergesOn hconv
      have hzA : Tendsto z l (𝓝[A] x) := by rwa [hA.nhdsWithin_eq hx]
      have hxy : H x = y := tendsto_nhds_unique
        (hloc.tendsto_comp (hH.1.2 x hx).continuousAt.continuousWithinAt hx hzA) hzy
      obtain ⟨hHa, G, hpair, _⟩ :=
        initialIterate_biholomorphic hc hr hd ha hjd hconv hH.2
      have hyC : y ∈ returnComponent c U r d (H a) := hxy ▸ hpair.2.2.1 hx
      have hCA : returnComponent c U r d (H a) = A :=
        (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm
      change BiholomorphicPair A (returnComponent c U r d (H a)) H G at hpair
      rw [hCA] at hpair
      obtain ⟨e, he, _⟩ := Aut.exists_eqOn_of_biholomorphicPair hpair
      have hlim := hloc.congr_right he.symm
      exact ⟨⟨e, Subgroup.subset_closure ⟨signedOfNat U j, j, rfl, hjpos, hj, hlim⟩⟩, hlim⟩
  · refine ⟨1, ?_⟩
    have hzero : rescaledIterate c r j =ᶠ[l] fun _ => id :=
      (rescaledIterate_congr c U r j (fun _ => 0) hjzero).trans
        (Eventually.of_forall fun n => rescaledIterate_zero_time c r n (hr.1 n).ne')
    have hId : TendstoLocallyUniformlyOn (fun _ : ℕ => (id : ℂ → ℂ)) id l A :=
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ w _ => by simpa only [dist_self] using hε).tendstoLocallyUniformlyOn
    exact (hId.congr_inseparable (hzero.symm.mono fun _ hn w _ =>
      Inseparable.of_eq (congrFun hn w))).congr_right fun w hw => (Aut.one_apply hw).symm

end

end YeChenExp

theorem _root_.«YeChenExp».«intermediateIterate_returnLimit» : _root_.«Specs».«YeChenExp».«LIntermediate».«intermediateIterate_returnLimit_type» :=
  @_root_.«YeChenExp».«intermediateIterate_returnLimit_conditional»
