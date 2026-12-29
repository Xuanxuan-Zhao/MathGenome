import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_03

open Set Filter Metric
open scoped Topology Interval
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma noContact {s t ρ B : ℝ} {D : ℝ → ℝ}
    (hc : ContinuousOn D [[s,t]]) (hs : D s ≤ B) (hb : B < ρ)
    (step : ∀ r ∈ [[s,t]], (∀ v ∈ [[s,r]], D v ≤ ρ) → D r ≤ B) :
    D t ≤ B := by
  have cross : ∀ r ∈ [[s,t]], ρ ≤ D r → ∃ v ∈ [[s,r]], D v = ρ := by
    intro r hr h
    exact intermediate_value_uIcc (hc.mono (uIcc_subset_uIcc_left hr))
      (mem_uIcc_of_le (hs.trans hb.le) h)
  apply step t right_mem_uIcc
  intro r hr
  by_contra! bad
  let A := [[s,t]] ∩ D ⁻¹' {ρ}
  have ca : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v,hv,ev⟩ := cross r hr bad.le
  obtain ⟨w,hw,hm⟩ := ca.exists_isMinOn
    ⟨v,uIcc_subset_uIcc_left hr hv,ev⟩
    (show ContinuousOn (fun z => |z-s|) A from
      (continuous_id.sub continuous_const).abs.continuousOn)
  have ew : D w = ρ := hw.2
  apply (hb.not_ge (ew ▸ show D w ≤ B from ?_))
  apply step w hw.1
  intro z hz
  by_contra! hz'
  obtain ⟨q,hq,eq⟩ := cross z (uIcc_subset_uIcc_left hw.1 hz) hz'.le
  have le : |w-s| ≤ |q-s| := hm (show q ∈ A from
    ⟨uIcc_subset_uIcc_left hw.1 (uIcc_subset_uIcc_left hz hq),eq⟩)
  have qw : q = w := by
    have m := uIcc_subset_uIcc_left hz hq
    rcases mem_uIcc.mp m with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2)),
        abs_of_nonneg (sub_nonneg.mpr h.1)] at le
      linarith [h.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2)),
        abs_of_nonpos (sub_nonpos.mpr h.2)] at le
      linarith [h.1]
  subst q
  have zw : z = w := by
    rcases mem_uIcc.mp hz with h|h <;> rcases mem_uIcc.mp hq with k|k <;>
      linarith [h.1,h.2,k.1,k.2]
  exact hz'.ne (zw ▸ ew.symm : ρ = D z)

private lemma kernelBound {L h T : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (ht : h ≤ T) :
    (∫ v in (0 : ℝ)..h, Real.exp (L*v)) ≤ T * Real.exp (L*T) := by
  calc
    _ ≤ ∫ _v in (0 : ℝ)..h, Real.exp (L*T) :=
      intervalIntegral.integral_mono_on hh
        ((continuous_const.mul continuous_id').rexp.intervalIntegrable _ _)
        intervalIntegrable_const (fun v hv =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hv.2.trans ht) hL))
    _ = h * Real.exp (L*T) := by simp [intervalIntegral.integral_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le

private lemma compactTube {a b ρ : ℝ} {x : ℝ → E} (hx : ContinuousOn x (Icc a b)) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc a b ∧ ‖p.2 - x p.1‖ ≤ ρ} := by
  let F := fun p : ℝ × E => (p.1,x p.1 + p.2)
  have hc : ContinuousOn F (Icc a b ×ˢ closedBall (0 : E) ρ) :=
    continuousOn_fst.prodMk ((hx.comp continuousOn_fst (fun _ h => h.1)).add continuousOn_snd)
  convert (isCompact_Icc.prod (isCompact_closedBall (0 : E) ρ)).image_of_continuousOn hc using 1
  ext ⟨t,z⟩
  constructor
  · rintro ⟨ht,hz⟩
    exact ⟨(t,z-x t),⟨ht,mem_closedBall_zero_iff.mpr hz⟩,by simp [F]⟩
  · rintro ⟨⟨r,v⟩,⟨hr,hv⟩,e⟩
    simp [F] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨hr,by simpa using mem_closedBall_zero_iff.mp hv⟩

private lemma coversTube {U K : Set (ℝ × E)} {g : ℝ → E → E} {I : Set ℝ}
    {y : ℝ → E} {a b s : ℝ} (ho : IsOpen U) (hg : ContinuousOn (Function.uncurry g) U)
    (hy : MaximalClassicalSolution U g I y) (hk : IsCompact K) (sub : K ⊆ U)
    (hs : s ∈ Icc a b) (si : s ∈ I)
    (stay : ∀ t ∈ Icc a b, t ∈ I → (t,y t) ∈ K) : Icc a b ⊆ I := by
  have conn := hy.1.1.1
  have op := (hy.isOpen ho hg).mem_nhds si
  have ne : I.Nonempty := ⟨s,si⟩
  have rb : b ∈ I := by
    by_contra hn
    have ub : b ∈ upperBounds I := by
      intro t ht
      exact le_of_not_gt fun h => hn (conn.out si ht ⟨hs.2,h.le⟩)
    have lub := isLUB_csSup ne (show BddAbove I from ⟨b,ub⟩)
    have lt : s < sSup I := by
      obtain ⟨z,hz,sz⟩ := (show ∀ᶠ z in 𝓝[>] s, z ∈ I ∧ s < z from
        Eventually.and (mem_nhdsWithin_of_mem_nhds op : ∀ᶠ z in 𝓝[>] s, z ∈ I)
          self_mem_nhdsWithin).exists
      exact sz.trans_le (lub.1 hz)
    have esc := Escape.escapeRight ho hg hy.1 lub (Escape.maximalNoRight hy lub) K hk sub
    obtain ⟨t,ht,st,tb⟩ := (esc.and (show ∀ᶠ t in 𝓝[<] (sSup I), t ∈ Ioo s (sSup I)
      from Ioo_mem_nhdsLT lt)).exists
    obtain ⟨r,hr,tr⟩ := lub.exists_between tb
    exact ht (stay t ⟨hs.1.trans st.le,tb.le.trans (lub.2 ub)⟩
      (conn.out si hr ⟨st.le,tr.1.le⟩))
  have la : a ∈ I := by
    by_contra hn
    have lb : a ∈ lowerBounds I := by
      intro t ht
      exact le_of_not_gt fun h => hn (conn.out ht si ⟨h.le,hs.1⟩)
    have glb := isGLB_csInf ne (show BddBelow I from ⟨a,lb⟩)
    have lt : sInf I < s := by
      obtain ⟨z,hz,zs⟩ := (show ∀ᶠ z in 𝓝[<] s, z ∈ I ∧ z < s from
        Eventually.and (mem_nhdsWithin_of_mem_nhds op : ∀ᶠ z in 𝓝[<] s, z ∈ I)
          self_mem_nhdsWithin).exists
      exact (glb.1 hz).trans_lt zs
    have esc := Escape.escapeLeft ho hg hy.1 glb (Escape.maximalNoLeft hy glb) K hk sub
    obtain ⟨t,ht,at',ts⟩ := (esc.and (show ∀ᶠ t in 𝓝[>] (sInf I), t ∈ Ioo (sInf I) s
      from Ioo_mem_nhdsGT lt)).exists
    obtain ⟨r,hr,rt⟩ := glb.exists_between at'
    exact ht (stay t ⟨(glb.2 lb).trans at'.le,ts.le.trans hs.2⟩
      (conn.out hr si ⟨rt.2.le,ts.le⟩))
  exact conn.out la rb

theorem tubePersistence : Specs.FourVolumes.EQ02.tubePersistenceType := by
  intro E _ _ _ U f g x a b ρ L σ η ho hf hg hx hρ hL hs K δ B sub lip small
  have hk : IsCompact K := compactTube hx.2.2.1
  have center : ∀ t ∈ Icc a b, (t,x t) ∈ K :=
    fun t ht => ⟨ht,by simpa using hρ.le⟩
  let err := fun p : ℝ × E => ‖g p.1 p.2 - f p.1 p.2‖
  have ce : IsCompact (err '' K) :=
    hk.image_of_continuousOn (((hg.mono sub).sub (hf.mono sub)).norm)
  have bound : ∀ p ∈ K, err p ≤ δ :=
    fun p hp => le_csSup ce.bddAbove (mem_image_of_mem err hp)
  have hd : 0 ≤ δ := (norm_nonneg _).trans (bound _ (center σ hs))
  have ht : 0 ≤ b-a := sub_nonneg.mpr (hs.1.trans hs.2)
  have initial : ‖η-x σ‖ ≤ B := by
    exact (le_add_of_nonneg_right (mul_nonneg ht hd)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hL ht)))
  have wall : B < ρ := small.trans (by linarith)
  constructor
  · have hu : (σ,η) ∈ U := sub ⟨hs,initial.trans wall.le⟩
    obtain ⟨_,_,z,hz,sz,ez⟩ := peano_local (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hu)) hg
    obtain ⟨I,y,hy,ext,_⟩ := hz.exists_maximal_extension ho hg
    exact ⟨I,y,hy,ext.1 sz,(ext.2 sz).trans ez⟩
  intro I y hy base
  have init : ‖y σ-x σ‖ ≤ B := by rw [base.2]; exact initial
  have estimate : ∀ t ∈ Icc a b, t ∈ I → ‖y t - x t‖ ≤ B := by
    intro t ht' ti
    have sx := uIcc_subset_Icc hs ht'
    have sy := hy.1.1.1.uIcc_subset base.1 ti
    apply noContact ((hy.1.2.2.1.mono sy).sub (hx.2.2.1.mono sx)).norm init wall
    intro r hr stay
    by_cases e : σ = r
    · exact e ▸ init
    have seg : SolutionInterval [[σ,r]] :=
      ⟨ordConnected_Icc,σ,left_mem_uIcc,r,right_mem_uIcc,e⟩
    have rx := (uIcc_subset_uIcc_left hr).trans sx
    have ry := (uIcc_subset_uIcc_left hr).trans sy
    have yr := hy.1.restrict seg ry
    have ky : ∀ v ∈ [[σ,r]], (v,y v) ∈ K := fun v hv => ⟨rx hv,stay v hv⟩
    have res := (residualEstimate isCompact_Icc (hx.restrict seg rx) yr.2.1
      yr.2.2.2.1 yr.2.2.2.2 hL hd
      (fun v hv => lip v _ _ (center v (rx hv)) (ky v hv))
      (fun v hv => bound _ (ky v hv)) σ left_mem_uIcc r right_mem_uIcc).1
    have len : |r-σ| ≤ b-a := by
      have rh := sx hr
      exact abs_le.mpr ⟨by linarith [rh.1,hs.2],by linarith [rh.2,hs.1]⟩
    rw [norm_sub_rev, base.2, norm_sub_rev (x σ)] at res
    refine res.trans ?_
    calc
      _ ≤ Real.exp (L*(b-a)) * ‖η-x σ‖ + δ * ((b-a) * Real.exp (L*(b-a))) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left len hL)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (kernelBound hL (abs_nonneg _) len) hd)
      _ = B := by unfold B; ring
  have cover := coversTube ho hg hy hk sub hs base.1
    (fun t h ti => ⟨h,(estimate t h ti).trans wall.le⟩)
  exact ⟨cover,fun t h => estimate t h (cover h)⟩

end FourVolumes.EQ02
