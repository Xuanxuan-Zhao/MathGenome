import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DChartSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DLinearSign

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Filter Topology HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains P202Specs.PrismHomotopy
open JointTopology.DiskSpec JointTopology.LinearSignSpec JointTopology.ChartSignSpec
namespace JointTopology.DChartSign
universe u
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (f : V → W) (A : V ≃L[ℝ] W)

private def rem (x : V) := ‖x‖⁻¹ • (f x - A x)

private lemma rem_zero : rem f A 0 = 0 := by simp [rem]

private lemma rem_cont (hf : Germ f A) : ContinuousAt (rem f A) 0 := by
  unfold ContinuousAt
  rw [rem_zero, tendsto_zero_iff_norm_tendsto_zero]
  simpa [rem, norm_smul, hf.1] using (hasFDerivAt_iff_tendsto.mp hf.2.2)

private def scale (t : ℝ) (z : V) := A z + ‖z‖ • rem f A (t • z)

private lemma scale_eq (hf : Germ f A) (t : ℝ) (ht : 0 < t) (z : V) :
    scale f A t z = t⁻¹ • f (t • z) := by
  by_cases hz : z = 0
  · simp [hz, scale, hf.1]
  have hn := norm_ne_zero_iff.mpr hz
  unfold scale rem
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, map_smul, smul_sub, inv_smul_smul₀ ht.ne',
    add_sub_cancel]

private lemma away {ε : ℝ} (he : ‖A.symm.toContinuousLinearMap‖ * ε < 1)
    {z : V} (hz : z ≠ 0) {w : W} (hw : ‖w - A z‖ < ε * ‖z‖) : w ≠ 0 := by
  intro e
  simp only [e, zero_sub, norm_neg] at hw
  have h := A.symm.toContinuousLinearMap.le_opNorm (A z)
  change ‖A.symm (A z)‖ ≤ _ at h
  rw [A.symm_apply_apply] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  rw [← mul_assoc] at h'
  exact (not_lt_of_ge h') (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) he)

theorem scaling : scaling_type := by
  intro V W _ _ _ _ f A hf U hU
  let ε := (‖A.symm.toContinuousLinearMap‖ + 1)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have he : ‖A.symm.toContinuousLinearMap‖ * ε < 1 := by
    unfold ε
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hd := hf.2.1.continuousAt_fderiv (by simp)
  have hd' := hd.tendsto.eventually (Metric.ball_mem_nhds _ hε)
  have hc : ∀ᶠ z in 𝓝 (0 : V), ContinuousAt (rem f A) z := by
    filter_upwards [hf.2.1.eventually (by simp)] with z hz
    by_cases h : z = 0
    · exact h.symm ▸ rem_cont f A hf
    exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul
      (hz.continuousAt.sub A.continuous.continuousAt)
  have hb : ∀ᶠ z in 𝓝 (0 : V), ‖rem f A z‖ < ε :=
    (rem_cont f A hf).norm.eventually (gt_mem_nhds (by simpa [rem_zero] using hε))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (show {z | z ∈ U ∧ ‖fderiv ℝ f z - A.toContinuousLinearMap‖ < ε ∧
      ContinuousAt (rem f A) z ∧ ‖rem f A z‖ < ε} ∈ 𝓝 (0 : V) from by
        filter_upwards [hU,hd',hc,hb] with z hz hdz hcz hbz
        exact ⟨hz,by simpa [Metric.mem_ball, dist_eq_norm, hf.2.2.fderiv] using hdz,hcz,hbz⟩)
  refine ⟨r,hr,ε,hε,he,fun _ h => (hsub h).1,fun _ h => (hsub h).2.1,?_⟩
  let D := (ballPatch V r hr).cut
  let v : D.excised.space → V := fun z => z.val
  have cv : Continuous v := continuous_subtype_val
  have mem (t : unitInterval) (z : D.excised.space) :
      t.val • v z ∈ Metric.ball (0 : V) r := by
    have hz : v z ∈ Metric.ball (0 : V) r := not_not.mp z.property
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg t.property.1]
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hz
  have bound (t : unitInterval) (z : D.excised.space) (hz : v z ≠ 0) :
      ‖scale f A t.val (v z) - A (v z)‖ < ε * ‖v z‖ := by
    rw [scale, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm ε]
    exact mul_lt_mul_of_pos_left (hsub (mem t z)).2.2.2 (norm_pos_iff.mpr hz)
  have cs : Continuous (fun p : unitInterval × D.excised.space => scale f A p.1.val (v p.2)) := by
    have c := cv.comp (continuous_snd (X := unitInterval))
    refine (A.continuous.comp c).add (c.norm.smul (continuous_iff_continuousAt.mpr ?_))
    intro p
    exact (hsub (mem p.1 p.2)).2.2.1.comp (f := fun p : unitInterval × D.excised.space => p.1.val • v p.2)
      (((continuous_subtype_val.comp continuous_fst).smul c).continuousAt)
  let g : D.excised ⟶ localPair W 0 := {
    map := TopCat.ofHom ⟨fun z => scale f A 1 (v z),
      cs.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)⟩
    mapsTo := fun z hz => away A he (show v z ≠ 0 from hz) (bound 1 z hz) }
  let H : PairHomotopy (D.inclusion ≫ induced A) g := {
    homotopy := {
      toFun := fun p => @scale V W _ _ _ _ f A p.1.val (v p.2)
      continuous_toFun := cs
      map_zero_left := by
        intro z
        change scale f A 0 (v z) = A (v z)
        simp [scale, rem_zero]
      map_one_left := fun _ => rfl }
    preserves := fun t z => away A he (show v z.val ≠ 0 from z.property)
      (bound t z.val z.property) }
  refine ⟨g,H,?_,fun t z ht => scale_eq f A hf _ (lt_of_le_of_ne t.property.1 ht.symm) (v z),bound⟩
  intro z
  change scale f A 1 (v z) = f (v z)
  simp [scale_eq f A hf 1 one_pos]

variable (R : Type u) [CommRing R]

omit [NormedSpace ℝ V] in
lemma patchIso (U : Patch V) (k : ℤ) :
    IsIso ((relativeHomologyFunctor R R k).map U.cut.inclusion) := by
  have h := (quasiIso_iff _).mp (JointTopology.Singular.ordinaryExcision R U.cut) k
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp h

private def smaller {B U : Patch V} (h : B.carrier ⊆ U.carrier) :
    B.cut.excised ⟶ U.cut.excised where
  map := TopCat.ofHom ⟨fun z => ⟨z.val, not_not.mpr (h (not_not.mp z.property))⟩,
    continuous_subtype_val.subtype_mk _⟩
  mapsTo := fun _ hz => hz

omit [NormedSpace ℝ V] in
private lemma smallerIso {B U : Patch V} (h : B.carrier ⊆ U.carrier) (k : ℤ) :
    IsIso ((relativeHomologyFunctor R R k).map (smaller h)) := by
  let F := relativeHomologyFunctor R R k
  have : IsIso (F.map U.cut.inclusion) := patchIso R U k
  have : IsIso (F.map (smaller h) ≫ F.map U.cut.inclusion) := by
    rw [← Functor.map_comp]
    exact patchIso R B k
  exact IsIso.of_isIso_comp_right (F.map (smaller h)) (F.map U.cut.inclusion)

theorem linearization : linearization_type.{u} := by
  intro R _ V W _ _ _ _ f A hf U g hg k F
  refine ⟨patchIso R U k,?_⟩
  obtain ⟨r,hr,_,_,_,hs,_,a,H,ha,_⟩ := scaling V W f A hf _ (U.isOpen.mem_nhds U.origin)
  let B := ballPatch V r hr
  let j := smaller (B := B) (U := U) hs
  have eq : j ≫ g = a := by
    apply PairMap.ext
    ext z
    exact (hg (j.map z)).trans (ha z).symm
  have : IsIso (F.map j) := smallerIso R (B := B) (U := U) hs k
  rw [← cancel_epi (F.map j), ← Functor.map_comp, eq, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact (P202.PrismHomotopy.relativeHomology R R H k).1.symm

theorem transition : transition_type.{u} := by
  intro R _ n V W _ _ _ _ f A hf U T M _ m p q hp b c s t x y F hx hy
  have ht : ∀ᶠ z in 𝓝 (0 : V), f z ∈ T.carrier :=
    hf.2.2.continuousAt.eventually (T.isOpen.mem_nhds (hf.1.symm ▸ T.origin))
  have hu : ∀ᶠ z in 𝓝 (0 : V), z ∈ U.carrier := U.isOpen.mem_nhds U.origin
  obtain ⟨r,hr,_,_,_,hs,_,g,H,hg,_⟩ :=
    scaling V W f A hf _ (hu.and (ht.and hp))
  let B := ballPatch V r hr
  have sub : B.carrier ⊆ U.carrier := fun _ h => (hs h).1
  let j := smaller sub
  have mem (z : B.cut.excised.space) : z.val ∈ B.carrier := not_not.mp z.property
  have image (z : B.cut.excised.space) : g.map z ∈ T.carrier := by
    rw [hg]
    exact (hs (mem z)).2.1
  let l : B.cut.excised ⟶ T.cut.excised := {
    map := TopCat.ofHom ⟨fun z => ⟨g.map z, not_not.mpr (image z)⟩,
      g.map.hom.continuous.subtype_mk _⟩
    mapsTo := fun _ hz => g.mapsTo hz }
  have sq : j ≫ p = l ≫ q := by
    apply PairMap.ext
    ext z
    exact (hs (mem z)).2.2 (j.map z) rfl (l.map z) (hg z)
  have : IsIso (F.map j) := smallerIso R sub n
  have : IsIso (F.map T.cut.inclusion) := patchIso R T n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance x
  have hl : F.map T.cut.inclusion (F.map l z) =
      F.map (induced A) (F.map U.cut.inclusion x) := by
    have e : F.map g = F.map B.cut.inclusion ≫ F.map (induced A) := by
      rw [← Functor.map_comp]
      exact (P202.PrismHomotopy.relativeHomology R R H (n : ℤ)).1.symm
    rw [← hz, ← ModuleCat.comp_apply, ← Functor.map_comp,
      ← ModuleCat.comp_apply, ← Functor.map_comp]
    change F.map g z = F.map (induced A) (F.map B.cut.inclusion z)
    rw [e, ModuleCat.comp_apply]
    rfl
  have eq : F.map p x = F.map q (F.map l z) := by
    rw [← hz, ← ModuleCat.comp_apply, ← Functor.map_comp, sq,
      Functor.map_comp, ModuleCat.comp_apply]
  rw [eq]
  have inj := (ModuleCat.mono_iff_injective (F.map T.cut.inclusion)).mp inferInstance
  constructor
  · rw [← map_zsmul]
    apply congrArg (F.map q)
    apply inj
    rw [hl, map_zsmul]
    exact DLinearSign.action R n V W b c A s t _ _ hx hy
  · intro h
    apply congrArg (F.map q)
    apply inj
    rw [hl]
    exact DLinearSign.action_charTwo R b c A s t _ _ hx hy

end JointTopology.DChartSign
