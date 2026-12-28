import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MaximumExpansion

open Filter Topology Asymptotics
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace FourVolumeAnalysis.AN17

section
variable {E ι : Type*}
  [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}

omit [Nonempty ι] in
theorem le_familyMax (f : ι → E → ℝ) (i : ι) (x : E) : f i x ≤ familyMax f x :=
  le_ciSup (Set.finite_range (fun j => f j x)).bddAbove i

theorem exists_active (f : ι → E → ℝ) (x : E) : ∃ i, f i x = familyMax f x :=
  exists_eq_ciSup_of_finite (f := fun i => f i x)

end

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}

theorem maxLocallyLipschitz (hu : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U) :
    LocallyLipschitzOn U (familyMax f) := by
  intro x hx
  choose K V hV hK using fun i =>
    ((hf i).contDiffAt (hu.mem_nhds hx)).exists_lipschitzOnWith
  let C := ⨆ i, K i
  have bound : ∀ y ∈ ⋂ i, V i, ∀ z ∈ ⋂ i, V i,
      familyMax f y - familyMax f z ≤ (C : ℝ) * dist y z := by
    intro y hy z hz
    obtain ⟨i, hi⟩ := exists_active f y
    rw [← hi]
    have h := (hK i).dist_le_mul y (Set.mem_iInter.mp hy i) z (Set.mem_iInter.mp hz i)
    rw [Real.dist_eq] at h
    exact (sub_le_sub_left (le_familyMax f i z) _).trans
      ((le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_ciSup (Set.finite_range K).bddAbove i)) dist_nonneg)))
  refine ⟨C, ⋂ i, V i, mem_nhdsWithin_of_mem_nhds (Filter.iInter_mem.mpr hV), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound y hy z hz, by rw [dist_comm]; exact bound z hz y hy⟩

theorem eventuallyActive (hu : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y = familyMax f y → f i x = familyMax f x := by
  obtain ⟨j, hj⟩ := exists_active f x
  have hc := fun i => (hf i).continuousOn.continuousAt (hu.mem_nhds hx)
  apply eventually_all.mpr
  intro i
  by_cases hi : f i x = familyMax f x
  · exact Eventually.of_forall fun _ _ => hi
  have lt : f i x < f j x := hj.symm ▸ lt_of_le_of_ne (le_familyMax f i x) hi
  filter_upwards [tendsto_order.1 ((hc j).sub (hc i)) |>.1 0 (sub_pos.mpr lt)] with y hy
  intro eq
  exact ((sub_pos.mp hy).not_ge (eq.symm ▸ le_familyMax f j y)).elim

end

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}
  {α : Type*} {l : Filter α} {y z : α → E} {t : α → ℝ} {h : E}

private theorem componentLimit {g : E → ℝ} (hg : ContDiffAt ℝ 1 g x)
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hd : Tendsto (fun a => (t a)⁻¹ • (z a - y a)) l (𝓝 h)) :
    Tendsto (fun a => (g (z a) - g (y a)) / t a) l (𝓝 ⟪gradient g x, h⟫) := by
  rw [inner_gradient_left]
  have rem := (hg.hasStrictFDerivAt one_ne_zero).isLittleO.comp_tendsto
    (hz.prodMk_nhds hy)
  have err := (((isBigO_refl (fun a => (t a)⁻¹) l).smul_isLittleO rem).trans_isBigO
    (hd.isBigO_one ℝ)).tendsto_zero_of_tendsto tendsto_const_nhds
  have lin := (fderiv ℝ g x).continuous.continuousAt.tendsto.comp hd
  simpa [Function.comp_def, smul_sub, mul_sub, div_eq_inv_mul] using err.add lin

private theorem quotientUpper (hu : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U)
    (hx : x ∈ U) (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (ht : ∀ᶠ a in l, 0 < t a)
    (hd : Tendsto (fun a => (t a)⁻¹ • (z a - y a)) l (𝓝 h))
    (b : ℝ) (hb : activeSlope f x h < b) :
    ∀ᶠ a in l, (familyMax f (z a) - familyMax f (y a)) / t a < b := by
  let I := {i // f i x = familyMax f x}
  have ha : ∀ᶠ a in l, ∀ i : I, (f i.val (z a) - f i.val (y a)) / t a < b := by
    apply eventually_all.mpr
    intro i
    have hi : ⟪gradient (f i.val) x, h⟫ ≤ activeSlope f x h :=
      le_ciSup (Set.finite_range (fun j : I => ⟪gradient (f j.val) x, h⟫)).bddAbove i
    exact (tendsto_order.mp (componentLimit ((hf i.val).contDiffAt (hu.mem_nhds hx))
      hy hz hd)).2 b (hi.trans_lt hb)
  filter_upwards [hz.eventually (eventuallyActive hu hf hx), ha, ht] with a he ha' ht'
  obtain ⟨i, hi⟩ := exists_active f (z a)
  have H := ha' ⟨i, he i hi⟩
  rw [← hi]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub_left (le_familyMax f i (y a)) _) ht'.le) H

theorem maxCurveLimit (hu : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U) (hx : x ∈ U)
    (h : E) (c : ℝ → E)
    (hc : (fun t => c t - (x + t • h)) =o[𝓝[>] (0 : ℝ)] (fun t => t)) :
    Tendsto (fun t => (familyMax f (c t) - familyMax f x) / t)
      (𝓝[>] 0) (𝓝 (activeSlope f x h)) := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto c (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto_zero_of_tendsto h0).add
      ((tendsto_const_nhds (x := x)).add (h0.smul (tendsto_const_nhds (x := h))))
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (c t - x)) (𝓝[>] 0) (𝓝 h) := by
    have H := hc.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := h))
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [ht] with t ht'
    simp [← sub_sub, smul_sub, inv_smul_smul₀ ht'.ne']
  refine tendsto_order.mpr ⟨?_, quotientUpper hu hf hx tendsto_const_nhds hz ht hd⟩
  intro b hb
  obtain ⟨j, hj⟩ := exists_active f x
  let I := {i // f i x = familyMax f x}
  let : Nonempty I := ⟨⟨j, hj⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
    (f := fun i : I => ⟪gradient (f i.val) x, h⟫)
  have H := componentLimit ((hf i.val).contDiffAt (hu.mem_nhds hx))
    tendsto_const_nhds hz hd
  filter_upwards [(tendsto_order.mp H).1 b (hb.trans_eq hi.symm), ht] with t hlt ht'
  exact hlt.trans_le (div_le_div_of_nonneg_right
    (sub_le_sub (le_familyMax f i.val (c t)) i.property.ge) ht'.le)

theorem maxJointLimsup (hu : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U) (hx : x ∈ U)
    (h : E) :
    limsup (fun p : E × ℝ => (familyMax f (p.1 + p.2 • h) - familyMax f p.1) / p.2)
      (𝓝 x ×ˢ 𝓝[>] 0) ≤ activeSlope f x h := by
  let L := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)
  have hy : Tendsto Prod.fst L (𝓝 x) := tendsto_fst
  have ht : Tendsto Prod.snd L (𝓝[>] (0 : ℝ)) := tendsto_snd
  have hp : ∀ᶠ p in L, 0 < p.2 := ht.eventually self_mem_nhdsWithin
  have hz : Tendsto (fun p : E × ℝ => p.1 + p.2 • h) L (𝓝 x) := by
    simpa using hy.add ((ht.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := h)))
  have hd : Tendsto (fun p : E × ℝ => p.2⁻¹ • (p.1 + p.2 • h - p.1)) L (𝓝 h) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with p ht'
    simp [inv_smul_smul₀ ht'.ne']
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  apply limsup_le_of_le _ ((quotientUpper hu hf hx hy hz hp hd b hb).mono fun _ H => H.le)
  obtain ⟨r, hr⟩ := (Set.finite_range (fun i => ⟪gradient (f i) x, h⟫)).bddBelow
  have ha : ∀ᶠ p in L, ∀ i, r - 1 < (f i (p.1 + p.2 • h) - f i p.1) / p.2 := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_order.mp (componentLimit ((hf i).contDiffAt (hu.mem_nhds hx)) hy hz hd)).1
      _ ((sub_lt_self r zero_lt_one).trans_le (hr ⟨i, rfl⟩))
  apply isCoboundedUnder_le_of_eventually_le _ (x := r - 1)
  filter_upwards [ha, hp] with p ha' hp'
  obtain ⟨i, hi⟩ := exists_active f p.1
  exact (ha' i).le.trans (div_le_div_of_nonneg_right
    (sub_le_sub (le_familyMax f i _) hi.ge) hp'.le)

end FourVolumeAnalysis.AN17
