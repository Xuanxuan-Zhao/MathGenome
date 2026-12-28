import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelGermExtension

noncomputable section
namespace JointTopology.Cancellation.StepCompare.LocalExtension
open Set Filter Topology
open scoped ContDiff NNReal
set_option maxHeartbeats 700000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem small {X : E → E} (hs : ContDiff ℝ ∞ X) (hc : HasCompactSupport X) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : E ≃ₜ E, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + t • X x := by
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  have ht : Continuous (fun t : ℝ => ‖t‖ * M) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖ * M < 1/2 by norm_num))] with t ht'
  change ‖t‖ * M < 1/2 at ht'
  let F := fun x : E => x + t • X x
  let L := ContinuousLinearEquiv.refl ℝ E
  have h : ApproximatesLinearOn F (L : E →L[ℝ] E) univ (1/2 : ℝ≥0) := by
    intro x _ y _
    change ‖x + t • X x - (y + t • X y) - (x-y)‖ ≤ _ 
    rw [show x + t • X x - (y + t • X y) - (x-y) = t • (X x - X y) by
      rw [smul_sub]; abel, norm_smul]
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hs.differentiable (by simp) z) (fun z _ => hM z)
      (convex_univ : Convex ℝ (univ : Set E)) (mem_univ y) (mem_univ x)
    push_cast
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg t)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _))
  have hl : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖L.symm.toContinuousLinearMap‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h'|h'
    · exact Or.inl h'
    right
    norm_num [L]
  let e := h.toHomeomorph F hl
  have hf : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.smul hs)
  refine ⟨e,hf, contDiff_iff_contDiffAt.mpr ?_, fun _ => rfl⟩
  intro y
  let x := e.symm y
  have hi : Function.Injective (fderiv ℝ F x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (((hs.differentiable (by simp)) x).hasFDerivAt.const_smul t)
    rw [show fderiv ℝ F x = _ from hd.fderiv] at hv
    change v + t • fderiv ℝ X x v = 0 at hv
    have b := ((fderiv ℝ X x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
    by_contra hn
    have c := mul_lt_mul_of_pos_right ht' (norm_pos_iff.mpr hn)
    have d := congrArg norm (eq_neg_of_add_eq_zero_left hv)
    rw [norm_neg,norm_smul] at d
    rw [mul_assoc] at c
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg t),norm_pos_iff.mpr hn]
  obtain ⟨j,hj,he,hj'⟩ := Surgery.Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) hi
  have hy : y ∈ j.target := by
    have a := j.map_source hj
    rw [he,show F x = y from e.apply_symm_apply y] at a
    exact a
  apply (hj'.contDiffAt (j.open_target.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [j.open_target.mem_nhds hy] with z hz
  apply e.injective
  rw [e.apply_symm_apply]
  change z = F (j.symm z)
  rw [← he,j.right_inv hz]



/-- A single inverse on a neighborhood of an entire compact set of fixed points. -/
theorem inverseNear {K : Set E} (hc : IsCompact K) {F : E → E}
    (hs : ContDiff ℝ ∞ F) (hf : ∀ x ∈ K, F x = x)
    (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ F x)) :
    ∃ (O : Set E) (g : E → E), IsOpen O ∧ K ⊆ O ∧
      ContDiffOn ℝ ∞ g O ∧ LeftInvOn g F O := by
  have hi : InjOn F K := fun x hx y hy h => (hf x hx).symm.trans (h.trans (hf y hy))
  have hj := fun x hx => Surgery.Radial.smoothInverse isOpen_univ hs.contDiffOn
    (mem_univ x) (hd x hx)
  obtain ⟨U,hu,huK,hinj⟩ := hi.exists_isOpen_superset hc
    (fun _ _ => hs.continuous.continuousAt) (by
      intro x hx
      obtain ⟨j,hx',rfl,_⟩ := hj x hx
      exact ⟨_,j.open_source.mem_nhds hx',j.injOn⟩)
  let g := Function.invFunOn F U
  have hl : LeftInvOn g F U := hinj.leftInvOn_invFunOn
  let D := {x | ContDiffAt ℝ ∞ g x}
  refine ⟨U ∩ interior D,g,hu.inter isOpen_interior,?_,fun x hx =>
    (show ContDiffAt ℝ ∞ g x from interior_subset hx.2).contDiffWithinAt,
    fun _ hx => hl hx.1⟩
  intro x hx
  refine ⟨huK hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  obtain ⟨j,hx',he,hs'⟩ := hj x hx
  have eq : j x = x := by rw [he,hf x hx]
  have hy : x ∈ j.target := eq ▸ j.map_source hx'
  have eq' : j.symm x = x := by simpa only [eq] using j.left_inv hx'
  have hg : g =ᶠ[𝓝 x] j.symm := by
    have hU : U ∈ 𝓝 (j.symm x) := eq'.symm ▸ hu.mem_nhds (huK hx)
    filter_upwards [j.open_target.mem_nhds hy, j.continuousAt_symm hy hU] with y ht hy'
    have a := hl (show j.symm y ∈ U from hy')
    rw [← he,j.right_inv ht] at a
    exact a
  filter_upwards [hg.eventuallyEq_nhds,j.open_target.mem_nhds hy] with y hy₁ hy₂
  exact (hs'.contDiffAt (j.open_target.mem_nhds hy₂)).congr_of_eventuallyEq hy₁

theorem cutoff {K U : Set E} (hc : IsCompact K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨C,hC,hi,hsub⟩ := exists_compact_between hc hu h
  obtain ⟨D,hD,hj,hsub'⟩ := exists_compact_between hc isOpen_interior hi
  obtain ⟨χ,hχ,hr,hs,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hD.isClosed hsub'
  have hh : tsupport χ ⊆ C := closure_minimal (hs ▸ interior_subset) hC.isClosed
  exact ⟨χ,hχ,hr,hC.of_isClosed_subset (isClosed_tsupport _) hh,hh.trans hsub,
    fun x hx => (eventually_mem_nhds_iff.mpr (isOpen_interior.mem_nhds (hj hx))).mono
      fun y hy => (hone y).mp (interior_subset (mem_of_mem_nhds hy))⟩

/-- Transport the germ along the straight interpolation by compactly supported
changes of coordinates. Each change fixes the full zero set of the displacement. -/
theorem extend : extendType := by
  intro E _ _ _ K W V hc hw hkw hv hz hd
  let F := fun (t : ℝ) (x : E) => x + t • V x
  let P := fun (a b : ℝ) =>
    ∃ (e : E ≃ₜ E) (C : Set E), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      IsCompact C ∧ C ⊆ W ∧ (∀ x ∉ C, e x = x) ∧ (∀ x, V x = 0 → e x = x) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, e (F a y) = F b y
  have step : ∀ a ∈ Icc (0 : ℝ) 1, ∀ᶠ b in 𝓝[Icc (0 : ℝ) 1] a, P a b := by
    intro a ha
    have hs : ContDiff ℝ ∞ (F a) := contDiff_id.add (contDiff_const.smul hv)
    have fix : ∀ x ∈ K, F a x = x := fun x hx => by simp [F,hz x hx]
    obtain ⟨O,g,ho,hko,hg,hl⟩ := inverseNear hc hs fix (hd a ha)
    obtain ⟨χ,hχ,_,hC,hsub,hone⟩ := cutoff hc (ho.inter hw) (subset_inter hko hkw)
    let X := fun y => χ y • V (g y)
    have off : ∀ y ∉ tsupport χ, X y = 0 := fun y hy => by
      simp [X,image_eq_zero_of_notMem_tsupport hy]
    have sx : ContDiff ℝ ∞ X := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y ∈ tsupport χ
      · exact hχ.contDiffAt.smul (hv.contDiffAt.comp y
          (hg.contDiffAt (ho.mem_nhds (hsub hy).1)))
      · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz'
        exact off z hz'
    have cx : HasCompactSupport X :=
      IsCompact.of_isClosed_subset hC (isClosed_tsupport X)
        (tsupport_smul_subset_left χ (V ∘ g))
    have ht : Tendsto (fun b : ℝ => b - a) (𝓝 a) (𝓝 0) := by
      have h : Continuous (fun b : ℝ => b - a) := by fun_prop
      simpa only [sub_self] using h.tendsto a
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ht.eventually (small sx cx)] with b hb
    obtain ⟨e,se,si,he⟩ := hb
    refine ⟨e,tsupport χ,se,si,hC,hsub.trans inter_subset_right,?_,?_,?_⟩
    · intro y hy
      simp [he,off y hy]
    · intro y hy
      by_cases hm : y ∈ tsupport χ
      · have eq := hl (hsub hm).1
        rw [show F a y = y by simp [F,hy]] at eq
        simp [he,X,eq,hy]
      · simp [he,off y hm]
    · intro x hx
      have ht' : Tendsto (F a) (𝓝 x) (𝓝 x) := by
        simpa only [fix x hx] using (hs.continuous.tendsto x)
      filter_upwards [ho.mem_nhds (hko hx), ht'.eventually (hone x hx)] with y hy hy'
      rw [he,show X (F a y) = V y by simp [X,hy',hl hy]]
      dsimp [F]
      rw [sub_smul]
      abel
  have trans : ∀ a b c, P a b → P b c → P a c := by
    rintro a b c ⟨e,C,se,si,hC,hCW,he,ze,ge⟩ ⟨f,D,sf,sj,hD,hDW,hf,zf,gf⟩
    refine ⟨e.trans f,C ∪ D,sf.comp se,si.comp sj,hC.union hD,union_subset hCW hDW,?_,?_,?_⟩
    · intro x hx
      exact (congrArg f (he x (fun h => hx (.inl h)))).trans (hf x (fun h => hx (.inr h)))
    · intro x hx
      exact (congrArg f (ze x hx)).trans (zf x hx)
    · intro x hx
      filter_upwards [ge x hx,gf x hx] with y h₁ h₂
      exact (congrArg f h₁).trans h₂
  have rev : ∀ a b, P a b → P b a := by
    rintro a b ⟨e,C,se,si,hC,hCW,he,ze,ge⟩
    refine ⟨e.symm,C,si,se,hC,hCW,fun x hx => e.symm_apply_eq.mpr (he x hx).symm,
      fun x hx => e.symm_apply_eq.mpr (ze x hx).symm,?_⟩
    intro x hx
    filter_upwards [ge x hx] with y hy
    exact e.symm_apply_eq.mpr hy.symm
  obtain ⟨e,C,se,si,hC,hCW,he,ze,ge⟩ := isPreconnected_Icc.induction₂ P step
    (fun a b c _ _ _ => trans a b c) (fun a b _ _ => rev a b)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  refine ⟨e,C,se,si,hC,hCW,he,ze,?_⟩
  intro x hx
  filter_upwards [ge x hx] with y hy
  simpa [F] using hy

end JointTopology.Cancellation.StepCompare.LocalExtension
