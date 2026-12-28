import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Patching
open Set Filter Topology
open scoped ContDiff
set_option maxHeartbeats 800000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A small increment of a compactly supported vector displacement is
globally invertible, with smooth inverse on the whole space. -/
lemma increment {v : E → E} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ f : E ≃ₜ E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ x, f x = x + t • v x := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hv (by simp)
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * (C : ℝ) < 1/2 :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [h0] with t ht
  let D := fun x => t • v x
  let F := fun x => x + D x
  let e := ContinuousLinearEquiv.refl ℝ E
  let b : NNReal := ⟨1/2,by norm_num⟩
  have hl : LipschitzWith b D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show D x - D y = t • (v x - v y) by rw [smul_sub],norm_smul,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le dist_nonneg)
  have ha : ApproximatesLinearOn F (e : E →L[ℝ] E) univ b := by
    intro x _ y _
    change ‖x + D x - (y + D y) - (x-y)‖ ≤ _ * _
    rw [show x + D x - (y + D y) - (x-y) = D x - D y by abel,← dist_eq_norm,← dist_eq_norm]
    exact hl.dist_le_mul _ _
  have hb : Subsingleton E ∨ b < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial E with
    | inl h => exact .inl h
    | inr h =>
      right
      change b < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      exact (show (1/2 : ℝ) < 1 by norm_num)
  let f := ha.toHomeomorph F hb
  have hd : ContDiff ℝ ∞ D := contDiff_const.smul hv
  have hf : ContDiff ℝ ∞ F := contDiff_id.add hd
  refine ⟨f,hf,?_,fun x => rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := f.symm y
  have inj : Function.Injective (fderiv ℝ F x) := by
    have hh := (hasFDerivAt_id x (𝕜 := ℝ)).add ((hd.differentiable (by simp) x).hasFDerivAt)
    change Function.Injective (fderiv ℝ (id + D) x)
    rw [hh.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have he : fderiv ℝ D x z = -z := eq_neg_of_add_eq_zero_right hz
    have hle := (fderiv ℝ D x).le_opNorm z
    rw [he,norm_neg] at hle
    have hnorm : ‖fderiv ℝ D x‖ ≤ 1/2 := norm_fderiv_le_of_lipschitz ℝ hl
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  obtain ⟨j,hx,he,hj⟩ := Surgery.Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) inj
  have hy : y ∈ j.target := by
    have h := j.map_source hx
    rw [he,show F x = y from f.apply_symm_apply y] at h
    exact h
  apply (hj.contDiffAt (j.open_target.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [j.open_target.eventually_mem hy] with z hz
  apply f.injective
  rw [f.apply_symm_apply]
  change z = F (j.symm z)
  rw [← he]; exact (j.right_inv hz).symm

/-- Local inverses on a common open neighborhood of the compact fixed
set. The inverse values stay in the specified open set. -/
lemma near_inverse {K V : Set E} (hk : IsCompact K) (ho : IsOpen V) (hs : K ⊆ V)
    {f : E → E} (hf : ContDiffOn ℝ ∞ f V) (fix : ∀ x ∈ K, f x = x)
    (inj : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧
      MapsTo g W V ∧ (∀ y ∈ W, f (g y) = y) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g (f y) = y := by
  classical
  have hi : InjOn f K := fun x hx y hy he => (fix _ hx).symm.trans (he.trans (fix _ hy))
  obtain ⟨T,ht,hsT,hin⟩ := hi.exists_isOpen_superset hk
    (fun x hx => (hf.contDiffAt (ho.mem_nhds (hs hx))).continuousAt) (by
      intro x hx
      obtain ⟨j,hj,he,_⟩ := Surgery.Radial.smoothInverse ho hf (hs hx) (inj x hx)
      exact ⟨j.source,j.open_source.mem_nhds hj,he ▸ j.injOn⟩)
  let g := Function.invFunOn f T
  have left (x : E) (hx : x ∈ T) : g (f x) = x := hin.leftInvOn_invFunOn hx
  let W := {y | ContDiffAt ℝ ∞ g y ∧ g y ∈ V ∧ f (g y) = y}
  have sub : K ⊆ interior W := by
    intro x hx
    obtain ⟨j,hj,he,hj'⟩ := Surgery.Radial.smoothInverse ho hf (hs hx) (inj x hx)
    have hfx : j x = x := (congrFun he x).trans (fix _ hx)
    have hy : x ∈ j.target := hfx ▸ j.map_source hj
    have eq : j.symm x = x := by simpa only [hfx] using j.left_inv hj
    have hm : ∀ᶠ y in 𝓝 x, j.symm y ∈ T ∩ V :=
      (j.continuousAt_symm hy).eventually ((ht.inter ho).eventually_mem
        (by rw [eq]; exact ⟨hsT hx,hs hx⟩))
    have ev : ∀ᶠ y in 𝓝 x, y ∈ j.target ∧ j.symm y ∈ V ∧ g y = j.symm y := by
      filter_upwards [hm,j.open_target.eventually_mem hy] with y h h'
      have hr : f (j.symm y) = y := by rw [← he]; exact j.right_inv h'
      exact ⟨h',h.2,(congrArg g hr.symm).trans (left _ h.1)⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_eventually_nhds.mpr ev] with y h
    obtain ⟨h₁,h₂,h₃⟩ := h.self_of_nhds
    refine ⟨(hj'.contDiffAt (j.open_target.mem_nhds h₁)).congr_of_eventuallyEq
      (h.mono fun _ a => a.2.2),h₃.symm ▸ h₂,?_⟩
    rw [h₃,← he]; exact j.right_inv h₁
  exact ⟨g,interior W,isOpen_interior,sub,fun x hx => (interior_subset hx).1.contDiffWithinAt,
    fun _ hx => (interior_subset hx).2.1,fun _ hx => (interior_subset hx).2.2,
    fun _ hx => (ht.eventually_mem (hsT hx)).mono left⟩

variable {K U : Set E} {P : E → E → Prop}

/-- Local coordinate changes will be supported inside U. P records the
strata (or individual points) that must be preserved. -/
def Connects (K U : Set E) (P : E → E → Prop) (f g : E → E) : Prop :=
  ∃ h : E ≃ₜ E, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧
    tsupport (fun x => h x - x) ⊆ U ∧ (∀ x, P x (h x)) ∧
    ∀ x ∈ K, h ∘ f =ᶠ[𝓝 x] g

omit [FiniteDimensional ℝ E] in
lemma Connects.refl (hp : Equivalence P) (f : E → E) : Connects K U P f f := by
  exact ⟨Homeomorph.refl _,contDiff_id,contDiff_id,by simp,fun x => hp.refl x,fun _ _ => .rfl⟩

omit [FiniteDimensional ℝ E] in
lemma Connects.symm {f g : E → E} (h : Connects K U P f g) (hp : Equivalence P) :
    Connects K U P g f := by
  obtain ⟨H,hH,hI,hs,he,ha⟩ := h
  refine ⟨H.symm,hI,hH,Subset.trans (closure_mono ?_) hs,fun x => ?_,fun x hx => ?_⟩
  · intro y hy h
    exact hy (sub_eq_zero.mpr (H.injective ((H.apply_symm_apply _).trans (sub_eq_zero.mp h).symm)))
  · exact hp.symm (by simpa using he (H.symm x))
  exact (ha x hx).mono fun y hy => (congrArg H.symm hy.symm).trans (H.symm_apply_apply _)

omit [FiniteDimensional ℝ E] in
lemma Connects.trans {f g l : E → E} (h : Connects K U P f g) (h' : Connects K U P g l)
    (hp : Equivalence P) : Connects K U P f l := by
  obtain ⟨H,hH,hI,hs,he,ha⟩ := h
  obtain ⟨G,hG,hJ,ht,hf,hb⟩ := h'
  refine ⟨H.trans G,hG.comp hH,hI.comp hJ,?_,fun x => hp.trans (he x) (hf _),
    fun x hx => ((ha x hx).fun_comp G).trans (hb x hx)⟩
  have hsub : Function.support (fun x => H.trans G x - x) ⊆
      Function.support (fun x => H x - x) ∪ Function.support (fun x => G x - x) := by
    intro x hx
    by_cases e : H x = x
    · exact .inr (by simpa [Function.mem_support,e] using hx)
    exact .inl (sub_ne_zero.mpr e)
  apply (closure_mono hsub).trans
  rw [closure_union]
  exact union_subset hs ht

def move (v : E → E) (t : ℝ) (x : E) := x + t • v x

lemma cutoff (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨A,hA,hkA,hAU⟩ := exists_compact_between hk hu hs
  obtain ⟨B,hB,hkB,hBA⟩ := exists_compact_between hk isOpen_interior hkA
  obtain ⟨χ,hχ,hval,hpos,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hB.isClosed hBA
  have ht : tsupport χ ⊆ A := closure_minimal (by rw [hpos]; exact interior_subset) hA.isClosed
  exact ⟨χ,hχ,fun x => hval (mem_range_self _),hA.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hAU,fun x hx => (isOpen_interior.eventually_mem (hkB hx)).mono
      fun y hy => (h1 y).mp (interior_subset hy)⟩

lemma connect_step {v : E → E} (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U)
    (hp : Equivalence P) {V : Set E} (ho : IsOpen V) (hv : K ⊆ V)
    (hd : ContDiffOn ℝ ∞ v V) (hz : ∀ x ∈ K, v x = 0)
    (hc : ∀ x ∈ V, ∀ t ∈ Icc (0:ℝ) 1, P x (move v t x))
    (a : unitInterval) (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ (move v a) x)) :
    ∀ᶠ b : unitInterval in 𝓝 a, Connects K U P (move v a) (move v b) := by
  have ha : ContDiffOn ℝ ∞ (move v a) V := contDiffOn_id.add (contDiffOn_const.smul hd)
  have fix : ∀ x ∈ K, move v a x = x := fun x hx => by simp [move,hz x hx]
  obtain ⟨g,W,hw,hkw,hg,hm,hr,hl⟩ := near_inverse hk ho hv ha fix hi
  obtain ⟨χ,hχ,hb,hkχ,hsχ,hχ1⟩ := cutoff hk (hu.inter hw) (subset_inter hs hkw)
  let d := fun y => χ y • v (g y)
  have sub : tsupport d ⊆ tsupport χ := by
    apply closure_mono
    intro x hx he
    exact hx (by change χ x = 0 at he; simp [d,he])
  have hdc : ContDiff ℝ ∞ d := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((hd.comp hg hm).contDiffAt (hw.mem_nhds (hsχ hy).2))
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
    simp [d,hx]
  have ht : Tendsto (fun b : unitInterval => b.val - a.val) (𝓝 a) (𝓝 0) := by
    simpa [Pi.sub_def] using (continuous_subtype_val.sub (continuous_const (y := a.val))).tendsto a
  filter_upwards [ht.eventually (increment hdc (hkχ.of_isClosed_subset (isClosed_tsupport _) sub))]
    with b h
  obtain ⟨F,hF,hI,eq⟩ := h
  refine ⟨F,hF,hI,?_,?_,?_⟩
  · refine Subset.trans (closure_mono ?_) (sub.trans (hsχ.trans inter_subset_left))
    intro x hx he
    change d x = 0 at he
    exact hx (by simp [eq,he])
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hw' := (hsχ hx).2
      let t := a.val + (b.val-a.val)*χ x
      have ht' : t ∈ Icc (0:ℝ) 1 := by
        obtain ⟨hl',hu'⟩ := hb x
        unfold t
        constructor <;> nlinarith [a.property.1,a.property.2,b.property.1,b.property.2]
      have he : F x = move v t (g x) := by
        rw [eq]
        change x + _ • (χ x • v (g x)) = g x + (a.val + _) • v (g x)
        rw [add_smul,← add_assoc,← smul_smul,show g x + a.val • v (g x) = x from hr x hw']
      rw [he]
      exact hp.trans (hp.symm (by simpa only [hr _ hw'] using hc (g x) (hm hw') _ a.property))
        (hc _ (hm hw') _ ht')
    have e : χ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
    rw [eq,show d x = 0 by simp [d,e],smul_zero,add_zero]
    exact hp.refl _
  intro x hx
  have hmx : Tendsto (move v a) (𝓝 x) (𝓝 x) := by
    have h : Tendsto (move v a) (𝓝 x) (𝓝 (move v a x)) := ha.continuousOn.continuousAt (ho.mem_nhds (hv hx))
    rwa [fix x hx] at h
  filter_upwards [hl x hx,hmx.eventually (hχ1 x hx)] with y hy hy'
  rw [Function.comp_apply,eq]
  rw [show d (move v a y) = v y by unfold d; rw [hy,hy',one_smul]]
  simp only [move,sub_smul]
  abel

theorem extend_move {v : E → E} (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U)
    (hp : Equivalence P) {V : Set E} (ho : IsOpen V) (hv : K ⊆ V)
    (hd : ContDiffOn ℝ ∞ v V) (hz : ∀ x ∈ K, v x = 0)
    (hc : ∀ x ∈ V, ∀ t ∈ Icc (0:ℝ) 1, P x (move v t x))
    (hi : ∀ a : unitInterval, ∀ x ∈ K, Function.Injective (fderiv ℝ (move v a) x)) :
    ∃ h : E ≃ₜ E, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧
      tsupport (fun x => h x - x) ⊆ U ∧ (∀ x, P x (h x)) ∧
      ∀ x ∈ K, h =ᶠ[𝓝 x] fun y => y + v y := by
  let T : Set unitInterval := {a | Connects K U P (move v 0) (move v a)}
  have step := connect_step hk hu hs hp ho hv hd hz hc
  have ht : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha => (step a (hi a)).mono fun b hb h =>
        ha (Connects.trans h (hb.symm hp) hp)
    exact isOpen_iff_mem_nhds.mpr fun a ha => (step a (hi a)).mono fun b hb =>
      Connects.trans ha hb hp
  have h0 : (0 : unitInterval) ∈ T := Connects.refl hp _
  have h1 : (1 : unitInterval) ∈ T := ht.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  obtain ⟨H,hH,hI,hh,hP,hg⟩ := h1
  exact ⟨H,hH,hI,hh,hP,fun x hx => (hg x hx).mono fun y hy => by simpa [move] using hy⟩

variable {ι : Type} (l : ι → E →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
lemma sameFaces_equiv : Equivalence (sameFaces l) := by
  refine ⟨fun x i => ⟨Iff.rfl,Iff.rfl⟩,fun h i => ⟨(h i).1.symm,(h i).2.symm⟩,?_⟩
  intro x y z h k i
  exact ⟨(h i).1.trans (k i).1,(h i).2.trans (k i).2⟩

omit [FiniteDimensional ℝ E] in
lemma move_faces {x y : E} (h : sameFaces l x y) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    sameFaces l x (x + a • (y-x)) := by
  intro i
  rw [map_add,map_smul,map_sub,smul_eq_mul]
  obtain ⟨h₁,h₂⟩ := h i
  have ht (u v : ℝ) (hu : 0 ≤ u ↔ 0 ≤ v) : 0 ≤ u ↔ 0 ≤ u + a*(v-u) := by
    rcases le_or_gt 0 u with h|h
    · exact iff_of_true h (by nlinarith [ha.1,ha.2,hu.mp h])
    have hv := lt_of_not_ge (mt hu.mpr h.not_ge)
    exact iff_of_false h.not_ge (by
      rcases ha.1.eq_or_lt with ha'|ha'
      · simp [← ha',h]
      nlinarith [ha.2])
  exact ⟨ht _ _ h₁,by
    have h' := ht (-l i x) (-l i y) (by simpa)
    rw [show -l i x + a * (-l i y - -l i x) = -(l i x + a*(l i y-l i x)) by ring] at h'
    simpa only [neg_nonneg] using h'⟩

omit [FiniteDimensional ℝ E] in
lemma line {x : E} {f : E → E} (hd : DifferentiableAt ℝ f x) (z : E) :
    HasDerivAt (fun t : ℝ => f (x + t • z)) (fderiv ℝ f x z) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  exact HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using hd.hasFDerivAt) ht

omit [FiniteDimensional ℝ E] in
lemma derivative_sign {x : E} {f : E → E} (hd : DifferentiableAt ℝ f x)
    (hc : ∀ᶠ y in 𝓝 x, sameFaces l y (f y)) (hx : ∀ i, l i x = 0)
    (i : ι) (z : E) : 0 ≤ l i z * l i (fderiv ℝ f x z) := by
  have h0 := hc.self_of_nhds i
  have hz : l i (f x) = 0 := le_antisymm (h0.2.mp (hx i).le) (h0.1.mp (hx i).ge)
  have h := (l i).hasFDerivAt.comp_hasDerivAt 0 (line hd z)
  have ht : Tendsto (fun t : ℝ => x + t • z) (𝓝[>] 0) (𝓝 x) := by
    have h' := (show Continuous (fun t : ℝ => x + t • z) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
    simpa [ContinuousWithinAt] using h'
  apply ge_of_tendsto (h.tendsto_slope_zero_right.const_mul (l i z))
  filter_upwards [ht.eventually hc,self_mem_nhdsWithin] with t h₁ h₂
  have hpos : 0 < t := h₂
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul]
  obtain ⟨hp,hn⟩ := h₁ i
  rcases le_total 0 (l i z) with h|h
  · exact mul_nonneg h (mul_nonneg (inv_nonneg.mpr hpos.le)
      (hp.mp (by rw [map_add,hx,map_smul,smul_eq_mul,zero_add]; exact mul_nonneg hpos.le h)))
  exact mul_nonneg_of_nonpos_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hpos.le) (hn.mp (by
      rw [map_add,hx,map_smul,smul_eq_mul,zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hpos.le h)))

omit [FiniteDimensional ℝ E] in
lemma interpolate_injective {x : E} {f : E → E} (hd : DifferentiableAt ℝ f x)
    (hi : Function.Injective (fderiv ℝ f x))
    (hx : ∀ i, l i x = 0) (hc : ∀ᶠ y in 𝓝 x, sameFaces l y (f y))
    (hfix : ∀ᶠ y in 𝓝 x, (∀ i, l i y = 0) → f y = y)
    (a : unitInterval) :
    Function.Injective (fderiv ℝ (move (fun x => f x - x) a) x) := by
  have ha : HasFDerivAt (move (fun x => f x - x) a)
      ((ContinuousLinearMap.id ℝ E) + a.val • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_id _).add ((hd.hasFDerivAt.sub (hasFDerivAt_id _)).const_smul a.val)
  rw [ha.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change z + a.val • (fderiv ℝ f x z - z) = 0 at hz
  rcases a.property.2.eq_or_lt with h|h
  · rw [h,one_smul,add_sub_cancel] at hz
    exact hi (hz.trans (map_zero _).symm)
  have ht : ∀ i, l i z = 0 := by
    intro i
    have he := congrArg (l i) hz
    rw [map_add,map_smul,map_sub,map_zero,smul_eq_mul] at he
    by_contra hn
    have hp := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hn)
    nlinarith [mul_nonneg a.property.1 (derivative_sign l hd hc hx i z),
      congrArg (fun r => r * l i z) he]
  have hg : (fun t : ℝ => f (x + t • z)) =ᶠ[𝓝 0] fun t => x + t • z := by
    have hm : Tendsto (fun t : ℝ => x + t • z) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t • z) by fun_prop).tendsto 0
    exact (hm.eventually hfix).mono fun t hy => hy fun i => by simp [hx,ht]
  have hh : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have he := (line hd z).unique (hh.congr_of_eventuallyEq hg)
  simpa [he] using hz

/-- Preserve all fixed points as well as the strata. In particular this
keeps patches already straightened wherever the requested transition is
the identity. -/
def protectedFaces (f : E → E) (x y : E) : Prop :=
  sameFaces l x y ∧ (f x = x ∨ f y = y → x = y)

omit [FiniteDimensional ℝ E] in
lemma protected_equiv (f : E → E) : Equivalence (protectedFaces l f) := by
  refine ⟨fun x => ⟨(sameFaces_equiv l).refl _,fun _ => rfl⟩,?_,?_⟩
  · intro x y h
    exact ⟨(sameFaces_equiv l).symm h.1,fun a => (h.2 a.symm).symm⟩
  intro x y z h g
  refine ⟨(sameFaces_equiv l).trans h.1 g.1,?_⟩
  rintro (a|a)
  · obtain rfl := h.2 (.inl a)
    exact g.2 (.inl a)
  obtain rfl := g.2 (.inr a)
  exact h.2 (.inr a)

/-- Extend a coordinate germ fixing a compact part of the common face.
The linear interpolation may meet stationary points elsewhere, so the
protected set is kept locally by shrinking around the fixed set. -/
theorem extend_faces {f : E → E}
    (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) (hx : ∀ x ∈ K, ∀ i, l i x = 0)
    {V : Set E} (ho : IsOpen V) (hv : K ⊆ V) (hd : ContDiffOn ℝ ∞ f V)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x))
    (hf : ∀ x ∈ V, (∀ i, l i x = 0) → f x = x)
    (hc : ∀ x ∈ V, sameFaces l x (f x)) :
    ∃ H : E ≃ₜ E, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
      tsupport (fun x => H x - x) ⊆ U ∧ (∀ x, sameFaces l x (H x)) ∧
      (∀ x, f x = x → H x = x) ∧ ∀ x ∈ K, H =ᶠ[𝓝 x] f := by
  let v := fun x => f x - x
  have hd' : ContDiffOn ℝ ∞ v V := hd.sub contDiffOn_id
  have hz : ∀ x ∈ K, v x = 0 := fun x h => sub_eq_zero.mpr (hf x (hv h) (hx x h))
  have hinj : ∀ a : unitInterval, ∀ x ∈ K, Function.Injective (fderiv ℝ (move v a) x) :=
    fun a x h => interpolate_injective l
      ((hd.contDiffAt (ho.mem_nhds (hv h))).differentiableAt (by simp)) (hi x h) (hx x h)
      ((ho.eventually_mem (hv h)).mono hc) ((ho.eventually_mem (hv h)).mono hf) a
  let T := fun z : ℝ × E => (z.1,move v z.1 z.2)
  have hT : ContDiffOn ℝ ∞ T (univ ×ˢ V) := contDiffOn_fst.prodMk
    (contDiffOn_snd.add (contDiffOn_fst.smul (hd'.comp contDiffOn_snd fun _ h => h.2)))
  have ht : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ K, T z = z := by
    rintro ⟨a,x⟩ h
    simp [T,move,hz x h.2]
  have hiT : InjOn T (Icc (0:ℝ) 1 ×ˢ K) :=
    fun x h y k e => (ht _ h).symm.trans (e.trans (ht _ k))
  obtain ⟨A,ha,hA,iA⟩ := hiT.exists_isOpen_superset (isCompact_Icc.prod hk)
    (fun z h => (hT.contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,hv h.2⟩)).continuousAt)
    (by
      rintro ⟨a,x⟩ h
      have hdT := (hT.contDiffAt ((isOpen_univ.prod ho).mem_nhds
        (show (a,x) ∈ univ ×ˢ V from ⟨mem_univ _,hv h.2⟩))).differentiableAt (by simp)
      have h₁ : Function.Injective (fderiv ℝ T (a,x)) := by
        apply (injective_iff_map_eq_zero _).mpr
        rintro ⟨t,z⟩ he
        have he' := (hasFDerivAt_fst.comp (a,x) hdT.hasFDerivAt).unique hasFDerivAt_fst
        have ht' : t = 0 := (DFunLike.congr_fun he' (t,z)).symm.trans (congrArg Prod.fst he)
        subst t
        have h₂ := (hasFDerivAt_snd.comp (a,x) hdT.hasFDerivAt).comp x (hasFDerivAt_prodMk_right a x)
        have heq : fderiv ℝ (move v a) x z = 0 :=
          (DFunLike.congr_fun h₂.fderiv z).trans (congrArg Prod.snd he)
        exact Prod.ext rfl (hinj ⟨a,h.1⟩ x h.2 (heq.trans (map_zero _).symm))
      obtain ⟨j,hj,hj',_⟩ := Surgery.Radial.smoothInverse (isOpen_univ.prod ho) hT
        ⟨mem_univ _,hv h.2⟩ h₁
      exact ⟨j.source,j.open_source.mem_nhds hj,hj' ▸ j.injOn⟩)
  obtain ⟨_,B,_,hb,hy,hB,sub⟩ := generalized_tube_lemma isCompact_Icc hk ha hA
  have hcont (x) (h : x ∈ K) : ∀ᶠ y in 𝓝 x, ∀ a ∈ Icc (0:ℝ) 1, move v a y ∈ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a _
    have hvc : ContinuousAt v x := hd'.continuousOn.continuousAt (ho.mem_nhds (hv h))
    have cm : ContinuousAt (fun p : E × ℝ => move v p.2 p.1) (x,a) :=
      continuousAt_fst.add (continuousAt_snd.smul
        (hvc.comp (f := (Prod.fst : E × ℝ → E)) (x := (x,a)) continuousAt_fst))
    exact cm.eventually (hb.eventually_mem (by simpa [move,hz x h] using hB h))
  let W := V ∩ (B ∩ interior {y | ∀ a ∈ Icc (0:ℝ) 1, move v a y ∈ B})
  have hW : IsOpen W := ho.inter (hb.inter isOpen_interior)
  have hw : K ⊆ W := fun x h => ⟨hv h,hB h,mem_interior_iff_mem_nhds.mpr (hcont _ h)⟩
  have hP (y) (h : y ∈ W) (a) (ha : a ∈ Icc (0:ℝ) 1) :
      protectedFaces l f y (move v a y) := by
    refine ⟨move_faces l (hc _ h.1) ha,?_⟩
    rintro (e|e)
    · simp [move,v,e]
    have hn : move v a y ∈ B := interior_subset h.2.2 a ha
    have eq : T (a,y) = T (a,move v a y) :=
      Prod.ext rfl (show move v a y = move v a y + a • v (move v a y) by
        rw [show v (move v a y) = 0 from sub_eq_zero.mpr e,smul_zero,add_zero])
    exact congrArg Prod.snd (iA (sub ⟨hy ha,h.2.1⟩) (sub ⟨hy ha,hn⟩) eq)
  obtain ⟨H,hH,hI,hU,he,hg⟩ := extend_move hk hu hs (protected_equiv l f)
    hW hw (hd'.mono inter_subset_left) hz hP hinj
  exact ⟨H,hH,hI,hU,fun x => (he x).1,fun x h => ((he x).2 (.inl h)).symm,
    fun x h => (hg x h).mono fun y hy => by simpa [v] using hy⟩
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Patching
