import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DStraighten
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set Filter Topology ContDiff
namespace JointTopology.Straightening
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open scoped NNReal
open Metric
set_option maxHeartbeats 300000

private lemma ambient (g : E → E) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ < 1/2) :
    ∃ D : E ≃ₜ E, (∀ x, D x = x + g x) ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm := by
  let := FiniteDimensional.complete ℝ E
  let F := fun x => x + g x
  have h : ApproximatesLinearOn F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x - y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x - y) = g x - g y by abel]
    push_cast
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hg.differentiable (by simp) z) (fun z _ => (hb z).le) (mem_univ y) (mem_univ x)
  let D := h.toHomeomorph F (by
    cases subsingleton_or_nontrivial E with
    | inl hs => exact Or.inl hs
    | inr hn =>
      right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      simp [ContinuousLinearMap.nnnorm_id]
      norm_num)
  have hs : ContDiff ℝ ∞ D := contDiff_id.add hg
  refine ⟨D, fun _ => rfl, hs, ?_⟩
  let L := fun x => ContinuousLinearMap.id ℝ E + fderiv ℝ g x
  have hi (x : E) : Function.Injective (L x).toLinearMap := by
    intro u v huv
    have hz : L x (u-v) = 0 := by rw [map_sub, sub_eq_zero]; exact huv
    change u-v + fderiv ℝ g x (u-v) = 0 at hz
    have he : fderiv ℝ g x (u-v) = -(u-v) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)
    have b := (fderiv ℝ g x).le_opNorm (u-v)
    rw [he, norm_neg] at b
    by_contra hn
    nlinarith [hb x, norm_pos_iff.mpr (sub_ne_zero.mpr hn)]
  apply D.contDiff_symm (f₀' := fun x =>
    (LinearEquiv.ofInjectiveEndo (L x).toLinearMap (hi x)).toContinuousLinearEquiv) _ hs
  intro x
  exact (hasFDerivAt_id x).add (hg.differentiable (by simp) x).hasFDerivAt

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
omit [FiniteDimensional ℝ E] in
private lemma linearBound (g : E → Y) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x : E, g p = 0 → ‖g x‖ ≤ C * ‖x-p‖ := by
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro p x h
  have b := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := max 1 M)
    (fun z _ => hg.differentiable (by simp) z) (fun z _ => (hM z).trans (le_max_right 1 M))
    (mem_univ p) (mem_univ x)
  rwa [h,sub_zero] at b

omit [FiniteDimensional ℝ E] in
private lemma bounds (g : E → Y) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x : E, g p = 0 → fderiv ℝ g p = 0 →
      ‖g x‖ ≤ C * ‖x-p‖^2 ∧ ‖fderiv ℝ g x‖ ≤ C * ‖x-p‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨C,hp,H⟩ := linearBound _ hd (hc.fderiv ℝ)
  refine ⟨C,hp,?_⟩
  intro p x h0 h1
  have b := fun y => H p y h1
  refine ⟨?_, b x⟩
  rw [sq, ← mul_assoc, ← sub_zero (g x), ← h0]
  refine (convex_closedBall p ‖x-p‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := C * ‖x-p‖) (x := p) (y := x)
    (fun z _ => hg.differentiable (by simp) z) ?_ ?_ ?_
  · intro z hz
    exact (b z).trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz) hp.le)
  · exact mem_closedBall_self (norm_nonneg _)
  · simp [mem_closedBall,dist_eq_norm]

omit [FiniteDimensional ℝ E] in
private lemma along (P : E →L[ℝ] E) (g : E → Y) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, g (P x) = 0) (x v : E) : fderiv ℝ g (P x) (P v) = 0 := by
  have e := ((hg.differentiable (by simp) (P x)).hasFDerivAt.comp x P.hasFDerivAt)
  rw [show g ∘ P = fun _ => (0 : Y) from funext h] at e
  exact DFunLike.congr_fun (e.unique (hasFDerivAt_const (0 : Y) x)) v

omit [FiniteDimensional ℝ E] in
private lemma baseBounds (P : E →L[ℝ] E) (g : E → E) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hz : ∀ x, fderiv ℝ g (P x) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖(fderiv ℝ g x).comp P‖ ≤ C * ‖x-P x‖^2 := by
  let A := (ContinuousLinearMap.compL ℝ E E E).flip P
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨C,hC,b⟩ := bounds (A ∘ fderiv ℝ g) (A.contDiff.comp hd)
    ((hc.fderiv ℝ).comp_left (map_zero A))
  refine ⟨C,hC,fun x => (b (P x) x (by simp [hz]) ?_).1⟩
  rw [(A.hasFDerivAt.comp (P x) (hd.differentiable (by simp) (P x)).hasFDerivAt).fderiv]
  ext v w
  change fderiv ℝ (fderiv ℝ g) (P x) v (P w) = 0
  rw [hg.contDiffAt.isSymmSndFDerivAt (by simp) v (P w), along P _ hd hz x w]
  rfl

private lemma cutoff {K W : Set E} (hk : IsCompact K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ (η : E → ℝ) (V : Set E), ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
    HasCompactSupport η ∧ tsupport η ⊆ W ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∀ x ∈ V, η x = 1 := by
  obtain ⟨L,hl,hkl,hlw⟩ := exists_compact_between hk hw hs
  obtain ⟨T,ht,hkt,htl⟩ := exists_compact_between hk isOpen_interior hkl
  obtain ⟨η,hη,hr,hsupp,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior ht.isClosed htl
  have hsub : tsupport η ⊆ L := by
    unfold tsupport
    rw [hsupp]
    exact closure_minimal interior_subset hl.isClosed
  exact ⟨η,interior T,hη,fun x => hr (mem_range_self x),
    hl.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hlw,isOpen_interior,hkt,
    interior_subset.trans (htl.trans (interior_subset.trans hlw)),fun x hx => (he x).mp (interior_subset hx)⟩

private lemma scaled (Q : E →L[ℝ] E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x, b x ∈ Icc 0 1) ∧ (∀ x, ‖Q x‖ ≤ r → b x = 1) ∧
      (∀ x, 2*r < ‖Q x‖ → b =ᶠ[𝓝 x] 0) ∧ ∀ x, ‖fderiv ℝ b x‖ ≤ M / r := by
  obtain ⟨b,V,hb,hr,hc,hs,_,hk,_,he⟩ := cutoff (isCompact_closedBall (0 : E) 1)
    (isOpen_ball (x := (0 : E)) (ε := 2)) (closedBall_subset_ball (by norm_num))
  obtain ⟨m,hm⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  have h0 := (norm_nonneg _).trans (hm 0)
  refine ⟨m * ‖Q‖, by positivity, ?_⟩
  intro r h
  let T := r⁻¹ • Q
  have hn (x : E) : ‖T x‖ = ‖Q x‖ / r := by
    simp [T,norm_smul, Real.norm_eq_abs, abs_of_pos h,div_eq_mul_inv,mul_comm]
  refine ⟨b ∘ T, hb.comp T.contDiff, fun x => hr _, ?_, ?_, ?_⟩
  · intro x hx
    exact he _ (hk (by simpa [mem_closedBall,hn, div_le_iff₀ h] using hx : T x ∈ closedBall 0 1))
  · intro x hx
    have ht : T x ∉ tsupport b := fun hh => by
      have := hs hh
      simp [mem_ball,hn,div_lt_iff₀ h] at this
      linarith
    exact (notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto (T.continuous.tendsto x)
  · intro x
    rw [((hb.differentiable (by simp) (T x)).hasFDerivAt.comp x T.hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg T)).trans ?_
    simp only [T,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h]
    exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
private lemma extend (P : E →L[ℝ] E) (hp : ∀ x, P (P x) = P x) (W : Set E)
    (hw : IsOpen W) (f : E → E) (hf : ContDiffOn ℝ ∞ f W)
    (hz : ∀ x ∈ W, P x = x → f x = 0 ∧ ∀ v, P v = 0 → fderiv ℝ f x v = 0)
    (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ W) :
    ContDiff ℝ ∞ (η • f) ∧ ∀ x, (η • f) (P x) = 0 ∧ fderiv ℝ (η • f) (P x) = 0 := by
  have off (x : E) (h : x ∉ W) : η • f =ᶠ[𝓝 x] fun _ => (0 : E) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) h)] with y hy
    simp [hy]
  have hg : ContDiff ℝ ∞ (η • f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ W
    · exact hη.contDiffAt.smul (hf.contDiffAt (hw.mem_nhds h))
    · exact contDiffAt_const.congr_of_eventuallyEq (off x h)
  have zero (x : E) : (η • f) (P x) = 0 := by
    by_cases h : P x ∈ W
    · simp [(hz _ h (hp x)).1]
    · exact (off _ h).eq_of_nhds
  refine ⟨hg,fun x => ⟨zero x,?_⟩⟩
  by_cases h : P x ∈ W
  · ext v
    have he := along P _ hg zero x v
    have hv := (hz _ h (hp x)).2 (v-P v) (by rw [map_sub,hp,sub_self])
    have hu : fderiv ℝ (η • f) (P x) (v-P v) = 0 := by
      rw [((hη.differentiable (by simp) (P x)).hasFDerivAt.smul
        ((hf.contDiffAt (hw.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt).fderiv]
      simp [hv,(hz _ h (hp x)).1]
    rwa [map_sub,he,sub_zero] at hu
  · rw [(off _ h).fderiv_eq, fderiv_fun_const,Pi.zero_apply]

omit [FiniteDimensional ℝ E] in
private lemma small (Q : E →L[ℝ] E) (g : E → E) (hg : ContDiff ℝ ∞ g)
    (C : ℝ) (hc : 0 < C) (h : ∀ x, ‖g x‖ ≤ C * ‖Q x‖^2 ∧ ‖fderiv ℝ g x‖ ≤ C * ‖Q x‖)
    (a M r : ℝ) (hm : 0 ≤ M) (hr : 0 < r)
    (hs : ‖a‖ * (2*C + 4*M*C) * r < 1/2)
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) (hv : ∀ x, b x ∈ Icc 0 1)
    (ho : ∀ x, 2*r < ‖Q x‖ → b =ᶠ[𝓝 x] 0) (hd : ∀ x, ‖fderiv ℝ b x‖ ≤ M / r) :
    ∀ x, ‖fderiv ℝ (a • (b • g)) x‖ < 1/2 := by
  intro x
  by_cases hx : ‖Q x‖ ≤ 2*r
  · have hb1 : ‖b x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hv x).1]; exact (hv x).2
    have hu : ‖fderiv ℝ (b • g) x‖ ≤ (2*C + 4*M*C)*r := by
      rw [((hb.differentiable (by simp) x).hasFDerivAt.smul
        (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      calc
        _ ≤ 1 * (C * (2*r)) + M/r * (C * (2*r)^2) := by
          gcongr
          · exact (h x).2.trans (by gcongr)
          · exact hd x
          · exact (h x).1.trans (by gcongr)
        _ = _ := by field_simp; ring
    have hdg : DifferentiableAt ℝ (b • g) x := (hb.smul hg).differentiable (by simp) x
    rw [(hdg.hasFDerivAt.const_smul a).fderiv,norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (norm_nonneg a)) (by rwa [← mul_assoc])
  · have he : a • (b • g) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      filter_upwards [ho x (lt_of_not_ge hx)] with y hy
      simp [hy]
    rw [he.fderiv_eq, fderiv_fun_const,Pi.zero_apply,norm_zero]
    norm_num

theorem straighten : straightenType := by
  intro X _ _ _ P hp K W hk hw hkw _ f hf hz a
  obtain ⟨η,V,hη,hηr,hηc,hηs,hv,hkv,hvw,hηv⟩ := cutoff hk hw hkw
  let g := η • f
  obtain ⟨hg,hz'⟩ := extend P hp W hw f hf hz η hη hηs
  have hgc : HasCompactSupport g := hηc.smul_right
  obtain ⟨C,hc,hb⟩ := bounds g hg hgc
  obtain ⟨B,_,hb'⟩ := baseBounds P g hg hgc (fun x => (hz' x).2)
  let Q := ContinuousLinearMap.id ℝ X - P
  have H (x : X) : ‖g x‖ ≤ C * ‖Q x‖^2 ∧ ‖fderiv ℝ g x‖ ≤ C * ‖Q x‖ :=
    hb (P x) x (hz' x).1 (hz' x).2
  obtain ⟨M,hm,cut⟩ := scaled Q
  let L := ‖a‖ * (2*C + 4*M*C)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨V,max C B,(1/2)/(L+1),hv,hkv,hvw,hc.trans_le (le_max_left _ _),by positivity,?_,?_⟩
  · intro x hx
    have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [hv.mem_nhds hx] with y hy
      simp [g,hηv y hy]
    rw [← he.fderiv_eq, ← he.eq_of_nhds]
    exact ⟨(H x).1.trans (mul_le_mul_of_nonneg_right (le_max_left C B) (sq_nonneg _)),
      (H x).2.trans (mul_le_mul_of_nonneg_right (le_max_left C B) (norm_nonneg _)),
      (hb' x).trans (mul_le_mul_of_nonneg_right (le_max_right C B) (sq_nonneg _))⟩
  intro r hr hδ
  obtain ⟨b,hbs,hbr,hbe,hbo,hbd⟩ := cut r hr
  have hsmall : L * r < 1/2 := by
    have := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hδ
    linarith
  have hbound := small Q g hg C hc H a M r hm hr hsmall b hbs hbr hbo hbd
  obtain ⟨D,hD,hs,hi⟩ := ambient (a • (b • g)) (contDiff_const.smul (hbs.smul hg)) hbound
  let β := η * b
  have e : (fun y => β y • (a • f y)) = a • (b • g) := by
    funext y
    change (η y * b y) • (a • f y) = a • (b y • (η y • f y))
    simp only [smul_smul]
    rw [show η y * b y * a = a * (b y * η y) by ring]
  refine ⟨β,D,hη.mul hbs,?_,hηc.mul_right,?_,?_,?_,hs,hi,?_⟩
  · intro x
    exact ⟨mul_nonneg (hηr x).1 (hbr x).1,
      (mul_le_of_le_one_left (hbr x).1 (hηr x).2).trans (hbr x).2⟩
  · intro x hx
    constructor
    · apply hηs
      by_contra hn
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      simp [β,hy]
    · change ‖Q x‖ ≤ 2*r
      by_contra! hn
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      filter_upwards [hbo x hn] with y hy
      simp [β,hy]
  · intro x hx hn
    simp [β,hηv x hx,hbe x hn]
  · intro x
    rw [hD,← e]
  · rw [e]
    exact hbound

end JointTopology.Straightening
