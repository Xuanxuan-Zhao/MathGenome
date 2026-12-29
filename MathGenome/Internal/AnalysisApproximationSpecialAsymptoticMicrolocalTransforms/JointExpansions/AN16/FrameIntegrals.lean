import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FrameIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open Filter Set MeasureTheory JointExpansions.AN19
open scoped ContDiff Topology
namespace JointExpansions.AN16.FrameIntegrals
variable {A B D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma chain {g : D → F} {f : A → D} {x : A} {n : ℕ} {C M : ℝ}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hc : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hm : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ M ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * M ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := n) (by simp) (by simp)
  let u := interior (s ∩ f ⁻¹' interior t)
  have hu : x ∈ u := mem_interior_iff_mem_nhds.mpr
    (inter_mem hs (hf.continuousAt (interior_mem_nhds.mpr ht)))
  have sub : u ⊆ s ∩ f ⁻¹' interior t := interior_subset
  have ho : IsOpen u := isOpen_interior
  have h := norm_iteratedFDerivWithin_comp_le (n := n) (C := C) (D := M)
    (hgt.mono interior_subset) (hfs.mono (sub.trans inter_subset_left)) le_rfl
    isOpen_interior.uniqueDiffOn ho.uniqueDiffOn (fun _ hp => (sub hp).2) hu
  simp only [iteratedFDerivWithin_of_isOpen _ ho hu, iteratedFDerivWithin_of_isOpen _ isOpen_interior (show f x ∈ interior t from (sub hu).2)] at h
  exact h hc hm

private lemma growth [FiniteDimensional ℝ B] {K : Set A} (hk : IsCompact K)
    (G : A × B → D)
    (ha : ∀ (p : A × B) (y : B) (r : ℝ),
      G (p + (0,r • y)) = r • G (p + (0,y)) - (r-1) • G p)
    (hs : ∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ G (x,y)) (i : ℕ) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y, ‖iteratedFDeriv ℝ i G (x,y)‖ ≤ C * (1 + ‖y‖) := by
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_closedBall (0 : B) 1)).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ i G) (fun p hp =>
      ((hs p.1 hp.1 p.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  refine ⟨2 * |C|, fun x hx y => ?_⟩
  let r := 1 + ‖y‖
  have hr : 0 < r := by unfold r; positivity
  let u := r⁻¹ • y
  have hu : u ∈ Metric.closedBall (0 : B) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, show u = _ from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    simp [r]
  let H := fun p : A × B => G (p + (0,u))
  have hH : ContDiffAt ℝ i H (x,0) := by
    apply ContDiffAt.comp _ _ (contDiffAt_id.add contDiffAt_const)
    simpa using (hs x hx u).of_le (m := i) (by simp)
  have hG := (hs x hx 0).of_le (m := i) (by simp)
  have he : (fun p : A × B => G (p + (0,y))) = r • H - (r-1) • G := by
    funext p
    simpa [u, inv_smul_smul₀ hr.ne', smul_inv_smul₀ hr.ne', H] using ha p u r
  have h := congrArg (fun l => iteratedFDeriv ℝ i l (x,0)) he
  rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_sub_apply (f := r • H) (g := (r-1) • G)
    (hH.const_smul r) (hG.const_smul (r-1)), iteratedFDeriv_const_smul_apply,
    iteratedFDeriv_const_smul_apply] at h
  · unfold H at h
    rw [iteratedFDeriv_comp_add_right] at h
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h
    rw [h]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      show r - 1 = ‖y‖ by unfold r; ring, Real.norm_eq_abs, abs_norm]
    have h1 := (hC (x,u) ⟨hx,hu⟩).trans (le_abs_self C)
    have h2 := (hC (x,0) ⟨hx,Metric.mem_closedBall_self zero_le_one⟩).trans (le_abs_self C)
    grw [h1,h2]
    unfold r
    nlinarith [abs_nonneg C]
  all_goals assumption

private lemma uniform {P : ℕ → ℝ → Prop} (hp : ∀ i, ∃ c, P i c)
    (hm : ∀ i c d, c ≤ d → P i c → P i d) (n : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ i ≤ n, P i c := by
  choose c hc using hp
  obtain ⟨d,hd⟩ := ((finite_Iic n).image c).bddAbove
  exact ⟨max 1 d, le_max_left .., fun i hi => hm i _ _ ((hd (mem_image_of_mem c hi)).trans
    (le_max_right ..)) (hc i)⟩

private lemma pull [FiniteDimensional ℝ B] {K : Set A} (hk : IsCompact K)
    (G : A × B → D) (f : D → ℂ)
    (ha : ∀ (p : A × B) (y : B) (r : ℝ),
      G (p + (0,r • y)) = r • G (p + (0,y)) - (r-1) • G p)
    (hs : ∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ G (x,y))
    (hf : ∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ f (G (x,y)))
    (hb : ∀ i N : ℕ, ∃ C : ℝ, ∀ x ∈ K, ∀ y,
      (1 + ‖y‖)^N * ‖iteratedFDeriv ℝ i f (G (x,y))‖ ≤ C) :
    offsetSchwartzOn K (f ∘ G) := by
  refine ⟨fun x hx y => (hf x hx y).comp _ (hs x hx y), fun k N => ?_⟩
  obtain ⟨C,_,hc⟩ := uniform (fun i => hb i (N+k))
    (fun _ _ _ h h' x hx y => (h' x hx y).trans h) k
  obtain ⟨M,hM,hm⟩ := uniform (growth hk G ha hs)
    (fun _ _ _ h h' x hx y => (h' x hx y).trans (mul_le_mul_of_nonneg_right h (by positivity))) k
  refine ⟨k.factorial * C * M^k, fun x hx y => ?_⟩
  let w := 1 + ‖y‖
  have hw : 1 ≤ w := by simp [w]
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have b := chain (n := k) (C := C / w^(N+k)) (M := M*w) (hf x hx y) (hs x hx y)
    (fun i hi => (le_div_iff₀' (by positivity)).mpr (hc i hi x hx y))
    (fun i hi hi' => (hm i hi' x hx y).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hM hw) (by omega)))
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg hw'.le N)).trans ?_
  rw [mul_pow, pow_add]
  apply le_of_eq
  field_simp

private lemma glue {K : Set A} (hk : IsCompact K) {g : A × B → ℂ}
    (h : ∀ x ∈ K, ∃ S ∈ 𝓝 x, offsetSchwartzOn S g) : offsetSchwartzOn K g := by
  apply hk.induction_on (p := fun S => offsetSchwartzOn S g)
  · exact ⟨by simp, fun _ _ => ⟨0, by simp⟩⟩
  · intro s t hst ht
    refine ⟨fun x hx => ht.1 x (hst hx), fun i N => ?_⟩
    obtain ⟨c,hc⟩ := ht.2 i N
    exact ⟨c,fun x hx => hc x (hst hx)⟩
  · intro s t hs ht
    refine ⟨fun x hx => hx.elim (hs.1 x) (ht.1 x), fun i N => ?_⟩
    obtain ⟨c,hc⟩ := hs.2 i N
    obtain ⟨d,hd⟩ := ht.2 i N
    exact ⟨max c d,fun x hx y => hx.elim (fun h' => le_max_of_le_left (hc x h' y))
      (fun h' => le_max_of_le_right (hd x h' y))⟩
  · intro x hx
    obtain ⟨S,hS,hs⟩ := h x hx
    exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,hs⟩

theorem changeCover : Expected.changeCover := by
  intro A B _ _ _ _ _ _ K g hk h
  apply glue hk
  intro x hx
  obtain ⟨D,F,d₁,d₂,f₁,f₂,S,h,T,L,hh,he,hs⟩ := h x hx
  obtain ⟨W,hw,hxw,sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (he.and hs))
  have hw' := sub.trans interior_subset
  let G := fun p : A × B => (T p.1, L p.1 p.2)
  have result : offsetSchwartzOn W (h ∘ G) := by
    apply pull hw G h
    · intro p y r
      ext <;> simp [G,map_add,sub_smul,smul_add]; abel
    · exact fun a ha => (hw' ha).2
    · exact fun a ha y => hh.1 _ (hw' ha).1.1 _
    · intro i N
      obtain ⟨c,hc⟩ := hh.2 i N
      exact ⟨c,fun a ha y => by
        simpa only [(hw' ha).1.2.1 y,G] using hc _ (hw' ha).1.1 (L a y)⟩
  have eq (a) (ha : a ∈ interior W) (y : B) : g =ᶠ[𝓝 (a,y)] h ∘ G := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ha)]
      with p hp using (hw' hp).1.2.2 p.2
  refine ⟨interior W,isOpen_interior.mem_nhds hxw,
    fun a ha y => (result.1 a (interior_subset ha) y).congr_of_eventuallyEq (eq a ha y), ?_⟩
  intro i N
  obtain ⟨c,hc⟩ := result.2 i N
  refine ⟨c,fun b hb y => ?_⟩
  rw [((eq b hb y).iteratedFDeriv ℝ i).self_of_nhds]
  exact hc b (interior_subset hb) y


variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

private def Rapid (S : Set A) (g : A × B × Z → F) : Prop :=
  (∀ a ∈ S, ∀ w, ContDiffAt ℝ ∞ g (a,w)) ∧
  ∀ k N M : ℕ, ∃ C : ℝ, ∀ a ∈ S, ∀ y z,
    (1 + ‖y‖)^N * (1 + ‖z‖)^M * ‖iteratedFDeriv ℝ k g (a,y,z)‖ ≤ C

variable {S : Set A} {g : A × B × Z → F}

private lemma major (hg : Rapid S g) (N : ℕ) :
    ∃ d : Z → ℝ, Integrable d ∧ ∀ a ∈ S, ∀ y z,
      (1+‖y‖)^N * ‖g (a,y,z)‖ ≤ d z := by
  let m := Module.finrank ℝ Z + 1
  obtain ⟨C,hc⟩ := hg.2 0 N m
  refine ⟨_, (integrable_one_add_norm (μ := (volume : Measure Z)) (r := m)
    (by simp [m])).const_mul C, fun a ha y z => ?_⟩
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖), Real.rpow_natCast, ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  simpa only [norm_iteratedFDeriv_zero] using hc a ha y z

private def incl (A B Z : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    A × B →L[ℝ] A × B × Z :=
  (ContinuousLinearMap.fst ℝ A B).prod ((ContinuousLinearMap.snd ℝ A B).prod 0)

private def partialD (g : A × B × Z → F) : A × B × Z → A × B →L[ℝ] F :=
  ((ContinuousLinearMap.compL ℝ (A × B) (A × B × Z) F).flip (incl A B Z)) ∘ fderiv ℝ g

section
omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma rapid_post (hg : Rapid S g) (L : F →L[ℝ] D) :
    Rapid S (L ∘ g) := by
  refine ⟨fun a ha w => L.contDiff.contDiffAt.comp _ (hg.1 a ha w), fun k N M => ?_⟩
  obtain ⟨C,hc⟩ := hg.2 k N M
  refine ⟨‖L‖ * C, fun a ha y z => ?_⟩
  have hb := L.norm_iteratedFDeriv_comp_left (n := k) (hg.1 a ha (y,z)) (by simp)
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc a ha y z) (norm_nonneg _)

private lemma rapid_diff (hg : Rapid S g) : Rapid S (fderiv ℝ g) := by
  refine ⟨fun a ha w => (hg.1 a ha w).fderiv_right (by simp), fun k N M => ?_⟩
  simp only [norm_iteratedFDeriv_fderiv]
  exact hg.2 (k+1) N M

private lemma rapid_partial (hg : Rapid S g) : Rapid S (partialD g) :=
  rapid_post (D := A × B →L[ℝ] F) (rapid_diff hg)
    ((ContinuousLinearMap.compL ℝ (A × B) (A × B × Z) F).flip (incl A B Z))

end

private def avg (g : A × B × Z → F) (p : A × B) := ∫ z, g (p.1,p.2,z)

private lemma section_meas (hg : Rapid S g) (p : A × B) (hp : p.1 ∈ S) :
    AEStronglyMeasurable (fun z => g (p.1,p.2,z)) volume := by
  apply Continuous.aestronglyMeasurable
  exact continuous_iff_continuousAt.mpr fun z =>
    (hg.1 p.1 hp (p.2,z)).continuousAt.comp (f := fun t : Z => (p.1,p.2,t))
      (show ContinuousAt (fun t : Z => (p.1,p.2,t)) z by fun_prop)

private lemma avg_deriv (ho : IsOpen S) (hg : Rapid S g) (p : A × B) (hp : p.1 ∈ S) :
    HasFDerivAt (avg g) (avg (partialD g) p) p := by
  obtain ⟨b,hb,h⟩ := major hg 0
  obtain ⟨d,hd,h'⟩ := major (rapid_partial hg) 0
  simp only [pow_zero,one_mul] at h h'
  have hn : Prod.fst ⁻¹' S ∈ 𝓝 p := continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hp)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q : A × B => fun z => g (q.1,q.2,z))
    (F' := fun q : A × B => fun z => partialD g (q.1,q.2,z))
    hn (eventually_of_mem hn fun q hq => section_meas hg q hq)
    (hb.mono' (section_meas hg p hp) (Eventually.of_forall (h _ hp p.2)))
    (section_meas (rapid_partial hg) p hp)
    (Eventually.of_forall fun z q hq => h' _ hq q.2 z) hd
  refine Eventually.of_forall fun z q hq => ?_
  have hi : HasFDerivAt (fun r : A × B => (r.1,r.2,z)) (incl A B Z) q :=
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z q))
  exact ((hg.1 q.1 hq (q.2,z)).differentiableAt (by simp)).hasFDerivAt.comp q hi

private lemma avg_est (ho : IsOpen S) (hg : Rapid S g) (k : ℕ) :
    (∀ a ∈ S, ∀ y, ContDiffAt ℝ k (avg g) (a,y)) ∧
    ∀ N : ℕ, ∃ C : ℝ, ∀ a ∈ S, ∀ y,
      (1+‖y‖)^N * ‖iteratedFDeriv ℝ k (avg g) (a,y)‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    constructor
    · intro a ha y
      rw [Nat.cast_zero,contDiffAt_zero]
      exact ⟨Prod.fst ⁻¹' S, continuousAt_fst.preimage_mem_nhds (ho.mem_nhds ha),
        fun p hp => (avg_deriv ho hg p hp).continuousAt.continuousWithinAt⟩
    · intro N
      obtain ⟨d,hd,h⟩ := major hg N
      refine ⟨∫ z, d z, fun a ha y => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      unfold avg
      have hn : ‖(1+‖y‖)^N‖ = (1+‖y‖)^N := Real.norm_of_nonneg (by positivity)
      have b := norm_integral_le_of_norm_le (f := fun z => (1+‖y‖)^N • g (a,y,z)) hd
        (Eventually.of_forall fun z => by rw [norm_smul,hn]; exact h a ha y z)
      rwa [integral_smul,norm_smul,hn] at b
  | succ k ih =>
    obtain ⟨hs,hb⟩ := ih (rapid_partial hg)
    constructor
    · intro a ha y
      rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨avg (partialD g), ⟨Prod.fst ⁻¹' S,
        continuousAt_fst.preimage_mem_nhds (ho.mem_nhds ha),avg_deriv ho hg⟩,hs a ha y⟩
    · intro N
      obtain ⟨C,hc⟩ := hb N
      refine ⟨C, fun a ha y => ?_⟩
      have eq : fderiv ℝ (avg g) =ᶠ[𝓝 (a,y)] avg (partialD g) :=
        eventually_of_mem (continuousAt_fst.preimage_mem_nhds (ho.mem_nhds ha))
          fun p hp => (avg_deriv ho hg p hp).fderiv
      rw [← norm_iteratedFDeriv_fderiv, (eq.iteratedFDeriv ℝ k).self_of_nhds]
      exact hc a ha y

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- In a fixed orthogonal splitting followed by an orthogonal motion,
the images of the two coordinate injections are orthogonal isometries. -/
lemma splitting_bound {n : ℕ} (Q : B × Z →L[ℝ] E n)
    (hy : ∀ y, ‖Q (y,0)‖ = ‖y‖) (hz : ∀ z, ‖Q (0,z)‖ = ‖z‖)
    (ho : ∀ y z, inner ℝ (Q (y,0)) (Q (0,z)) = 0) (w : B × Z) :
    ‖w‖ ≤ ‖Q w‖ := by
  obtain ⟨y,z⟩ := w
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (ho y z)
  rw [← map_add, Prod.mk_add_mk,add_zero,zero_add,hy,hz] at h
  rw [Prod.norm_def]
  apply max_le <;> nlinarith [norm_nonneg (Q (y,z)),sq_nonneg ‖y‖,sq_nonneg ‖z‖]

theorem integrate : Expected.integrate := by
  intro A B Z _ _ _ _ _ _ _ _ _ _ _ n K Q f hk h
  obtain ⟨W,hw,hkw,sub⟩ := exists_compact_between hk isOpen_interior
    (fun a ha => mem_interior_iff_mem_nhds.mpr (h a ha))
  have hw' := sub.trans interior_subset
  let G := fun p : A × B × Z => Q p.1 p.2
  have hp : offsetSchwartzOn W (f ∘ G) := by
    apply pull hw G f
    · intro p y r
      simp [G, map_add,sub_smul,smul_add]
      abel
    · exact fun a ha w => (hw' ha w).2
    · exact fun _ _ _ => (f.smooth ⊤).contDiffAt
    · intro i N
      have b := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,i))
        (k := N) (n := i) le_rfl le_rfl f
      refine ⟨_,fun a ha w => le_trans ?_ (b (G (a,w)))⟩
      gcongr
      exact (hw' ha w).1
  have hr : Rapid (interior W) (f ∘ G) := by
    refine ⟨fun a ha => hp.1 a (interior_subset ha),fun k N M => ?_⟩
    obtain ⟨C,hc⟩ := hp.2 k (N+M)
    refine ⟨C,fun a ha y z => le_trans ?_ (hc a (interior_subset ha) (y,z))⟩
    rw [pow_add]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨⟨fun a ha y => contDiffAt_infty.mpr fun k =>
    (avg_est isOpen_interior hr k).1 a (hkw ha) y,fun k N => ?_⟩,fun k N M => ?_⟩
  · obtain ⟨C,hc⟩ := (avg_est isOpen_interior hr k).2 N
    exact ⟨C,fun a ha => hc a (hkw ha)⟩
  · obtain ⟨C,hc⟩ := hr.2 k N M
    exact ⟨C,fun a ha => hc a (hkw ha)⟩

end JointExpansions.AN16.FrameIntegrals
