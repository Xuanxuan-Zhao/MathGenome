import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_SUBMEAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LogPSH
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open InnerProductSpace Filter Topology Metric Laplacian Complex
open scoped ComplexConjugate
namespace FourVolumes.AN05

theorem leviLog : Specs.leviLog := logPSH
variable {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ} {z : Cn n}

private abbrev Hess (u : Cn n → ℝ) (z : Cn n) := fderiv ℝ (fderiv ℝ u) z

private def traceH (u : Cn n → ℝ) (z v : Cn n) :=
  Hess u z v v + Hess u z (I • v) (I • v)

private lemma barDeriv (h : ContDiffAt ℝ 2 u z) (x : Cn n) (k : Fin n) :
    lineDeriv ℝ (partialZBar k (fun w => (u w : ℂ))) z x =
      ((Hess u z x (Pi.single k 1) : ℂ) + I * Hess u z x (Pi.single k I)) / 2 := by
  let l := fun t : ℝ => z + t • x
  have hl : HasDerivAt l x 0 := by
    simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add z
  have h0 : l 0 = z := by simp [l]
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  have hh (y : Cn n) : HasDerivAt
      (fun t => lineDeriv ℝ (fun w => (u w : ℂ)) (l t) y)
      (Hess u z x y : ℂ) 0 := by
    have hd' : HasFDerivAt (fderiv ℝ u) (Hess u z) (l 0) := h0.symm ▸ hd
    have hd'' := (hd'.comp_hasDerivAt 0 hl).clm_apply (hasDerivAt_const (0 : ℝ) y)
    have he : HasDerivAt (fun t => fderiv ℝ u (l t) y) (Hess u z x y) 0 := by
      simpa only [Function.comp_apply, map_zero, add_zero] using! hd''
    apply he.ofReal_comp.congr_of_eventuallyEq
    have hc : ContDiffAt ℝ 2 u (l 0) := h0.symm ▸ h
    filter_upwards [hl.continuousAt.eventually (hc.eventually (by simp))] with t ht
    have ha : HasDerivAt (fun s : ℝ => u (l t + s • y)) (fderiv ℝ u (l t) y) 0 :=
      (ht.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt y
    exact ha.ofReal_comp.deriv
  exact (((hh (Pi.single k 1)).add ((hh (Pi.single k I)).const_mul I)).div_const 2).deriv

private def B (H : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (x y : Cn n) : ℂ :=
  ((H x y : ℂ) + I * H x (I • y)) - I * ((H (I • x) y : ℂ) + I * H (I • x) (I • y))

private lemma block (H : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (x y : Cn n) (a b : ℂ) :
    B H (a • x) (b • y) = B H x y * a * conj b := by
  have e (c : ℂ) (w : Cn n) : c • w = c.re • w + c.im • (I • w) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  unfold B
  simp only [smul_smul]
  simp only [e a x, e b y, e (I*a) x, e (I*b) y, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private lemma leviTrace (h : ContDiffAt ℝ 2 u z) (v : Cn n) :
    leviForm u z v = (traceH u z v : ℂ) / 4 := by
  let e := fun j : Fin n => (Pi.single j 1 : Cn n)
  have ei (j : Fin n) : I • e j = Pi.single j I := by
    funext k
    by_cases hk : k = j <;> simp [e, hk]
  have ev : ∑ j, v j • e j = v := by
    funext k
    simp [Finset.sum_apply, e, Pi.single_apply]
  have es : B (Hess u z) v v = ∑ j, ∑ k, B (Hess u z) (v j • e j) (v k • e k) := by
    rw [Finset.sum_comm]
    conv => lhs; rw [← ev]
    simp only [B, Finset.smul_sum, map_sum, sum_apply, ofReal_sum, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have sym : Hess u z v (I • v) = Hess u z (I • v) v :=
    h.isSymmSndFDerivAt (by simp) _ _
  have diag : B (Hess u z) v v = (traceH u z v : ℂ) := by
    unfold B traceH
    rw [sym]
    apply Complex.ext <;> simp
  rw [← diag, es, leviForm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [block, partialZ, partialX, partialY, barDeriv h, barDeriv h, B, ei, ei]
  unfold e
  ring

private lemma secondRay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v = deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  let p := fun t : ℝ => x + t • v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
  have e : p 0 = x := by simp [p]
  have h' : ContDiffAt ℝ 2 f (p 0) := e.symm ▸ h
  have eq : deriv (f ∘ p) =ᶠ[𝓝 0] fun t => fderiv ℝ f (p t) v := by
    filter_upwards [(hp 0).continuousAt.eventually (h'.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hp t)).deriv
  have d := ((h'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  change _ = deriv (deriv (f ∘ p)) 0
  rw [eq.deriv_eq]
  simpa only [Function.comp_apply, e, map_zero, add_zero] using!
    ((d.comp_hasDerivAt 0 (hp 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv.symm

private lemma lineLap (a v : Cn n) (t : ℂ) (h : ContDiffAt ℝ 2 u (a + t • v)) :
    Δ (fun s : ℂ => u (a + s • v)) t = traceH u (a + t • v) v := by
  have hl : ContDiffAt ℝ 2 (fun s : ℂ => a + s • v) t := by fun_prop
  have hc := h.comp t hl
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, traceH, Hess]
  change fderiv ℝ (fderiv ℝ (u ∘ fun s : ℂ => a + s • v)) t 1 1 + fderiv ℝ (fderiv ℝ (u ∘ fun s : ℂ => a + s • v)) t I I = _
  rw [secondRay hc, secondRay hc, secondRay h, secondRay h]
  simp [add_smul, mul_smul, add_assoc]

private lemma traceCriterion (ho : IsOpen D) (hu : ContDiffOn ℝ 2 u D) :
    IsPlurisubharmonicOn D (fun z => (u z : EReal)) ↔
    ∀ z ∈ D, ∀ v, v ≠ 0 → 0 ≤ traceH u z v := by
  have test (a v : Cn n) (t : ℂ) :=
    let L := fun s : ℂ => a + s • v
    have hl : ContDiff ℝ 2 L := by unfold L; fun_prop
    subharmonic_iff_laplacian_nonneg (ho.preimage hl.continuous).connectedComponentIn
      (hu.comp hl.contDiffOn (connectedComponentIn_subset (L ⁻¹' D) t))
  constructor
  · intro hp a ha v hv
    have ht : a + (0 : ℂ) • v ∈ D := by simpa
    have hn := (test a v 0).mp (hp.2.2 a v hv 0 ht) 0 (mem_connectedComponentIn ht)
    change 0 ≤ Δ (fun s : ℂ => u (a + s • v)) 0 at hn
    rw [lineLap a v 0 (hu.contDiffAt (ho.mem_nhds ht))] at hn
    simpa using hn
  · intro ht
    refine ⟨ho, ⟨(continuous_coe_real_ereal.comp_continuousOn hu.continuousOn).upperSemicontinuousOn,
      fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
    intro a v hv L t _
    apply (test a v t).mpr
    intro s hs
    have hd : a + s • v ∈ D := connectedComponentIn_subset (L ⁻¹' D) t hs
    change 0 ≤ Δ (fun r : ℂ => u (a + r • v)) s
    rw [lineLap _ _ _ (hu.contDiffAt (ho.mem_nhds hd))]
    exact ht _ hd v hv

theorem smoothLevi : Specs.smoothLevi := by
  intro n D u ho hu
  rw [traceCriterion ho hu]
  constructor
  · intro h z hz v
    rw [leviTrace (hu.contDiffAt (ho.mem_nhds hz))]
    by_cases hv : v = 0
    · simp [hv, traceH]
    simp [h z hz v hv, div_nonneg]
  · intro h z hz v _
    have hh := (h z hz v).2
    rw [leviTrace (hu.contDiffAt (ho.mem_nhds hz))] at hh
    norm_num [Complex.div_re] at hh
    linarith

private def Q (v : Cn n) := euclideanLength v ^ 2

private lemma Qsum (v : Cn n) : Q v = ∑ j, ‖v j‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

private lemma Qsmooth : ContDiff ℝ 2 (Q (n := n)) := by
  have he : Q (n := n) = fun v => ∑ j, ((v j).re ^ 2 + (v j).im ^ 2) := by
    funext v
    rw [Qsum]
    exact Finset.sum_congr rfl fun j _ => by linarith [sq_norm_sub_sq_re (v j)]
  rw [he]
  apply ContDiff.sum
  intro j _
  exact ((reCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)).pow 2).add
    ((imCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)).pow 2)

private lemma Qpos (v : Cn n) (hv : v ≠ 0) : 0 < Q v := by
  rw [Qsum]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hj) _⟩

private lemma Qsecond (z v : Cn n) : Hess Q z v v = 2 * Q v := by
  let b := 2 * ∑ j, ((z j).re * (v j).re + (z j).im * (v j).im)
  have he : (fun t : ℝ => Q (z + t • v)) = fun t => Q z + t*b + t^2 * Q v := by
    funext t
    simp only [Qsum, b, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold Hess
  rw [secondRay Qsmooth.contDiffAt, he]
  have hd : deriv (fun t : ℝ => Q z + t*b + t^2 * Q v) = fun t => b + 2*t*Q v := by
    funext t
    simpa using! ((((hasDerivAt_id' t).mul_const b).const_add (Q z)).add
      (((hasDerivAt_id' t).pow 2).mul_const (Q v))).deriv
  rw [hd]
  simp

private lemma perturb (h : ContDiffAt ℝ 2 u z) (c : ℝ) (v : Cn n) :
    traceH (u - c • Q) z v = traceH u z v - c * (4 * Q v) := by
  have hd : ContDiff ℝ 2 (c • Q (n := n)) := contDiff_const.smul Qsmooth
  have e (w : Cn n) : Hess (u - c • Q) z w w = Hess u z w w - c * (2 * Q w) := by
    have hh := iteratedFDeriv_sub_apply h hd.contDiffAt
    rw [iteratedFDeriv_const_smul_apply Qsmooth.contDiffAt] at hh
    rw [← Qsecond z w]
    simpa [iteratedFDeriv_two_apply, Hess] using! congrArg (fun F => F ![w,w]) hh
  have hi : Q (I • v) = Q v := by simp [Qsum]
  unfold traceH
  rw [e, e, hi]
  ring

private lemma scaleTrace (u : Cn n → ℝ) (z v : Cn n) (r : ℝ) :
    traceH u z (r • v) = r^2 * traceH u z v := by
  rw [traceH, smul_comm I r, traceH]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

private lemma localBound (h : ContDiffAt ℝ 2 u z)
    (hp : ∀ v, v ≠ 0 → 0 < traceH u z v) :
    ∃ U ∈ 𝓝 z, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, ∀ v, v ≠ 0 →
      0 < traceH u x v - c * (4 * Q v) := by
  let F := fun p : (Cn n × ℝ) × Cn n => traceH u p.1.1 p.2 - p.1.2 * (4 * Q p.2)
  have hc := ((h.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  have he : ({(z, (0 : ℝ))} : Set (Cn n × ℝ)) ×ˢ sphere (0 : Cn n) 1 ⊆
      interior {p | 0 < F p} := by
    rintro ⟨p,v⟩ ⟨(rfl : p = (z,0)), hv⟩
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    have hf : ContinuousAt F ((z,0),v) := by
      have ha : ContinuousAt (fun p : (Cn n × ℝ) × Cn n => Hess u p.1.1) ((z,0),v) :=
        hc.comp (continuousAt_fst.fst)
      have hb : ContinuousAt (fun p : (Cn n × ℝ) × Cn n => I • p.2) ((z,0),v) := by fun_prop
      exact (((ha.clm_apply continuousAt_snd).clm_apply continuousAt_snd).add
        ((ha.clm_apply hb).clm_apply hb)).sub (continuousAt_fst.snd.mul
          (continuousAt_const.mul (Qsmooth.continuous.continuousAt.comp continuousAt_snd)))
    exact mem_interior_iff_mem_nhds.mpr (hf.eventually (lt_mem_nhds (by simpa [F] using hp v hn)))
  obtain ⟨A,B,hA,_,hz,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior he
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hA.mem_nhds (hz (Set.mem_singleton _)))
  obtain ⟨c,hcV,hc0⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hV) (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))
  refine ⟨U,hU,c,hc0,?_⟩
  intro x hx v hv
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hs : r • v ∈ sphere (0 : Cn n) 1 := by
    simp [norm_smul, r, norm_ne_zero_iff.mpr hv]
  have ht : 0 < traceH u x (r • v) - c * (4 * Q (r • v)) :=
    interior_subset (s := {p | 0 < F p}) (hAB (show ((x,c),r • v) ∈ A ×ˢ B from ⟨hUV ⟨hx,hcV⟩,hB hs⟩))
  have eq : Q (r • v) = r^2 * Q v := by
    simp [Qsum, Finset.mul_sum, mul_pow]
  rw [scaleTrace, eq] at ht
  apply pos_of_mul_pos_right _ (sq_nonneg r)
  linarith

private lemma perturbedCriterion (ho : IsOpen D) (hu : ContDiffOn ℝ 2 u D) (c : ℝ) :
    IsPlurisubharmonicOn D (fun w => (u w : EReal) - ((c * euclideanLength w ^ 2 : ℝ) : EReal)) ↔
    ∀ z ∈ D, ∀ v, v ≠ 0 → 0 ≤ traceH u z v - c * (4 * Q v) := by
  have hd : ContDiff ℝ 2 (c • Q (n := n)) := contDiff_const.smul Qsmooth
  simp only [← EReal.coe_sub]
  change IsPlurisubharmonicOn D (fun w => (((u - c • (Q (n := n)) : Cn n → ℝ) w : ℝ) : EReal)) ↔ _
  refine (traceCriterion (u := u - c • (Q (n := n))) ho (hu.sub hd.contDiffOn)).trans ?_
  exact forall_congr' fun z => forall_congr' fun hz => forall_congr' fun v =>
    forall_congr' fun _ => by rw [perturb (hu.contDiffAt (ho.mem_nhds hz))]

theorem strictLevi : Specs.strictLevi := by
  intro n D u ho hu
  constructor
  · intro hp z hz v hv
    obtain ⟨U,hzU,hU,hUD,c,hc,hp'⟩ := hp.2 z hz
    have hn := (perturbedCriterion hU (hu.mono hUD) c).mp hp' z hzU v hv
    have ht := lt_of_lt_of_le (mul_pos hc (mul_pos (by norm_num : (0 : ℝ) < 4) (Qpos v hv)))
      (sub_nonneg.mp hn)
    rw [leviTrace (hu.contDiffAt (ho.mem_nhds hz))]
    simp [ht]
  · intro hp
    have ht (z : Cn n) (hz : z ∈ D) (v : Cn n) (hv : v ≠ 0) : 0 < traceH u z v := by
      have hh := (hp z hz v hv).2
      rw [leviTrace (hu.contDiffAt (ho.mem_nhds hz))] at hh
      norm_num at hh
      linarith
    refine ⟨(traceCriterion ho hu).mpr (fun z hz v hv => (ht z hz v hv).le), ?_⟩
    intro z hz
    obtain ⟨V,hV,c,hc,hb⟩ := localBound (hu.contDiffAt (ho.mem_nhds hz)) (ht z hz)
    obtain ⟨U,hU,hopen,hzU⟩ := _root_.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) hV)
    have hs : U ⊆ D := hU.trans Set.inter_subset_left
    exact ⟨U,hzU,hopen,hs,c,hc,(perturbedCriterion hopen (hu.mono hs) c).mpr
      (fun x hx v hv => (hb x (hU hx).2 v hv).le)⟩

end FourVolumes.AN05
