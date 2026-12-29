import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.SpectralBound
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Stability
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_02

open Set Matrix D13Unified Filter
open scoped Matrix.Norms.Operator Topology ENat
namespace FourVolumes.EQ02.C05_02
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [RCLike K] {n : ℕ}

private def op : Mat K n ≃L[K] (V K n →L[K] V K n) :=
  (toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private def coord : V K n ≃L[ℝ] (Fin n → K) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private abbrev field (A : Mat K n) : ℝ → V K n → V K n := fun _ => toEuclideanLin A
private abbrev half : TimeInterval := ⟨Ici 0, nonempty_Ici, ordConnected_Ici⟩
private lemma halfNT : (Ici (0 : ℝ)).Nontrivial := ⟨0, by simp, 1, by norm_num, by norm_num⟩
private def flow (A : Mat K n) (s : ℝ) (v : V K n) (t : ℝ) :=
  coord.symm (evolution half (fun _ => A) t s *ᵥ coord v)

variable (A : Mat K n) {s : ℝ}

private lemma formula (hs : 0 ≤ s) (v : V K n) {t : ℝ} (ht : 0 ≤ t) :
    flow A s v t = op (linearExponential A (t-s)) v := by
  unfold flow
  rw [C04_07.constant half A s hs t ht]
  rfl

private lemma globalFlow (hs : 0 ≤ s) (v : V K n) :
    MaximalClassicalSolution (domain K n) (field A) (Ici 0) (flow A s v) ∧
      flow A s v s = v := by
  have h := (C04_02.transport half (fun _ => A) (halfNT) continuousOn_const s hs).2.2.1
    (coord v)
  have hc : ContinuousOn (flow A s v) (Ici 0) :=
    coord.symm.continuous.comp_continuousOn h.1.1.continuousOn
  refine ⟨⟨⟨⟨ordConnected_Ici, halfNT⟩, fun t ht => ⟨ht,trivial⟩, hc,
    (toEuclideanLin A).continuous_of_finiteDimensional.comp_continuousOn hc, ?_⟩,
    fun J y hy _ t ht => (hy.2.1 t ht).1⟩, ?_⟩
  · intro t ht
    have d := h.1.2 t ht
    simp only [Pi.zero_apply, add_zero] at d
    exact coord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t d
  · unfold flow
    exact (congrArg coord.symm h.2.2).trans (coord.symm_apply_apply v)

private lemma maximal (hs : 0 ≤ s) {I : Set ℝ} {x : ℝ → V K n}
    (h : MaximalClassicalSolution (domain K n) (field A) I x) (hi : s ∈ I) :
    Ici s ⊆ I ∧ ∀ t ≥ s, x t = op (linearExponential A (t-s)) (x s) := by
  have sub : I ⊆ Ici 0 := fun t ht => (h.1.2.1 t ht).1
  obtain ⟨hg, he⟩ := globalFlow A hs (x s)
  let J : TimeInterval := ⟨I, ⟨s,hi⟩, h.1.1.1⟩
  obtain ⟨_,_,_,_,hu,_⟩ := Ch07.VariationConstants.variation_of_constants K n J
    (fun _ => A) 0 s (coord (x s)) hi continuousOn_const continuousOn_const
  have unique (y : ℝ → V K n) (hy : ContinuousOn y I) (e : y s = x s)
      (d : ∀ t ∈ I, HasDerivWithinAt y (field A t (y t)) I t) :=
    hu (coord ∘ y) (coord.continuous.comp_continuousOn hy) (congrArg coord e)
      (fun t ht => by
        simp only [Pi.zero_apply, add_zero]
        exact coord.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (d t ht))
  have eq : EqOn (flow A s (x s)) x I := fun t ht => coord.injective
    (((unique _ (hg.1.2.2.1.mono sub) he
      (fun u hu' => (hg.1.2.2.2.2 u (sub hu')).mono sub)) ht).trans
      ((unique x h.1.2.2.1 rfl h.1.2.2.2.2) ht).symm)
  have inc := h.2 _ _ hg.1 ⟨sub,eq⟩
  exact ⟨(Ici_subset_Ici.mpr hs).trans inc, fun t ht =>
    (eq (inc (hs.trans ht))).symm.trans (formula A hs _ (hs.trans ht))⟩

private lemma shift (a : ℝ) :
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (a*t) * ‖linearExponential A t‖ ≤ C) ↔
      test A a := by
  let B := (a : ℂ) • (1 : Mat ℂ n) + complexMatrix A
  have e (t : ℝ) : Real.exp (a*t) * ‖linearExponential A t‖ = ‖linearExponential B t‖ := by
    rw [SpectralBound.norm_complex_exp A]
    change _ = ‖Ch07.matrixExp ((a : ℂ) • 1 + complexMatrix A) t‖
    rw [Ch07.matrixExp_scalar_add, norm_smul, Complex.norm_exp]
    simp
  simp_rw [e]
  rw [SpectralBound.bounded_iff]
  have cb : complexMatrix B = B := by
    ext i j
    all_goals simp [complexMatrix]
  let T := toLinAlgEquiv' (complexMatrix A)
  let S := toLinAlgEquiv' (complexMatrix B)
  have spaces (z : ℂ) (k : ℕ∞) :
      Module.End.genEigenspace S (z + a) k = Module.End.genEigenspace T z k := by
    have id : S - (z + a) • 1 = T - z • 1 := by
      dsimp [S,T]
      rw [cb]
      unfold B
      rw [map_add, map_smul, map_one, add_smul]
      abel
    simp only [Module.End.genEigenspace, OrderHom.coe_mk, id]
  have eig (z : ℂ) : Module.End.HasEigenvalue S (z+a) ↔ Module.End.HasEigenvalue T z := by
    rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace,
      Module.End.eigenspace, spaces]
  have semi (z : ℂ) : SemisimpleEigenvalue B (z+a) ↔ SemisimpleEigenvalue A z := by
    change (Module.End.genEigenspace S (z+a) ⊤ = Module.End.genEigenspace S (z+a) 1) ↔ _
    rw [spaces, spaces]
    rfl
  constructor
  · intro h z hz
    have hh := h (z+a) ((eig z).mpr hz)
    rw [semi, Complex.add_re, Complex.ofReal_re] at hh
    exact ⟨by linarith [hh.1], fun eq => hh.2 (by linarith)⟩
  · intro h w hw
    obtain ⟨z,rfl⟩ : ∃ z : ℂ, w = z + a := ⟨w-a, by simp⟩
    have hh := h z ((eig z).mp hw)
    rw [semi, Complex.add_re, Complex.ofReal_re]
    exact ⟨by linarith [hh.1], fun eq => hh.2 (by linarith)⟩

private lemma bounds (a : ℝ) : test A a ↔
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : V K n,
      ‖op (linearExponential A t) v‖ ≤ C * Real.exp (-a*t) * ‖v‖ := by
  rw [← shift]
  constructor
  · rintro ⟨M,h⟩
    let L := (op (K := K) (n := n)).toContinuousLinearMap
    refine ⟨max 1 (‖L‖ * M), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun t ht v => ?_⟩
    apply ((op (linearExponential A t)).le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    apply le_trans _ (le_max_right ..)
    calc
      _ ≤ ‖L‖ * ‖linearExponential A t‖ * Real.exp (a*t) :=
        mul_le_mul_of_nonneg_right (L.le_opNorm _) (Real.exp_pos _).le
      _ = ‖L‖ * (Real.exp (a*t) * ‖linearExponential A t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg L)
  · rintro ⟨C,hC,h⟩
    let L := (op (K := K) (n := n)).symm.toContinuousLinearMap
    refine ⟨‖L‖ * C, fun t ht => ?_⟩
    let X := linearExponential A t
    have hx : ‖X‖ ≤ ‖L‖ * ‖op X‖ := by
      simpa [L] using L.le_opNorm (op X)
    have ho := (op X).opNorm_le_bound (mul_pos hC (Real.exp_pos _)).le (h t ht)
    apply (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left ho
      (norm_nonneg L))) (Real.exp_pos (a*t)).le).trans
    rw [neg_mul, Real.exp_neg]
    exact le_of_eq (by field_simp)

private lemma shrink {r : ℝ} (hr : 0 < r) (v : V K n) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ‖c • v‖ = r/2 := by
  have hn := norm_pos_iff.mpr hv
  refine ⟨r / 2 / ‖v‖, by positivity, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r/2/‖v‖), div_mul_cancel₀ _ hn.ne']

private lemma realMap (L : V K n →L[K] V K n) (c : ℝ) (v : V K n) : L (c • v) = c • L v :=
  (L.restrictScalars ℝ).map_smul c v

private lemma localBound {a r D : ℝ} (hr : 0 < r) (hd : 0 < D)
    (h : ∀ v : V K n, ‖v‖ < r → ∀ t : ℝ, 0 ≤ t →
      ‖op (linearExponential A t) v‖ ≤ D * Real.exp (-a*t)) : test A a := by
  apply (bounds A a).mpr
  refine ⟨D / (r/2), by positivity, fun t ht v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨c,hc,eq⟩ := shrink hr v hv
  have hl := h (c • v) (eq.trans_lt (half_lt_self hr)) t ht
  rw [realMap, norm_smul, Real.norm_of_nonneg hc.le] at hl
  rw [norm_smul, Real.norm_of_nonneg hc.le] at eq
  apply le_of_mul_le_mul_left _ hc
  apply hl.trans
  rw [← eq]
  exact le_of_eq (by have := norm_pos_iff.mpr hv; field_simp)

private lemma stable (hs : 0 ≤ s) : StableAt (domain K n) (field A) s ↔ test A 0 := by
  constructor
  · intro h
    obtain ⟨r,hr,hb⟩ := h.2 1 zero_lt_one
    apply localBound A hr zero_lt_one
    intro v hv t ht
    obtain ⟨hg,he⟩ := globalFlow A hs v
    have l := (hb _ _ hg hs (by rwa [he])).2 (t+s) (by linarith)
    rw [formula A hs _ (by linarith), add_sub_cancel_right] at l
    simpa using l.le
  · intro h
    obtain ⟨C,hC,hb⟩ := (bounds A 0).mp h
    refine ⟨hs, fun ε hε => ⟨ε/C, by positivity, ?_⟩⟩
    intro I x hx hi hv
    obtain ⟨inc,eq⟩ := maximal A hs hx hi
    refine ⟨inc, fun t ht => ?_⟩
    rw [eq t ht]
    apply (hb _ (sub_nonneg.mpr ht) _).trans_lt
    simpa [mul_comm] using (lt_div_iff₀ hC).mp hv

private lemma rates (hs : 0 ≤ s) (a : ℝ) : rate (field A) s a ↔ test A a := by
  constructor
  · rintro ⟨r,C,hr,hC,hb⟩
    apply localBound A hr (mul_pos hC hr)
    intro v hv t ht
    obtain ⟨hg,he⟩ := globalFlow A hs v
    have l := (hb _ _ hg hs (by rwa [he])).2 (t+s) (by linarith)
    rw [he, formula A hs _ (by linarith), add_sub_cancel_right] at l
    rw [mul_right_comm C r]
    exact l.trans (mul_le_mul_of_nonneg_left hv.le (by positivity))
  · intro h
    obtain ⟨C,hC,hb⟩ := (bounds A a).mp h
    refine ⟨1,C,zero_lt_one,hC,?_⟩
    intro I x hx hi _
    obtain ⟨inc,eq⟩ := maximal A hs hx hi
    refine ⟨inc, fun t ht => ?_⟩
    rw [eq t ht]
    exact hb _ (sub_nonneg.mpr ht) _

private lemma attractive (hs : 0 ≤ s) :
    LocallyAttractiveAt (domain K n) (field A) s ↔ Hurwitz A := by
  rw [← SpectralBound.decay_iff, ← tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · rintro ⟨_,r,hr,h⟩
    have lim (v : V K n) :
        Tendsto (fun t => op (linearExponential A t) v) atTop (𝓝 0) := by
      by_cases hv : v = 0
      · simp [hv]
      obtain ⟨c,hc,eq⟩ := shrink hr v hv
      obtain ⟨hg,he⟩ := globalFlow A hs (c • v)
      have l := (h _ _ hg hs (by rw [he,eq]; exact half_lt_self hr)).2
      have m := (l.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).const_smul c⁻¹
      rw [smul_zero] at m
      apply m.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change c⁻¹ • flow A s (c • v) (t+s) = _
      rw [formula A hs _ (by linarith), add_sub_cancel_right, realMap,
        inv_smul_smul₀ hc.ne']
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have l := (coord.continuous.tendsto _).comp (lim (coord.symm (Pi.single j 1)))
    rw [map_zero] at l
    have e (t : ℝ) : coord (op (linearExponential A t) (coord.symm (Pi.single j 1))) =
        linearExponential A t *ᵥ Pi.single j 1 := rfl
    simpa only [Function.comp_def, e, mulVec_single_one, col_apply, Pi.zero_apply,
      Matrix.zero_apply] using tendsto_pi_nhds.mp l i
  · intro h
    refine ⟨hs, 1, zero_lt_one, ?_⟩
    intro I x hx hi _
    obtain ⟨inc,eq⟩ := maximal A hs hx hi
    refine ⟨inc, ?_⟩
    have l := (op.continuous.tendsto _).comp (h.comp
      (tendsto_atTop_add_const_right atTop (-s) tendsto_id))
    rw [map_zero] at l
    have m := ((continuous_id.clm_apply (continuous_const (y := x s)) : Continuous (fun f : V K n →L[K] V K n => f (x s))).tendsto _).comp l
    simp only [id_eq, _root_.zero_apply] at m
    apply m.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    simpa only [Function.comp_apply, id_eq, ← sub_eq_add_neg] using (eq t ht).symm

private lemma tests (hs : 0 ≤ s) : criteria A (field A) s := by
  classical
  let T := toLinAlgEquiv' (complexMatrix A)
  have empty (hn : n = 0) (a : ℝ) : rate (field A) s a := by
    apply (rates A hs a).mpr
    intro z hz
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    exact False.elim (hv.2 (funext fun i => False.elim (by have hi := i.isLt; omega)))
  have best (hh : Hurwitz A) (hn : n ≠ 0) :
      ∃ γ : ℝ, 0 < γ ∧ IsGreatest (Complex.re '' {z | Module.End.HasEigenvalue T z}) (-γ) ∧
      (∀ a : ℝ, 0 < a → a < γ → rate (field A) s a) ∧
      (rate (field A) s γ ↔ ∀ z : ℂ, Module.End.HasEigenvalue T z →
        z.re = -γ → SemisimpleEigenvalue A z) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have fin := Module.End.finite_hasEigenvalue T
    obtain ⟨w,hw⟩ := Module.End.exists_eigenvalue T
    obtain ⟨z,hz,hm⟩ := Finset.exists_max_image fin.toFinset Complex.re
      ⟨w, fin.mem_toFinset.mpr hw⟩
    have hz' := fin.mem_toFinset.mp hz
    have ub (u : ℂ) (hu : Module.End.HasEigenvalue T u) : u.re ≤ - -z.re := by
      rw [neg_neg]
      exact hm u (fin.mem_toFinset.mpr hu)
    refine ⟨-z.re, neg_pos.mpr (hh z hz'), ⟨⟨z,hz', (neg_neg _).symm⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact ub u hu
    · intro a _ ha
      apply (rates A hs a).mpr
      intro u hu
      have lt := (ub u hu).trans_lt (neg_lt_neg ha)
      exact ⟨lt.le, fun e => False.elim (lt.ne e)⟩
    · rw [rates A hs]
      exact ⟨fun h u hu => (h u hu).2, fun h u hu => ⟨ub u hu,h u hu⟩⟩
  refine ⟨stable A hs, ?_, ?_, fun a _ => rates A hs a,
    fun hh => ⟨fun hn a _ => empty hn a, best hh⟩⟩
  · refine ⟨fun h => (attractive A hs).mp h.2, fun h =>
      ⟨(stable A hs).mpr ?_, (attractive A hs).mpr h⟩⟩
    intro z hz
    have lt := h z hz
    exact ⟨by linarith, fun e => False.elim (by linarith)⟩
  · constructor
    · rintro ⟨_,r,C,a,hr,hC,ha,h⟩ z hz
      have u := (rates A hs a).mp ⟨r,C,hr,hC,h⟩ z hz
      linarith [u.1]
    · intro hh
      obtain ⟨a,ha,r,C,hr,hC,h⟩ : ∃ a : ℝ, 0 < a ∧ rate (field A) s a := by
        by_cases hn : n = 0
        · exact ⟨1,zero_lt_one,empty hn 1⟩
        obtain ⟨g,hg,_,h,_⟩ := best hh hn
        exact ⟨g/2,by positivity,h _ (by positivity) (half_lt_self hg)⟩
      exact ⟨hs,r,C,a,hr,hC,ha,h⟩

theorem spectralTests : statement := by
  intro K _ n A s hs
  refine ⟨tests A hs, ?_⟩
  intro b hb
  let f := fun t x => toEuclideanLin A x + b t
  have err (p : ℝ → V K n) : ErrorField f p = field A := by
    funext t z
    simp [ErrorField, f, field]
  change (∀ p, criteria A (ErrorField f p) s) ∧ _
  refine ⟨fun p => by rw [err]; exact tests A hs, ?_⟩
  intro p hp I x
  change ClassicalSolution (domain K n) f (Ici 0) p at hp
  change ClassicalSolution (domain K n) f I x ↔
    ClassicalSolution (domain K n) (ErrorField f p) I (ReferenceError p x)
  rw [err]
  have cont := (toEuclideanLin A).continuous_of_finiteDimensional
  constructor
  · intro h
    have sub : I ⊆ Ici 0 := fun t ht => (h.2.1 t ht).1
    have hc : ContinuousOn (ReferenceError p x) I := h.2.2.1.sub (hp.2.2.1.mono sub)
    refine ⟨h.1, fun t ht => ⟨sub ht,trivial⟩, hc, cont.comp_continuousOn hc, ?_⟩
    intro t ht
    change HasDerivWithinAt (x - p) (toEuclideanLin A (x t - p t)) I t
    simpa [f] using
      (h.2.2.2.2 t ht).sub ((hp.2.2.2.2 t (sub ht)).mono sub)
  · intro h
    have sub : I ⊆ Ici 0 := fun t ht => (h.2.1 t ht).1
    have eq : (fun u => ReferenceError p x u + p u) = x := by
      ext u
      simp [ReferenceError]
    have hc : ContinuousOn x I := eq ▸ (show ContinuousOn (fun u => ReferenceError p x u + p u) I
      from h.2.2.1.add (hp.2.2.1.mono sub))
    refine ⟨h.1, fun t ht => ⟨sub ht,trivial⟩, hc,
      (cont.comp_continuousOn hc).add (hb.mono sub), ?_⟩
    intro t ht
    have d := (h.2.2.2.2 t ht).add ((hp.2.2.2.2 t (sub ht)).mono sub)
    simpa [f, field, ReferenceError, ← add_assoc, Pi.add_def] using d
end
end FourVolumes.EQ02.C05_02
