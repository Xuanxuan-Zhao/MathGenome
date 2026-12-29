import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetJets
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory Complex Filter Set
open scoped ContDiff Topology FourierTransform
namespace JointExpansions.AN16.OffsetJets

variable {A F G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set A} {f : A × ℝ → F}

private def B (U : Set A) (f : A × ℝ → F) (k : ℕ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ x ∈ U, ∀ s : ℝ,
    (1 + ‖s‖)^N * ‖iteratedFDeriv ℝ k f (x,s)‖ ≤ C

private def Rapid (U : Set A) (f : A × ℝ → F) : Prop :=
  ContDiffOn ℝ ∞ f (U ×ˢ univ) ∧ ∀ k, B U f k

private lemma Rapid.df (hf : Rapid U f) (ho : IsOpen U) : Rapid U (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp), fun k N => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (k+1) N

private lemma Rapid.map (hf : Rapid U f) (ho : IsOpen U) (L : F →L[ℝ] G) :
    Rapid U (L ∘ f) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun k N => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 k N
  refine ⟨‖L‖ * C, fun x hx s => ?_⟩
  have hu := ho.prod (isOpen_univ (X := ℝ))
  have hp : (x,s) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx,trivial⟩
  have h := L.norm_iteratedFDerivWithin_comp_left (hf.1 _ hp) hu.uniqueDiffOn hp
    (show (k : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hu hp, iteratedFDerivWithin_of_isOpen _ hu hp] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + ‖s‖)^N)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hC x hx s) (norm_nonneg _))

private lemma B.add {g : A × ℝ → F} {k : ℕ} (hf : B U f k) (hg : B U g k)
    (ho : IsOpen U) (sf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    (sg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) : B U (fun p => f p + g p) k := by
  intro N
  obtain ⟨C,hC⟩ := hf N
  obtain ⟨D,hD⟩ := hg N
  refine ⟨C+D, fun x hx s => ?_⟩
  have hu := ho.prod (isOpen_univ (X := ℝ))
  have hp : (x,s) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx,trivial⟩
  rw [← iteratedFDerivWithin_of_isOpen k hu hp,
    fun_iteratedFDerivWithin_add_apply ((sf _ hp).of_le (by simp)) ((sg _ hp).of_le (by simp))
      hu.uniqueDiffOn hp, iteratedFDerivWithin_of_isOpen _ hu hp,
      iteratedFDerivWithin_of_isOpen _ hu hp]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ (1 + ‖s‖)^N)).trans
    (by rw [mul_add]; exact add_le_add (hC x hx s) (hD x hx s))

private lemma B.succ {g : A × ℝ → (A × ℝ →L[ℝ] F)} {k : ℕ}
    (hg : B U g k) (ho : IsOpen U) (he : EqOn (fderiv ℝ f) g (U ×ˢ univ)) :
    B U f (k+1) := by
  intro N
  obtain ⟨C,hC⟩ := hg N
  refine ⟨C, fun x hx s => ?_⟩
  have eq := he.eventuallyEq_of_mem ((ho.prod isOpen_univ).mem_nhds
    (show (x,s) ∈ U ×ˢ (univ : Set ℝ) from ⟨hx,trivial⟩))
  rw [← norm_iteratedFDeriv_fderiv, (eq.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
  exact hC x hx s

private lemma Rapid.coord (hf : Rapid U f) (ho : IsOpen U) :
    Rapid U (fun p => p.2 • f p) := by
  refine ⟨contDiff_snd.contDiffOn.smul hf.1, fun k => ?_⟩
  induction k generalizing F with
  | zero =>
    intro N
    obtain ⟨C,hC⟩ := hf.2 0 (N+1)
    refine ⟨C, fun x hx s => ?_⟩
    specialize hC x hx s
    simp only [norm_iteratedFDeriv_zero, pow_succ, mul_assoc] at hC
    rw [norm_iteratedFDeriv_zero, norm_smul]
    exact le_trans (by gcongr; linarith) hC
  | succ k ih =>
    let L := ContinuousLinearMap.snd ℝ A ℝ
    have d := hf.df ho
    have e := hf.map ho (ContinuousLinearMap.smulRightL ℝ _ F L)
    apply B.succ ((ih d).add (e.2 k) ho (contDiff_snd.contDiffOn.smul d.1) e.1) ho
    intro p hp
    exact (L.hasFDerivAt.smul ((hf.1.contDiffAt
      ((ho.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv

private def phase (s t : ℝ) := exp (-I * ↑(s*t))

private lemma unitPhase (s t : ℝ) : ‖phase s t‖ = 1 := by
  simp [phase, norm_exp, mul_re]

private def T (f : A × ℝ → F) (p : A × ℝ) : F :=
  ∫ s : ℝ, phase s p.2 • f (p.1,s)

private lemma Rapid.dom (hf : Rapid U f) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x ∈ U, ∀ s, ‖f (x,s)‖ ≤ b s := by
  obtain ⟨C,hC⟩ := hf.2 0 2
  refine ⟨_, (integrable_one_add_norm (E := ℝ) (r := 2) (by norm_num)).const_mul C,
    fun x hx s => ?_⟩
  specialize hC x hx s
  rw [norm_iteratedFDeriv_zero, mul_comm] at hC
  simpa [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖s‖), div_eq_mul_inv] using
    (le_div_iff₀ (by positivity : 0 < (1 + ‖s‖)^2)).mpr hC

private lemma Rapid.slice (hf : Rapid U f) (ho : IsOpen U) {x : A} (hx : x ∈ U) :
    Differentiable ℝ (fun s : ℝ => f (x,s)) := by
  intro s
  exact ((hf.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,s) ∈ U ×ˢ (univ : Set ℝ) from ⟨hx,trivial⟩))).differentiableAt
      (by simp)).comp s (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (x,t)) s)

private lemma Rapid.int (hf : Rapid U f) (ho : IsOpen U) {x : A} (hx : x ∈ U) :
    Integrable (fun s : ℝ => f (x,s)) := by
  obtain ⟨_,hb,h⟩ := hf.dom
  exact hb.mono' (hf.slice ho hx).continuous.aestronglyMeasurable (Eventually.of_forall (h x hx))

private lemma Rapid.osc (hf : Rapid U f) (ho : IsOpen U) {x : A} (hx : x ∈ U) (t : ℝ) :
    Integrable (fun s => phase s t • f (x,s)) := by
  apply (hf.int ho hx).norm.mono'
  · exact ((show Continuous (fun s => phase s t) by unfold phase; fun_prop).smul
      (hf.slice ho hx).continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by simp [norm_smul, unitPhase]

private def proj : A × ℝ →L[ℝ] A × ℝ :=
  (ContinuousLinearMap.fst ℝ A ℝ).prod 0

private def next (f : A × ℝ → F) (p : A × ℝ) : A × ℝ →L[ℝ] F :=
  (fderiv ℝ f p).comp proj +
    p.2 • (ContinuousLinearMap.snd ℝ A ℝ).smulRight (-I • f p)

private lemma Rapid.step (hf : Rapid U f) (ho : IsOpen U) : Rapid U (next f) := by
  have d := (hf.df ho).map ho ((proj (A := A)).precomp F (τ := RingHom.id ℝ))
  have e := ((hf.map ho (-I • ContinuousLinearMap.id ℝ F)).map ho
    (ContinuousLinearMap.smulRightL ℝ _ F (ContinuousLinearMap.snd ℝ A ℝ))).coord ho
  exact ⟨d.1.add e.1, fun k => (d.2 k).add (e.2 k) ho d.1 e.1⟩

set_option maxHeartbeats 600000 in
private lemma Rapid.diff (hf : Rapid U f) (ho : IsOpen U) {p : A × ℝ}
    (hp : p ∈ U ×ˢ univ) : HasFDerivAt (T f) (T (next f) p) p := by
  have d := hf.step ho
  obtain ⟨b,hb,h⟩ := d.dom
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q s => phase s q.2 • f (q.1,s))
    (F' := fun q s => phase s q.2 • next f (q.1,s))
    ((ho.prod isOpen_univ).mem_nhds hp) ?_ (hf.osc ho hp.1 p.2)
    (d.osc ho hp.1 p.2).aestronglyMeasurable ?_ hb ?_
  · filter_upwards [(ho.prod isOpen_univ).mem_nhds hp] with q hq
    exact (hf.osc ho hq.1 q.2).aestronglyMeasurable
  · exact Eventually.of_forall fun s q hq => by
      rw [norm_smul, unitPhase, one_mul]
      exact h _ hq.1 _
  refine Eventually.of_forall fun s q hq => ?_
  have H := ((hf.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (q.1,s) ∈ U ×ˢ (univ : Set ℝ) from ⟨hq.1,trivial⟩))).differentiableAt
    (by simp)).hasFDerivAt.comp q ((ContinuousLinearMap.fst ℝ A ℝ).hasFDerivAt.prodMk
      (hasFDerivAt_const s q (𝕜 := ℝ)))
  have K := ((ofRealCLM.hasFDerivAt.comp q
    ((ContinuousLinearMap.snd ℝ A ℝ).hasFDerivAt.const_mul s)).const_mul (-I)).cexp
  apply HasFDerivAt.congr_fderiv (K.smul H)
  apply ContinuousLinearMap.ext
  intro v
  simp [next, phase, proj, ← Complex.coe_smul, smul_smul]
  module

private def ds (f : A × ℝ → F) (p : A × ℝ) := fderiv ℝ f p (0,1)

private lemma Rapid.radialData (hf : Rapid U f) (ho : IsOpen U) : Rapid U (ds f) :=
  (hf.df ho).map ho (ContinuousLinearMap.apply ℝ F (0,1))

private lemma radial {p : A × ℝ} {L : A × ℝ →L[ℝ] F} (h : HasFDerivAt f L p) :
    HasDerivAt (fun s => f (p.1,s)) (L (0,1)) p.2 := by
  simpa [Function.comp_def] using h.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

private lemma Rapid.rad (hf : Rapid U f) (ho : IsOpen U) {x : A} (hx : x ∈ U) (s : ℝ) :
    HasDerivAt (fun t => f (x,t)) (ds f (x,s)) s :=
  radial (p := (x,s)) ((hf.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    ⟨hx,trivial⟩)).differentiableAt (by simp)).hasFDerivAt

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
private lemma scale (p : A × ℝ) :
    T f p = 𝓕 (fun s => f (p.1,s)) (p.2 / (2 * Real.pi)) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  unfold phase
  refine congrArg (fun z : ℂ => exp z • f (p.1,s)) ?_
  simp only [Real.inner_apply]
  have e : -2 * Real.pi * (s * (p.2 / (2 * Real.pi))) = -(s*p.2) := by
    field_simp
  rw [e, ofReal_neg]
  ring


private lemma Rapid.ibp (hf : Rapid U f) (ho : IsOpen U) {x : A} (hx : x ∈ U) (t : ℝ) :
    ‖T (ds f) (x,t)‖ = ‖t‖ * ‖T f (x,t)‖ := by
  have e : (fun s => ds f (x,s)) = deriv (fun s => f (x,s)) :=
    funext fun s => (hf.rad ho hx s).deriv.symm
  have hi := (hf.radialData ho).int ho hx
  rw [e] at hi
  rw [scale, scale]
  dsimp only
  rw [e, Real.fourier_deriv (hf.int ho hx) (hf.slice ho hx) hi, norm_smul]
  congr 1
  have eq : 2 * (Real.pi : ℂ) * I * ↑(t / (2 * Real.pi)) = I * t := by
    push_cast
    field_simp
  rw [eq, norm_mul, norm_I, one_mul, norm_real]

private lemma Rapid.decay (hf : Rapid U f) (ho : IsOpen U) : B U (T f) 0 := by
  intro N
  simp only [norm_iteratedFDeriv_zero]
  induction N generalizing f with
  | zero =>
    obtain ⟨b,hb,h⟩ := hf.dom
    refine ⟨∫ s, b s, fun x hx t => ?_⟩
    rw [pow_zero, one_mul]
    exact norm_integral_le_of_norm_le hb (Eventually.of_forall fun s => by
      rw [norm_smul, unitPhase, one_mul]; exact h x hx s)
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih hf
    obtain ⟨D,hD⟩ := ih (hf.radialData ho)
    refine ⟨C+D, fun x hx s => ?_⟩
    have H := add_le_add (hC x hx s) (hD x hx s)
    rw [hf.ibp ho hx, ← mul_assoc] at H
    rw [pow_succ, mul_add, mul_one, add_mul]
    exact H

private lemma Rapid.transform (hf : Rapid U f) (ho : IsOpen U) : Rapid U (T f) := by
  have eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : A × ℝ → G}
      (hg : Rapid U g) : EqOn (fderiv ℝ (T g)) (T (next g)) (U ×ˢ univ) :=
    fun _ hp => (hg.diff ho hp).fderiv
  constructor
  · rw [contDiffOn_infty]
    intro k
    induction k generalizing F with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun _ hp => (hf.diff ho hp).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (ho.prod isOpen_univ)]
      exact ⟨fun _ hp => (hf.diff ho hp).differentiableAt.differentiableWithinAt,
        by simp, (ih (hf.step ho)).congr (eq hf)⟩
  · intro k
    induction k generalizing F with
    | zero => exact hf.decay ho
    | succ k ih => exact (ih (hf.step ho)).succ ho (eq hf)

open Metric
variable {n : ℕ} {g : Direction n → ℝ → ℂ}

private lemma chartRapid (hg : uniformSchwartzHyperplane g) :
    ∃ t : Finset (Direction n), ∃ V : Direction n → Set (Direction n),
      (∀ v, ∃ c ∈ t, v ∈ V c) ∧ ∀ c ∈ t, IsOpen (V c) ∧ IsCompact (closure (V c)) ∧
        c ∉ closure (V c) ∧ Rapid (angularParam c ⁻¹' V c) (hyperplaneChart g c) := by
  obtain ⟨t,V,hcov,h⟩ := hg
  refine ⟨t,V,hcov,fun c hc => ?_⟩
  obtain ⟨o,k,a,s,b⟩ := h c hc
  refine ⟨o,k,a,fun p hp => (s p.1 (subset_closure hp.1) p.2).contDiffWithinAt,fun j N => ?_⟩
  obtain ⟨C,hC⟩ := b j N
  exact ⟨C,fun x hx => hC x (subset_closure hx)⟩

private lemma shrink {Q : (c : Direction n) → Set (perp c) → Prop}
    (hg : uniformSchwartzHyperplane g)
    (H : ∀ (c : Direction n) (U K : Set (perp c)), IsOpen U → K ⊆ U →
      Rapid U (hyperplaneChart g c) → Q c K) : onAngularCover Q := by
  classical
  obtain ⟨t,V,hcov,h⟩ := chartRapid hg
  let W := fun c => if c ∈ t then V c else ∅
  have ho : ∀ c, IsOpen (W c) := by
    intro c
    unfold W
    split
    · exact (h c ‹_›).1
    · exact isOpen_empty
  have hf : ∀ x, {i | x ∈ W i}.Finite := by
    intro x
    apply t.finite_toSet.subset
    intro c hc
    by_contra hn
    simp [W, show c ∉ t from hn] at hc
  have hu : ⋃ i, W i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨c,hc,hx⟩ := hcov x
    exact mem_iUnion.mpr ⟨c,by simpa [W,hc]⟩
  obtain ⟨Z,hZ,o,z⟩ := exists_iUnion_eq_closure_subset ho hf hu
  refine ⟨t,Z,fun v => ?_,fun c hc => ?_⟩
  · obtain ⟨c,hc⟩ := mem_iUnion.mp (hZ.symm ▸ mem_univ v : v ∈ ⋃ i, Z i)
    refine ⟨c,?_,hc⟩
    by_contra hn
    simpa [W,hn] using z c (subset_closure hc)
  · have hz : closure (Z c) ⊆ V c := by simpa [W,hc] using z c
    obtain ⟨op,k,a,d⟩ := h c hc
    exact ⟨o c,k.of_isClosed_subset isClosed_closure (hz.trans subset_closure),
      fun e => a (subset_closure (hz e)),
      H c _ _ (op.preimage (isOpenEmbedding_stereographic_symm
        (norm_eq_of_mem_sphere c)).continuous) (preimage_mono hz) d⟩

theorem regular : Expected.regular := by
  intro n g hg
  apply shrink hg
  intro c U K ho hk hf
  have d := hf.transform ho
  refine ⟨fun x hx y => d.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hk hx,trivial⟩),
    fun k N => ?_⟩
  obtain ⟨C,hC⟩ := d.2 k N
  exact ⟨C,fun x hx => hC x (hk hx)⟩

private lemma moment {f : A × ℝ → ℂ} (hf : Rapid U f) (ho : IsOpen U) {x : A}
    (hx : x ∈ U) (j : ℕ) :
    iteratedDeriv j (fun r => T f (x,r)) 0 = (-I)^j * ∫ s : ℝ, (s : ℂ)^j * f (x,s) := by
  induction j generalizing f with
  | zero => simp [T, phase]
  | succ j ih =>
    let g := fun p : A × ℝ => p.2 • (-I * f p)
    have hg : Rapid U g := (hf.map ho (-I • ContinuousLinearMap.id ℝ ℂ)).coord ho
    have e : deriv (fun r => T f (x,r)) = fun r => T g (x,r) := by
      funext r
      rw [(radial (p := (x,r)) (hf.diff ho ⟨hx,trivial⟩)).deriv]
      unfold T
      rw [ContinuousLinearMap.integral_apply ((hf.step ho).osc ho hx r)]
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by simp [next,proj,g]; right; exact map_zero _
    rw [iteratedDeriv_succ', e, ih hg, pow_succ, mul_assoc, ← integral_const_mul (-I)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by simp [g, Complex.real_smul, pow_succ]; ring

theorem jets : Expected.jets := by
  intro n g hg h
  constructor
  · intro w σ
    unfold offsetFourier offsetVolume
    rw [← integral_neg_eq_self (fun s : ℝ => exp (-I * ↑(s * -σ)) * g (-w) s) volume]
    simp only [neg_mul_neg, h.1]
  choose P hP he using h.2
  refine ⟨P, fun j => ⟨hP j, fun w => ⟨he j w,?_⟩⟩⟩
  rw [← he]
  obtain ⟨t,V,hcov,H⟩ := chartRapid hg
  obtain ⟨c,hc,hv⟩ := hcov w
  obtain ⟨op,_,avoid,d⟩ := H c hc
  have mem : w ∈ range (angularParam c) := by
    unfold angularParam
    rw [range_stereographic_symm _ c.property]
    intro eq
    have e : w = c := eq
    subst w
    exact avoid (subset_closure hv)
  obtain ⟨x,rfl⟩ := mem
  exact moment d (op.preimage (isOpenEmbedding_stereographic_symm
    (norm_eq_of_mem_sphere c)).continuous) (x := x) hv j

private def dx (f : A × ℝ → F) (p : A × ℝ) : A →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ A ℝ)

private lemma dx_slice (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    {x : A} (hx : x ∈ U) (s : ℝ) :
    HasFDerivAt (fun y => f (y,s)) (dx f (x,s)) x :=
  ((hf.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,s) ∈ U ×ˢ (univ : Set ℝ) from ⟨hx,trivial⟩))).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const s x))

private lemma dx_rad {g : A × ℝ → F} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    (h : ∀ x ∈ U, ∀ s : ℝ, HasDerivAt (fun t => f (x,t)) (g (x,s)) s)
    (x : A) (hx : x ∈ U) (s : ℝ) :
    HasDerivAt (fun t => dx f (x,t)) (dx g (x,s)) s := by
  have eq : g =ᶠ[𝓝 (x,s)] ds f := by
    filter_upwards [(ho.prod isOpen_univ).mem_nhds
      (show (x,s) ∈ U ×ˢ (univ : Set ℝ) from ⟨hx,trivial⟩)] with p hp
    exact (h p.1 hp.1 p.2).unique (radial (p := p)
      ((hf.contDiffAt ((ho.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
  have hp : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (x,s) := (ho.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩
  have D := (((hf.fderiv_of_isOpen (ho.prod isOpen_univ) (m := ∞) (by simp)).contDiffAt
    hp).differentiableAt (by simp)).hasFDerivAt
  let L := (ContinuousLinearMap.inl ℝ A ℝ).precomp F (τ := RingHom.id ℝ)
  have d := radial (p := (x,s)) (L.hasFDerivAt.comp (x,s) D)
  have e : fderiv ℝ (ds f) (x,s) = _ :=
    ((ContinuousLinearMap.apply ℝ F ((0,1) : A × ℝ)).hasFDerivAt.comp (x,s) D).fderiv
  unfold dx
  rw [eq.fderiv_eq, e]
  apply d.congr_deriv
  apply ContinuousLinearMap.ext
  intro v
  exact (hf.contDiffAt hp).isSymmSndFDerivAt (by simp) (0,1) (v,0)

private inductive Flat (U : Set A) : ℕ → (A × ℝ → F) → Prop
  | zero {f : A × ℝ → F} : Rapid U f → Flat U 0 f
  | succ {m : ℕ} {f g : A × ℝ → F} : ContDiffOn ℝ ∞ f (U ×ˢ univ) →
    (∀ x ∈ U, f (x,0) = 0) →
    (∀ x ∈ U, ∀ s : ℝ, HasDerivAt (fun t => f (x,t)) (g (x,s)) s) →
    Flat U m g → Flat U (m+1) f

variable {m : ℕ}

private lemma Flat.smooth (h : Flat U m f) : ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
  cases h with
  | zero h => exact h.1
  | succ h => exact h

private lemma Flat.angular (h : Flat U m f) (ho : IsOpen U) : Flat U m (dx f) := by
  induction h with
  | zero h =>
    exact .zero ((h.df ho).map ho ((ContinuousLinearMap.inl ℝ A ℝ).precomp F (τ := RingHom.id ℝ)))
  | @succ m f g sf z d _ ih =>
    refine .succ (((ContinuousLinearMap.inl ℝ A ℝ).precomp F (τ := RingHom.id ℝ)).contDiff.comp_contDiffOn
      (sf.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp))) ?_ (dx_rad ho sf d) ih
    intro x hx
    exact (dx_slice ho sf hx 0).unique ((hasFDerivAt_const (0 : F) x (𝕜 := ℝ)).congr_of_eventuallyEq
      (show (fun y => f (y,0)) =ᶠ[𝓝 x] fun _ => 0 from
        by filter_upwards [ho.mem_nhds hx] with y hy; exact z y hy))

private lemma Flat.bound (h : Flat U m f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U,
    ∀ r : ℝ, 0 ≤ r → ‖f (x,r)‖ ≤ C * r^m := by
  induction h with
  | zero h =>
    obtain ⟨C,hC⟩ := h.2 0 0
    refine ⟨max C 0,le_max_right _ _,fun x hx r _ => ?_⟩
    simpa using (hC x hx r).trans (le_max_left C 0)
  | @succ m f g _ z d _ ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨C,hC,fun x hx r hr => ?_⟩
    have e := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => f (x,t)) (C := C * r^m) (fun s _ => (d x hx s).differentiableAt)
      (fun s hs => by
        rw [(d x hx s).deriv]
        exact (H x hx s hs.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 m) hC))
      (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr)
    simpa [z x hx,Real.norm_eq_abs,abs_of_nonneg hr,pow_succ,mul_assoc] using e

private lemma Flat.angularBound (h : Flat U m f) (ho : IsOpen U) (a : ℕ) :
    ∃ C : ℝ, ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r →
      ‖iteratedFDeriv ℝ a (fun y => f (y,r)) x‖ ≤ C * r^m := by
  induction a generalizing F with
  | zero =>
    obtain ⟨C,_,H⟩ := h.bound
    exact ⟨C, fun x hx r hr => by rw [norm_iteratedFDeriv_zero]; exact H x hx r hr⟩
  | succ a ih =>
    obtain ⟨C,H⟩ := ih (h.angular ho)
    refine ⟨C,fun x hx r hr => ?_⟩
    have e : fderiv ℝ (fun y => f (y,r)) =ᶠ[𝓝 x] fun y => dx f (y,r) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (dx_slice ho h.smooth hy r).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (e.iteratedFDeriv (𝕜 := ℝ) a).self_of_nhds]
    exact H x hx r hr

private lemma Flat.mixed (h : Flat U m f) (ho : IsOpen U) (a k : ℕ) (hk : k ≤ m) :
    ∃ C : ℝ, ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r →
      ‖iteratedFDeriv ℝ a (fun y => iteratedDeriv k (fun t => f (y,t)) r) x‖ ≤ C * r^(m-k) := by
  induction k generalizing m f with
  | zero => simpa using h.angularBound ho a
  | succ k ih =>
    cases h with
    | zero => omega
    | @succ m f g _ _ d hg =>
      obtain ⟨C,H⟩ := ih hg (Nat.le_of_succ_le_succ hk)
      refine ⟨C,fun x hx r hr => ?_⟩
      have e : (fun y => iteratedDeriv (k+1) (fun t => f (y,t)) r) =ᶠ[𝓝 x]
          fun y => iteratedDeriv k (fun t => g (y,t)) r := by
        filter_upwards [ho.mem_nhds hx] with y hy
        rw [iteratedDeriv_succ', show deriv (fun t => f (y,t)) = fun t => g (y,t)
          from funext fun t => (d y hy t).deriv]
      rw [(e.iteratedFDeriv (𝕜 := ℝ) a).self_of_nhds, Nat.succ_sub_succ_eq_sub]
      exact H x hx r hr

private def pol (q : ℕ → A → ℂ) (m : ℕ) (p : A × ℝ) :=
  ∑ j ∈ Finset.range m, q j p.1 / (j.factorial : ℂ) * (p.2 : ℂ)^j

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
private lemma polRad (q : ℕ → A → ℂ) (m : ℕ) (x : A) (s : ℝ) :
    HasDerivAt (fun t => pol q (m+1) (x,t)) (pol (fun j => q (j+1)) m (x,s)) s := by
  unfold pol
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  apply (((hasDerivAt_id' s).ofReal_comp.pow (j+1)).const_mul
    (q (j+1) x / ((j+1).factorial : ℂ))).congr_deriv
  rw [Nat.factorial_succ]
  push_cast
  simp only [mul_one]
  have h : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

private lemma coeffSmooth {f : A × ℝ → ℂ} (hf : Rapid U f) (ho : IsOpen U) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun p : A × ℝ =>
      iteratedDeriv j (fun t => f (p.1,t)) 0) (U ×ˢ univ) := by
  induction j generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hf.1.comp (by fun_prop : ContDiffOn ℝ ∞ (fun p : A × ℝ => (p.1,(0 : ℝ))) _)
      (fun p hp => ⟨hp.1,trivial⟩)
  | succ j ih =>
    apply (ih (hf.radialData ho)).congr
    intro p hp
    rw [iteratedDeriv_succ', show deriv (fun t => f (p.1,t)) = fun t => ds f (p.1,t)
      from funext fun t => (hf.rad ho hp.1 t).deriv]

private lemma taylorFlat {f : A × ℝ → ℂ} (hf : Rapid U f) (ho : IsOpen U)
    (q : ℕ → A → ℂ) (hq : ∀ j, ∀ x ∈ U, iteratedDeriv j (fun t => f (x,t)) 0 = q j x)
    (m : ℕ) : Flat U m (fun p => f p - pol q m p) := by
  induction m generalizing f q with
  | zero => simpa [pol] using (Flat.zero hf)
  | succ m ih =>
    have d := hf.radialData ho
    have e : ∀ j, ∀ x ∈ U, iteratedDeriv j (fun t => ds f (x,t)) 0 = q (j+1) x := by
      intro j x hx
      rw [← hq (j+1) x hx, iteratedDeriv_succ', show deriv (fun t => f (x,t)) =
        fun t => ds f (x,t) from funext fun t => (hf.rad ho hx t).deriv]
    refine Flat.succ (hf.1.sub ?_) ?_ ?_ (ih d (fun j => q (j+1)) e)
    · unfold pol
      apply ContDiffOn.sum
      intro j _
      have sq : ContDiffOn ℝ ∞ (fun p : A × ℝ => q j p.1) (U ×ˢ univ) :=
        (coeffSmooth hf ho j).congr fun p hp => (hq j p.1 hp.1).symm
      exact (sq.div_const _).mul ((ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.pow j)
    · intro x hx
      simpa [pol, Finset.sum_range_succ', sub_eq_zero] using hq 0 x hx
    · intro x hx s
      exact (hf.rad ho hx s).sub (polRad q m x s)

theorem remainder : Expected.remainder := by
  intro n b P hb hP
  apply shrink hb
  intro c U K ho hk hf N a k hkn
  have h := taylorFlat hf ho (fun j x => (-I)^j * P j (angularParam c x).val)
    (fun j x _ => (hP j).2 (angularParam c x)) (N+1)
  obtain ⟨C,H⟩ := h.mixed ho a k hkn
  exact ⟨C,fun x hx r hr _ => H x (hk hx) r hr.le⟩

end JointExpansions.AN16.OffsetJets
