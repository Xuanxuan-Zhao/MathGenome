import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothHomotopy
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Forms
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open MeasureTheory Set TopologicalSpace P102.U4 Filter ContinuousAlternatingMap
open scoped ContDiff Topology
namespace JointAnalysis.AN11.Radial
set_option backward.isDefEq.respectTransparency false
variable {d k : ℕ} {B : Opens (Space d)}
variable {w : Space d → Form d k} {a x : Space d} {t : ℝ}

lemma inside (hc : Convex ℝ (B : Set (Space d))) (ha : a ∈ B) (hx : x ∈ B)
    (ht : t ∈ Icc (0:ℝ) 1) : path a (x,t) ∈ B := by
  have h := hc ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [sub_smul, one_smul] at h
  unfold path
  simp only [smul_sub]
  convert h using 2
  abel_nf
  rfl

lemma smoothPath (a : Space d) : ContDiff ℝ ∞ (path a) := by
  unfold path
  fun_prop

lemma pathD (a x v : Space d) (t s : ℝ) :
    fderiv ℝ (path a) (x,t) (v,s) = s • (x-a) + t • v := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t))).smul
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t))).sub_const a)
  erw [show path a = fun z : Space d × ℝ => a + z.2 • (z.1 - a) from rfl,
    (h.const_add a).fderiv]
  simp [add_comm]

lemma spaceEval (w : Space d → Form d k) (a x : Space d) (t : ℝ) (v : Fin k → Space d) :
    pull w a (x,t) (fun i => (v i,0)) = beta w a t x v := by
  simp only [pull, compContinuousLinearMap_apply, Function.comp_def, pathD, zero_smul,
    zero_add, beta, ContinuousAlternatingMap.smul_apply]
  simpa using (w (path a (x,t))).map_smul_univ (fun _ => t) v

lemma timeEval (w : Space d → Form d (k+1)) (a x : Space d) (t : ℝ) (v : Fin k → Space d) :
    pull w a (x,t) (Fin.cons (0,1) (fun i => (v i,0))) = alpha w a t x v := by
  have h : fderiv ℝ (path a) (x,t) ∘ (Fin.cons (0,1) (fun i => (v i,0)) :
      Fin (k+1) → Space d × ℝ) = Fin.cons (x-a) (fun i => t • v i) := by
    funext i
    cases i using Fin.cases <;> simp [pathD]
  rw [pull, compContinuousLinearMap_apply, h, alpha, ContinuousAlternatingMap.smul_apply]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, curryLeft_apply_apply, Matrix.vecCons]
    using ((w (path a (x,t))).curryLeft (x-a)).map_smul_univ (fun _ => t) v

def slice (d k : ℕ) : ((Space d × ℝ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] Form d k :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ _ _)

def takeTime (d k : ℕ) : ((Space d × ℝ) [⋀^Fin (k+1)]→L[ℝ] ℂ) →L[ℝ] Form d k :=
  (slice d k).comp ((ContinuousLinearMap.apply ℝ _ ((0,1) : Space d × ℝ)).comp
    (curryLeftLI (𝕜 := ℝ) (E := Space d × ℝ) (F := ℂ) (n := k)).toContinuousLinearMap)

/-- Separate the time slot from the spatial slots in the alternating sum. -/
lemma splitD (L : (Space d × ℝ) →L[ℝ] ((Space d × ℝ) [⋀^Fin (k+1)]→L[ℝ] ℂ)) :
    takeTime d (k+1) (alternatizeUncurryFin L) =
      slice d (k+1) (L (0,1)) -
        alternatizeUncurryFin ((takeTime d k).comp (L.comp (ContinuousLinearMap.inl ℝ _ _))) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let u := fun i => (v i, (0:ℝ))
  rw [ContinuousAlternatingMap.sub_apply]
  change alternatizeUncurryFin L (Fin.cons (0,1) u) = L (0,1) u - _
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ, alternatizeUncurryFin_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero,
    one_smul, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change -((-1 : ℤ) ^ i.val • L (u i) (Fin.cons (0,1) u ∘ i.succ.succAbove)) = _
  rw [Fin.cons_comp_succ_succAbove]
  rfl

lemma timeCalc {w : Space d → Form d (k+1)}
    (hw : DifferentiableAt ℝ w (path a (x,t))) :
    HasDerivAt (fun s => beta w a s x)
      (extDeriv (alpha w a t) x + alpha (extDeriv w) a t x) t := by
  have hp : DifferentiableAt ℝ (pull w a) (x,t) :=
    (hw.comp (x,t) ((smoothPath a).differentiable (by simp) _)).continuousAlternatingMapCompContinuousLinearMap
      (((smoothPath a).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
  have e₁ : (fun s => beta w a s x) = fun s => slice d _ (pull w a (x,s)) :=
    funext fun s => ContinuousAlternatingMap.ext fun v => (spaceEval w a x s v).symm
  have e₂ : alpha w a t = fun y => takeTime d k (pull w a (y,t)) :=
    funext fun y => ContinuousAlternatingMap.ext fun v => (timeEval w a y t v).symm
  have e₃ : alpha (extDeriv w) a t x = takeTime d _ (extDeriv (pull w a) (x,t)) := by
    unfold pull
    rw [extDeriv_pullback hw (smoothPath a).contDiffAt (by simp)]
    exact ContinuousAlternatingMap.ext fun v => (timeEval (extDeriv w) a x t v).symm
  have hd : HasFDerivAt (fun y : Space d => (y,t)) (ContinuousLinearMap.inl ℝ _ _) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  erw [e₁, e₂, e₃, extDeriv, ((takeTime d k).hasFDerivAt.comp x
    (hp.hasFDerivAt.comp x hd)).fderiv, extDeriv, splitD, add_sub_cancel]
  exact (slice d _).hasFDerivAt.comp_hasDerivAt t
    (hp.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))

theorem timePartProof : timePart := by
  intro d k B hc w hw a ha x hx t ht
  have h := (hw.contDiffAt (B.isOpen.mem_nhds (inside hc ha hx ht))).differentiableAt (by simp)
  have hd := timeCalc h
  refine ⟨timeEval w a x t, spaceEval w a x t, hd, fun v => ?_⟩
  rw [hd.deriv, add_sub_cancel_left]
  unfold pull
  rw [extDeriv_pullback h (smoothPath a).contDiffAt (by simp)]
  exact timeEval (extDeriv w) a x t v

section Parameter
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y] [BorelSpace Y]
  [IsLocallyFiniteMeasure (volume : Measure Y)]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {U : Set X} {K : Set Y} {F : X → Y → Z}

/-- Joint smoothness at every point of the parameter set, including its boundary. -/
def Regular (U : Set X) (K : Set Y) (F : X → Y → Z) :=
  ∀ x ∈ U, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry F) (x,y)

omit [FiniteDimensional ℝ X] [CompleteSpace Z] in
lemma Regular.int (h : Regular U K F) (hk : IsCompact K) {x : X} (hx : x ∈ U) :
    IntegrableOn (F x) K := by
  apply ContinuousOn.integrableOn_compact hk
  intro y hy
  exact ((h x hx y hy).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

def partialX (F : X → Y → Z) (x : X) (y : Y) :=
  (fderiv ℝ (Function.uncurry F) (x,y)).comp (ContinuousLinearMap.inl ℝ X Y)

omit [FiniteDimensional ℝ X] [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)] [CompleteSpace Z] in
lemma Regular.dx (h : Regular U K F) : Regular U K (partialX F) := by
  intro x hx y hy
  exact ((h x hx y hy).fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ X Y))

omit [FiniteDimensional ℝ X] [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)] [CompleteSpace Z] in
lemma Regular.has (h : Regular U K F) {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ K) :
    HasFDerivAt (fun z => F z y) (partialX F x y) x := by
  have hd : HasFDerivAt (fun z : X => (z,y)) (ContinuousLinearMap.inl ℝ _ _) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact ((h x hx y hy).differentiableAt (by simp)).hasFDerivAt.comp x hd

omit [CompleteSpace Z] in
lemma Regular.diffInt (h : Regular U K F) (hu : IsOpen U) (hk : IsCompact K)
    {x : X} (hx : x ∈ U) : HasFDerivAt (fun z => ∫ y in K, F z y)
      (∫ y in K, partialX F x y) x := by
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  have hc : ContinuousOn (Function.uncurry (partialX F)) (Metric.closedBall x r ×ˢ K) :=
    fun p hp => (h.dx p.1 (hrU hp.1) p.2 hp.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod hk).exists_bound_of_continuousOn hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := partialX F)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hr) ?_ (h.int hk hx)
    (h.dx.int hk hx).aestronglyMeasurable ?_ ?_ ?_
  · filter_upwards [hu.mem_nhds hx] with z hz using (h.int hk hz).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy z hz using hC (z,y) ⟨hz,hy⟩
  · exact (continuousOn_const.integrableOn_compact hk)
  · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy z hz using h.has (hrU hz) hy

lemma Regular.smooth (h : Regular U K F) (hu : IsOpen U) (hk : IsCompact K) :
    ContDiffOn ℝ ∞ (fun z => ∫ y in K, F z y) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing Z with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (h.diffInt hu hk hz).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun z hz => (h.diffInt hu hk hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih h.dx).congr fun z hz => (h.diffInt hu hk hz).fderiv
end Parameter

lemma extIntAdd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)]
    {K : Set Y} {F : Space d → Y → Form d k} {G : Y → Form d (k+1)}
    (hk : IsCompact K) (hf : Regular B K F) (hx : x ∈ B) (hg : IntegrableOn G K) :
    IntegrableOn (fun y => extDeriv (fun z => F z y) x + G y) K ∧
    extDeriv (fun z => ∫ y in K, F z y) x + (∫ y in K, G y) =
      ∫ y in K, extDeriv (fun z => F z y) x + G y := by
  let L := alternatizeUncurryFinCLM (n := k) ℝ (Space d) ℂ
  have hi := hf.dx.int hk hx
  have he : (fun y => extDeriv (fun z => F z y) x) =ᵐ[volume.restrict K]
      (fun y => L (partialX F x y)) := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    rw [extDeriv, (hf.has hx hy).fderiv]
    rfl
  have hm : IntegrableOn (fun y => extDeriv (fun z => F z y) x) K :=
    (L.integrable_comp hi).congr he.symm
  refine ⟨hm.add hg, ?_⟩
  rw [integral_add hm hg, integral_congr_ae he, L.integral_comp_comm hi,
    extDeriv, (hf.diffInt B.isOpen hk hx).fderiv]
  rfl

lemma smoothD (hw : ContDiffOn ℝ ∞ w B) : ContDiffOn ℝ ∞ (extDeriv w) B := by
  intro x hx
  exact ((alternatizeUncurryFinCLM (n := k) ℝ (Space d) ℂ).contDiff.contDiffAt.comp x
    ((hw.contDiffAt (B.isOpen.mem_nhds hx)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt

variable {w : Space d → Form d (k+1)}

lemma regularAlpha (hc : Convex ℝ (B : Set (Space d))) (hw : ContDiffOn ℝ ∞ w B) :
    Regular ((B : Set (Space d)) ×ˢ (B : Set (Space d))) (Icc (0:ℝ) 1)
      (fun p t => alpha w p.2 t p.1) := by
  intro p hp t ht
  have h := hw.contDiffAt (B.isOpen.mem_nhds (inside hc hp.2 hp.1 ht))
  let g : (Space d × Space d) × ℝ → Space d := fun z => path z.1.2 (z.1.1,z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g path; fun_prop
  let L : Form d (k+1) →L[ℝ] (Space d →L[ℝ] Form d k) := curryLeftLI.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  have hh := hL.contDiffAt.comp (p,t) (h.comp (p,t) hg.contDiffAt)
  exact (contDiffAt_snd.pow k).smul (hh.clm_apply (contDiffAt_fst.fst.sub contDiffAt_fst.snd))

def primitive (w : Space d → Form d (k+1)) (a x : Space d) :=
  ∫ t in Icc (0:ℝ) 1, alpha w a t x

lemma smoothPrimitive (hc : Convex ℝ (B : Set (Space d))) (hw : ContDiffOn ℝ ∞ w B) :
    ContDiffOn ℝ ∞ (fun p => primitive w p.2 p.1)
      ((B : Set (Space d)) ×ˢ (B : Set (Space d))) :=
  (regularAlpha hc hw).smooth (B.isOpen.prod B.isOpen) isCompact_Icc


/-- Integrate the time identity before averaging the base point. -/
lemma primitiveId (hc : Convex ℝ (B : Set (Space d))) (hw : ContDiffOn ℝ ∞ w B)
    (ha : a ∈ B) (hx : x ∈ B) :
    extDeriv (primitive w a) x + primitive (extDeriv w) a x = w x := by
  have hr : Regular (B : Set (Space d)) (Icc (0:ℝ) 1) (fun z t => alpha w a t z) := by
    intro z hz t ht
    let g : Space d × ℝ → (Space d × Space d) × ℝ := fun p => ((p.1,a),p.2)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    exact (regularAlpha hc hw (z,a) ⟨hz,ha⟩ t ht).comp (z,t) hg.contDiffAt
  have hi := (regularAlpha hc (smoothD hw)).int isCompact_Icc (x := (x,a)) ⟨hx,ha⟩
  obtain ⟨hint, he⟩ := extIntAdd isCompact_Icc hr hx hi
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => beta w a s x) (fun s hs => timeCalc (a := a) (x := x) (t := s)
      ((hw.contDiffAt (B.isOpen.mem_nhds (inside hc ha hx
        (by simpa [uIcc_of_le zero_le_one] using hs)))).differentiableAt (by simp)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← he] at hft
  have hz : (0:ℝ) • w a = 0 := by ext v; simp
  simp [beta, path, hz] at hft
  exact hft

lemma restrictSupport {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (θ : TestSpace ℂ B) (f : Space d → Z) (hf : ∀ y, θ y = 0 → f y = 0) :
    (∫ y in (B : Set (Space d)), f y) = ∫ y in tsupport θ, f y := by
  have h (y) (hy : y ∉ tsupport θ) : f y = 0 :=
    hf y (by by_contra hn; exact hy (subset_tsupport _ hn))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => h y
    (fun hu => hy (θ.tsupport_subset hu))), setIntegral_eq_integral_of_forall_compl_eq_zero h]

def weighted (θ : TestSpace ℂ B) (w : Space d → Form d (k+1)) (x a : Space d) :=
  θ a • primitive w a x

lemma eqR (θ : TestSpace ℂ B) (w : Space d → Form d (k+1)) :
    R θ w = fun z => ∫ y in tsupport θ, weighted θ w z y := by
  funext z
  simp only [R, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact restrictSupport θ (weighted θ w z) (fun y hy => by ext v; simp [weighted,hy])

lemma regWeighted (hc : Convex ℝ (B : Set (Space d))) (θ : TestSpace ℂ B)
    (hw : ContDiffOn ℝ ∞ w B) : Regular B (tsupport θ) (weighted θ w) := by
  intro z hz y hy
  have ht : ContDiff ℝ ∞ (fun p : Space d × Space d => θ p.2) := θ.contDiff.comp contDiff_snd
  exact ht.contDiffAt.smul ((smoothPrimitive hc hw).contDiffAt
    ((B.isOpen.prod B.isOpen).mem_nhds ⟨hz, θ.tsupport_subset hy⟩))

set_option maxHeartbeats 800000 in
theorem positiveProof : positive := by
  intro d k B hc θ hθ w hw
  rw [eqR, eqR]
  have hr := regWeighted hc θ hw
  refine ⟨hr.smooth B.isOpen θ.hasCompactSupport, fun x hx => ?_⟩
  have hi := (regWeighted hc θ (smoothD hw)).int θ.hasCompactSupport hx
  rw [(extIntAdd θ.hasCompactSupport hr hx hi).2]
  calc
    _ = ∫ a in tsupport θ, θ a • w x := by
      apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
      intro a ha
      have ha' := θ.tsupport_subset ha
      have hpa := ((smoothPrimitive hc hw).contDiffAt
        ((B.isOpen.prod B.isOpen).mem_nhds (x := (x,a)) ⟨hx,ha'⟩)).differentiableAt (by simp)
      have hg : DifferentiableAt ℝ (fun z : Space d => (z,a)) x := by fun_prop
      have hd : DifferentiableAt ℝ (primitive w a) x := by
        have hcomp := hpa.comp x hg
        exact hcomp
      change extDeriv (fun z => θ a • primitive w a z) x + θ a • primitive (extDeriv w) a x = θ a • w x
      rw [extDeriv, fderiv_fun_const_smul hd, alternatizeUncurryFin_smul, ← smul_add]
      exact congrArg (θ a • ·) (primitiveId hc hw ha' hx)
    _ = w x := by
      rw [integral_smul_const, ← restrictSupport θ θ (fun _ h => h), hθ, one_smul]

def scalar (f : Space d → ℂ) (z : Space d) : Form d 0 :=
  constOfIsEmpty ℝ (Space d) (Fin 0) (f z)

lemma smoothScalar {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B) :
    ContDiffOn ℝ ∞ (scalar f) B := by
  let L : ℂ →L[ℝ] Form d 0 := (constOfIsEmptyLIE ℝ (Space d) ℂ (Fin 0)).toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  exact hL.comp_contDiffOn hf

lemma primitiveZero (hc : Convex ℝ (B : Set (Space d))) {f : Space d → ℂ}
    (hf : ContDiffOn ℝ ∞ f B) (ha : a ∈ B) (hx : x ∈ B) :
    primitive (extDeriv (scalar f)) a x Fin.elim0 = f x - f a := by
  let L : Form d 0 →L[ℝ] ℂ := ContinuousAlternatingMap.apply ℝ _ _ Fin.elim0
  have hi := (regularAlpha hc (smoothD (smoothScalar hf))).int isCompact_Icc
    (x := (x,a)) ⟨hx,ha⟩
  change L (∫ t in Icc (0:ℝ) 1, alpha (extDeriv (scalar f)) a t x) = _
  rw [← L.integral_comp_comm hi, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (path a (x,t))) (L (alpha (extDeriv (scalar f)) a s x)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hh := (hf.contDiffAt (B.isOpen.mem_nhds (inside hc ha hx hs))).differentiableAt (by simp)
    have hp : HasDerivAt (fun t => path a (x,t)) (x-a) s := by
      simpa only [one_smul, path] using (((hasDerivAt_id' s).smul_const (x-a)).const_add a)
    unfold alpha scalar
    rw [extDeriv_constOfIsEmpty, pow_zero, one_smul]
    exact hh.hasFDerivAt.comp_hasDerivAt s hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (L.integrable_comp hi))]
  simp [path]

theorem degreeZeroProof : degreeZero := by
  intro d B hc θ hθ f hf x hx
  let L : Form d 0 →L[ℝ] ℂ := ContinuousAlternatingMap.apply ℝ _ _ Fin.elim0
  have hi := (regWeighted hc θ (smoothD (smoothScalar hf))).int θ.hasCompactSupport hx
  change L (R θ (extDeriv (scalar f)) x) = _
  rw [eqR, ← L.integral_comp_comm hi]
  have ht := θ.contDiff.continuous.continuousOn (s := tsupport θ)
  have hfK := hf.continuousOn.mono θ.tsupport_subset
  have hk : IsCompact (tsupport θ) := θ.hasCompactSupport
  calc
    _ = ∫ a in tsupport θ, θ a * f x - θ a * f a := by
      apply setIntegral_congr_fun hk.measurableSet
      intro a ha
      change θ a * (primitive (extDeriv (scalar f)) a x Fin.elim0) = _
      rw [primitiveZero hc hf (θ.tsupport_subset ha) hx, mul_sub]
    _ = _ := by
      rw [integral_sub (f := fun a => θ a * f x) (g := fun a => θ a * f a) ((ht.mul continuousOn_const).integrableOn_compact hk)
        ((ht.mul hfK).integrableOn_compact hk), integral_mul_const,
        ← restrictSupport θ θ (fun _ h => h), hθ, one_mul,
        restrictSupport θ (fun a => θ a * f a) (fun _ h => by simp [h])]

/-- The ball case of AN11-C02-08. The normalized test already forces nonemptiness. -/
theorem ballIdentities (c : Space d) (r : ℝ)
    (θ : TestSpace ℂ (⟨Metric.ball c r, Metric.isOpen_ball⟩ : Opens (Space d)))
    (hθ : (∫ a in Metric.ball c r, θ a) = 1) :
    (∀ u : Space d → Form d (k+1), ContDiffOn ℝ ∞ u (Metric.ball c r) →
      ContDiffOn ℝ ∞ (R θ u) (Metric.ball c r) ∧
      ∀ z ∈ Metric.ball c r, extDeriv (R θ u) z + R θ (extDeriv u) z = u z) ∧
    (∀ f : Space d → ℂ, ContDiffOn ℝ ∞ f (Metric.ball c r) →
      ∀ z ∈ Metric.ball c r, R θ (extDeriv (scalar f)) z Fin.elim0 =
        f z - ∫ a in Metric.ball c r, θ a * f a) :=
  ⟨positiveProof (B := ⟨Metric.ball c r, Metric.isOpen_ball⟩) (k := k) (convex_ball c r) θ hθ,
   degreeZeroProof (B := ⟨Metric.ball c r, Metric.isOpen_ball⟩) (convex_ball c r) θ hθ⟩

end JointAnalysis.AN11.Radial
