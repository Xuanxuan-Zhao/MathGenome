import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothApprox
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothHomotopy
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TransposeHomotopy

noncomputable section
open P102.U4 MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Poincare
open Radial Expected
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d k : ℕ} {B : Opens (Space d)}

abbrev Arr (B : Opens (Space d)) (k : ℕ) := (Fin k → Fin d) → TestSpace ℂ B → ℂ
def arr (u : ScalarForm B k) : Arr B k := fun I φ => coefficient u I φ
def frame (I : Fin k → Fin d) := fun i => coordinateVector d (I i)
def comp (w : Space d → Form d k) (I : Fin k → Fin d) (x : Space d) := w x (frame I)
def pair (f : Space d → ℂ) (φ : TestSpace ℂ B) := ∫ x, f x * φ x
def reg (B : Opens (Space d)) (w : Space d → Form d k) : Arr B k :=
  fun I => pair (comp w I)
def D (u : Arr B k) : Arr B (k+1) := fun I φ =>
  ∑ j : Fin (k+1), (-1 : ℤ)^j.val • (-u (j.removeNth I) (testPartialWord B [I j] φ))
def T (θ : TestSpace ℂ B) (hc : Convex ℝ (B : Set (Space d))) (k : ℕ) :=
  fun j => Homotopy.testMap θ j k hc
def H (θ : TestSpace ℂ B) (hc : Convex ℝ (B : Set (Space d))) (u : Arr B (k+1)) :
    Arr B k := fun I φ => ∑ j, u (Fin.cons j I) (T θ hc k j φ)

lemma arrD (u : ScalarForm B k) : arr (exteriorD u) = D (arr u) := by
  funext I φ
  unfold arr D coefficient exteriorD
  rw [exteriorD_coefficient, sum_apply]
  rfl

lemma arr_inj {u η : ScalarForm B k} (h : arr u = arr η) : u = η :=
  coefficientExt fun I => ContinuousLinearMap.ext fun φ => congrFun (congrFun h I) φ

lemma compSmooth {w : Space d → Form d k} (hw : ContDiffOn ℝ ∞ w B) (I) :
    ContDiffOn ℝ ∞ (comp w I) B :=
  (ContinuousAlternatingMap.apply ℝ (Space d) ℂ (frame I)).contDiff.comp_contDiffOn hw

lemma integ {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B) (φ : TestSpace ℂ B) :
    Integrable (fun x => f x * φ x) := by
  simp_rw [mul_comm (f _)]
  exact φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
    (hf.continuousOn.locallyIntegrableOn B.isOpen.measurableSet)

lemma pairEq {f g : Space d → ℂ} (h : EqOn f g B) (φ : TestSpace ℂ B) :
    pair f φ = pair g φ := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : φ x = 0
  · simp [hx]
  rw [h (φ.tsupport_subset (subset_tsupport _ hx))]

lemma pairReg {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B) (φ : TestSpace ℂ B) :
    regularDistribution B f φ = pair f φ := by
  rw [regular_pairing d ℂ B f (hf.continuousOn.locallyIntegrableOn B.isOpen.measurableSet)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))]

lemma regD {w : Space d → Form d k} (hw : ContDiffOn ℝ ∞ w B) :
    reg B (extDeriv w) = D (reg B w) := by
  funext I φ
  let f (j : Fin (k+1)) := comp w (j.removeNth I)
  let g (j : Fin (k+1)) (x : Space d) := fderiv ℝ (f j) x (coordinateVector d (I j))
  have hf (j) : ContDiffOn ℝ ∞ (f j) B := compSmooth hw _
  have hg (j) : ContDiffOn ℝ ∞ (g j) B :=
    ((hf j).fderiv_of_isOpen B.isOpen (by simp)).clm_apply contDiffOn_const
  let a (j : Fin (k+1)) : ℂ := ((-1 : ℤ)^j.val : ℤ)
  have he : EqOn (comp (extDeriv w) I) (fun x => ∑ j, a j * g j x) B := by
    intro x hx
    unfold comp
    rw [extDeriv_apply ((hw.contDiffAt (B.isOpen.mem_nhds hx)).differentiableAt (by simp))]
    simp only [zsmul_eq_mul]
    rfl
  change pair _ φ = _
  rw [pairEq he φ]
  unfold pair D
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (integ (hg j) φ).const_mul (a j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, zsmul_eq_mul]
  congr 1
  have h := integral_test_mul_partial B ((hf j).of_le (m := 1) (by simp)) (I j) φ
  simpa only [mul_comm, reg, pair, f, g] using h

lemma altContinuous (a : ArrayForm d k ℂ) : Continuous a := by
  let b := Pi.basisFun ℂ (Fin d)
  have e : ⇑a = fun v : Fin k → Fin d → ℂ =>
      ∑ I : Fin k → Fin d, (∏ i, v i (I i)) • a (fun i => b (I i)) := by
    funext v
    have h := a.toMultilinearMap.map_sum (α := fun _ => Fin d)
      (fun i j => b.repr (v i) j • b j)
    simp only [Module.Basis.sum_repr, MultilinearMap.map_smul_univ] at h
    exact h
  rw [e]
  fun_prop

def realForm (a : ArrayForm d k ℂ) : Form d k :=
  let A : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ :=
    ⟨⟨a.toMultilinearMap, altContinuous a⟩, a.map_eq_zero_of_eq'⟩
  (A.restrictScalars ℝ).compContinuousLinearMap
    (ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj j))

lemma realCoeff (a : ArrayForm d k ℂ) (I : Fin k → Fin d) :
    realForm a (frame I) = coefficient a I := by
  change a (fun i j => (↑(coordinateVector d (I i) j) : ℂ)) = a _
  congr 1
  funext i j
  simp [coordinateVector, Pi.single_apply, apply_ite Complex.ofReal]

def Weak (v : ℕ → Arr B k) (u : Arr B k) :=
  ∀ I φ, Tendsto (fun n => v n I φ) atTop (𝓝 (u I φ))

lemma Weak.diff {v : ℕ → Arr B k} {u} (h : Weak v u) :
    Weak (fun n => D (v n)) (D u) := by
  intro I φ
  unfold D
  simp only [zsmul_eq_mul]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (h _ _).neg

lemma Weak.hom {v : ℕ → Arr B (k+1)} {u} (h : Weak v u)
    (θ : TestSpace ℂ B) (hc : Convex ℝ (B : Set (Space d))) :
    Weak (fun n => H θ hc (v n)) (H θ hc u) :=
  fun _ _ => tendsto_finsetSum _ fun _ _ => h _ _

/-- Use one finite set of basis vectors for all coefficients, preserving alternation. -/
lemma density (u : ScalarForm B k) :
    ∃ w : ℕ → Space d → Form d k, (∀ n, ContDiffOn ℝ ∞ (w n) B) ∧
      Weak (fun n => reg B (w n)) (arr u) := by
  classical
  let b := Module.Free.chooseBasis ℂ (DistributionSpace ℂ B)
  let s := Finset.univ.biUnion fun I => (b.repr (coefficient u I)).support
  let A := fun i => realForm ((b.coord i).compAlternatingMap u)
  choose f hf hl using fun i => smoothApprox B (b i)
  refine ⟨fun n x => ∑ i ∈ s, f i n x • A i,
    fun n => ContDiffOn.sum fun i _ => (hf i n).smul contDiffOn_const, ?_⟩
  intro I φ
  have hs : (b.repr (coefficient u I)).support ⊆ s :=
    Finset.subset_biUnion_of_mem (fun I => (b.repr (coefficient u I)).support)
      (Finset.mem_univ I)
  have e : ∑ i ∈ s, b.repr (coefficient u I) i • b i = coefficient u I := by
    rw [← Finsupp.sum_of_support_subset (b.repr (coefficient u I)) hs (fun i c => c • b i) (fun i _ => zero_smul ℂ (b i))]
    exact b.linearCombination_repr _
  have ev (i) : A i (frame I) = b.repr (coefficient u I) i :=
    realCoeff _ _
  have lim : Tendsto (fun n => ∑ i ∈ s, b.repr (coefficient u I) i *
      regularDistribution B (f i n) φ) atTop (𝓝 (arr u I φ)) := by
    change Tendsto _ _ (𝓝 (coefficient u I φ))
    conv_rhs => rw [← e, sum_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hl i φ)
  apply lim.congr
  intro n
  unfold reg pair comp
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ev, smul_eq_mul, Finset.sum_mul]
  have hi (i) : Integrable (fun x => f i n x * b.repr (coefficient u I) i * φ x) := by
    simp_rw [mul_right_comm (f i n _) _ (φ _)]
    exact (integ (hf i n) φ).mul_const _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairReg (hf i n), pair, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem squareZero : Expected.squareZero := by
  intro d k B u
  obtain ⟨w, hw, hl⟩ := density u
  apply arr_inj
  rw [arrD, arrD]
  funext I φ
  apply tendsto_nhds_unique (hl.diff.diff I φ)
  apply tendsto_const_nhds.congr
  intro n
  dsimp only
  rw [← regD (hw n), ← regD (smoothD (hw n))]
  change 0 = pair _ _
  symm
  trans pair (fun _ => 0) φ
  · apply pairEq
    intro x hx
    unfold comp
    rw [extDeriv_extDeriv_apply ((hw n).contDiffAt (B.isOpen.mem_nhds hx)) (by simp)]
    rfl
  simp [pair]

def part (k : ℕ) (j : Fin d) (f : Space d → ℂ) (p : Space d × Space d) (t : ℝ) :=
  t^k • ((↑(p.1 j - p.2 j) : ℂ) * f (path p.2 (p.1,t)))

def avg (θ : TestSpace ℂ B) (k : ℕ) (j : Fin d) (f : Space d → ℂ) (x a : Space d) :=
  θ a * ∫ t in Icc (0:ℝ) 1, part k j f (x,a) t

variable (hc : Convex ℝ (B : Set (Space d))) (θ : TestSpace ℂ B)
include hc in
lemma partReg (k : ℕ) (j : Fin d) {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B) :
    Regular ((B : Set (Space d)) ×ˢ (B : Set (Space d))) (Icc (0:ℝ) 1) (part k j f) := by
  intro p hp t ht
  let g : (Space d × Space d) × ℝ → Space d := fun z => path z.1.2 (z.1.1,z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g path; fun_prop
  have h := (hf.contDiffAt (B.isOpen.mem_nhds (inside hc hp.2 hp.1 ht))).comp (p,t) hg.contDiffAt
  let l := fun z : (Space d × Space d) × ℝ => Complex.ofRealCLM
    ((EuclideanSpace.proj j : Space d →L[ℝ] ℝ) z.1.1 - (EuclideanSpace.proj j : Space d →L[ℝ] ℝ) z.1.2)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  exact (contDiffAt_snd.pow k).smul (hl.contDiffAt.mul h)

include hc in
lemma avgReg (k : ℕ) (j : Fin d) {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B) :
    Regular B (tsupport θ) (avg θ k j f) := by
  intro x hx a ha
  have h := (partReg hc k j hf).smooth (B.isOpen.prod B.isOpen) isCompact_Icc
  exact (θ.contDiff.contDiffAt.comp (x,a) contDiffAt_snd).mul (h.contDiffAt
    ((B.isOpen.prod B.isOpen).mem_nhds ⟨hx, θ.tsupport_subset ha⟩))

def av (θ : TestSpace ℂ B) (k : ℕ) (j : Fin d) (f : Space d → ℂ) (x : Space d) :=
  ∫ a in tsupport θ, avg θ k j f x a

include hc in
lemma pairAv (k : ℕ) (j : Fin d) {f : Space d → ℂ} (hf : ContDiffOn ℝ ∞ f B)
    (φ : TestSpace ℂ B) : pair f (T θ hc k j φ) = pair (av θ k j f) φ := by
  classical
  let g : SmoothFunctions ℂ B := ⟨(B : Set (Space d)).indicator f,
    hf.congr (fun x hx => indicator_of_mem hx _), fun x hx => indicator_of_notMem hx _⟩
  have e : EqOn g.val f B := fun x hx => indicator_of_mem hx _
  rw [← pairEq e]
  trans pair (averagedComponent θ k j g) φ
  · exact Homotopy.smooth_pairing θ φ j hc k g
  apply pairEq
  intro x hx
  unfold av
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha => by
    simp [avg, image_eq_zero_of_notMem_tsupport ha])]
  unfold averagedComponent
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : θ a = 0
  · simp [avg, ha]
  unfold avg
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  unfold part
  rw [← e (inside hc (θ.tsupport_subset (subset_tsupport _ ha)) hx ht)]
  rfl

lemma alphaSum (w : Space d → Form d (k+1)) (I : Fin k → Fin d) (x a : Space d) (t : ℝ) :
    alpha w a t x (frame I) = ∑ j, part k j (comp w (Fin.cons j I)) (x,a) t := by
  let L := (w (path a (x,t))).curryLeft
  change t^k • L (x-a) (frame I) = _
  have e : ∑ j, (x j - a j) • coordinateVector d j = x-a := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (x-a)
  have h := congrArg L e
  rw [map_sum] at h
  rw [← h, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ContinuousAlternatingMap.smul_apply, Complex.real_smul]
  have he : frame (Fin.cons j I) = Fin.cons (coordinateVector d j) (frame I) := by
    funext i
    cases i using Fin.cases <;> simp [frame]
  unfold part comp
  rw [he]
  rfl

include hc in
lemma regH {w : Space d → Form d (k+1)} (hw : ContDiffOn ℝ ∞ w B) :
    reg B (R θ w) = H θ hc (reg B w) := by
  funext I φ
  let f (j : Fin d) := comp w (Fin.cons j I)
  have hf (j) : ContDiffOn ℝ ∞ (f j) B := compSmooth hw _
  have ha (j) := avgReg hc θ k j (hf j)
  have hs (j) : ContDiffOn ℝ ∞ (av θ k j (f j)) B :=
    (ha j).smooth B.isOpen θ.hasCompactSupport
  have e : EqOn (comp (R θ w) I) (fun x => ∑ j, av θ k j (f j) x) B := by
    intro x hx
    let L := ContinuousAlternatingMap.apply ℝ (Space d) ℂ (frame I)
    rw [comp, eqR]
    change L (∫ a in tsupport θ, weighted θ w x a) = _
    rw [← L.integral_comp_comm ((regWeighted hc θ hw).int θ.hasCompactSupport hx)]
    dsimp only [av]
    rw [← integral_finsetSum _ (fun j _ => (ha j).int θ.hasCompactSupport hx)]
    apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
    intro a ha'
    have hp : (x,a) ∈ (B : Set (Space d)) ×ˢ (B : Set (Space d)) :=
      ⟨hx, θ.tsupport_subset ha'⟩
    change θ a * L (primitive w a x) = ∑ j, θ a * ∫ t in Icc (0:ℝ) 1, part k j (f j) (x,a) t
    rw [← Finset.mul_sum, primitive,
      ← L.integral_comp_comm ((regularAlpha hc hw).int isCompact_Icc hp),
      ← integral_finsetSum _ (fun j _ => (partReg hc k j (hf j)).int isCompact_Icc hp)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall (alphaSum w I x a))
  change pair _ φ = ∑ j, pair (f j) (T θ hc k j φ)
  rw [pairEq e]
  simp_rw [fun j => pairAv hc θ k j (hf j) φ]
  unfold pair
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => integ (hs j) φ

variable (hn : (∫ a in (B : Set (Space d)), θ a) = 1)
include hc hn in
lemma homotopy (u : ScalarForm B (k+1)) (I) (φ : TestSpace ℂ B) :
    D (H θ hc (arr u)) I φ + H θ hc (D (arr u)) I φ = arr u I φ := by
  obtain ⟨w, hw, hl⟩ := density u
  apply tendsto_nhds_unique (((hl.hom θ hc).diff I φ).add ((hl.diff.hom θ hc) I φ))
  apply (hl I φ).congr
  intro n
  dsimp only
  obtain ⟨hr, he⟩ := positiveProof hc θ hn (w n) (hw n)
  rw [← regH hc θ (hw n), ← regD hr, ← regD (hw n), ← regH hc θ (smoothD (hw n))]
  unfold reg pair
  rw [← integral_add (integ (compSmooth (smoothD hr) I) φ)
    (integ (compSmooth (positiveProof hc θ hn _ (smoothD (hw n))).1 I) φ)]
  simp_rw [← add_mul]
  apply pairEq (f := comp (w n) I) _ φ
  intro x hx
  unfold comp
  rw [← he x hx]
  rfl

include hc hn in
lemma zeroHomotopy (u : DistributionSpace ℂ B) (φ : TestSpace ℂ B) :
    H θ hc (D (arr (zeroDegree d _ u))) Fin.elim0 φ = u φ - u θ * ∫ x, φ x := by
  obtain ⟨f, hf, hl⟩ := smoothApprox B u
  have h : Weak (fun n => reg B (scalar (f n))) (arr (zeroDegree d _ u)) := by
    intro I ψ
    apply (hl ψ).congr
    intro n
    exact pairReg (hf n) ψ
  apply tendsto_nhds_unique ((h.diff.hom θ hc) Fin.elim0 φ)
  apply ((hl φ).sub ((hl θ).mul tendsto_const_nhds)).congr
  intro n
  dsimp only
  rw [← regD (smoothScalar (hf n)), ← regH hc θ (smoothD (smoothScalar (hf n))),
    pairReg (hf n), pairReg (hf n)]
  have e : EqOn (comp (R θ (extDeriv (scalar (f n)))) Fin.elim0)
      (fun x => f n x - pair (f n) θ) B := by
    intro x hx
    unfold comp
    rw [show frame (d := d) (k := 0) Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _]
    refine (degreeZeroProof hc θ hn _ (hf n) x hx).trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => ha (θ.tsupport_subset h))])]
    simp only [pair, mul_comm]
  rw [reg, pairEq e]
  unfold pair
  simp_rw [sub_mul]
  rw [integral_sub (integ (hf n) φ) (integ contDiffOn_const φ), integral_const_mul]

lemma normalized (b : Space d) (r : ℝ) (hb : (B : Set (Space d)) = Metric.ball b r)
    (hr : 0 < r) : ∃ θ : TestSpace ℂ B, (∫ a in (B : Set (Space d)), θ a) = 1 := by
  let g : ContDiffBump b := ⟨r/4, r/2, by positivity, by linarith⟩
  let ψ : TestSpace ℝ B := {
    toFun := g.normed volume
    contDiff' := g.contDiff_normed
    hasCompactSupport' := g.hasCompactSupport_normed
    tsupport_subset' := by
      rw [g.tsupport_normed_eq, hb]
      exact Metric.closedBall_subset_ball (show r/2 < r by linarith) }
  let χ := complexifyTest B ψ
  refine ⟨χ, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha =>
    image_eq_zero_of_notMem_tsupport (fun h => ha (χ.tsupport_subset h)))]
  change (∫ a, (↑(g.normed volume a) : ℂ)) = 1
  rw [integral_complex_ofReal, g.integral_normed, Complex.ofReal_one]

lemma emptyTest (b : Space d) (r : ℝ) (hb : (B : Set (Space d)) = Metric.ball b r)
    (hr : ¬ 0 < r) (φ : TestSpace ℂ B) : φ = 0 := by
  apply TestFunction.ext
  intro x
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hx := φ.tsupport_subset h
  rw [hb, Metric.mem_ball] at hx
  exact hr (dist_nonneg.trans_lt hx)

lemma globalExact (b : Space d) (r : ℝ) (hb : (B : Set (Space d)) = Metric.ball b r)
    (u : ScalarForm B (k+1)) (hu : exteriorD u = 0) :
    ∃ v : ScalarForm B k, exteriorD v = u := by
  by_cases hr : 0 < r
  · obtain ⟨ψ, hψ⟩ := normalized b r hb hr
    have hc' : Convex ℝ (B : Set (Space d)) := hb.symm ▸ convex_ball b r
    refine ⟨transposeForm (T ψ hc' k) u, arr_inj ?_⟩
    rw [arrD]
    have e : arr (transposeForm (T ψ hc' k) u) = H ψ hc' (arr u) :=
      funext fun I => funext fun φ => transposeForm_coeff _ _ I φ
    rw [e]
    funext I φ
    have h := homotopy hc' ψ hψ u I φ
    rw [← arrD, hu] at h
    have hz : H ψ hc' (arr (0 : ScalarForm B (k+2))) I φ = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rwa [hz, add_zero] at h
  refine ⟨0, arr_inj ?_⟩
  funext I φ
  rw [emptyTest b r hb hr φ]
  simp [arr]

theorem ballExact : Expected.ballExact := by
  intro d k B b r hb u hu
  obtain ⟨v, hv⟩ := globalExact b r hb u hu
  refine ⟨⟨v, hv⟩, fun V h => ?_⟩
  let L : DistributionSpace ℂ B →ₗ[ℂ] DistributionSpace ℂ V := (ContinuousLinearMap.precomp ℂ (zeroExtension ℂ h)).toLinearMap
  refine ⟨L.compAlternatingMap v, fun I => ContinuousLinearMap.ext fun φ => ?_⟩
  rw [← hv]
  change arr (exteriorD (L.compAlternatingMap v)) I φ =
    arr (exteriorD v) I (zeroExtension ℂ h φ)
  rw [arrD, arrD]
  apply Finset.sum_congr rfl
  intro j _
  have he : zeroExtension ℂ h (testPartialWord V [I j] φ) =
      testPartialWord B [I j] (zeroExtension ℂ h φ) := by
    apply TestFunction.ext
    intro x
    simp [zeroExtension, TestFunction.monoCLM_apply, h, testPartialWord_coe]
  rw [← he]
  rfl

theorem ballConstant : Expected.ballConstant := by
  intro d B b r hb u hu
  by_cases hr : 0 < r
  · obtain ⟨ψ, hψ⟩ := normalized b r hb hr
    have hc' : Convex ℝ (B : Set (Space d)) := hb.symm ▸ convex_ball b r
    refine ⟨u ψ, fun φ => sub_eq_zero.mp ?_⟩
    rw [← zeroHomotopy hc' ψ hψ u φ]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro i _
    let I : Fin 1 → Fin d := Fin.cons j Fin.elim0
    have h : coeffPartial (I i) u (T ψ hc' 0 j φ) = 0 := by
      rw [show coeffPartial (I i) u = 0 from hu _]
      rfl
    exact (congrArg (fun z : ℂ => (-1 : ℤ)^i.val • z) h).trans (smul_zero _)
  refine ⟨0, fun φ => ?_⟩
  rw [emptyTest b r hb hr φ, map_zero, zero_mul]

end JointAnalysis.AN11.Poincare
