import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_BASIC
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RealStokes
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Collar
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundaryAdjoint
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.D01_BASIC
open FormCalculus BoundaryAdjoint
variable {n q : ℕ}

def pair (q : ℕ) (a b : CoordForm n ℂ) : ℂ :=
  ∑ I : AntiIndex n q, a ∅ I.val * conj (b ∅ I.val)

lemma wedge_pair (q : ℕ) (i : Fin n) (a b : CoordForm n ℂ) :
    pair (q+1) (leftWedge (dzBar i) a) b = pair q a (signedZBar i b) := by
  simp only [pair, createBar, destroyBar, card_empty, pow_zero, one_mul, smul_eq_mul,
    apply_ite (conj : ℂ → ℂ), map_zero, ite_mul, zero_mul, mul_ite, mul_zero, ← sum_filter]
  rw [← sum_filter_of_ne (p := fun I : AntiIndex n q => i ∉ I.val) (s := univ)
    (by intro I _ h hi; simp [hi] at h)]
  apply sum_bij' (fun I h => (⟨I.val.erase i, by
    rw [card_erase_of_mem (mem_filter.mp h).2, I.property]; rfl⟩ : AntiIndex n q))
    (fun J h => (⟨insert i J.val, by
      rw [card_insert_of_notMem (mem_filter.mp h).2, J.property]⟩ : AntiIndex n (q+1)))
  · intro I h
    apply Subtype.ext
    exact insert_erase (mem_filter.mp h).2
  · intro J h
    apply Subtype.ext
    exact erase_insert (mem_filter.mp h).2
  · intro I h
    simp [insert_erase (mem_filter.mp h).2, rankSign_erase, show ∀ J, conj (rankSign i J) =
      rankSign i J by simp [rankSign]]
    ring
  · simp
  · simp

lemma flip_pair (q : ℕ) (a b : CoordForm n ℂ) :
    conj (pair q a b) = pair q b a := by
  simp [pair, mul_comm]

lemma car_pair (q : ℕ) (i j : Fin n) (a b : CoordForm n ℂ) :
    pair (q+2) (leftWedge (dzBar i) a) (leftWedge (dzBar j) b) +
    pair q (signedZBar j a) (signedZBar i b) =
      if i = j then pair (q+1) a b else 0 := by
  rw [wedge_pair, ← flip_pair q, ← wedge_pair q, flip_pair]
  have e (u v : CoordForm n ℂ) : pair (q+1) a u + pair (q+1) a v =
      pair (q+1) a (u+v) := by simp [pair, mul_add, sum_add_distrib]
  rw [e, coordinateCAR]
  split <;> simp [pair]

theorem exterior_square (q : ℕ) (a : Fin n → CoordForm n ℂ) :
    pair (q+2) (∑ i, leftWedge (dzBar i) (a i)) (∑ i, leftWedge (dzBar i) (a i)) +
    (∑ j, ∑ i, pair q (signedZBar j (a i)) (signedZBar i (a j))) =
    ∑ i, pair (q+1) (a i) (a i) := by
  have e (b c : Fin n → CoordForm n ℂ) :
      pair (q+2) (∑ i, b i) (∑ j, c j) = ∑ j, ∑ i, pair (q+2) (b i) (c j) := by
    simp only [pair, Finset.sum_apply, map_sum, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e, ← sum_add_distrib]
  simp only [← sum_add_distrib, car_pair, sum_ite_eq', mem_univ, ite_true]

def liftForm (v : Cn n → AntiFiber n q) : FunctionForm n :=
  fun I J z => antiCoord q I J (v z)

def jet (v : Cn n → AntiFiber n q) (z : Cn n) (j : Fin n) : CoordForm n ℂ :=
  fun I J => partialZBar j (liftForm v I J) z

lemma jet_apply (v : Cn n → AntiFiber n q) (z : Cn n) (j : Fin n) (I : AntiIndex n q) :
    jet v z j ∅ I.val = partialZBar j (fun x => v x I) z := by
  unfold jet liftForm
  simp [antiCoord, I.property]

lemma jet_contract (v : Cn n → AntiFiber n (q+1)) (z : Cn n) (j k : Fin n)
    (J : AntiIndex n q) :
    signedZBar j (jet v z k) ∅ J.val =
      partialZBar k (fun x => signedCoeff j J (v x)) z := by
  by_cases h : j ∈ J.val
  · simp [signedZBar, h, signedCoeff, partialZBar, partialX, partialY, lineDeriv]
  have hc : (insert j J.val).card = q+1 := by rw [card_insert_of_notMem h,J.property]
  unfold jet liftForm
  simp [signedZBar, h, signedCoeff, antiCoord, hc]
  rcases neg_one_pow_eq_or ℂ (J.val.filter (· < j)).card with e|e <;>
    simp [e, partialZBar, partialX, partialY, lineDeriv]; ring

lemma jet_wedge (v : Cn n → AntiFiber n q) (z : Cn n) (K : Finset (Fin n)) :
    (∑ i, leftWedge (dzBar i) (jet v z i)) ∅ K = formDelBar (liftForm v) ∅ K z := by
  simp only [formDelBar, formDerivative, Finset.sum_apply, createBar]
  apply sum_congr rfl
  intro i _
  split <;> rfl

def coeff (v : Cn n → AntiFiber n (q+1)) (J : AntiIndex n q) (j : Fin n) :=
  fun z => signedCoeff j J (v z)

def dw (v : Cn n → AntiFiber n (q+1)) (K : AntiIndex n (q+2)) :=
  formDelBar (liftForm v) ∅ K.val

theorem pointwise (v : Cn n → AntiFiber n (q+1)) (z : Cn n) :
    (∑ K, dw v K z * conj (dw v K z)) +
    (∑ J, ∑ j, ∑ k, partialZBar k (coeff v J j) z * conj (partialZBar j (coeff v J k) z)) =
    ∑ I, ∑ j, partialZBar j (fun x => v x I) z * conj (partialZBar j (fun x => v x I) z) := by
  have h := exterior_square q (jet v z)
  simp only [pair, jet_wedge, jet_contract, jet_apply] at h
  unfold dw coeff
  rw [sum_comm (f := fun I j => partialZBar j (fun x => v x I) z *
      conj (partialZBar j (fun x => v x I) z)), ← h]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {G : Set (Cn n)} {φ : Cn n → ℝ} {f g : Cn n → ℂ}

def Extends (G : Set (Cn n)) (f : Cn n → ℂ) :=
  ∃ g, ContinuousOn g (closure G) ∧ Set.EqOn g f G

lemma Extends.cont (h : ContinuousOn f (closure G)) : Extends G f := ⟨f,h,Set.eqOn_refl ..⟩

lemma Extends.sum {ι : Type} [Fintype ι] {a : ι → Cn n → ℂ}
    (h : ∀ i, Extends G (a i)) : Extends G (fun z => ∑ i, a i z) := by
  unfold Extends at *
  choose b hb eb using h
  exact ⟨fun z => ∑ i, b i z, continuousOn_finsetSum _ (fun i _ => hb i),
    fun z hz => sum_congr rfl fun i _ => eb i hz⟩

lemma Extends.scale (c : ℂ) (h : Extends G f) : Extends G (fun z => c * f z) := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨_, continuousOn_const.mul ha, fun z hz => congrArg (c * ·) (ea hz)⟩

lemma Extends.bar (ho : IsOpen G) (hf : C1UpToClosure G f) (j : Fin n) :
    Extends G (partialZBar j f) := by
  obtain ⟨a,ha,ea⟩ := RealStokes.derivativeExtension hf (Pi.single j 1)
  obtain ⟨b,hb,eb⟩ := RealStokes.derivativeExtension hf (Pi.single j Complex.I)
  refine ⟨fun x => (a x + Complex.I * b x) / 2,
    (ha.add (continuousOn_const.mul hb)).div_const _, ?_⟩
  intro x hx
  have hd := (hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)
  simp only [ea hx, eb hx, partialZBar, partialX, partialY, hd.lineDeriv_eq_fderiv]

lemma Extends.weight (hf : Extends G f) (hg : Extends G g) (hp : UpToClosure 2 G φ) :
    Extends G (fun z => f z * conj (g z) * Real.exp (-φ z)) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨fun z => a z * conj (b z) * Real.exp (-φ z),
    (ha.mul (Complex.continuous_conj.comp_continuousOn hb)).mul
      (Complex.continuous_ofReal.comp_continuousOn hp.1.neg.rexp), ?_⟩
  intro x hx
  simp only [ea hx, eb hx]

lemma Extends.int (hf : Extends G f) (hG : SmoothBoundedDomain G) :
    Integrable f ((lebesgueVolume n).restrict G) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ((ha.integrableOn_compact (μ := volume) hG.2.1.isCompact_closure).mono_set
    subset_closure).congr_fun ea hG.1.1.measurableSet

variable {v : Cn n → AntiFiber n (q+1)}

lemma component (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (I : AntiIndex n (q+1)) :
    C1UpToClosure G (fun z => v z I) :=
  ⟨(hv I).1, (hv I).2.1.of_le (by simp),
    fun i hi => (hv I).2.2 i (hi.trans (by simp))⟩

lemma mixed_ext (ho : IsOpen G) (hv : ∀ I, UpToClosure ∞ G (fun z => v z I))
    (J : AntiIndex n q) (j k : Fin n) : Extends G (partialZBar k (coeff v J j)) := by
  unfold coeff
  rw [show partialZBar k (fun x => signedCoeff j J (v x)) =
      fun z => signedZBar j (jet v z k) ∅ J.val from funext fun z => (jet_contract v z j k J).symm]
  by_cases h : j ∈ J.val
  · simp only [signedZBar,h,ite_true]
    exact .cont continuousOn_const
  let I : AntiIndex n (q+1) := ⟨insert j J.val, by rw [card_insert_of_notMem h,J.property]⟩
  simp only [destroyBar,h,ite_false,smul_eq_mul]
  apply Extends.scale
  change Extends G (fun z => jet v z k ∅ I.val)
  simp only [jet_apply]
  exact .bar ho (component hv I) k

lemma dw_ext (ho : IsOpen G) (hv : ∀ I, UpToClosure ∞ G (fun z => v z I))
    (K : AntiIndex n (q+2)) : Extends G (dw v K) := by
  rw [show dw v K = fun z => (∑ i, leftWedge (dzBar i) (jet v z i)) ∅ K.val from
    funext fun z => (jet_wedge v z K.val).symm]
  simp only [Finset.sum_apply]
  apply Extends.sum
  intro j
  by_cases h : j ∈ K.val
  · let I : AntiIndex n (q+1) := ⟨K.val.erase j, by rw [card_erase_of_mem h,K.property]; rfl⟩
    simp only [createBar,h,ite_true,smul_eq_mul]
    apply Extends.scale
    change Extends G (fun z => jet v z j ∅ I.val)
    simp only [jet_apply]
    exact .bar ho (component hv I) j
  · simp only [createBar,h,ite_false]
    exact .cont continuousOn_const

def bracket (G : Set (Cn n)) (φ : Cn n → ℝ) (f g : Cn n → ℂ) :=
  ∫ z in G, f z * conj (g z) * Real.exp (-φ z) ∂lebesgueVolume n

def Evaluates (G : Set (Cn n)) (φ : Cn n → ℝ) (f : Cn n → ℂ) (c : ℂ) :=
  Integrable (fun z => f z * Real.exp (-φ z)) ((lebesgueVolume n).restrict G) ∧
  (∫ z in G, f z * Real.exp (-φ z) ∂lebesgueVolume n) = c

lemma Evaluates.prod (hG : SmoothBoundedDomain G) (hp : UpToClosure 2 G φ)
    (hf : Extends G f) (hg : Extends G g) :
    Evaluates G φ (fun z => f z * conj (g z)) (bracket G φ f g) :=
  ⟨(hf.weight hg hp).int hG,rfl⟩

lemma Evaluates.sum {ι : Type} [Fintype ι] {a : ι → Cn n → ℂ} {c : ι → ℂ}
    (h : ∀ i, Evaluates G φ (a i) (c i)) :
    Evaluates G φ (fun z => ∑ i, a i z) (∑ i, c i) := by
  unfold Evaluates
  simp only [sum_mul]
  have hi := fun i (_ : i ∈ (univ : Finset ι)) => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (sum_congr rfl fun i _ => (h i).2)⟩

lemma Evaluates.add {a b : ℂ} (ha : Evaluates G φ f a) (hb : Evaluates G φ g b) :
    Evaluates G φ (fun z => f z + g z) (a+b) := by
  unfold Evaluates
  simp only [add_mul]
  exact ⟨ha.1.add hb.1, (integral_add ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩

lemma Evaluates.unique {a b : ℂ} (ha : Evaluates G φ f a) (hb : Evaluates G φ g b)
    (e : ∀ z, f z = g z) : a = b := by
  obtain rfl := funext e
  exact ha.2.symm.trans hb.2

theorem exterior_integral (hG : SmoothBoundedDomain G) (hp : UpToClosure 2 G φ)
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) :
    (∑ K, square G φ (dw v K)) +
    (∑ J, ∑ j, ∑ k, bracket G φ (partialZBar k (coeff v J j)) (partialZBar j (coeff v J k))) =
    ∑ I, ∑ j, square G φ (partialZBar j (fun x => v x I)) := by
  have hd := dw_ext hG.1.1 hv
  have hm := mixed_ext hG.1.1 hv
  have hc := fun I j => Extends.bar hG.1.1 (component hv I) j
  exact ((Evaluates.sum fun K => Evaluates.prod hG hp (hd K) (hd K)).add
    (Evaluates.sum fun J => Evaluates.sum fun j => Evaluates.sum fun k =>
      Evaluates.prod hG hp (hm J j k) (hm J k j))).unique
    (Evaluates.sum fun I => Evaluates.sum fun j =>
      Evaluates.prod hG hp (hc I j) (hc I j)) (pointwise v)

lemma coeff_smooth (hv : ∀ I, UpToClosure ∞ G (fun z => v z I))
    (J : AntiIndex n q) (j : Fin n) : UpToClosure ∞ G (coeff v J j) := by
  by_cases h : j ∈ J.val
  · unfold coeff
    simp only [signedCoeff,h,dite_eq_left,zero_apply]
    refine ⟨continuousOn_const,contDiffOn_const, fun i hi => ⟨_,?_,Set.eqOn_refl ..⟩⟩
    exact (contDiff_const.continuous_iteratedFDeriv (n := ∞) hi).continuousOn
  let I : AntiIndex n (q+1) := ⟨insert j J.val, by rw [card_insert_of_notMem h,J.property]⟩
  let a := fun z => v z I
  have e : coeff v J j = a ∨ coeff v J j = -a := by
    rcases neg_one_pow_eq_or ℂ (J.val.filter (· < j)).card with e|e
    · left; funext z; simp [a,I,coeff,signedCoeff,h,e]
    · right; funext z; simp [a,I,coeff,signedCoeff,h,e]
  rcases e with e|e
  · rw [e]; exact hv I
  rw [e]
  refine ⟨(hv I).1.neg,(hv I).2.1.neg, fun i hi => ?_⟩
  obtain ⟨A,hA,eA⟩ := (hv I).2.2 i hi
  exact ⟨-A,hA.neg,by rw [iteratedFDeriv_neg]; exact fun x hx => congrArg Neg.neg (eA hx)⟩

lemma weaken {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Cn n → E}
    {m : WithTop ℕ∞} (h : UpToClosure m G a) (hm : 1 ≤ m) : C1UpToClosure G a :=
  ⟨h.1,h.2.1.of_le hm,fun i hi => h.2.2 i (hi.trans hm)⟩

lemma Extends.d (ho : IsOpen G) (hp : UpToClosure 2 G φ) (hf : C1UpToClosure G f)
    (j : Fin n) : Extends G (weightedD φ j f) := by
  have hp' := weaken hp (by norm_num)
  obtain ⟨a,ha,ea⟩ := RealStokes.derivativeExtension hf (Pi.single j 1)
  obtain ⟨b,hb,eb⟩ := RealStokes.derivativeExtension hf (Pi.single j Complex.I)
  obtain ⟨c,hc,ec⟩ := RealStokes.derivativeExtension hp' (Pi.single j 1)
  obtain ⟨d,hd,ed⟩ := RealStokes.derivativeExtension hp' (Pi.single j Complex.I)
  refine ⟨fun x => (a x - Complex.I * b x) / 2 -
    ((c x : ℂ) - Complex.I * d x) / 2 * f x,
    ((ha.sub (continuousOn_const.mul hb)).div_const _).sub
      ((((Complex.continuous_ofReal.comp_continuousOn hc).sub (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hd))).div_const _).mul hf.1), ?_⟩
  intro x hx
  have df := (hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)
  have dp := (hp'.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)
  have dc := Complex.ofRealCLM.differentiableAt.comp x dp
  change _ = partialZ j f x - partialZ j (Complex.ofRealCLM ∘ φ) x * f x
  simp only [ea hx, eb hx, ec hx, ed hx, partialZ, partialX, partialY, df.lineDeriv_eq_fderiv,
    dc.lineDeriv_eq_fderiv, fderiv_comp x Complex.ofRealCLM.differentiableAt dp,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

theorem adjoint_integral (hG : SmoothBoundedDomain G) (hp : UpToClosure 2 G φ)
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (J : AntiIndex n q) :
    square G φ (fun z => formalAdjoint φ v z J) =
    ∑ j, ∑ k, bracket G φ (weightedD φ j (coeff v J j)) (weightedD φ k (coeff v J k)) := by
  have hd := fun j => Extends.d hG.1.1 hp (weaken (coeff_smooth hv J j) (by simp)) j
  rw [← (Evaluates.sum fun j => Evaluates.sum fun k =>
    Evaluates.prod hG hp (hd j) (hd k)).2]
  unfold square
  congr 1
  funext z
  change (-(∑ j, weightedD φ j (coeff v J j) z)) *
    conj (-(∑ j, weightedD φ j (coeff v J j) z)) * _ = _
  simp only [map_neg, neg_mul_neg, map_sum, sum_mul, mul_sum]
  exact sum_comm

variable {p : Cn n}

def second (f : Cn n → ℂ) (p w : Cn n) :=
  (fderiv ℝ (fderiv ℝ f) p).flip w

lemma line_second (hf : ContDiffAt ℝ 2 f p) (w : Cn n) :
    HasFDerivAt (fun x => lineDeriv ℝ f x w) (second f p w) p := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))
  simp only [ContinuousLinearMap.comp_zero, zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with x hx
  exact (hx.differentiableAt (by norm_num)).lineDeriv_eq_fderiv

lemma z_second (hf : ContDiffAt ℝ 2 f p) (j : Fin n) :
    HasFDerivAt (partialZ j f)
      ((2 : ℂ)⁻¹ • (second f p (Pi.single j 1) - Complex.I • second f p
        (Pi.single j Complex.I))) p := by
  apply (((line_second hf (Pi.single j 1)).sub
    ((line_second hf (Pi.single j Complex.I)).const_mul Complex.I)).const_mul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by simp [partialZ,partialX,partialY,div_eq_inv_mul]

lemma bar_second (hf : ContDiffAt ℝ 2 f p) (j : Fin n) :
    HasFDerivAt (partialZBar j f)
      ((2 : ℂ)⁻¹ • (second f p (Pi.single j 1) + Complex.I • second f p
        (Pi.single j Complex.I))) p := by
  apply (((line_second hf (Pi.single j 1)).add
    ((line_second hf (Pi.single j Complex.I)).const_mul Complex.I)).const_mul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by simp [partialZBar,partialX,partialY,div_eq_inv_mul]

lemma commute (hf : ContDiffAt ℝ 2 f p) (j k : Fin n) :
    partialZBar j (partialZ k f) p = partialZ k (partialZBar j f) p := by
  have s := (hf.isSymmSndFDerivAt (by simp)).eq
  have h := z_second hf k
  have g := bar_second hf j
  unfold partialZBar partialZ partialX partialY at *
  simp only [h.differentiableAt.lineDeriv_eq_fderiv,
    g.differentiableAt.lineDeriv_eq_fderiv,h.fderiv,g.fderiv,smul_apply,smul_eq_mul,
    sub_apply,add_apply,second,ContinuousLinearMap.flip_apply]
  rw [s (Pi.single j 1) (Pi.single k 1), s (Pi.single j 1) (Pi.single k Complex.I),
    s (Pi.single j Complex.I) (Pi.single k 1), s (Pi.single j Complex.I) (Pi.single k Complex.I)]
  ring

open private bar_mul conj_z liftR z_congr from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Collar

lemma conj_bar (hf : DifferentiableAt ℝ f p) (j : Fin n) :
    conj (partialZBar j f p) = partialZ j (Complex.conjCLE ∘ f) p := by
  have d := Complex.conjCLE.differentiableAt.comp p hf
  simp only [partialZ,partialZBar,partialX,partialY,hf.lineDeriv_eq_fderiv,d.lineDeriv_eq_fderiv,
    fderiv_comp p Complex.conjCLE.differentiableAt hf, ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply]
  simp [sub_eq_add_neg,map_ofNat]

lemma bar_sub (j : Fin n) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZBar j (fun x => f x - g x) p = partialZBar j f p - partialZBar j g p := by
  simp only [partialZBar, partialX, partialY, (hf.fun_sub hg).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv,hg.lineDeriv_eq_fderiv,fderiv_fun_sub hf hg,sub_apply]
  ring

lemma commutator (hf : ContDiffAt ℝ 2 f p) (hp : ContDiffAt ℝ 2 φ p) (j k : Fin n) :
    conj (weightedD φ k (partialZBar j f) p - partialZBar j (weightedD φ k f) p) =
      partialZ j (partialZBar k (fun x => (φ x : ℂ))) p * conj (f p) := by
  have hc : ContDiffAt ℝ 2 (liftR φ) p := Complex.ofRealCLM.contDiff.contDiffAt.comp p hp
  have h := (z_second hc k).differentiableAt
  have d := hf.differentiableAt (by norm_num)
  have e : conj (partialZBar j (partialZ k (liftR φ)) p) =
      partialZ j (partialZBar k (liftR φ)) p := by
    rw [conj_bar h]
    apply z_congr
    filter_upwards [hp.eventually (by simp)] with x hx
    exact conj_z (hx.differentiableAt (by norm_num)) k
  change conj ((partialZ k (partialZBar j f) p - partialZ k (liftR φ) p *
    partialZBar j f p) - partialZBar j (fun x => partialZ k f x -
      partialZ k (liftR φ) x * f x) p) = partialZ j (partialZBar k (liftR φ)) p * _
  rw [bar_sub j (z_second hf k).differentiableAt (h.fun_mul d), bar_mul j h d, commute hf]
  simp only [map_sub,map_add,map_mul,e]
  ring

section Trace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Cn n → E}

lemma trace_deriv (ho : IsOpen G) (ha : UpToClosure 2 G a) :
    ∃ A, C1UpToClosure G A ∧ Set.EqOn A (fderiv ℝ a) G := by
  obtain ⟨B,hB,eB⟩ := ha.2.2 1 (by norm_num)
  let L := continuousMultilinearCurryFin1 ℝ (Cn n) E
  let A := L ∘ B
  have e : Set.EqOn A (fderiv ℝ a) G := by
    intro x hx
    ext w
    simp only [A,L,Function.comp_apply,eB hx,continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply]
    rfl
  refine ⟨A,⟨L.continuous.comp_continuousOn hB,?_,?_⟩,e⟩
  · exact (ha.2.1.fderiv_of_isOpen ho (by norm_num)).congr e
  intro i hi
  obtain ⟨C,hC,eC⟩ := ha.2.2 (i+1) (by push_cast; exact add_le_add_left hi _ |>.trans (by norm_num))
  let M := continuousMultilinearCurryRightEquiv' ℝ i (Cn n) E
  refine ⟨_,M.continuous.comp_continuousOn hC,?_⟩
  intro x hx
  have ex : A =ᶠ[𝓝 x] fderiv ℝ a := e.eventuallyEq_of_mem (ho.mem_nhds hx)
  rw [Function.comp_apply,eC hx,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    (ex.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  exact M.apply_symm_apply _

lemma c1_build (ho : IsOpen G) (ha : ContinuousOn a (closure G))
    {D : Cn n → Cn n →L[ℝ] E} (hd : ContinuousOn D (closure G))
    (h : ∀ x ∈ G, HasFDerivAt a (D x) x) : C1UpToClosure G a := by
  have e : Set.EqOn (fderiv ℝ a) D G := fun x hx => (h x hx).fderiv
  refine ⟨ha,?_,?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr ((hd.mono subset_closure).congr e)⟩
  intro i hi
  have hi' : i ≤ 1 := by exact_mod_cast hi
  interval_cases i
  · exact ⟨_,(continuousMultilinearCurryFin0 ℝ (Cn n) E).symm.continuous.comp_continuousOn ha,
      Set.eqOn_refl ..⟩
  · let L := continuousMultilinearCurryFin1 ℝ (Cn n) E
    refine ⟨_,L.symm.continuous.comp_continuousOn hd,?_⟩
    intro x hx
    apply L.injective
    rw [Function.comp_apply,L.apply_symm_apply,← e hx]
    ext w
    simp only [L,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
    rfl
end Trace

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Cn n → E} {b : Cn n → F}

lemma first_trace (ho : IsOpen G) (ha : C1UpToClosure G a) :
    ∃ D : Cn n → Cn n →L[ℝ] E, ContinuousOn D (closure G) ∧ ∀ x ∈ G, HasFDerivAt a (D x) x := by
  obtain ⟨B,hB,eB⟩ := ha.2.2 1 le_rfl
  let L := continuousMultilinearCurryFin1 ℝ (Cn n) E
  refine ⟨_,L.continuous.comp_continuousOn hB,fun x hx => ?_⟩
  convert ((ha.2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)).hasFDerivAt using 1
  ext w
  simp only [L,Function.comp_apply,eB hx,continuousMultilinearCurryFin1_apply,
    iteratedFDeriv_one_apply]
  rfl

lemma compose1 (ho : IsOpen G) (ha : C1UpToClosure G a) {l : E → F}
    (hl : ContDiff ℝ 1 l) : C1UpToClosure G (l ∘ a) := by
  obtain ⟨D,hD,eD⟩ := first_trace ho ha
  exact c1_build ho (hl.continuous.comp_continuousOn ha.1)
    (((hl.continuous_fderiv (by simp)).comp_continuousOn ha.1).clm_comp hD)
    fun x hx => ((hl.differentiable one_ne_zero _).hasFDerivAt.comp x (eD x hx))

lemma prod1 (ho : IsOpen G) (ha : C1UpToClosure G a) (hb : C1UpToClosure G b) :
    C1UpToClosure G (fun z => (a z,b z)) := by
  obtain ⟨D,hD,eD⟩ := first_trace ho ha
  obtain ⟨M,hM,eM⟩ := first_trace ho hb
  exact c1_build ho (ha.1.prodMk hb.1) ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hD.prodMk hM)) fun x hx =>
    (eD x hx).prodMk (eM x hx)
end

def barEval (j : Fin n) (D : Cn n →L[ℝ] ℂ) :=
  (D (Pi.single j 1) + Complex.I * D (Pi.single j Complex.I)) / 2

def zEval (j : Fin n) (D : Cn n →L[ℝ] ℂ) :=
  (D (Pi.single j 1) - Complex.I * D (Pi.single j Complex.I)) / 2

lemma bar_trace (ho : IsOpen G) (hf : UpToClosure 2 G f) (j : Fin n) :
    ∃ a, C1UpToClosure G a ∧ Set.EqOn a (partialZBar j f) G := by
  obtain ⟨D,hD,eD⟩ := trace_deriv ho hf
  refine ⟨barEval j ∘ D,compose1 ho hD (by unfold barEval; fun_prop),?_⟩
  intro x hx
  have d := ((weaken hf (by norm_num)).2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)
  simp only [Function.comp_apply,eD hx,partialZBar,partialX,partialY,d.lineDeriv_eq_fderiv,barEval]

lemma d_trace (ho : IsOpen G) (hp : UpToClosure 2 G φ) (hf : UpToClosure 2 G f) (j : Fin n) :
    ∃ a, C1UpToClosure G a ∧ Set.EqOn a (weightedD φ j f) G := by
  obtain ⟨D,hD,eD⟩ := trace_deriv ho hf
  obtain ⟨M,hM,eM⟩ := trace_deriv ho hp
  let l : (Cn n →L[ℝ] ℂ) × (Cn n →L[ℝ] ℝ) × ℂ → ℂ :=
    fun u => zEval j u.1 - zEval j (Complex.ofRealCLM.comp u.2.1) * u.2.2
  refine ⟨_,compose1 ho (prod1 ho hD (prod1 ho hM (weaken hf (by norm_num))))
    (l := l) (by unfold l zEval; fun_prop),?_⟩
  intro x hx
  have df := ((weaken hf (by norm_num)).2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)
  have dp := ((weaken hp (by norm_num)).2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)
  have dc := Complex.ofRealCLM.differentiableAt.comp x dp
  change l (D x,M x,f x) = partialZ j f x - partialZ j (Complex.ofRealCLM ∘ φ) x * f x
  simp only [l,zEval,eD hx,eM hx,partialZ,partialX,partialY,df.lineDeriv_eq_fderiv,
    dc.lineDeriv_eq_fderiv,fderiv_comp x Complex.ofRealCLM.differentiableAt dp,
    ContinuousLinearMap.fderiv]

variable {r : Cn n → ℝ} {A : BoundaryAtlas n}

def flux (A : BoundaryAtlas n) (r φ : Cn n → ℝ) (j : Fin n) (a b : Cn n → ℂ) :=
  surfaceIntegral A (fun z => a z * conj (b z) * partialZBar j (fun x => (r x : ℂ)) z *
    Real.exp (-φ z) / gradientLength r z)

lemma bracket_flip (G : Set (Cn n)) (φ : Cn n → ℝ) (a b : Cn n → ℂ) :
    conj (bracket G φ a b) = bracket G φ b a := by
  unfold bracket
  rw [← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,mul_comm]

lemma bracket_eq (ho : IsOpen G) {a b : Cn n → ℂ} (e : Set.EqOn a b G) (w : Cn n → ℂ) :
    bracket G φ a w = bracket G φ b w := by
  exact setIntegral_congr_fun ho.measurableSet fun x hx => by simp only [e hx]

lemma scalar_identity (ibp : BoundaryAdjoint.Expected.integrationByParts)
    (hG : SmoothBoundedDomain G) (hr : IsDefiningFunction ∞ G r)
    (hA : IsOutwardAtlas G A) (hp : UpToClosure 2 G φ)
    (hf : UpToClosure 2 G f) (hg : UpToClosure 2 G g)
    (j k : Fin n) {a b : Cn n → ℂ}
    (ha : C1UpToClosure G a) (ea : Set.EqOn a (weightedD φ k g) G)
    (hb : C1UpToClosure G b) (eb : Set.EqOn b (partialZBar j g) G) :
    bracket G φ (weightedD φ j f) (weightedD φ k g) -
      bracket G φ (partialZBar k f) (partialZBar j g) =
    (∫ z in G, partialZ j (partialZBar k (fun x => (φ x : ℂ))) z * f z * conj (g z) *
      Real.exp (-φ z) ∂lebesgueVolume n) + conj (flux A r φ j a f) - flux A r φ k f b := by
  have hf' := weaken hf (by norm_num)
  have H : bracket G φ (partialZBar j a) f = -bracket G φ a (weightedD φ j f) +
      flux A r φ j a f := ibp hG hr hA hp j a f ha hf'
  rw [bracket_eq hG.1.1 ea] at H
  have H' := congrArg (conj : ℂ → ℂ) H
  simp only [map_add,map_neg,bracket_flip] at H'
  have B : bracket G φ (partialZBar k f) b = -bracket G φ f (weightedD φ k b) +
      flux A r φ k f b := ibp hG hr hA hp k f b hf' hb
  rw [← bracket_flip,bracket_eq hG.1.1 eb,bracket_flip] at B
  have T : bracket G φ f (weightedD φ k b) - bracket G φ f (partialZBar j a) =
      ∫ z in G, partialZ j (partialZBar k (fun x => (φ x : ℂ))) z * f z * conj (g z) *
        Real.exp (-φ z) ∂lebesgueVolume n := by
    have ef := Extends.cont hf.1
    unfold bracket
    rw [← integral_sub ((ef.weight (.d hG.1.1 hp hb k) hp).int hG)
      ((ef.weight (.bar hG.1.1 ha j) hp).int hG)]
    apply setIntegral_congr_fun hG.1.1.measurableSet
    intro z hz
    have E := commutator (hg.2.1.contDiffAt (hG.1.1.mem_nhds hz))
      (hp.2.1.contDiffAt (hG.1.1.mem_nhds hz)) j k
    have u := ea.eventuallyEq_of_mem (hG.1.1.mem_nhds hz)
    have w := eb.eventuallyEq_of_mem (hG.1.1.mem_nhds hz)
    have y : partialZBar j a z = partialZBar j (weightedD φ k g) z := by
      simp only [partialZBar,partialX,partialY,u.lineDeriv_eq (𝕜 := ℝ)]
    have t : weightedD φ k b z = weightedD φ k (partialZBar j g) z := by
      rw [weightedD, z_congr k w,eb hz]; rfl
    rw [map_sub] at E
    dsimp only
    rw [t,y]
    linear_combination (f z * (Real.exp (-φ z) : ℂ)) * E
  linear_combination H' - B + T

lemma increase {u : Cn n → ℝ} {L : Cn n →L[ℝ] ℝ} {w : Cn n}
    (h : HasFDerivAt u L p) (hw : 0 < L w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, u p < u (p + t • w) := by
  filter_upwards [(h.hasLineDerivAt w).tendsto_slope_zero_right.eventually
    (lt_mem_nhds hw), self_mem_nhdsWithin] with t ht ht'
  change 0 < t⁻¹ * (u (p + t • w) - u p) at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht')))

lemma outward_nonpos (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G)
    {u : Cn n → ℝ} (hc : ∀ᶠ x in 𝓝 p, x ∈ closure G → ContinuousWithinAt u (closure G) x) (hz : ∀ x ∈ frontier G, u x = 0)
    {w : Cn n} (hw : 0 < fderiv ℝ r p w)
    (he : ∀ᶠ x in 𝓝 p, x ∈ G → ∃ L : Cn n →L[ℝ] ℝ, HasFDerivAt u L x ∧ 0 < L w) :
    ∀ᶠ x in 𝓝 p, x ∈ G → u x ≤ 0 := by
  obtain ⟨hrp,_,U,hU,hpU,hd,hi⟩ := hr.2 p hp
  have dr := ((hd.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have ht : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).mono_left nhdsWithin_le_nhds
  have H : ∀ᶠ y : Cn n × ℝ in 𝓝 (p,0), (y.1 + y.2 • w ∈ G →
      ∃ L : Cn n →L[ℝ] ℝ, HasFDerivAt u L (y.1 + y.2 • w) ∧ 0 < L w) ∧
      (y.1 + y.2 • w ∈ closure G → ContinuousWithinAt u (closure G) (y.1 + y.2 • w)) :=
    (Continuous.tendsto' (f := fun y : Cn n × ℝ => y.1 + y.2 • w)
      (by fun_prop) (p,0) p (by simp)).eventually (he.and hc)
  rw [nhds_prod_eq] at H
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp H
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨t,htr,htu,htε,ht0⟩ := ((increase dr hw).and ((ht.eventually (hU.mem_nhds hpU)).and
    (((gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))))).exists
  have ht0' : 0 < t := ht0
  have htr' : 0 < r (p+t • w) := hrp ▸ htr
  have hext : p+t • w ∉ closure G := by
    intro h
    have h' := (hd.continuousOn.continuousAt (hU.mem_nhds htu)).eventually (lt_mem_nhds htr')
    obtain ⟨z,⟨hzU,hzr⟩,hzG⟩ := mem_closure_iff_nhds.mp h _ (inter_mem (hU.mem_nhds htu) h')
    exact (hi z hzU).mp hzG |>.not_ge (le_of_lt hzr)
  filter_upwards [hS,(show Continuous (fun x : Cn n => x + t • w) by fun_prop).continuousAt
    (isClosed_closure.isOpen_compl.mem_nhds hext)] with x hx hxout
  intro hxG
  let c : ℝ → Cn n := fun s => x + s • w
  have cc : Continuous c := by unfold c; fun_prop
  let K := Set.Icc 0 t ∩ c ⁻¹' closure G
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_closure.preimage cc)
  have h0 : (0 : ℝ) ∈ K := ⟨⟨le_rfl,ht0'.le⟩,by simpa [c] using subset_closure hxG⟩
  have memT (s : ℝ) (hs : s ∈ K) : s ∈ T := by
    apply hεT
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1.1]
    exact hs.1.2.trans_lt htε
  obtain ⟨s,hs,hm⟩ := hk.exists_isMaxOn ⟨0,h0⟩
    (fun s hs => ((hST (show (x,s) ∈ S ×ˢ T from ⟨hx,memT s hs⟩)).2 hs.2).comp (f := c)
      cc.continuousAt.continuousWithinAt (fun _ h => h.2))
  have hst : s < t := lt_of_le_of_ne hs.1.2 (by rintro rfl; exact hxout hs.2)
  by_cases hsg : c s ∈ G
  · have hsT : s ∈ T := hεT (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1.1];
                                  exact hst.trans htε)
    obtain ⟨L,hL,hl⟩ := (hST (show (x,s) ∈ S ×ˢ T from ⟨hx,hsT⟩)).1 hsg
    have tc : Tendsto (fun a : ℝ => c s + a • w) (𝓝[>] 0) (𝓝 (c s)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨a,ha,hag,hat,ha0⟩ := ((increase hL hl).and ((tc.eventually (hr.1.mem_nhds hsg)).and
      (((gt_mem_nhds (sub_pos.mpr hst)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))))).exists
    have e : c (s+a) = c s + a • w := by simp [c,add_smul,add_assoc]
    have hsa : s+a ∈ K := ⟨⟨add_nonneg hs.1.1 (le_of_lt ha0),by
      rw [add_comm]; exact (lt_sub_iff_add_lt.mp hat).le⟩,subset_closure (e.symm ▸ hag)⟩
    exact False.elim (ha.not_ge (e ▸ (show u (c (s+a)) ≤ u (c s) from hm hsa)))
  · have hf : c s ∈ frontier G := ⟨hs.2,fun h => hsg (interior_subset h)⟩
    simpa [Function.comp_apply,hz _ hf,show c 0 = x by simp [c]] using hm h0

lemma real_tangent (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G)
    {u : Cn n → ℝ} (hc : ∀ᶠ x in 𝓝 p, x ∈ closure G → ContinuousWithinAt u (closure G) x) (hz : ∀ x ∈ frontier G, u x = 0)
    {D : Cn n → Cn n →L[ℝ] ℝ}
    (hd : ContinuousWithinAt D (closure G) p)
    (he : ∀ᶠ x in 𝓝 p, x ∈ G → HasFDerivAt u (D x) x)
    {w : Cn n} (hw : fderiv ℝ r p w = 0) : D p w = 0 := by
  by_contra hn
  have ex : ∃ b, fderiv ℝ r p b ≠ 0 := by
    by_contra! h
    exact (hr.2 p hp).2.1 (ContinuousLinearMap.ext h)
  obtain ⟨b,hb⟩ := ex
  let N := (fderiv ℝ r p b)⁻¹ • b
  let W := fun t : ℝ => N + ((t - D p N) / D p w) • w
  have hW (t : ℝ) : 0 < fderiv ℝ r p (W t) := by
    simp [W,N,hw,hb]
  have eW (t : ℝ) : D p (W t) = t := by
    simp [W,div_mul_cancel₀ _ hn]
  have ev (t : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t) :
      ∀ᶠ x in 𝓝 p, x ∈ G → D x (W t) ∈ s := by
    rw [← eventually_nhdsWithin_iff]
    exact ((hd.mono subset_closure).clm_apply continuousWithinAt_const).tendsto
      (by simpa only [eW] using hs)
  have neg := outward_nonpos hr hp hc hz (hW 1) (by
    filter_upwards [he,ev 1 _ (lt_mem_nhds zero_lt_one)] with x hx h xG
    exact ⟨_,hx xG,h xG⟩)
  have pos := outward_nonpos hr hp (hc.mono fun x h hx => (h hx).neg) (fun x hx => by simp [hz x hx]) (hW (-1)) (by
    filter_upwards [he,ev (-1) _ (gt_mem_nhds (neg_lt_zero.mpr zero_lt_one))] with x hx h xG
    exact ⟨_,(hx xG).neg,neg_pos.mpr (h xG)⟩)
  have zero : ∀ᶠ x in 𝓝 p, x ∈ G → u x = 0 := by
    filter_upwards [neg,pos] with x h g hx
    exact le_antisymm (h hx) (neg_nonpos.mp (g hx))
  obtain ⟨x,⟨hx,hdx,hpx⟩,hxG⟩ := mem_closure_iff_nhds.mp hp.1 _
    (inter_mem (eventually_eventually_nhds.mpr zero) (inter_mem he
      (ev 1 _ (lt_mem_nhds zero_lt_one))))
  have eq : u =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hx,hr.1.mem_nhds hxG] with y hy hyG using hy hyG
  have H := (hdx hxG).unique ((hasFDerivAt_const (0 : ℝ) x (𝕜 := ℝ)).congr_of_eventuallyEq eq)
  exact (ne_of_gt (show 0 < D x (W 1) from hpx hxG)) (by rw [H]; rfl)

def rc (r : Cn n → ℝ) (j : Fin n) := partialZ j (fun x => (r x : ℂ))
def rb (r : Cn n → ℝ) (j : Fin n) := partialZBar j (fun x => (r x : ℂ))
def Hess (r : Cn n → ℝ) (j k : Fin n) := partialZ j (rb r k)

lemma reg (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G) : ContDiffAt ℝ 2 r p := by
  obtain ⟨_,_,U,hU,hpU,hd,_⟩ := hr.2 p hp
  exact (hd.contDiffAt (hU.mem_nhds hpU)).of_le (by simp)

lemma rc_conj (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G) (j : Fin n) :
    conj (rc r j p) = rb r j p :=
  conj_z ((reg hr hp).differentiableAt (by norm_num)) j

lemma normal_derivative (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G)
    (hc : ∀ᶠ x in 𝓝 p, x ∈ closure G → ContinuousWithinAt f (closure G) x) (hz : ∀ x ∈ frontier G, f x = 0)
    {D : Cn n → Cn n →L[ℝ] ℂ}
    (hd : ContinuousWithinAt D (closure G) p)
    (he : ∀ᶠ x in 𝓝 p, x ∈ G → HasFDerivAt f (D x) x) :
    ∃ c : ℂ, ∀ j, barEval j (D p) = c * rb r j p := by
  have h (w : Cn n) (hw : fderiv ℝ r p w = 0) (l : ℂ →L[ℝ] ℝ) : l (D p w) = 0 :=
    real_tangent hr hp (hc.mono fun x h hx => l.continuous.continuousAt.comp_continuousWithinAt (h hx))
      (fun x hx => by simp [hz x hx]) (continuousWithinAt_const.clm_comp hd)
      (he.mono fun x hx hxG => l.hasFDerivAt.comp x (hx hxG)) hw
  have ex : ∃ b, fderiv ℝ r p b ≠ 0 := by
    by_contra! hb
    exact (hr.2 p hp).2.1 (ContinuousLinearMap.ext hb)
  obtain ⟨b,hb⟩ := ex
  let N := (fderiv ℝ r p b)⁻¹ • b
  have hn : fderiv ℝ r p N = 1 := by simp [N,hb]
  have e (w : Cn n) : D p w = (fderiv ℝ r p w : ℂ) * D p N := by
    have t := h (w - fderiv ℝ r p w • N) (by simp [hn])
    have z : D p (w - fderiv ℝ r p w • N) = 0 := Complex.ext (t Complex.reCLM) (t Complex.imCLM)
    rw [map_sub,map_smul,Complex.real_smul] at z
    exact sub_eq_zero.mp z
  refine ⟨D p N, fun j => ?_⟩
  have dr := (reg hr hp).differentiableAt (by norm_num)
  have dc := Complex.ofRealCLM.differentiableAt.comp p dr
  change barEval j (D p) = _ * partialZBar j (Complex.ofRealCLM ∘ r) p
  unfold barEval
  rw [e (Pi.single j 1), e (Pi.single j Complex.I)]
  simp only [partialZBar,partialX,partialY,dc.lineDeriv_eq_fderiv,
    fderiv_comp p Complex.ofRealCLM.differentiableAt dr,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
  ring

lemma rc_smooth (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G) (k : Fin n) :
    ContDiffAt ℝ 1 (rc r k) p := by
  have hf := Complex.ofRealCLM.contDiff.contDiffAt.comp p (reg hr hp)
  have h : ContDiffAt ℝ 1 (zEval k ∘ fderiv ℝ (Complex.ofRealCLM ∘ r)) p :=
    (show ContDiff ℝ 1 (zEval k) by unfold zEval; fun_prop).contDiffAt.comp p
      (hf.fderiv_right (by norm_num))
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with x hx
  change partialZ k (Complex.ofRealCLM ∘ r) x = _
  simp only [Function.comp_apply,zEval,partialZ,partialX,partialY,
    (hx.differentiableAt (by norm_num)).lineDeriv_eq_fderiv]

lemma rc_second (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G) (j k : Fin n) :
    conj (barEval j (fderiv ℝ (rc r k) p)) = Hess r j k p := by
  have d := (rc_smooth hr hp k).differentiableAt (by simp)
  have e : barEval j (fderiv ℝ (rc r k) p) = partialZBar j (rc r k) p := by
    simp only [barEval,partialZBar,partialX,partialY,d.lineDeriv_eq_fderiv]
  rw [e,conj_bar d]
  apply z_congr
  filter_upwards [(reg hr hp).eventually (by simp)] with x hx
  exact conj_z (hx.differentiableAt (by norm_num)) k

lemma contraction_deriv (hr : IsDefiningFunction ∞ G r) (hp : p ∈ frontier G)
    (a : Fin n → Cn n → ℂ) (ha : ∀ i, C1UpToClosure G (a i))
    (hz : ∀ x ∈ frontier G, ∑ i, rc r i x * a i x = 0)
    (b : Fin n → Fin n → Cn n → ℂ) (hb : ∀ j k, C1UpToClosure G (b j k))
    (eb : ∀ j k, Set.EqOn (b j k) (partialZBar j (a k)) G) :
    ∃ c : ℂ, ∀ j, (∑ k, (rb r k p * conj (b j k p) +
      Hess r j k p * conj (a k p))) = c * rc r j p := by
  choose D hD eD using fun k => first_trace hr.1 (ha k)
  let M := fun x => ∑ k, (rc r k x • D k x + a k x • fderiv ℝ (rc r k) x)
  have er : ∀ᶠ x in 𝓝 p, ∀ k, ContDiffAt ℝ 1 (rc r k) x :=
    eventually_all.mpr fun k => (rc_smooth hr hp k).eventually (by simp)
  have hc : ∀ᶠ x in 𝓝 p, x ∈ closure G → ContinuousWithinAt
      (fun y => ∑ k, rc r k y * a k y) (closure G) x := by
    filter_upwards [er] with x hx hxG
    exact tendsto_finsetSum _ fun k _ =>
      (hx k).continuousAt.continuousWithinAt.mul ((ha k).1 x hxG)
  have hm : ContinuousWithinAt M (closure G) p := by
    unfold M ContinuousWithinAt
    apply tendsto_finsetSum
    intro k _
    have h := rc_smooth hr hp k
    exact (h.continuousAt.continuousWithinAt.smul (hD k p hp.1)).add
      (((ha k).1 p hp.1).smul ((h.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt))
  have he : ∀ᶠ x in 𝓝 p, x ∈ G → HasFDerivAt (fun y => ∑ k, rc r k y * a k y) (M x) x := by
    filter_upwards [er] with x hx hxG
    exact HasFDerivAt.fun_sum fun k _ =>
      ((hx k).differentiableAt (by simp)).hasFDerivAt.mul (eD k x hxG)
  obtain ⟨c,ec⟩ := normal_derivative hr hp hc hz hm he
  refine ⟨conj c,fun j => ?_⟩
  have tr (k : Fin n) : b j k p = barEval j (D k p) := by
    have e : Set.EqOn (b j k) (barEval j ∘ D k) G := by
      intro x hx
      have d := eD k x hx
      rw [eb j k hx]
      simp only [partialZBar,partialX,partialY,d.differentiableAt.lineDeriv_eq_fderiv,
        d.fderiv,Function.comp_apply,barEval]
    exact e.of_subset_closure (hb j k).1
      ((show Continuous (barEval (n := n) j) by unfold barEval; fun_prop).comp_continuousOn
      (hD k)) subset_closure Set.Subset.rfl hp.1
  rw [← starRingEnd_self_apply (R := ℂ) (rc r j p),rc_conj hr hp,← map_mul,← ec]
  have E : barEval j (M p) = ∑ k, (rc r k p * barEval j (D k p) +
      barEval j (fderiv ℝ (rc r k) p) * a k p) := by
    simp only [M,barEval,_root_.sum_apply,add_apply,smul_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [E,map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_add,map_mul,map_mul,rc_second hr hp,rc_conj hr hp,tr]

lemma face_int (hG : SmoothBoundedDomain G) (hA : IsOutwardAtlas G A)
    (hf : ContinuousOn f (frontier G)) (i : Fin A.count) :
    IntegrableOn (fun t => faceArea (A.face i) t • f ((A.face i).param t)) (A.face i).source := by
  have hk := hG.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hf).isBounded.exists_norm_le
  obtain ⟨ho,hd,_,hi,ha,_⟩ := hA.1 i
  have hm : Set.MapsTo (A.face i).param (A.face i).source (frontier G) :=
    Set.mapsTo_iff_image_subset.mpr hi
  exact ha.smul_bdd C ((hf.comp hd.continuousOn hm).aestronglyMeasurable ho.measurableSet)
    (by filter_upwards [ae_restrict_mem ho.measurableSet] with t ht
        exact hC _ ⟨_,hm ht,rfl⟩)

lemma surface_sum {ι : Type} [Fintype ι] (hG : SmoothBoundedDomain G)
    (hA : IsOutwardAtlas G A) {a : ι → Cn n → ℂ} (ha : ∀ i, ContinuousOn (a i) (frontier G)) :
    (∑ i, surfaceIntegral A (a i)) = surfaceIntegral A (fun z => ∑ i, a i z) := by
  unfold surfaceIntegral
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [smul_sum]
  exact (integral_finsetSum _ fun i _ => face_int hG hA (ha i) k).symm

lemma surface_zero (hA : IsOutwardAtlas G A) (hf : ∀ z ∈ frontier G, f z = 0) :
    surfaceIntegral A f = 0 := by
  apply sum_eq_zero
  intro i _
  rw [← integral_zero (μ := volume.restrict (A.face i).source) (G := ℂ)]
  apply setIntegral_congr_fun (hA.1 i).1.measurableSet
  intro t ht
  simp [hf _ ((hA.1 i).2.2.2.1 ⟨t,ht,rfl⟩)]

lemma surface_add (hG : SmoothBoundedDomain G) (hA : IsOutwardAtlas G A)
    (hf : ContinuousOn f (frontier G)) (hg : ContinuousOn g (frontier G)) :
    surfaceIntegral A f + surfaceIntegral A g = surfaceIntegral A (fun z => f z + g z) := by
  unfold surfaceIntegral
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_add]
  exact (integral_add (face_int hG hA hf i) (face_int hG hA hg i)).symm

def density (r φ : Cn n → ℝ) (f : Cn n → ℂ) (x : Cn n) :=
  f x * Real.exp (-φ x) / gradientLength r x

lemma density_cont (hr : IsDefiningFunction ∞ G r) (hp : UpToClosure 2 G φ)
    (hf : ContinuousOn f (frontier G)) : ContinuousOn (density r φ f) (frontier G) := by
  have hc : ContinuousOn (gradientLength r) (frontier G) := by
    intro x hx
    exact (((((reg hr hx).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_comp
      continuousAt_const).norm)).continuousWithinAt
  refine (hf.mul (Complex.continuous_ofReal.comp_continuousOn
    (hp.1.mono frontier_subset_closure).neg.rexp)).div
    (Complex.continuous_ofReal.comp_continuousOn hc) ?_
  intro x hx
  simp only [Complex.ofReal_ne_zero,gradientLength,norm_ne_zero_iff]
  intro e
  apply (hr.2 x hx).2.1
  ext w
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  obtain ⟨y,rfl⟩ := L.surjective w
  exact DFunLike.congr_fun e y

lemma rb_cont (hr : IsDefiningFunction ∞ G r) (k : Fin n) : ContinuousOn (rb r k) (frontier G) :=
  (Complex.continuous_conj.comp_continuousOn (show ContinuousOn (rc r k) (frontier G) from
    fun _ hx => (rc_smooth hr hx k).continuousAt.continuousWithinAt)).congr
    (fun _ hx => (rc_conj hr hx k).symm)

lemma hess_cont (hr : IsDefiningFunction ∞ G r) (j k : Fin n) :
    ContinuousOn (Hess r j k) (frontier G) := by
  have hd : ContinuousOn (fderiv ℝ (rc r k)) (frontier G) := fun _ hx =>
    ((rc_smooth hr hx k).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact (Complex.continuous_conj.comp_continuousOn
    ((show Continuous (barEval (n := n) j) by unfold barEval; fun_prop).comp_continuousOn hd)).congr
      (fun _ hx => (rc_second hr hx j k).symm)

def fluxFn (r φ : Cn n → ℝ) (j : Fin n) (a b : Cn n → ℂ) :=
  density r φ (fun z => a z * conj (b z) * rb r j z)

def leviFn (r φ : Cn n → ℝ) (j k : Fin n) (a b : Cn n → ℂ) :=
  density r φ (fun z => Hess r j k z * a z * conj (b z))

lemma flux_cont (hr : IsDefiningFunction ∞ G r) (hp : UpToClosure 2 G φ)
    (j : Fin n) (hf : C1UpToClosure G f) (hg : C1UpToClosure G g) :
    ContinuousOn (fluxFn r φ j f g) (frontier G) :=
  density_cont hr hp (((hf.1.mul (Complex.continuous_conj.comp_continuousOn hg.1)).mono
    frontier_subset_closure).mul (rb_cont hr j))

lemma levi_cont (hr : IsDefiningFunction ∞ G r) (hp : UpToClosure 2 G φ)
    (j k : Fin n) (hf : C1UpToClosure G f) (hg : C1UpToClosure G g) :
    ContinuousOn (leviFn r φ j k f g) (frontier G) :=
  density_cont hr hp (((hess_cont hr j k).mul (hf.1.mono frontier_subset_closure)).mul
    (Complex.continuous_conj.comp_continuousOn (hg.1.mono frontier_subset_closure)))

lemma first_boundary (hG : SmoothBoundedDomain G) (hr : IsDefiningFunction ∞ G r)
    (hA : IsOutwardAtlas G A) (hp : UpToClosure 2 G φ)
    (a : Fin n → Cn n → ℂ) (ha : ∀ i, C1UpToClosure G (a i))
    (hz : ∀ x ∈ frontier G, ∑ i, rc r i x * a i x = 0)
    (hf : C1UpToClosure G f) :
    (∑ j, conj (flux A r φ j f (a j))) = 0 := by
  rw [← map_sum]
  suffices (∑ j, surfaceIntegral A (fluxFn r φ j f (a j))) = 0 from
    (congrArg (conj : ℂ → ℂ) this).trans (map_zero _)
  rw [surface_sum hG hA (fun j => flux_cont hr hp j hf (ha j))]
  apply surface_zero hA
  intro z hz'
  have E := congrArg (conj : ℂ → ℂ) (hz z hz')
  simp only [map_sum,map_mul,rc_conj hr hz',map_zero] at E
  simp only [fluxFn,density,← sum_div,← sum_mul]
  simp only [mul_assoc (f z) (conj _) (rb r _ z),← mul_sum]
  rw [show (∑ j, conj (a j z) * rb r j z) = 0 by simpa only [mul_comm] using E]
  simp

lemma second_boundary (hG : SmoothBoundedDomain G) (hr : IsDefiningFunction ∞ G r)
    (hA : IsOutwardAtlas G A) (hp : UpToClosure 2 G φ)
    (a : Fin n → Cn n → ℂ) (ha : ∀ i, C1UpToClosure G (a i))
    (hz : ∀ x ∈ frontier G, ∑ i, rc r i x * a i x = 0)
    (b : Fin n → Fin n → Cn n → ℂ) (hb : ∀ j k, C1UpToClosure G (b j k))
    (eb : ∀ j k, Set.EqOn (b j k) (partialZBar j (a k)) G) :
    (∑ j, ∑ k, (flux A r φ k (a j) (b j k) +
      surfaceIntegral A (leviFn r φ j k (a j) (a k)))) = 0 := by
  let F := fun j k z => fluxFn r φ k (a j) (b j k) z + leviFn r φ j k (a j) (a k) z
  have H j k : ContinuousOn (F j k) (frontier G) :=
    (flux_cont hr hp k (ha j) (hb j k)).add (levi_cont hr hp j k (ha j) (ha k))
  have E j k : flux A r φ k (a j) (b j k) + surfaceIntegral A (leviFn r φ j k (a j) (a k)) =
      surfaceIntegral A (F j k) :=
    surface_add hG hA (flux_cont hr hp k (ha j) (hb j k)) (levi_cont hr hp j k (ha j) (ha k))
  simp_rw [E,fun j => surface_sum hG hA (H j)]
  rw [surface_sum hG hA (fun j => continuousOn_finsetSum _ fun k _ => H j k)]
  apply surface_zero hA
  intro z hz'
  obtain ⟨c,hc⟩ := contraction_deriv hr hz' a ha hz b hb eb
  have e j : (∑ k, F j k z) =
      (c * rc r j z * a j z) * Real.exp (-φ z) / gradientLength r z := by
    rw [← hc, sum_mul, sum_mul, sum_div]
    apply sum_congr rfl
    intro k _
    unfold F fluxFn leviFn density
    ring
  simp_rw [e]
  rw [← sum_div,← sum_mul]
  simp only [mul_assoc,← mul_sum,hz z hz',mul_zero,zero_mul,zero_div]

def bulk (G : Set (Cn n)) (φ : Cn n → ℝ) (j k : Fin n) (a b : Cn n → ℂ) :=
  ∫ z in G, Hess φ j k z * a z * conj (b z) * Real.exp (-φ z) ∂lebesgueVolume n

lemma index_identity (ibp : BoundaryAdjoint.Expected.integrationByParts)
    (hG : SmoothBoundedDomain G) (hr : IsDefiningFunction ∞ G r)
    (hA : IsOutwardAtlas G A) (hp : UpToClosure 2 G φ)
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (hz : adjointBoundary G r v)
    (J : AntiIndex n q) :
    square G φ (fun z => formalAdjoint φ v z J) -
    (∑ j, ∑ k, bracket G φ (partialZBar k (coeff v J j)) (partialZBar j (coeff v J k))) =
    (∑ j, ∑ k, bulk G φ j k (coeff v J j) (coeff v J k)) +
    (∑ j, ∑ k, surfaceIntegral A (leviFn r φ j k (coeff v J j) (coeff v J k))) := by
  let a := coeff v J
  have ha (i) : UpToClosure 2 G (a i) := by
    have h := coeff_smooth hv J i
    exact ⟨h.1,h.2.1.of_le (by simp),fun m hm => h.2.2 m (hm.trans (by simp))⟩
  have h1 i := weaken (ha i) (by norm_num)
  have hz' : ∀ x ∈ frontier G, ∑ i, rc r i x * a i x = 0 := fun x hx => hz x hx J
  choose d hd ed using fun k => d_trace hG.1.1 hp (ha k) k
  choose b hb eb using fun j k => bar_trace hG.1.1 (ha k) j
  have S j k : bracket G φ (weightedD φ j (a j)) (weightedD φ k (a k)) -
      bracket G φ (partialZBar k (a j)) (partialZBar j (a k)) =
      bulk G φ j k (a j) (a k) + conj (flux A r φ j (d k) (a j)) -
      flux A r φ k (a j) (b j k) :=
    scalar_identity ibp hG hr hA hp (ha j) (ha k) j k (hd k) (ed k) (hb j k) (eb j k)
  have U : (∑ j, ∑ k, conj (flux A r φ j (d k) (a j))) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun k _ => first_boundary hG hr hA hp a h1 hz' (hd k)
  have V := second_boundary hG hr hA hp a h1 hz' b hb eb
  simp only [sum_add_distrib] at V
  have T := sum_congr (s₁ := univ) rfl fun j _ =>
    sum_congr (s₁ := univ) rfl fun k _ => S j k
  simp only [sum_sub_distrib,sum_add_distrib,U,add_zero] at T
  rw [adjoint_integral hG hp hv]
  unfold a at T V
  linear_combination T - V

theorem basic_conditional (ibp : BoundaryAdjoint.Expected.integrationByParts) : Expected.basic := by
  intro n q G r φ A _ hG hr hA hp v hv hz
  have S := sum_congr (s₁ := univ) rfl fun J _ => index_identity ibp hG hr hA hp hv hz J
  simp only [sum_sub_distrib,sum_add_distrib] at S
  have E := exterior_integral hG hp hv
  
  exact (show ∀ a b c d e f : ℂ, a + b = c → d - b = e + f → a + d = c + e + f by
    intro a b c d e f h g; linear_combination h + g) _ _ _ _ _ _ E S

theorem basic : Expected.basic :=
  basic_conditional BoundaryAdjoint.integrationByParts

theorem basicOnSmoothDomain : Expected.basicOnSmoothDomain := by
  intro n q G r hq hG hr
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos q) hq
  obtain ⟨A, hA⟩ := BoundaryAdjoint.existsOutwardAtlas hn hG hr
  refine ⟨A, hA, ?_⟩
  intro φ hp v hv hz
  exact basic hq hG hr hA hp v hv hz

end FourVolumes.AN05.D01_BASIC
