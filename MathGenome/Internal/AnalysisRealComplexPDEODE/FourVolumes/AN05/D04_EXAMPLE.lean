import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_EXAMPLE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Capacity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RecursiveProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Finset
open scoped ComplexConjugate ContDiff ENNReal
namespace FourVolumes.AN05.D04_EXAMPLE
open CoefficientMass StrongCone FormCalculus Recursive
variable {n m : ℕ} {Ω : Opens (Cn n)}

-- Phase of m interleaved positive pairs after sorting all dz before all dbar.
def phaseFactor : ℕ → ℂ
  | 0 => 1
  | k+1 => Complex.I * (-1)^k * phaseFactor k

def entry (n i j : ℕ) : ℂ :=
  let k := if i < n then i else i-n
  if j = 2*k then 1 else if j = 2*k+1 then (if i < n then Complex.I else -Complex.I) else 0

-- Expand first along dx₁,dy₁ in the first row, then down the remaining column.
-- The surviving cofactor deletes the first holomorphic and antiholomorphic rows.
lemma detAux (n : ℕ) {k : ℕ} (hk : k = n*2) (A : Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ i j, A i j = entry n i j) : A.det * phaseFactor n = 2^n := by
  induction n generalizing k with
  | zero =>
    subst k
    simp [phaseFactor]
  | succ n ih =>
    have ek : k = n*2+1+1 := by omega
    clear hk
    subst k
    let r : Fin (n*2+1) := ⟨n,by omega⟩
    have minor (j : Fin (n*2+1+1)) (hj : j.val ≤ 1) :
        (A.submatrix Fin.succ j.succAbove).det * phaseFactor n =
          (-1 : ℂ)^n * A r.succ (j.succAbove 0) * 2^n := by
      rw [Matrix.det_succ_column_zero, sum_eq_single r]
      · rw [mul_assoc, ih (by rfl)]
        · rfl
        intro i l
        rw [Matrix.submatrix_apply,Matrix.submatrix_apply,h,Fin.succAbove_of_le_castSucc j l.succ (by change j.val ≤ l.val+1;omega)]
        simp only [Fin.val_succ,entry]
        by_cases hi : i.val < n
        · rw [Fin.succAbove_of_castSucc_lt r i hi]
          simp only [Fin.val_castSucc]
          split_ifs <;> first | rfl | omega
        · rw [Fin.succAbove_of_le_castSucc r i (by change n ≤ i.val; omega)]
          simp only [Fin.val_succ]
          split_ifs <;> first | rfl | omega
      · intro i _ hi
        have hi' : i.val ≠ n := fun e => hi (Fin.ext e)
        have hj' : (j.succAbove 0).val ≤ 1 := by
          unfold Fin.succAbove
          split <;> simp
        rw [Matrix.submatrix_apply,h,show entry (n+1) i.succ (j.succAbove 0) = 0 by
          unfold entry; simp only [Fin.val_succ]; split_ifs <;> first | rfl | omega]
        ring
      · simp
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have e (i : Fin (n*2)) : A 0 i.succ.succ = 0 := by
      rw [h]; simp [entry]
    simp only [e,mul_zero,zero_mul,sum_const_zero,add_zero,phaseFactor]
    have m0 := minor 0 (by simp)
    have m1 := minor (Fin.succ 0) (by simp)
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp),h] at m0
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp),h] at m1
    simp [entry,r] at m0 m1
    rw [h,h]
    simp only [Fin.val_zero,Fin.val_succ]
    norm_num [entry]
    have hs : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow];simp
    linear_combination (Complex.I * (-1 : ℂ)^n) * m0 -
      (Complex.I * Complex.I * (-1 : ℂ)^n) * m1 -
      2 * ((-1 : ℂ)^n)^2 * 2^n * Complex.I_sq + 2 * 2^n * hs

lemma frameDet (n : ℕ) : (frameMat n).det * phaseFactor n = 2^n := by
  apply detAux n rfl
  intro i j
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨i,rfl⟩ := (finCongr (topCard n)).surjective i
  have eu := orderEmbOfFin_unique (s := (univ : Idx n)) (by simp : (univ : Idx n).card = n)
    (f := id) (fun _ => mem_univ _) strictMono_id
  induction i using Fin.addCases with
  | left i =>
    have ei : ((univ : Idx n).orderEmbOfFin rfl i).val = i.val := by
      obtain ⟨q,rfl⟩ := (finCongr (show n = (univ : Idx n).card by simp)).surjective i
      exact congrArg Fin.val (congrFun eu q).symm
    simp only [frameMat,Matrix.of_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,
      Fin.append_left,euclideanFrame,Equiv.symm_apply_apply,Pi.single_apply,entry,
      Fin.val_cast,Fin.val_castAdd,Fin.ext_iff,ei]
    have ev : (finProdFinEquiv (x,y)).val = y.val+2*x.val := rfl
    rw [ev]
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega
  | right i =>
    have ei : ((univ : Idx n).orderEmbOfFin rfl i).val = i.val := by
      obtain ⟨q,rfl⟩ := (finCongr (show n = (univ : Idx n).card by simp)).surjective i
      exact congrArg Fin.val (congrFun eu q).symm
    simp only [frameMat,Matrix.of_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,
      Fin.append_right,euclideanFrame,Equiv.symm_apply_apply,Pi.single_apply,entry,
      Fin.val_cast,Fin.val_natAdd,Fin.ext_iff,ei,apply_ite (conj : ℂ → ℂ),map_one,map_zero,
      Complex.conj_I]
    have ev : (finProdFinEquiv (x,y)).val = y.val+2*x.val := rfl
    rw [ev]
    simp only [Fin.val_zero]
    have ec : (univ : Idx n).card = n := by simp
    split_ifs <;> first | rfl | omega

lemma pairAct (i j : Fin n) (a : Form n) :
    w (w (dz i) (dzBar j)) a = leftWedge (dz i) (leftWedge (dzBar j) a) := by
  have e : W (LinearMap.mul ℂ ℂ) (unitForm n) a = a := by
    funext S T
    simp [W_apply,unitForm,basisForm,ite_and,ite_mul,shuffle,formInversions]
  change W (LinearMap.mul ℂ ℂ) (leftWedge (dz i) (dzBar j)) a = _
  rw [W_z1]
  have hb : dzBar j = leftWedge (dzBar j) (unitForm n) := (unitRight _).symm
  conv_lhs => arg 2; arg 2; rw [hb]
  rw [W_b1,e]

lemma betaDiag (S : Idx n) (hS : S.card = m) :
    wedgePower (beta n) m S S = phaseFactor m * m.factorial := by
  induction m generalizing S with
  | zero =>
    have := card_eq_zero.mp hS
    simp [this,wedgePower,wedgeProduct,unitForm,basisForm,phaseFactor]
  | succ m ih =>
    have e : wedgePower (beta n) (m+1) = w (beta n) (wedgePower (beta n) m) := by
      simp [wedgePower,wedgeProduct,List.ofFn_succ];rfl
    rw [e, beta,map_sum,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply,
      ← sum_subset (subset_univ S) (by
        intro i _ hi
        simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply]
        change Complex.I • w (w (dz i) (dzBar i)) _ S S = 0
        simp [pairAct,createZ,hi])]
    trans ∑ _i ∈ S, phaseFactor (m+1) * (m.factorial : ℂ)
    · refine sum_congr rfl fun i hi => ?_
      have hc : (S.erase i).card = m := by rw [card_erase_of_mem hi,hS];rfl
      simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply]
      change Complex.I • w (w (dz i) (dzBar i)) _ S S = _
      rw [pairAct,createZ,createBar,ite_eq_left hi,ite_eq_left hi,hc,← beta,ih _ hc,phaseFactor]
      simp only [smul_eq_mul]
      linear_combination Complex.I * (-1 : ℂ)^m * phaseFactor m * (m.factorial : ℂ) * rankSign_mul i S
    · rw [sum_const,hS,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul]
      ring

theorem betaVolume : Expected.betaVolume := by
  intro n
  rw [topEval,betaDiag _ (by simp),← mul_assoc,frameDet]

-- After removing the phase, the coefficient array is an outer product.
-- The recursion for f is expansion by the first covector.
lemma elementaryGram (a : Fin m → Cn n) :
    ∃ f : Idx n → ℂ, ∀ S T : Idx n, S.card = m → T.card = m →
      elementaryProduct a S T = phaseFactor m * f S * conj (f T) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun S T hs ht => ?_⟩
    simp [card_eq_zero.mp hs,card_eq_zero.mp ht,elementaryProduct,wedgeProduct,
      unitForm,basisForm,phaseFactor]
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih (Fin.tail a)
    let g := fun (S : Idx n) (i : Fin n) =>
      if i ∈ S then a 0 i * rankSign i S * f (S.erase i) else 0
    refine ⟨fun S => ∑ i, g S i, fun S T hs ht => ?_⟩
    have e : elementaryProduct a = Complex.I •
        w (w (∑ i, a 0 i • dz i) (∑ j, conj (a 0 j) • dzBar j))
          (elementaryProduct (Fin.tail a)) := by
      have e' : elementaryProduct a =
          w (positivePair (a 0)) (elementaryProduct (Fin.tail a)) := by
        simp [elementaryProduct,wedgeProduct,List.ofFn_succ];rfl
      rw [e',positivePair,map_smul,LinearMap.smul_apply];rfl
    rw [e]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_sum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ T
      · have hc : (S.erase i).card = m := by rw [card_erase_of_mem hi,hs];rfl
        have hd : (T.erase j).card = m := by rw [card_erase_of_mem hj,ht];rfl
        simp only [pairAct,createZ,createBar,hi,hj,↓reduceIte,hc,hf _ _ hc hd,phaseFactor,
          g,smul_eq_mul,map_mul,rankSign,map_pow,map_neg,map_one]
        ring
      · simp [pairAct,createZ,createBar,hi,hj,g]
    · simp [pairAct,createZ,hi,g]

lemma topPositive {a : Form n} (ha : StronglyPositive n a) :
    ∃ c : ℝ, 0 ≤ c ∧ topEvaluation a = c := by
  obtain ⟨m,c,b,hc,rfl⟩ := ha
  choose f hf using fun i => elementaryGram (b i)
  refine ⟨∑ i, c i * 2^n * ‖f i univ‖^2, sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hc i) (by positivity)) (sq_nonneg _),?_⟩
  rw [topEval]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hf i _ _ (by simp) (by simp),Complex.sq_norm,Complex.ofReal_mul,Complex.ofReal_mul,
    ← Complex.mul_conj,Complex.ofReal_pow,Complex.ofReal_ofNat,← frameDet]
  ring

lemma topPoint (φ : TestForm Ω) (z : Cn n) :
    topEvaluation φ z = topEvaluation (testAt φ z) := by
  unfold topEvaluation evalForm testAt
  simp only [_root_.sum_apply]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  split <;> simp

lemma unitPositive (Ω : Opens (Cn n)) : PositiveCurrent 0 (unitCurrent Ω) := by
  constructor
  · refine ⟨Nat.zero_le _,Nat.zero_le _,fun φ => ?_⟩
    rw [Capacity.unitCurrent_apply,Capacity.unitCurrent_apply]
    apply integral_congr_ae
    filter_upwards with z
    rw [topPoint,topPoint,topEval,topEval]
    simp [testAt,typePart]
  intro φ hφ
  rw [Capacity.unitCurrent_apply]
  have h (z : Cn n) : ∃ c : ℝ, 0 ≤ c ∧ topEvaluation φ z = c := by
    by_cases hz : z ∈ Ω
    · rw [topPoint]
      exact topPositive (hφ.2 z hz)
    · refine ⟨0,le_rfl,?_⟩
      rw [Complex.ofReal_zero]
      exact image_eq_zero_of_notMem_tsupport (fun he => hz ((topEvaluation φ).tsupport_subset he))
  choose c hc he using h
  simp_rw [he]
  rw [integral_complex_ofReal]
  simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
  exact integral_nonneg (fun z => hc z)

def intTest (Ω : Opens (Cn n)) : SmoothTest Ω ℂ →ₗ[ℂ] ℂ where
  toFun f := ∫ z, f z
  map_add' f g := by
    simpa using integral_add (μ := volume) (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_smul' c f := by simp [integral_const_mul]

lemma intLine (v : Cn n) (f : SmoothTest Ω ℂ) :
    intTest Ω (TestFunction.lineDerivCLM ℂ v f) = 0 := by
  let g : SmoothTest Ω ℂ := TestFunction.lineDerivCLM ℂ v f
  have hi (a : SmoothTest Ω ℂ) : Integrable a volume :=
    a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun _ => 1) (f' := fun _ => 0) (g := f) (g' := g)
    (by simp) (by simpa using hi g) (by simpa using hi f)
    (fun x _ => hasDerivAt_const (0 : ℝ) (1 : ℂ))
    (fun x _ => by
      have hd := (f.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
      rw [show g x = _ from TestFunction.lineDerivCLM_apply_of_le (by simp)]
      rw [hd.lineDeriv]
      exact hd)
  change (∫ z, g z) = 0
  simpa using e

lemma unitClosed (Ω : Opens (Cn n)) : ClosedCurrent (unitCurrent Ω) := by
  intro φ
  rw [← splitD,Capacity.unitCurrent_apply]
  change intTest Ω (topEvaluation (testD φ)) = 0
  unfold topEvaluation evalForm
  rw [map_sum]
  refine sum_eq_zero fun I _ => ?_
  rw [map_sum]
  refine sum_eq_zero fun J _ => ?_
  split
  · simp only [map_smul,testD,formDerivative,leftWedge,wedgeWith,Pi.add_apply,Finset.sum_apply,
      map_add,map_sum,testX,testY,intLine,smul_zero,sum_const_zero,add_zero]
  · exact map_zero _

section
open Currents
open private normBar coordZ from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Currents

def radial (a b : ℝ) (z : Cn n) := a * euclideanLength z ^ 2 + b

lemma radialSmooth (a b : ℝ) : ContDiff ℝ ∞ (radial (n := n) a b) := by
  have e : (fun z : Cn n => euclideanLength z ^ 2) = fun z => ∑ j, ‖z j‖ ^ 2 := by
    funext z
    rw [euclideanLength,Real.sq_sqrt (by positivity)]
  apply ContDiff.add _ contDiff_const
  apply ContDiff.mul contDiff_const
  rw [e]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℂ) i).norm_sq ℂ

lemma affineLine {q : Cn n → ℂ} (hq : Differentiable ℝ q) (a b : ℂ) (x v : Cn n) :
    lineDeriv ℝ (fun z => a * q z + b) x v = a * lineDeriv ℝ q x v := by
  have hd := (hq x).hasFDerivAt.hasLineDerivAt v
  rw [hd.lineDeriv]
  unfold HasLineDerivAt at hd
  exact ((hd.const_mul a).add_const b).deriv

lemma radialEntry (a b : ℝ) (j k : Fin n) (z : Cn n) :
    partialZ j (partialZBar k (fun w => (radial a b w : ℂ))) z =
      if k = j then (a : ℂ) else 0 := by
  let q : Cn n → ℂ := fun w => ∑ i, w i * conj (w i)
  have eq (w : Cn n) : (radial a b w : ℂ) = a * q w + b := by
    rw [radial,euclideanLength,Real.sq_sqrt (by positivity)]
    simp [q,Complex.mul_conj,Complex.sq_norm]
  have hq : Differentiable ℝ q := by
    have e : q = fun w => (radial 1 0 w : ℂ) := by
      funext w
      rw [radial,euclideanLength,Real.sq_sqrt (by positivity)]
      simp [q,Complex.mul_conj,Complex.sq_norm]
    rw [e]
    exact Complex.ofRealCLM.differentiable.comp ((radialSmooth _ _).differentiable (by simp))
  have eb : partialZBar k (fun w => (radial a b w : ℂ)) = fun w => (a : ℂ) * w k + 0 := by
    funext w
    simp_rw [eq]
    have h : partialZBar k q w = w k := congrFun (normBar k) w
    unfold partialZBar partialX partialY at *
    rw [affineLine hq,affineLine hq,← h]
    ring
  rw [eb]
  have hd := affineLine (show Differentiable ℝ (fun w : Cn n => w k) from
    differentiable_apply _ ) (a : ℂ) 0 z
  have h := coordZ j k z
  unfold partialZ partialX partialY at *
  rw [hd,hd]
  rw [show (if k = j then (a : ℂ) else 0) = a * (if k = j then (1 : ℂ) else 0) by split <;> simp,← h]
  ring
end

lemma radialHessian (a b : ℝ) (z : Cn n) :
    formAt (hessianForm (radial a b)) z = (a : ℂ) • beta n := by
  funext S T
  simp [formAt,hessianForm,radialEntry,beta,Finset.sum_apply, mul_ite,ite_smul,
    Finset.mul_sum,mul_left_comm,mul_assoc]

lemma radialPSH (Ω : Opens (Cn n)) (a b : ℝ) (ha : 0 ≤ a) :
    BoundedPSH Ω (radial a b) := by
  constructor
  · apply (smoothLevi Ω.isOpen ((radialSmooth a b).of_le (by simp)).contDiffOn).mpr
    intro z _ v
    have e : leviForm (radial a b) z v = ((∑ i, a * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp [leviForm,radialEntry,ite_mul,mul_assoc,Complex.mul_conj,Complex.sq_norm]
    rw [e,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨rfl,sum_nonneg fun _ _ => mul_nonneg ha (sq_nonneg _)⟩
  intro K hk _
  simpa only [Real.norm_eq_abs] using
    hk.exists_bound_of_continuousOn (radialSmooth a b).continuous.continuousOn

-- Move each smooth Hessian onto the test. After k steps its scalar is a^k f.
lemma radialAction (hn : 1 ≤ n) (a b : ℝ) (ha : 0 ≤ a)
    {k : ℕ} (h : m+k = n) {S : Current Ω}
    (hs : RecursiveProduct (unitCurrent Ω) (List.replicate m (radial a b)) S)
    (f : SmoothTest Ω ℂ) (φ : TestForm Ω)
    (he : ∀ z ∈ Ω, testAt φ z = ((a : ℂ)^k * f z) • wedgePower (beta n) k) :
    S φ = ((2 : ℂ)^n * n.factorial * (a : ℂ)^n) * ∫ z, f z ∂lebesgueVolume n := by
  induction m generalizing k S φ with
  | zero =>
    rw [List.replicate_zero,RecursiveProduct] at hs
    subst S
    rw [Nat.zero_add] at h
    subst k
    rw [Capacity.unitCurrent_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ω
    · rw [topPoint,he z hz,topEval,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
      have e := betaVolume n
      rw [topEval] at e
      rw [← e]
      ring
    · rw [show topEvaluation φ z = 0 from image_eq_zero_of_notMem_tsupport
          (fun ht => hz ((topEvaluation φ).tsupport_subset ht)),
        show f z = 0 from image_eq_zero_of_notMem_tsupport (fun ht => hz (f.tsupport_subset ht)),mul_zero]
  | succ m ih =>
    rw [List.replicate_succ] at hs
    have hs' := hs
    rw [RecursiveProduct] at hs'
    obtain ⟨R,M,hr,_,_⟩ := hs'
    obtain ⟨ψ,hψ,eq⟩ := recursiveSmooth hn (unitPositive Ω) (unitClosed Ω)
      (radial a b) (List.replicate m (radial a b)) (by simp;omega)
      (by
        intro v hv
        rw [← List.replicate_succ] at hv
        obtain rfl := (List.mem_replicate.mp hv).2
        exact radialPSH Ω a b ha)
      (radialSmooth a b).contDiffOn R S hr hs φ
    rw [eq]
    apply ih (k := k+1) (by omega) hr
    intro z hz
    rw [hψ z hz,radialHessian,he z hz]
    change w _ _ = _
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,pow_succ',mul_comm _ (a : ℂ)]
    simp [wedgePower,wedgeProduct,List.ofFn_succ,mul_assoc]
    rfl

theorem radialNormalization : Expected.radialNormalization := by
  intro n hn Ω a b ha
  have hp := radialPSH Ω a b ha
  obtain ⟨S,hS,_⟩ := (recursiveExists hn (unitPositive Ω) (unitClosed Ω)
    (List.replicate n (radial a b)) (by simp) (by
      intro v hv
      obtain rfl := (List.mem_replicate.mp hv).2
      exact hp)).1
  refine ⟨radialHessian a b,hn,hp,S,hS,?_,?_⟩
  · constructor
    · rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset (Set.Subset.refl _)]
    intro K hk _
    have hf : (ENNReal.ofReal (2 ^ n * (n.factorial : ℝ) * a ^ n) •
        (lebesgueVolume n).restrict (Ω : Set _)) K < ⊤ := by
      unfold lebesgueVolume
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (Measure.restrict_le_self _) (hk.measure_lt_top (μ := volume)))
    have : IsFiniteMeasure ((ENNReal.ofReal (2 ^ n * (n.factorial : ℝ) * a ^ n) •
        (lebesgueVolume n).restrict (Ω : Set _)).restrict K) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ⟨hf,inferInstance⟩
  intro f
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (f.tsupport_subset h))),
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  apply radialAction hn a b ha (k := 0) (by simp) hS f
  intro z _
  funext I J
  simp [testAt,constantTest,mul_comm]

end FourVolumes.AN05.D04_EXAMPLE
