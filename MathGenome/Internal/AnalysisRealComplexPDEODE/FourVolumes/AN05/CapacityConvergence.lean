import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CapacityConvergence
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_GRADIENT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Capacity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GradientLimit

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_GRADIENT
noncomputable section
open TopologicalSpace MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate
namespace FourVolumes.AN05
namespace CapProof
open Recursive Gradient CoefficientMass
open private zeroPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
variable {n : ℕ} {B : Opens (Cn n)} {T S : Current B} {μ : Measure (Cn n)}
  {u v : Cn n → ℝ} {χ : SmoothTest B ℝ}

lemma zeroBound (B : Opens (Cn n)) : BoundedPSH B 0 := by
  exact ⟨by simpa using zeroPsh B.isOpen,fun _ _ _ => ⟨0,by simp⟩⟩

def test (χ : SmoothTest B ℝ) := constantTest (unitForm n) (liftReal χ)

lemma testPos (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) : StronglyPositiveTest 0 (test χ) := by
  constructor
  · intro I J h
    by_cases hi : I = ∅ ∧ J = ∅
    · simp [hi.1,hi.2]
    exact False.elim (h (by simp [test,constantTest,unitForm,basisForm,hi]))
  intro z _
  refine ⟨1,fun _ => χ z,fun _ _ => 0,fun _ => (hχ z).1,?_⟩
  funext I J
  simp [test,constantTest,liftReal,elementaryProduct,wedgeProduct,mul_comm]

lemma eval (ht : IsTraceMeasure n T μ) (χ : SmoothTest B ℝ) :
    (T (test χ)).re = ∫ z, χ z ∂μ := by
  have h := ht.2 (liftReal χ)
  simp only [traceAction,Nat.sub_self,wedgePower,wedgeProduct,List.ofFn_zero,List.foldr_nil] at h
  unfold test
  change RCLike.re (T _) = _
  rw [h,← integral_re (testIntegrable ht.1 (liftReal χ))]
  rfl

def value (T : Current B) (u v : Cn n → ℝ) (χ : SmoothTest B ℝ) :=
  (Gradient.weight (u-v) T (test χ)).re

lemma evalValue (hn : 1 ≤ n) (hp : PositiveCurrent n T) (hc : ClosedCurrent T)
    (ht : IsTraceMeasure n T μ) (hu : BoundedPSH B u) (hv : BoundedPSH B v) (χ : SmoothTest B ℝ) :
    value T u v χ = BedfordTaylor.mass μ χ u - BedfordTaylor.mass μ χ v := by
  have aux (w) (hw : BoundedPSH B w) :
      Approximable B w ∧ PotentialProduct w T (Gradient.weight w T) ∧
      (Gradient.weight w T (test χ)).re = BedfordTaylor.mass μ χ w := by
    obtain ⟨M,hM⟩ := potential hp hw
    have ha : Approximable B w := by
      intro K hk hs
      obtain ⟨f,hf,-⟩ := approx hk hs hw
      exact ⟨f,hf⟩
    refine ⟨ha,?_⟩
    rw [weightEq ha hM.1]
    refine ⟨hM,?_⟩
    have h := CollarIntegral.traceMul ht hw hM (liftReal χ)
    simp only [traceAction,Nat.sub_self,wedgePower,wedgeProduct,List.ofFn_zero,List.foldr_nil] at h
    unfold test
    change RCLike.re (M _) = _
    rw [h,← integral_re (borelInt ht.1 (borel hw) (liftReal χ))]
    simp [BedfordTaylor.mass,liftReal,mul_comm]
  obtain ⟨a,b,c⟩ := aux u hu
  obtain ⟨d,e,f⟩ := aux v hv
  have g : PotentialProduct (u-v) T (Gradient.weight (u-v) T) :=
    ((construction hn hp hc).2 (u,v) (u,v) ⟨hu,hv⟩ ⟨hu,hv⟩).1
  unfold value
  rw [linearWeight a d b e g 1 (-1) (by intro z _; simp [sub_eq_add_neg])]
  simp [c,f,sub_eq_add_neg]


lemma valueIntegral (hn : 1 ≤ n) (hp : PositiveCurrent n T) (hc : ClosedCurrent T)
    (ht : IsTraceMeasure n T μ) (hu : BoundedPSH B u) (hv : BoundedPSH B v) (χ : SmoothTest B ℝ) :
    value T u v χ = ∫ z, χ z * u z - χ z * v z ∂μ := by
  rw [evalValue hn hp hc ht hu hv,integral_sub (BedfordTaylor.massInt ht.1 hu χ)
    (BedfordTaylor.massInt ht.1 hv χ)]
  rfl

lemma valuePos (hn : 1 ≤ n) (hp : PositiveCurrent n T) (hc : ClosedCurrent T)
    (hu : BoundedPSH B u) (hv : BoundedPSH B v) (hle : ∀ z ∈ B, v z ≤ u z)
    (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) : 0 ≤ value T u v χ := by
  obtain ⟨μ,hμ⟩ := existsTrace hn hp
  rw [valueIntegral hn hp hc hμ hu hv]
  apply integral_nonneg
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle z (χ.tsupport_subset hz)) (hχ z).1)
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma zeroFactor (hn : 1 ≤ n) (hp : PositiveCurrent (n-1) S) (hc : ClosedCurrent S)
    (ha : Valid B (u,v)) : value (Gradient.product S [0]) u v χ = 0 := by
  obtain ⟨h,c,e⟩ := singleFacts hn hp hc (zeroBound B)
  have eq (φ) : Gradient.product S [0] φ = 0 := by
    rw [e]
    obtain ⟨M,hM⟩ := potential hp (zeroBound B)
    have ap : Approximable B 0 := fun K _ _ =>
      ⟨fun _ _ => 0,fun _ => contDiff_const,⟨0,by simp⟩,fun _ _ => tendsto_const_nhds⟩
    rw [weightEq ap hM.1]
    exact zeroWeight hM _ (by simp)
  have hw := ((construction hn h c).2 (u,v) (u,v) ha ha).1
  obtain ⟨f,hf⟩ := approxVal ha _ (compactSupport (test χ)) (supportSub _)
  have E := tendsto_nhds_unique (hw.2 _ f hf) (tendsto_const_nhds.congr fun k => (eq _).symm)
  exact congrArg Complex.re E

structure Data (B : Opens (Cn n)) (a : PotentialSequence n) (χ : SmoothTest B ℝ) : Prop where
  dec : DecreasingPSH B a
  pos : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1
  paths : ∀ j, ∃ (x : Path n) (L : Set (Cn n)), SmoothPath B x ∧
    limit x = (a.1 j,a.2) ∧ IsCompact L ∧ L ⊆ B ∧
    (∀ k, Set.EqOn (stage x k).1 (stage x k).2 ((B : Set _) \ L)) ∧
    ∀ z ∈ L, ∀ᶠ y in 𝓝 z, testAt (test χ) y = unitForm n

variable {a : PotentialSequence n}
lemma energyStep (g : GradientProducts) (hn : 1 ≤ n)
    (hp : PositiveCurrent (n-1) S) (hc : ClosedCurrent S)
    (d : Data B a χ) (j : ℕ) (hv : BoundedPSH B v) :
    value (Gradient.product S [v]) (a.1 j) a.2 χ ^ 2 ≤
    value (Gradient.product S [a.2]) (a.1 j) a.2 χ *
      (grad S (v,0) (v,0) (test χ)).re := by
  let b := (a.1 j,a.2)
  have hb : Valid B b := ⟨BedfordTaylor.term d.dec j,d.dec.2.1⟩
  have hv' : Valid B (v,0) := ⟨hv,zeroBound B⟩
  obtain ⟨x,L,hx,he,hL,hs,heq,hφ⟩ := d.paths j
  have ib (w) (hw : Valid B w) :
      value (Gradient.product S [w.1]) (a.1 j) a.2 χ -
        value (Gradient.product S [w.2]) (a.1 j) a.2 χ =
          -(grad S b w (test χ)).re := by
    have E := (g.2.2.2.1 hn hp hc x w hx hw L hL hs heq).2 _ hφ
    rw [he] at E
    exact congrArg Complex.re E
  have ev := ib _ hv'
  change value (Gradient.product S [v]) _ _ χ - value (Gradient.product S [0]) _ _ χ = _ at ev
  rw [zeroFactor hn hp hc hb,sub_zero] at ev
  have hφ' := testPos d.pos
  have e := g.2.2.1 hn hp hc b (v,0) hb hv'
  have hpos := (g.2.2.1 hn hp hc (v,0) b hv' hb).2.2.2.1
  have nn := (hpos.2 (test χ) (by simpa using hφ')).2
  rw [ev,neg_sq]
  apply (e.2.2.2.2.2.2.2 _ hφ').2.trans
  apply mul_le_mul_of_nonneg_right _ nn
  have h := ib b hb
  obtain ⟨p,c,-⟩ := singleFacts hn hp hc hb.1
  have h0 := valuePos hn p c hb.1 hb.2 (fun z hz =>
    (d.dec.2.2 z hz).1.le_of_tendsto (d.dec.2.2 z hz).2 j) d.pos
  change value (Gradient.product S [a.1 j]) (a.1 j) a.2 χ -
    value (Gradient.product S [a.2]) (a.1 j) a.2 χ = _ at h
  change 0 ≤ value (Gradient.product S [a.1 j]) (a.1 j) a.2 χ at h0
  linarith

def admissible (B : Opens (Cn n)) (v : Cn n → ℝ) :=
  BoundedPSH B v ∧ ∀ z ∈ B, v z ∈ Set.Icc (0:ℝ) 1

def factors (t : ℕ) (v : Cn n → ℝ) (us : List (Cn n → ℝ)) :=
  List.replicate t v ++ us

variable {us : List (Cn n → ℝ)}
lemma good (t : ℕ) (hv : admissible B v) (hu : ∀ w ∈ us, BoundedPSH B w) :
    ∀ w ∈ factors t v us, BoundedPSH B w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · rw [(List.mem_replicate.mp h).2]; exact hv.1
  exact hu w h

lemma uniformEnergy (g : GradientProducts) (hn : 1 ≤ n) (ht : PositiveCurrent 0 T)
    (hc : ClosedCurrent T) (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (t : ℕ) (hl : t + us.length + 1 = n) (hu : ∀ w ∈ us, BoundedPSH B w) :
    ∃ D : ℝ, 0 < D ∧ ∀ v, admissible B v →
      (grad (Gradient.product T (factors t v us)) (v,0) (v,0) (test χ)).re ≤ D := by
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_between χ.hasCompactSupport B.isOpen χ.tsupport_subset
  obtain ⟨τ,hτ⟩ := existsTrace hn ht
  obtain ⟨C,hC,bound⟩ := g.2.2.2.2 hn 0 (t+us.length) (by omega) _ K
    χ.hasCompactSupport hk hs hi
  let D := C * (us.map (compactSup K)).prod * τ.real K
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun v hv => ?_⟩
  have hp : 0 + (factors t v us).length ≤ n := by simp [factors]; omega
  obtain ⟨_,⟨μ,hμ⟩,b⟩ := bound ht hc (factors t v us) (by simp [factors])
    (good t hv hu) (prodSpec hn ht hc hp (good t hv hu)) _ hτ v hv.1.1 hv.2
  rw [eval hμ]
  have low : (∫ z, χ z ∂μ) ≤ μ.real (tsupport χ) := by
    rw [← integral_indicator_one (isClosed_tsupport χ).measurableSet]
    apply integral_mono (show Integrable χ μ from (testIntegrable hμ.1 (liftReal χ)).re)
      ((integrable_indicator_iff (isClosed_tsupport χ).measurableSet).mpr
        (integrableOn_const (hμ.1.2 _ χ.hasCompactSupport χ.tsupport_subset).1.ne))
    intro z
    by_cases hz : z ∈ tsupport χ
    · rw [Set.indicator_of_mem hz]; exact (hχ z).2
    simp [hz,image_eq_zero_of_notMem_tsupport hz]
  apply (low.trans (b _ hμ)).trans
  simp only [factors,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate]
  have hvK : compactSup K v ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨z,hz,rfl⟩
    change |v z| ≤ 1
    rw [abs_of_nonneg (hv.2 z (hs hz)).1]
    exact (hv.2 z (hs hz)).2
  have e := pow_le_one₀ D04.supNonneg hvK (n := t)
  rw [show C * (compactSup K v ^ t * (us.map (compactSup K)).prod) * τ.real K =
    compactSup K v ^ t * D by unfold D; ring]
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 D) (pow_nonneg D04.supNonneg t)).trans
    (mul_le_of_le_one_left (le_trans zero_le_one (le_max_left _ _)) e)

/- Each energy step discards the nonnegative moving-potential term. Thus the
   remaining factors other than v can be held fixed throughout the sequence.
   Permutation moves the new limit factor past the copies of v. At zero
   copies the trace is fixed, so dominated convergence suffices. -/
lemma uniform (g : GradientProducts) (hn : 1 ≤ n) (ht : PositiveCurrent 0 T)
    (hc : ClosedCurrent T) (d : Data B a χ)
    (t : ℕ) (hl : t + us.length = n) (hu : ∀ w ∈ us, BoundedPSH B w)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ v, admissible B v →
      value (Gradient.product T (factors t v us)) (a.1 j) a.2 χ ≤ ε := by
  induction t generalizing us ε with
  | zero =>
    have len : 0 + us.length = n := hl
    obtain ⟨hp,hcl⟩ := (recursiveExists hn ht hc us len.le hu).2 _
      (prodSpec hn ht hc len.le hu)
    rw [len] at hp
    obtain ⟨μ,hμ⟩ := existsTrace hn hp
    have lim := (BedfordTaylor.massLimit hμ.1 d.dec χ).sub_const (BedfordTaylor.mass μ χ a.2)
    rw [sub_self] at lim
    filter_upwards [lim.eventually (gt_mem_nhds he)] with j hj v _
    simpa only [factors,List.replicate_zero,List.nil_append,
      evalValue hn hp hcl hμ (BedfordTaylor.term d.dec j) d.dec.2.1] using
      (show value (Gradient.product T us) (a.1 j) a.2 χ ≤ ε by
        rw [evalValue hn hp hcl hμ (BedfordTaylor.term d.dec j) d.dec.2.1]; exact le_of_lt hj)
  | succ t ih =>
    obtain ⟨D,hD,hb⟩ := uniformEnergy g hn ht hc d.pos t (by omega) hu
    have hu' : ∀ w ∈ a.2 :: us, BoundedPSH B w := List.forall_mem_cons.mpr ⟨d.dec.2.1,hu⟩
    filter_upwards [ih (us := a.2 :: us) (by simp; omega) hu' (ε^2/D) (by positivity)] with j hj v hv
    let fs := factors t v us
    have len : 0 + fs.length + 1 = n := by simp [fs,factors]; omega
    have hf := good t hv hu
    obtain ⟨hp,hcl⟩ := (recursiveExists hn ht hc fs (by omega) hf).2 _
      (prodSpec hn ht hc (by omega) hf)
    rw [show 0 + fs.length = n-1 by omega] at hp
    have perm : (a.2 :: fs).Perm (factors t v (a.2 :: us)) := List.perm_middle.symm
    have ha : ∀ w ∈ a.2 :: fs, BoundedPSH B w := List.forall_mem_cons.mpr ⟨d.dec.2.1,hf⟩
    have eq := (BedfordTaylor.productSymmetry hn ht hc _ _ (by simp; omega) ha perm _ _
      (prodSpec hn ht hc (by simp; omega) ha)
      (prodSpec hn ht hc (by simp [factors]; omega) (good t hv hu'))).1
    rw [prodCons hn ht hc len.le hf d.dec.2.1] at eq
    have h := hj v hv
    rw [← eq] at h
    obtain ⟨pp,cc,-⟩ := singleFacts hn hp hcl d.dec.2.1
    have nn := valuePos hn pp cc (BedfordTaylor.term d.dec j) d.dec.2.1 (fun z hz =>
      (d.dec.2.2 z hz).1.le_of_tendsto (d.dec.2.2 z hz).2 j) d.pos
    rw [show factors (t+1) v us = v :: fs by simp [factors,List.replicate_succ,fs],
      prodCons hn ht hc len.le hf hv.1]
    have sq := (energyStep g hn hp hcl d j hv.1).trans
      ((mul_le_mul_of_nonneg_left (hb v hv) nn).trans ((le_div_iff₀ hD).mp h))
    nlinarith
section Unit
open FormCalculus StrongCone CoefficientMass Finset
/- The coefficient of a product of k positive pairs carries a phase from
   commuting the barred differentials. Expansion in the first two real
   columns shows that the frame determinant cancels this phase. -/
def phaseN : ℕ → ℂ
| 0 => 1
| k+1 => Complex.I * (-1)^k * phaseN k

def entry (n r c : ℕ) : ℂ :=
  if c / 2 = (if r < n then r else r-n) then
    if c % 2 = 0 then 1 else if r < n then Complex.I else -Complex.I
  else 0

lemma detAux (k : ℕ) {m : ℕ} (em : m = k*2) (A : Matrix (Fin m) (Fin m) ℂ)
    (ha : ∀ r c, A r c = entry k r c) :
    A.det * phaseN k = 2^k := by
  induction k generalizing m with
  | zero => subst m; simp [phaseN]
  | succ k ih =>
    rw [show (k+1)*2=k*2+2 by omega] at em
    subst m
    let i : Fin (k*2+1) := ⟨k,by omega⟩
    let M := A.submatrix (Fin.succ ∘ i.succAbove) (Fin.succ ∘ Fin.succ)
    have hm : M.det * phaseN k = 2^k := by
      apply ih rfl
      intro r c
      simp only [M,Matrix.submatrix_apply,Function.comp_apply,ha,entry,Fin.val_succ]
      by_cases h : r.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        have : r.val < k := h
        simp only [Fin.val_castSucc,ite_eq_left this,ite_eq_left (Nat.succ_lt_succ this)]
        split_ifs <;> first | rfl | omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        have : k ≤ r.val := le_of_not_gt h
        simp only [Fin.val_succ]
        split_ifs <;> first | rfl | omega
    have aux (j : Fin (k*2+2)) (hj : j.val ≤ 1) :
        (A.submatrix Fin.succ j.succAbove).det =
        (-1)^k * A i.succ (j.succAbove 0) * M.det := by
      rw [Matrix.det_succ_row _ i,sum_eq_single_of_mem 0 (mem_univ _)]
      · have e : (A.submatrix Fin.succ j.succAbove).submatrix i.succAbove
            (0 : Fin (k*2+1)).succAbove = M := by
          ext r c
          simp only [M,Matrix.submatrix_apply,Fin.succAbove_zero,Function.comp_apply]
          rw [Fin.succAbove_of_le_castSucc j _ (by change j.val ≤ c.val + 1; omega)]
        rw [e]
        simp [i]
      intro l _ hl
      have hl' : l.val ≠ 0 := fun e => hl (Fin.ext e)
      rw [Matrix.submatrix_apply,Fin.succAbove_of_le_castSucc j _ (by change j.val ≤ l.val; omega),ha]
      simp [entry,i,show (l.val+1)/2 ≠ 0 by omega]
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have rest (j : Fin (k*2)) : A 0 j.succ.succ = 0 := by
      rw [ha]; simp [entry,show (j.val+1+1)/2 ≠ 0 by omega]
    simp only [rest,mul_zero,zero_mul,sum_const_zero,add_zero,aux 0 (by simp),
      aux (Fin.succ 0) (by simp)]
    simp only [Fin.succAbove_zero]
    rw [Fin.succAbove_of_castSucc_lt (Fin.succ 0) 0 (by simp)]
    simp [ha,i,entry,phaseN,pow_succ]
    have sq : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
    linear_combination (norm := ring_nf) 2 * hm + 2 * M.det * phaseN k * sq -
      2 * M.det * phaseN k * ((-1:ℂ)^k)^2 * Complex.I_sq

lemma frameDet (n : ℕ) : (frameMat n).det * phaseN n = 2^n := by
  apply detAux n rfl
  intro r c
  have e (i : Fin (univ : Idx n).card) :
      ((univ : Idx n).orderEmbOfFin rfl i).val = i.val := by
    let f := (univ : Idx n).orderEmbOfFin (show (univ : Idx n).card = n by simp)
    have h := congrFun (StrictMono.eq_id f.strictMono)
      (Fin.cast (show (univ : Idx n).card = n by simp) i)
    exact congrArg Fin.val h
  obtain ⟨s,rfl⟩ := (finCongr (topCard n)).surjective r
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s
  all_goals
    simp only [frameMat,Matrix.of_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,
      Fin.append_left,Fin.append_right,euclideanFrame,Pi.single_apply,entry,Fin.val_cast,
      Fin.val_castAdd,Fin.val_natAdd,finProdFinEquiv_symm_apply,Fin.ext_iff,e,Fin.val_zero,
      Fin.divNat,Fin.modNat]
    have hi := i.isLt
    simp only [card_univ,Fintype.card_fin] at hi ⊢
    split_ifs <;> first | omega | simp

/- Factor the coefficients into a minor and its conjugate by simultaneous
   expansion in the two index sets. Only the factorization is needed. -/
lemma elemAux (k : ℕ) (a : Fin k → Cn n) :
    ∃ f : Idx n → ℂ, ∀ I J : Idx n, I.card = k → J.card = k →
      elementaryProduct a I J = phaseN k * f I * conj (f J) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,fun I J hi hj => ?_⟩
    simp [card_eq_zero.mp hi,card_eq_zero.mp hj,elementaryProduct,wedgeProduct,unitForm,basisForm,phaseN]
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun j => a j.succ)
    let b := elementaryProduct (fun j : Fin k => a j.succ)
    let d (I : Idx n) (i : Fin n) := if i ∈ I then a 0 i * rankSign i I * f (I.erase i) else 0
    refine ⟨fun I => ∑ i, d I i,fun I J hi hj => ?_⟩
    have eq : elementaryProduct a = w (positivePair (a 0)) b := by
      simp [b,elementaryProduct,wedgeProduct,List.ofFn_succ]; rfl
    rw [eq]
    change w (Complex.I • w (∑ i, a 0 i • dz i) (∑ j, conj (a 0 j) • dzBar j)) b I J = _
    simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,
      Finset.sum_apply,smul_eq_mul,mul_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    have e : w (w (dz i) (dzBar j)) b = leftWedge (dz i) (leftWedge (dzBar j) b) :=
      W_z1 (LinearMap.mul ℂ ℂ) (dzBar j) b i
    rw [e,createZ,createBar]
    by_cases h : i ∈ I
    · by_cases l : j ∈ J
      · have ci := card_erase_of_mem h
        rw [hi,Nat.succ_sub_one] at ci
        have cj := card_erase_of_mem l
        rw [hj,Nat.succ_sub_one] at cj
        simp only [d,h,l,ite_true,smul_eq_mul,ci,b,hf _ _ ci cj,phaseN,rankSign,
          map_mul,map_pow,map_neg,map_one]
        ring
      simp [h,l,d]
    simp [h,d]

lemma topPos {α : Form n} (ha : StronglyPositive n α) :
    (topEvaluation α).im = 0 ∧ 0 ≤ (topEvaluation α).re := by
  obtain ⟨m,c,a,hc,rfl⟩ := ha
  rw [topEval]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Complex.im_sum,Complex.re_sum]
  have pos (i) : ∃ r : ℝ, 0 ≤ r ∧
      (frameMat n).det * (↑(c i) * elementaryProduct (a i) univ univ) = (r : ℂ) := by
    obtain ⟨f,h⟩ := elemAux n (a i)
    refine ⟨2^n * c i * Complex.normSq (f univ),
      mul_nonneg (mul_nonneg (by positivity) (hc i)) (Complex.normSq_nonneg _),?_⟩
    rw [h _ _ (by simp) (by simp)]
    push_cast
    rw [← Complex.mul_conj,← frameDet]
    ring
  constructor
  · apply sum_eq_zero; intro i _
    obtain ⟨r,_,e⟩ := pos i
    rw [e,Complex.ofReal_im]
  apply sum_nonneg; intro i _
  obtain ⟨r,hr,e⟩ := pos i
  rwa [e,Complex.ofReal_re]

lemma topAt (φ : TestForm B) (z : Cn n) :
    topEvaluation φ z = topEvaluation (fun I J => φ I J z) := by
  unfold topEvaluation evalForm
  let L : SmoothTest B ℂ →+ ℂ := ⟨⟨fun f => f z,rfl⟩,fun _ _ => rfl⟩
  change L _ = _
  simp only [map_sum]
  apply sum_congr rfl; intro I _
  apply sum_congr rfl; intro J _
  split <;> rfl

lemma unitPos (B : Opens (Cn n)) : PositiveCurrent 0 (unitCurrent B) := by
  constructor
  · refine ⟨Nat.zero_le _,Nat.zero_le _,fun φ => ?_⟩
    rw [Capacity.unitCurrent_apply,Capacity.unitCurrent_apply]
    apply integral_congr_ae
    apply Eventually.of_forall; intro z
    rw [topAt,topAt,topEval,topEval]
    simp [typePart]
  intro φ h
  rw [Capacity.unitCurrent_apply]
  have hi := (topEvaluation φ).continuous.integrable_of_hasCompactSupport
    (μ := volume) (topEvaluation φ).hasCompactSupport
  have pos (z) : (topEvaluation φ z).im = 0 ∧ 0 ≤ (topEvaluation φ z).re := by
    by_cases hz : z ∈ B
    · rw [topAt]; exact topPos (by simpa using h.2 z hz)
    have ez : topEvaluation φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz ((topEvaluation φ).tsupport_subset h))
    rw [ez]; simp
  change RCLike.im (∫ z, topEvaluation φ z) = 0 ∧ 0 ≤ RCLike.re (∫ z, topEvaluation φ z)
  rw [← integral_im hi,← integral_re hi]
  exact ⟨integral_eq_zero_of_ae (Eventually.of_forall fun z => (pos z).1),
    integral_nonneg fun z => (pos z).2⟩

def integ (B : Opens (Cn n)) := regularDistribution B (fun _ => (1:ℂ))
  (by unfold lebesgueVolume; exact locallyIntegrableOn_const _)

lemma intEq (f : SmoothTest B ℂ) : integ B f = ∫ z, f z := by
  unfold integ regularDistribution
  rw [TestFunction.integralAgainstBilinCLM_eq_integral (by unfold lebesgueVolume; exact locallyIntegrableOn_const _)]
  simp [lebesgueVolume]

lemma intLine (f : SmoothTest B ℂ) (v : Cn n) :
    integ B (TestFunction.lineDerivCLM ℂ v f) = 0 := by
  let g : SmoothTest B ℂ := TestFunction.lineDerivCLM ℂ v f
  have hf := f.contDiff.differentiable (by simp)
  have eq (x) : g x = fderiv ℝ f x v := by
    rw [show g = _ from rfl,TestFunction.lineDerivCLM_apply_of_le (by simp),
      (hf x).lineDeriv_eq_fderiv]
  have hi := g.continuous.integrable_of_hasCompactSupport (μ := volume) g.hasCompactSupport
  rw [show ⇑g = _ from funext eq] at hi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1:ℂ)) (g := ⇑f) (v := v) (μ := volume)
    (by simp) (by simpa using hi)
    (by simpa using f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf x)
  change integ B g = _
  rw [intEq]
  simp_rw [eq]
  simpa using h

lemma unitClosed (B : Opens (Cn n)) : ClosedCurrent (unitCurrent B) := by
  intro φ
  rw [Capacity.unitCurrent_apply]
  have e (ψ : TestForm B) : topEvaluation ψ = (frameMat n).det • ψ univ univ := by
    apply TestFunction.ext; intro z
    rw [topAt,topEval]; rfl
  unfold lebesgueVolume
  rw [e,← intEq,map_smul]
  simp [testDel,testDelBar,formDerivative,Finset.sum_apply,createZ,createBar,
    testZ,testZBar,testX,testY,intLine]
end Unit

/- Enlarge the common compact support before choosing the cutoff so that
   the test is identically one on a neighborhood, as required for Stokes. -/
lemma clipped {D : Opens (Cn n)} {x : Cn n} {R : ℝ} (hR : 0 < R)
    (hB : (B : Set _) = euclideanBall x R) (sub : euclideanClosedBall x R ⊆ D)
    (h : DecreasingPSH D a) {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ B) :
    ∃ (b : PotentialSequence n) (χ : SmoothTest B ℝ), Data B b χ ∧
      ∀ z ∈ K, χ z = 1 ∧ ∀ j, b.1 j z - b.2 z = a.1 j z - a.2 z := by
  have hd : Continuous (fun z => euclideanDist z x) :=
    Radial.len_cont.comp (continuous_id.sub continuous_const)
  have small : ∃ r : ℝ, 0 < r ∧ r < R ∧ K ⊆ euclideanBall x r := by
    rcases K.eq_empty_or_nonempty with rfl | he
    · exact ⟨R/2,half_pos hR,half_lt_self hR,Set.empty_subset _⟩
    obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn he hd.continuousOn
    have hz' := hs hz
    rw [hB] at hz'
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hR (show euclideanDist z x < R from hz'))
    exact ⟨r,(le_max_left _ _).trans_lt hr,hr',fun w hw =>
      (hm hw).trans_lt ((le_max_right _ _).trans_lt hr)⟩
  obtain ⟨r,hr,hrR,hKr⟩ := small
  obtain ⟨C,M,A,s,t,U,hm,_,hrs,hst,htr,hU,hsub,_,rest⟩ :=
    clipPotentials x r R D.isOpen hr hrR sub
      (fun _ : Fin 1 => a.1) (fun _ => a.2)
      (fun _ => h.1) (fun _ => h.2.1.1) (fun _ => h.2.1.2) (fun _ => h.2.2)
  let H := fun z => A * (euclideanDist z x ^ 2 - R ^ 2)
  let f := fun (w : Cn n → ℝ) z => max (w z - C) (H z)
  let b : PotentialSequence n := (fun k => f (a.1 k),f a.2)
  let L := euclideanClosedBall x t
  have hL := Radial.compact x ((hr.trans hrs).trans hst).le
  have hLB : L ⊆ B := by rw [hB]; exact fun _ hz => lt_of_le_of_lt hz htr
  have hBU : (B : Set _) ⊆ U := by rw [hB]; exact fun z hz => hsub (show euclideanDist z x ≤ R from le_of_lt hz)
  obtain ⟨hh,_,lim,prop⟩ := rest
  have P := prop 0
  have dec : DecreasingPSH B b := by
    refine ⟨fun k => Clip.restrict (P _ (.inr ⟨k,rfl⟩)).2.1 B.isOpen hBU,
      ⟨Clip.restrict (P _ (.inl rfl)).2.1 B.isOpen hBU,?_⟩,
      fun z hz => lim 0 z (hBU hz)⟩
    intro E he hE
    obtain ⟨N,hN⟩ := he.exists_bound_of_continuousOn hh.continuous.continuousOn
    refine ⟨max M N,fun z hz => ?_⟩
    have bd := (P _ (.inl rfl)).1 z (hBU (hE hz))
    change |max (a.2 z - C) (H z)| ≤ _
    refine abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      (bd.1.trans (le_max_left _ _)),max_le ?_ ?_⟩
    · exact bd.2.trans ((by linarith : (-1:ℝ) ≤ M).trans (le_max_left _ _))
    exact (le_abs_self _).trans ((hN z hz).trans (le_max_right _ _))
  obtain ⟨E,hE,hLE,hEB⟩ := exists_compact_between hL B.isOpen hLB
  obtain ⟨χ,hχ,h1⟩ := PositiveMeasure.cutoff (U := B) hE hEB
  refine ⟨b,χ,⟨dec,hχ,?_⟩,?_⟩
  · intro j
    have reg (w) (hw : w = a.2 ∨ ∃ k, w = a.1 k) (hb : BoundedPSH B (f w)) :
        ∃ g, Regular B (g,f w) ∧ ∀ k z, z ∈ (B : Set _) \ L → g k z = H z := by
      obtain ⟨g,hg,hl⟩ := (P _ hw).2.2.2.2
      exact ⟨g,⟨⟨fun k => Clip.restrict (hg k).2 B.isOpen hBU,hb,fun z hz =>
        ⟨(hl z (hBU hz)).1,(hl z (hBU hz)).2.1⟩⟩,fun k => (hg k).1.mono hBU⟩,
        fun k z hz => ((hl z (hBU hz.1)).2.2 k).2 (lt_of_not_ge hz.2)⟩
    obtain ⟨g,hg,eg⟩ := reg _ (.inr ⟨j,rfl⟩) (BedfordTaylor.term dec j)
    obtain ⟨l,hl,el⟩ := reg _ (.inl rfl) dec.2.1
    refine ⟨((g,b.1 j),(l,b.2)),L,⟨hg,hl⟩,rfl,hL,hLB,
      fun k z hz => (eg k z hz).trans (el k z hz).symm,fun z hz => ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp (hLE hz)] with y hy
    funext I J
    simp [testAt,test,constantTest,liftReal,h1 y hy]
  intro z hz
  have m : z ∈ euclideanBall x s := lt_trans (hKr hz) hrs
  refine ⟨h1 _ (interior_subset (hLE (le_of_lt (lt_trans m hst)))),fun j => ?_⟩
  change f (a.1 j) z - f a.2 z = _
  exact (congrArg₂ (· - ·) ((P _ (.inr ⟨j,rfl⟩)).2.2.1 z m)
    ((P _ (.inl rfl)).2.2.1 z m)).trans (sub_sub_sub_cancel_right _ _ _)


lemma measurableLevel {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ B)
    (hu : BoundedPSH B u) (hv : BoundedPSH B v) (η : ℝ) :
    MeasurableSet (K ∩ {z | η < u z - v z}) := by
  have m (w) (hw : BoundedPSH B w) : Measurable (fun z : K => w z) := by
    have h := (upperSemicontinuousOn_iff_restrict.mpr (hw.1.2.1.1.mono hs)).measurable.ereal_toReal
    simpa only [Set.domRestrict_apply,EReal.toReal_coe] using h
  have h := MeasurableSet.subtype_image hk.measurableSet
    (measurableSet_lt (measurable_const (a := η)) ((m u hu).sub (m v hv)))
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩

lemma dominate (hn : 1 ≤ n) (hp : PositiveCurrent n T) (hc : ClosedCurrent T)
    (ht : IsTraceMeasure n T μ) (d : Data B a χ) (j : ℕ)
    {E : Set (Cn n)} (hm : MeasurableSet E) (hf : μ E ≠ ∞)
    (η : ℝ) (hE : ∀ z ∈ E, χ z = 1 ∧ η ≤ a.1 j z - a.2 z) :
    η * μ.real E ≤ value T (a.1 j) a.2 χ := by
  have hu := BedfordTaylor.term d.dec j
  have hv := d.dec.2.1
  rw [valueIntegral hn hp hc ht hu hv,← integral_indicator_one hm,← integral_const_mul]
  apply integral_mono
    (((integrable_indicator_iff hm).mpr (integrableOn_const hf)).const_mul _)
    ((BedfordTaylor.massInt ht.1 hu χ).sub (BedfordTaylor.massInt ht.1 hv χ))
  intro z
  change η * E.indicator (fun _ => (1:ℝ)) z ≤ χ z * a.1 j z - χ z * a.2 z
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,(hE z hz).1,one_mul,one_mul]
    rw [mul_one]
    exact (hE z hz).2
  rw [Set.indicator_of_notMem hz,mul_zero]
  by_cases h : z ∈ tsupport χ
  · have l := d.dec.2.2 z (χ.tsupport_subset h)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (l.1.le_of_tendsto l.2 j) (d.pos z).1)
  simp [image_eq_zero_of_notMem_tsupport h]

end CapProof
open CapProof Recursive Gradient

theorem capacityConvergence_conditional (g : GradientProducts) :
    Expected.capacityConvergence := by
  intro n hn B D x R hR hB sub a ha K hk hs η hη E
  obtain ⟨b,χ,d,eq⟩ := clipped hR hB sub ha hk hs
  have hD : K ⊆ D := by
    rw [hB] at hs
    exact fun z hz => sub (show euclideanDist z x ≤ R from le_of_lt (hs hz))
  have hm (j) : MeasurableSet (E j) :=
    measurableLevel hk hD (BedfordTaylor.term ha j) ha.2.1 η
  refine ⟨hm,ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r < ε :=
    (ENNReal.continuous_ofReal.continuousWithinAt.tendsto)
      (gt_mem_nhds (by simpa using hε : ENNReal.ofReal 0 < ε))
  obtain ⟨r,hr,hle⟩ := (eventually_mem_nhdsWithin.and ev).exists
  change 0 < r at hr
  have ht := unitPos B
  have hc := unitClosed B
  filter_upwards [uniform g hn ht hc d n (us := []) rfl (by simp) (η*r)
    (mul_pos hη hr)] with j hj
  unfold relativeCapacity
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun μ => iSup_le fun hμ => ?_
  obtain ⟨_,hv',S,hS,hτ⟩ := hμ
  have len : 0 + (List.replicate n v).length = n := by simp
  have goodv : ∀ w ∈ List.replicate n v, BoundedPSH B w := by
    intro w hw
    rw [(List.mem_replicate.mp hw).2]; exact hv'
  obtain ⟨hp,hcl⟩ := (recursiveExists hn ht hc _ len.le goodv).2 _ hS
  rw [len] at hp
  have hf : μ (E j) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (show E j ⊆ K from Set.inter_subset_left))
      (hτ.1.2 _ hk hs).1).ne
  have h := hj v ⟨hv',hv⟩
  rw [factors,List.append_nil,prodEq hn ht hc len.le goodv hS] at h
  have low := dominate hn hp hcl hτ d j (hm j) hf η (fun z hz =>
    ⟨(eq z hz.1).1,by rw [(eq z hz.1).2 j]; exact le_of_lt hz.2⟩)
  have bnd := le_of_mul_le_mul_left (low.trans h) hη
  exact (ofReal_measureReal hf).symm.le.trans ((ENNReal.ofReal_le_ofReal bnd).trans hle.le)

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«capacityConvergence» : _root_.«FourVolumes».«AN05».«Expected».«capacityConvergence» :=
  @_root_.«FourVolumes».«AN05».«capacityConvergence_conditional» (@_root_.«FourVolumes».«AN05».«Gradient».«gradientProducts»)
