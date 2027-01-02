import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SparseSum
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND05.SparseSum
open MetricNames RationalCodes Enumeration FND04.PairData FND04.Pair OracleBlocks Filter Topology RealOperations
noncomputable section
open scoped Classical

theorem runRec (f : Name → ℕ → ℕ → ℕ) (g h : Op)
    (hg : Runs g) (hh : Runs h)
    (base : ∀ p x, f p x 0 = g p x)
    (step : ∀ p x j, f p x (j+1) = h p (pairT x (pairT j (f p x j)))) :
    Runs (fun p z => f p (fstT z) (sndT z)) := by
  obtain ⟨⟨a,ha,ea⟩,ca⟩ := hg
  obtain ⟨⟨b,hb,eb⟩,cb⟩ := hh
  constructor
  · refine ⟨_, generatedIteration a b ha hb, fun p z => ?_⟩
    dsimp only
    induction sndT z with
    | zero => simp [iteration,base,ea]
    | succ j ih => simp [iteration,ih,eb,step]
  · intro p hp
    have hc : Computable₂ (fun x (j : ℕ × ℕ) => h p (pairT (fstT x) (pairT j.1 j.2))) :=
      ((cb p hp).comp (pairT_pr.to_comp.comp (fstT_pr.to_comp.comp .fst)
        (pairT_pr.to_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd)))).to₂
    apply (Computable.nat_rec sndT_pr.to_comp ((ca p hp).comp fstT_pr.to_comp) hc).of_eq
    intro z
    dsimp only
    induction sndT z with
    | zero => exact (base p _).symm
    | succ j ih => simp [step,ih]

theorem qw {f : ℕ → ℕ} (h : Primrec f) : Q (fun z => weight (f z)) := by
  have k := qeps (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp h))
  simpa only [weight,eps,pow_mul,show (2:ℚ)^2 = 4 by norm_num] using k

def flag (p : Name) (x n : ℕ) := if x ∈ seen p n then 1 else 0

theorem flags : Runs (fun p z => flag p (fstT z) (sndT z)) := by
  let test := fun z => if sndT z = (fstT (fstT z))+1 then 1 else sndT (sndT (fstT z))
  have ht : Primrec test := Primrec.ite
    (Primrec.eq.comp sndT_pr (Primrec.succ.comp (fstT_pr.comp fstT_pr)))
    (.const _) (sndT_pr.comp (sndT_pr.comp fstT_pr))
  apply runRec flag _ _ (fixed (.const 0))
    ((fixed ht).comp ((fixed Primrec.id).pair (readName.comp (fixed pa))))
  · simp [flag,seen]
  · intro p x j
    have eq : x ∈ seen p (j+1) ↔ p j = x+1 ∨ x ∈ seen p j := by
      change (∃ s < j+1, p s = x+1) ↔ _
      constructor
      · rintro ⟨s,hs,he⟩
        by_cases h : s = j
        · exact .inl (h ▸ he)
        exact .inr ⟨s,by omega,he⟩
      · rintro (h|⟨s,hs,he⟩)
        · exact ⟨j,by omega,h⟩
        exact ⟨s,by omega,he⟩
    simp [test,A,flag,eq,ite_or]


theorem stages : Runs stage := by
  let f := fun p x j => code (partialSum (seen p x) j)
  let add := fun z => code (rat (B (fstT z)) +
    (if sndT z = 1 then 2 * weight (A (fstT z)) else 0))
  have ha : Primrec add := ((Q.read (pb.comp fstT_pr)).add
    (Q.branch (Primrec.eq.comp sndT_pr (.const 1))
      ((Q.const 2).mul (qw (pa.comp fstT_pr))) (Q.const 0))).encode
  have h := (fixed ha).comp ((fixed Primrec.id).pair
    (flags.comp (fixed (pairT_pr.comp pa fstT_pr))))
  have r : Runs (fun p z => f p (fstT z) (sndT z)) := by
    apply runRec f _ _ (fixed (.const (code 0))) h
    · simp [f,partialSum]
    · intro p x j
      by_cases hj : j ∈ seen p x <;>
        simp [add,A,B,f,partialSum,Finset.sum_range_succ,rat_code,flag,digit,hj]
  unfold stage
  simpa [f] using r.comp (fixed (pairT_pr.comp Primrec.id Primrec.id))

theorem dn (A e) : 0 ≤ digit A e := by
  unfold digit weight
  split <;> positivity

theorem major (A : Set ℕ) (k : ℕ) :
    Summable (fun n => (digit A (n+k) : ℝ)) ∧
    (∑' n, (digit A (n+k) : ℝ)) ≤ (2/3 : ℝ) * (4^k : ℝ)⁻¹ := by
  have hs := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 4⁻¹ by norm_num)
    (by norm_num)).mul_left ((1/2:ℝ) * (4^k : ℝ)⁻¹)
  have hb (n : ℕ) : (digit A (n+k) : ℝ) ≤ (1/2:ℝ) * (4^k : ℝ)⁻¹ * (4⁻¹:ℝ)^n := by
    unfold digit
    split
    · simp only [weight,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,pow_succ,
        pow_add,mul_inv,inv_pow]
      exact le_of_eq (by ring)
    · rw [Rat.cast_zero]; positivity
  have h := Summable.of_nonneg_of_le (fun n => Rat.cast_nonneg.mpr (dn A (n+k))) hb hs.summable
  refine ⟨h,(h.tsum_le_tsum hb hs.summable).trans ?_⟩
  rw [hs.tsum_eq]
  exact le_of_eq (by ring)

theorem summ (A) : Summable (fun e => (digit A e : ℝ)) := (major A 0).1

theorem tailEq (A k) : (partialSum A k : ℝ) + (∑' n, (digit A (n+k) : ℝ)) = value A := by
  simpa [partialSum,value] using (summ A).sum_add_tsum_nat_add k

theorem below (A k) : (partialSum A k : ℝ) ≤ value A :=
  (le_add_of_nonneg_right (tsum_nonneg (fun n => Rat.cast_nonneg.mpr (dn A (n+k))))).trans_eq
    (tailEq A k)

theorem gap : gapSpec := by
  intro A e
  have he := tailEq A (e+1)
  rw [partialSum,Finset.sum_range_succ,Rat.cast_add] at he
  unfold residual partialSum
  constructor
  · intro h
    have hb := (major A (e+1)).2
    rw [show digit A e = 0 by simp [digit,h], Rat.cast_zero] at he
    simp only [weight,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    linarith
  · intro h
    have hb := below A (e+1)
    rw [partialSum,Finset.sum_range_succ,Rat.cast_add,show digit A e = 2 * weight e by simp [digit,h],
      Rat.cast_mul,Rat.cast_ofNat] at hb
    linarith


theorem pm {A B : Set ℕ} {n m : ℕ} (hn : n ≤ m)
    (h : ∀ i ∈ Finset.range n, i ∈ A → i ∈ B) :
    partialSum A n ≤ partialSum B m := by
  unfold partialSum
  refine le_trans (b := ∑ i ∈ Finset.range n, digit B i) (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => dn B i))
  intro i hi
  by_cases ha : i ∈ A
  · simp [digit,ha,h i hi ha]
  rw [show digit A i = 0 by simp [digit,ha]]
  exact dn B i

theorem approximation : approximationSpec := by
  refine ⟨stages.index,stages.2,?_⟩
  rintro p _ rfl
  have upperBound (n) : (partialSum (seen p n) n : ℝ) ≤ value (entries p) := by
    refine le_trans ?_ (below (entries p) n)
    exact Rat.cast_le.mpr (pm le_rfl (fun i _ ⟨s,_,hs⟩ => ⟨s,hs⟩))
  have one : value (entries p) ≤ 1 := by
    have h := (major (entries p) 0).2
    norm_num at h
    unfold value
    linarith
  simp only [stage,center,rat_code]
  refine ⟨?_,?_,⟨tsum_nonneg (fun i => Rat.cast_nonneg.mpr (dn _ i)),one⟩,
    (summ _).hasSum,?_⟩
  · intro n m h
    exact pm h (fun i _ ⟨s,hs,he⟩ => ⟨s,hs.trans_le h,he⟩)
  · intro n
    refine ⟨Finset.sum_nonneg (fun i _ => dn _ i),?_⟩
    exact_mod_cast (upperBound n).trans one
  · apply tendsto_order.2
    constructor
    · intro b hb
      have lim : Tendsto (fun k => (partialSum (entries p) k : ℝ)) atTop
          (𝓝 (value (entries p))) := by
        simpa [partialSum,value] using (summ (entries p)).hasSum.tendsto_sum_nat
      obtain ⟨k,hk⟩ := (lim.eventually (lt_mem_nhds hb)).exists
      have ready : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k, i ∈ entries p → i ∈ seen p n := by
        apply (eventually_all_finset _).2
        intro i _
        by_cases hi : i ∈ entries p
        · obtain ⟨s,hs⟩ := hi
          exact (eventually_gt_atTop s).mono fun n hn _ => ⟨s,hn,hs⟩
        exact Eventually.of_forall fun _ h => (hi h).elim
      filter_upwards [ready,eventually_ge_atTop k] with n hn hkn
      exact lt_of_lt_of_le hk (Rat.cast_le.mpr (pm hkn hn))
    · intro b hb
      exact Eventually.of_forall fun n => (upperBound n).trans_lt hb


def precision (e : ℕ) := 2 * (e+1) + 2

abbrev high (p : Name) (e : ℕ) (q : ℚ) : Prop :=
  q + weight e < rat (p (precision e))

def recovered (p : Name) : ℕ → ℚ
  | 0 => 0
  | e+1 => recovered p e + if high p e (recovered p e) then 2 * weight e else 0

def bit (p : Name) (e : ℕ) := if high p e (recovered p e) then 1 else 0

theorem high_iff {S p} (hp : Valid center p (value S)) (e) :
    high p e (partialSum S e) ↔ e ∈ S := by
  have he : error (precision e) = (weight e : ℝ) / 4 := by
    unfold precision error weight
    rw [Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,pow_add,pow_mul,
      show (2:ℝ)^2 = 4 by norm_num,mul_inv,div_eq_mul_inv]
  have h := approx hp (precision e)
  rw [he,abs_lt] at h
  unfold center at h
  have hw : 0 < (weight e : ℝ) := by unfold weight; positivity
  unfold high
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_add]
  constructor
  · intro ht
    by_contra hn
    have hu := (gap S e).1 hn
    unfold residual at hu
    linarith
  · intro hy
    have hl := (gap S e).2 hy
    unfold residual at hl
    linarith

theorem recovered_eq {S p} (hp : Valid center p (value S)) (e) :
    recovered p e = partialSum S e := by
  induction e with
  | zero => simp [recovered,partialSum]
  | succ e ih =>
    rw [recovered,ih,if_congr (high_iff hp e) rfl rfl]
    simp [partialSum,digit,Finset.sum_range_succ]

def sampleAt (p : Name) (z : ℕ) := pairT z (p (precision (A z)))

theorem sampleRuns : Runs sampleAt :=
  (fixed Primrec.id).pair (readName.comp (fixed
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp pa)) (.const 2))))

def test (z : ℕ) := rat (B (fstT z)) + weight (A (fstT z)) < rat (sndT z)

theorem testPrim : PrimrecPred test :=
  qlt ((Q.read (pb.comp fstT_pr)).add (qw (pa.comp fstT_pr))) (Q.read sndT_pr)

theorem recRuns : Runs (fun p e => code (recovered p e)) := by
  let update := fun z => code (rat (B (fstT z)) +
    if test z then 2 * weight (A (fstT z)) else 0)
  have hu : Primrec update := ((Q.read (pb.comp fstT_pr)).add
    (Q.branch testPrim ((Q.const 2).mul (qw (pa.comp fstT_pr))) (Q.const 0))).encode
  have r : Runs (fun p z => code (recovered p (sndT z))) := by
    apply runRec (fun p _ e => code (recovered p e)) _ _
      (fixed (.const (code 0))) ((fixed hu).comp sampleRuns)
    · intros; rfl
    · intro p x j
      simp [update,test,A,B,sampleAt,recovered,rat_code,high]
  simpa using r.comp (fixed (pairT_pr.comp (.const 0) Primrec.id))

theorem bitRuns : Runs bit := by
  have ht : Primrec (fun z => if test z then 1 else 0) :=
    Primrec.ite testPrim (.const 1) (.const 0)
  have r := (fixed ht).comp (sampleRuns.comp
    ((fixed (.const 0)).pair ((fixed Primrec.id).pair recRuns)))
  unfold bit
  simpa [sampleAt,test,A,B,rat_code,high] using r

theorem recovery : recoverySpec := by
  obtain ⟨i,hi⟩ := bitRuns.index
  refine ⟨i,bit,hi,bitRuns.2,?_⟩
  intro S p hp e
  simp only [bit,recovered_eq hp,high_iff hp]

end
end PC2D1.FND05.SparseSum

