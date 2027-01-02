import Mathlib.Algebra.Order.Group.MinMax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RealOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleBlocks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

namespace PC2D1.FND05.RealOperations
open MetricNames RationalCodes Enumeration FND04.PairData FND04.Pair OracleBlocks Filter Topology
noncomputable section

abbrev Op := Name → ℕ → ℕ
/-- A single oracle block works for all streams. The second clause tracks ordinary computability. -/
def Runs (f : Op) : Prop :=
  (∃ g, Generated g ∧ ∀ p n, g (MetricNames.graph p) n = Part.some (f p n)) ∧
  ∀ p, Computable p → Computable (f p)

theorem readName : Runs (fun p n => p n) := by
  obtain ⟨e, he⟩ := sequences.2.1
  have eq (p : Name) : MetricNames.graph p = OracleBlocks.graph p := by
    ext z
    constructor
    · rintro ⟨n,rfl⟩
      simp [OracleBlocks.graph]
    · intro h
      change p (fstT z) = sndT z at h
      exact ⟨fstT z, by dsimp; rw [h]; exact (reconstruction z).1⟩
  refine ⟨⟨Oracle.phi e, Uniform.generated ⟨e,fun _ _ => rfl⟩,fun p n => ?_⟩,fun _ hp => hp⟩
  rw [eq]
  exact Part.eq_some_iff.mpr (he p n)

theorem fixed {f : ℕ → ℕ} (hf : Primrec f) : Runs (fun _ => f) :=
  ⟨⟨_,.pr _ hf, fun _ _ => rfl⟩,fun _ _ => hf.to_comp⟩

theorem Runs.comp {f g : Op} (hf : Runs f) (hg : Runs g) :
    Runs (fun p n => f p (g p n)) := by
  obtain ⟨⟨a,ha,ea⟩,ca⟩ := hf
  obtain ⟨⟨b,hb,eb⟩,cb⟩ := hg
  exact ⟨⟨_,hb.bind ha,by simp [ea,eb]⟩,fun p h => (ca p h).comp (cb p h)⟩

theorem Runs.pair {f g : Op} (hf : Runs f) (hg : Runs g) :
    Runs (fun p n => pairT (f p n) (g p n)) := by
  obtain ⟨⟨a,ha,ea⟩,ca⟩ := hf
  obtain ⟨⟨b,hb,eb⟩,cb⟩ := hg
  exact ⟨⟨_,ha.pair hb,by simp [ea,eb]⟩,fun p h =>
    pairT_pr.to_comp.comp (ca p h) (cb p h)⟩

theorem Runs.index {f : Op} (hf : Runs f) :
    ∃ e, ∀ p, Oracle.computes e (MetricNames.graph p) (f p) := by
  obtain ⟨g,hg,eg⟩ := hf.1
  obtain ⟨e,he⟩ := hg.uniform
  exact ⟨e,fun p n => Part.eq_some_iff.mp ((he _ _).trans (eg p n))⟩

def seek (f : Op) (p : Name) (n : ℕ) :=
  Nat.rfind fun t => Part.some (decide (f p (pairT n t) = 0))

theorem seekIndex {f : Op} (hf : Runs f) :
    ∃ g, Generated g ∧ ∀ p n, g (MetricNames.graph p) n = seek f p n := by
  obtain ⟨g,hg,eg⟩ := hf.1
  exact ⟨_,generatedSearch _ hg,by simp [search,seek,eg]⟩

theorem seekDom (f : Op) (p : Name) (n : ℕ) :
    (seek f p n).Dom ↔ ∃ t, f p (pairT n t) = 0 := by
  unfold seek
  refine Nat.rfind_dom.trans ?_
  simp

/-- Stop at the first zero of the test and evaluate the output at that stage. -/
theorem seekResult {f g : Op} (hf : Runs f) (hg : Runs g) :
    ∃ e, ∀ p (P : ℕ → ℕ → Prop),
      (∀ n, ∃ t, f p (pairT n t) = 0) →
      (∀ n t, f p (pairT n t) = 0 → P n (g p (pairT n t))) →
      ∃ r, Oracle.computes e (MetricNames.graph p) r ∧ (Computable p → Computable r) ∧
        ∀ n, P n (r n) := by
  obtain ⟨a,ha,ea⟩ := seekIndex hf
  obtain ⟨b,hb,eb⟩ := hg.1
  obtain ⟨e,he⟩ := (((Generated.pr _ Primrec.id).pair ha).bind hb).uniform
  refine ⟨e,fun p P hex hs => ?_⟩
  have hd (n) := (seekDom f p n).mpr (hex n)
  let t := fun n => (seek f p n).get (hd n)
  have ht (n) : t n ∈ seek f p n := Part.get_mem _
  refine ⟨fun n => g p (pairT n (t n)),fun n => ?_,fun hp => ?_,fun n => hs n (t n) ?_⟩
  · simp only [he,Part.bind_some,ea,Part.eq_some_iff.mpr (ht n),Part.map_some,eb,id]
    exact Part.mem_some _
  · have c : Computable₂ (fun n j => decide (f p (pairT n j) = 0)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp.comp
        ((hf.2 p hp).comp pairT_pr.to_comp)
    have ct : Computable t := (Partrec.rfind (p := fun n j => Part.some (decide (f p (pairT n j) = 0))) c.partrec).of_eq_tot ht
    exact (hg.2 p hp).comp (pairT_pr.to_comp.comp Computable.id ct)
  · simpa using Nat.rfind_spec (ht n)

def eps (n : ℕ) : ℚ := (2 ^ n : ℚ)⁻¹
@[simp] theorem eps_cast (n) : (eps n : ℝ) = error n := by simp [eps,error]
theorem small : Tendsto error atTop (𝓝 0) := by
  unfold error
  simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)

theorem pos (n) : 0 < error n := by unfold error; positivity
theorem approx {p x} (h : Valid center p x) (n) : |center (p n) - x| < error n :=
  (Real.dist_eq ..) ▸ h n

theorem conv {p x} (h : Valid center p x) : Tendsto (fun n => center (p n)) atTop (𝓝 x) :=
  Metric.tendsto_nhds.mpr fun _ hd =>
    (small.eventually (gt_mem_nhds hd)).mono fun n hn => (h n).trans hn

theorem qeps {u : ℕ → ℕ} (h : Primrec u) : Q (fun z => eps (u z)) := by
  have r := Q.read (dyadicTheorem.2.2.1.comp h)
  simpa only [rat_code,eps] using r

theorem qlt {u v : ℕ → ℚ} (a : Q u) (b : Q v) : PrimrecPred (fun z => u z < v z) := by
  simpa only [not_le] using (b.le a).not

abbrev pack (p q : Name) : Name := fun n => pairT (p n) (q n)
theorem packComp {p q : Name} (a : Computable p) (b : Computable q) :
    Computable (pack p q) := pairT_pr.to_comp.comp a b

def access (i j : ℕ → ℕ) : Op :=
  fun p z => pairT z (pairT (fstT (p (i z))) (sndT (p (j z))))

theorem accessRuns {i j : ℕ → ℕ} (a : Primrec i) (b : Primrec j) : Runs (access i j) :=
  (fixed Primrec.id).pair (((fixed fstT_pr).comp (readName.comp (fixed a))).pair
    ((fixed sndT_pr).comp (readName.comp (fixed b))))

@[simp] theorem access_pack (i j p q z) :
    access i j (pack p q) z = pairT z (pairT (p (i z)) (q (j z))) := by simp [access,pack]

theorem testPR {P : ℕ → Prop} [DecidablePred P] (h : PrimrecPred P) :
    Primrec (fun z => if P z then 0 else 1 : ℕ → ℕ) :=
  Primrec.ite h (.const _) (.const _)

theorem comparisonTheorem : comparisonSpec := by
  let test := fun z => if rat (fstT (sndT z)) + eps (sndT (fstT z)) <
    rat (sndT (sndT z)) - eps (sndT (fstT z)) then 0 else 1
  have d := qeps (sndT_pr.comp fstT_pr)
  have ht : Primrec test := testPR (qlt ((Q.read (fstT_pr.comp sndT_pr)).add d)
    ((Q.read (sndT_pr.comp sndT_pr)).sub d))
  obtain ⟨g,hg,eg⟩ := seekIndex ((fixed ht).comp (accessRuns sndT_pr sndT_pr))
  obtain ⟨e,he⟩ := hg.uniform
  refine ⟨e,fun x y p q hp hq => ?_⟩
  unfold inputs
  rw [he,eg,seekDom]
  change (∃ t, test (access sndT sndT (pack p q) (pairT 0 t)) = 0) ↔ _
  simp only [test,access_pack,Machine.left,Machine.right,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  constructor
  · rintro ⟨n,hn⟩
    have b : center (p n) + error n < center (q n) - error n := by
      simpa [center] using Rat.cast_lt (K := ℝ) |>.mpr hn
    linarith [(abs_lt.mp (approx hp n)).1,(abs_lt.mp (approx hq n)).2]
  · intro h
    have a := (conv hp).add small
    have b := (conv hq).sub small
    obtain ⟨n,hn⟩ := (a.eventually_lt b (by simpa using h)).exists
    refine ⟨n, (Rat.cast_lt (K := ℝ)).mp ?_⟩
    simpa [center] using hn

def emit (P : ℕ → ℕ → ℕ → Prop) [∀ i n a, Decidable (P i n a)] : Op :=
  fun p z => if P (fstT z) (sndT z) (p (sndT z)) then fstT z + 1 else 0

theorem emitRuns (P : ℕ → ℕ → ℕ → Prop) [∀ i n a, Decidable (P i n a)]
    (h : PrimrecPred (fun z => P (fstT (fstT z)) (sndT (fstT z)) (sndT z))) :
    Runs (emit P) := by
  have u := Primrec.ite h (Primrec.succ.comp (fstT_pr.comp fstT_pr)) (.const 0)
  unfold emit
  simpa using (fixed u).comp ((fixed Primrec.id).pair (readName.comp (fixed sndT_pr)))

theorem emits (P : ℕ → ℕ → ℕ → Prop) [∀ i n a, Decidable (P i n a)]
    (p : Name) (i) : i ∈ entries (emit P p) ↔ ∃ n, P i n (p n) := by
  constructor
  · rintro ⟨z,h⟩
    unfold emit at h
    split at h
    · cases Nat.succ.inj h
      exact ⟨_,by assumption⟩
    · omega
  · rintro ⟨n,h⟩
    exact ⟨pairT i n,by simp [emit,h]⟩

def lo (i n a : ℕ) := rat i < rat a - eps n
def hi (i n a : ℕ) := rat a + eps n < rat i
instance (i n a) : Decidable (lo i n a) := by unfold lo; infer_instance
instance (i n a) : Decidable (hi i n a) := by unfold hi; infer_instance

theorem loRuns : Runs (emit lo) :=
  emitRuns lo (qlt (Q.read (fstT_pr.comp fstT_pr))
    ((Q.read sndT_pr).sub (qeps (sndT_pr.comp fstT_pr))))
theorem hiRuns : Runs (emit hi) :=
  emitRuns hi (qlt ((Q.read sndT_pr).add (qeps (sndT_pr.comp fstT_pr)))
    (Q.read (fstT_pr.comp fstT_pr)))

theorem emitted {p x} (hp : Valid center p x) :
    entries (emit lo p) = lower x ∧ entries (emit hi p) = upper x := by
  constructor
  · ext i
    rw [emits]
    change _ ↔ center i < x
    constructor
    · rintro ⟨n,h⟩
      have b : center i < center (p n) - error n := by
        simpa [center] using (Rat.cast_lt (K := ℝ)).mpr (show rat i < rat (p n) - eps n from h)
      linarith [(abs_lt.mp (approx hp n)).2]
    · intro h
      obtain ⟨n,hn⟩ := (((conv hp).sub small).eventually (lt_mem_nhds (by simpa using h : center i < x - 0))).exists
      refine ⟨n,(Rat.cast_lt (K := ℝ)).mp ?_⟩
      simpa [center] using hn
  · ext i
    rw [emits]
    change _ ↔ x < center i
    constructor
    · rintro ⟨n,h⟩
      have b : center (p n) + error n < center i := by
        simpa [center] using (Rat.cast_lt (K := ℝ)).mpr (show rat (p n) + eps n < rat i from h)
      linarith [(abs_lt.mp (approx hp n)).1]
    · intro h
      obtain ⟨n,hn⟩ := (((conv hp).add small).eventually (gt_mem_nhds (by simpa using h : x + 0 < center i))).exists
      refine ⟨n,(Rat.cast_lt (K := ℝ)).mp ?_⟩
      simpa [center] using hn

abbrev A (z : ℕ) := fstT (sndT z)
abbrev B (z : ℕ) := sndT (sndT z)
abbrev N (z : ℕ) := fstT (fstT z)
abbrev Tm (z : ℕ) := sndT (fstT z)
theorem pa : Primrec A := fstT_pr.comp sndT_pr
theorem pb : Primrec B := sndT_pr.comp sndT_pr
theorem pn : Primrec N := fstT_pr.comp fstT_pr
theorem pt : Primrec Tm := sndT_pr.comp fstT_pr

/-- Both streams must emit at the sampled positions. Return the lower endpoint once the gap is small. -/
def closeTest (z : ℕ) : ℕ :=
  if 0 < A z ∧ 0 < B z ∧ rat (B z - 1) - rat (A z - 1) < eps (N z) then 0 else 1

theorem fromCuts : ∃ e, ∀ x p q, entries p = lower x → entries q = upper x →
    ∃ r, Oracle.computes e (inputs p q) r ∧ (Computable p → Computable q → Computable r) ∧
      Valid center r x := by
  have a := Primrec.nat_sub.comp pa (.const 1)
  have b := Primrec.nat_sub.comp pb (.const 1)
  have c : Primrec closeTest := testPR ((Primrec.nat_lt.comp (.const 0) pa).and
    ((Primrec.nat_lt.comp (.const 0) pb).and (qlt ((Q.read b).sub (Q.read a)) (qeps pn))))
  have r := accessRuns (fstT_pr.comp sndT_pr) (sndT_pr.comp sndT_pr)
  obtain ⟨e,he⟩ := seekResult ((fixed c).comp r) ((fixed a).comp r)
  refine ⟨e,fun x p q hp hq => ?_⟩
  have ok (n t) : closeTest (access (fun z => fstT (sndT z)) (fun z => sndT (sndT z))
      (pack p q) (pairT n t)) = 0 ↔
      0 < p (fstT t) ∧ 0 < q (sndT t) ∧
      center (q (sndT t)-1) - center (p (fstT t)-1) < error n := by
    rw [← eps_cast]
    simp only [closeTest,A,B,N,access_pack,Machine.left,Machine.right,center,← Rat.cast_sub,
      Rat.cast_lt,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  suffices H : ∃ r, Oracle.computes e (inputs p q) r ∧ (Computable (pack p q) → Computable r) ∧
      Valid center r x by
    obtain ⟨v,cv,hv,vx⟩ := H
    exact ⟨v,cv,fun cp cq => hv (packComp cp cq),vx⟩
  apply he (pack p q) (fun n k => dist (center k) x < error n)
  · intro n
    obtain ⟨a,ha,ax⟩ := exists_rat_btwn (show x - error n / 2 < x by linarith [pos n])
    obtain ⟨b,xb,hb⟩ := exists_rat_btwn (show x < x + error n / 2 by linarith [pos n])
    have l : code a ∈ entries p := by rw [hp]; simpa [lower,center,rat_code] using ax
    have u : code b ∈ entries q := by rw [hq]; simpa [upper,center,rat_code] using xb
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := u
    refine ⟨pairT i j,(ok ..).mpr ?_⟩
    simp [hi,hj,center,rat_code]
    linarith
  · intro n t h
    obtain ⟨l,u,w⟩ := (ok n t).mp h
    have a : p (fstT t)-1 ∈ entries p := ⟨_,(Nat.sub_add_cancel l).symm⟩
    have b : q (sndT t)-1 ∈ entries q := ⟨_,(Nat.sub_add_cancel u).symm⟩
    rw [hp] at a
    rw [hq] at b
    change center _ < x at a
    change x < center _ at b
    simp only [A,access_pack,Machine.left,Machine.right,Real.dist_eq,abs_lt]
    constructor <;> linarith [pos n]

theorem cutsTheorem : cutsSpec := by
  obtain ⟨e,he⟩ := fromCuts
  obtain ⟨l,hl⟩ := loRuns.index
  obtain ⟨u,hu⟩ := hiRuns.index
  refine ⟨fun x => ?_,⟨l,u,fun x p hp => ?_⟩,e,fun x p q hp hq => ?_⟩
  · have ce := fun S => (C02_01.presentations S).2.2.1
    constructor
    · rintro ⟨p,hp,cp⟩
      exact ⟨(ce _).mpr ⟨_,loRuns.2 p cp,(emitted hp).1⟩,
        (ce _).mpr ⟨_,hiRuns.2 p cp,(emitted hp).2⟩⟩
    · rintro ⟨a,b⟩
      obtain ⟨p,cp,hp⟩ := (ce _).mp a
      obtain ⟨q,cq,hq⟩ := (ce _).mp b
      obtain ⟨r,_,cr,hr⟩ := he x p q hp hq
      exact ⟨r,hr,cr cp cq⟩
  · exact ⟨⟨_,hl p,fun i => by rw [← (emitted hp).1]; rfl⟩,
      ⟨_,hu p,fun i => by rw [← (emitted hp).2]; rfl⟩⟩
  · obtain ⟨r,cr,_,hr⟩ := he x p q hp hq
    exact ⟨r,cr,hr⟩

abbrev sample (n t a b : ℕ) := pairT (pairT n t) (pairT a b)

theorem realize (f : ℝ → ℝ → ℝ) (D : ℝ → Prop)
    (P : ℕ → Prop) (hP : PrimrecPred P) (v : ℕ → ℕ) (hv : Primrec v)
    (complete : ∀ x y p q, Valid center p x → Valid center q y → D y →
      ∀ n, ∃ t, P (sample n t (p t) (q t)))
    (sound : ∀ x y p q, Valid center p x → Valid center q y → D y →
      ∀ n t, P (sample n t (p t) (q t)) →
      |center (v (sample n t (p t) (q t))) - f x y| < error n) : Effective f D := by
  classical
  have ar := accessRuns sndT_pr sndT_pr
  obtain ⟨e,he⟩ := seekResult ((fixed (testPR hP)).comp ar) ((fixed hv).comp ar)
  have H (x y p q) (a : Valid center p x) (b : Valid center q y) (d : D y) :
      ∃ r, Oracle.computes e (inputs p q) r ∧ (Computable (pack p q) → Computable r) ∧
      Valid center r (f x y) := by
    apply he (pack p q) (fun n k => dist (center k) (f x y) < error n)
    · simpa [sample] using complete x y p q a b d
    · simpa [sample,Real.dist_eq] using sound x y p q a b d
  constructor
  · refine ⟨e,fun x y p q a b d => ?_⟩
    obtain ⟨r,c,_,h⟩ := H x y p q a b d
    exact ⟨r,c,h⟩
  · rintro x y ⟨p,hp,cp⟩ ⟨q,hq,cq⟩ d
    obtain ⟨r,_,c,h⟩ := H x y p q hp hq d
    exact ⟨r,h,c (packComp cp cq)⟩

theorem easy (f : ℝ → ℝ → ℝ) (g : ℚ → ℚ → ℚ)
    (hg : Q (fun z => g (rat (A z)) (rat (B z))))
    (cast : ∀ a b : ℚ, (g a b : ℝ) = f a b)
    (bound : ∀ a b x y d : ℝ, |a-x| < d → |b-y| < d → |f a b - f x y| < d+d) :
    Effective f := by
  apply realize f _ (fun z => eps (Tm z) + eps (Tm z) < eps (N z))
    (qlt ((qeps pt).add (qeps pt)) (qeps pn)) _ hg.encode
  · intro x y p q hp hq _ n
    obtain ⟨t,ht⟩ := ((small.add small).eventually (gt_mem_nhds
      (show 0 + 0 < error n by simpa using pos n))).exists
    refine ⟨t,?_⟩
    simp only [Tm,N,sample,Machine.left,Machine.right]
    exact (Rat.cast_lt (K := ℝ)).mp (by simpa using ht)
  · intro x y p q hp hq _ n t h
    simp only [Tm,N,A,B,sample,Machine.left,Machine.right,center,rat_code,cast] at *
    apply (bound _ _ _ _ _ (approx hp t) (approx hq t)).trans
    simpa using (Rat.cast_lt (K := ℝ)).mpr h

theorem absoluteRuns : Runs (fun p n => code |rat (p n)|) :=
  (fixed (Q.read Primrec.id).absolute.encode).comp readName

theorem absoluteValid {p x} (hp : Valid center p x) :
    Valid center (fun n => code |rat (p n)|) |x| := by
  intro n
  simpa [Real.dist_eq,center,rat_code] using
    (abs_abs_sub_abs_le_abs_sub (center (p n)) x).trans_lt (approx hp n)

def mulTest (z : ℕ) := eps (Tm z) * (|rat (A z)| + |rat (B z)| + eps (Tm z)) < eps (N z)

theorem mulBound {a b x y d : ℝ} (ha : |a-x| < d) (hb : |b-y| < d) :
    |a*b-x*y| ≤ d * (|a|+|b|+d) := by
  have hd := (abs_nonneg _).trans ha.le
  have hx : |x| ≤ |a|+d := by
    have := abs_sub_le x a 0
    rw [sub_zero,sub_zero,abs_sub_comm x a] at this
    linarith
  calc
    _ = |(a-x)*b + x*(b-y)| := by ring_nf
    _ ≤ |(a-x)*b| + |x*(b-y)| := abs_add_le ..
    _ ≤ d*|b| + (|a|+d)*d := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _))
        (mul_le_mul hx hb.le (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem product : Effective (· * ·) := by
  have a := Q.read pa
  have b := Q.read pb
  have d := qeps pt
  apply realize _ _ mulTest (qlt (d.mul ((a.absolute.add b.absolute).add d)) (qeps pn)) _
    (a.mul b).encode
  · intro x y p q hp hq _ n
    have c := small.mul (((conv hp).abs.add (conv hq).abs).add small)
    obtain ⟨t,ht⟩ := (c.eventually (gt_mem_nhds
      (show 0 * (|x|+|y|+0) < error n by simpa using pos n))).exists
    refine ⟨t,?_⟩
    simp only [mulTest,Tm,N,A,B,sample,Machine.left,Machine.right]
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa [center] using ht
  · intro x y p q hp hq _ n t h
    simp only [mulTest,Tm,N,A,B,sample,Machine.left,Machine.right,center,rat_code,Rat.cast_mul] at h ⊢
    apply (mulBound (approx hp t) (approx hq t)).trans_lt
    simpa [center] using (Rat.cast_lt (K := ℝ)).mpr h

/-- The right factor bounds the divisor magnitude from below. A successful test makes it positive. -/
def divTest (z : ℕ) := eps (Tm z) * (1 + |rat (A z) / rat (B z)|) <
  eps (N z) * (|rat (B z)| - eps (Tm z))

theorem divBound {a b x y d r : ℝ} (ha : |a-x| < d) (hb : |b-y| < d)
    (hy : y ≠ 0) (hr : 0 < r)
    (test : d * (1 + |a / b|) < r * (|b| - d)) : |a/b - x/y| < r := by
  have hd := (abs_nonneg _).trans_lt ha
  have hpos : 0 < |b| - d := pos_of_mul_pos_right (lt_trans (by positivity) test) hr.le
  have bn : b ≠ 0 := abs_pos.mp (by linarith)
  have low : |b| - d ≤ |y| := by
    have h := abs_sub_le b y 0
    rw [sub_zero,sub_zero] at h
    linarith
  apply lt_of_mul_lt_mul_right _ (abs_nonneg y)
  calc
    _ = |(a-x) + (a/b)*(y-b)| := by
      rw [← abs_mul]
      congr 1
      field_simp
      <;> ring
    _ ≤ |a-x| + |(a/b)*(y-b)| := abs_add_le ..
    _ ≤ d * (1 + |a/b|) := by
      rw [abs_mul,abs_sub_comm y b,mul_add,mul_one,mul_comm d]
      exact add_le_add ha.le (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _))
    _ < _ := test.trans_le (mul_le_mul_of_nonneg_left low hr.le)

theorem quotient : Effective (· / ·) (fun y => y ≠ 0) := by
  have a := Q.read pa
  have b := Q.read pb
  have d := qeps pt
  have v : Q (fun z => rat (A z) / rat (B z)) := by
    simp only [div_eq_mul_inv]
    exact a.mul b.inv
  apply realize _ _ divTest (qlt (d.mul ((Q.const 1).add v.absolute))
    ((qeps pn).mul (b.absolute.sub d))) _ v.encode
  · intro x y p q hp hq hy n
    have c := small.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add
      ((conv hp).div (conv hq) hy).abs)
    have e := (tendsto_const_nhds (x := error n)).mul ((conv hq).abs.sub small)
    obtain ⟨t,ht⟩ := (c.eventually_lt e (by
      simpa using mul_pos (pos n) (abs_pos.mpr hy))).exists
    refine ⟨t,?_⟩
    simp only [divTest,Tm,N,A,B,sample,Machine.left,Machine.right]
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa [center] using ht
  · intro x y p q hp hq hy n t h
    simp only [divTest,Tm,N,A,B,sample,Machine.left,Machine.right,center,rat_code,Rat.cast_div] at h ⊢
    apply divBound (approx hp t) (approx hq t) hy (pos n)
    simpa [center] using (Rat.cast_lt (K := ℝ)).mpr h

theorem arithmeticTheorem : arithmeticSpec := by
  have a := Q.read pa
  have b := Q.read pb
  obtain ⟨e,he⟩ := absoluteRuns.index
  refine ⟨easy _ (· + ·) (a.add b) (by intros; push_cast; rfl) ?_,
    easy _ (· - ·) (a.sub b) (by intros; push_cast; rfl) ?_,product,quotient,
    easy _ max (a.maximum b) (by intros; simp) ?_,
    easy _ min (a.minimum b) (by intros; simp) ?_,
    ⟨e,fun _ p h => ⟨_,he p,absoluteValid h⟩⟩,?_⟩
  · intro a b x y d h k
    rw [abs_lt] at *
    constructor <;> linarith
  · intro a b x y d h k
    rw [abs_lt] at *
    constructor <;> linarith
  · intro a b x y d h k
    exact (abs_max_sub_max_le_max ..).trans_lt ((max_lt h k).trans
      (lt_add_of_pos_right _ ((abs_nonneg _).trans_lt h)))
  · intro a b x y d h k
    exact (abs_min_sub_min_le_max ..).trans_lt ((max_lt h k).trans
      (lt_add_of_pos_right _ ((abs_nonneg _).trans_lt h)))
  · rintro x ⟨p,h,c⟩
    exact ⟨_,absoluteValid h,absoluteRuns.2 p c⟩

end
end PC2D1.FND05.RealOperations
