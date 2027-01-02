import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.IntervalToZero
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import Mathlib.Tactic.Linarith

namespace PC2D1.FND05.IntervalToZero
open MetricNames RationalCodes Weihrauch FND04.PairData FND04.Pair
open OracleBlocks (Generated Family)
open RealOperations (eps eps_cast pos)
noncomputable section
set_option maxHeartbeats 800000

private def mid (r : Bool) (k : ℕ) :=
  if r then 1 - unitRat k.unpair.1 else unitRat k.unpair.1
private def lo (r : Bool) (k : ℕ) := mid r k - radius k.unpair.2
private def hi (r : Bool) (k : ℕ) := mid r k + radius k.unpair.2

private def advance (r : Bool) (v : ℚ) (i : ℕ) :=
  if i = 0 then v else if v ≤ lo r i.pred then v else max v (hi r i.pred)

-- Revisit each emitted ball cofinally. The interval strictly below the
-- current edge is covered by finitely many balls. Reflect for the right end.
private def edge (r : Bool) (p : Name) : ℕ → ℚ
  | 0 => 0
  | n+1 => advance r (edge r p n) (p n.unpair.1)

private theorem mono (r p) : Monotone (edge r p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [edge,advance]
  split_ifs <;> first | exact le_rfl | exact le_max_left ..

-- A ball containing the supremum would eventually extend the edge past it.
private theorem bounds {r : Bool} {p : Name} {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (outside : ∀ t k, p t = k+1 → ¬ ((lo r k : ℝ) < a ∧ a < hi r k))
    (cover : ∀ x : ℝ, 0 ≤ x → x < a →
      ∃ t k, p t = k+1 ∧ (lo r k : ℝ) < x ∧ x < hi r k) :
    (∀ n, (edge r p n : ℝ) ∈ Set.Icc (0:ℝ) a) ∧
    ∀ y : ℝ, (∀ n, (edge r p n : ℝ) ≤ y) → a ≤ y := by
  have low (n) : (0:ℝ) ≤ edge r p n := by
    exact_mod_cast (show (0:ℚ) ≤ edge r p n from mono r p (Nat.zero_le n))
  have up (n) : (edge r p n : ℝ) ≤ a := by
    induction n with
    | zero => simpa [edge] using ha.1
    | succ n ih =>
      rw [edge,advance]
      split
      · exact ih
      split
      · exact ih
      next h e =>
        rw [Rat.cast_max]
        refine max_le ih (le_of_not_gt fun htop => ?_)
        exact outside _ _ (Nat.succ_pred_eq_of_ne_zero h).symm
          ⟨lt_of_lt_of_le (by exact_mod_cast lt_of_not_ge e) ih,htop⟩
  refine ⟨fun n => ⟨low n,up n⟩,fun y hy => ?_⟩
  let f := fun n => (edge r p n : ℝ)
  have hb : BddAbove (Set.range f) := ⟨y,Set.forall_mem_range.mpr hy⟩
  suffices a ≤ ⨆ n, f n from this.trans (ciSup_le hy)
  by_contra! h
  obtain ⟨t,k,ht,hl,hu⟩ := cover _ ((low 0).trans (le_ciSup hb 0)) h
  obtain ⟨j,hj⟩ := exists_lt_of_lt_ciSup hl
  let n := Nat.pair t j
  have he : lo r k < edge r p n := lt_of_lt_of_le
    (by exact_mod_cast (show (lo r k : ℝ) < edge r p j from hj)) (mono r p (Nat.right_le_pair t j))
  have hh : hi r k ≤ edge r p (n+1) := by
    rw [edge,advance,show n.unpair.1 = t by simp [n],ht]
    simp [he.not_ge]
  exact hu.not_ge ((show (hi r k : ℝ) ≤ f (n+1) by unfold f; exact_mod_cast hh).trans (le_ciSup hb _))

private def c (p : Name) (n : ℕ) := (1 + edge false p n) * (1/3)
private def d (p : Name) (n : ℕ) := (2 - edge true p n) * (1/3)

private theorem ball (r : Bool) (x : UnitSeg) (k : ℕ) :
    x ∈ basic unitCenter k ↔
      (lo r k : ℝ) < (if r then 1-x.val else x.val) ∧
      (if r then 1-x.val else x.val) < (hi r k : ℝ) := by
  change |x.val - (unitRat k.unpair.1 : ℝ)| < (radius k.unpair.2 : ℝ) ↔ _
  cases r <;> simp [lo,hi,mid,abs_lt] <;> constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

private theorem enclose {a b : UnitSeg} {p : Name} (hab : a ≤ b)
    (hp : NegativeName unitCenter p (Set.Icc a b)) :
    (∀ n, c p n ∈ Set.Icc (1/3 : ℚ) (2/3) ∧ d p n ∈ Set.Icc (1/3 : ℚ) (2/3)) ∧
    (∀ x : ℝ, (∀ n, x ∈ Set.Icc (c p n : ℝ) (d p n)) ↔
        x ∈ Set.Icc ((1+a.val)/3) ((1+b.val)/3)) := by
  have out (r) (x : UnitSeg) (hx : x ∈ Set.Icc a b) (t k) (ht : p t = k+1) :=
    fun h => (hp x).mpr ⟨t,k,ht,(ball r x k).mpr h⟩ hx
  obtain ⟨l,u⟩ := bounds (r := false) (p := p) a.property
    (out false a ⟨le_rfl,hab⟩) (by
      intro x hx h
      let z : UnitSeg := ⟨x,hx,h.le.trans a.property.2⟩
      obtain ⟨t,k,e,hk⟩ := (hp z).mp (fun hz => h.not_ge hz.1)
      exact ⟨t,k,e,(ball false z k).mp hk⟩)
  obtain ⟨m,v⟩ := bounds (r := true) (p := p) (a := 1-b.val)
    ⟨sub_nonneg.mpr b.property.2,sub_le_self _ b.property.1⟩ (out true b ⟨hab,le_rfl⟩) (by
      intro x hx h
      let z : UnitSeg := ⟨1-x,by constructor <;> linarith [b.property.1]⟩
      obtain ⟨t,k,e,hk⟩ := (hp z).mp (fun hz => (show b.val < 1-x by linarith).not_ge hz.2)
      refine ⟨t,k,e,?_⟩
      simpa [z] using (ball true z k).mp hk)
  constructor
  · intro n
    have L : edge false p n ∈ Set.Icc (0:ℚ) 1 := by
      exact ⟨by exact_mod_cast (l n).1, by exact_mod_cast ((l n).2.trans a.property.2)⟩
    have R : edge true p n ∈ Set.Icc (0:ℚ) 1 := by
      exact ⟨by exact_mod_cast (m n).1, by exact_mod_cast ((m n).2.trans (sub_le_self _ b.property.1))⟩
    simp only [c,d,Set.mem_Icc]
    exact ⟨⟨by linarith [L.1],by linarith [L.2]⟩,⟨by linarith [R.2],by linarith [R.1]⟩⟩
  intro x
  simp only [Set.mem_Icc,c,d]
  push_cast
  constructor
  · intro h
    have h₁ := u (3*x-1) (fun n => by linarith [(h n).1])
    have h₂ := v (2-3*x) (fun n => by linarith [(h n).2])
    constructor <;> linarith
  · rintro ⟨h,g⟩ n
    constructor <;> linarith [(l n).2,(m n).2]

private def g (p : Name) (x : UnitSeg) := ∑' n, term (c p) (d p) x n

private theorem series {a b : UnitSeg} {p : Name} (hab : a ≤ b)
    (hp : NegativeName unitCenter p (Set.Icc a b)) (x : UnitSeg) :
    HasSum (term (c p) (d p) x) (g p x) ∧
    (∀ N, |g p x - ∑ s ∈ Finset.range N, term (c p) (d p) x s| ≤ error N) ∧
    (x.val < (1+a.val)/3 → g p x < 0) ∧
    ((1+b.val)/3 < x.val → 0 < g p x) ∧
    (g p x = 0 ↔ x.val ∈ Set.Icc ((1+a.val)/3) ((1+b.val)/3)) := by
  obtain ⟨hr,hi'⟩ := enclose hab hp
  have ab : a.val ≤ b.val := hab
  have ha := (hi' ((1+a.val)/3)).mpr ⟨le_rfl,by linarith⟩
  have hb := (hi' ((1+b.val)/3)).mpr ⟨by linarith,le_rfl⟩
  let f := term (c p) (d p) x
  have bound (n) : ‖f n‖ ≤ (1:ℝ)/2/2^n := by
    have h₁ : (0:ℝ) ≤ d p n := by exact_mod_cast (show 0 ≤ d p n by linarith [(hr n).2.1])
    have h₂ : (c p n : ℝ) ≤ 1 := by exact_mod_cast (show c p n ≤ 1 by linarith [(hr n).1.2])
    have h : |max 0 (x.val - (d p n : ℝ)) - max 0 ((c p n : ℝ) - x.val)| ≤ 1 := by
      have l := max_le (show (0:ℝ) ≤ 1 by norm_num) (show x.val - (d p n : ℝ) ≤ 1 by linarith [x.property.2])
      have r := max_le (show (0:ℝ) ≤ 1 by norm_num) (show (c p n : ℝ) - x.val ≤ 1 by linarith [x.property.1])
      exact abs_le.mpr ⟨by linarith [le_max_left 0 (x.val - (d p n : ℝ))],
        by linarith [le_max_left 0 ((c p n : ℝ) - x.val)]⟩
    rw [Real.norm_eq_abs]
    unfold f term
    rw [abs_mul,abs_of_pos (pos _)]
    apply (mul_le_mul_of_nonneg_left h (pos (n+1)).le).trans
    simp [error,pow_succ,div_eq_mul_inv,mul_comm]
  have hs : Summable f := Summable.of_norm_bounded (summable_geometric_two' 1) bound
  have neg (h : x.val < (1+a.val)/3) : g p x < 0 := by
    have small (n) : x.val ≤ d p n := h.le.trans (ha n).2
    have hn (n) : 0 ≤ -f n := by
      simp only [f,term,max_eq_left (sub_nonpos.mpr (small n)),zero_sub,mul_neg,neg_neg]
      exact mul_nonneg (pos _).le (le_max_left ..)
    have he : ∃ n, x.val < c p n := by
      by_contra! e
      exact h.not_ge ((hi' _).mp (fun n => ⟨e n,small n⟩)).1
    obtain ⟨n,hn'⟩ := he
    have ht := hs.neg.le_tsum n (fun j _ => hn j)
    rw [tsum_neg] at ht
    have ht' : 0 < -f n := by
      simp only [f,term,max_eq_left (sub_nonpos.mpr (small n)),zero_sub,mul_neg,neg_neg]
      exact mul_pos (pos _) (lt_max_of_lt_right (sub_pos.mpr hn'))
    exact neg_pos.mp (ht'.trans_le ht)
  have positive (h : (1+b.val)/3 < x.val) : 0 < g p x := by
    have big (n) : (c p n : ℝ) ≤ x.val := (hb n).1.trans h.le
    have hn (n) : 0 ≤ f n := by
      simp only [f,term,max_eq_left (sub_nonpos.mpr (big n)),sub_zero]
      exact mul_nonneg (pos _).le (le_max_left ..)
    have he : ∃ n, (d p n : ℝ) < x.val := by
      by_contra! e
      exact h.not_ge ((hi' _).mp (fun n => ⟨big n,e n⟩)).2
    obtain ⟨n,hn'⟩ := he
    apply lt_of_lt_of_le _ (hs.le_tsum n (fun j _ => hn j))
    simp only [f,term,max_eq_left (sub_nonpos.mpr (big n)),sub_zero]
    exact mul_pos (pos _) (lt_max_of_lt_right (sub_pos.mpr hn'))
  refine ⟨hs.hasSum,?_,neg,positive,?_⟩
  · intro N
    have step (n : ℕ) : dist (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range (n+1), f i) ≤
        (1:ℝ)/2/2^n := by simpa [Finset.sum_range_succ,Real.dist_eq,Real.norm_eq_abs] using bound n
    simpa [Real.dist_eq,abs_sub_comm,error,one_div,g,f] using
      dist_le_of_le_geometric_two_of_tendsto step hs.hasSum.tendsto_sum_nat N
  · constructor
    · intro e
      exact ⟨le_of_not_gt fun h => (neg h).ne e,le_of_not_gt fun h => (positive h).ne' e⟩
    intro h
    unfold g
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    apply tsum_congr
    intro n
    have hh := (hi' _).mpr h n
    simp [term,max_eq_left (sub_nonpos.mpr hh.1),max_eq_left (sub_nonpos.mpr hh.2)]

-- A single generated oracle block computes the whole indexed family.
private def Run {I : Type} (A : I → Set ℕ) (u : I → Name) :=
  ∃ f : Family, Generated f ∧ ∀ i n, f (A i) n = Part.some (u i n)

namespace Run
variable {I : Type} {A : I → Set ℕ} {u v : I → Name}

private theorem index (h : Run A u) : ∃ e, ∀ i, Oracle.computes e (A i) (u i) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨e,h⟩ := hf.uniform
  exact ⟨e,fun i n => Part.eq_some_iff.mp ((h _ _).trans (he i n))⟩

private theorem fixed {f : Name} (hf : Primrec f) : Run A (fun _ => f) :=
  ⟨_,.pr _ hf,fun _ _ => rfl⟩

private theorem comp (h : Run A u) (k : Run A v) : Run A (fun i n => u i (v i n)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨_,hg.bind hf,by simp [he,hg']⟩

private theorem pair (h : Run A u) (k : Run A v) : Run A (fun i n => pairT (u i n) (v i n)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨_,hf.pair hg,by simp [he,hg']⟩

private theorem recu (a : ℕ) (w : I → ℕ → ℕ → ℕ) (s : Run A u)
    (h0 : ∀ i x, w i x 0 = a)
    (hs : ∀ i x j, w i x (j+1) = u i (pairT x (pairT j (w i x j)))) :
    Run A (fun i n => w i n n) := by
  obtain ⟨f,hf,he⟩ := s
  let b : Family := fun _ _ => Part.some a
  have h (i x j) : OracleBlocks.iteration b f (A i) x j = Part.some (w i x j) := by
    induction j with
    | zero => rw [h0]; rfl
    | succ j ih => rw [OracleBlocks.iteration,ih,Part.bind_some,he,← hs]
  exact ⟨_,(Generated.pr _ (pairT_pr.comp Primrec.id Primrec.id)).bind
    (OracleBlocks.generatedIteration b f (.pr _ (.const a)) hf),by simp [h]⟩

private theorem read (p : I → Name) : Run (fun i => OracleBlocks.graph (p i)) p := by
  obtain ⟨e,h⟩ := OracleBlocks.sequences.2.1
  exact ⟨_,OracleBlocks.Uniform.generated (f := Oracle.phi e) ⟨e,fun _ _ => rfl⟩,
    fun i n => Part.eq_some_iff.mpr (h _ _)⟩
end Run

private theorem encoded {f : ℕ → ℚ} (h : Primrec (fun x => code (f x))) : Q f := by
  simpa only [rat_code] using Q.read h

private theorem advancePR (r : Bool) :
    Primrec (fun z => code (advance r (rat (fstT z)) (sndT z))) := by
  have k := Primrec.unpair.comp (Primrec.pred.comp sndT_pr)
  have u := (Q.read (Primrec.fst.comp k)).clipped
  have m : Q (fun z => mid r (sndT z).pred) := by
    cases r
    · exact u
    · exact (Q.const 1).sub u
  have rad : Q (fun z => radius (sndT z).pred.unpair.2) :=
    encoded (radiusTheorem.2.2.comp (Primrec.snd.comp k))
  have v := Q.read fstT_pr
  exact (Q.branch (Primrec.eq.comp sndT_pr (.const 0)) v
    (Q.branch (v.le (m.sub rad)) v (v.maximum (m.add rad)))).encode

variable {I : Type} {A : I → Set ℕ} {p q : I → Name}

private theorem runEdge (hp : Run A p) (r : Bool) :
    Run A (fun i n => code (edge r (p i) n)) := by
  have read := hp.comp (Run.fixed (Primrec.fst.comp (Primrec.unpair.comp (fstT_pr.comp sndT_pr))))
  have step := (Run.fixed (advancePR r)).comp
    ((Run.fixed (sndT_pr.comp sndT_pr)).pair read)
  apply Run.recu (code 0) (fun i _ j => code (edge r (p i) j)) step
  · intros; rfl
  · intro i x j
    simp only [edge]
    simp [rat_code]

private theorem runC (hp : Run A p) : Run A (fun i n => code (c (p i) n)) := by
  have h := (Run.fixed (((Q.const 1).add (Q.read (Primrec.id (α := ℕ)))).mul
    (Q.const (1/3))).encode).comp (runEdge hp false)
  simpa only [id_eq,rat_code,c] using h

private theorem runD (hp : Run A p) : Run A (fun i n => code (d (p i) n)) := by
  have h := (Run.fixed (((Q.const 2).sub (Q.read (Primrec.id (α := ℕ)))).mul
    (Q.const (1/3))).encode).comp (runEdge hp true)
  simpa only [id_eq,rat_code,d] using h

private def sample (p : Name) (x : ℚ) (n : ℕ) :=
  eps (n+1) * (max 0 (x - d p n) - max 0 (c p n - x))

-- Two extra bits pay for twice the point error and the geometric tail.
private def approx (p q : Name) (n : ℕ) :=
  code (∑ j ∈ Finset.range (n+2), sample p (unitRat (q (n+2))) j)

private def update (z : ℕ) :=
  let x := unitRat (fstT (sndT z))
  let j := fstT (sndT (sndT z))
  let v := sndT (sndT (sndT z))
  code (rat (fstT z) + eps (j+1) * (max 0 (x - rat (sndT v)) - max 0 (rat (fstT v) - x)))

private theorem updatePR : Primrec update := by
  have x := (Q.read (fstT_pr.comp sndT_pr)).clipped
  have k := sndT_pr.comp sndT_pr
  have j := fstT_pr.comp k
  have v := sndT_pr.comp k
  have e : Q (fun z => eps (fstT (sndT (sndT z))+1)) :=
    encoded (dyadicTheorem.2.2.1.comp (Primrec.succ.comp j))
  exact ((Q.read fstT_pr).add (e.mul (((Q.const 0).maximum
    (x.sub (Q.read (sndT_pr.comp v)))).sub ((Q.const 0).maximum
      ((Q.read (fstT_pr.comp v)).sub x))))).encode

private theorem runApprox (hp : Run A p) (hq : Run A q) :
    Run A (fun i => approx (p i) (q i)) := by
  have j := Run.fixed (A := A) (fstT_pr.comp sndT_pr)
  have step := (Run.fixed updatePR).comp ((Run.fixed (sndT_pr.comp sndT_pr)).pair
    ((hq.comp (Run.fixed fstT_pr)).pair (j.pair (((runC hp).comp j).pair ((runD hp).comp j)))))
  have h := Run.recu (code 0) (fun i x n =>
    code (∑ j ∈ Finset.range n, sample (p i) (unitRat (q i x)) j)) step
    (by simp) (by intros; simp [update,rat_code,Finset.sum_range_succ,sample])
  exact h.comp (Run.fixed (Primrec.nat_add.comp .id (.const 2)))

private def joined (z : Name × Name) :=
  Oracle.join (OracleBlocks.graph z.1) (MetricNames.graph z.2)

private theorem graphEq (q : Name) : MetricNames.graph q = OracleBlocks.graph q := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    simp [OracleBlocks.graph]
  · intro h
    change q (fstT z) = sndT z at h
    exact ⟨fstT z, by dsimp; rw [h]; exact (reconstruction z).1⟩

private theorem access {p : Name × Name → Name} {f : Name} (hf : Primrec f)
    (he : ∀ z n, f n ∈ joined z ↔ n ∈ OracleBlocks.graph (p z)) :
    Run joined p := by
  obtain ⟨d,hd⟩ := ((Generated.pr _ hf).bind .ask).uniform
  have h (z) : Oracle.computes d (joined z) (Oracle.characteristic (OracleBlocks.graph (p z))) := by
    intro n
    by_cases hn : n ∈ OracleBlocks.graph (p z)
    · simp [hd,Oracle.characteristic,Oracle.bit,hn,(he z n).mpr hn]
    · simp [hd,Oracle.characteristic,Oracle.bit,hn,mt (he z n).mp hn]
  obtain ⟨s,_,hs⟩ := OracleBlocks.substitution
  obtain ⟨e,hr⟩ := OracleBlocks.sequences.2.1
  refine ⟨Oracle.phi (s d e),OracleBlocks.Uniform.generated ⟨_,fun _ _ => rfl⟩,fun z n => ?_⟩
  rw [hs _ _ _ _ (h z)]
  exact Part.eq_some_iff.mpr (hr _ _)

private theorem evaluator : Run joined (fun z => approx z.1 z.2) := by
  apply runApprox (p := Prod.fst) (q := Prod.snd)
  · apply access (Primrec.nat_mul.comp (.const 2) .id)
    intro z n
    simp only [id_eq,joined,Oracle.join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨m,h,e⟩|⟨m,h,e⟩)
      · rwa [show n = m by omega]
      · omega
    · exact fun h => .inl ⟨_,h,rfl⟩
  · apply access (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))
    intro z n
    simp only [id_eq,joined,graphEq,Oracle.join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨m,h,e⟩|⟨m,h,e⟩)
      · omega
      · rwa [show n = m by omega]
    · exact fun h => .inr ⟨_,h,rfl⟩

private theorem precise (n : ℕ) : 3 * error (n+2) < error n := by
  unfold error
  rw [pow_add,mul_inv_rev]
  linarith [pos n,show (0:ℝ) < (2^n : ℝ)⁻¹ by positivity]

private theorem accurate {a b : UnitSeg} {p q : Name} (hab : a ≤ b)
    (hp : NegativeName unitCenter p (Set.Icc a b)) (x : UnitSeg) (hq : Valid unitCenter q x) :
    Valid center (approx p q) (g p x) := by
  intro n
  let N := n+2
  let y := unitRat (q N)
  have hy : |(y:ℝ) - x.val| < error N := hq N
  have point (j) :
      |(sample p y j : ℝ) - term (c p) (d p) x j| ≤ error (j+1) * (2*error N) := by
    simp only [sample,term,Rat.cast_mul,eps_cast,Rat.cast_sub,Rat.cast_max,Rat.cast_zero,
      ← mul_sub,abs_mul,abs_of_pos (pos _)]
    apply mul_le_mul_of_nonneg_left _ (pos _).le
    have h₁ := abs_max_sub_max_le_max (0:ℝ) (y - (d p j : ℝ)) 0 (x.val - d p j)
    have h₂ := abs_max_sub_max_le_max (0:ℝ) ((c p j : ℝ) - y) 0 ((c p j : ℝ) - x.val)
    simp only [sub_self,abs_zero,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,
      max_eq_right (abs_nonneg (_ : ℝ))] at h₁ h₂
    rw [abs_sub_comm x.val] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have weight : (∑ j ∈ Finset.range N, error (j+1)) ≤ 1 := by
    have h := (summable_geometric_two' 1).sum_le_tsum (Finset.range N)
      (fun j _ => by positivity)
    rw [tsum_geometric_two'] at h
    simpa only [error,pow_succ,mul_inv_rev,div_eq_mul_inv,one_mul] using h
  have partialBound : |(∑ j ∈ Finset.range N, (sample p y j : ℝ)) -
      ∑ j ∈ Finset.range N, term (c p) (d p) x j| ≤ 2*error N := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum fun j _ => point j).trans
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by linarith [pos N]) weight
  have tail := (series hab hp x).2.1 N
  rw [Real.dist_eq,center,approx,rat_code,Rat.cast_sum]
  change |(∑ j ∈ Finset.range N, (sample p y j : ℝ)) - g p x| < error N.pred.pred
  have h : 3 * error N < error N.pred.pred := precise n
  rw [abs_le] at partialBound tail
  rw [abs_lt]
  constructor <;> linarith

private def decode (q : Name) (n : ℕ) := code (3 * unitRat (q (n+2)) - 1)

private theorem decoder (q : I → Name) : UniformOn q (fun i => decode (q i)) := by
  have h := (Run.fixed (((Q.const 3).mul (Q.read (Primrec.id (α := ℕ))).clipped).sub
    (Q.const 1)).encode).comp ((Run.read q).comp (Run.fixed (Primrec.nat_add.comp .id (.const 2))))
  exact h.index

private theorem decodeValid {x y : UnitSeg} {q : Name} (hq : Valid unitCenter q x)
    (hy : y.val = 3*x.val-1) : Valid unitCenter (decode q) y := by
  intro n
  have h : |(unitRat (q (n+2)) : ℝ) - x.val| < error (n+2) := hq _
  change |(clip (rat (decode q n)) : ℝ) - y.val| < error n
  rw [decode,rat_code,clip]
  push_cast
  have h₁ := y.property.1
  have h₂ := y.property.2
  rw [abs_lt] at h ⊢
  have he := precise n
  constructor
  · rw [lt_sub_iff_add_lt,lt_max_iff]
    right
    rw [lt_min_iff]
    constructor <;> linarith [pos n]
  · rw [sub_lt_iff_lt_add,max_lt_iff]
    refine ⟨by linarith [pos n],?_⟩
    exact lt_of_le_of_lt (min_le_left ..) (by linarith)

private abbrev P := intervalChoice unitCenter

private theorem names :
    ∃ K : Name → Name, UniformOn (fun z : P.dom => z.val) (fun z => K z.val) ∧
      ∀ p ∈ P.dom, FunctionName unitCenter center (K p) (g p) := by
  classical
  obtain ⟨e,he⟩ := evaluator.index
  obtain ⟨t,_,ht⟩ := D02_01.forward CompactExamples.intervalTheorem.1 realTheorem
  have h (z : P.dom) : D02_01.NamesPreimages unitCenter center
      (OracleBlocks.graph z.val) (t e) (g z.val) := by
    apply ht
    obtain ⟨F,hp,a,b,hab,rfl⟩ := z.property
    intro x q hq
    exact ⟨_,he (z.val,q),accurate hab hp x hq⟩
  unfold D02_01.NamesPreimages at h
  choose f hf using h
  let K := fun p : Name => if h : p ∈ P.dom then f ⟨p,h⟩ else fun _ => 0
  refine ⟨K,⟨t e,fun z => ?_⟩,fun p hp => ?_⟩
  · simpa only [K,dite_eq_left z.property] using (hf z).1
  · simpa only [K,dite_eq_left hp] using (hf ⟨p,hp⟩).2

private theorem signs {p : Name} (hp : p ∈ P.dom) {r : Name}
    (hn : FunctionName unitCenter center r (g p)) :
    Continuous (g p) ∧ g p 0 < 0 ∧ 0 < g p 1 := by
  obtain ⟨F,h,a,b,hab,rfl⟩ := hp
  refine ⟨(D02_01.continuous_iff_named CompactExamples.intervalTheorem.1.1
    realTheorem.1 _).mpr ⟨_,hn⟩,(series hab h 0).2.2.1 ?_,(series hab h 1).2.2.2.1 ?_⟩
  · change (0:ℝ) < _
    linarith [a.property.1]
  · change _ < (1:ℝ)
    linarith [b.property.2]

private theorem solve {a b : UnitSeg} {p : Name} (hab : a ≤ b)
    (hp : NegativeName unitCenter p (Set.Icc a b)) (x : UnitSeg) (q : Name)
    (hx : g p x = 0) (hq : Valid unitCenter q x) :
    ∃ y ∈ Set.Icc a b, y.val = 3*x.val-1 ∧ Valid unitCenter (decode q) y := by
  obtain ⟨l,r⟩ := (series hab hp x).2.2.2.2.mp hx
  have hl : a.val ≤ 3*x.val-1 := by linarith
  have hr : 3*x.val-1 ≤ b.val := by linarith
  exact ⟨⟨_,a.property.1.trans hl,hr.trans b.property.2⟩,⟨hl,hr⟩,rfl,decodeValid hq rfl⟩

theorem main : construction := by
  obtain ⟨K,hK,hn⟩ := names
  refine ⟨K,fun _ q => decode q,c,d,⟨hK,?_,?_,?_⟩,
    (runC (Run.read (id : Name → Name))).index,
    (runD (Run.read (id : Name → Name))).index,?_⟩
  · let D := replies P zeros K
    let l := fun z : D => z.val.1
    let r := fun z : D => z.val.2
    exact (UniformOn.projections l r).2.comp (decoder r)
  · intro p hp
    exact ⟨g p,hn p hp,signs hp (hn p hp)⟩
  · intro p hp q hq
    obtain ⟨x,hx,hg⟩ := hq (g p) (hn p hp) (signs hp (hn p hp))
    rintro F hF ⟨a,b,hab,rfl⟩
    obtain ⟨y,hy,_,hv⟩ := solve hab hF x q hg hx
    exact ⟨y,hv,hy⟩
  · intro p a b hab hp
    have h : p ∈ P.dom := ⟨_,hp,a,b,hab,rfl⟩
    obtain ⟨hc,h₀,h₁⟩ := signs h (hn p h)
    obtain ⟨hr,he⟩ := enclose hab hp
    refine ⟨?_,?_,hr,he,g p,hn p h,hc,h₀,h₁,fun x => ?_,solve hab hp⟩
    · intro i j hij
      unfold c
      exact mul_le_mul_of_nonneg_right (add_le_add_right (mono false p hij) _) (by norm_num)
    · intro i j hij
      unfold d
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mono true p hij) _) (by norm_num)
    · have hs := series hab hp x
      exact ⟨hs.1,hs.2.1,hs.2.2.2.2⟩
end
end PC2D1.FND05.IntervalToZero
