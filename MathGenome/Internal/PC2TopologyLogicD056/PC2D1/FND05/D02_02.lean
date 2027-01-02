import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DenseDecEq
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations

namespace PC2D1.FND05.D02_02
open MetricNames RationalCodes Oracle Encodable DenseDecEq
open private Rel R R.pair R.map R.comp R.run pureR searchR recR ofOracle ordinary from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DenseDecEq
open private positive small from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u
open FND04 PairData Pair
open RealOperations (eps eps_cast)
variable {A : Set ℕ}
private abbrev NN := ℕ × ℕ

private theorem runRel {f : ℕ → ℕ} (h : Rel A f) : functionReducible f A := by
  obtain ⟨e,he⟩ := R.run h
  exact ⟨e,he ()⟩

private def Names (A : Set ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ p : NN → ℕ, Rel A p ∧ ∀ i, Valid center (fun n => p (i,n)) (x i)

private theorem applyOp {f : ℝ → ℝ → ℝ} {D : ℝ → Prop} {x y : ℕ → ℝ}
    (hf : RealOperations.Effective f D) (hx : Names A x) (hy : Names A y)
    (hd : ∀ i, D (y i)) : Names A (fun i => f (x i) (y i)) := by
  obtain ⟨p,hp,hv⟩ := hx
  obtain ⟨q,hq,hw⟩ := hy
  obtain ⟨e,he⟩ := hf.1
  choose r hr hv' using fun i => he _ _ _ _ (hv i) (hw i) (hd i)
  let t i n := pairT (p (i,n)) (q (i,n))
  have ht : Rel A (fun z => t (fstT z) (sndT z)) :=
    R.comp (R.map (R.pair hp hq) (pairT_pr.to_comp.comp .fst .snd))
      (pureR (fstT_pr.to_comp.pair sndT_pr.to_comp))
  obtain ⟨d,h⟩ := runRel ht
  obtain ⟨k,hk,_,hs⟩ := OraclePrograms.specialization
  obtain ⟨tr,htr,ht'⟩ := OracleBlocks.sequences.2.2.2
  obtain ⟨s,hs',hsub⟩ := OraclePrograms.substitution
  have eq (i) : phi (s (tr (k d i)) e) A = phi e (graph (t i)) := by
    apply hsub
    have hg : graph (t i) = OracleBlocks.graph (t i) := by
      ext z
      constructor
      · rintro ⟨n,rfl⟩
        simp [OracleBlocks.graph]
      · intro hz
        change t i (fstT z) = sndT z at hz
        exact ⟨fstT z,by dsimp; rw [hz]; exact (reconstruction z).1⟩
    rw [hg]
    apply ht'
    intro n
    rw [hs]
    simpa using h (pairT i n)
  let g (z : NN) := pairT (s (tr (k d z.1)) e) z.2
  have cg : Primrec g := pairT_pr.comp (hs'.comp (htr.comp
    (hk.comp (.const d) .fst)) (.const e)) .snd
  obtain ⟨G,hG,eG⟩ := (show Rel A g from pureR cg.to_comp)
  refine ⟨fun z => r z.1 z.2,⟨_,hG.bind OracleBlocks.generatedInterpreter,?_⟩,hv'⟩
  rintro _ ⟨i,n⟩
  have eg : G A (Nat.pair i n) = Part.some (g (i,n)) := eG () (i,n)
  simp [eg,g,eq]
  exact Part.eq_some_iff.mpr (hr i n)

private def step (p : NN → ℕ) (n l : ℕ) :=
  bif decide (rat (p (n,2*n+3)) < rat l + eps (2*n+1)) then
    code (rat l + eps (2*n+1) + eps (2*n+2)) else l

private def leftEnd (p : NN → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (code 1) (step p) n

private theorem leftRel {p : NN → ℕ} (hp : Rel A p) : Rel A (leftEnd p) := by
  obtain ⟨_,_,add,_,_,_,_,_,lt,_⟩ := arithmeticTheorem
  have dy := dyadicTheorem.2.2.1
  let T := ℕ × NN
  have cn (j : ℕ) : Primrec (fun z : T => 2*z.2.1+j) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .snd)) (.const j)
  have cl : Primrec (fun z : T => z.2.2) := Primrec.snd.comp .snd
  have cm := add.comp cl (dy.comp (cn 1))
  have cr := add.comp cm (dy.comp (cn 2))
  have cp := R.comp hp (pureR ((Primrec.fst.comp Primrec.snd).pair (cn 3)).to_comp)
  have test := R.map (R.pair cp (pureR cm.to_comp)) (lt.decide.to_comp.comp .fst .snd)
  have ch : Rel A (fun z : T => step p z.2.1 z.2.2) := by
    have h := R.map (R.pair test (pureR (cr.pair cl).to_comp))
      (Computable.cond .fst (Computable.fst.comp .snd) (Computable.snd.comp .snd))
    simpa only [step,rat_code,eps] using! h
  have res := R.comp (recR (pureR (.const (code 1))) ch) (pureR ((Computable.const (0 : ℕ)).pair (Computable.id (α := ℕ))))

  exact res

private theorem half (n) : error (n+1) = error n / 2 := by
  unfold error
  rw [pow_succ,mul_inv_rev]
  ring

private theorem avoid {x : ℕ → ℝ} (h : Names A x) :
    ∃ r ∈ Set.Icc (1 : ℝ) 2, PointRelative center A r ∧ ∀ i, r ≠ x i := by
  obtain ⟨p,hp,hv⟩ := h
  let l n := center (leftEnd p n)
  let u n := l n + error (2*n)
  have init : l 0 = 1 := by simp [l,leftEnd,center,rat_code]
  have top : u 0 = 2 := by norm_num [u,init,error]
  have nest (n : ℕ) : l n ≤ l (n+1) ∧ u (n+1) ≤ u n ∧
      (x n < l (n+1) ∨ u (n+1) < x n) := by
    have e := abs_lt.mp (RealOperations.approx (hv n) (2*n+3))
    have w := positive (2*n)
    have w1 := half (2*n)
    have w2 := half (2*n+1)
    have w3 := half (2*n+2)
    have next : l (n+1) = center (step p n (leftEnd p n)) := rfl
    unfold u
    rw [next,show 2*(n+1) = 2*n+2 by omega]
    by_cases a : rat (p (n,2*n+3)) < rat (leftEnd p n) + eps (2*n+1)
    · have b := (Rat.cast_lt (K := ℝ)).mpr a
      rw [Rat.cast_add,eps_cast] at b
      simp only [step,a,decide_true,Bool.cond_true,l,center,rat_code,Rat.cast_add,eps_cast]
      unfold center at e
      exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
    · have b := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt a)
      rw [Rat.cast_add,eps_cast] at b
      simp only [step,a,decide_false,Bool.cond_false,l,center]
      unfold center at e
      exact ⟨le_rfl,by linarith,Or.inr (by linarith)⟩
  have ml := monotone_nat_of_le_succ (f := l) fun i => (nest i).1
  have mu := antitone_nat_of_succ_le (f := u) fun i => (nest i).2.1
  have bound (i) : u i ∈ upperBounds (Set.range l) := by
    rintro _ ⟨j,rfl⟩
    rcases le_total i j with h|h
    · exact le_trans (le_add_of_nonneg_right (positive (2*j)).le) (mu h)
    · exact le_trans (ml h) (le_add_of_nonneg_right (positive (2*i)).le)
  let r := sSup (Set.range l)
  have lo (i) : l i ≤ r := le_csSup ⟨_,bound 0⟩ (Set.mem_range_self i)
  have hi (i) : r ≤ u i := csSup_le (Set.range_nonempty l) (bound i)
  refine ⟨r,⟨init ▸ lo 0,top ▸ hi 0⟩,?_,?_⟩
  · have hc := R.comp (leftRel hp) (pureR (Computable.succ.comp (Computable.id (α := ℕ))))
    refine ⟨_,?_,runRel hc⟩
    intro n
    change dist (l (n+1)) r < error n
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (lo _))]
    have h := hi (n+1)
    unfold u at h
    have dec := antitone_nat_of_succ_le (f := error) fun i => by rw [half]; linarith [positive i]
    linarith [dec (show n+1 ≤ 2*(n+1) by omega),half n,positive n]
  · intro i
    rcases (nest i).2.2 with h|h
    · exact (h.trans_le (lo _)).ne'
    · exact ((hi _).trans_lt h).ne

private theorem chooseRel {α : Type} [Primcodable α] {t : α → Bool} {f g : α → ℕ}
    (ht : Rel A t) (hf : Rel A f) (hg : Rel A g) :
    Rel A (fun n => bif t n then f n else g n) := by
  have h := R.map (R.pair ht (R.pair hf hg))
      (Computable.cond .fst (Computable.fst.comp .snd) (Computable.snd.comp .snd))
  exact h

private theorem selectTest {x : ℕ → ℝ} {q : ℕ → ℕ} {z : ℕ → Bool}
    (hx : Names A x) (hq : Computable q) (hz : Computable z)
    (he : ∀ i, z i = true → x i = 0) (hne : ∀ i, z i ≠ true → x i ≠ center (q i)) :
    ∃ f g : ℕ → ℕ, Rel A f ∧ Rel A g ∧ ∀ i,
      (f i = 1 ↔ x i < center (q i)) ∧ (g i = 1 ↔ x i ≤ center (q i)) := by
  obtain ⟨p,hp,hv⟩ := hx
  obtain ⟨_,_,add,_,_,_,_,le,lt,_⟩ := arithmeticTheorem
  have dy := dyadicTheorem.2.2.1.to_comp
  let l (v : NN) := decide (rat (p v) + eps v.2 < rat (q v.1))
  let u (v : NN) := decide (rat (q v.1) + eps v.2 < rat (p v))
  have a := pureR (A := fun _ : Unit => A) (hq.comp (Computable.fst (β := ℕ)))
  have b := pureR (A := fun _ : Unit => A) (dy.comp (Computable.snd (α := ℕ)))
  have hl : Rel A l := by
    have h := R.map (R.pair (R.map (R.pair hp b) (add.to_comp.comp .fst .snd)) a)
      (lt.decide.to_comp.comp .fst .snd)
    simp only [rat_code] at h
    exact h
  have hu : Rel A u := by
    have h := R.map (R.pair (R.map (R.pair a b) (add.to_comp.comp .fst .snd)) hp)
      (lt.decide.to_comp.comp .fst .snd)
    simp only [rat_code] at h
    exact h
  let t (v : NN) := cond (z v.1) true (cond (l v) true (u v))
  have ht : Rel A t := by
    have h := R.map (R.pair (pureR (hz.comp .fst)) (R.pair hl hu))
      (Computable.cond .fst (.const true)
        (Computable.cond (Computable.fst.comp .snd) (.const true) (Computable.snd.comp .snd)))
    exact h
  have el (i n) : l (i,n) = true ↔ center (p (i,n)) + error n < center (q i) := by
    simp only [l,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),Rat.cast_add,eps_cast,center]
  have eu (i n) : u (i,n) = true ↔ center (q i) + error n < center (p (i,n)) := by
    simp only [u,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),Rat.cast_add,eps_cast,center]
  have total (_ : Unit) (i) : ∃ n, t (i,n) = true := by
    by_cases h : z i = true
    · exact ⟨0,by simp [t,h]⟩
    rcases (hne i h).lt_or_gt with a|a
    · obtain ⟨n,hn⟩ := small (show 0 < (center (q i) - x i)/2 by linarith)
      have e := (el i n).mpr (by linarith [(abs_lt.mp (RealOperations.approx (hv i) n)).2])
      exact ⟨n,by simp [t,h,e]⟩
    · obtain ⟨n,hn⟩ := small (show 0 < (x i - center (q i))/2 by linarith)
      have e := (eu i n).mpr (by linarith [(abs_lt.mp (RealOperations.approx (hv i) n)).1])
      exact ⟨n,by simp [t,h,e]⟩
  obtain ⟨s,hs,ok⟩ := searchR ht total
  have cs : Rel A (s ()) := hs
  let ans (c : Bool) := cond c 1 (0 : ℕ)
  have ca : Computable ans := Computable.cond .id (.const 1) (.const 0)
  have out := R.map (R.comp hl (R.pair (pureR Computable.id) cs)) ca
  have c1 := (lt.decide.to_comp.comp (.const (code 0)) hq)
  have c2 := (le.decide.to_comp.comp (.const (code 0)) hq)
  simp only [rat_code] at c1 c2
  refine ⟨_,_,chooseRel (pureR hz) (pureR (ca.comp c1)) out,
    chooseRel (pureR hz) (pureR (ca.comp c2)) out,?_⟩
  intro i
  by_cases h : z i = true
  · simp [h,he i h,ans,center]
  let n := s () i
  have hh : t (i,n) = true := ok () i
  have ap := abs_lt.mp (RealOperations.approx (hv i) n)
  by_cases hl' : l (i,n) = true
  · have lt' : x i < center (q i) := by linarith [(el i n).mp hl']
    simp [h,← show n = s () i from rfl,hl',ans,lt',lt'.le]
  · have hu' : u (i,n) = true := by simpa [t,h,hl'] using hh
    have gt : center (q i) < x i := by linarith [(eu i n).mp hu']
    simp [h,← show n = s () i from rfl,hl',ans,not_lt.mpr gt.le,gt.not_ge]

variable {X : Type u} [m : MetricSpace X] {a b : ℕ → X}

private theorem metric [CompleteSpace X] (hb : DenseRange b) (h : Properties a b A)
    {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 2) (hs : Subsingleton X → r = 1) :
    ∃ M, @Scaled X m a b A r M ∧ @DenseRange X M.toUniformSpace.toTopologicalSpace ℕ b := by
  have pos : 0 < r := zero_lt_one.trans_le hr.1
  let d (_ : Unit) : MetricSpace X := {
    dist := fun x y => r * dist x y
    dist_self := by intro x; simp
    dist_comm := by intro x y; rw [dist_comm]
    dist_triangle := by
      intro x y z
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle ..) pos.le
    eq_of_dist_eq_zero := by
      intro x y h
      exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos.ne') }
  have eq : @uniformity X m.toUniformSpace = @uniformity X (d ()).toUniformSpace := by
    apply Metric.uniformity_basis_dist.ext (@Metric.uniformity_basis_dist X (d ()).toPseudoMetricSpace)
    · intro i hi
      refine ⟨i,hi,?_⟩
      rintro ⟨x,y⟩ h
      change r * dist x y < i at h
      exact lt_of_le_of_lt (le_mul_of_one_le_left dist_nonneg hr.1) h
    · intro i hi
      refine ⟨i/2,by positivity,?_⟩
      rintro ⟨x,y⟩ h
      change dist x y < i/2 at h
      change r * dist x y < i
      linarith [mul_le_mul_of_nonneg_right hr.2 (dist_nonneg (x := x) (y := y))]
  let M (_ : Unit) := (d ()).replaceUniformity eq
  refine ⟨M (),⟨hr,hs,fun _ _ => rfl, inferInstanceAs (CompleteSpace X),?_,?_⟩,hb⟩
  · obtain ⟨e,he⟩ := h.2.2.1
    obtain ⟨k,hk⟩ := ((OracleBlocks.Generated.pr _ Primrec.succ).bind
      (OracleBlocks.Uniform.generated (f := phi e) ⟨e,fun _ _ => rfl⟩)).uniform
    refine ⟨k,?_⟩
    intro x p hp
    obtain ⟨q,hq,hv⟩ := he x p hp
    refine ⟨fun n => q (n+1),fun n => ?_,fun n => ?_⟩
    · simp only [hk,Part.bind_some]
      exact hq (n+1)
    · change r * dist (b (q (n+1))) (id x) < error n
      linarith [hv (n+1),half n,mul_le_mul_of_nonneg_right hr.2
        (dist_nonneg (x := b (q (n+1))) (y := id x))]
  · obtain ⟨e,he⟩ := h.2.2.2
    refine ⟨e,fun x p hp => he x p fun n => ?_⟩
    exact lt_of_le_of_lt (le_mul_of_one_le_left dist_nonneg hr.1) (hp n)


private def ix (v : ℕ) := v.unpair.1
private def jx (v : ℕ) := v.unpair.2.unpair.1
private def qx (v : ℕ) := v.unpair.2.unpair.2
private theorem ci : Computable ix := Computable.fst.comp Primrec.unpair.to_comp
private theorem cj : Computable jx := ci.comp (Computable.snd.comp Primrec.unpair.to_comp)
private theorem cq : Computable qx :=
  (Computable.snd.comp Primrec.unpair.to_comp).comp (Computable.snd.comp Primrec.unpair.to_comp)

private def ds (b : ℕ → X) (v : ℕ) := dist (b (ix v)) (b (jx v))

private theorem distances (h : RelativePresentation b A) : Names A (ds b) := by
  obtain ⟨_,d,hd,he⟩ := h
  have hc := R.comp (ofOracle hd) (pureR (Computable.encode.comp
    ((ci.comp .fst).pair ((cj.comp .fst).pair (Computable.succ.comp .snd)))))
  refine ⟨_,hc,?_⟩
  intro i n
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (he (ix i) (jx i) (n+1)) (by rw [half]; linarith [positive n])

private theorem scalar {z : ℕ → Bool} (hz : Computable z)
    (he : ∀ i, z i = true ↔ b (ix i) = b (jx i)) (hd : Names A (ds b)) :
    ∃ r ∈ Set.Icc (1 : ℝ) 2, (Subsingleton X → r = 1) ∧ PointRelative center A r ∧
      ∀ i, z i ≠ true → r * ds b i ≠ center (qx i) := by
  by_cases h : Subsingleton X
  · refine ⟨1,⟨le_rfl,by norm_num⟩,fun _ => rfl,
      ⟨fun _ => code 1,?_,runRel (pureR (.const _))⟩,?_⟩
    · intro n
      simpa [center,rat_code] using positive n
    · exact fun i h' => (h' ((he i).mpr (h.elim ..))).elim
  let y (i : ℕ) := bif z i then (1 : ℝ) else ds b i
  have hy : Names A y := by
    obtain ⟨p,hp,hv⟩ := hd
    refine ⟨_,chooseRel (pureR (hz.comp .fst)) (pureR (.const (code 1))) hp,?_⟩
    intro i n
    by_cases a : z i = true
    · simpa [y,a,center,rat_code] using positive n
    · simpa [y,a] using hv i n
  have hn (i) : y i ≠ 0 := by
    by_cases a : z i = true
    · simp [y,a]
    · simpa [y,a,ds] using mt (he i).mpr a
  have hq : Names A (fun i => center (qx i)) := by
    refine ⟨_,pureR (cq.comp .fst),?_⟩
    intro i n
    simpa using positive n
  obtain ⟨r,hr,hc,ha⟩ := avoid (applyOp RealOperations.quotient hq hy hn)
  refine ⟨r,hr,fun a => (h a).elim,hc,?_⟩
  intro i a e
  apply ha i
  apply (eq_div_iff (hn i)).mpr
  simpa [y,a] using e

private theorem present (hb : DenseRange b) (hn : Names A (ds b)) :
    RelativePresentation b A := by
  obtain ⟨p,hp,hv⟩ := hn
  have hc := R.comp hp (pureR ((Computable.id (α := ℕ)).pair cq))
  refine ⟨hb,_,runRel hc,?_⟩
  intro i j n
  have h := (RealOperations.approx (hv (Nat.pair i (Nat.pair j n))) n).le
  simpa [ix,jx,qx,ds,encode_prod_val,center] using h

theorem relativeTheorem : relativeSpec.{u} := by
  intro X m c a A ha
  obtain ⟨p,_,hb,hprop⟩ := DenseDecEq.relativeTheorem a A ha
  let b := a ∘ p
  obtain ⟨t,ht,et⟩ := hprop.2.1
  let z (i : ℕ) := t (ix i,jx i)
  have hz : Computable z := ht.comp (ci.pair cj)
  have ez (i) : z i = true ↔ b (ix i) = b (jx i) := et _ _
  have hd := distances hb
  obtain ⟨r,hr,hs,hc,avoidQ⟩ := scalar hz ez hd
  have hn : Names A (fun _ => r) := by
    obtain ⟨q,hv,hq⟩ := hc
    have h := R.comp (ofOracle hq) (pureR (Computable.snd (α := ℕ)))
    exact ⟨_,h,fun _ => hv⟩
  have prod := applyOp RealOperations.product hn hd (fun _ => trivial)
  have zero (i) (h : z i = true) : r * ds b i = 0 := by
    simp [ds,(ez i).mp h]
  obtain ⟨f,g,hf,hg,tests⟩ := selectTest prod cq hz zero avoidQ
  obtain ⟨M,hm,hdense⟩ := metric hb.1 hprop hr hs
  have eq : @ds X M b = fun i => r * @ds X m b i :=
    funext fun _ => hm.2.2.1 _ _
  refine ⟨b,r,M,hm,hc,@present A X M b hdense (eq.symm ▸ prod),
    f,g,runRel hf,runRel hg,?_⟩
  intro i j k
  rw [hm.2.2.1]
  simpa [b,ds,ix,jx,qx,encode_prod_val] using tests (Nat.pair i (Nat.pair j k))

private theorem toRelative (h : Presentation a) : RelativePresentation a ∅ := by
  obtain ⟨ha,d,hd,he⟩ := h
  let D (n : ℕ) := d ((decode (α := ℕ × NN) n).getD default)
  have hD : Computable D :=
    hd.comp (Primrec.option_getD_default.to_comp.comp Computable.decode)
  refine ⟨ha,D,runRel (pureR hD),?_⟩
  intro i j n
  simpa [D] using he i j n

private theorem fromRelative (h : RelativePresentation b ∅) : Presentation b := by
  obtain ⟨hb,d,hd,he⟩ := h
  exact ⟨hb,_,(ordinary (ofOracle hd)).comp Computable.encode,he⟩

theorem ordinaryTheorem : ordinarySpec.{u} := by
  intro X m c a ha
  obtain ⟨b,r,M,h,⟨q,hv,hq⟩,hb,f,g,hf,hg,ht⟩ := relativeTheorem a ∅ (toRelative ha)
  exact ⟨b,r,M,h,⟨q,hv,ordinary (ofOracle hq)⟩,@fromRelative X M b hb,
    f,g,ordinary (ofOracle hf),ordinary (ofOracle hg),ht⟩

end
end PC2D1.FND05.D02_02
