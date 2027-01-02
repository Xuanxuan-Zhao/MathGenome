import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Integral
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ImageModulus
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Integral
open MetricNames RationalCodes RealOperations PrefixOpen FND04.PairData FND04.Pair Encodable
open OracleBlocks (Generated iteration generatedIteration)
open private unpack unpack_pr initSeg segGet from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section

private def fold (s : Op) (a : ℕ) (p : Name) (x : ℕ) : ℕ → ℕ :=
  Nat.rec a fun i v => s p (pairT x (pairT i v))

private theorem foldRuns {s : Op} (hs : Runs s) (a : ℕ) {b : ℕ → ℕ} (hb : Primrec b) :
    Runs (fun p x => fold s a p x (b x)) := by
  obtain ⟨⟨g,hg,eg⟩,hc⟩ := hs
  let start : OracleBlocks.Family := fun _ _ => Part.some a
  have h (p : Name) (x i : ℕ) : iteration start g (graph p) x i = Part.some (fold s a p x i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iteration,ih,Part.bind_some,eg]; rfl
  refine ⟨⟨_,(Generated.pr _ (pairT_pr.comp Primrec.id hb)).bind
    (generatedIteration start g (.pr _ (.const _)) hg),by simp [h]⟩,fun p hp => ?_⟩
  exact Computable.nat_rec (h := fun x iv => s p (pairT x (pairT iv.1 iv.2)))
    hb.to_comp (.const a) ((hc p hp).comp
      (pairT_pr.to_comp.comp .fst (pairT_pr.to_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd)))).to₂

private abbrev W := ℕ × ℕ × ℕ
private def mesh (x : ℕ) := fstT (sndT x)
private def entry (x i : ℕ) : W := (unpack (sndT (sndT x))).getD i (0,0,0)
private def query (n : ℕ) (w : W) := pairT (dyBall w.1 (n+1)) w.2.1
private def gap (m i k : ℕ) := |grid m i - unitRat k.unpair.1| + eps m
private def fitsCell (m i k : ℕ) := gap m i k < radius k.unpair.2
private instance (m i k) : Decidable (fitsCell m i k) := by unfold fitsCell; infer_instance

private def update (x i v y : ℕ) :=
  let w := entry x i
  pairT (if fstT v = 0 ∧ y = w.2.2+1 ∧ fitsCell (mesh x) i w.2.2 then 0 else 1)
    (code (rat (sndT v) + eps (mesh x) * rat w.1))

private def step (p : Name) (z : ℕ) :=
  let x := fstT z
  let i := fstT (sndT z)
  update x i (sndT (sndT z)) (p (query (fstT x) (entry x i)))

private theorem meshPR : Primrec mesh := fstT_pr.comp sndT_pr
private theorem entryPR : Primrec₂ entry :=
  ((Primrec.list_getD (0,0,0)).comp (unpack_pr.comp ((sndT_pr.comp sndT_pr).comp .fst)) .snd).to₂

private theorem stepRuns : Runs step := by
  have i := fstT_pr.comp sndT_pr
  have w := entryPR.comp fstT_pr i
  have addr : Primrec (fun z => query (fstT (fstT z)) (entry (fstT z) (fstT (sndT z)))) :=
    pairT_pr.comp (Primrec₂.natPair.comp (Primrec.fst.comp w)
      (dyadicTheorem.2.2.1.comp (Primrec.succ.comp (fstT_pr.comp fstT_pr)))) (Primrec.fst.comp (Primrec.snd.comp w))
  suffices hu : Primrec (fun t => update (fstT (fstT t)) (fstT (sndT (fstT t)))
      (sndT (sndT (fstT t))) (sndT t)) by
    have hh := (fixed hu).comp ((fixed Primrec.id).pair (readName.comp (fixed addr)))
    unfold step
    simpa [step] using hh
  have j := i.comp fstT_pr
  have m := meshPR.comp (fstT_pr.comp fstT_pr)
  have u := w.comp fstT_pr
  have k := Primrec.snd.comp (Primrec.snd.comp u)
  have v := sndT_pr.comp (sndT_pr.comp fstT_pr)
  have qg := Q.read (dyadicTheorem.2.2.2.1.comp m j)
  have qr := Q.read (radiusTheorem.2.2.comp (Primrec.snd.comp (Primrec.unpair.comp k)))
  have h := qlt (((qg.sub (Q.read (Primrec.fst.comp (Primrec.unpair.comp k))).clipped).absolute).add
    (qeps m)) qr
  simp only [rat_code] at h
  exact pairT_pr.comp (testPR ((Primrec.eq.comp (fstT_pr.comp v) (.const 0)).and
    ((Primrec.eq.comp sndT_pr (Primrec.succ.comp k)).and h)))
    ((Q.read (sndT_pr.comp v)).add ((qeps m).mul (Q.read (Primrec.fst.comp u)))).encode

private def acc := fold step (pairT 0 (code 0))
private def result (p : Name) (x : ℕ) := acc p x (2 ^ mesh x)
private theorem resultRuns : Runs result :=
  foldRuns stepRuns _ (dyadicTheorem.1.comp meshPR)

private theorem advance (p x i) :
    acc p x (i+1) = update x i (acc p x i) (p (query (fstT x) (entry x i))) := by
  change step p (pairT x (pairT i (acc p x i))) = _
  simp [step]

private def good (p : Name) (x i : ℕ) :=
  p (query (fstT x) (entry x i)) = (entry x i).2.2+1 ∧
    fitsCell (mesh x) i (entry x i).2.2

private theorem check (p x b) : fstT (acc p x b) = 0 ↔ ∀ i < b, good p x i := by
  induction b with
  | zero => simp [acc,fold]
  | succ b ih =>
    rw [advance]
    simp only [update,OracleBlocks.Machine.left,ite_eq_left_iff,one_ne_zero,imp_false,not_not,ih]
    constructor
    · rintro ⟨h,k⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact h i hi
      · exact k
    · exact fun h => ⟨fun i hi => h i (by omega),h b (by omega)⟩

private abbrev I := Set.Icc (0:ℝ) 1
private abbrev Named (p : Name) (f : ℝ → ℝ) :=
  FunctionName unitCenter center p (fun x => f x.val)

private def pt (m i : ℕ) : ℝ := grid m i
private theorem point_eq (m i : ℕ) : pt m i = i * error m := by
  simp [pt,grid,error,div_eq_mul_inv]

private theorem endpoint (m : ℕ) : pt m (2^m) = 1 := by
  rw [point_eq]
  simp [error]

private theorem existsMesh {p f} (hp : Named p f) (n : ℕ) :
    ∃ m, ∀ x : I, ∃ w : W, p (query n w) = w.2.2+1 ∧
      dist x (unitCenter w.2.2.unpair.1) + error m < radius w.2.2.unpair.2 := by
  let U := fun m : ℕ => ⋃ w : W, ⋃ (_ : p (query n w) = w.2.2+1),
    Metric.ball (unitCenter w.2.2.unpair.1) ((radius w.2.2.unpair.2 : ℝ) - error m)
  have ho : ∀ m, IsOpen (U m) := fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => Metric.isOpen_ball
  have hu : Set.univ ⊆ ⋃ m, U m := by
    intro x _
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp centersTheorem.1 (f x.val) _ (pos (n+1))
    obtain ⟨t,k,hk,hx⟩ := (hp (dyBall j (n+1)) x).mp ((dyBall_mem ..).mpr hj)
    change dist x (unitCenter k.unpair.1) < (radius k.unpair.2 : ℝ) at hx
    obtain ⟨m,hm⟩ := (small.eventually (gt_mem_nhds (sub_pos.mpr hx))).exists
    exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion₂.mpr
      ⟨(j,t,k),hk,Metric.mem_ball.mpr (by change error m < (radius k.unpair.2 : ℝ) - dist x (unitCenter k.unpair.1) at hm; exact lt_sub_comm.mp hm)⟩⟩
  have mono : Monotone U := by
    intro l m hl x hx
    obtain ⟨w,h,hx⟩ := Set.mem_iUnion₂.mp hx
    have hml : error m ≤ error l := inv_anti₀ (by positivity : (0:ℝ) < 2^l)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
    exact Set.mem_iUnion₂.mpr ⟨w,h,Metric.ball_subset_ball (sub_le_sub_left hml _) hx⟩
  obtain ⟨m,hm⟩ := isCompact_univ.elim_directed_cover U ho hu mono.directed_le
  refine ⟨m,fun x => ?_⟩
  obtain ⟨w,h,hx⟩ := Set.mem_iUnion₂.mp (hm (Set.mem_univ x))
  exact ⟨w,h,lt_sub_iff_add_lt.mp (Metric.mem_ball.mp hx)⟩

private theorem terminates {p f} (hp : Named p f) (n : ℕ) :
    ∃ t, fstT (result p (pairT n t)) = 0 := by
  obtain ⟨m,hm⟩ := existsMesh hp n
  choose w hw hd using fun i => hm (unitCenter (code (grid m i)))
  let t := pairT m (encode (initSeg w (2^m)))
  have me : mesh (pairT n t) = m := by simp [mesh,t]
  refine ⟨t,(check ..).mpr ?_⟩
  rw [me]
  intro i hi
  have he : entry (pairT n t) i = w i := by
    simp [entry,t,unpack,List.getD,segGet w hi]
  simp only [good,he,me,OracleBlocks.Machine.left]
  refine ⟨hw i,?_⟩
  have h := hd i
  rw [centersTheorem.2.2.2.2.2,dyadicTheorem.2.2.2.2 m i hi.le,← eps_cast] at h
  unfold fitsCell gap
  exact_mod_cast h

private theorem bounds (m i : ℕ) (hi : i ≤ 2^m) : pt m i ∈ I := by
  rw [point_eq]
  have e := pos m
  refine ⟨by positivity,?_⟩
  have h := endpoint m
  rw [point_eq] at h
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) e.le).trans_eq h

private theorem width (m i) : pt m (i+1) - pt m i = error m := by
  rw [point_eq,point_eq,Nat.cast_succ]
  ring

private theorem cell {p f} (hp : Named p f) (x i : ℕ) (hi : i < 2 ^ mesh x)
    (hg : good p x i) (y : ℝ) (hy : y ∈ Set.Icc (pt (mesh x) i) (pt (mesh x) (i+1))) :
    |f y - center (entry x i).1| < error (fstT x + 1) := by
  let m := mesh x
  let w := entry x i
  let k := w.2.2
  have hyI : y ∈ I := ⟨(bounds m i hi.le).1.trans hy.1,(hy.2.trans (bounds m _ hi).2)⟩
  rw [← Real.dist_eq,← dyBall_mem]
  apply (hp (dyBall w.1 (fstT x + 1)) ⟨y,hyI⟩).mpr
  refine ⟨w.2.1,k,hg.1,?_⟩
  change dist (⟨y,hyI⟩ : I) (unitCenter k.unpair.1) < (radius k.unpair.2 : ℝ)
  rw [Subtype.dist_eq,Real.dist_eq]
  have hh : (gap m i k : ℝ) < (radius k.unpair.2 : ℝ) := Rat.cast_lt.mpr hg.2
  simp only [gap,Rat.cast_add,Rat.cast_abs,Rat.cast_sub,eps_cast] at hh
  change |pt m i - (unitRat k.unpair.1 : ℝ)| + error m < _ at hh
  change |y - (unitRat k.unpair.1 : ℝ)| < _
  apply lt_of_le_of_lt _ hh
  rw [add_comm]
  exact (abs_sub_le y (pt m i) _).trans (add_le_add_left
    (by rw [abs_of_nonneg (sub_nonneg.mpr hy.1),← width m i]; exact sub_le_sub_right hy.2 _) _)

open MeasureTheory intervalIntegral

private theorem estimate {p f} (hp : Named p f) (x : ℕ) (hx : fstT (result p x) = 0) :
    dist (center (sndT (result p x))) (∫ y in (0:ℝ)..1, f y) < error (fstT x) := by
  have hc : ContinuousOn f I := continuousOn_iff_continuous_domRestrict.mpr
    ((D02_01.continuous_iff_named centersTheorem.2.1 centersTheorem.1 _).mpr ⟨p,hp⟩)
  let m := mesh x
  let d := error (fstT x + 1)
  have allgood := (check p x (2^m)).mp hx
  have claim (i : ℕ) (hi : i ≤ 2^m) :
      |(∫ y in (0:ℝ)..pt m i, f y) - center (sndT (acc p x i))| ≤ d * pt m i := by
    induction i with
    | zero => simp [point_eq,acc,fold,center,rat_code]
    | succ i ih =>
      let a := pt m i
      let b := pt m (i+1)
      let c := center (entry x i).1
      have hab : a ≤ b := sub_nonneg.mp ((width m i).symm ▸ (pos m).le)
      have ha : IntervalIntegrable f volume 0 a :=
        ContinuousOn.intervalIntegrable_of_Icc (bounds m i (by omega)).1
          (hc.mono (Set.Icc_subset_Icc le_rfl (bounds m i (by omega)).2))
      have hb : IntervalIntegrable f volume a b :=
        ContinuousOn.intervalIntegrable_of_Icc hab
          (hc.mono (Set.Icc_subset_Icc (bounds m i (by omega)).1 (bounds m _ hi).2))
      have he : |(∫ y in a..b, f y) - error m * c| ≤ d * (b-a) := by
        have h := norm_integral_le_of_norm_le_const (a := a) (b := b)
          (f := fun y => f y - c) (C := d) (by
            rw [Set.uIoc_of_le hab]
            intro y hy
            rw [Real.norm_eq_abs]
            exact (cell hp x i hi (allgood i hi) y ⟨hy.1.le,hy.2⟩).le)
        rw [integral_sub hb (intervalIntegrable_const),intervalIntegral.integral_const,smul_eq_mul,
          Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
        rw [← show b-a = error m from width m i]
        exact h
      have hs : center (sndT (acc p x (i+1))) =
          center (sndT (acc p x i)) + error m * c := by
        rw [advance]
        simp [update,center,rat_code,m,c]
      rw [hs,← integral_add_adjacent_intervals ha hb,add_sub_add_comm]
      exact (abs_add_le ..).trans ((add_le_add (ih (by omega)) he).trans_eq (by unfold a b; ring))
  have h := claim (2^m) le_rfl
  rw [endpoint,mul_one] at h
  rw [dist_comm,Real.dist_eq]
  exact h.trans_lt ((inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)))

theorem integral : integralSpec := by
  obtain ⟨e,h⟩ := seekResult ((fixed fstT_pr).comp resultRuns) ((fixed sndT_pr).comp resultRuns)
  refine ⟨e,fun f p hp => h p (fun n v => dist (center v) (∫ y in (0:ℝ)..1, f y) < error n)
    (terminates hp) (fun n t ht => ?_)⟩
  simpa only [OracleBlocks.Machine.left] using estimate hp (pairT n t) ht

end
end PC2D1.FND05.Integral
