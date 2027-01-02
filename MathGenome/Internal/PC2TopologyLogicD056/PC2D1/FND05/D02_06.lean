import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PathObstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Thirds
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_06
open MetricNames RationalCodes Thirds RealOperations CompactExamples SequenceTrees
open BinaryTrees (BitWord BitTree level mem_level)
open private levelPR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
open private testPR onBits from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PathObstruction
noncomputable section
open scoped Classical
local notation "δ" => MetricNames.error

lemma memberPR (T : BitTree) (a b : ℕ)
    (h : ∀ w, w ∈ T.val ↔ PathObstruction.constraints a b w) :
    PrimrecPred (fun w => w ∈ T.val) := by
  have c : Primrec BinaryTrees.code :=
    StringCodes.code_pr.comp (Primrec.list_map .id ((Primrec.dom_bool Bool.toNat).comp .snd).to₂)
  exact (((testPR a b).forall_lt.comp StringCodes.length_pr .id).comp c).of_eq
    (fun w => (onBits a b w).trans (h w).symm)

def miss (x : ℝ) (w : BitWord) :=
  max 0 (max ((low w : ℝ) - x) (x - ((low w : ℝ) + width w.length)))

variable (T : BitTree)

def cost (x : ℝ) (n : ℕ) :=
  (level n).foldr (fun w r => if w ∈ T.val then min (miss x w) r else r) (δ n)

def penalty (x : ℝ) := ⨆ n, cost T x n

def approxMax (x : ℝ) (N : ℕ) :=
  (List.range N).foldr (fun n r => max (cost T x n) r) 0


lemma lowerCost (x : ℝ) (n : ℕ) (r : ℝ) :
    r ≤ cost T x n ↔ r ≤ δ n ∧ ∀ w ∈ level n, w ∈ T.val → r ≤ miss x w := by
  unfold cost
  induction level n with
  | nil => simp
  | cons w l ih =>
    by_cases hw : w ∈ T.val <;> simp [hw,ih] <;> tauto

lemma zeroCost (x : ℝ) (n : ℕ) : cost T x n ≤ 0 ↔ x ∈ layer T n := by
  have eq : x ∈ layer T n ↔ ∃ w ∈ level n, w ∈ T.val ∧ miss x w ≤ 0 := by
    simp only [layer,Set.mem_ofPred_eq,mem_level,miss,max_le_iff,le_refl,true_and,
      sub_nonpos,interval,Set.mem_Icc]
    exact exists_congr fun _ => and_left_comm
  rw [eq]
  unfold cost
  induction level n with
  | nil => simp [(pos n).not_ge]
  | cons w l ih =>
    by_cases hw : w ∈ T.val <;> simp [hw,min_le_iff,ih]

lemma nonneg (x : ℝ) (n : ℕ) : 0 ≤ cost T x n :=
  (lowerCost T x n _).mpr ⟨(pos n).le,fun _ _ _ => le_max_left ..⟩

lemma cap (x : ℝ) (n : ℕ) : cost T x n ≤ δ n :=
  ((lowerCost T x n _).mp le_rfl).1

lemma anti : Antitone MetricNames.error := by
  intro i j h
  unfold MetricNames.error
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

lemma below (x : ℝ) (n : ℕ) : cost T x n ≤ penalty T x :=
  le_ciSup (f := cost T x) ⟨δ 0, by
    rintro _ ⟨m,rfl⟩
    exact (cap T x m).trans (anti (Nat.zero_le m))⟩ n

lemma lip (x y : ℝ) (d : ℝ) (h : |x-y| ≤ d) (n : ℕ) :
    cost T x n ≤ cost T y n + d := by
  have hd := (abs_nonneg _).trans h
  rw [← sub_le_iff_le_add,lowerCost]
  refine ⟨(sub_le_self _ hd).trans (cap T x n),?_⟩
  intro w hw ht
  have a := ((lowerCost T x n _).mp le_rfl).2 w hw ht
  rw [sub_le_iff_le_add]
  apply a.trans
  unfold miss
  have t := le_max_right (0 : ℝ) (max ((low w : ℝ)-y) (y-((low w : ℝ)+width w.length)))
  have u := (le_max_left _ _).trans t
  have v := (le_max_right _ _).trans t
  obtain ⟨p,q⟩ := abs_le.mp h
  exact max_le (le_add_of_le_of_nonneg (le_max_left ..) hd)
    (max_le (by linarith) (by linarith))

lemma upperApprox (x : ℝ) (N : ℕ) (r : ℝ) :
    approxMax T x N ≤ r ↔ 0 ≤ r ∧ ∀ n < N, cost T x n ≤ r := by
  simp_rw [← List.mem_range]
  unfold approxMax
  induction List.range N with
  | nil => simp
  | cons a l ih => simp [ih]; tauto

lemma estimate (x y : ℝ) (N : ℕ) (h : |x-y| ≤ δ N) :
    |approxMax T x N - penalty T y| ≤ δ N := by
  have hd := (pos N).le
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add,add_comm (δ N),add_comm (δ N)]
  constructor
  · exact (upperApprox T x N _).mpr
      ⟨add_nonneg ((nonneg T y 0).trans (below T y 0)) hd,
       fun n _ => (lip T x y _ h n).trans (add_le_add_left (below T y n) _)⟩
  · have a := (upperApprox T x N _).mp le_rfl
    apply ciSup_le
    intro n
    rcases lt_or_ge n N with hn|hn
    · rw [abs_sub_comm] at h
      exact (lip T y x _ h n).trans (add_le_add_left (a.2 n hn) _)
    · exact (cap T y n).trans ((anti hn).trans (le_add_of_nonneg_left a.1))


def Coded {A : Type} [Primcodable A] (f : A → ℝ) : Prop :=
  ∃ u : A → ℕ, Primrec u ∧ ∀ a, center (u a) = f a

lemma foldCoded {A B : Type} [Primcodable A] [Primcodable B]
    (l : A → List B) (z : A → ℝ) (step : A → B → ℝ → ℝ)
    (hl : Primrec l) (hz : Coded z)
    (hs : Coded (fun t : A × B × ℕ => step t.1 t.2.1 (center t.2.2))) :
    Coded (fun a => (l a).foldr (step a) (z a)) := by
  obtain ⟨u,hu,eu⟩ := hz
  obtain ⟨v,hv,ev⟩ := hs
  refine ⟨_,Primrec.list_foldr hl hu hv.to₂,?_⟩
  intro a
  dsimp only
  induction l a with
  | nil => exact eu a
  | cons b l ih =>
    simp only [List.foldr_cons,ev,ih]

lemma costCoded (hT : PrimrecPred (fun w => w ∈ T.val)) :
    Coded (fun t : ℕ × ℕ => cost T (unitRat t.1) t.2) := by
  refine foldCoded (A := ℕ × ℕ) (fun t => level t.2) (fun t => δ t.2)
    (fun t w r => if w ∈ T.val then min (miss (unitRat t.1) w) r else r)
    (levelPR.comp .snd) ?_ ?_
  · refine ⟨_,dyadicTheorem.2.2.1.comp Primrec.snd,?_⟩
    intro t
    simp [center,rat_code,MetricNames.error]
  let A := (ℕ × ℕ) × BitWord × ℕ
  have w : Primrec (fun t : A => t.2.1) := Primrec.fst.comp .snd
  have x : Q (fun t : A => unitRat t.1.1) := (Q.read (Primrec.fst.comp .fst)).clipped
  have r : Q (fun t : A => rat t.2.2) := Q.read (Primrec.snd.comp .snd)
  have a := Q.read (lowPR.comp w)
  have d := Q.read (widthPR.comp (Primrec.list_length.comp w))
  have m := (Q.const 0).maximum ((a.sub x).maximum (x.sub (a.add d)))
  refine ⟨_,(Q.branch (hT.comp w) (m.minimum r) r).encode,?_⟩
  intro t
  by_cases h : t.2.1 ∈ T.val <;> simp [h,center,rat_code,miss]

lemma maxCoded (hT : PrimrecPred (fun w => w ∈ T.val)) :
    Coded (fun t : ℕ × ℕ => approxMax T (unitRat t.1) t.2) := by
  refine foldCoded (A := ℕ × ℕ) (fun t => List.range t.2) (fun _ => 0)
    (fun t n r => max (cost T (unitRat t.1) n) r)
    (Primrec.list_range.comp .snd) ?_ ?_
  · exact ⟨_,Primrec.const (code 0),by simp [center,rat_code]⟩
  obtain ⟨u,hu,eu⟩ := costCoded T hT
  have a : Primrec (fun t : (ℕ × ℕ) × ℕ × ℕ => u (t.1.1,t.2.1)) :=
    hu.comp ((Primrec.fst.comp .fst).pair (Primrec.fst.comp .snd))
  refine ⟨_,((Q.read a).maximum (Q.read (Primrec.snd.comp .snd))).encode,?_⟩
  intro t
  simpa [center,rat_code] using congrArg (fun x => max x (center t.2.2)) (eu (t.1.1,t.2.1))


open OracleBlocks (Generated)

lemma liftRight (d : ℕ) : ∃ k, ∀ B q, Oracle.computes d B q →
    Oracle.computes k (Oracle.join ∅ B) q := by
  obtain ⟨e,he⟩ := ((Generated.pr _ (Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 2) Primrec.id))).bind Generated.ask).uniform
  obtain ⟨sub,_,hs⟩ := OraclePrograms.substitution
  refine ⟨sub e d,?_⟩
  intro B q hd
  have hq : Oracle.computes e (Oracle.join ∅ B) (Oracle.characteristic B) := by
    intro n
    have odd : 2*n+1 ∈ Oracle.join ∅ B ↔ n ∈ B := by
      simp [Oracle.join]
    simp only [he,Part.bind_some,id_eq,Part.mem_some_iff,Oracle.characteristic,Oracle.bit]
    exact congrArg Bool.toNat (decide_eq_decide.mpr odd.symm)
  rw [Oracle.computes,hs _ _ _ _ hq]
  exact hd

def objective (x : Set.Icc (0 : ℝ) 1) := -penalty T x

lemma effective (hT : PrimrecPred (fun w => w ∈ T.val)) :
    ComputableMap unitCenter center ∅ (objective T) := by
  obtain ⟨u,hu,eu⟩ := maxCoded T hT
  let g := fun i n => code (-rat (u (i,n+1)))
  have hg : Primrec₂ g :=
    (Q.read (hu.comp (Primrec.fst.pair (Primrec.succ.comp .snd)))).neg.encode
  obtain ⟨d,hd⟩ := (sampleRuns hg Primrec.succ).index
  obtain ⟨k,hk⟩ := liftRight d
  refine ⟨k,fun x p hp => ⟨_,hk _ _ (hd p),?_⟩⟩
  intro n
  have hx : |(unitRat (p (n+1)) : ℝ) - x.val| ≤ δ (n+1) :=
    (Real.dist_eq ..) ▸ (hp (n+1)).le
  have bound := estimate T _ _ _ hx
  have e : center (g (p (n+1)) n) = -approxMax T (unitRat (p (n+1))) (n+1) := by
    simpa [g,center,rat_code] using congrArg Neg.neg (eu (p (n+1),n+1))
  change dist (center (g (p (n+1)) n)) (-penalty T x) < _
  rw [e,dist_neg_neg,Real.dist_eq]
  apply bound.trans_lt
  unfold MetricNames.error
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))


lemma decodePoint (x : Cantor) (h : embed x ∈ Set.Icc (0 : ℝ) 1)
    (hc : ComputablePoint unitCenter ⟨embed x,h⟩) : Computable x := by
  obtain ⟨p,hp,cp⟩ := hc
  have pk : Primrec precision := Primrec.nat_add.comp (Primrec.nat_add.comp .id .id) (.const 3)
  have u : Primrec (fun i => code (unitRat i)) := (Q.read Primrec.id).clipped.encode
  have c : Computable (fun n => recover (unitRat (p (precision n))) (n+1)) := by
    simpa only [rat_code] using recoverPR.to_comp.comp
      (u.to_comp.comp (cp.comp pk.to_comp)) Primrec.succ.to_comp
  have eq (n : ℕ) : recover (unitRat (p (precision n))) (n+1) = initial x (n+1) := by
    apply correct
    rw [← Real.dist_eq]
    exact (hp (precision n)).trans (fine n)
  simp_rw [eq] at c
  apply (conversionTheorem.1.comp (conversionTheorem.2.1.comp c) Computable.id).of_eq
  intro n
  exact conversionTheorem.2.2.1 x _ (conversionTheorem.2.2.2 x) n

lemma onBody (x : ℝ) : penalty T x ≤ 0 ↔ x ∈ embed '' SequenceTrees.body T := by
  rw [← (treeTheorem T).2.2,Set.mem_iInter]
  exact ⟨fun h n => (zeroCost T x n).mp ((below T x n).trans h),
    fun h => ciSup_le fun n => (zeroCost T x n).mpr (h n)⟩

theorem maximumTheorem : maximumSpec := by
  obtain ⟨a,b,S,_,_,hs,dec,inf,path,bad⟩ := PathObstruction.obstruction
  have comp := effective S (memberPR S a b hs)
  have cont := ((D02_01.metricTheorem unitCenter center intervalTheorem.1
    realTheorem).2.1 ∅ (objective S)).2 comp
  let z := BinaryTrees.bits Enumeration.A₀
  let m : Set.Icc (0 : ℝ) 1 := ⟨embed z,Thirds.unit z⟩
  have hm : 0 ≤ objective S m := neg_nonneg.mpr ((onBody S _).mpr ⟨z,path,rfl⟩)
  refine ⟨⟨S,dec,inf,fun x hx => (bad x hx).2.2⟩,objective S,comp,cont,
    ⟨m,fun y => le_trans (neg_nonpos.mpr ((nonneg S y 0).trans (below S y 0))) hm⟩,?_⟩
  rintro ⟨x,hx⟩ hmax hc
  have h : penalty S x ≤ 0 := neg_nonneg.mp (hm.trans (hmax m))
  obtain ⟨w,hw,rfl⟩ := (onBody S x).mp h
  exact (bad w hw).2.2 (decodePoint w hx hc)

end
end PC2D1.FND05.D02_06

