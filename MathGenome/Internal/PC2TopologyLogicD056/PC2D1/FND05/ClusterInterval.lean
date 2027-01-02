import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ClusterInterval
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.IntervalClosedChoice
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ClusterInterval
open Weihrauch SequenceTrees MetricNames RationalCodes CompactExamples Thirds
open RealOperations FND04.PairData FND04.Pair Filter Topology IntervalClosedChoice
open private pad_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
noncomputable section
attribute [local instance] PiNat.metricSpace
local notation "ε" => MetricNames.error

lemma existsCluster {X : Type} [TopologicalSpace X] [CompactSpace X] (s : ℕ → X) :
    ∃ x, MapClusterPt x atTop s := exists_clusterPt_of_compactSpace (map s atTop)

theorem existenceTheorem : existenceSpec := ⟨existsCluster,existsCluster⟩

lemma transfer {X Y : Type} [MetricSpace X] [MetricSpace Y] {a : ℕ → X} {b : ℕ → Y}
    {K H : Op} (hk : Runs K) (hh : Runs H)
    (h : ∀ p s, seqName a p s →
      ∃ t, seqName b (K p) t ∧ ∀ y, MapClusterPt y atTop t → ∀ q, Valid b q y →
        ∃ x, Valid a (H q) x ∧ MapClusterPt x atTop s) :
    Reducible (cluster a) (cluster b) := by
  let D := replies (cluster a) (cluster b) K
  refine ⟨K,fun _ => H,(uniform hk).reindex (fun p : (cluster a).dom => p.val),
    (UniformOn.projections (fun z : D => z.val.1) (fun z : D => z.val.2)).2.comp
      ((uniform hh).reindex (fun z : D => z.val.2)),?_,?_⟩
  · rintro p ⟨s,hs,_⟩
    obtain ⟨t,ht,_⟩ := h p s hs
    exact ⟨t,ht,trivial⟩
  · intro p _ q hq s hs _
    obtain ⟨t,ht,back⟩ := h p s hs
    obtain ⟨y,hy,hc⟩ := hq t ht trivial
    exact back y hc q hy

def imagePoint (x : Cantor) := ternary x (Thirds.unit x)

def outer (p : Name) (j : ℕ) :=
  code (low (initial (point (p j)) (sndT j + 1)))

lemma outerRuns : Runs outer := sampleRuns (g := fun i j => code (low (initial (point i) (sndT j + 1))))
  (forwardPR.comp Primrec.fst (sndT_pr.comp Primrec.snd)) Primrec.id

lemma outerValid (p s) (h : seqName point p s) :
    seqName unitCenter (outer p) (imagePoint ∘ s) := by
  intro i n
  let w := initial (point (p (pairT i n))) (n+1)
  have b : low w ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨by exact_mod_cast (bounds w).1,by exact_mod_cast (bounds w).2⟩
  simp only [outer, (projections i n).2]
  change dist (unitRat (code (low w)) : ℝ) (embed (s i)) < _
  rw [unit_code _ b, show w = initial (s i) (n+1) from same _ _ _ (h i n)]
  have d := diam (left _) (inside (s i) (n+1))
  rw [length_initial] at d
  exact d.trans_lt (thin n)

lemma fromCantor : Reducible (cluster point) (cluster unitCenter) := by
  apply transfer outerRuns decodeRuns
  intro p s h
  refine ⟨_,outerValid p s h,?_⟩
  intro z hz q hq
  obtain ⟨u,hu,lim⟩ := hz.tendsto_subseq
  obtain ⟨x,hx⟩ := existsCluster (s ∘ u)
  obtain ⟨v,hv,hlim⟩ := hx.tendsto_subseq
  have c : Continuous imagePoint :=
    geometryTheorem.2.2.2.2.2.continuous.subtype_mk _
  have eq : imagePoint x = z :=
    tendsto_nhds_unique ((c.tendsto x).comp hlim) (lim.comp hv.tendsto_atTop)
  subst z
  exact ⟨x,decodeValid q x _ hq,hx.of_comp hu.tendsto_atTop⟩

def greedy (r : ℚ) : ℕ → List Bool
  | 0 => []
  | n+1 =>
    let w := greedy r n
    w ++ [decide (dy (w ++ [true]) ≤ r)]

lemma greedyPR : Primrec₂ (fun i => greedy (unitRat i)) := by
  let f := fun (i : ℕ) (z : ℕ × List Bool) =>
    z.2 ++ [decide (dy (z.2 ++ [true]) ≤ unitRat i)]
  have hf : Primrec₂ f := by
    have w : Primrec (fun z : ℕ × ℕ × List Bool => z.2.2) := Primrec.snd.comp Primrec.snd
    have a := Q.read (dyPR.comp (Primrec.list_append.comp w (Primrec.const [true])))
    simp only [rat_code] at a
    have b := (Q.read (Primrec.fst : Primrec (@Prod.fst ℕ (ℕ × List Bool)))).clipped
    exact Primrec.list_append.comp w (Primrec.list_cons.comp (a.le b).decide (Primrec.const []))
  apply (Primrec.nat_rec (Primrec.const []) hf).of_eq
  intro i n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greedy]
    exact congrArg (fun w => f i (n,w)) ih

@[simp] lemma greedyLen (r n) : (greedy r n).length = n := by
  induction n <;> simp_all [greedy]

lemma bracket (j n : ℕ) :
    (dy (greedy (unitRat j) n) : ℝ) ≤ (unitCenter j).val ∧
    (unitCenter j).val ≤ (dy (greedy (unitRat j) n) : ℝ) + ε n := by
  induction n with
  | zero => simpa [greedy,dy,MetricNames.error] using And.intro (unitCenter j).property.1 (unitCenter j).property.2
  | succ n ih =>
    have e : dy (greedy (unitRat j) n ++ [true]) ≤ unitRat j ↔
        (dy (greedy (unitRat j) n) : ℝ) + ε (n+1) ≤ (unitCenter j).val := by
      rw [← Rat.cast_le (K := ℝ),dyStep,greedyLen]
      simp [unitCenter]
    rw [greedy,dyStep,greedyLen]
    simp only [decide_eq_true_eq,e,halfStep n]
    split <;> constructor <;> linarith [pos n]

def ones : Cantor := fun _ => true

def digits (j i : ℕ) : Cantor :=
  if 1 ≤ unitRat j then ones else pad (greedy (unitRat j) (i+1))

lemma digitsBound (j i : ℕ) :
    dist (binaryMap (digits j i)) (unitCenter j) ≤ ε (i+1) := by
  have b := enclosure (digits j i) (i+1)
  change partialSum (digits j i) (i+1) ≤ (binaryMap (digits j i)).val ∧
    (binaryMap (digits j i)).val ≤ partialSum (digits j i) (i+1) + ε (i+1) at b
  have d : partialSum (digits j i) (i+1) ≤ (unitCenter j).val ∧
      (unitCenter j).val ≤ partialSum (digits j i) (i+1) + ε (i+1) := by
    unfold digits
    split
    · rename_i h
      have e (n) : partialSum ones n + ε n = 1 := by
        induction n with
        | zero => simp [partialSum,ones,initial,dy,MetricNames.error]
        | succ n ih =>
          rw [psStep,halfStep]
          simp only [ones,ite_true]
          linarith
      have a : 1 ≤ (unitCenter j).val := by change 1 ≤ (unitRat j : ℝ); exact_mod_cast h
      constructor <;> linarith [e (i+1),pos (i+1),(unitCenter j).property.2]
    · have eq := pad_initial (greedy (unitRat j) (i+1))
      rw [greedyLen] at eq
      rw [partialSum,eq]
      exact bracket j (i+1)
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith

lemma onesPR : Primrec (initial ones) := by
  apply (Primrec.list_map (g := fun (_ : ℕ) (_ : ℕ) => true)
    Primrec.list_range (Primrec.const true)).of_eq
  intro n
  apply List.ext_getElem
  · simp
  · intros; simp [initial,ones]

def digitCode (j z : ℕ) :=
  if 1 ≤ unitRat j then Encodable.encode (initial ones (sndT z + 1))
  else Encodable.encode (greedy (unitRat j) (fstT z + 1))

lemma digitPR : Primrec₂ digitCode := by
  have a := (Q.read (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))).clipped
  exact Primrec.ite ((Q.const 1).le a)
    (Primrec.encode.comp (onesPR.comp (Primrec.succ.comp (sndT_pr.comp Primrec.snd))))
    (Primrec.encode.comp (greedyPR.comp Primrec.fst
      (Primrec.succ.comp (fstT_pr.comp Primrec.snd))))

def liftSeq (p : Name) (z : ℕ) := digitCode (p (pairT (fstT z) (fstT z + 1))) z

lemma liftRuns : Runs liftSeq :=
  sampleRuns digitPR (pairT_pr.comp fstT_pr (Primrec.succ.comp fstT_pr))

def lifted (p : Name) (i : ℕ) := digits (p (pairT i (i+1))) i

lemma liftValid (p : Name) : seqName point (liftSeq p) (lifted p) := by
  intro i n
  simp only [liftSeq,digitCode,lifted,digits,(projections i n).1,(projections i n).2]
  split
  · exact conversionTheorem.2.2.2 ones n
  · rw [point_encode,dist_self]
    exact pos n

lemma liftError (p s) (h : seqName unitCenter p s) (i : ℕ) :
    dist (binaryMap (lifted p i)) (s i) < ε i := by
  apply lt_of_le_of_lt (dist_triangle _ (unitCenter (p (pairT i (i+1)))) _)
  have a := digitsBound (p (pairT i (i+1))) i
  have b : dist (unitCenter (p (pairT i (i+1)))) (s i) < ε (i+1) := h i (i+1)
  unfold lifted
  linarith [halfStep i]

lemma binaryContinuous : Continuous binaryMap := by
  rw [Metric.continuous_iff]
  intro x r hr
  obtain ⟨n,hn⟩ := (RealOperations.small.eventually (gt_mem_nhds hr)).exists
  refine ⟨_,pos n,fun y hy => ?_⟩
  have a := tailBound y (n+1)
  rw [partialSum,same y x n hy] at a
  rw [Subtype.dist_eq]
  apply lt_of_le_of_lt (dist_triangle _ (partialSum x (n+1)) _)
  rw [dist_comm (binaryMap y).val]
  unfold partialSum
  have b := tailBound x (n+1)
  unfold partialSum at b
  linarith [halfStep n]

lemma fromInterval : Reducible (cluster unitCenter) (cluster point) := by
  have hs : Runs send := sampleRuns (g := fun i n => code (dy (initial (point i) (n+1))))
    (dyPR.comp (initPR.comp Primrec.fst (Primrec.succ.comp Primrec.snd))) Primrec.id
  apply transfer liftRuns hs
  intro p s h
  refine ⟨_,liftValid p,?_⟩
  intro y hy q hq
  refine ⟨_,sendValid q y hq,?_⟩
  obtain ⟨u,hu,lim⟩ := hy.tendsto_subseq
  have e : Tendsto (fun i => dist (binaryMap (lifted p i)) (s i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (liftError p s h i).le) RealOperations.small
  have t : Tendsto (s ∘ u) atTop (𝓝 (binaryMap y)) :=
    ((binaryContinuous.tendsto y).comp lim).congr_dist (e.comp hu.tendsto_atTop)
  exact t.mapClusterPt.of_comp hu.tendsto_atTop

theorem equivalenceTheorem : equivalenceSpec := ⟨fromInterval,fromCantor⟩
end
end PC2D1.FND05.ClusterInterval
