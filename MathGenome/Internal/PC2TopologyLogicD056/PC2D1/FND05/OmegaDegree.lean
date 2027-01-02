import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaDegree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

namespace PC2D1.FND05.OmegaDegree
open BinaryTrees PrefixMachine WordWeight RationalCodes MetricNames RealOperations
open SequenceTrees (Cantor initial)
open FND04.PairData FND04.Pair OracleBlocks
open Filter Topology
open scoped Classical ENNReal
noncomputable section

open private code_pr tag splitTag from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
open private take_initial μ agreement opened mass from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight

private def trial (i : ℕ) : BitWord := (Encodable.decode i.unpair.1).getD []
private def step (e i : ℕ) (l : List BitWord) :=
  if BoundedRun.H e (BinaryTrees.code (trial i)) i = 1 then trial i :: l else l
private def seen (e : ℕ) : ℕ → List BitWord := Nat.rec [] (step e)
private def region (e s : ℕ) := ⋃ p ∈ seen e s, cylinder p
private def amount (e s : ℕ) :=
  let a := CylinderWeight.dyadic (seen e s)
  grid a.2 a.1

private theorem seenPR (e : ℕ) : Primrec (seen e) := by
  have t : Primrec trial := Primrec.option_getD_default.comp
    (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
  have h : Primrec (fun i => BoundedRun.H e (BinaryTrees.code (trial i)) i) :=
    BoundedRun.H_pr.comp (.pair (.const _) (.pair (code_pr.comp t) .id))
  exact Primrec.nat_rec₁ (f := step e) [] (Primrec.ite
    (Primrec.eq.comp (h.comp .fst) (.const 1))
    (Primrec.list_cons.comp (t.comp .fst) .snd) .snd).to₂

private theorem amountPR (e : ℕ) : Primrec (fun s => RationalCodes.code (amount e s)) := by
  have d := CylinderWeight.effective.1.comp (seenPR e)
  exact dyadicTheorem.2.2.2.1.comp (.comp .snd d) (.comp .fst d)

private theorem past (e : ℕ) (p : BitWord) (s : ℕ) :
    p ∈ seen e s ↔ ∃ i < s, trial i = p ∧ BoundedRun.H e (BinaryTrees.code p) i = 1 := by
  induction s with
  | zero => simp [seen]
  | succ s ih =>
    change p ∈ step e s (seen e s) ↔ _
    rw [Nat.exists_lt_succ_right]
    unfold step
    split <;> simp only [List.mem_cons, ih] <;> grind

private theorem regMono (e : ℕ) : Monotone (region e) := by
  intro s t h
  apply Set.iUnion₂_subset
  intro p hp
  obtain ⟨i,hi,a⟩ := (past e p s).mp hp
  exact Set.subset_iUnion₂ (s := fun p (_ : p ∈ seen e t) => cylinder p) p
    ((past ..).mpr ⟨i,lt_of_lt_of_le hi h,a⟩)

private theorem regOpen (e s : ℕ) : IsOpen (region e s) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => opened _

private theorem amountEq (e s : ℕ) :
    (amount e s : ℝ) = (μ (region e s)).toReal := by
  rw [← agreement _ (regOpen e s), region, CylinderWeight.effective.2.2]
  simp [amount, grid, lengthWeight, div_eq_mul_inv, inv_pow]

private theorem sep (U : Machine) {p q : BitWord} (hp : (U.val p).Dom)
    (hq : (U.val q).Dom) (hne : p ≠ q) : Disjoint (cylinder p) (cylinder q) := by
  apply Set.disjoint_left.mpr
  intro x a b
  change initial x p.length = p at a
  change initial x q.length = q at b
  rcases le_total p.length q.length with h|h
  · apply hne (U.property.2 p hp q hq _)
    rw [List.prefix_iff_eq_take, ← b, take_initial x h, a]
  · apply hne (U.property.2 q hq p hp _).symm
    rw [List.prefix_iff_eq_take, ← a, take_initial x h, b]

private def fullRegion (U : Machine) := ⋃ p : {p // (U.val p).Dom}, cylinder p.val

private theorem probEq (U : Machine) : probability U = (μ (fullRegion U)).toReal := by
  have d := CylinderWeight.disjointSum {p // (U.val p).Dom} Subtype.val
    (fun p q h => sep U p.property q.property (fun he => h (Subtype.ext he)))
  rw [probability, ← d, agreement _ (isOpen_iUnion fun _ => opened _)]
  rfl

private def Index (U : Machine) (e : ℕ) :=
  ∀ p, Register.phi e (BinaryTrees.code p) = Part.map BinaryTrees.code (U.val p)

variable {U : Machine} {e : ℕ}
private theorem halts (he : Index U e) (p : BitWord) :
    (U.val p).Dom ↔ ∃ s, BoundedRun.H e (BinaryTrees.code p) s = 1 := by
  rw [← EnumConversions.memW]
  change _ ↔ (Register.phi e _).Dom
  rw [he]
  rfl

private theorem seenSound (he : Index U e) {s p} (h : p ∈ seen e s) :
    (U.val p).Dom ∧ BoundedRun.H e (BinaryTrees.code p) s = 1 := by
  obtain ⟨i,hi,_,ha⟩ := (past e p s).mp h
  exact ⟨(halts he p).mpr ⟨i,ha⟩,(BoundedRun.stable _ _ _ _ hi.le ha).1⟩

private theorem cover (he : Index U e) : (⋃ s, region e s) = fullRegion U := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun s => Set.iUnion₂_subset fun p hp =>
      Set.subset_iUnion (fun p : {p // (U.val p).Dom} => cylinder p.val)
        ⟨p,(seenSound he hp).1⟩
  · apply Set.iUnion_subset
    intro p
    obtain ⟨s,hs⟩ := (halts he p.val).mp p.property
    let i := Nat.pair (Encodable.encode p.val) s
    have hm : p.val ∈ seen e (i+1) := (past ..).mpr
      ⟨i,by omega,by simp [trial,i],(BoundedRun.stable _ _ _ _ (Nat.right_le_pair _ _) hs).1⟩
    exact (Set.subset_iUnion₂ (s := fun p (_ : p ∈ seen e (i+1)) => cylinder p) p.val hm).trans
      (Set.subset_iUnion (region e) (i+1))

open MeasureTheory
private theorem bound (V : Set Cantor) : μ V ≤ 1 := by
  have b := CylinderWeight.openWeight_le_one (Set.univ : Set Cantor)
  rw [agreement _ isOpen_univ] at b
  exact (measure_mono (Set.subset_univ V)).trans b

private theorem finiteMass (V : Set Cantor) : μ V ≠ ∞ :=
  ne_of_lt ((bound V).trans_lt ENNReal.one_lt_top)

private theorem increasing (e : ℕ) : Monotone (amount e) := by
  intro s t h
  apply (Rat.cast_le (K := ℝ)).mp
  rw [amountEq,amountEq]
  exact ENNReal.toReal_mono (finiteMass _) (measure_mono (regMono e h))

private theorem convergence (he : Index U e) :
    Tendsto (fun s => (amount e s : ℝ)) atTop (𝓝 (probability U)) := by
  simp only [amountEq, probEq, ← cover he]
  exact (ENNReal.tendsto_toReal (finiteMass _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (regMono e))

private theorem settle (he : Index U e) (n s : ℕ)
    (h : probability U < (amount e s : ℝ) + error n)
    (p : BitWord) (hp : p.length ≤ n) :
    (U.val p).Dom ↔ BoundedRun.H e (BinaryTrees.code p) s = 1 := by
  refine ⟨fun hd => ?_,fun hh => (halts he p).mpr ⟨s,hh⟩⟩
  by_contra hn
  have dis : Disjoint (region e s) (cylinder p) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (sep U (seenSound he hq).1 hd
      (by rintro rfl; exact hn (seenSound he hq).2)) hx hy
  have sub : region e s ∪ cylinder p ⊆ fullRegion U :=
    Set.union_subset ((Set.subset_iUnion (region e) s).trans (cover he).subset)
      (Set.subset_iUnion (fun p : {p // (U.val p).Dom} => cylinder p.val) ⟨p,hd⟩)
  have a := ENNReal.toReal_mono (finiteMass _) (measure_mono sub)
  rw [measure_union dis (opened _).measurableSet, ENNReal.toReal_add (finiteMass _) (finiteMass _),
    ← amountEq, ← probEq, mass,wordWeight,lengthWeight] at a
  simp only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat] at a
  rw [inv_pow] at a
  have le : error n ≤ ((2:ℝ)^p.length)⁻¹ := by
    unfold error
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hp)
  linarith

private theorem tagPR : Primrec tag := by
  refine (Primrec.nat_rec₁ (f := fun _ l => true :: l) [false]
    (Primrec.list_cons.comp (.const true) .snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [tag,List.replicate_succ] at ih ⊢; exact ih

private def test (x i : ℕ) : Option BitWord :=
  if BinaryTrees.code (tag i.unpair.1) = x ∧
    BoundedRun.H i.unpair.1 i.unpair.1 i.unpair.2 = 1 then some [] else none

private def unary (p : BitWord) := Nat.rfindOpt (test (BinaryTrees.code p))

private theorem unaryDom (p : BitWord) :
    (unary p).Dom ↔ ∃ i, tag i = p ∧ i ∈ Enumeration.K := by
  simp only [unary,Nat.rfindOpt_dom,test,code_injective.eq_iff]
  constructor
  · rintro ⟨i,y,h⟩
    split at h
    · rename_i a
      exact ⟨i.unpair.1,a.1,(EnumConversions.memW i.unpair.1 i.unpair.1).mpr ⟨i.unpair.2,a.2⟩⟩
    · simp at h
  · rintro ⟨i,rfl,hi⟩
    obtain ⟨s,hs⟩ := (EnumConversions.memW i i).mp hi
    exact ⟨Nat.pair i s,[],by simp [hs]⟩

private theorem tagEq {i j : ℕ} (h : List.IsPrefix (tag i) (tag j)) : i = j :=
  ((splitTag i j [] []).mp (by simpa using h)).1

private theorem simulation (hu : Universal U) :
    ∃ w : BitWord, ∀ i, (U.val (w ++ tag i)).Dom ↔ i ∈ Enumeration.K := by
  have a : Primrec₂ test := by
    have u := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
    have i := Primrec.fst.comp u
    exact (Primrec.ite ((Primrec.eq.comp (code_pr.comp (tagPR.comp i)) .fst).and
      (Primrec.eq.comp (BoundedRun.H_pr.comp (i.pair u)) (.const 1)))
      (.const (some ([] : BitWord))) (.const none)).to₂
  have b : Partrec (fun x => Part.map BinaryTrees.code (Nat.rfindOpt (test x))) :=
    (Partrec.rfindOpt a.to_comp).map (g := fun _ y => BinaryTrees.code y) (code_pr.comp .snd).to_comp
  obtain ⟨d,hd⟩ := C01_06.acceptable.1 _ b
  have m : IsPrefixMachine unary := by
    refine ⟨⟨d,fun p => congrFun hd _⟩,fun p hp q hq h => ?_⟩
    obtain ⟨i,rfl,_⟩ := (unaryDom p).mp hp
    obtain ⟨j,rfl,_⟩ := (unaryDom q).mp hq
    exact congrArg tag (tagEq h)
  obtain ⟨w,hw⟩ := hu ⟨unary,m⟩
  refine ⟨w,fun i => ?_⟩
  rw [hw]
  change (unary (tag i)).Dom ↔ _
  rw [unaryDom]
  exact ⟨by rintro ⟨j,h,hj⟩; exact tagEq (show List.IsPrefix (tag j) (tag i) by rw [h]) ▸ hj,
    fun h => ⟨i,rfl,h⟩⟩

private def Rel (X : Set ℕ) (f : ℕ → ℕ) :=
  ∃ g, Generated g ∧ ∀ n, g X n = Part.some (f n)

variable {X : Set ℕ} {f g : ℕ → ℕ}

private theorem Rel.iff : Rel X f ↔ Oracle.functionReducible f X := by
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨i,hi⟩ := h.uniform
    exact ⟨i,fun n => Part.eq_some_iff.mp ((hi X n).trans (e n))⟩
  · rintro ⟨i,hi⟩
    exact ⟨Oracle.phi i,Uniform.generated ⟨i,fun _ _ => rfl⟩,
      fun n => Part.eq_some_iff.mpr (hi n)⟩

private theorem pr (h : Primrec f) : Rel X f := ⟨_,.pr f h,fun _ => rfl⟩
private theorem ask (X) : Rel X (Oracle.characteristic X) := ⟨_,.ask,fun _ => rfl⟩
private theorem ordinary (h : Computable f) : Rel X f := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ h.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  apply Rel.iff.mpr
  refine ⟨k e,fun n => ?_⟩
  rw [Oracle.phi,(hk e).2,he]
  exact Part.mem_some _

private theorem Rel.comp (a : Rel X f) (b : Rel X g) : Rel X (fun n => f (g n)) := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  exact ⟨_,hj.bind hi,by simp [ei,ej]⟩

private theorem Rel.pair (a : Rel X f) (b : Rel X g) : Rel X (fun n => pairT (f n) (g n)) := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  exact ⟨_,hi.pair hj,by simp [ei,ej]⟩

private theorem iterateRel (h : Rel X g) (base : f 0 = 0)
    (step : ∀ n, f (n+1) = g (pairT n (f n))) : Rel X f := by
  obtain ⟨a,ha,ea⟩ := h
  let b : Family := fun _ _ => Part.some 0
  have hb : Generated b := .pr _ (.const _)
  let c : Family := fun _ n => Part.some (sndT n)
  have hc : Generated c := .pr _ sndT_pr
  have it (n) : iteration b (fun Y z => (c Y z).bind (a Y)) X 0 n = Part.some (f n) := by
    induction n with
    | zero => simp [iteration,b,base]
    | succ n ih => rw [iteration,ih,step]; simp [c,ea]
  have d := Generated.pr _ (pairT_pr.comp (Primrec.const 0) Primrec.id)
  exact ⟨_,d.bind (generatedIteration _ _ hb (hc.bind ha)),by simp [it]⟩

private theorem findRel (h : Rel X f) (hex : ∀ n, ∃ s, f (pairT n s) = 0) :
    ∃ t, Rel X t ∧ ∀ n, f (pairT n (t n)) = 0 := by
  obtain ⟨a,ha,ea⟩ := h
  have hd (n) : (search a X n).Dom := by
    apply Nat.rfind_dom.mpr
    simpa [ea] using hex n
  let t := fun n => (search a X n).get (hd n)
  have ht (n) : t n ∈ search a X n := Part.get_mem _
  refine ⟨t,⟨_,generatedSearch _ ha,fun n => Part.eq_some_iff.mpr (ht n)⟩,fun n => ?_⟩
  simpa [ea] using Nat.rfind_spec (ht n)

private theorem mo {A B : Set ℕ} (h : Enumeration.ManyOne A B) : Oracle.turingLE A B := by
  obtain ⟨f,hf,he⟩ := h
  have eq : Oracle.characteristic A = fun n => Oracle.characteristic B (f n) := by
    funext n
    simp [Oracle.characteristic,Oracle.bit,he]
  unfold Oracle.turingLE
  rw [eq]
  exact Rel.iff.mp ((ask B).comp (ordinary hf))

private theorem exceeds (he : Index U e) (r : ℚ) :
    (r : ℝ) < probability U ↔ ∃ s, r < amount e s := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := ((convergence he).eventually (lt_mem_nhds h)).exists
    exact ⟨s,(Rat.cast_lt (K := ℝ)).mp hs⟩
  · rintro ⟨s,hs⟩
    have hm : Monotone (fun s => (amount e s : ℝ)) :=
      fun i j hij => Rat.cast_le.mpr (increasing e hij)
    exact lt_of_lt_of_le (Rat.cast_lt.mpr hs) (hm.ge_of_tendsto (convergence he) s)

private theorem amountQ {u : ℕ → ℕ} (hu : Primrec u) (e : ℕ) :
    Q (fun n => amount e (u n)) := by
  simpa only [rat_code] using Q.read ((amountPR e).comp hu)

private theorem leftCE (he : Index U e) : Enumeration.CE (lower (probability U)) := by
  let b := fun i s => decide (rat i < amount e s)
  have hb : Computable₂ b := by
    have hh : PrimrecPred (fun z : ℕ × ℕ => rat z.1 < amount e z.2) := by
      have a := Q.read ((amountPR e).comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ)))
      simp only [rat_code] at a
      simpa only [not_le] using (a.le (Q.read Primrec.fst)).not
    exact hh.decide.to_comp.to₂
  obtain ⟨d,hd⟩ := C01_06.acceptable.1 _
    (Partrec.rfind (p := fun i s => Part.some (b i s)) hb.partrec)
  refine ⟨d,Set.ext fun i => ?_⟩
  change (Register.phi d i).Dom ↔ (rat i : ℝ) < probability U
  rw [hd,exceeds he]
  refine Nat.rfind_dom.trans ?_
  simp [b]

private theorem lowerReduction (hu : Universal U) (he : Index U e)
    (hr : Rel X f) (lo : ∀ n, center (f n) < probability U)
    (hi : ∀ n, probability U ≤ center (f n) + error n) :
    Oracle.turingLE Oracle.K X := by
  obtain ⟨w,hw⟩ := simulation hu
  let p := fun i => w ++ tag i
  let n := fun i => (p i).length
  have pp : Primrec p := Primrec.list_append.comp (.const w) tagPR
  have pn : Primrec n := Primrec.list_length.comp pp
  let b := fun z => if rat (fstT z) < amount e (sndT z) then 0 else 1
  have pb : Primrec b := testPR (qlt (Q.read fstT_pr) (amountQ sndT_pr e))
  have rr := (pr pb).comp (((hr.comp (pr pn)).comp (pr fstT_pr)).pair (pr sndT_pr))
  obtain ⟨t,ht,good⟩ := findRel rr (by
    intro i
    obtain ⟨s,hs⟩ := (exceeds he _).mp (lo (n i))
    exact ⟨s,by simp [b,hs]⟩)
  have ok (i) : (U.val (p i)).Dom ↔ BoundedRun.H e (BinaryTrees.code (p i)) (t i) = 1 := by
    have h : rat (f (n i)) < amount e (t i) := by simpa [b] using good i
    exact settle he (n i) (t i) ((hi _).trans_lt
      (add_lt_add_left (Rat.cast_lt.mpr h) _)) (p i) le_rfl
  have a : Primrec (fun z => BoundedRun.H e (BinaryTrees.code (p (fstT z))) (sndT z)) :=
    BoundedRun.H_pr.comp (.pair (.const _) (.pair (code_pr.comp (pp.comp fstT_pr)) sndT_pr))
  have c := (pr (Primrec.ite (Primrec.eq.comp a (Primrec.const 1))
    (Primrec.const (1:ℕ)) (Primrec.const 0))).comp ((pr Primrec.id).pair ht)
  have k : Oracle.turingLE Enumeration.K X := by
    apply Rel.iff.mp
    convert c using 1
    funext i
    have eq : i ∈ Enumeration.K ↔ BoundedRun.H e (BinaryTrees.code (p i)) (t i) = 1 :=
      (hw i).symm.trans (ok i)
    simp [Oracle.characteristic,Oracle.bit,eq,Bool.toNat]
  exact Oracle.turingLE.trans (mo RelativeEnumeration.diagonal.2.2.2) k

private theorem noncomp (hu : Universal U) (he : Index U e) :
    ¬ ComputablePoint center (probability U) := by
  rintro ⟨p,hp,cp⟩
  let r := fun n => RationalCodes.code (rat (p (n+1)) - eps (n+1))
  have cr : Computable r := by
    have h := arithmeticTheorem.2.2.2.1.to_comp
    have d := (qeps Primrec.succ).encode.to_comp
    simpa only [rat_code] using h.comp (cp.comp Computable.succ) d
  apply C03_02.jumpNotBelow ∅
  apply lowerReduction hu he (ordinary cr)
  · intro n
    simp only [center,r,rat_code,Rat.cast_sub,eps_cast]
    have h := (abs_lt.mp (approx hp (n+1))).2
    unfold center at h
    linarith
  · intro n
    simp only [center,r,rat_code,Rat.cast_sub,eps_cast]
    have h := (abs_lt.mp (approx hp (n+1))).1
    unfold center at h
    have d : error n = 2 * error (n+1) := by
      unfold error
      rw [pow_succ,mul_inv_rev]
      ring
    linarith

-- The argument of each query encodes the midpoint of the current interval.
private def midCode (z : ℕ) :=
  RationalCodes.code (grid (fstT z + 1) (2 * sndT z + 1))

private theorem midPR : Primrec midCode :=
  dyadicTheorem.2.2.2.1.comp (Primrec.succ.comp fstT_pr)
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) sndT_pr))

private def evolve (X : Set ℕ) (z : ℕ) :=
  2 * sndT z + Oracle.characteristic X (midCode z)

private def count (X : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => evolve X (pairT n (count X n))

private def digits (X : Set ℕ) : Cantor :=
  fun n => Oracle.bit X (midCode (pairT n (count X n)))

private theorem countEq (X : Set ℕ) (n : ℕ) : numerator (digits X) n = count X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numerator,ih,count]
    simp only [evolve,digits,Oracle.characteristic,Machine.right]

private theorem digitsLE (X : Set ℕ) : Oracle.turingLE (asSet (digits X)) X := by
  have c : Rel X (count X) := by
    apply iterateRel (g := evolve X) _ rfl (fun n => rfl)
    have p := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) fstT_pr) sndT_pr
    change Rel X (fun n => 2 * sndT n + Oracle.characteristic X (midCode n))
    simpa only [Machine.left,Machine.right] using
      (pr p).comp ((pr sndT_pr).pair ((ask X).comp (pr midPR)))
  have h := (ask X).comp ((pr midPR).comp ((pr Primrec.id).pair c))
  apply Rel.iff.mp
  convert h using 1
  funext n
  simp [Oracle.characteristic,Oracle.bit,asSet,digits]

private theorem numRel (a : Cantor) : Rel (asSet a) (numerator a) := by
  have p := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) fstT_pr) sndT_pr
  have h := (pr p).comp ((pr sndT_pr).pair ((ask (asSet a)).comp (pr fstT_pr)))
  apply iterateRel h rfl
  intro n
  simp [numerator,Oracle.characteristic,Oracle.bit,asSet]

private theorem doubleGrid (n k : ℕ) : grid (n+1) (2*k) = grid n k := by
  unfold grid
  push_cast
  rw [pow_succ]
  field_simp

private theorem gridStep (n k : ℕ) :
    (grid n (k+1) : ℝ) = (grid n k : ℝ) + error n := by
  simp [grid,error,div_eq_mul_inv,add_mul]

private theorem expansion {x : ℝ} (hx : 0 < x) (hy : x < 1)
    (irr : ∀ q : ℚ, x ≠ (q : ℝ)) : Expansion x (digits (lower x)) := by
  intro n
  simp only [countEq]
  induction n with
  | zero => simpa [count,grid] using And.intro hx hy
  | succ n ih =>
    let k := count (lower x) n
    have bit : Oracle.characteristic (lower x) (midCode (pairT n k)) =
        if (grid (n+1) (2*k+1) : ℝ) < x then 1 else 0 := by
      simp [Oracle.characteristic,Oracle.bit,midCode,lower,center,rat_code,Bool.toNat]
    have eq : count (lower x) (n+1) =
        2*k + if (grid (n+1) (2*k+1) : ℝ) < x then 1 else 0 := by
      rw [count,evolve,Machine.right]
      exact congrArg (2*k + ·) bit
    rw [eq]
    split
    · rename_i h
      rw [show 2*k+1+1 = 2*(k+1) by omega,doubleGrid]
      exact ⟨h,ih.2⟩
    · rename_i h
      have z : (grid (n+1) (2*k) : ℝ) < x := by rw [doubleGrid]; exact ih.1
      exact ⟨z,lt_of_le_of_ne (not_lt.mp h) (irr (grid (n+1) (2*k+1)))⟩

theorem haltingProbability : Spec := by
  intro U hu
  obtain ⟨e,he⟩ := U.property.1
  have hi : Index U e := he
  have nc := noncomp hu hi
  have irr : ∀ q : ℚ, probability U ≠ (q : ℝ) := by
    intro q h
    apply nc
    refine ⟨fun _ => RationalCodes.code q, fun n => ?_,Computable.const _⟩
    simpa [center,rat_code,h] using pos n
  have hp : 0 < probability U := lt_of_le_of_ne ENNReal.toReal_nonneg
    (by simpa using (irr 0).symm)
  have h1 : probability U < 1 := by
    apply lt_of_le_of_ne _ (by simpa using irr 1)
    rw [probEq]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (bound (fullRegion U))
  have ce := leftCE hi
  obtain ⟨f,hf,_⟩ := C02_02.completeBoth.1.2 _ ce
  have cut := Oracle.turingLE.trans (mo ⟨f,hf⟩) (mo RelativeEnumeration.diagonal.2.2.1)
  let a := digits (lower (probability U))
  have ex : Expansion (probability U) a := expansion hp h1 irr
  have up := digitsLE (lower (probability U))
  refine ⟨hp,h1,irr,nc,ce,cut,amount e,e,a,amountPR e,increasing e,convergence hi,
    he,ex,?_,up,Oracle.turingLE.trans up cut,?_⟩
  · intro n s hs
    apply settle hi n s
    have h := (ex n).2
    rw [gridStep] at h
    exact h.trans (add_lt_add_left (Rat.cast_lt.mpr hs) _)
  · have p := dyadicTheorem.2.2.2.1.comp fstT_pr sndT_pr
    have c : Rel (asSet a) (fun n => RationalCodes.code (grid n (numerator a n))) := by
      simpa only [Machine.left,Machine.right,id_eq] using
        (pr p).comp ((pr Primrec.id).pair (numRel a))
    apply lowerReduction hu hi c
    · intro n
      simpa only [center,rat_code] using (ex n).1
    · intro n
      simp only [center,rat_code,← gridStep]
      exact (ex n).2.le

end
end PC2D1.FND05.OmegaDegree
