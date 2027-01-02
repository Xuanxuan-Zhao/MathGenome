import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EffectivePerfect
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HypDiagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_06

namespace PC2D1.FND06.D03_10
open FND05 SequenceTrees Lightface C05_01 C05_02 StringCodes FND04.PairData FND04.Pair
open FastCodes hiding decode sigmaEq
noncomputable section
universe u
set_option maxHeartbeats 1200000
attribute [local instance] PiNat.metricSpaceNatNat
variable (T : SequenceTrees.Tree ℕ)

/- Each live digit is one plus a pair. The second coordinate ranges over all
   naturals. An illegal index denotes the empty word padded by zeros. -/
def legal (i : ℕ) := (decode i).map fstT ∈ T.val
open Classical in
def point (i : ℕ) : Baire := fun n =>
  if legal T i then if n < length i then read i n + 1 else 0 else 0

abbrev carrier := closure (Set.range (point T))

def data : Presented.Data (carrier T) where
  metric := inferInstance
  compatible := rfl
  complete := isClosed_closure.completeSpace_coe
  centers := fun i => ⟨point T i, subset_closure (Set.mem_range_self i)⟩
  dense := ((denseRange_inclusion_iff subset_closure).2 Set.Subset.rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

lemma approx (x : carrier T) (n : ℕ) : ∃ i, ∀ j < n, point T i j = x.val j := by
  obtain ⟨_,h,i,rfl⟩ := mem_closure_iff.mp x.property _ (PiNat.isOpen_cylinder (fun _ => ℕ) x.val n)
    (PiNat.self_mem_cylinder _ _)
  exact ⟨i,PiNat.mem_cylinder_iff.mp h⟩

lemma large (h : (body T).Nonempty) : Uncountable (carrier T) := by
  obtain ⟨b,hb⟩ := h
  let w (y : Baire) := fun n => pairT (b n) (y n)
  have hm (y : Baire) : (fun n => w y n + 1) ∈ carrier T := by
    apply mem_closure_iff.mpr
    intro U ho hu
    obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hu ho
    let i := code (SequenceTrees.initial (w y) n)
    refine ⟨point T i,hs (PiNat.mem_cylinder_iff.mpr ?_),Set.mem_range_self _⟩
    intro j hj
    rw [← PiNat.mem_cylinder_iff.mp hz j hj]
    simp [point,i,SequenceTrees.initial,read_code,List.getD,hj,legal,w,List.map_ofFn,
      Function.comp_def,show List.ofFn (fun k : Fin n => b k) ∈ T.val from hb n]
  let : Uncountable Baire := by
    apply uncountable_iff_forall_not_surjective.mpr
    intro f hf
    obtain ⟨i,hi⟩ := hf (fun n => f n n + 1)
    exact Nat.succ_ne_self _ (congrFun hi i).symm
  apply Function.Injective.uncountable (f := fun y : Baire => (⟨_,hm y⟩ : carrier T))
  intro y z e
  funext n
  simpa [w] using congrArg sndT (Nat.succ.inj (congrFun (congrArg Subtype.val e) n))



lemma tailZero (i k n : ℕ) (h : point T i k = 0) (hn : k ≤ n) : point T i n = 0 := by
  by_cases l : legal T i
  · simp [point,l] at h ⊢
    omega
  · simp [point,l]

lemma stopped (x : carrier T) (k : ℕ) (h : x.val k = 0) : ∃ i, point T i = x.val := by
  obtain ⟨i,hi⟩ := approx T x (k+1)
  refine ⟨i,?_⟩
  funext n
  by_cases hn : n < k+1
  · exact hi n hn
  obtain ⟨j,hj⟩ := approx T x (n+1)
  rw [tailZero T i k n ((hi k (by omega)).trans h) (by omega),← hj n (by omega)]
  exact (tailZero T j k n ((hj k (by omega)).trans h) (by omega)).symm

def branch (y : Baire) := fun n => fstT (y n - 1)

lemma path (x : carrier T) (h : ∀ n, x.val n ≠ 0) : branch x.val ∈ body T := by
  intro n
  obtain ⟨i,hi⟩ := approx T x (n+1)
  have hl : legal T i := by
    by_contra hh
    exact h n (by rw [← hi n (by omega)]; simp [point,hh])
  have hn : n < length i := by
    by_contra hh
    exact h n (by rw [← hi n (by omega)]; simp [point,hl,hh])
  apply T.property _ (show (decode i).map fstT ∈ T.val from hl)
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simp [SequenceTrees.initial,decode,hn.le],?_⟩
  intro j hj
  have hj' : j < n := by simpa [SequenceTrees.initial] using hj
  simp only [SequenceTrees.initial,List.getElem_ofFn,branch,List.getElem_map]
  rw [← hi j (by omega)]
  simp [point,hl,hj'.trans hn,decode]

lemma digit (x : carrier T) (n : ℕ) :
    point T (Presented.canonical (data T) x n) n = x.val n := by
  apply PiNat.apply_eq_of_dist_lt (x := point T (Presented.canonical (data T) x n)) (n := n) _ le_rfl
  rw [one_div,inv_pow]
  exact (Presented.least (data T) x).1 n

variable {α : Type} {E : Env α} {f g : α → ℕ}
lemma pointC (ht : RecursiveTree none T) (u : C E f) (v : C E g) :
    C E (fun a => point T (f a) (g a)) := by
  obtain ⟨e,he⟩ := ht
  have pr : Primrec (fun i => code ((decode i).map fstT)) :=
    code_pr.comp (Primrec.list_map decode_pr (fstT_pr.comp Primrec.snd).to₂)
  have test : C E (fun a => Oracle.characteristic (code '' T.val)
      (code ((decode (f a)).map fstT))) :=
    (C.const E e).simulate (Y := fun _ => oracle none) (u.map pr)
      ((C.const _ 0).eq fun a => by simp [oracle,Oracle.characteristic,Oracle.bit]) (fun a => he _)
  have r : Primrec₂ (fun i n => if n < length i then read i n + 1 else 0) :=
    (Primrec.ite (Primrec.nat_lt.comp .snd (length_pr.comp .fst))
      (Primrec.succ.comp (read_pr.comp .fst .snd)) (.const 0)).to₂
  apply (test.pick (.const _ 0) (u.bin v r)).eq
  intro a
  have iffmem : code ((decode (f a)).map fstT) ∈ code '' T.val ↔ legal T (f a) :=
    codeInj.mem_set_image
  by_cases h : legal T (f a) <;>
    simp [point,Oracle.characteristic,Oracle.bit,iffmem,h]


lemma hypBranch (ht : RecursiveTree none T) (x : carrier T)
    (h : Presented.canonical (data T) x ∈ C05_05.HYP none) :
    branch x.val ∈ C05_05.HYP none := by
  obtain ⟨c,hc,hr,H,hh,e,he⟩ := (C05_05.reals none _).mp h
  apply (C05_05.reals none _).mpr
  refine ⟨c,hc,hr,H,hh,?_⟩
  let D : Env ℕ := ⟨fun _ => JumpHierarchy.fullJoin none H,id⟩
  have u : C D (Presented.canonical (data T) x) := (C.const D e).run (C.input D) he
  have v : C D x.val := (pointC T ht u (C.input D)).eq (digit T x)
  exact (v.bin (.const _ 1) Primrec.nat_sub).left.program

open RationalCodes (rat)
/- A disagreement at n gives a lower bound of 2^(-n) on distance.
   For different centers the first disagreement attains the bound. -/
lemma compareDist (R : ℝ → ℝ → Prop) (down : ∀ {a b c}, a ≤ b → R b c → R a c)
    (i j q : ℕ) :
    R (dist (point T i) (point T j)) (rat q) ↔
    R 0 (rat q) ∧ ¬ ∃ n < length i + length j,
      point T i n ≠ point T j n ∧ ¬ R ((1/2)^n) (rat q) := by
  constructor
  · intro h
    refine ⟨down dist_nonneg h,?_⟩
    rintro ⟨n,_,ne,hn⟩
    exact hn (down (le_of_not_gt fun lt => ne (PiNat.apply_eq_of_dist_lt lt le_rfl)) h)
  · rintro ⟨h0,h⟩
    by_cases he : point T i = point T j
    · rwa [he,dist_self]
    rw [PiNat.dist_eq_of_ne he]
    by_contra hn
    have ne := PiNat.apply_firstDiff_ne he
    refine h ⟨_,?_,ne,hn⟩
    by_contra! big
    exact ne (by simp [point,show ¬ PiNat.firstDiff (point T i) (point T j) < length i by omega,
      show ¬ PiNat.firstDiff (point T i) (point T j) < length j by omega])

lemma relC {P : ℕ → ℕ → Prop} (pr : PrimrecRel P) (u : C E f) (v : C E g) :
    C E (fun a => truth (P (f a) (g a))) :=
  ((u.pair v).map (truthPR (pr.comp fstT_pr sndT_pr))).eq fun a => by simp

lemma comparison (ht : RecursiveTree none T) (R : ℝ → ℝ → Prop)
    (down : ∀ {a b c}, a ≤ b → R b c → R a c)
    (pr : PrimrecRel (fun i j => R (rat i) (rat j))) :
    RecursiveTest (m := 3) (r := 0) none (fun a _ =>
      R (dist (point T (a 0)) (point T (a 1))) (rat (a 2))) := by
  let D := ctx none 3 0
  have u : C D (fun a => a.1 0) := (headTail none 2 0).1
  have t := C.splitNum (a := fun a : Args 3 0 => Fin.tail a.1) (headTail none 2 0).2
  have v : C D (fun a => a.1 1) := t.1
  have w : C D (fun a => a.1 2) :=
    (C.splitNum (a := fun a : Args 3 0 => Fin.tail (Fin.tail a.1)) t.2).1
  have h0 : C D (fun a => truth (R 0 (rat (a.1 2)))) := by
    apply (relC pr (.const D (RationalCodes.code 0)) w).eq
    intro a
    simp [RationalCodes.codingTheorem.2.1]
  have hn : C D.more (fun a => truth (R ((1/2)^a.2) (rat (a.1.1 2)))) := by
    apply (relC pr ((C.last D).map RationalCodes.dyadicTheorem.2.2.1) w.lift).eq
    intro a
    simp [RationalCodes.codingTheorem.2.1,one_div,inv_pow]
  have he : C D.more (fun a => truth (point T (a.1.1 0) a.2 = point T (a.1.1 1) a.2)) :=
    eqTest (pointC T ht u.lift (C.last D)) (pointC T ht v.lift (C.last D))
  have b := (u.map length_pr).bin (v.map length_pr) Primrec.nat_add
  have ok := h0.and (b.existsLt (P := fun a n => point T (a.1 0) n ≠ point T (a.1 1) n ∧ ¬ R ((1/2)^n) (rat (a.1 2))) (he.not.and hn.not)).not
  obtain ⟨e,ha⟩ := ok.program
  refine ⟨e,fun a x => ?_⟩
  change truth (R (dist (point T (a 0)) (point T (a 1))) (rat (a 2))) ∈ Oracle.phi e (inputOracle none x) (num a)
  rw [compareDist T R down]
  exact ha (a,x)

lemma recursive (ht : RecursiveTree none T) : Presented.Recursive none (data T) := by
  obtain ⟨_,_,_,_,_,_,_,le,lt,_⟩ := RationalCodes.arithmeticTheorem
  constructor
  · apply comparison T ht (· < ·) (fun h g => h.trans_lt g)
    simpa using lt
  · apply comparison T ht (· ≤ ·) (fun h g => h.trans g)
    simpa using le


lemma singletonHyp {y : Baire} (h : y ∈ C05_05.HYP none) :
    Sigma11 none (reals {y}) := by
  have u := (ThinSections.graphDelta h).1
  let f : Numbers 1 → Reals 1 → Numbers 2 := fun a x => ![a 0,x 0 (a 0)]
  have hf : C (ctx none 1 1) (fun a => num (f a.1 a.2)) := by
    have j := (headTail none 0 1).1
    apply (j.pair ((parts none 1 1 0).atIndex j)).eq
    intro a
    simp [f,num,List.ofFn_succ,tupleT]
  have s := mapSigma u f (fun _ _ => Fin.elim0) hf
    (combine fun j => Fin.elim0 j)
  apply C05_02.sigmaEq (((C05_01.numbers none _).1 s).2)
  intro a x
  change (∀ i, y i = x 0 i) ↔ x 0 = y
  exact ⟨fun e => (funext e).symm,fun e => congrFun e.symm⟩

lemma project {P : Lightface.Relation 0 1} {G : Lightface.Relation 0 2}
    (hp : Sigma11 none P) (hg : Sigma11 none G) :
    Sigma11 (m := 0) (r := 1) none (fun _ x =>
      ∃ y, P Fin.elim0 (fun _ => y) ∧ G Fin.elim0 ![y,x 0]) := by
  have p := mapSigma (m := 0) (r := 2) hp (fun a _ => a) (fun _ x _ => x 0)
    (C.input _) (combine fun _ => parts none 0 2 0)
  apply C05_02.sigmaEq (C05_01.projection none _ ((C05_01.finite none _ _ p hg).1))
  intro a x
  have ea : a = Fin.elim0 := Subsingleton.elim _ _
  subst a
  apply exists_congr
  intro y
  have e : (Fin.cons y x : Reals 2) = ![y,x 0] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  rfl

lemma swap {G : Lightface.Relation 0 2} (hg : Sigma11 none G) :
    Sigma11 (m := 0) (r := 2) none (fun a x => G a ![x 1,x 0]) := by
  apply mapSigma hg (fun a _ => a) (fun _ x => ![x 1,x 0]) (C.input _)
  apply combine
  intro j
  fin_cases j
  · exact parts none 0 2 1
  · exact parts none 0 2 0

lemma stoppedSigma (ht : RecursiveTree none T) :
    Presented.Sigma11 none (data T) {x | ∃ n, x.val n = 0} := by
  have ar : A (m := 0) (r := 1) none (fun a => ∃ n, point T (a.2 0 n) n = 0) := by
    apply exA
    apply atomA
    exact eqTest (pointC T ht ((parts none 1 1 0).atIndex hdHead) hdHead) (.const _ 0)
  refine ⟨_,sigmaArith ar,?_⟩
  intro x
  exact exists_congr fun n => by rw [← digit T x n]

lemma centerSigma (ht : RecursiveTree none T) (i : ℕ) :
    Presented.Sigma11 none (data T) {(data T).centers i} := by
  have ar : A (m := 0) (r := 1) none
      (fun a => ∀ n, point T (a.2 0 n) n = point T i n) := by
    apply allA
    apply atomA
    exact eqTest (pointC T ht ((parts none 1 1 0).atIndex hdHead) hdHead)
      (pointC T ht (.const _ i) hdHead)
  refine ⟨_,sigmaArith ar,?_⟩
  intro x
  change x = (data T).centers i ↔ ∀ n, point T (Presented.canonical (data T) x n) n = point T i n
  simp only [digit]
  exact ⟨fun e => congrFun (congrArg Subtype.val e),fun e => Subtype.ext (funext e)⟩


variable {T} {e : carrier T ≃ Baire} {G : Lightface.Relation 0 2}

lemma imageSigma (ht : RecursiveTree none T) (hg : Sigma11 none G)
    (he : ∀ x y, G Fin.elim0 ![y, Presented.canonical (data T) x] ↔ e x = y)
    {S : Set (carrier T)} (hs : Presented.Sigma11 none (data T) S) :
    Sigma11 none (reals (e '' S)) := by
  have hi := (sigmaImage (D := data T) (.inl (recursive T ht)) .canon S).mp hs
  apply C05_02.sigmaEq (project hi (swap hg))
  intro a x
  constructor
  · rintro ⟨p,⟨b,hb,hp⟩,h⟩
    change Presented.canonical (data T) b = p at hp
    subst p
    exact ⟨b,hb,(he b _).mp h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_,⟨b,hb,rfl⟩,(he b _).mpr h⟩

/- Even an analytic graph would make HYP the analytic image of the
   stopped points. Project only valid canonical codes in imageSigma. -/
lemma obstruction (ht : RecursiveTree none T)
    (bad : ∀ x ∈ body T, x ∉ C05_05.HYP none)
    (hg : Sigma11 none G)
    (he : ∀ x y, G Fin.elim0 ![y, Presented.canonical (data T) x] ↔ e x = y) : False := by
  apply HypDiagonal.nonanalytic
  apply C05_02.sigmaEq (imageSigma ht hg he (stoppedSigma T ht))
  intro a x
  constructor
  · rintro ⟨b,⟨k,hk⟩,hb⟩
    obtain ⟨i,hi⟩ := stopped T b k hk
    have eq : (data T).centers i = b := Subtype.ext hi
    have h := imageSigma ht hg he (centerSigma T ht i)
    exact C05_08.countable none _ h ((Set.countable_singleton _).image e) ⟨b,eq.symm,hb⟩
  · intro hy
    let b := e.symm (x 0)
    have eb : e b = x 0 := e.apply_symm_apply _
    have hs : Presented.Sigma11 none (data T) {b} := by
      refine ⟨_,project (singletonHyp hy) hg,?_⟩
      intro c
      constructor
      · rintro (rfl : c = b)
        exact ⟨_,rfl,(he _ _).mpr eb⟩
      · rintro ⟨y,(rfl : y = x 0),h⟩
        exact e.injective (((he c _).mp h).trans eb.symm)
    have hp := ThinSections.countable none (data T) (.inl (recursive T ht)) _
      hs (Set.countable_singleton _) b rfl
    refine ⟨b,?_,eb⟩
    change ∃ n, b.val n = 0
    by_contra! hn
    exact bad _ (path T b hn) (hypBranch T ht b hp)

theorem result : Expected.result.{u} := by
  obtain ⟨T,ht,hn,hb⟩ := C05_06.kleeneTree none
  refine ⟨EffectivePerfect.isomorphism,carrier T,inferInstance,data T,recursive T ht,large T hn,?_⟩
  rintro ⟨e,G,hg,he⟩
  exact obstruction ht hb hg.1 he

end
end PC2D1.FND06.D03_10
