import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_11

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMProjection RMTrees
open RMAnalyticTree RMLogic.Derivation
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Indices
variable {T : Theory} (W : Full T)
local notation "V" => W.toWorld

theorem universal (a : Formula) (i : Nat) (τ : Nat → Nat) (r : Env V) :
    Sat V (.allSet i a) τ r ↔ ∀ j, Sat V a (update τ i j) r := by
  let k := Formula.binder i ((a.fs.erase i).image τ)
  have outside (z) (hz : z ∈ a.fs) (h : z ≠ i) : τ z ≠ k := by
    have t : τ z ∈ (a.fs.erase i).image τ := Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩,rfl⟩
    unfold k Formula.binder
    split
    · exact (freshGt _ _ t).ne
    · exact fun e => by subst_vars; grind
  change S _ _ (.allSet k (a.subst v (update τ i k))) ↔ _
  rw [sSets]
  apply forall_congr'
  intro j
  have eq : ((a.subst v (update τ i k)).instSet k j).Alpha (a.subst v (update τ i j)) := by
    refine Eq.trans (substComp ..) (substCongr _ _ _ _ _ _ rfl (by intros; rfl) ?_)
    intro z hz
    by_cases e : z = i <;> simp [e]
    exact update_of_ne (outside z hz e) _ _
  exact W.alpha (substCongr _ _ _ _ _ _ eq (by intros; rfl) (by intros; rfl))

variable {w : World}
theorem negS (a : Formula) (τ : Nat → Nat) (r : Env w) :
    Sat w a.neg τ r ↔ ¬ Sat w a τ r := sNeg ..

theorem existsS (a : Formula) (i : Nat) (τ : Nat → Nat) (r : Env V) :
    Sat V (.exSet i a) τ r ↔ ∃ j, Sat V a (update τ i j) r := by
  simp only [Formula.exSet,negS,universal W,not_forall,not_not]

def axiomBody := Formula.allSet 0 (.imp treeFamily (collectSet 0 3 noBranch))

theorem forward : provesScheme Pi11CA0 wellFoundedIndices := by
  intro s h
  have e : s = close axiomBody := h
  rw [e]
  apply closeD
  refine ⟨.genSet 0 (RMLogic.specializeClosure (a := .imp treeFamily (collectSet 0 3 noBranch))
    (viaFull Set.subset_union_left ?_)).some⟩
  intro U r
  rw [sImp]
  intro _
  apply (sCollect U r 0 3 noBranch (by decide)).mpr
  apply ofScheme U (C := Coanalytic) Set.subset_union_right
  exact Or.inr ⟨_,⟨[1,2],.conj sectionEq (path 1 2),by repeat' constructor,rfl⟩,rfl⟩

local notation "M" => World.Num w
def Tree (A : M → Prop) :=
  ∀ z, A z → ∃ l b d, z = code l b d ∧ Canon l b d ∧
    ∀ i, i ≤ l → ∃ u t, (Canon i u t ∧ A (code i u t)) ∧ Agree i b d u t

def Branch (A : M → Prop) (g : Nat) :=
  (∀ x, ∃ y, edge w g x y ∧ ∀ z, edge w g x z → z = y) ∧
    ∀ l, ∃ b d, (Canon l b d ∧ A (code l b d)) ∧
      ∀ i, i < l → edge w g i (entry w b d i)

theorem treeS (r : Env w) (τ : Nat → Nat) (i : Nat) :
    Sat w (tree i) τ r ↔ Tree (belongs w (τ i)) := satTree ..
theorem pathS (r : Env w) (τ : Nat → Nat) (i g : Nat) :
    Sat w (path i g) τ r ↔ Branch (belongs w (τ i)) (τ g) := satPath ..

theorem useIndices (h : wellFoundedIndices ⊆ T) (r : Env V)
    (A : W.Num → W.Num → Prop) (j : Nat)
    (family : ∀ n m, belongs V j (pairN V n m) ↔ A n m)
    (cols : ∀ n, Has V (A n) ∧ Tree (A n)) :
    Has V (fun n => ¬ ∃ g, Branch (A n) g) := by
  have d : Derives T axiomBody := RMLogic.specializeClosure ⟨.premise _ (h (Set.mem_singleton _))⟩
  have p : S V r axiomBody := W.valid (RMLogic.parameters _ _ d)
  rw [← satFixed (τ := id) r (fun _ _ => rfl),axiomBody,universal W] at p
  specialize p j
  simp [treeFamily,collectSet,noBranch,sectionEq,satImp,satAll,existsS W,satAnd,satIff,
    satMem,column,pairMem,ep,treeS,pathS,negS,family] at p
  have eq (n : W.Num) (t : Nat) (e : ∀ z, belongs V t z ↔ A n z) :
      belongs V t = A n := funext fun z => propext (e z)
  obtain ⟨k,hk⟩ := p (by
    intro n
    obtain ⟨⟨t,ht⟩,tr⟩ := cols n
    exact ⟨t,ht,by rw [eq n t ht]; exact tr⟩)
  refine ⟨k,fun n => (hk n).trans ?_⟩
  constructor
  · rintro q ⟨g,b⟩
    obtain ⟨t,ht⟩ := (cols n).1
    exact q t ht g (by rw [eq n t ht]; exact b)
  intro q t ht g b
  rw [eq n t ht] at b
  exact q ⟨g,b⟩

theorem pairMono {a b c d : M} (h : a ≤ c) (k : b ≤ d) :
    pairN w a b ≤ pairN w c d := by
  have s := add_le_add h k
  exact add_le_add_left (add_le_add (mul_le_mul s s (w.nn _) (w.nn _)) h) _

theorem constEntry (j i : M) : entry w j j i = j :=
  ((entryIff ..).mp ⟨0,by simp,w.mdLarge i j⟩).symm

theorem constCanon (j l : M) (h : l = 0 → j = 0) : Canon l j j := by
  intro u t a
  apply pairMono le_rfl
  apply pairMono
  · by_cases e : l = 0
    · rw [h e]; exact w.nn _
    have q := a 0 (lt_of_le_of_ne (w.nn l) (Ne.symm e))
    rw [constEntry] at q
    rw [q]; exact (remEntry ..).le
  · by_cases e : l = 0
    · rw [h e]; exact w.nn _
    have q := a 0 (lt_of_le_of_ne (w.nn l) (Ne.symm e))
    rw [constEntry] at q
    have k := (remEntry w u t 0).lt
    rw [World.md,zero_add,one_mul,add_comm,← w.discrete,← q] at k
    exact le_of_add_le_add_right k

/-- The empty record and the constant strings labelled by preimages. -/
def ray (n z : M) := ∃ l j : M, z = code l j j ∧
  ((l = 0 ∧ j = 0) ∨ (l ≠ 0 ∧ edge w 0 j n))

def testRay := boundedEx false 2 (v 1) (boundedEx false 3 (v 1)
  (.conj (.equal (v 1) (recordCode (v 2) (v 3) (v 3)))
    (.disj (.conj (.equal (v 2) Arithmetic.zero) (.equal (v 3) Arithmetic.zero))
      (.conj (Formula.equal (v 2) Arithmetic.zero).neg (graphAt 0 (v 3) (v 0))))))

theorem rayD : Delta0 testRay :=
  boundD (by decide) (boundD (by decide) (dc (.equal ..)
    (.imp (.neg (dc (.equal ..) (.equal ..))) (dc (.neg (.equal ..)) (.mem ..)))))

theorem rayS (r : Env w) : S w r testRay ↔ ray (r 0) (r 1) := by
  simp [testRay,RMProjection.sBound _ _ 2 1 _ (by decide),
    RMProjection.sBound _ _ 3 1 _ (by decide),sAnd,sOr,sEq,sNeg,sMem,recordCode,graphAt,pairMem,ep]
  constructor
  · rintro ⟨l,_,j,_,e,q⟩
    exact ⟨l,j,e,q⟩
  rintro ⟨l,j,e,q⟩
  have h := pBound w l (pairN w j j)
  exact ⟨l,h.1.trans_eq e.symm,j,((pBound w j j).1.trans h.2).trans_eq e.symm,e,q⟩

theorem rayTree (n : M) : Tree (ray n) := by
  rintro z ⟨l,j,rfl,p⟩
  refine ⟨l,j,j,rfl,constCanon _ _ (by tauto),?_⟩
  intro i hi
  by_cases e : i = 0
  · subst i
    exact ⟨0,0,⟨constCanon _ _ (fun _ => rfl),0,0,rfl,.inl ⟨rfl,rfl⟩⟩,
      fun x hx => ((w.nn x).not_gt hx).elim⟩
  have ne : l ≠ 0 := fun f => e (le_antisymm (hi.trans_eq f) (w.nn _))
  exact ⟨j,j,⟨constCanon _ _ (fun f => (e f).elim),i,j,rfl,
    .inr ⟨e,(p.resolve_left (fun h => ne h.1)).2⟩⟩,fun _ _ => rfl⟩

theorem rayBranch (r : Env V) (n : W.Num) :
    (∃ g, Branch (ray n) g) ↔ ∃ j, edge V 0 j n := by
  constructor
  · rintro ⟨g,_,levels⟩
    obtain ⟨b,d,⟨_,l,j,e,p⟩,_⟩ := levels 1
    have eq := (pInj V e).1
    exact ⟨j,(p.resolve_left (fun h => one_ne_zero (eq.trans h.1))).2⟩
  rintro ⟨j,hj⟩
  obtain ⟨g,hg⟩ := paired V (boundedCA W) (.equal (v 1) (v 2)) (.equal ..)
    0 1 (by decide) (update r 2 j)
  simp [sEq] at hg
  refine ⟨g,fun x => ⟨j,(hg x j).mpr rfl,fun z => (hg x z).mp⟩,?_⟩
  intro l
  by_cases e : l = 0
  · subst l
    exact ⟨0,0,⟨constCanon _ _ (fun _ => rfl),0,0,rfl,.inl ⟨rfl,rfl⟩⟩,
      fun i hi => ((W.nn i).not_gt hi).elim⟩
  exact ⟨j,j,⟨constCanon _ _ (fun f => (e f).elim),l,j,rfl,.inr ⟨e,hj⟩⟩,
    fun i _ => (hg i _).mpr (constEntry ..)⟩

abbrev Base := RCA0 ∪ wellFoundedIndices

theorem recover : provesScheme Base ranges := by
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull Set.subset_union_left
  intro U r
  rw [sImp]
  intro _
  obtain ⟨j,hj⟩ := paired U.toWorld (boundedCA U) testRay rayD 0 1 (by decide) r
  simp [rayS] at hj
  have cols (n : U.Num) : Has U.toWorld (ray n) ∧ Tree (ray n) := by
    refine ⟨moveHas _ (boundedCA U _ rayD 1 (update r 0 n)) ?_,rayTree n⟩
    intro z
    simp [rayS]
  obtain ⟨k,hk⟩ := useIndices U Set.subset_union_right r ray j hj cols
  apply (sCollect U r 1 1 (.ex 0 (graphAt 0 (v 0) (v 1)))
    (by simp [Formula.ex,graphAt,pairMem,Formula.fs])).mpr
  apply moveHas U.toWorld (boundedCA U (Formula.mem (v 1) k).neg (.neg (.mem ..)) 1 r)
  intro n
  simp [sNeg,sMem,hk,rayBranch U r,sEx,graphAt,pairMem,ep,edge]

theorem arithmetic : provesScheme Base ACA0 := by
  have ca : provesScheme Base arithmeticComprehension :=
    RMLogic.transfer Set.subset_union_left recover rangesAndJumps.1.2
  rintro s (h|h)
  · exact ⟨.premise s (.inl h)⟩
  exact ca s h

theorem complement (U : Full Base) (a : Formula) (ha : Analytic a) (x : Nat)
    (r : Env U.toWorld) :
    Has U.toWorld (fun n => ¬ S U.toWorld (update r x n) a) := by
  have d := RMLogic.compose arithmetic (RMLogic.specializeClosure (treesForAnalytic x a ha))
  have p : S U.toWorld r (representation x a) := U.valid (RMLogic.parameters _ _ d)
  rw [← satFixed (τ := id) r (fun _ _ => rfl)] at p
  unfold representation at p
  rw [existsS U] at p
  obtain ⟨j,hj⟩ := p
  rw [satAll] at hj
  let A := fun n z => belongs U.toWorld j (pairN U.toWorld n z)
  have each (n : U.Num) : (Has U.toWorld (A n) ∧ Tree (A n)) ∧
      (S U.toWorld (update r x n) a ↔ ∃ g, Branch (A n) g) := by
    obtain ⟨t,ht⟩ := (existsS U ..).mp (hj n)
    rw [satAnd,satAnd,satAnd,satIff,existsS U] at ht
    obtain ⟨col,tr,_,iff⟩ := ht
    have hc : ∀ z, belongs U.toWorld t z ↔ A n z := by
      simpa [A,satAll,satIff,satMem,column,pairMem,ep] using col
    have he : belongs U.toWorld t = A n := funext fun z => propext (hc z)
    rw [treeS,update_self,he] at tr
    refine ⟨⟨⟨t,hc⟩,tr⟩,?_⟩
    rw [satFixed] at iff
    · simpa [pathS,he] using iff
    intro i hi
    have l := freshGt _ _ hi
    simp [l.ne,show i ≠ fresh a.fs + 1 by omega]
  apply moveHas _ (useIndices U Set.subset_union_right r A j (fun _ _ => Iff.rfl)
    (fun n => (each n).1))
  intro n
  exact not_congr (each n).2.symm

theorem dual (us : List Nat) (a : Formula) (τ : Nat → Nat) (r : Env V) :
    Sat V (us.foldr Formula.allSet a) τ r ↔
      ¬ Sat V (us.foldr Formula.exSet a.neg) τ r := by
  induction us generalizing τ with
  | nil => simp [negS]
  | cons i us ih =>
    simp only [List.foldr,universal W,existsS W,not_exists,ih]

theorem backward : provesScheme Base coanalyticComprehension := by
  apply toScheme Set.subset_union_left
  intro U a ha x r
  rcases ha with ⟨us,b,hb,rfl⟩ | ⟨b,hb,rfl⟩
  · apply moveHas _ (complement U _ ⟨us,b.neg,hb,rfl⟩ x r)
    intro n
    have h := dual U us b id (update r x n)
    simpa only [satFixed (τ := id) _ (fun _ _ => rfl)] using h.symm
  apply moveHas _ (complement U b hb x r)
  intro n
  exact (sNeg ..).symm

end Indices

theorem comprehensionFromIndices : Expected.comprehensionFromIndices :=
  ⟨Indices.forward,Indices.backward⟩

end
end PC2D1.FND05.D03
