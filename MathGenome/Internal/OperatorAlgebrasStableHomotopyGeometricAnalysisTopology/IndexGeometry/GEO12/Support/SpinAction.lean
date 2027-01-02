import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus

noncomputable section
namespace IndexGeometry.GEO12.SpinAction
open Spin Matrix
open scoped Matrix
variable {n : ℕ}

private def flipAt {m : ℕ} (k : Fin m) (J : Finset (Fin m)) :=
  if k ∈ J then J.erase k else insert k J

private def signAt {m : ℕ} (k : Fin m) (J : Finset (Fin m)) : ℂ :=
  (-1 : ℂ) ^ (J.filter (· < k)).card

section
variable {m : ℕ} (k l : Fin m) (J : Finset (Fin m))

private lemma memFlip : l ∈ flipAt k J ↔ if l = k then l ∉ J else l ∈ J := by
  by_cases h : k ∈ J <;> by_cases e : l = k <;> simp [flipAt,h,e]

private lemma twice : flipAt k (flipAt k J) = J := by
  ext l
  simp only [memFlip]
  split <;> simp

private lemma flips : flipAt k (flipAt l J) = flipAt l (flipAt k J) := by
  ext i
  simp only [memFlip]
  split_ifs <;> simp

private lemma signInsert (h : l ∉ J) :
    signAt k (insert l J) = if l < k then -signAt k J else signAt k J := by
  have hh : l ∉ J.filter (· < k) := by simp [h]
  by_cases e : l < k <;>
    simp [signAt, Finset.filter_insert,e,Finset.card_insert_of_notMem hh,pow_succ]

private lemma signFlip :
    signAt k (flipAt l J) = if l < k then -signAt k J else signAt k J := by
  unfold flipAt
  split
  · rename_i h
    have a := signInsert k l (J.erase l) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h] at a
    rw [a]
    split <;> simp
  · exact signInsert _ _ _ ‹_›

private lemma signSquare : signAt k J * signAt k J = 1 := by
  unfold signAt
  rw [← mul_pow]
  simp

private def coeff (i : ℕ) : ℂ :=
  (if i % 2 = 0 then (if k ∈ J then -1 else 1) else Complex.I) * signAt k J

end

private lemma entry (i : ℕ) (k : Fin (n/2)) (h : i / 2 = k.val) (I J : Word n) :
    paired n i I J = if I = flipAt k J then coeff k J i else 0 := by
  have e : k ∉ I ∧ J = insert k I ↔ k ∈ J ∧ I = J.erase k := by
    constructor
    · rintro ⟨a,rfl⟩
      simp [a]
    · rintro ⟨a,rfl⟩
      simp [a]
  have s : signAt k (J.erase k) = signAt k J := by
    by_cases a : k ∈ J
    · simpa [flipAt,a] using signFlip k k J
    · rw [Finset.erase_eq_of_notMem a]
  simp only [paired,h,creation,dite_eq_left k.isLt,Fin.eta]
  unfold signAt at s
  split <;> rename_i d <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply,
      Matrix.of_apply,e,coeff,signAt,flipAt,d] <;>
    by_cases a : k ∈ J
  all_goals
    first
    | (guard_hyp a : k ∈ J; by_cases b : I = J.erase k <;> simp [a,b,s])
    | (by_cases b : I = insert k J <;> simp only [a,not_false_eq_true,b,and_true,
         true_and,false_and, ite_true,ite_false] <;> simp)

private lemma productEntry (i j : ℕ) (k l : Fin (n/2))
    (hi : i / 2 = k.val) (hj : j / 2 = l.val) (I J : Word n) :
    (paired n i * paired n j) I J =
    if I = flipAt k (flipAt l J) then coeff k (flipAt l J) i * coeff l J j else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (flipAt l J)]
  · rw [entry i k hi,entry j l hj, ite_eq_left rfl,ite_mul,zero_mul]
  · intro b _ hb
    rw [entry j l hj,ite_eq_right hb,mul_zero]
  · simp

theorem pairedSquare (i : ℕ) (hi : i < 2*(n/2)) :
    paired n i * paired n i = -1 := by
  let k : Fin (n/2) := ⟨i/2, by omega⟩
  ext I J
  rw [productEntry i i k k rfl rfl, twice, Matrix.neg_apply,Matrix.one_apply]
  by_cases e : I = J
  · simp only [e,ite_true,coeff,signFlip,lt_self_iff_false,ite_false,memFlip]
    rw [mul_mul_mul_comm, signSquare, mul_one]
    by_cases a : k ∈ J <;> by_cases b : i % 2 = 0 <;> simp [a,b,Complex.I_mul_I]
  · simp [e]

private lemma coeffAnti {m : ℕ} (i j : ℕ) (k l : Fin m)
    (hi : i / 2 = k.val) (hj : j / 2 = l.val) (hne : i ≠ j) (J : Finset (Fin m)) :
    coeff k (flipAt l J) i * coeff l J j = -(coeff l (flipAt k J) j * coeff k J i) := by
  simp only [coeff,memFlip,signFlip]
  rcases lt_trichotomy k l with e|e|e
  · simp only [e,not_lt_of_ge e.le,e.ne,e.ne',ite_false,ite_true]
    ring
  · subst l
    rcases (show i % 2 = 0 ∧ j % 2 ≠ 0 ∨ i % 2 ≠ 0 ∧ j % 2 = 0 by omega) with
      ⟨a,b⟩|⟨a,b⟩ <;> by_cases h : k ∈ J <;> simp [h,a,b] <;> ring
  · simp only [e,not_lt_of_ge e.le,e.ne,e.ne',ite_false,ite_true]
    ring

theorem pairedAnti (i j : ℕ) (hi : i < 2*(n/2)) (hj : j < 2*(n/2)) (hne : i ≠ j) :
    paired n i * paired n j = -(paired n j * paired n i) := by
  let k : Fin (n/2) := ⟨i/2, by omega⟩
  let l : Fin (n/2) := ⟨j/2, by omega⟩
  ext I J
  rw [productEntry i j k l rfl rfl,Matrix.neg_apply,productEntry j i l k rfl rfl,
    flips k l,coeffAnti i j k l rfl rfl hne]
  split <;> simp

theorem pairedSkew (n i : ℕ) : (paired n i)ᴴ = -paired n i := by
  unfold paired
  split <;> simp [sub_eq_add_neg,add_comm]

private def vol (n r : ℕ) : Mat n :=
  Complex.I ^ r • ((List.range (2*r)).map (paired n)).prod

private def block (n r : ℕ) : Mat n :=
  Complex.I • (paired n (2*r) * paired n (2*r+1))

private lemma volSucc (n r : ℕ) : vol n (r+1) = vol n r * block n r := by
  simp [vol,block,Nat.mul_succ,List.range_succ,pow_succ,smul_smul,mul_comm Complex.I]

private lemma blockProps (r : ℕ) (h : r < n/2) :
    (block n r)ᴴ = block n r ∧ block n r * block n r = 1 := by
  have e := pairedAnti (n:=n) (2*r+1) (2*r) (by omega) (by omega) (by omega)
  unfold block
  constructor
  · simp [pairedSkew,e]
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,
      mul_assoc,← mul_assoc (paired n (2*r+1)),e,neg_mul,mul_assoc,
      pairedSquare _ (by omega)]
    simp [pairedSquare (n:=n) (2*r) (by omega)]

private lemma blockMove (r i : ℕ) (h : r < n/2) (hi : i < 2*(n/2)) :
    block n r * paired n i =
      if i/2 = r then -(paired n i * block n r) else paired n i * block n r := by
  unfold block
  rw [smul_mul_assoc,mul_smul_comm]
  split
  · rcases (show i = 2*r ∨ i = 2*r+1 by omega) with e|e <;> subst i
    · rw [mul_assoc,pairedAnti (2*r+1) (2*r) (by omega) (by omega) (by omega),
        mul_neg,smul_neg]
    · rw [← mul_assoc (paired n (2*r+1)),
        pairedAnti (2*r+1) (2*r) (by omega) (by omega) (by omega),
        neg_mul,smul_neg,neg_neg]
  · rw [mul_assoc,pairedAnti (2*r+1) i (by omega) hi (by omega),mul_neg,← mul_assoc,
      pairedAnti (2*r) i (by omega) hi (by omega),neg_mul,neg_neg,mul_assoc]

private lemma volMove (r i : ℕ) (h : r ≤ n/2) (hi : i < 2*(n/2)) :
    vol n r * paired n i =
      if i/2 < r then -(paired n i * vol n r) else paired n i * vol n r := by
  induction r with
  | zero => simp [vol]
  | succ r ih =>
    rw [volSucc,mul_assoc,blockMove r i h hi]
    split <;> simp only [mul_neg,← mul_assoc,ih (by omega)]
    all_goals split_ifs <;> first | rfl | omega | simp [neg_mul]

private lemma volProps (r : ℕ) (h : r ≤ n/2) :
    (vol n r)ᴴ = vol n r ∧ vol n r * vol n r = 1 := by
  induction r with
  | zero => simp [vol]
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := blockProps (n:=n) r h
    have e : vol n r * block n r = block n r * vol n r := by
      unfold block
      rw [mul_smul_comm,smul_mul_assoc,← mul_assoc,volMove r _ (by omega) (by omega),
        ite_eq_right (by omega),mul_assoc,volMove r _ (by omega) (by omega),
        ite_eq_right (by omega),mul_assoc]
    rw [volSucc]
    constructor
    · rw [conjTranspose_mul,c,a,e]
    · rw [e, mul_assoc,← mul_assoc (vol n r),e,mul_assoc,b,mul_one,d]

theorem volumeProps (n : ℕ) :
    (volumeMatrix n)ᴴ = volumeMatrix n ∧ volumeMatrix n * volumeMatrix n = 1 :=
  volProps (n:=n) (n/2) le_rfl

theorem volumeAnti (i : ℕ) (h : i < 2*(n/2)) :
    volumeMatrix n * paired n i = -(paired n i * volumeMatrix n) := by
  exact (volMove (n/2) i le_rfl h).trans (ite_eq_left (by omega))

theorem generatorSkew (i : Fin n) : (generator n i)ᴴ = -generator n i := by
  unfold generator
  split
  · exact pairedSkew _ _
  · simp [(volumeProps n).1]

theorem generatorSquare (i : Fin n) : generator n i * generator n i = -1 := by
  unfold generator
  split
  · exact pairedSquare _ ‹_›
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,(volumeProps n).2]
    simp

theorem generatorAnti (i j : Fin n) (h : i ≠ j) :
    generator n i * generator n j = -(generator n j * generator n i) := by
  unfold generator
  split_ifs with a b c
  · exact pairedAnti _ _ a b (by omega)
  · rw [mul_smul_comm,smul_mul_assoc,volumeAnti _ a,smul_neg,neg_neg]
  · rw [smul_mul_assoc,mul_smul_comm,volumeAnti _ c,smul_neg]
  · omega

theorem volume : Specs.IndexGeometry.GEO12.SpinAction.volume := by
  intro n hn
  refine ⟨(volumeProps n).1,(volumeProps n).2,?_⟩
  intro v
  obtain ⟨m,hm⟩ := hn
  unfold vectorMatrix
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val < 2*(n/2) := by omega
  rw [generator,ite_eq_left h,mul_smul_comm,smul_mul_assoc,volumeAnti _ h,smul_neg]

theorem generatorCAR (i j : Fin n) :
    generator n i * generator n j + generator n j * generator n i =
      if i = j then (-2 : ℂ) • (1 : Mat n) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,generatorSquare,neg_smul,two_smul]
    abel
  · rw [ite_eq_right h,generatorAnti i j h,neg_add_cancel]

theorem commutator : Specs.IndexGeometry.GEO12.SpinAction.commutator := by
  intro n i j k
  calc
    _ = generator n i * (generator n j * generator n k + generator n k * generator n j) -
        (generator n i * generator n k + generator n k * generator n i) * generator n j := by
      rw [mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc]
      abel
    _ = _ := by
      rw [generatorCAR,generatorCAR]
      split_ifs <;> simp [smul_sub]
      abel

theorem clifford : Specs.IndexGeometry.GEO12.SpinAction.clifford := by
  intro n v w
  constructor
  · unfold vectorMatrix
    simp [Matrix.conjTranspose_sum,generatorSkew,Finset.sum_neg_distrib]
  · unfold vectorMatrix
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Complex.ofReal_sum,
      Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_eq_single i]
    · rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
        smul_smul,smul_smul,mul_comm (w i : ℂ),← smul_add,generatorCAR,ite_eq_left rfl,
        smul_smul,Complex.ofReal_mul,mul_comm _ (-2:ℂ)]
    · intro j _ h
      rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
        smul_smul,smul_smul,mul_comm (w j : ℂ),← smul_add,generatorCAR,
        ite_eq_right (Ne.symm h),smul_zero]
    · simp

theorem vectorSquare (v : Fin n → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    vectorMatrix v * vectorMatrix v = -1 := by
  have e := (clifford v v).2
  simp only [← sq,h,Complex.ofReal_one,mul_one,neg_smul,two_smul] at e
  ext i j
  have a := congrArg (fun M : Mat n => M i j) e
  simp only [Matrix.add_apply,Matrix.neg_apply] at a ⊢
  rw [pow_two] at a
  linear_combination a / 2

theorem reflectVector (v w : Fin n → ℝ) :
    vectorMatrix ((reflection v).mulVec w) =
    vectorMatrix w - ((2:ℂ) * ↑(∑ i, v i * w i)) • vectorMatrix v := by
  unfold reflection vectorMatrix
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply,Complex.ofReal_sub,sub_smul,smul_smul]
  congr 2
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,mul_assoc,← Finset.mul_sum,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem reflectAnti (v w : Fin n → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    vectorMatrix v * vectorMatrix w =
      -(vectorMatrix ((reflection v).mulVec w) * vectorMatrix v) := by
  rw [reflectVector,sub_mul,smul_mul_assoc,vectorSquare v h,smul_neg,sub_neg_eq_add]
  have a := (clifford v w).2
  rw [neg_mul,neg_smul] at a
  rw [eq_sub_iff_add_eq.mpr a]
  abel

private def isU (A : Mat n) := Aᴴ * A = 1 ∧ A * Aᴴ = 1

private lemma isU.mul {A B : Mat n} (a : isU A) (b : isU B) : isU (A*B) := by
  unfold isU
  rw [conjTranspose_mul,mul_assoc,← mul_assoc Aᴴ,a.1,one_mul,b.1,
    mul_assoc,← mul_assoc B,b.2,one_mul,a.2]
  exact ⟨rfl,rfl⟩

private lemma unitVector (v : Fin n → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    isU (vectorMatrix v) := by
  unfold isU
  rw [(clifford v v).1,neg_mul,mul_neg,vectorSquare v h,neg_neg]
  exact ⟨rfl,rfl⟩

theorem representation : Specs.IndexGeometry.GEO12.SpinAction.representation := by
  intro n R A h
  induction h with
  | one => simp
  | central => simp
  | @step R A v w hv hw _ ih =>
    have u := ((unitVector v hv).mul (unitVector w hw)).mul (B:=A) ⟨ih.1,ih.2.1⟩
    refine ⟨u.1,u.2,?_,?_⟩
    · intro x
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,mul_assoc,ih.2.2.1,
        ← mul_assoc,mul_assoc _ (vectorMatrix w),reflectAnti w _ hw,mul_neg,
        ← mul_assoc,reflectAnti v _ hv,neg_mul]
      simp only [neg_mul,neg_neg,mul_assoc]
    · intro hn
      have a := (volume n hn).2.2
      rw [mul_assoc,ih.2.2.2 hn,← mul_assoc,mul_assoc _ (vectorMatrix w),
        show vectorMatrix w * volumeMatrix n = -(volumeMatrix n * vectorMatrix w) from
          neg_eq_iff_eq_neg.mp (a w).symm,
        mul_neg,← mul_assoc,show vectorMatrix v * volumeMatrix n =
          -(volumeMatrix n * vectorMatrix v) from neg_eq_iff_eq_neg.mp (a v).symm,
        neg_mul]
      simp only [neg_mul,neg_neg,mul_assoc]

variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {b : Bool}
  (P : FrameLift g o b)

open scoped Classical in
def chartSpin (a x : M) : Spinor M.dim ≃ₗ[ℂ] Spinor M.dim :=
  if hx : x ∈ P.U a then
    { (P.A a x x).mulVecLin with
      invFun := (P.A x a x).mulVec
      left_inv := fun u => by
        change (P.A x a x).mulVec ((P.A a x x).mulVec u) = u
        rw [Matrix.mulVec_mulVec,
          (P.cocycle x a x x ⟨⟨P.covers x,hx⟩,P.covers x⟩).1,
          (P.identity x x (P.covers x)).1,Matrix.one_mulVec]
      right_inv := fun u => by
        change (P.A a x x).mulVec ((P.A x a x).mulVec u) = u
        rw [Matrix.mulVec_mulVec,
          (P.cocycle a x a x ⟨⟨hx,P.covers x⟩,hx⟩).1,
          (P.identity a x hx).1,Matrix.one_mulVec] }
  else LinearEquiv.refl ℂ _

theorem chartSpinTransition (a c x : M) (hx : x ∈ P.U a ∩ P.U c) (u : Spinor M.dim) :
    chartSpin P a x u = (P.A a c x).mulVec (chartSpin P c x u) := by
  unfold chartSpin
  rw [dite_eq_left hx.1,dite_eq_left hx.2]
  change (P.A a x x).mulVec u = (P.A a c x).mulVec ((P.A c x x).mulVec u)
  rw [Matrix.mulVec_mulVec,(P.cocycle a c x x ⟨hx,P.covers x⟩).1]

theorem chartSpinSmooth (a c : M) (v : Spinor M.dim) (i : Word M.dim) :
    ScalarOn M (P.U a ∩ P.U c)
      (fun x => chartSpin P a x ((chartSpin P c x).symm v) i) := by
  have h : ScalarOn M (P.U a ∩ P.U c) (fun x => (P.A a c x).mulVec v i) := by
    unfold ScalarOn Matrix.mulVec dotProduct
    refine contMDiffOn_finsetSum (f := fun j x => P.A a c x i j * v j) ?_
    intro j _
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
      (P.smoothA a c i j)).clm_apply contMDiffOn_const
  apply ContMDiffOn.congr h
  intro x hx
  rw [chartSpinTransition P a c x hx,LinearEquiv.apply_symm_apply]

def indexSpin (n : ℕ) := (Fintype.equivFin (Word n)).symm
def reindexSpin (n : ℕ) := LinearEquiv.funCongrLeft ℂ ℂ (indexSpin n)

def spinBundle : SmoothBundle M ℂ where
  rank := Fintype.card (Word M.dim)
  fiber _ := Spinor M.dim
  patch := P.U
  opened := P.opened
  covers := P.covers
  coord a x := (chartSpin P a x).trans (reindexSpin M.dim)
  transition a c v i :=
    chartSpinSmooth P a c ((reindexSpin M.dim).symm v) (indexSpin M.dim i)

def spinCoords : SpinCoordinates (spinBundle P) := chartSpin P

theorem spinAssociated : Associated P (spinCoords P) := by
  refine ⟨chartSpinTransition P,?_⟩
  intro a u c i
  apply ContMDiffOn.mono (chartSpinSmooth P c a u (indexSpin M.dim i))
  exact fun _ h => ⟨h.2,h.1⟩

theorem transitionPair {P : FrameLift g o false} {a c x : M} (hx : x ∈ P.U a ∩ P.U c) :
    SpinPair M.dim ((P.e a x).toMatrix (P.e c x)) (P.A a c x) := by
  obtain ⟨B,z,h,_,hz,e,_⟩ := P.lift a c x hx
  rw [e,hz rfl,one_smul]
  exact h

theorem unitaryDot {A : Mat n} (h : Aᴴ * A = 1) (u v : Spinor n) :
    (A.mulVec u) ⬝ᵥ star (A.mulVec v) = u ⬝ᵥ star v := by
  rw [dotProduct_comm,Matrix.star_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,h,Matrix.vecMul_one,dotProduct_comm]

theorem coordSmooth {U : Set M} {s : ∀ x, (spinBundle P).fiber x}
    (hs : (spinBundle P).SectionOn U s) (a : M) (i : Word M.dim) :
    ScalarOn M (U ∩ P.U a) (fun x => spinCoords P a x (s x) i) := by
  obtain ⟨j,rfl⟩ := (indexSpin M.dim).surjective i
  exact hs a j

section
variable (Q : FrameLift g o false)

def spinForm (x : M) (u v : (spinBundle Q).fiber x) :=
  (spinCoords Q x x u) ⬝ᵥ star (spinCoords Q x x v)

theorem spinForm_chart (a x : M) (hx : x ∈ Q.U a) (u v : (spinBundle Q).fiber x) :
    spinForm Q x u v = (spinCoords Q a x u) ⬝ᵥ star (spinCoords Q a x v) := by
  have e := (spinAssociated Q).1 a x x ⟨hx,Q.covers x⟩
  rw [e u,e v,unitaryDot (representation (transitionPair (P:=Q) (a:=a) (c:=x)
    (x:=x) ⟨hx,Q.covers x⟩)).1]
  rfl

def bundleMetric : (spinBundle Q).Metric where
  h := spinForm Q
  add x u v w := by simp [spinForm,add_dotProduct]
  linear x z v w := by simp [spinForm,smul_dotProduct]
  hermitian x v w := by simp [spinForm,dotProduct,star_sum,mul_comm]
  positive x v hv := by
    have hn : spinCoords Q x x v ≠ 0 := (map_ne_zero_iff _ (spinCoords Q x x).injective).mpr hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    change spinCoords Q x x v i ≠ 0 at hi
    change 0 < Complex.re _
    simp only [spinForm,dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj,
      Complex.re_sum,Complex.ofReal_re]
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  smooth U ho s t hs ht := by
    intro x hx
    have h : ScalarOn M (U ∩ Q.U x) (fun y => spinForm Q y (s y) (t y)) := by
      have h' : ScalarOn M (U ∩ Q.U x) (fun y =>
          spinCoords Q x y (s y) ⬝ᵥ star (spinCoords Q x y (t y))) := by
        refine contMDiffOn_finsetSum (f := fun i y =>
          spinCoords Q x y (s y) i * star (spinCoords Q x y (t y) i)) ?_
        intro i _
        exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
          (coordSmooth Q hs x i)).clm_apply
            (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (coordSmooth Q ht x i))
      exact h'.congr fun y hy => spinForm_chart Q x y hy.2 _ _
    exact (h.contMDiffAt ((ho.inter (Q.opened x)).mem_nhds ⟨hx,Q.covers x⟩)).contMDiffWithinAt

theorem spinMetric : SpinMetric Q (spinCoords Q) (bundleMetric Q) :=
  spinForm_chart Q

end

section
variable (Q : FrameLift g o false)

def bundleAction : Action (spinBundle Q) := fun x =>
  { toFun := fun v => (spinCoords Q x x).symm.toLinearMap.comp
      ((vectorMatrix ⇑((Q.e x x).repr v)).mulVecLin.comp (spinCoords Q x x).toLinearMap)
    map_add' := by
      intro u v
      ext w
      simp [vectorMatrix,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro r v
      ext w
      have e : vectorMatrix ⇑((Q.e x x).repr (r • v)) =
          (r:ℂ) • vectorMatrix ⇑((Q.e x x).repr v) := by
        simp only [vectorMatrix,map_smul,Finsupp.smul_apply,smul_eq_mul,Complex.ofReal_mul,
          Finset.smul_sum,smul_smul]
      change (spinCoords Q x x).symm ((vectorMatrix ⇑((Q.e x x).repr (r • v))).mulVec
        (spinCoords Q x x w)) = r • (spinCoords Q x x).symm _
      rw [e,Matrix.smul_mulVec,map_smul,Complex.coe_smul]
      rfl }

theorem actionInFrame (a x : M) (hx : x ∈ Q.U a) (v : Tangent M x)
    (u : (spinBundle Q).fiber x) :
    spinCoords Q a x (bundleAction Q x v u) =
    (vectorMatrix ⇑((Q.e a x).repr v)).mulVec (spinCoords Q a x u) := by
  have e := (spinAssociated Q).1 a x x ⟨hx,Q.covers x⟩
  have h := (representation (transitionPair (P:=Q) (a:=a) (c:=x)
    (x:=x) ⟨hx,Q.covers x⟩)).2.2.1 ⇑((Q.e x x).repr v)
  rw [Module.Basis.toMatrix_mulVec_repr] at h
  rw [e,e u]
  have d : spinCoords Q x x (bundleAction Q x v u) =
      (vectorMatrix ⇑((Q.e x x).repr v)).mulVec (spinCoords Q x x u) := by
    exact (spinCoords Q x x).apply_symm_apply _
  rw [d,Matrix.mulVec_mulVec,h,Matrix.mulVec_mulVec]

theorem spinAction : SpinAction Q (spinCoords Q) (bundleAction Q) := by
  intro a x hx i u
  rw [actionInFrame Q a x hx]
  simp [vectorMatrix,Module.Basis.repr_self,Finsupp.single_apply,ite_smul]

end

section
variable (Q : FrameLift g o false)

theorem orthCoord (a x : M) (hx : x ∈ Q.U a) (v : Tangent M x) (i : Fin M.dim) :
    g.g x (Q.e a x i) v = (Q.e a x).repr v i := by
  have h (j : Fin M.dim) : g.g x (Q.e a x i) (Q.e a x j) = if i = j then 1 else 0 := by
    change Geometry.gram g x (Q.e a x) i j = _
    rw [show Geometry.gram g x (Q.e a x) = 1 from Q.orth a x hx,Matrix.one_apply]
  conv_lhs => rhs; rw [← (Q.e a x).sum_repr v]
  rw [map_sum]
  simp [h]

theorem metricCoord (a x : M) (hx : x ∈ Q.U a) (v w : Tangent M x) :
    g.g x v w = ∑ i, (Q.e a x).repr v i * (Q.e a x).repr w i := by
  conv_lhs => lhs; rhs; rw [← (Q.e a x).sum_repr v]
  rw [map_sum,LinearMap.sum_apply]
  simp [orthCoord Q a x hx]

theorem bundleClifford (x : M) (v w : Tangent M x) :
    bundleAction Q x v * bundleAction Q x w + bundleAction Q x w * bundleAction Q x v =
      ((-2 : ℂ) * (g.g x v w : ℂ)) • (1 : Module.End ℂ ((spinBundle Q).fiber x)) := by
  ext u
  apply (spinCoords Q x x).injective
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_add,map_smul,actionInFrame Q x x (Q.covers x),
    Matrix.mulVec_mulVec,← Matrix.add_mulVec,(clifford _ _).2,
    Matrix.smul_mulVec,Matrix.one_mulVec,metricCoord Q x x (Q.covers x)]

theorem bundleSkew (x : M) (v : Tangent M x) (s t : (spinBundle Q).fiber x) :
    (bundleMetric Q).h x (bundleAction Q x v s) t =
      -(bundleMetric Q).h x s (bundleAction Q x v t) := by
  change spinForm Q x _ _ = - spinForm Q x _ _
  unfold spinForm
  rw [actionInFrame Q x x (Q.covers x),actionInFrame Q x x (Q.covers x),
    Matrix.star_mulVec,(clifford _ 0).1,Matrix.vecMul_neg,dotProduct_neg,neg_neg,
    dotProduct_comm,Matrix.dotProduct_mulVec,dotProduct_comm]

end

section
variable (Q : FrameLift g o false)

private theorem scalarMulOn {U : Set M} {s t : M → ℂ}
    (hs : ScalarOn M U s) (ht : ScalarOn M U t) :
    ScalarOn M U (fun x => s x * t x) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hs).clm_apply ht

theorem vectorEntries {U : Set M} (ho : IsOpen U) {X : ∀ x : M, Tangent M x}
    (hX : VectorFieldOn M U X) (a : M) (i j : Word M.dim) :
    ScalarOn M (U ∩ Q.U a)
      (fun x => vectorMatrix ⇑((Q.e a x).repr (X x)) i j) := by
  simp only [vectorMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply contMDiffOn_finsetSum
  intro k _
  apply scalarMulOn _ contMDiffOn_const
  apply Complex.ofRealCLM.contMDiff.comp_contMDiffOn
  have e := g.smooth _ (ho.inter (Q.opened a)) _ _
    ((Q.smooth a k).mono Set.inter_subset_right) (hX.mono Set.inter_subset_left)
  exact e.congr fun x hx => (orthCoord Q a x hx.2 (X x) k).symm

theorem bundleSmooth (U : Set M) (ho : IsOpen U) (X : ∀ x : M, Tangent M x)
    (s : ∀ x, (spinBundle Q).fiber x) (hX : VectorFieldOn M U X)
    (hs : (spinBundle Q).SectionOn U s) :
    (spinBundle Q).SectionOn U (fun x => bundleAction Q x (X x) (s x)) := by
  intro a i
  let I := indexSpin M.dim i
  have h : ScalarOn M (U ∩ Q.U a) (fun x =>
      (vectorMatrix ⇑((Q.e a x).repr (X x))).mulVec (spinCoords Q a x (s x)) I) := by
    unfold ScalarOn Matrix.mulVec dotProduct
    apply contMDiffOn_finsetSum
    intro j _
    exact scalarMulOn (vectorEntries Q ho hX a I j) (coordSmooth Q hs a j)
  exact h.congr fun x hx => congrFun (actionInFrame Q a x hx.2 (X x) (s x)) I

end

section
variable (Q : FrameLift g o false)

def bundleGamma : EndField (spinBundle Q) := fun x =>
  (o.sign x (Q.e x x) : ℂ) • ((spinCoords Q x x).symm.toLinearMap.comp
    ((volumeMatrix M.dim).mulVecLin.comp (spinCoords Q x x).toLinearMap))

theorem gammaChart (he : Even M.dim) : Chirality Q (spinCoords Q) (bundleGamma Q) := by
  refine ⟨he,?_⟩
  intro a x hx u
  have hsign : o.sign x (Q.e a x) = o.sign x (Q.e x x) := by
    by_cases hd : M.dim = 0
    · have e : Q.e a x = Q.e x x := by
        ext i
        have := i.isLt
        omega
      rw [e]
    · rw [Q.oriented a x hx hd,Q.oriented x x (Q.covers x) hd]
  have e := (spinAssociated Q).1 a x x ⟨hx,Q.covers x⟩
  have h := (representation (transitionPair (P:=Q) (a:=a) (c:=x)
    (x:=x) ⟨hx,Q.covers x⟩)).2.2.2 he
  rw [e,e u,hsign]
  simp only [bundleGamma,LinearMap.smul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    map_smul,LinearEquiv.apply_symm_apply,Matrix.mulVecLin_apply,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,h]

theorem gammaSquare (he : Even M.dim) (x : M) :
    bundleGamma Q x * bundleGamma Q x = 1 := by
  ext u
  apply (spinCoords Q x x).injective
  have e := (gammaChart Q he).2 x x (Q.covers x)
  rw [Module.End.mul_apply,Module.End.one_apply,e,e,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,(volumeProps M.dim).2,Matrix.one_mulVec,smul_smul,
    ← Complex.ofReal_mul,← pow_two,← sq_abs,o.unit]
  simp

theorem gammaSymmetric (he : Even M.dim) (x : M) (s t : (spinBundle Q).fiber x) :
    (bundleMetric Q).h x (bundleGamma Q x s) t =
      (bundleMetric Q).h x s (bundleGamma Q x t) := by
  change spinForm Q x _ _ = spinForm Q x _ _
  unfold spinForm
  have e := (gammaChart Q he).2 x x (Q.covers x)
  rw [e,e,star_smul,Matrix.star_mulVec,(volumeProps M.dim).1,smul_dotProduct,
    dotProduct_smul,dotProduct_comm,Matrix.dotProduct_mulVec,dotProduct_comm]
  simp

theorem gammaOdd (he : Even M.dim) (x : M) (v : Tangent M x) :
    bundleGamma Q x * bundleAction Q x v = -(bundleAction Q x v * bundleGamma Q x) := by
  ext u
  apply (spinCoords Q x x).injective
  have e := (gammaChart Q he).2 x x (Q.covers x)
  have a := actionInFrame Q x x (Q.covers x)
  rw [Module.End.mul_apply,LinearMap.neg_apply,Module.End.mul_apply,map_neg,e,a,a,e,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    (volume M.dim he).2.2,Matrix.neg_mulVec,smul_neg]

end

section
variable (Q : FrameLift g o false)

theorem gammaSmooth (he : Even M.dim) (U : Set M)
    (s : ∀ x, (spinBundle Q).fiber x) (hs : (spinBundle Q).SectionOn U s) :
    (spinBundle Q).SectionOn U (fun x => bundleGamma Q x (s x)) := by
  intro a i
  let I := indexSpin M.dim i
  have h : ScalarOn M (U ∩ Q.U a) (fun x =>
      (o.sign x (Q.e a x) : ℂ) * (volumeMatrix M.dim).mulVec (spinCoords Q a x (s x)) I) := by
    apply scalarMulOn
    · exact Complex.ofRealCLM.contMDiff.comp_contMDiffOn
        ((Support.HodgeAdjoint.signSmooth o (Q.opened a) (Q.smooth a)).mono Set.inter_subset_right)
    unfold ScalarOn Matrix.mulVec dotProduct
    apply contMDiffOn_finsetSum
    intro j _
    exact scalarMulOn contMDiffOn_const (coordSmooth Q hs a j)
  exact h.congr fun x hx => congrFun ((gammaChart Q he).2 a x hx.2 (s x)) I

end

open Geometry Transport.Native Filter Topology
open scoped _root_.Manifold

def omegaEntry (a x : M) (v : Tangent M x) (i j : Fin M.dim) : ℝ :=
  g.g x (leviCivita g (fun y => P.e a y i) x v) (P.e a x j)

theorem omegaSkew (a x : M) (hx : x ∈ P.U a) (v : Tangent M x) (i j : Fin M.dim) :
    omegaEntry P a x v i j = -omegaEntry P a x v j i := by
  have h := TensorCalculus.compatible M g _ ((P.opened a).inter (isOpen_extChartAt_source x))
    (extend x v) _ _ ((extend_smooth x v).mono Set.inter_subset_right)
    ((P.smooth a i).mono Set.inter_subset_left) ((P.smooth a j).mono Set.inter_subset_left)
    x ⟨hx,mem_extChartAt_source x⟩
  have e : (fun y => g.g y (P.e a y i) (P.e a y j)) =ᶠ[𝓝 x]
      (fun _ => (1 : Rotation M.dim) i j) :=
    eventuallyEq_of_mem ((P.opened a).mem_nhds hx) fun y hy =>
      congrArg (fun A : Rotation M.dim => A i j) (P.orth a y hy)
  rw [TensorCalculus.d_congr e] at h
  simp only [nabla,extend_self,d,mfderiv_const,
    _root_.zero_apply] at h
  rw [g.symm x (P.e a x i)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem spinMatrixSkew (a x : M) (hx : x ∈ P.U a) (v : Tangent M x) :
    (spinMatrix P a x v)ᴴ = -spinMatrix P a x v := by
  change ((1/4 : ℂ) • ∑ i, ∑ j, (omegaEntry P a x v i j : ℂ) •
    (generator M.dim i * generator M.dim j))ᴴ = -((1/4 : ℂ) • ∑ i, ∑ j,
    (omegaEntry P a x v i j : ℂ) • (generator M.dim i * generator M.dim j))
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    generatorSkew,neg_mul_neg,star_div₀,star_one,star_ofNat,Complex.star_def,
    Complex.conj_ofReal]
  rw [Finset.sum_comm,← smul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [omegaSkew P a x hx v j i,Complex.ofReal_neg,neg_smul]

theorem spinMatrixEven (he : Even M.dim) (a x : M) (v : Tangent M x) :
    spinMatrix P a x v * volumeMatrix M.dim = volumeMatrix M.dim * spinMatrix P a x v := by
  have e (i : Fin M.dim) :
      volumeMatrix M.dim * generator M.dim i = -(generator M.dim i * volumeMatrix M.dim) := by
    obtain ⟨k,hk⟩ := he
    have h : i.val < 2*(M.dim/2) := by omega
    rw [generator,ite_eq_left h,volumeAnti _ h]
  unfold spinMatrix
  simp only [smul_mul_assoc,mul_smul_comm,Finset.mul_sum,Finset.sum_mul,
    ← mul_assoc,e,neg_mul]
  simp only [mul_assoc,e,mul_neg,neg_neg]

theorem spinMatrixComm (a x : M) (hx : x ∈ P.U a) (v : Tangent M x) (k : Fin M.dim) :
    spinMatrix P a x v * generator M.dim k - generator M.dim k * spinMatrix P a x v =
      vectorMatrix ⇑((P.e a x).repr (leviCivita g (fun y => P.e a y k) x v)) := by
  let w := omegaEntry P a x v
  have hc (i : Fin M.dim) :
      (P.e a x).repr (leviCivita g (fun y => P.e a y k) x v) i = w k i := by
    unfold w omegaEntry
    rw [g.symm]
    have h (j : Fin M.dim) : g.g x (P.e a x i) (P.e a x j) = if i = j then 1 else 0 := by
      change gram g x (P.e a x) i j = _
      rw [show gram g x (P.e a x) = 1 from P.orth a x hx,Matrix.one_apply]
    conv_rhs => rhs; rw [← (P.e a x).sum_repr (leviCivita g (fun y => P.e a y k) x v)]
    rw [map_sum]
    simp [h]
  have e : spinMatrix P a x v = (1/4:ℂ) • ∑ i, ∑ j, (w i j : ℂ) •
      (generator M.dim i * generator M.dim j) := rfl
  rw [e,smul_mul_assoc,mul_smul_comm,← smul_sub,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,smul_mul_assoc,
    mul_smul_comm]
  have hcmt (i j : Fin M.dim) := commutator i j k
  simp only [← smul_sub,hcmt]
  simp only [smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,vectorMatrix,hc]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show w i k = -w k i from omegaSkew P a x hx v i k,Complex.ofReal_neg,neg_smul]
  simp only [smul_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  congr 1
  ring

section Centralizer

private lemma commuteEntry (A : Mat n) (i : ℕ) (k : Fin (n/2))
    (hi : i/2 = k.val) (h : A * paired n i = paired n i * A) (I J : Word n) :
    A I (flipAt k J) * coeff k J i = coeff k (flipAt k I) i * A (flipAt k I) J := by
  have a := congrArg (fun B : Mat n => B I J) h
  simp only [Matrix.mul_apply] at a
  rw [Finset.sum_eq_single (flipAt k J),Finset.sum_eq_single (flipAt k I),
    entry i k hi,entry i k hi,twice,ite_eq_left rfl,ite_eq_left rfl] at a
  · exact a
  · intro b _ hb
    have t : I ≠ flipAt k b := fun e => hb (by rw [e,twice])
    rw [entry i k hi,ite_eq_right t,zero_mul]
  · simp
  · intro b _ hb
    rw [entry i k hi,ite_eq_right hb,mul_zero]
  · simp

private lemma commuteEntries (A : Mat n)
    (h : ∀ i : Fin n, A * generator n i = generator n i * A)
    (k : Fin (n/2)) (I J : Word n) :
    A I J * signAt k J = signAt k I * A (flipAt k I) (flipAt k J) ∧
    A I J * ((if k ∈ J then 1 else -1) * signAt k J) =
      ((if k ∈ I then 1 else -1) * signAt k I) * A (flipAt k I) (flipAt k J) := by
  have e (i : ℕ) (hi : i/2 = k.val) := commuteEntry A i k hi (by
    simpa only [generator,ite_eq_left (show i < 2*(n/2) by omega)] using
      h ⟨i,by omega⟩) I (flipAt k J)
  have a := e (2*k.val+1) (by omega)
  have b := e (2*k.val) (by omega)
  simp only [twice,coeff,signFlip,lt_self_iff_false,ite_false,memFlip,ite_true,
    show (2*k.val+1)%2 ≠ 0 by omega,show (2*k.val)%2 = 0 by omega] at a b
  constructor
  · apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← mul_assoc _ (signAt k I),← a]
    ring
  · simpa only [ite_not] using b

theorem centralScalar (A : Mat n)
    (h : ∀ i : Fin n, A * generator n i = generator n i * A) :
    A = A ∅ ∅ • (1 : Mat n) := by
  have diag (I : Word n) : A I I = A ∅ ∅ := by
    induction I using Finset.induction_on with
    | empty => rfl
    | @insert k I hk ih =>
      have e := (commuteEntries A h k I I).1
      rw [flipAt,ite_eq_right hk,mul_comm] at e
      exact (mul_left_cancel₀ (show signAt k I ≠ 0 by simp [signAt]) e.symm).trans ih
  ext I J
  rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases e : I = J
  · simp [e,diag J]
  rw [ite_eq_right e,mul_zero]
  obtain ⟨k,hk⟩ := not_forall.mp (mt Finset.ext e)
  obtain ⟨a,b⟩ := commuteEntries A h k I J
  have z : A I J * signAt k J = 0 := by
    by_cases hI : k ∈ I <;> by_cases hJ : k ∈ J <;> simp [hI,hJ] at hk b
    · linear_combination (a - b) / 2
    · linear_combination (a + b) / 2
  exact (mul_eq_zero.mp z).resolve_right (by simp [signAt])

end Centralizer

/-- Entrywise conjugation, preserving the order of matrix products. -/
def bar (n : ℕ) : Mat n →+* Mat n := (starRingEnd ℂ).mapMatrix

theorem barSmul (z : ℂ) (A : Mat n) :
    bar n (z • A) = star z • bar n A := by
  ext i j
  change star (z * A i j) = star z * star (A i j)
  simp

private theorem barPaired (n i : ℕ) :
    bar n (paired n i) = if i % 2 = 0 then paired n i else -paired n i := by
  have a : bar n (creation n (i/2)) = creation n (i/2) := by
    ext I J
    change star (creation n (i/2) I J) = _
    simp only [creation,Matrix.of_apply]
    split_ifs <;> simp
  have b : bar n (creation n (i/2))ᴴ = (creation n (i/2))ᴴ := by
    ext I J
    have c : star (creation n (i/2) J I) = creation n (i/2) J I :=
      congrArg (fun A : Mat n => A J I) a
    exact congrArg star c
  unfold paired
  split <;> simp [map_sub,barSmul,a,b,add_comm]

private theorem barVol (n r : ℕ) : bar n (vol n r) = vol n r := by
  induction r with
  | zero => simp [vol]
  | succ r ih =>
    rw [volSucc,map_mul,ih]
    simp [block,barSmul,barPaired]

private theorem barGenerator (i : Fin n) :
    bar n (generator n i) =
      if i.val % 2 = 0 ∧ i.val < 2*(n/2) then generator n i else -generator n i := by
  unfold generator
  split
  · rename_i h
    simp [barPaired,h]
  · rename_i h
    have e : bar n (volumeMatrix n) = volumeMatrix n := barVol n (n/2)
    simp [barSmul,h,e]

private def charge (n r : ℕ) : Mat n :=
  ((List.range r).map fun k => paired n (2*k)).prod

private theorem chargeSucc (n r : ℕ) :
    charge n (r+1) = charge n r * paired n (2*r) := by
  simp [charge,List.range_succ]

private theorem chargeUnit (r : ℕ) (hr : r ≤ n/2) : isU (charge n r) := by
  induction r with
  | zero => simp [isU,charge]
  | succ r ih =>
    rw [chargeSucc]
    apply (ih (by omega)).mul
    simp [isU,pairedSkew,pairedSquare (n:=n) (2*r) (by omega)]

private theorem chargeMove (r : ℕ) (hr : r ≤ n/2) (i : Fin n) :
    charge n r * generator n i = ((-1:ℂ)^r) •
      ((if i.val % 2 = 0 ∧ i.val < 2*r then -generator n i else generator n i) *
        charge n r) := by
  induction r with
  | zero => simp [charge]
  | succ r ih =>
    rw [chargeSucc,mul_assoc,pow_succ, mul_smul,neg_one_smul]
    by_cases a : i.val = 2*r
    · have b : paired n (2*r) = generator n i := by
        rw [generator,ite_eq_left (by omega),a]
      rw [b,← mul_assoc]
      conv_lhs => lhs; rw [ih (by omega),ite_eq_right (by omega)]
      rw [ite_eq_left (by omega)]
      simp [mul_assoc]
    · have b : paired n (2*r) * generator n i = -(generator n i * paired n (2*r)) := by
        have e := generatorAnti (n:=n) ⟨2*r,by omega⟩ i (fun h => a (congrArg Fin.val h.symm))
        have d : generator n ⟨2*r,by omega⟩ = paired n (2*r) :=
          ite_eq_left (show 2*r < 2*(n/2) by omega)
        rw [d] at e
        exact e
      rw [b,mul_neg,← mul_assoc,ih (by omega),smul_mul_assoc,mul_assoc,smul_neg]
      split_ifs <;> first | rfl | omega

def chargeMatrix (n : ℕ) := charge n (n/2)

def RealSpin (A : Mat n) := chargeMatrix n * A = bar n A * chargeMatrix n

private lemma chargeGenerator (i : Fin n) :
    chargeMatrix n * generator n i =
      ((-1:ℂ)^(n/2+1)) • (bar n (generator n i) * chargeMatrix n) := by
  unfold chargeMatrix
  rw [chargeMove _ le_rfl,barGenerator,pow_succ,mul_smul]
  split <;> simp

private lemma chargeVector (v : Fin n → ℝ) :
    chargeMatrix n * vectorMatrix v =
      ((-1:ℂ)^(n/2+1)) • (bar n (vectorMatrix v) * chargeMatrix n) := by
  unfold vectorMatrix
  rw [Finset.mul_sum,map_sum,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,chargeGenerator,barSmul,smul_mul_assoc,smul_comm]
  simp

private lemma realPair {A B : Mat n}
    (a : chargeMatrix n * A = ((-1:ℂ)^(n/2+1)) • (bar n A * chargeMatrix n))
    (b : chargeMatrix n * B = ((-1:ℂ)^(n/2+1)) • (bar n B * chargeMatrix n)) :
    RealSpin (A * B) := by
  unfold RealSpin
  rw [← mul_assoc,a,smul_mul_assoc,mul_assoc,b,mul_smul_comm,smul_smul,← mul_pow]
  simp [mul_assoc]

theorem RealSpin.mul {A B : Mat n} (a : RealSpin A) (b : RealSpin B) : RealSpin (A * B) := by
  unfold RealSpin at *
  rw [← mul_assoc,a,mul_assoc,b,map_mul,mul_assoc]

theorem pairReal {R : Rotation n} {A : Mat n} (h : SpinPair n R A) : RealSpin A := by
  induction h with
  | one => simp [RealSpin]
  | central => simp [RealSpin]
  | step v w _ _ _ ih => exact (realPair (chargeVector v) (chargeVector w)).mul ih

theorem spinMatrixReal (a x : M) (v : Tangent M x) : RealSpin (spinMatrix P a x v) := by
  have e (i j : Fin M.dim) := realPair (chargeGenerator i) (chargeGenerator j)
  unfold RealSpin at *
  simp only [spinMatrix,barSmul,map_sum,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
    mul_smul_comm,e]
  simp

theorem centralZero {A : Mat n} (hc : ∀ i : Fin n, A * generator n i = generator n i * A)
    (hs : Aᴴ = -A) (hr : RealSpin A) : A = 0 := by
  let z := A ∅ ∅
  have hz : star z = -z := congrArg (fun B : Mat n => B ∅ ∅) hs
  have hu : chargeMatrix n * (chargeMatrix n)ᴴ = 1 := (chargeUnit (n:=n) _ le_rfl).2
  have e := congrArg (fun B : Mat n => B * (chargeMatrix n)ᴴ) (show
    chargeMatrix n * A = bar n A * chargeMatrix n from hr)
  have h : A = z • (1 : Mat n) := centralScalar A hc
  simp only [h,barSmul,map_one,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hu] at e
  have he : z = star z := by
    simpa using congrArg (fun B : Mat n => B ∅ ∅) e
  have hzero : z = 0 := by linear_combination (he + hz) / 2
  rw [h,hzero,zero_smul]

section Derivative
variable {x : M} {U : Set M}

lemma diffCongr {f g : M → ℂ} (e : f =ᶠ[𝓝 x] g) (v : Tangent M x) :
    diff f x v = diff g x v := by
  unfold diff
  rw [e.mfderiv_eq]
  rfl

lemma diffSum {ι : Type} [Fintype ι] (f : ι → M → ℂ)
    (hu : U ∈ 𝓝 x) (hf : ∀ i, ScalarOn M U (f i)) (v : Tangent M x) :
    diff (fun y => ∑ i, f i y) x v = ∑ i, diff (f i) x v := by
  have h := HasMFDerivAt.sum (t:=Finset.univ) (f:=f) fun i _ =>
    ((hf i).contMDiffAt hu |>.mdifferentiableAt (by simp)).hasMFDerivAt
  unfold diff
  rw [show (fun y => ∑ i, f i y) = ∑ i, f i from funext fun y => (Finset.sum_apply ..).symm,h.mfderiv]
  let D : ι → Tangent M x →L[ℝ] ℂ := fun i => mfderiv M.model 𝓘(ℝ,ℂ) (f i) x
  let ev : (Tangent M x →L[ℝ] ℂ) →+ ℂ := ⟨⟨fun L => L v, rfl⟩,fun _ _ => rfl⟩
  exact map_sum ev D Finset.univ

lemma diffMul {f g : M → ℂ} (hu : U ∈ 𝓝 x)
    (hf : ScalarOn M U f) (hg : ScalarOn M U g) (v : Tangent M x) :
    diff (fun y => f y * g y) x v = diff f x v * g x + f x * diff g x v := by
  have h := ((hf.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    ((hg.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt
  change diff (f * g) x v = _
  unfold diff
  rw [h.mfderiv]
  change f x * diff g x v + g x * diff f x v = diff f x v * g x + f x * diff g x v
  ring

lemma diffCLM {K : Type} [RCLike K] {f : M → K} (hu : U ∈ 𝓝 x) (hf : ScalarOn M U f)
    (L : K →L[ℝ] ℂ) (v : Tangent M x) :
    diff (fun y => L (f y)) x v = L (mfderiv M.model 𝓘(ℝ,K) f x v) := by
  have h := (L.hasMFDerivAt).comp x
    ((hf.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt
  unfold diff
  rw [show (fun y => L (f y)) = L ∘ f from rfl,h.mfderiv]
  rfl

def matDiff (F : M → Mat n) (x : M) (v : Tangent M x) : Mat n :=
  Matrix.of fun i j => diff (fun y => F y i j) x v

def matSmooth (U : Set M) (F : M → Mat n) : Prop :=
  ∀ i j, ScalarOn M U (fun y => F y i j)

lemma matDiffMul {F G : M → Mat n} (hu : U ∈ 𝓝 x)
    (hf : matSmooth U F) (hg : matSmooth U G) (v : Tangent M x) :
    matDiff (fun y => F y * G y) x v = matDiff F x v * G x + F x * matDiff G x v := by
  ext i j
  simp only [matDiff,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply]
  rw [diffSum (fun k y => F y i k * G y k j) hu (fun k =>
    scalarMulOn (hf i k) (hg k j)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => diffMul hu (hf i k) (hg k j) v

end Derivative

section Derivative
variable {x : M} {U : Set M}
lemma matDiffCongr {F G : M → Mat n} (e : F =ᶠ[𝓝 x] G) (v : Tangent M x) :
    matDiff F x v = matDiff G x v := by
  ext i j
  exact diffCongr (e.mono fun y h => congrArg (fun A : Mat n => A i j) h) v

lemma matDiffConst (A : Mat n) (v : Tangent M x) :
    matDiff (fun _ => A) x v = 0 := by
  ext i j
  simp [matDiff,diff]
  rfl

lemma smoothConst (A : Mat n) : matSmooth (M:=M) U (fun _ => A) :=
  fun _ _ => contMDiffOn_const

lemma matDiffStar {F : M → Mat n} (hu : U ∈ 𝓝 x)
    (hf : matSmooth U F) (v : Tangent M x) :
    matDiff (fun y => (F y)ᴴ) x v = (matDiff F x v)ᴴ := by
  ext i j
  exact diffCLM hu (hf j i) Complex.conjCLE.toContinuousLinearMap v

lemma matDiffReal {F : M → Mat n} (hu : U ∈ 𝓝 x)
    (hf : matSmooth U F) (hr : ∀ y ∈ U, RealSpin (F y)) (v : Tangent M x) :
    RealSpin (matDiff F x v) := by
  have hc : matSmooth U (fun y => bar n (F y)) := fun i j =>
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hf i j)
  have hb : matDiff (fun y => bar n (F y)) x v = bar n (matDiff F x v) := by
    ext i j
    exact diffCLM hu (hf i j) Complex.conjCLE.toContinuousLinearMap v
  have e : (fun y => chargeMatrix n * F y) =ᶠ[𝓝 x]
      (fun y => bar n (F y) * chargeMatrix n) := eventuallyEq_of_mem hu hr
  have h := matDiffCongr e v
  rw [matDiffMul hu (smoothConst _) hf,matDiffMul hu hc (smoothConst _),hb,
    matDiffConst,zero_mul,mul_zero,zero_add,add_zero] at h
  exact h

lemma matDiffUnit {F : M → Mat n} (hu : U ∈ 𝓝 x)
    (hf : matSmooth U F) (he : ∀ y ∈ U, (F y)ᴴ * F y = 1) (v : Tangent M x) :
    (matDiff F x v)ᴴ * F x + (F x)ᴴ * matDiff F x v = 0 := by
  have hc : matSmooth U (fun y => (F y)ᴴ) := fun i j =>
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hf j i)
  have e : (fun y => (F y)ᴴ * F y) =ᶠ[𝓝 x] (fun _ => 1) := eventuallyEq_of_mem hu he
  have h := matDiffCongr e v
  rw [matDiffMul hu hc hf,matDiffStar hu hf,matDiffConst] at h
  exact h
end Derivative

theorem RealSpin.add {A B : Mat n} (a : RealSpin A) (b : RealSpin B) : RealSpin (A+B) := by
  unfold RealSpin at *
  rw [mul_add,a,b,map_add,add_mul]

theorem RealSpin.sub {A B : Mat n} (a : RealSpin A) (b : RealSpin B) : RealSpin (A-B) := by
  unfold RealSpin at *
  rw [mul_sub,a,b,map_sub,sub_mul]

theorem RealSpin.adjoint {A : Mat n} (a : RealSpin A) (hl : Aᴴ*A = 1) (hr : A*Aᴴ = 1) :
    RealSpin Aᴴ := by
  unfold RealSpin at *
  calc
    _ = bar n Aᴴ * (bar n A * chargeMatrix n) * Aᴴ := by
      rw [← mul_assoc,← map_mul,hl,map_one,one_mul]
    _ = _ := by rw [← a,mul_assoc,mul_assoc,hr,mul_one]

theorem gaugeUnique {A D S T : Mat n}
    (hl : Aᴴ * A = 1) (hr : A * Aᴴ = 1) (ha : RealSpin A) (hd : RealSpin D)
    (hs : RealSpin S) (ht : RealSpin T) (ss : Sᴴ = -S) (st : Tᴴ = -T)
    (du : Dᴴ * A + Aᴴ * D = 0)
    (hc : ∀ i, (Aᴴ * (D + S*A) - T) * generator n i =
      generator n i * (Aᴴ * (D + S*A) - T)) :
    D + S*A = A*T := by
  have h : (Aᴴ * (D + S*A) - T)ᴴ = -(Aᴴ * (D + S*A) - T) := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_add,
      conjTranspose_mul,ss,st,add_mul,eq_neg_of_add_eq_zero_left du,mul_neg,
      neg_mul,mul_assoc,mul_add]
    abel
  have z := centralZero hc h (((ha.adjoint hl hr).mul (hd.add (hs.mul ha))).sub ht)
  rw [← sub_eq_zero.mp z,← mul_assoc,hr,one_mul]

section Frames
variable (Q : FrameLift g o false)

def frameC (a x : M) (v : Tangent M x) : Mat M.dim :=
  vectorMatrix ⇑((Q.e a x).repr v)

theorem frameBasis (a x : M) (i : Fin M.dim) :
    frameC Q a x (Q.e a x i) = generator M.dim i := by
  simp [frameC,vectorMatrix,Module.Basis.repr_self,Finsupp.single_apply,ite_smul]

theorem frameIntertwine (a c x : M) (hx : x ∈ Q.U a ∩ Q.U c) (v : Tangent M x) :
    Q.A a c x * frameC Q c x v = frameC Q a x v * Q.A a c x := by
  have h := (representation (transitionPair (P:=Q) (a:=a) (c:=c)
    (x:=x) hx)).2.2.1 ⇑((Q.e c x).repr v)
  rw [Module.Basis.toMatrix_mulVec_repr] at h
  exact h

theorem frameComm (a x : M) (hx : x ∈ Q.U a) (v w : Tangent M x) :
    spinMatrix Q a x v * frameC Q a x w - frameC Q a x w * spinMatrix Q a x v =
      ∑ i, (↑(∑ k, (Q.e a x).repr w k * omegaEntry Q a x v k i) : ℂ) • generator M.dim i := by
  unfold frameC vectorMatrix
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  have h (k i : Fin M.dim) :
      (Q.e a x).repr (leviCivita g (fun y => Q.e a y k) x v) i =
      omegaEntry Q a x v k i := by
    unfold omegaEntry
    rw [g.symm,orthCoord Q a x hx]
  simp only [mul_smul_comm,smul_mul_assoc,← smul_sub,spinMatrixComm Q a x hx v,
    vectorMatrix,h,Finset.smul_sum,smul_smul,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]

theorem coordDeriv (a : M) {U : Set M} (ho : IsOpen U) (hu : U ⊆ Q.U a)
    {X : TangentField M} (hX : VectorFieldOn M U X) (x : M) (hx : x ∈ U)
    (v : Tangent M x) (i : Fin M.dim) :
    d (fun y => (Q.e a y).repr (X y) i) x v +
      ∑ k, (Q.e a x).repr (X x) k * omegaEntry Q a x v k i =
        (Q.e a x).repr (leviCivita g X x v) i := by
  have h := TensorCalculus.compatible M g _ (ho.inter (isOpen_extChartAt_source x))
    (extend x v) _ _ ((extend_smooth x v).mono Set.inter_subset_right)
    ((Q.smooth a i).mono (Set.inter_subset_left.trans hu)) (hX.mono Set.inter_subset_left)
    x ⟨hx,mem_extChartAt_source x⟩
  have e : (fun y => g.g y (Q.e a y i) (X y)) =ᶠ[𝓝 x]
      (fun y => (Q.e a y).repr (X y) i) :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => orthCoord Q a y (hu hy) (X y) i
  rw [TensorCalculus.d_congr e] at h
  simp only [nabla,extend_self,orthCoord Q a x (hu hx)] at h
  rw [h,add_right_comm,← zero_add ((Q.e a x).repr (leviCivita g X x v) i)]
  congr 1
  rw [g.symm]
  conv_lhs => lhs; lhs; rhs; rw [← (Q.e a x).sum_repr (X x)]
  rw [map_sum,LinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [omegaSkew Q a x (hu hx) v k i]
  simp [omegaEntry,g.symm x (Q.e a x k)]
  exact zero_add _

end Frames

section Frames
variable (Q : FrameLift g o false)

theorem frameDerivative (a : M) {U : Set M} (ho : IsOpen U) (hu : U ⊆ Q.U a)
    {X : TangentField M} (hX : VectorFieldOn M U X) (x : M) (hx : x ∈ U)
    (v : Tangent M x) :
    matDiff (fun y => frameC Q a y (X y)) x v +
      (spinMatrix Q a x v * frameC Q a x (X x) - frameC Q a x (X x) * spinMatrix Q a x v) =
      frameC Q a x (leviCivita g X x v) := by
  rw [frameComm Q a x (hu hx)]
  let f (i : Fin M.dim) (y : M) := (Q.e a y).repr (X y) i
  have hf (i) : ScalarOn M U (f i) :=
    (g.smooth U ho _ _ ((Q.smooth a i).mono hu) hX).congr
      fun y hy => (orthCoord Q a y (hu hy) (X y) i).symm
  ext I J
  simp only [frameC,vectorMatrix,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,matDiff,Matrix.of_apply]
  have hn := ho.mem_nhds hx
  rw [diffSum (fun i y => (f i y : ℂ) * generator M.dim i I J) hn
    (fun i => scalarMulOn (Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hf i))
      contMDiffOn_const),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hf' : ScalarOn M U (fun y => (f i y : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hf i)
  have hd : diff (fun y => (f i y : ℂ)) x v = ↑(d (f i) x v) :=
    diffCLM hn (hf i) Complex.ofRealCLM v
  rw [diffMul hn hf' (contMDiffOn_const (c := generator M.dim i I J)),hd,
    ← coordDeriv Q a ho hu hX x hx v i]
  have h0 (z : ℂ) : diff (fun _ => z) x v = 0 := by simp [diff]; rfl
  rw [h0,mul_zero,add_zero,Complex.ofReal_add,add_mul]

theorem gaugeComm (a c x : M) (hx : x ∈ Q.U a ∩ Q.U c) (v : Tangent M x) (i : Fin M.dim) :
    let A := Q.A a c x
    let D := matDiff (Q.A a c) x v
    let S := spinMatrix Q a x v
    let T := spinMatrix Q c x v
    (Aᴴ * (D + S*A) - T) * generator M.dim i =
      generator M.dim i * (Aᴴ * (D + S*A) - T) := by
  let X : TangentField M := fun y => Q.e c y i
  let C (y : M) := frameC Q a y (X y)
  have he (y : M) (hy : y ∈ Q.U a ∩ Q.U c) :
      Q.A a c y * generator M.dim i = C y * Q.A a c y := by
    simpa only [frameBasis] using frameIntertwine Q a c y hy (Q.e c y i)
  have ho := (Q.opened a).inter (Q.opened c)
  have hn := ho.mem_nhds hx
  have hC : matSmooth (Q.U a ∩ Q.U c) C := fun I J =>
    (vectorEntries Q ho ((Q.smooth c i).mono Set.inter_subset_right) a I J).mono
      (fun _ h => ⟨h,h.1⟩)
  have hA : matSmooth (Q.U a ∩ Q.U c) (Q.A a c) := Q.smoothA a c
  have e : (fun y => Q.A a c y * generator M.dim i) =ᶠ[𝓝 x] (fun y => C y * Q.A a c y) :=
    eventuallyEq_of_mem hn he
  have h := matDiffCongr e v
  rw [matDiffMul hn hA (smoothConst _),matDiffMul hn hC hA,matDiffConst,mul_zero,add_zero] at h
  have t := frameIntertwine Q a c x hx (leviCivita g X x v)
  rw [← frameDerivative Q a ho Set.inter_subset_left
    ((Q.smooth c i).mono Set.inter_subset_right) x hx v] at t
  have r := representation (transitionPair (P:=Q) (a:=a) (c:=c) (x:=x) hx)
  have l : (Q.A a c x)ᴴ * C x = generator M.dim i * (Q.A a c x)ᴴ := by
    rw [← one_mul ((Q.A a c x)ᴴ * C x)]
    calc
      _ = (Q.A a c x)ᴴ * (C x * Q.A a c x) * (Q.A a c x)ᴴ := by simp [mul_assoc,r.2.1]
      _ = _ := by rw [← he x hx,← mul_assoc,r.1,one_mul]
  dsimp only
  let A := Q.A a c x
  let D := matDiff (Q.A a c) x v
  let S := spinMatrix Q a x v
  let T := spinMatrix Q c x v
  let G := generator M.dim i
  have t' : A * (T * G - G * T) = (matDiff C x v + (S*C x - C x*S))*A := by
    unfold T G
    rw [spinMatrixComm Q c x hx.2 v i]
    exact t
  have e' : (D+S*A)*G - C x*(D+S*A) = A*(T*G-G*T) := by
    have hd : D*G = matDiff C x v * A + C x * D := h
    have ha : A*G = C x*A := he x hx
    rw [t',add_mul,hd,mul_assoc S A G,ha,mul_add,add_mul,sub_mul,mul_assoc,mul_assoc]
    abel
  have k := congrArg (fun B => Aᴴ * B) e'
  have hu : Aᴴ*A = 1 := r.1
  have hl : Aᴴ*C x = G*Aᴴ := l
  change Aᴴ*((D+S*A)*G - C x*(D+S*A)) = Aᴴ*(A*(T*G-G*T)) at k
  rw [← mul_assoc Aᴴ A,hu,one_mul,mul_sub,← mul_assoc,← mul_assoc Aᴴ (C x),hl,
    mul_assoc G] at k
  change (Aᴴ * (D+S*A) - T)*G = G*(Aᴴ*(D+S*A) - T)
  rw [sub_mul,mul_sub]
  exact (show ∀ a b c d : Mat M.dim, a - b = c - d → a - c = b - d by
    intro a b c d e
    rw [← sub_eq_zero,show a-c-(b-d) = a-b-(c-d) by abel,e,sub_self]) _ _ _ _ k

end Frames

theorem changeOfFrame : Specs.IndexGeometry.GEO12.SpinAction.changeOfFrame := by
  intro M g o Q a c x hx v I J
  have hn := ((Q.opened a).inter (Q.opened c)).mem_nhds hx
  have hA : matSmooth (Q.U a ∩ Q.U c) (Q.A a c) := Q.smoothA a c
  have hp (y : M) (hy : y ∈ Q.U a ∩ Q.U c) := transitionPair (P:=Q) (a:=a) (c:=c) (x:=y) hy
  have r := representation (hp x hx)
  have h := gaugeUnique r.1 r.2.1 (pairReal (hp x hx))
    (matDiffReal hn hA (fun y hy => pairReal (hp y hy)) v)
    (spinMatrixReal Q a x v) (spinMatrixReal Q c x v)
    (spinMatrixSkew Q a x hx.1 v) (spinMatrixSkew Q c x hx.2 v)
    (matDiffUnit hn hA (fun y hy => (representation (hp y hy)).1) v)
    (gaugeComm Q a c x hx v)
  exact congrArg (fun B : Mat M.dim => B I J) h

section LocalSections
variable (Q : FrameLift g o false)

def coords (a : M) (s : Sec (spinBundle Q)) (y : M) := spinCoords Q a y (s y)
def vecDiff (u : M → Spinor n) (x : M) (v : Tangent M x) : Spinor n :=
  fun i => diff (fun y => u y i) x v

def localD (a : M) (s : Sec (spinBundle Q)) (x : M) (v : Tangent M x) :=
  vecDiff (coords Q a s) x v + (spinMatrix Q a x v).mulVec (coords Q a s x)

lemma coordsOn {U : Set M} (a : M) (hu : U ⊆ Q.U a) {s : Sec (spinBundle Q)}
    (hs : (spinBundle Q).SectionOn U s) (i : Word M.dim) :
    ScalarOn M U (fun y => coords Q a s y i) :=
  (coordSmooth Q hs a i).mono (fun _ h => ⟨h,hu h⟩)

lemma vecDiffMul {U : Set M} {x : M} {F : M → Mat n} {u : M → Spinor n}
    (hu : U ∈ 𝓝 x) (hf : matSmooth U F) (hs : ∀ i, ScalarOn M U (fun y => u y i))
    (v : Tangent M x) :
    vecDiff (fun y => (F y).mulVec (u y)) x v =
      (matDiff F x v).mulVec (u x) + (F x).mulVec (vecDiff u x v) := by
  funext i
  simp only [vecDiff,matDiff,Matrix.of_apply,Matrix.mulVec,dotProduct,Pi.add_apply]
  rw [diffSum (fun k y => F y i k * u y k) hu (fun k =>
    scalarMulOn (hf i k) (hs k)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => diffMul hu (hf i k) (hs k) v

theorem localDTransition (a c : M) {U : Set M} (ho : IsOpen U)
    {s : Sec (spinBundle Q)} (hs : (spinBundle Q).SectionOn U s)
    (x : M) (hx : x ∈ U) (h : x ∈ Q.U a ∩ Q.U c) (v : Tangent M x) :
    localD Q a s x v = (Q.A a c x).mulVec (localD Q c s x v) := by
  have hn := (ho.inter ((Q.opened a).inter (Q.opened c))).mem_nhds ⟨hx,h⟩
  have he (y : M) (hy : y ∈ Q.U a ∩ Q.U c) :
      coords Q a s y = (Q.A a c y).mulVec (coords Q c s y) :=
    (spinAssociated Q).1 a c y hy _
  have hd : vecDiff (coords Q a s) x v =
      vecDiff (fun y => (Q.A a c y).mulVec (coords Q c s y)) x v := by
    funext i
    exact diffCongr (eventuallyEq_of_mem hn fun y hy => congrFun (he y hy.2) i) v
  have hf : matSmooth (U ∩ (Q.U a ∩ Q.U c)) (Q.A a c) :=
    fun i j => (Q.smoothA a c i j).mono Set.inter_subset_right
  have hm : matDiff (Q.A a c) x v + spinMatrix Q a x v * Q.A a c x =
      Q.A a c x * spinMatrix Q c x v := by
    ext i j
    exact changeOfFrame Q a c x h v i j
  unfold localD
  rw [hd,vecDiffMul (u:=coords Q c s) hn hf (fun i =>
    (coordSmooth Q hs c i).mono (fun _ hy => ⟨hy.1,hy.2.2⟩)),he x h,
    Matrix.mulVec_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,← hm,Matrix.add_mulVec]
  abel

theorem omegaAdd (x : M) (v w : Tangent M x) (i j : Fin M.dim) :
    omegaEntry Q x x (v+w) i j = omegaEntry Q x x v i j + omegaEntry Q x x w i j := by
  have e := TensorCalculus.nabla_add_left g (TensorCalculus.diff_extend v)
    (TensorCalculus.diff_extend w) (diff_of_smooth (Q.opened x) (Q.covers x) (Q.smooth x i))
  simp only [nabla,Pi.add_apply,extend_self] at e
  unfold omegaEntry
  rw [e,map_add,LinearMap.add_apply]

theorem omegaSmul (x : M) (r : ℝ) (v : Tangent M x) (i j : Fin M.dim) :
    omegaEntry Q x x (r • v) i j = r * omegaEntry Q x x v i j := by
  have e := TensorCalculus.nabla_smul_left g (f:=fun _ => r) mdifferentiableAt_const
    (TensorCalculus.diff_extend v) (diff_of_smooth (Q.opened x) (Q.covers x) (Q.smooth x i))
  simp only [nabla,extend_self] at e
  have t : ((fun _ : M => r) • extend x v) x = r • v :=
    congrArg (fun w : Tangent M x => r • w) (extend_self x v)
  rw [t] at e
  unfold omegaEntry
  rw [e,map_smul,LinearMap.smul_apply,smul_eq_mul]

end LocalSections

section Connection
variable (Q : FrameLift g o false)

theorem spinMatrixEq (a x : M) (v : Tangent M x) :
    spinMatrix Q a x v = (1/4 : ℂ) • ∑ i, ∑ j, (omegaEntry Q a x v i j : ℂ) •
      (generator M.dim i * generator M.dim j) := rfl

lemma localDAdd (s : Sec (spinBundle Q)) (x : M) (v w : Tangent M x) :
    localD Q x s x (v+w) = localD Q x s x v + localD Q x s x w := by
  have h : spinMatrix Q x x (v+w) = spinMatrix Q x x v + spinMatrix Q x x w := by
    simp only [spinMatrixEq,omegaAdd,Complex.ofReal_add,add_smul,Finset.sum_add_distrib,smul_add]
  have d' : vecDiff (coords Q x s) x (v+w) =
      vecDiff (coords Q x s) x v + vecDiff (coords Q x s) x w :=
    funext fun _ => map_add _ v w
  unfold localD
  rw [h,d',Matrix.add_mulVec]
  abel

lemma localDSmul (s : Sec (spinBundle Q)) (x : M) (r : ℝ) (v : Tangent M x) :
    localD Q x s x (r • v) = (r:ℂ) • localD Q x s x v := by
  have h : spinMatrix Q x x (r • v) = (r:ℂ) • spinMatrix Q x x v := by
    rw [spinMatrixEq,spinMatrixEq,smul_comm (r:ℂ) (1/4:ℂ)]
    simp only [omegaSmul,Complex.ofReal_mul,Finset.smul_sum,smul_smul]
  have d' : vecDiff (coords Q x s) x (r • v) =
      (r:ℂ) • vecDiff (coords Q x s) x v := by
    funext i
    rw [Complex.coe_smul]
    exact map_smul (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => coords Q x s y i) x) r v
  unfold localD
  rw [h,d',Matrix.smul_mulVec,smul_add]

def spinD (s : Sec (spinBundle Q)) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ ((spinBundle Q).fiber x) where
  toFun v := (spinCoords Q x x).symm (localD Q x s x v)
  map_add' v w := by rw [localDAdd,map_add]; rfl
  map_smul' r v := by rw [localDSmul,map_smul]; rfl

theorem spinDChart (a : M) {U : Set M} (ho : IsOpen U) {s : Sec (spinBundle Q)}
    (hs : (spinBundle Q).SectionOn U s) (x : M) (hx : x ∈ U) (ha : x ∈ Q.U a)
    (v : Tangent M x) :
    spinCoords Q a x (spinD Q s x v) = localD Q a s x v := by
  change spinCoords Q a x ((spinCoords Q x x).symm (localD Q x s x v)) = _
  rw [(spinAssociated Q).1 a x x ⟨ha,Q.covers x⟩,LinearEquiv.apply_symm_apply,
    localDTransition Q a x ho hs x hx ⟨ha,Q.covers x⟩]

theorem spinMatSmooth (a : M) {U : Set M} (ho : IsOpen U) (hu : U ⊆ Q.U a)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    matSmooth U (fun x => spinMatrix Q a x (X x)) := by
  intro I J
  simp only [spinMatrix,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply scalarMulOn contMDiffOn_const
  apply contMDiffOn_finsetSum
  intro i _
  apply contMDiffOn_finsetSum
  intro j _
  apply scalarMulOn _ contMDiffOn_const
  exact Complex.ofRealCLM.contMDiff.comp_contMDiffOn
    (g.smooth U ho _ _ (TensorCalculus.nabla_smooth g ho hX ((Q.smooth a i).mono hu))
      ((Q.smooth a j).mono hu))

theorem spinDSmooth (U : Set M) (ho : IsOpen U) (s : Sec (spinBundle Q))
    (X : TangentField M) (hs : (spinBundle Q).SectionOn U s) (hX : VectorFieldOn M U X) :
    (spinBundle Q).SectionOn U (fun x => spinD Q s x (X x)) := by
  intro a i
  let I := indexSpin M.dim i
  have hv := ho.inter (Q.opened a)
  have h : ScalarOn M (U ∩ Q.U a) (fun x => localD Q a s x (X x) I) := by
    apply ContMDiffOn.add
    · exact DeRhamSquare.dir_smooth hv (coordSmooth Q hs a I) (hX.mono Set.inter_subset_left)
    unfold Matrix.mulVec dotProduct
    apply contMDiffOn_finsetSum
    intro j _
    exact scalarMulOn (spinMatSmooth Q a hv Set.inter_subset_right
      (hX.mono Set.inter_subset_left) I j) (coordSmooth Q hs a j)
  exact h.congr fun x hx => congrFun (spinDChart Q a ho hs x hx.1 hx.2 (X x)) I
end Connection

section Connection
variable (Q : FrameLift g o false)

lemma diffAdd {x : M} {U : Set M} {f g : M → ℂ} (hu : U ∈ 𝓝 x)
    (hf : ScalarOn M U f) (hg : ScalarOn M U g) (v : Tangent M x) :
    diff (fun y => f y + g y) x v = diff f x v + diff g x v := by
  have h := ((hf.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt.add
    ((hg.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt
  change diff (f + g) x v = _
  unfold diff
  rw [h.mfderiv]
  rfl

lemma localDLocal (U : Set M) (ho : IsOpen U) (s t : Sec (spinBundle Q))
    (h : ∀ y ∈ U, s y = t y) (x : M) (hx : x ∈ U) (v : Tangent M x) :
    localD Q x s x v = localD Q x t x v := by
  have e (y : M) (hy : y ∈ U) : coords Q x s y = coords Q x t y :=
    congrArg (spinCoords Q x y) (h y hy)
  have he : vecDiff (coords Q x s) x v = vecDiff (coords Q x t) x v := by
    funext i
    exact diffCongr (eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => congrFun (e y hy) i) v
  unfold localD
  rw [he,e x hx]

lemma localDSum (U : Set M) (ho : IsOpen U) (s t : Sec (spinBundle Q))
    (hs : (spinBundle Q).SectionOn U s) (ht : (spinBundle Q).SectionOn U t)
    (x : M) (hx : x ∈ U) (v : Tangent M x) :
    localD Q x (fun y => s y + t y) x v = localD Q x s x v + localD Q x t x v := by
  have e : coords Q x (fun y => s y + t y) = coords Q x s + coords Q x t :=
    funext fun y => map_add (spinCoords Q x y) _ _
  have he : vecDiff (coords Q x s + coords Q x t) x v =
      vecDiff (coords Q x s) x v + vecDiff (coords Q x t) x v :=
    funext fun i => diffAdd ((ho.inter (Q.opened x)).mem_nhds ⟨hx,Q.covers x⟩)
      (coordSmooth Q hs x i) (coordSmooth Q ht x i) v
  unfold localD
  rw [e,he,Pi.add_apply,Matrix.mulVec_add]
  abel

lemma localDLeibniz (U : Set M) (ho : IsOpen U) (f : M → ℂ) (s : Sec (spinBundle Q))
    (hf : ScalarOn M U f) (hs : (spinBundle Q).SectionOn U s)
    (x : M) (hx : x ∈ U) (v : Tangent M x) :
    localD Q x (fun y => f y • s y) x v =
      diff f x v • coords Q x s x + f x • localD Q x s x v := by
  have e : coords Q x (fun y => f y • s y) = (fun y => f y • coords Q x s y) :=
    funext fun y => map_smul (spinCoords Q x y) _ _
  have he : vecDiff (fun y => f y • coords Q x s y) x v =
      diff f x v • coords Q x s x + f x • vecDiff (coords Q x s) x v :=
    funext fun i => diffMul ((ho.inter (Q.opened x)).mem_nhds ⟨hx,Q.covers x⟩)
      (hf.mono Set.inter_subset_left) (coordSmooth Q hs x i) v
  unfold localD
  rw [e,he,Matrix.mulVec_smul,smul_add,add_assoc]

def connection : (spinBundle Q).Connection where
  D := spinD Q
  smooth := spinDSmooth Q
  locality U ho s t _ _ h x hx := by
    apply LinearMap.ext
    intro v
    exact congrArg (spinCoords Q x x).symm (localDLocal Q U ho s t h x hx v)
  add U ho s t hs ht x hx := by
    apply LinearMap.ext
    intro v
    change (spinCoords Q x x).symm (localD Q x (fun y => s y + t y) x v) =
      (spinCoords Q x x).symm (localD Q x s x v) + (spinCoords Q x x).symm (localD Q x t x v)
    rw [localDSum Q U ho s t hs ht x hx v,map_add]
  leibniz U ho f s hf hs x hx v := by
    change (spinCoords Q x x).symm (localD Q x (fun y => f y • s y) x v) =
      diff f x v • s x + f x • (spinCoords Q x x).symm (localD Q x s x v)
    rw [localDLeibniz Q U ho f s hf hs x hx v,map_add,map_smul,map_smul,coords,
      LinearEquiv.symm_apply_apply]

theorem connectionChart (s : Sec (spinBundle Q)) (x : M) (v : Tangent M x) :
    spinCoords Q x x (covD (connection Q) s x v) = localD Q x s x v :=
  (spinCoords Q x x).apply_symm_apply _

theorem connectionFormula : SpinConnection Q (spinCoords Q) (fun _ _ _ => 0) (connection Q) := by
  refine ⟨by simp,?_⟩
  intro a U ho hu s hs x hx v I
  rw [zero_div,zero_mul,add_zero]
  exact congrFun (spinDChart Q a ho hs x hx (hu hx) v) I

end Connection

section Compatibility
variable (Q : FrameLift g o false)

theorem diffDot {x : M} {U : Set M} (hn : U ∈ 𝓝 x) {s t : M → Spinor n}
    (hs : ∀ i, ScalarOn M U (fun y => s y i)) (ht : ∀ i, ScalarOn M U (fun y => t y i))
    (v : Tangent M x) :
    diff (fun y => s y ⬝ᵥ star (t y)) x v =
      vecDiff s x v ⬝ᵥ star (t x) + s x ⬝ᵥ star (vecDiff t x v) := by
  have hc (i) : ScalarOn M U (fun y => star (t y i)) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (ht i)
  simp only [dotProduct,Pi.star_apply]
  rw [diffSum (fun i y => s y i * star (t y i)) hn
    (fun i => scalarMulOn (hs i) (hc i)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : diff (fun y => star (t y i)) x v = star (vecDiff t x v i) :=
    diffCLM hn (ht i) Complex.conjCLE.toContinuousLinearMap v
  rw [diffMul hn (hs i) (hc i),e]
  rfl

theorem skewDot {A : Mat n} (ha : Aᴴ = -A) (s t : Spinor n) :
    (A.mulVec s) ⬝ᵥ star t = -(s ⬝ᵥ star (A.mulVec t)) := by
  rw [Matrix.star_mulVec,ha,Matrix.vecMul_neg,dotProduct_neg,neg_neg,
    dotProduct_comm,Matrix.dotProduct_mulVec,dotProduct_comm]

theorem connectionUnitary : Unitary (bundleMetric Q) (connection Q) := by
  intro U ho s t hs ht x hx v
  have e : (fun y => (bundleMetric Q).h y (s y) (t y)) =ᶠ[𝓝 x]
      (fun y => coords Q x s y ⬝ᵥ star (coords Q x t y)) :=
    eventuallyEq_of_mem ((Q.opened x).mem_nhds (Q.covers x))
      fun y hy => spinForm_chart Q x y hy _ _
  have hn := (ho.inter (Q.opened x)).mem_nhds ⟨hx,Q.covers x⟩
  rw [diffCongr e,diffDot (s:=coords Q x s) (t:=coords Q x t) hn
    (coordSmooth Q hs x) (coordSmooth Q ht x)]
  change _ = spinForm Q x _ _ + spinForm Q x _ _
  unfold spinForm
  rw [connectionChart,connectionChart]
  simp only [localD,add_dotProduct,star_add,dotProduct_add,
    skewDot (spinMatrixSkew Q x x (Q.covers x) v),coords]
  abel

theorem vecDiffCongr {x : M} {s t : M → Spinor n} (e : s =ᶠ[𝓝 x] t) (v : Tangent M x) :
    vecDiff s x v = vecDiff t x v := by
  funext i
  exact diffCongr (e.mono fun y hy => congrFun hy i) v

lemma matrixConnectionRule (D F S : Mat n) (u w : Spinor n) :
    D.mulVec u + F.mulVec w + S.mulVec (F.mulVec u) =
      (D + (S*F-F*S)).mulVec u + F.mulVec (w + S.mulVec u) := by
  rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  abel

theorem connectionCompatible (U : Set M) (ho : IsOpen U) (X : TangentField M)
    (s : Sec (spinBundle Q)) (hX : VectorFieldOn M U X) (hs : (spinBundle Q).SectionOn U s)
    (x : M) (hx : x ∈ U) (v : Tangent M x) :
    covD (connection Q) (fun y => bundleAction Q y (X y) (s y)) x v =
      bundleAction Q x (leviCivita g X x v) (s x) +
        bundleAction Q x (X x) (covD (connection Q) s x v) := by
  let F := fun y => frameC Q x y (X y)
  have h : coords Q x (fun y => bundleAction Q y (X y) (s y)) =ᶠ[𝓝 x]
      (fun y => (F y).mulVec (coords Q x s y)) :=
    eventuallyEq_of_mem ((Q.opened x).mem_nhds (Q.covers x))
      fun y hy => actionInFrame Q x y hy _ _
  have hv := ho.inter (Q.opened x)
  have hn := hv.mem_nhds ⟨hx,Q.covers x⟩
  have hf : matSmooth (U ∩ Q.U x) F := vectorEntries Q ho hX x
  apply (spinCoords Q x x).injective
  rw [connectionChart,map_add,actionInFrame Q x x (Q.covers x),
    actionInFrame Q x x (Q.covers x),connectionChart]
  unfold localD
  rw [vecDiffCongr h,h.self_of_nhds,vecDiffMul (u:=coords Q x s) hn hf
    (coordSmooth Q hs x),matrixConnectionRule]
  have e := frameDerivative Q x hv Set.inter_subset_right
    (hX.mono Set.inter_subset_left) x ⟨hx,Q.covers x⟩ v
  unfold F
  rw [e]
  rfl

theorem gammaParallel (he : Even M.dim) (U : Set M) (ho : IsOpen U)
    (s : Sec (spinBundle Q)) (hs : (spinBundle Q).SectionOn U s)
    (x : M) (hx : x ∈ U) (v : Tangent M x) :
    covD (connection Q) (fun y => bundleGamma Q y (s y)) x v =
      bundleGamma Q x (covD (connection Q) s x v) := by
  let z : ℂ := o.sign x (Q.e x x)
  let G : Mat M.dim := z • volumeMatrix M.dim
  have h : coords Q x (fun y => bundleGamma Q y (s y)) =ᶠ[𝓝 x]
      (fun y => G.mulVec (coords Q x s y)) := by
    have hn := ((o.continuous _ (Q.opened x) _ (Q.smooth x)).continuousAt
      ((Q.opened x).mem_nhds (Q.covers x))).eventually_ne
      (show o.sign x (Q.e x x) ≠ -o.sign x (Q.e x x) by
        have a := o.unit x (Q.e x x)
        intro b
        have hz : o.sign x (Q.e x x) = 0 := by linarith
        simp [hz] at a)
    filter_upwards [hn,(Q.opened x).mem_nhds (Q.covers x)] with y hne hy
    have a := (abs_eq_abs.mp ((o.unit y (Q.e x y)).trans (o.unit x (Q.e x x)).symm)).resolve_right hne
    unfold coords G z
    rw [(gammaChart Q he).2 x y hy,a,Matrix.smul_mulVec]
  have hg : spinMatrix Q x x v * G = G * spinMatrix Q x x v := by
    unfold G
    rw [mul_smul_comm,smul_mul_assoc,spinMatrixEven Q he]
  have hn := (ho.inter (Q.opened x)).mem_nhds ⟨hx,Q.covers x⟩
  apply (spinCoords Q x x).injective
  rw [connectionChart,(gammaChart Q he).2 x x (Q.covers x),connectionChart]
  rw [← Matrix.smul_mulVec]
  change _ = G.mulVec (localD Q x s x v)
  unfold localD
  rw [vecDiffCongr h,h.self_of_nhds,vecDiffMul (u:=coords Q x s) hn (smoothConst G)
    (coordSmooth Q hs x),matrixConnectionRule,matDiffConst,hg,sub_self,add_zero,
    Matrix.zero_mulVec,zero_add]

end Compatibility

def spinModule (Q : FrameLift g o false) : CliffordModule g (spinBundle Q) where
  closed := Q.closed
  h := bundleMetric Q
  D := connection Q
  unitary := connectionUnitary Q
  c := bundleAction Q
  smooth := bundleSmooth Q
  clifford := bundleClifford Q
  skew := bundleSkew Q
  compatible := connectionCompatible Q

def spinGrading (Q : FrameLift g o false) (he : Even M.dim) : Grading (spinModule Q) where
  gamma := bundleGamma Q
  smooth U _ := gammaSmooth Q he U
  square := gammaSquare Q he
  symmetric := gammaSymmetric Q he
  parallel := gammaParallel Q he
  odd := gammaOdd Q he

theorem descent : Specs.IndexGeometry.GEO12.SpinAction.descent := by
  intro M g o Q
  exact ⟨spinBundle Q,spinCoords Q,spinModule Q,spinAssociated Q,spinMetric Q,
    spinAction Q,connectionFormula Q,fun he => ⟨spinGrading Q he,gammaChart Q he⟩⟩

end IndexGeometry.GEO12.SpinAction
