import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Abel

noncomputable section
namespace IndexGeometry.TOP08.BasedComplex
open KTheoryFoundations ElementaryBlockFactorization
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {A C B : BasedComplex G}
open private project_succ S_succ on_boundary read_put put_read put_off from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
open private killed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2

theorem ShearProof : ShearSpec.{u} := by
  intro G _ n P N _ pn np
  have nn : N * N = 0 := by
    calc
      _ = N * (P * N) := by rw [pn]
      _ = 0 := by rw [← mul_assoc,np,zero_mul]
  let U : FiniteGL ℤ[G] n := ⟨1+N,1-N,by simp [mul_sub,add_mul,nn],by simp [sub_mul,mul_add,nn]⟩
  refine ⟨U,rfl,?_⟩
  have eq : blockDiagonal U (1 : FiniteGL ℤ[G] n) =
      upperBlock P * lowerBlock N * upperBlock (-P) * lowerBlock (-N) := by
    apply Units.ext
    let e := Matrix.reindexRingEquiv ℤ[G] (finSumFinEquiv (m := n) (n := n))
    change e (Matrix.fromBlocks (1+N) 0 0 1) =
      e (Matrix.fromBlocks 1 P 0 1) * e (Matrix.fromBlocks 1 0 N 1) *
      e (Matrix.fromBlocks 1 (-P) 0 1) * e (Matrix.fromBlocks 1 0 (-N) 1)
    simp only [← map_mul, Matrix.fromBlocks_multiply]
    simp [add_mul,pn,np,add_comm]
  rw [blockDiagonal_one] at eq
  apply mem_elementarySubgroup.mpr
  refine ⟨_,_,?_, StableGL.ofFinite_blockGL (Nat.le_add_right n n) U⟩
  rw [eq]
  exact mul_mem (mul_mem (mul_mem (upperBlock_mem _) (lowerBlock_mem _))
    (upperBlock_mem _)) (lowerBlock_mem _)

private theorem dd (x : C.Total) : C.D (C.D x) = 0 := by
  funext i
  apply LinearMap.mem_ker.mp
  rw [C.exactAt]
  exact ⟨_, rfl⟩

private theorem chainTotal (f : Graded A C) (h : Chain f) (x : A.Total) :
    C.D (totalMap f x) = totalMap f (A.D x) := funext fun i => h i _

private theorem putTotal (f : Graded A C) (p : Bool) (x : A.Coord p) :
    C.put p (C.read p (totalMap f (A.put p x))) = totalMap f (A.put p x) := by
  apply put_read
  intro i h
  change f i (A.put p x i) = 0
  rw [put_off p x i h,map_zero]

private theorem putD (p : Bool) (x : C.Coord p) :
    C.put (!p) (C.blockMap C.D p x) = C.D (C.put p x) := by
  refine put_read (!p) (C.D (C.put p x)) ?_
  intro i h
  change C.d i (C.put p x (i+1)) = 0
  rw [put_off p x (i+1) (by cases p <;> simp at * <;> omega),map_zero]

private abbrev dm (C : BasedComplex G) (p : Bool) := (C.blockMap C.D p).toMatrixRight'

private theorem chainMatrix (f : Graded A C) (h : Chain f) (p : Bool) :
    parityMat f p * dm C p = dm A p * parityMat f (!p) := by
  unfold parityMat dm
  rw [← LinearMap.toMatrixRight'_comp,← LinearMap.toMatrixRight'_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change C.read (!p) (C.D (C.put p (C.read p (totalMap f (A.put p x))))) =
    C.read (!p) (totalMap f (A.put (!p) (A.blockMap A.D p x)))
  rw [putTotal,putD,chainTotal f h]

private theorem commuteMatrix (f : Graded A C) (h : Chain f)
    {L : A.Split} {M : C.Split} (k : Respects f L M) :
    parityMat f true * M.mat true = L.mat true * parityMat f (!true) := by
  unfold parityMat Split.mat
  rw [← LinearMap.toMatrixRight'_comp,← LinearMap.toMatrixRight'_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change C.read false ((C.D+M.S) (C.put true (C.read true (totalMap f (A.put true x))))) =
    C.read false (totalMap f (A.put (!true) (A.blockMap (A.D+L.S) true x)))
  rw [putTotal,(parityInverse L true x).2,LinearMap.add_apply,chainTotal f h,k,
    LinearMap.add_apply,map_add (totalMap f)]

private theorem diffMatrix (L : C.Split) (p : Bool) :
    dm C p * L.mat (!p) + L.mat p * dm C (!p) = (C.read (!!p) ∘ₗ C.put p).toMatrixRight' ∧
    dm C p * dm C (!p) = 0 := by
  have aux (x : C.Total) : (C.D+L.S) (C.D x) + C.D ((C.D+L.S) x) = x := by
    simp only [LinearMap.add_apply,map_add,dd,zero_add]
    rw [add_comm]
    exact (contraction L x).1
  unfold dm Split.mat
  constructor
  · rw [← LinearMap.toMatrixRight'_comp,← LinearMap.toMatrixRight'_comp,← map_add]
    congr 1
    apply LinearMap.ext
    intro x
    change C.read (!!p) ((C.D+L.S) (C.put (!p) (C.blockMap C.D p x))) +
      C.read (!!p) (C.D (C.put (!p) (C.blockMap (C.D+L.S) p x))) = _
    rw [putD,(parityInverse L p x).2,← map_add,aux]
    rfl
  · rw [← LinearMap.toMatrixRight'_comp,← map_zero LinearMap.toMatrixRight']
    congr 1
    apply LinearMap.ext
    intro x
    change C.read (!!p) (C.D (C.put (!p) (C.blockMap C.D p x))) = 0
    rw [putD,dd,map_zero]

private theorem clmul {n : ℕ} (U V : FiniteGL ℤ[G] n) :
    classOf (U * V) = classOf U + classOf V := by
  unfold classOf Wh.ofStable
  rw [map_mul,map_mul,map_mul]
  rfl

private theorem shearUnit {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℤ[G])
    (pp : P*P = P) (pq : P*Q = Q) (qp : Q*P = P) :
    ∃ U : FiniteGL ℤ[G] n, U.val = 1 + (Q-P) ∧ classOf U = 0 := by
  obtain ⟨U,h,k⟩ := ShearProof P (Q-P) pp (by rw [mul_sub,pq,pp]) (by rw [sub_mul,qp,pp,sub_self])
  exact ⟨U,h,Wh.ofStable_elementary k⟩

private theorem compareSquare {n : ℕ} (X Y : FiniteGL ℤ[G] n)
    (D E : Matrix (Fin n) (Fin n) ℤ[G])
    (dx : D * X.inv + X.val * E = 1) (ex : E * X.val + X.inv * D = 1)
    (dy : D * Y.inv + Y.val * E = 1) (ey : E * Y.val + Y.inv * D = 1)
    (de : D*E = 0) (ed : E*D = 0) : classOf X = classOf Y := by
  have reg (A B Z W : Matrix (Fin n) (Fin n) ℤ[G]) (h : A*Z + W*B = 1) (k : B*A = 0) :
      A*Z*A = A := by
    simpa only [add_mul,mul_assoc,k,mul_zero,add_zero,one_mul] using congrArg (· * A) h
  have a := reg _ _ _ _ dx ed
  have b := reg _ _ _ _ dy ed
  have c := reg _ _ _ _ ex de
  have d := reg _ _ _ _ ey de
  obtain ⟨U,hu,zu⟩ := shearUnit (D*X.inv) (D*Y.inv)
    (by rw [← mul_assoc,a]) (by rw [← mul_assoc,a]) (by rw [← mul_assoc,b])
  obtain ⟨V,hv,zv⟩ := shearUnit (E*X.val) (E*Y.val)
    (by rw [← mul_assoc,c]) (by rw [← mul_assoc,c]) (by rw [← mul_assoc,d])
  have eq : U * Y = X * V := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hu,hv,add_mul,sub_mul,one_mul,mul_add,mul_sub,mul_one,
      mul_assoc D Y.inv,Y.inv_val,mul_one,← mul_assoc X.val,← mul_assoc X.val,
      eq_sub_of_add_eq' dx,sub_mul,sub_mul,one_mul,one_mul,mul_assoc D X.inv X.val,
      X.inv_val,mul_one]
    abel
  simpa only [clmul,zu,zv,zero_add,add_zero] using (congrArg classOf eq).symm

private abbrev Mat (G : Type u) [Group G] (n m : ℕ) := Matrix (Fin n) (Fin m) ℤ[G]

private structure PairData {n m : ℕ} (X D : Mat G n m) (Z E : Mat G m n) (w : Wh G) : Prop where
  rank : n = m
  present : ∃ U : FiniteGL ℤ[G] n, U.val = square rank X ∧ w = classOf U
  xz : X*Z = 1
  dz : D*Z + X*E = 1
  ex : E*X + Z*D = 1
  de : D*E = 0
  ed : E*D = 0

private theorem pairData (L : C.Split) (P : Presentation L) :
    @PairData G _ (C.size true) (C.size false) (L.mat true) (dm C true)
      (L.mat false) (dm C false) (value L P) := by
  have h (p : Bool) : C.read p ∘ₗ C.put p = LinearMap.id := LinearMap.ext (read_put p)
  refine ⟨P.ranks,⟨P.unit,P.forward,rfl⟩,(matrixInverse L).1.1,?_,?_,
    (diffMatrix L true).2,(diffMatrix L false).2⟩
  · exact (diffMatrix L true).1.trans (show (C.read true ∘ₗ C.put true).toMatrixRight' = 1 by
      rw [h,LinearMap.toMatrixRight'_id])
  · exact (diffMatrix L false).1.trans (show (C.read false ∘ₗ C.put false).toMatrixRight' = 1 by
      rw [h,LinearMap.toMatrixRight'_id])

private theorem allowedZero {n : ℕ} {F : Mat G n n} (h : Allowed F) :
    ∃ U : FiniteGL ℤ[G] n, U.val = F ∧ classOf U = 0 := by
  obtain ⟨_,U,hU,k⟩ := h
  exact ⟨U,hU,congrArg Additive.ofMul (killed k)⟩

private theorem comparePair {n m r s : ℕ} {X D : Mat G n m} {Z E : Mat G m n}
    {Y H : Mat G r s} {W K : Mat G s r} {v w : Wh G}
    (a : PairData X D Z E v) (b : PairData Y H W K w)
    {F : Mat G n r} {J : Mat G m s} (f : Allowed F) (j : Allowed J)
    (fh : F * H = D * J) (jk : J * K = E * F) : v = w := by
  obtain rfl := a.rank
  obtain rfl := b.rank
  obtain rfl := f.choose
  obtain ⟨U,rfl,zU⟩ := allowedZero f
  obtain ⟨V,rfl,zV⟩ := allowedZero j
  obtain ⟨A,ha,rfl⟩ := a.present
  obtain ⟨B,hb,rfl⟩ := b.present
  change A.val = X at ha
  change B.val = Y at hb
  subst X Y
  have za : A.inv = Z := by rw [← one_mul Z,← A.inv_val,mul_assoc,a.xz,mul_one]
  have zb : B.inv = W := by rw [← one_mul W,← B.inv_val,mul_assoc,b.xz,mul_one]
  have aux (B P Q : FiniteGL ℤ[G] n) (I L R T : Mat G n n)
      (e : P.val * R = I * Q.val) (g : Q.val * T = L * P.val)
      (u : R * B.inv + B.val * T = 1) :
      I * (P * B * Q⁻¹).inv + (P * B * Q⁻¹).val * L = 1 := by
    have l : Q.inv * L = T * P.inv := by
      rw [← one_mul (T * P.inv),← Q.inv_val,← mul_assoc, mul_assoc Q.inv Q.val T,g,
        mul_assoc, mul_assoc,P.val_inv,mul_one]
    change I * (Q.val * (B.inv * P.inv)) + P.val * B.val * Q.inv * L = 1
    rw [← mul_assoc,← e,mul_assoc _ Q.inv,l,← mul_assoc,← mul_assoc,
      mul_assoc P.val R,mul_assoc P.val B.val,← add_mul,← mul_add,u,mul_one,P.val_inv]
  have t := compareSquare A (U * B * V⁻¹) D E (za.symm ▸ a.dz) (za.symm ▸ a.ex)
    (aux B U V D E H K fh jk (by rw [zb]; exact b.dz)) (by
      have eq : (U * B * V⁻¹).inv = (V * B⁻¹ * U⁻¹).val := by simp [mul_assoc]
      have eq' : (U * B * V⁻¹).val = (V * B⁻¹ * U⁻¹).inv := by simp [mul_assoc]
      rw [eq,eq']
      exact aux B⁻¹ V U E D K H jk fh (by change K * B.val + B.inv * H = 1; rw [zb]; exact b.ex)) a.de a.ed
  have zi : classOf V⁻¹ = 0 := by
    unfold classOf Wh.ofStable at *
    rw [map_inv,map_inv,map_inv]
    exact congrArg Neg.neg zV |>.trans neg_zero
  simpa only [clmul,zU,zi,zero_add,add_zero] using t

theorem ChangeProof : ChangeSpec.{u} := by
  intro G _ A C f h k L M P Q
  exact comparePair (pairData L P) (pairData M Q) (k true) (k false)
    (chainMatrix f h true) (chainMatrix f h false)

theorem IndependenceProof : IndependenceSpec.{u} := by
  intro G _ C L M P Q
  have one (n : ℕ) : Allowed (1 : Mat G n n) :=
    ⟨rfl,1,rfl,Subgroup.one_mem _⟩
  exact comparePair (pairData L P) (pairData M Q) (one _) (one _)
    (by rw [Matrix.one_mul,Matrix.mul_one]) (by rw [Matrix.one_mul,Matrix.mul_one])

private def onB (f : Graded A C) (h : Chain f) (i : ℤ) : A.B i →ₗ[ℤ[G]] C.B i :=
  (f i ∘ₗ (A.B i).subtype).codRestrict _ fun x => by
    obtain ⟨y,e⟩ := x.property
    exact ⟨f (i+1) y, (h i y).trans (congrArg (f i) e)⟩

private theorem respectsLift (f : Graded A C) (h : Chain f) (L : A.Split) (M : C.Split)
    (k : ∀ i b, M.lift i (onB f h i b) = f (i+1) (L.lift i b)) : Respects f L M := by
  intro x
  funext i
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  have proj : M.project j (f j (x j)) = onB f h j (L.project j (x j)) := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
    apply Subtype.ext
    change _ = f (i+1) (L.project (i+1) (x (i+1))).val
    have e : C.bd i (f (i+1) (x (i+1))) = onB f h i (A.bd i (x (i+1))) :=
      Subtype.ext (h i _)
    rw [project_succ,project_succ,e,k,map_sub]
  change M.S (totalMap f x) (j+1) = f (j+1) (L.S x (j+1))
  rw [S_succ,S_succ]
  change M.lift j (M.project j (f j (x j))) = _
  rw [proj,k]

private theorem reflectB (E : Extension A C B) (i : ℤ) (x : A.V i)
    (h : E.incl i x ∈ C.B i) : x ∈ A.B i := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  unfold BasedComplex.B at *
  rw [← C.exactAt,LinearMap.mem_ker,E.ci] at h
  rw [← A.exactAt,LinearMap.mem_ker,← E.ri j (A.d j x),h,map_zero]

theorem CompatibleProof : CompatibleSpec.{u} := by
  intro G _ A C B E L R
  let raw (i : ℤ) := E.sec (i+1) ∘ₗ R.lift i ∘ₗ onB E.quot E.cq i
  let err (i : ℤ) := (C.B i).subtype - C.d i ∘ₗ raw i
  have formula (i : ℤ) (x : C.B i) : err i x = x.val - C.d i (raw i x) := rfl
  have qraw (i : ℤ) (x : C.B i) :
      E.quot (i+1) (raw i x) = R.lift i (onB E.quot E.cq i x) := E.qs _ _
  have sub (i : ℤ) (x : C.B i) : E.incl i (E.ret i (err i x)) = err i x := by
    have h : E.quot i (err i x) = 0 := by
      rw [formula,map_sub,← E.cq,qraw,R.right]
      exact sub_self _
    simpa only [h,map_zero,add_zero] using E.decomp i (err i x)
  let corr (i : ℤ) : C.B i →ₗ[ℤ[G]] A.B i :=
    (E.ret i ∘ₗ err i).codRestrict _ fun x => by
      apply reflectB E
      rw [LinearMap.comp_apply,sub,formula]
      exact (C.B i).sub_mem x.property ⟨_,rfl⟩
  let M : C.Split := {
    lift := fun i => E.incl (i+1) ∘ₗ L.lift i ∘ₗ corr i + raw i
    right := by
      intro i x
      simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add]
      rw [E.ci,L.right]
      change E.incl i (E.ret i (err i x)) + C.d i (raw i x) = _
      rw [sub,formula,sub_add_cancel] }
  refine ⟨M,respectsLift _ E.ci L M ?_,respectsLift _ E.cq M R ?_⟩
  · intro i x
    have h : onB E.quot E.cq i (onB E.incl E.ci i x) = 0 := Subtype.ext (E.qi i _)
    have z : raw i (onB E.incl E.ci i x) = 0 := by
      simp only [raw,LinearMap.comp_apply,h,map_zero]
    have c : corr i (onB E.incl E.ci i x) = x := by
      apply Subtype.ext
      change E.ret i (err i (onB E.incl E.ci i x)) = x.val
      rw [formula,z,map_zero,sub_zero]
      exact E.ri _ _
    change E.incl (i+1) (L.lift i (corr i _)) + raw i (onB E.incl E.ci i x) = _
    rw [z,add_zero,c]
  · intro i x
    change _ = E.quot (i+1) (E.incl (i+1) (L.lift i (corr i x)) + raw i x)
    rw [map_add,E.qi,zero_add,qraw]

private theorem parityId (f : Graded A C) (g : Graded C A)
    (h : ∀ i x, g i (f i x) = x) (p : Bool) :
    parityMat f p * parityMat g p = 1 := by
  unfold parityMat
  rw [← LinearMap.toMatrixRight'_comp,← LinearMap.toMatrixRight'_id]
  congr 1
  apply LinearMap.ext
  intro x
  change A.read p (totalMap g (C.put p (C.read p (totalMap f (A.put p x))))) = x
  rw [putTotal, show totalMap g (totalMap f (A.put p x)) = A.put p x from funext fun i => h i _,
    read_put]

private theorem parityZero (f : Graded A C) (g : Graded C B)
    (h : ∀ i x, g i (f i x) = 0) (p : Bool) :
    parityMat f p * parityMat g p = 0 := by
  unfold parityMat
  rw [← LinearMap.toMatrixRight'_comp,← map_zero LinearMap.toMatrixRight']
  congr 1
  apply LinearMap.ext
  intro x
  change B.read p (totalMap g (C.put p (C.read p (totalMap f (A.put p x))))) = 0
  rw [putTotal, show totalMap g (totalMap f (A.put p x)) = 0 from funext fun i => h i _,map_zero]

private theorem blockClass {n m : ℕ} (X : FiniteGL ℤ[G] n) (Y : FiniteGL ℤ[G] m) :
    classOf (blockDiagonal X Y) = classOf X + classOf Y :=
  congrArg (WhiteheadGroup.mk G).toAdditive (KOne.addClass_blockDiagonal X Y)

open Matrix in
private theorem triangular {n m : ℕ} (X : FiniteGL ℤ[G] n) (Y : FiniteGL ℤ[G] m)
    (Z : FiniteGL ℤ[G] (n+m)) (T : Mat G m n)
    (h : Z.val = blockMatrix X.val 0 T Y.val) :
    classOf Z = classOf X + classOf Y := by
  let e := Matrix.reindexRingEquiv ℤ[G] (finSumFinEquiv (m := n) (n := m))
  let P := e (fromBlocks 0 0 0 1)
  let N := e (fromBlocks 0 0 (Y.inv * T) 0)
  obtain ⟨U,hu,zu⟩ := ShearProof P N (by simp [P,← map_mul,fromBlocks_multiply])
    (by simp [P,N,← map_mul,fromBlocks_multiply])
    (by simp [P,N,← map_mul,fromBlocks_multiply])
  have eq : Z = blockDiagonal X Y * U := by
    apply Units.ext
    rw [Units.val_mul,h,hu,mul_add,mul_one]
    change e (fromBlocks X.val 0 T Y.val) = e (fromBlocks X.val 0 0 Y.val) +
      e (fromBlocks X.val 0 0 Y.val) * e (fromBlocks 0 0 (Y.inv * T) 0)
    rw [← map_mul,← map_add,fromBlocks_multiply,fromBlocks_add]
    simp [← Matrix.mul_assoc]
  rw [eq,clmul,blockClass,show classOf U = 0 from Wh.ofStable_elementary zu,add_zero]

open Matrix
private abbrev stack {n m r : ℕ} (I : Mat G n r) (S : Mat G m r) : Mat G (n+m) r :=
  (fromRows I S).submatrix finSumFinEquiv.symm id

private abbrev side {n m r : ℕ} (R : Mat G r n) (Q : Mat G r m) : Mat G r (n+m) :=
  (fromCols R Q).submatrix id finSumFinEquiv.symm

private theorem stackSide {n m r : ℕ} (I : Mat G n r) (S : Mat G m r)
    (R : Mat G r n) (Q : Mat G r m) :
    stack I S * side R Q = blockMatrix (I*R) (I*Q) (S*R) (S*Q) := by
  unfold stack side
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,fromRows_mul_fromCols]
  rfl

private theorem stackMul {n m r s : ℕ} (I : Mat G n r) (S : Mat G m r) (Y : Mat G r s) :
    stack I S * Y = stack (I*Y) (S*Y) := by
  unfold stack
  rw [← fromRows_mul,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]

private theorem addMatrices {n m r n' m' r' : ℕ}
    {X : Mat G n n'} {Y : Mat G r r'} {Z : Mat G m m'}
    (a : n = n') (b : r = r') (c : m = m')
    (U : FiniteGL ℤ[G] n) (V : FiniteGL ℤ[G] r) (W : FiniteGL ℤ[G] m)
    (u : U.val = square a X) (v : V.val = square b Y) (w : W.val = square c Z)
    (I : Mat G n r) (J : Mat G n' r') (S : Mat G m r) (T : Mat G m' r')
    (Q : Mat G r m) (K : Mat G r' m') (R : Mat G r' n')
    (f : Allowed (stack I S)) (g : Allowed (stack J T))
    (ij : I * Y = X * J) (qk : Y * K = Q * Z)
    (jr : J * R = 1) (jk : J * K = 0) (tr : T * R = 0) (tk : T * K = 1)
    (sq : S * Q = 1) : classOf V = classOf U + classOf W := by
  subst n' r' m'
  obtain rfl := f.choose
  change U.val = X at u
  change V.val = Y at v
  change W.val = Z at w
  subst X Y Z
  obtain ⟨F,hF,zF⟩ := allowedZero f
  obtain ⟨H,hH,zH⟩ := allowedZero g
  have inv : H.inv = side R K := by
    have e : H.val * side R K = 1 := by
      rw [hH,stackSide,jr,jk,tr,tk]
      change Matrix.reindexRingEquiv ℤ[G] (finSumFinEquiv (m := n) (n := m))
        (fromBlocks 1 0 0 1) = 1
      rw [fromBlocks_one,map_one]
    rw [← one_mul (side R K),← H.inv_val,mul_assoc,e,mul_one]
  have h : F * V = (F * V * H⁻¹) * H := by simp [mul_assoc]
  have t := triangular U W (F * V * H⁻¹) (S * V.val * R) (by
    change F.val * V.val * H.inv = _
    rw [hF,inv,stackMul,stackSide,ij,Matrix.mul_assoc,jr,mul_one,Matrix.mul_assoc,jk,Matrix.mul_zero,
      Matrix.mul_assoc S V.val K,qk,← Matrix.mul_assoc S Q,sq,one_mul])
  have k := congrArg classOf h
  rw [clmul,zF,zero_add,clmul,t,zH,add_zero] at k
  exact k

theorem AdditionProof : AdditionSpec.{u} := by
  intro G _ A C B E h L M R P Q T
  obtain ⟨N,i,q⟩ := CompatibleProof E L R
  obtain ⟨V⟩ := hasPresentation N
  rw [IndependenceProof M N Q V]
  exact addMatrices P.ranks V.ranks T.ranks P.unit V.unit T.unit P.forward V.forward T.forward
    (parityMat E.incl true) (parityMat E.incl false) (parityMat E.sec true) (parityMat E.sec false)
    (parityMat E.quot true) (parityMat E.quot false) (parityMat E.ret false)
    (h true) (h false) (commuteMatrix _ E.ci i) (commuteMatrix _ E.cq q).symm
    (parityId _ _ E.ri false) (parityZero _ _ E.qi false) (parityZero _ _ E.rs false)
    (parityId _ _ E.qs false) (parityId _ _ E.qs true)

end IndexGeometry.TOP08.BasedComplex
