import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothCapDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothBoundaryOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ComponentFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothCapTorsion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import Batteries.Tactic.OpenPrivate

/-! # Simple Poincaré pairs

We work over the ring of one component at a time. The same tensor descent
used for changes of fundamental cycle applies to the natural homotopy
interchanging the factors of the diagonal. The cone of the resulting signed
adjoint is the reversed dual cone up to signed changes of basis.

For a compact smooth pair, the skeletal construction below supplies the
normalized comparisons used by the lifted dual blocks and subdivision.
-/

noncomputable section
namespace IndexGeometry.TOP08.SmoothPD
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells P202Specs.AlexanderWhitney P202Specs.CupProduct
open scoped TensorProduct Classical
open SmoothCapTorsion (cover pushL down evaluate evaluate_pure evaluate_diagonal
  evaluate_left evaluate_right NaturalTensor tensor_vanishes diagonal row_apply
  sign_cancel changeMap shift_value shift_right support_iff boundary_supported)

abbrev simplePair : PairType := SmoothPDSpec.simplePair

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {A B : Subcomplex X}
  {C D U V : Chains (Pi1 X b)} {p q n : ℕ}

lemma bar_bar {G : Type} [Group G] (x : RingOf G) : bar (bar x) = x :=
  (@DeckChains.conversion.{0,0} G _).1 x

variable (P : Model A b C) (Q : Model B b D)

lemma evaluate_swap (j : Fin (C.r p)) (k : Fin (D.r q))
    (z : Summand ℤ (TopCat.of (IdSpace b)) (TopCat.of (IdSpace b)) q p) :
    evaluate P Q j k ((TensorProduct.comm ℤ _ _) z) = bar (evaluate Q P k j z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [TensorProduct.comm_tmul, evaluate_pure, evaluate_pure,
      DeckChains.bar_mul, bar_bar]

lemma evaluate_interchange (w : ZChain (IdSpace b) n) (e : p+q=n)
    (j : Fin (C.r p)) (k : Fin (D.r q)) :
    evaluate P Q j k (interchange ℤ (TopCat.of (IdSpace b)) n
      (chainDiagonal ℤ (TopCat.of (IdSpace b)) n w) ⟨(p,q),e⟩) =
      ((-1 : ℤ)^(p*q)) • bar (entry Q P w q p (by omega) k j) := by
  rw [← evaluate_diagonal]
  change evaluate P Q j k (((-1 : ℤ)^(p*q)) • (TensorProduct.comm ℤ _ _) _) = _
  rw [map_smul, evaluate_swap]

/-- The coefficients of the second cap with flipped diagonal are the
signed conjugate transpose of those of the first cap. -/
theorem signedAdjoint {w : ZChain (IdSpace b) n} {E : Dual n C U} {F : Dual n D V}
    {f : SimpleMaps.Map U D} {g : SimpleMaps.Map V C}
    (hf : capMatrix false P Q w E f) (hg : capMatrix true Q P w F g)
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    g.app p (Pi.single (F.index q p (by omega) k) 1) j =
      ((-1 : ℤ)^(p*q)) • bar (f.app q (Pi.single (E.index p q (by omega) j) 1) k) := by
  rw [hg q p (by omega), hf p q e]
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.mul_comm q p]

/-- Use the same natural tensor homotopy in all degrees. -/
def diagonalH : DiagonalHomotopy.{0,0} ℤ :=
  Classical.choice (P202.CupProduct.diagonalHomotopy ℤ)

theorem difference (w : ZChain (IdSpace b) (n+1)) (e : p+q=n+1)
    (j : Fin (C.r p)) (k : Fin (D.r q)) :
    entry P Q w p q e j k - ((-1 : ℤ)^(p*q)) • bar (entry Q P w q p (by omega) k j) =
      evaluate P Q j k (totalBoundary ℤ (cover b) (cover b) (n+1)
        (diagonalH.hom (cover b) (n+1) w) ⟨(p,q),e⟩) +
      evaluate P Q j k (diagonalH.hom (cover b) n
        (chainBoundary ℤ (cover b) n w) ⟨(p,q),e⟩) := by
  rw [← evaluate_diagonal, ← evaluate_interchange, ← map_sub, ← map_add]
  exact congrArg (fun f => evaluate P Q j k (f w ⟨(p,q),e⟩))
    (diagonalH.succ (cover b) n)

open Set

def homTensor (n : ℕ) : NaturalTensor n (n+1) :=
  ⟨fun X => diagonalH.hom X n,fun f => diagonalH.naturality f n⟩

abbrev correction (e : p+q=n+1) (j : Fin (C.r p)) (k : Fin (D.r q)) :=
  SmoothCapTorsion.tensor P Q (homTensor n) e j k

theorem difference_relative
    (w : ZChain (IdSpace b) (n+1))
    (hw : relCycle A.carrier (pushL (down b) (n+1) w) ∨
      relCycle B.carrier (pushL (down b) (n+1) w))
    (e : p+q=n+1) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    entry P Q w p q e j k - ((-1 : ℤ)^(p*q)) • bar (entry Q P w q p (by omega) k j) =
      evaluate P Q j k (totalBoundary ℤ (cover b) (cover b) (n+1)
        (diagonalH.hom (cover b) (n+1) w) ⟨(p,q),e⟩) := by
  rw [difference, add_eq_left]
  apply tensor_vanishes P Q (homTensor n) e j k (chainBoundary ℤ (cover b) n w)
  rw [show pushL (down b) n (chainBoundary ℤ (cover b) n w) =
      chainBoundary ℤ (TopCat.of X) n (pushL (down b) (n+1) w) from
    congrArg (fun f => ModuleCat.Hom.hom f w) (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (down b)) n).symm]
  exact hw

def RowFormula (w : ZChain (IdSpace b) n) (E : Dual n C U)
    (i : ℤ) (L : U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1)) : Prop :=
    ∀ (p q : ℕ) (e : p+q=n+1) (t : i+1=q) (j : Fin (C.r p)) (k : Fin (D.r q)),
      L (Pi.single (E.index p i (by omega) j) 1) (Fin.cast (congrArg D.r t.symm) k) =
        ((-1 : ℤ)^p) • correction P Q e j k w

/-- Signed cap of the diagonal homotopy, including its value on
cochains one degree above the fundamental dimension. -/
theorem homotopyRows (w : ZChain (IdSpace b) n) (E : Dual n C U) :
    ∃ h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1),
    ∀ i, RowFormula P Q w E i (h i) := by
  refine (Classical.skolem (p := RowFormula P Q w E)).mp ?_
  intro i
  by_cases ok : ∃ p q : ℕ, p+q=n+1 ∧ i+1=q
  · obtain ⟨p,q,e,t⟩ := ok
    let a := E.index p i (by omega)
    let d := finCongr (congrArg D.r t.symm)
    let M : Matrix (Fin (U.r i)) (Fin (D.r (i+1))) (RingOf (Pi1 X b)) :=
      fun j k => ((-1 : ℤ)^p) • correction P Q e (a.symm j) (d.symm k) w
    refine ⟨M.toLinearMapRight',?_⟩
    intro u v eu tv j k
    obtain rfl : v = q := by omega
    obtain rfl : u = p := by omega
    change M.toLinearMapRight' (Pi.single (a j) 1) (d k) = _
    change (LinearMap.toMatrixRight' (M.toLinearMapRight')) (a j) (d k) = _
    rw [show LinearMap.toMatrixRight' (M.toLinearMapRight') = M from LinearEquiv.apply_symm_apply _ _]
    simp [M]
  · refine ⟨0,?_⟩
    intro p q e t
    exact (ok ⟨p,q,e,t⟩).elim

lemma left_term (w : ZChain (IdSpace b) n) (E : Dual n C U)
    (h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1))
    (hh : ∀ i, RowFormula P Q w E i (h i))
    (i : ℤ) (t : i+1=q) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    h i (U.d i (Pi.single (E.index p (i+1) (by omega) j) 1))
        (Fin.cast (congrArg D.r t.symm) k) =
      evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
        (diagonalH.hom (cover b) n w ⟨(p+1,q),by omega⟩)) := by
  rw [row_apply, evaluate_left]
  let a := E.index (p+1) i (by omega)
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro l _
  unfold a
  erw [E.diff p i (by omega) j l, hh i (p+1) q (by omega) t l k]
  exact sign_cancel p _ _

lemma right_term (w : ZChain (IdSpace b) n) (E : Dual n C U)
    (h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1))
    (hh : ∀ i, RowFormula P Q w E i (h i))
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    D.d q (h q (Pi.single (E.index p q (by omega) j) 1)) k =
      ((-1 : ℤ)^p) • evaluate P Q j k (rightBoundary ℤ (cover b) (cover b) p q
        (diagonalH.hom (cover b) n w ⟨(p,q+1),by omega⟩)) := by
  erw [row_apply (D.d q), evaluate_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he := hh q p (q+1) (by omega) rfl j l
  change h q (Pi.single (E.index p q (by omega) j) 1) l = _ at he
  rw [he,smul_mul_assoc]
  rfl

theorem tensorDifference
    (w : ZChain (IdSpace b) n)
    (hw : relCycle A.carrier (pushL (down b) n w) ∨ relCycle B.carrier (pushL (down b) n w))
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    entry P Q w p q e j k - ((-1 : ℤ)^(p*q)) • bar (entry Q P w q p (by omega) k j) =
      evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
        (diagonalH.hom (cover b) n w ⟨(p+1,q),by omega⟩)) +
      ((-1 : ℤ)^p) • evaluate P Q j k (rightBoundary ℤ (cover b) (cover b) p q
        (diagonalH.hom (cover b) n w ⟨(p,q+1),by omega⟩)) := by
  rw [← map_smul (evaluate P Q j k), ← map_add]
  cases n with
  | succ n => exact difference_relative P Q w hw e j k
  | zero =>
    rw [← evaluate_diagonal, ← evaluate_interchange, ← map_sub]
    exact congrArg (fun f => evaluate P Q j k (f w ⟨(p,q),e⟩)) (diagonalH.zero (cover b))

/-- Capping with the tensor homotopy realizes the interchange on based
cellular chains, with a homotopy in every integer degree. -/
theorem flipCap
    (w : ZChain (IdSpace b) n)
    (hw : relCycle A.carrier (pushL (down b) n w) ∨ relCycle B.carrier (pushL (down b) n w))
    (E : Dual n C U) (f : SimpleMaps.Map U D) (r : Bool) (hf : capMatrix r P Q w E f) :
    ∃ g : SimpleMaps.Map U D, capMatrix (!r) P Q w E g ∧ Homotopic g f := by
  obtain ⟨h,hh⟩ := homotopyRows P Q w E
  let u := if r then -h else h
  obtain ⟨g,hg⟩ := changeMap f u
  refine ⟨g,?_,u,hg⟩
  intro p q e j k
  obtain ⟨i,t⟩ : ∃ i : ℤ, i+1=q := ⟨q-1,by omega⟩
  have eq := congrFun (hg i (Pi.single (E.index p (i+1) (by omega) j) 1))
    (Fin.cast (congrArg D.r t.symm) k)
  rw [Pi.add_apply,Pi.add_apply,shift_value E f _ _ t (by omega) j k,
    shift_value E g _ _ t (by omega) j k,shift_right E u _ _ t (by omega) j k,hf p q e] at eq
  have hd := tensorDifference P Q w hw e j k
  rw [← left_term P Q w E h hh i t e j k, ← right_term P Q w E h hh e j k] at hd
  cases r
  · simp only [u, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at eq ⊢
    rw [eq] at hd
    exact (by linear_combination (norm := abel) hd)
  · simp only [u, ite_true, Pi.neg_apply, LinearMap.neg_apply, map_neg, Bool.not_true,
      Bool.false_eq_true, ite_false] at eq ⊢
    exact (by linear_combination (norm := abel) -eq - hd)

lemma projected_cycle {R : Subcomplex X} (hR : R.carrier = A.carrier ∪ (connectedComponent b)ᶜ)
    (c : PDSpec.cycles (X := TopCat.of X) A.carrier n) (y : ZChain X n)
    (h : supported (connectedComponent b)ᶜ (c.val-y)) : relCycle R.carrier y := by
  cases n with
  | zero => trivial
  | succ n =>
    let d := chainBoundary ℤ (TopCat.of X) n
    have hc : supported A.carrier (d c.val) :=
      (support_iff A.carrier _).mpr c.property
    have hr : supported (connectedComponent b)ᶜ (d (c.val-y)) := boundary_supported _ _ h
    change supported _ (d y)
    rw [hR]
    intro s hs
    by_cases ht : s ∈ (d c.val).support
    · exact fun u => Or.inl (hc s ht u)
    have hy : s ∈ (d (c.val-y)).support := by
      rw [map_sub, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp ht,
        zero_sub, neg_ne_zero]
      exact Finsupp.mem_support_iff.mp hs
    exact fun u => Or.inr (hr s hy u)

lemma projected_cycle_side {R : Subcomplex X} (hR : R.carrier = A.carrier ∪ (connectedComponent b)ᶜ)
    (c : PDSpec.cycles (X := TopCat.of X) A.carrier n) (y : ZChain X n)
    (h : supported (connectedComponent b)ᶜ (c.val-y)) (T : Subcomplex X) (r : Bool) :
    relCycle (if r then R else T).carrier y ∨ relCycle (if r then T else R).carrier y := by
  have hy := projected_cycle hR c y h
  cases r
  · exact Or.inr hy
  · exact Or.inl hy

theorem flipZero (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n)
    (b : X) (r flip : Bool) (h : zeroAt A z b r flip) : zeroAt A z b r (!flip) := by
  obtain ⟨R,T,hR,hT,c,w,hc,hw,C,D,U,P,Q,E,f,hf,ht⟩ := h
  refine ⟨R,T,hR,hT,c,w,hc,hw,C,D,U,P,Q,E,?_⟩
  have hrel := projected_cycle_side hR c _ hw T r
  obtain ⟨g,hg,he⟩ := flipCap P Q w hrel E f flip hf
  exact ⟨g,hg,(chainHomotopyProof g f he 0).mpr ht⟩

theorem diagonal_independence (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n)
    (b : X) (r : Bool) : zeroAt A z b r true ↔ zeroAt A z b r false :=
  ⟨flipZero A z b r true, flipZero A z b r false⟩

namespace Adjoint
open KTheoryFoundations StableGL WhiteheadGroup
open scoped MonoidAlgebra
variable {G : Type} [Group G] {m l : ℕ}

/-- Conjugate transpose in the oriented group ring. -/
def dagger (a : Matrix (Fin n) (Fin m) ℤ[G]) : Matrix (Fin m) (Fin n) ℤ[G] :=
  fun i j => bar (a j i)

lemma dagger_mul (a : Matrix (Fin n) (Fin m) ℤ[G]) (b : Matrix (Fin m) (Fin l) ℤ[G]) :
    dagger (a * b) = dagger b * dagger a := by
  ext i j : 2
  simp only [dagger,Matrix.mul_apply,map_sum,DeckChains.bar_mul]

@[simp] lemma bar_one : bar (1 : ℤ[G]) = 1 := by
  rw [MonoidAlgebra.one_def, DeckChains.bar_single, inv_one]

@[simp] lemma dagger_one : dagger (1 : Matrix (Fin n) (Fin n) ℤ[G]) = 1 := by
  ext i j : 2
  by_cases he : i = j <;> simp [dagger, Matrix.one_apply, he, Ne.symm]

def unit (a : FiniteGL ℤ[G] n) : FiniteGL ℤ[G] n :=
  ⟨dagger a.val, dagger a.inv,
    by rw [← dagger_mul, a.inv_val, dagger_one],
    by rw [← dagger_mul, a.val_inv, dagger_one]⟩

lemma unit_block (h : n ≤ m) (a : FiniteGL ℤ[G] n) :
    unit (blockGL h a) = blockGL h (unit a) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change bar ((blockGL h a).val j i) = _
  rw [blockGL_apply, blockGL_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
    simp [hi,hj,unit,dagger,Matrix.one_apply,eq_comm,apply_ite bar]

def stage (G : Type) [Group G] (n : ℕ) : FiniteGL ℤ[G] n →* WhiteheadGroup G where
  toFun a := mk G (KOne.of (ofFinite n (unit a)))
  map_one' := by
    rw [show unit (1 : FiniteGL ℤ[G] n) = 1 from Units.ext dagger_one]
    simp
  map_mul' a b := by
    rw [show unit (a*b) = unit b * unit a from Units.ext (dagger_mul a.val b.val),
      map_mul,map_mul,map_mul,mul_comm]

def stable (G : Type) [Group G] : StableGL ℤ[G] →* WhiteheadGroup G :=
  StableGL.lift (stage G) (by
    intro n m h a
    change mk G (KOne.of (ofFinite m (unit (blockGL h a)))) = _
    rw [unit_block, ofFinite_blockGL]
    rfl)

lemma signed (s : ℤˣ) (g : G) :
    unit (FiniteGL.unitDiagonal (n := 1) le_rfl (signedUnit G (s,g))) =
      FiniteGL.unitDiagonal le_rfl (signedUnit G (s,g⁻¹)) := by
  apply Units.ext
  ext i j : 2
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [unit,dagger,FiniteGL.unitDiagonal_val]

/-- The dual of a matrix representing zero Whitehead torsion still
represents zero, with no restriction on the group. -/
theorem zero (a : FiniteGL ℤ[G] n) (ha : BasedComplex.classOf a = 0) :
    BasedComplex.classOf (unit a) = 0 := by
  obtain ⟨s,g,h⟩ := (mk_eq_one_iff G (KOne.of (ofFinite n a))).mp
    (congrArg Additive.toMul ha)
  have he := congrArg (Abelianization.lift (stable G)) h
  change mk G (KOne.of (ofFinite 1 (unit (FiniteGL.unitDiagonal le_rfl (signedUnit G (s,g)))))) =
    mk G (KOne.of (ofFinite n (unit a))) at he
  rw [signed] at he
  exact congrArg Additive.ofMul (he.symm.trans (mk_signedClass G (s,g⁻¹)))

end Adjoint

namespace Adjoint
open KTheoryFoundations BasedComplex
open scoped MonoidAlgebra
open private PairData PairData.mk PairData.rank PairData.present PairData.xz PairData.dz
  PairData.ex PairData.de PairData.ed pairData comparePair dm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4
variable {G : Type} [Group G] {m : ℕ}
  {X D : Matrix (Fin n) (Fin m) ℤ[G]} {Z E : Matrix (Fin m) (Fin n) ℤ[G]}

lemma dagger_add (x y : Matrix (Fin n) (Fin m) ℤ[G]) :
    dagger (x+y) = dagger x + dagger y :=
  Matrix.ext fun i j => map_add bar (x j i) (y j i)

@[simp] lemma dagger_zero : dagger (0 : Matrix (Fin n) (Fin m) ℤ[G]) = 0 :=
  Matrix.ext fun _ _ => map_zero bar

private theorem reverseParity (a : PairData X D Z E 0) : PairData Z E X D 0 := by
  obtain rfl := PairData.rank a
  obtain ⟨u,h,hu⟩ := PairData.present a
  change u.val = X at h
  subst X
  have hz : u.inv = Z := by rw [← one_mul Z,← u.inv_val,mul_assoc,PairData.xz a,mul_one]
  refine PairData.mk rfl ⟨u⁻¹,hz,?_⟩ (by rw [← hz,u.inv_val]) (PairData.ex a)
    (PairData.dz a) (PairData.ed a) (PairData.de a)
  unfold classOf Wh.ofStable at *
  rw [map_inv,map_inv,map_inv]
  exact neg_zero.symm.trans (congrArg Neg.neg hu)

private theorem conjugate (a : PairData X D Z E 0) :
    PairData (dagger X) (dagger D) (dagger Z) (dagger E) 0 := by
  obtain rfl := PairData.rank a
  obtain ⟨u,h,hu⟩ := PairData.present a
  change u.val = X at h
  subst X
  have hz : u.inv = Z := by rw [← one_mul Z,← u.inv_val,mul_assoc,PairData.xz a,mul_one]
  refine PairData.mk rfl ⟨unit u,rfl,(zero u hu.symm).symm⟩ ?_ ?_ ?_ ?_ ?_
  · rw [← dagger_mul,← hz,u.inv_val,dagger_one]
  · rw [add_comm,← dagger_mul,← dagger_mul,← dagger_add,PairData.ex a,dagger_one]
  · rw [add_comm,← dagger_mul,← dagger_mul,← dagger_add,PairData.dz a,dagger_one]
  · rw [← dagger_mul,PairData.ed a,dagger_zero]
  · rw [← dagger_mul,PairData.de a,dagger_zero]

abbrev oppositeD (K : BasedComplex G) (p : Bool) : Matrix (Fin (K.size (!p))) (Fin (K.size p)) ℤ[G] :=
  match p with
  | true => dm K false
  | false => dm K true

/-- A dual cone may preserve or exchange the two parities. Only the
differential matrices have to be compared, independently of the splits. -/
theorem dual_zero {K J : BasedComplex G} (L : K.Split) (P : Presentation L)
    (M : J.Split) (Q : Presentation M) (hv : value L P = 0)
    (p : Bool)
    {F : Matrix (Fin (K.size (!p))) (Fin (J.size true)) ℤ[G]}
    {H : Matrix (Fin (K.size p)) (Fin (J.size false)) ℤ[G]}
    (hf : Allowed F) (hh : Allowed H)
    (odd : F * dm J true = dagger (dm K p) * H)
    (even : H * dm J false = dagger (oppositeD K p) * F) : value M Q = 0 := by
  have a := pairData L P
  rw [hv] at a
  symm
  cases p
  · exact comparePair (conjugate (reverseParity a)) (pairData M Q) hf hh odd even
  · exact comparePair (conjugate a) (pairData M Q) hf hh odd even

end Adjoint

namespace Adjoint
open BasedComplex
open private dm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4
open private putSingle from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open scoped MonoidAlgebra

variable {G : Type} [Group G] {K J : BasedComplex G} {d : ℤ}

structure Reversal (d : ℤ) (K J : BasedComplex G) where
  idx : ∀ i j : ℤ, i+j=d → Fin (K.r i) ≃ Fin (J.r j)
  w : ∀ i, Fin (K.r i) → Transport.Weight G
  boundary : ∀ i j (e : i+(j+1)=d) x y,
    Transport.unit (w i x) *
      J.d j (Pi.single (idx i (j+1) e x) 1) (idx (i+1) j (by omega) y) =
      bar (K.d i (Pi.single y 1) x) * Transport.unit (w (i+1) y)

namespace Reversal
variable (a : Reversal d K J) {s t : Bool}
def Matches (d : ℤ) (s t : Bool) : Prop :=
  ((if s then 1 else 0 : ℤ) + (if t then 1 else 0)) % 2 = d%2

lemma complementary (h : Matches d s t) : Matches d (!s) (!t) := by
  cases s <;> cases t <;> simp [Matches] at * <;> omega

def degrees (h : Matches d s t) :
    {i : ℤ // i%2 = (if s then 1 else 0)} ≃ {i : ℤ // i%2 = (if t then 1 else 0)} where
  toFun i := ⟨d-i.val,by
    have hi := i.property
    cases s <;> cases t <;> simp [Matches] at h hi ⊢ <;> omega⟩
  invFun j := ⟨d-j.val,by
    have hj := j.property
    cases s <;> cases t <;> simp [Matches] at h hj ⊢ <;> omega⟩
  left_inv _ := Subtype.ext (by dsimp; omega)
  right_inv _ := Subtype.ext (by dsimp; omega)

def perm (h : Matches d s t) : Fin (K.size s) ≃ Fin (J.size t) :=
  (K.order s).trans ((Equiv.sigmaCongr (degrees h)
    (fun i => a.idx i.val (d-i.val) (by omega))).trans (J.order t).symm)

def wt (s : Bool) (j : Fin (K.size s)) : Transport.Weight G :=
  a.w (K.order s j).1.val (K.order s j).2

lemma perm_order (h : Matches d s t) (x : Fin (K.size s)) :
    J.order t (a.perm h x) = ⟨degrees h (K.order s x).1,
      a.idx _ (d-(K.order s x).1.val) (by omega) (K.order s x).2⟩ :=
  (J.order t).apply_symm_apply _

lemma entry (h : Matches d s t) (x : Fin (K.size s)) (y : Fin (K.size (!s))) :
    Transport.unit (a.wt s x) * dm J t (a.perm h x) (a.perm (complementary h) y) =
    bar (oppositeD K s y x) * Transport.unit (a.wt (!s) y) := by
  have ent (u : Bool) (z : Fin (K.size (!u))) (r : Fin (K.size u)) :
      oppositeD K u z r = K.d (K.order u r).1.val
        (K.put (!u) (Pi.single z 1) ((K.order u r).1.val+1)) (K.order u r).2 := by
    cases u <;> rfl
  have ent' (z : Fin (J.size t)) (r : Fin (J.size (!t))) :
      dm J t z r = J.d (J.order (!t) r).1.val
        (J.put t (Pi.single z 1) ((J.order (!t) r).1.val+1)) (J.order (!t) r).2 := rfl
  rw [ent,ent',putSingle,putSingle,perm_order,perm_order]
  unfold wt
  have aux (i j m n : ℤ) (hi : i+m=d) (hj : j+n=d) (r : Fin (K.r i)) (l : Fin (K.r j)) :
      Transport.unit (a.w i r) *
        J.d n (Pi.single (M := fun k => J.V k) m (Pi.single (a.idx i m hi r) 1) (n+1))
          (a.idx j n hj l) =
        bar (K.d i (Pi.single (M := fun k => K.V k) j (Pi.single l 1) (i+1)) r) *
          Transport.unit (a.w j l) := by
    by_cases e : i+1=j
    · subst j
      obtain rfl : m = n+1 := by omega
      rw [Pi.single_eq_same,Pi.single_eq_same]
      exact a.boundary i n hi r l
    rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne (show n+1 ≠ m by omega),map_zero,map_zero]
    simp
  exact aux _ _ _ _ (by dsimp [degrees]; omega) (by dsimp [degrees]; omega)
    (K.order s x).2 (K.order (!s) y).2

lemma matrix (h : Matches d s t) :
    Transport.mono (a.perm h) (a.wt s) * dm J t =
      dagger (oppositeD K s) * Transport.mono (a.perm (complementary h)) (a.wt (!s)) := by
  apply Matrix.ext
  intro x j
  obtain ⟨y,rfl⟩ := (a.perm (complementary h)).surjective j
  simp [Matrix.mul_apply, Transport.mono, ite_mul, mul_ite, dagger, a.entry h]

include a in
theorem preserves_zero (L : K.Split) (P : Presentation L) (M : J.Split) (Q : Presentation M)
    (hv : value L P = 0) : value M Q = 0 := by
  by_cases he : d%2 = 0
  · have h : Matches d true true := by simp [Matches,he]
    exact dual_zero L P M Q hv false (Transport.monoAllowed _ _) (Transport.monoAllowed _ _)
      (a.matrix h) (a.matrix (complementary h))
  · have h : Matches d false true := by simp [Matches]; omega
    exact dual_zero L P M Q hv true (Transport.monoAllowed _ _) (Transport.monoAllowed _ _)
      (a.matrix h) (a.matrix (complementary h))

end Reversal
end Adjoint

namespace Adjoint
open scoped MonoidAlgebra
variable {G : Type} [Group G] {L M U V : Chains G}
def sign (i : ℤ) := (-1 : ℤ)^(i%2).toNat

lemma sign_mul (i j : ℤ) : sign i * sign j = sign (i+j) := by
  unfold sign
  have h (a : ℤ) : a%2 = 0 ∨ a%2 = 1 := by omega
  rcases h i with a|a <;> rcases h j with b|b <;> rcases h (i+j) with c|c <;>
    first | solve | omega | norm_num [a,b,c]

lemma sign_sq (i : ℤ) : sign i * sign i = 1 := by
  rw [sign_mul,sign,show (i+i)%2=0 by omega]
  rfl

lemma sign_nat (i : ℕ) : sign i = (-1 : ℤ)^i := by
  induction i with
  | zero => rfl
  | succ i hi =>
    rw [Nat.cast_succ,← sign_mul,hi,pow_succ]
    rfl

lemma byEntries {I J : Type} [Fintype I] [DecidableEq I] (a : I → J → RingOf G) :
    ∃ f : (I → RingOf G) →ₗ[RingOf G] (J → RingOf G), ∀ i j, f (Pi.single i 1) j = a i j := by
  let A := Matrix.of a
  refine ⟨A.toLinearMapRight', fun i j => ?_⟩
  change LinearMap.toMatrixRight' (A.toLinearMapRight') i j = _
  rw [show LinearMap.toMatrixRight' (A.toLinearMapRight') = A from LinearEquiv.apply_symm_apply _ _]
  rfl

lemma extRows {I J : Type} [Fintype I] [DecidableEq I]
    (f g : (I → RingOf G) →ₗ[RingOf G] (J → RingOf G))
    (h : ∀ i j, f (Pi.single i 1) j = g (Pi.single i 1) j) : f = g :=
  LinearMap.toMatrixRight'.injective (Matrix.ext h)

abbrev rank (n : ℕ) (L : Chains G) (i : ℤ) := L.r (n-i)
def reverseIndex (n : ℕ) (L : Chains G) (p i : ℤ) (e : p+i=n) :
    Fin (L.r p) ≃ Fin (rank n L i) := finCongr (congrArg L.r (by omega))

abbrev Diff (r : ℤ → ℕ) (G : Type) [Group G] (i : ℤ) :=
  (Fin (r (i+1)) → RingOf G) →ₗ[RingOf G] (Fin (r i) → RingOf G)

def dualEntries (n : ℕ) (L : Chains G) (i : ℤ) (d : Diff (rank n L) G i) :=
  ∀ p (e : p+(i+1)=n) j k,
    d (Pi.single (reverseIndex n L p (i+1) e j) 1) (reverseIndex n L (p+1) i (by omega) k) =
      sign (p+1) • bar (L.d p (Pi.single k 1) j)

lemma dualDiff (n : ℕ) (L : Chains G) (i : ℤ) :
    ∃ d : Diff (rank n L) G i, dualEntries n L i d := by
  let p : ℤ := n-(i+1)
  let a := reverseIndex n L p (i+1) (by dsimp [p];omega)
  let b := reverseIndex n L (p+1) i (by dsimp [p];omega)
  obtain ⟨d,hd⟩ := byEntries (fun j k => sign (p+1) • bar (L.d p (Pi.single (b.symm k) 1) (a.symm j)))
  refine ⟨d,?_⟩
  intro q e j k
  have h : q = p := by dsimp [p];omega
  subst q
  change d (Pi.single (a j) 1) (b k) = _
  rw [hd,a.symm_apply_apply,b.symm_apply_apply]

theorem dualExists (n : ℕ) (L : Chains G) : ∃ U : Chains G, Nonempty (Dual n L U) := by
  choose d hd using dualDiff n L
  have hb : ∃ a b : ℤ, ∀ i, i < a ∨ b < i → rank n L i = 0 := by
    obtain ⟨a,b,h⟩ := L.bounded
    exact ⟨n-b,n-a,fun i hi => h _ (by omega)⟩
  have dd (i : ℤ) (x : Fin (rank n L (i+1+1)) → RingOf G) : d i (d (i+1) x) = 0 := by
    let p : ℤ := n-(i+1+1)
    have e : p+(i+1+1)=n := by dsimp [p];omega
    suffices (d i).comp (d (i+1)) = 0 from DFunLike.congr_fun this x
    apply extRows
    intro j k
    obtain ⟨u,rfl⟩ := (reverseIndex n L p (i+1+1) e).surjective j
    obtain ⟨v,rfl⟩ := (reverseIndex n L (p+1+1) i (by omega)).surjective k
    rw [LinearMap.comp_apply,row_apply (d i),← Equiv.sum_comp
      (reverseIndex n L (p+1) (i+1) (by omega))]
    have hz := congrFun (L.dd p (Pi.single v 1)) u
    erw [row_apply (L.d p)] at hz
    change _ = 0
    have hc := congrArg (fun z => sign (p+1) • sign (p+1+1) • bar z) hz
    simp only [map_sum, DeckChains.bar_mul, Finset.smul_sum, Pi.zero_apply, map_zero,
      smul_zero] at hc
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro l _
    rw [hd (i+1) p e,hd i (p+1) (by omega),smul_mul_assoc,mul_smul_comm]
  exact ⟨⟨rank n L,hb,d,dd⟩,⟨⟨reverseIndex n L,fun p i => hd i p⟩⟩⟩
end Adjoint

namespace Adjoint
open scoped MonoidAlgebra
variable {G : Type} [Group G] {L M U V : Chains G}

def adjRows (E : Dual n L U) (F : Dual n M V) (f : SimpleMaps.Map U M)
    (i : ℤ) (u : V.V i →ₗ[RingOf G] L.V i) :=
  ∀ q (e : q+i=n) j k,
    u (Pi.single (F.index q i e j) 1) k =
      sign (i*q) • bar (f.app q (Pi.single (E.index i q (by omega) k) 1) j)

lemma adjRows_exists (E : Dual n L U) (F : Dual n M V) (f : SimpleMaps.Map U M) (i : ℤ) :
    ∃ u, adjRows E F f i u := by
  let q : ℤ := n-i
  let a := F.index q i (by dsimp [q];omega)
  let b := E.index i q (by dsimp [q];omega)
  obtain ⟨u,hu⟩ := byEntries (fun j k =>
    sign (i*q) • bar (f.app q (Pi.single (b k) 1) (a.symm j)))
  refine ⟨u,?_⟩
  intro p e j k
  have h : p = q := by dsimp [q];omega
  subst p
  change u (Pi.single (a j) 1) k = _
  rw [hu,a.symm_apply_apply]

theorem adjoint_exists (E : Dual n L U) (F : Dual n M V) (f : SimpleMaps.Map U M) :
    ∃ g : SimpleMaps.Map V L, ∀ i, adjRows E F f i (g.app i) := by
  choose u hu using adjRows_exists E F f
  refine ⟨⟨u,?_⟩,hu⟩
  intro i x
  suffices (L.d i).comp (u (i+1)) = (u i).comp (V.d i) from DFunLike.congr_fun this x
  apply extRows
  intro j k
  let q : ℤ := n-(i+1)
  have e : q+(i+1)=n := by dsimp [q];omega
  obtain ⟨a,rfl⟩ := (F.index q (i+1) e).surjective j
  have hc := congrFun (f.comm q (Pi.single (E.index i (q+1) (by omega) k) 1)) a
  erw [row_apply (M.d q),row_apply (f.app q),← Equiv.sum_comp (E.index (i+1) q (by omega))] at hc
  have h := congrArg (fun z => sign (q+1+i*(q+1)) • bar z) hc.symm
  simp only [map_sum, Finset.smul_sum, DeckChains.bar_mul] at h
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  erw [row_apply (L.d i),row_apply (u i),← Equiv.sum_comp (F.index (q+1) i (by omega))]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro l _
    rw [hu (i+1) q e, E.diff i q (by omega), map_zsmul,bar_bar,smul_mul_assoc,mul_smul_comm]
    change _ = sign _ • sign (i+1) • _
    rw [smul_smul,sign_mul,show q+1+i*(q+1)+(i+1)=(i+1)*q+2*(i+1) by ring]
    rw [show sign ((i+1)*q+2*(i+1)) = sign ((i+1)*q) by
      unfold sign; rw [show ((i+1)*q+2*(i+1))%2=((i+1)*q)%2 by omega]]
  · intro l _
    rw [F.diff q i e,hu i (q+1) (by omega),smul_mul_assoc,mul_smul_comm,smul_smul,
      ← sign_mul]
    rfl

theorem flipped_matrix {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
    {A B : Subcomplex X} {C D U V : Chains (Pi1 X b)}
    {P : Model A b C} {Q : Model B b D} {w : ZChain (IdSpace b) n}
    {E : Dual n C U} {F : Dual n D V} {f : SimpleMaps.Map U D} {g : SimpleMaps.Map V C}
    (hf : capMatrix false P Q w E f) (hg : ∀ i, adjRows E F f i (g.app i)) :
    capMatrix true Q P w F g := by
  intro p q e j k
  rw [hg q p (by omega),hf q p (by omega)]
  rw [← Nat.cast_mul,sign_nat,Nat.mul_comm q p]
  rfl
end Adjoint

namespace Adjoint
open scoped MonoidAlgebra
open private project_succ on_boundary from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
variable {G : Type} [Group G] {K : BasedComplex G}

def functional {m l : ℕ} (e : Fin m ≃ Fin l) (w : Fin m → Transport.Weight G)
    (x : Fin l → RingOf G) : (Fin m → RingOf G) →ₗ[RingOf G] RingOf G :=
  (Pi.basisFun (RingOf G) (Fin m)).constr ℤ fun i =>
    bar (x (e i) * Transport.unit (w i)⁻¹)

lemma functional_single {m l : ℕ} (e : Fin m ≃ Fin l) (w : Fin m → Transport.Weight G)
    (x : Fin l → RingOf G) (i : Fin m) :
    functional e w x (Pi.single i 1) = bar (x (e i) * Transport.unit (w i)⁻¹) := by
  rw [← Pi.basisFun_apply, functional, Module.Basis.constr_basis]

lemma functional_bijective {m l : ℕ} (e : Fin m ≃ Fin l) (w : Fin m → Transport.Weight G) :
    Function.Bijective (functional e w) := by
  constructor
  · intro x y h
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    have he := DFunLike.congr_fun h (Pi.single i 1)
    rw [functional_single,functional_single] at he
    have eq := congrArg (· * Transport.unit (w i)) (bar.injective he)
    have hi := Transport.timesInv (w i)⁻¹
    rw [inv_inv] at hi
    rwa [mul_assoc,mul_assoc,hi,mul_one,mul_one] at eq
  · intro f
    refine ⟨fun j => bar (f (Pi.single (e.symm j) 1)) * Transport.unit (w (e.symm j)),?_⟩
    apply (Pi.basisFun (RingOf G) (Fin m)).ext
    intro i
    rw [Pi.basisFun_apply,functional_single,e.symm_apply_apply,mul_assoc,
      Transport.timesInv,mul_one,bar_bar]

lemma functional_comm {m l r s : ℕ}
    (e : Fin m ≃ Fin r) (a : Fin m → Transport.Weight G)
    (f : Fin l ≃ Fin s) (b : Fin l → Transport.Weight G)
    (d : (Fin l → RingOf G) →ₗ[RingOf G] (Fin m → RingOf G))
    (δ : (Fin r → RingOf G) →ₗ[RingOf G] (Fin s → RingOf G))
    (h : ∀ i j, Transport.unit (a i) * δ (Pi.single (e i) 1) (f j) =
      bar (d (Pi.single j 1) i) * Transport.unit (b j))
    (x : Fin r → RingOf G) :
    functional f b (δ x) = (functional e a x).comp d := by
  apply (Pi.basisFun (RingOf G) (Fin l)).ext
  intro j
  rw [Pi.basisFun_apply,functional_single,row_apply δ,← Equiv.sum_comp e, Finset.sum_mul,
    map_sum,LinearMap.comp_apply]
  have hj : d (Pi.single j 1) =
      ∑ i, d (Pi.single j 1) i • (Pi.single i (1 : RingOf G)) := by
    ext i : 1
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hj,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,functional_single,smul_eq_mul,← bar_bar (d _ i),← DeckChains.bar_mul]
  apply bar.injective
  rw [bar_bar]
  have hi := Transport.timesInv (a i)⁻¹
  rw [inv_inv] at hi
  have ht := congrArg (fun z => Transport.unit (a i)⁻¹ * z * Transport.unit (b j)⁻¹) (h i j)
  rw [← mul_assoc,hi,one_mul,mul_assoc,mul_assoc,Transport.timesInv,mul_one] at ht
  rw [mul_assoc,ht,mul_assoc,bar_bar]

theorem exact_reversal {d : ℤ} {r : ℤ → ℕ} (δ : ∀ i, Diff r G i)
    (e : ∀ i j : ℤ, i+j=d → Fin (K.r i) ≃ Fin (r j))
    (w : ∀ i, Fin (K.r i) → Transport.Weight G)
    (h : ∀ i j (a : i+(j+1)=d) x y,
      Transport.unit (w i x) * δ j (Pi.single (e i (j+1) a x) 1) (e (i+1) j (by omega) y) =
        bar (K.d i (Pi.single y 1) x) * Transport.unit (w (i+1) y))
    (L : K.Split) (j : ℤ) : LinearMap.ker (δ j) = LinearMap.range (δ (j+1)) := by
  let i := d-(j+1+1)
  have a : i+(j+1+1)=d := by dsimp [i]; omega
  let T := functional (e i (j+1+1) a) (w i)
  let U := functional (e (i+1) (j+1) (by omega)) (w (i+1))
  let V := functional (e (i+1+1) j (by omega)) (w (i+1+1))
  have hu : Function.Bijective U := functional_bijective _ _
  have hv : Function.Bijective V := functional_bijective _ _
  have ht : Function.Bijective T := functional_bijective _ _
  have c (x) : U (δ (j+1) x) = (T x).comp (K.d i) :=
    functional_comm _ _ _ _ _ _ (h i (j+1) a) x
  have b (x) : V (δ j x) = (U x).comp (K.d (i+1)) :=
    functional_comm _ _ _ _ _ _ (h (i+1) j (by omega)) x
  have vz : V 0 = 0 := by
    apply (Pi.basisFun (RingOf G) _).ext
    intro k
    simp [V,functional_single]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range,← hv.1.eq_iff,b,vz]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := ht.2 ((U x).comp ((L.lift i).comp (L.project i)))
    refine ⟨y,hu.1 ?_⟩
    rw [c,hy]
    apply LinearMap.ext
    intro z
    have hz := DFunLike.congr_fun hx (L.lift (i+1) (L.project (i+1) z))
    rw [LinearMap.comp_apply,L.right,project_succ,map_sub,LinearMap.zero_apply] at hz
    have hp : L.project i (K.d i z) = K.bd i z := by
      exact on_boundary L i (K.bd i z)
    simp only [LinearMap.comp_apply,hp]
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨y,rfl⟩
    rw [c]
    apply LinearMap.ext
    intro z
    have hz : K.d i (K.d (i+1) z) = 0 := LinearMap.mem_ker.mp (by
      rw [K.exactAt]; exact ⟨z,rfl⟩)
    simp [hz]

end Adjoint

namespace Adjoint
open scoped MonoidAlgebra
open private joinRows joinBasis shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G] {L M U V : Chains G}

abbrev Blocks (U M : Chains G) (i : ℤ) := Fin (M.r (i+1)) ⊕ Fin (U.r i)
def block (f : SimpleMaps.Map U M) (i : ℤ) :
    Blocks U M (i+1) → Blocks U M i → RingOf G
  | .inl x, .inl y => M.d (i+1) (Pi.single x 1) y
  | .inl _, .inr _ => 0
  | .inr x, .inl y => f.app (i+1) (Pi.single x 1) y
  | .inr x, .inr y => -U.d i (Pi.single x 1) y

abbrev Join (U M : Chains G) (r : ℤ → ℕ) (i : ℤ) :=
  (M.V (i+1) × U.V i) ≃ₗ[RingOf G] (Fin (r (i+1)) → RingOf G)

structure Layout (f : SimpleMaps.Map U M) (r : ℤ → ℕ) (d : ∀ i, Diff r G i) where
  e : ∀ i, Join U M r i
  σ : ∀ i, Blocks U M i ≃ Fin (r (i+1))
  left : ∀ i j, e i (Pi.single j 1,0) = Pi.single (σ i (.inl j)) 1
  right : ∀ i j, e i (0,Pi.single j 1) = Pi.single (σ i (.inr j)) 1
  boundary : ∀ i y x, d (i+1) (e (i+1) (y,x)) =
    e i (M.d (i+1) y + f.app (i+1) x,-U.d i x)

variable {r : ℤ → ℕ} {δ : ∀ i, Diff r G i} {f : SimpleMaps.Map U M}

lemma Layout.read (a : Layout f r δ) (i : ℤ) (y : M.V (i+1)) (x : U.V i) (z : Blocks U M i) :
    a.e i (y,x) (a.σ i z) = Sum.elim y x z := by
  have eq : a.e i = joinRows (a.σ i) := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    rintro ⟨v,w⟩
    have l : (a.e i).toLinearMap.comp (LinearMap.inl _ _ _) =
        (joinRows (G := G) (a.σ i)).toLinearMap.comp (LinearMap.inl _ _ _) := by
      apply (Pi.basisFun _ _).ext
      intro j
      rw [Pi.basisFun_apply]
      exact (a.left i j).trans ((joinBasis _).1 j).symm
    have h : (a.e i).toLinearMap.comp (LinearMap.inr _ _ _) =
        (joinRows (G := G) (a.σ i)).toLinearMap.comp (LinearMap.inr _ _ _) := by
      apply (Pi.basisFun _ _).ext
      intro j
      rw [Pi.basisFun_apply]
      exact (a.right i j).trans ((joinBasis _).2 j).symm
    rw [show (v,w) = (v,0)+(0,w) by simp,map_add,map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun l v) (DFunLike.congr_fun h w)
  rw [eq]
  change Sum.elim y x ((a.σ i).symm (a.σ i z)) = _
  rw [Equiv.symm_apply_apply]

lemma Layout.entry (a : Layout f r δ) (i : ℤ) (x : Blocks U M (i+1)) (y : Blocks U M i) :
    δ (i+1) (Pi.single (a.σ (i+1) x) 1) (a.σ i y) = block f i x y := by
  cases x with
  | inl j =>
    rw [← a.left,a.boundary,a.read]
    cases y <;> simp [block]
  | inr j =>
    rw [← a.right,a.boundary,a.read]
    cases y <;> simp [block]

theorem layout_of_cone {K : BasedComplex G} (a : Cone f K) : Nonempty (Layout f K.r K.d) := by
  choose σ h using a.basis
  exact ⟨⟨a.e,σ,fun i => (h i).1,fun i => (h i).2,a.boundary⟩⟩

theorem raw_cone (g : SimpleMaps.Map V L) :
    ∃ s : ℤ → ℕ, (∃ a b : ℤ, ∀ i, i < a ∨ b < i → s i = 0) ∧
      ∃ d : ∀ i, Diff s G i, Nonempty (Layout g s d) := by
  let s := fun i : ℤ => L.r i + V.r (i-1)
  refine ⟨s,?_,?_⟩
  · obtain ⟨a,b,h⟩ := V.bounded
    obtain ⟨c,d,k⟩ := L.bounded
    refine ⟨min (a+1) c, max (b+1) d,fun i hi => ?_⟩
    unfold s
    rw [h _ (by omega),k _ (by omega)]
  · let σ (i : ℤ) : Blocks V L i ≃ Fin (s (i+1)) :=
      finSumFinEquiv.trans (finCongr (by simp [s]))
    let e (i : ℤ) : Join V L s i := joinRows (σ i)
    obtain ⟨d,hd⟩ := shiftExists (Diff s G) (fun i =>
      (e i).toLinearMap.comp ((coneD (V.d i) (L.d (i+1)) (g.app (i+1))).comp
        (e (i+1)).symm.toLinearMap))
    refine ⟨d,⟨⟨e,σ,fun i => (joinBasis _).1,fun i => (joinBasis _).2,?_⟩⟩⟩
    intro i y x
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
end Adjoint

namespace Adjoint
open scoped MonoidAlgebra
variable {G : Type} [Group G] {L M U V : Chains G}
  {f : SimpleMaps.Map U M} {g : SimpleMaps.Map V L}

def tri (i : ℤ) := (i*(i-1))/2
lemma tri_succ (i : ℤ) : tri (i+1) = tri i + i := by
  unfold tri
  rw [show (i+1)*(i+1-1)=i*(i-1)+2*i by ring]
  omega

def weight (G : Type) [Group G] (i : ℤ) : Transport.Weight G :=
  (⟨sign i,sign i,sign_sq i,sign_sq i⟩,1)

lemma unit_weight (i : ℤ) : Transport.unit (weight G i) = sign i • (1 : RingOf G) := by
  change MonoidAlgebra.single 1 (sign i) = _
  rw [MonoidAlgebra.one_def,MonoidAlgebra.smul_single]
  simp

def blockWeight (n : ℕ) (i : ℤ) : Blocks U M i → Transport.Weight G
  | .inl _ => weight G (tri (i+1))
  | .inr _ => weight G (tri i+i*(n-i))

def swap (E : Dual n L U) (F : Dual n M V) (i j : ℤ) (e : i+(j+1)=n) :
    Blocks U M i ≃ Blocks V L j :=
  (Equiv.sumCongr (F.index (i+1) j (by omega)) (E.index (j+1) i (by omega)).symm).trans
    (Equiv.sumComm _ _)

lemma neg_sign (i : ℤ) : sign (i+1) = -sign i := by
  rw [← sign_mul,show sign 1 = -1 by rfl,mul_neg_one]

lemma swap_blocks (E : Dual n L U) (F : Dual n M V) (hg : ∀ i, adjRows E F f i (g.app i))
    (i j : ℤ) (e : i+1+(j+1)=n) (x : Blocks U M i) (y : Blocks U M (i+1)) :
    Transport.unit (blockWeight n i x) *
        block g j (swap E F i (j+1) (by omega) x) (swap E F (i+1) j e y) =
      bar (block f i y x) * Transport.unit (blockWeight n (i+1) y) := by
  rcases x with x|x <;> rcases y with y|y
  · change Transport.unit (weight G (tri (i+1))) *
      (-V.d j (Pi.single (F.index (i+1) (j+1) e x) 1)
          (F.index (i+1+1) j (by omega) y)) =
      bar (M.d (i+1) (Pi.single y 1) x) * Transport.unit (weight G (tri (i+1+1)))
    rw [unit_weight,unit_weight,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      F.diff (i+1) j e]
    change sign _ • (-(sign (i+1+1) • _)) = _
    rw [neg_sign,neg_smul,neg_neg,smul_smul,sign_mul,tri_succ (i+1)]
  · obtain ⟨v,rfl⟩ := (E.index (j+1) (i+1) (by omega)).surjective y
    change Transport.unit (weight G (tri (i+1))) *
      g.app (j+1) (Pi.single (F.index (i+1) (j+1) e x) 1)
        ((E.index (j+1) (i+1) _).symm (E.index (j+1) (i+1) _ v)) =
      bar (f.app (i+1) (Pi.single (E.index (j+1) (i+1) _ v) 1) x) *
        Transport.unit (weight G (tri (i+1)+(i+1)*(n-(i+1))))
    rw [Equiv.symm_apply_apply,hg (j+1) (i+1) e,unit_weight,unit_weight,smul_mul_assoc,
      one_mul,mul_smul_comm,mul_one,smul_smul,sign_mul,mul_comm (j+1),
      show (n : ℤ)-(i+1) = j+1 by omega]
  · change _ * (0 : RingOf G) = bar 0 * _
    rw [map_zero,zero_mul,mul_zero]
  · obtain ⟨u,rfl⟩ := (E.index (j+1+1) i (by omega)).surjective x
    obtain ⟨v,rfl⟩ := (E.index (j+1) (i+1) (by omega)).surjective y
    change Transport.unit (weight G (tri i+i*(n-i))) *
      L.d (j+1) (Pi.single ((E.index (j+1+1) i _).symm (E.index (j+1+1) i _ u)) 1)
        ((E.index (j+1) (i+1) _).symm (E.index (j+1) (i+1) _ v)) =
      bar (-U.d i (Pi.single (E.index (j+1) (i+1) _ v) 1) (E.index (j+1+1) i _ u)) *
        Transport.unit (weight G (tri (i+1)+(i+1)*(n-(i+1))))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,E.diff (j+1) i (by omega),
      map_neg,map_zsmul,bar_bar,unit_weight,unit_weight,smul_mul_assoc,one_mul,
      mul_smul_comm,mul_one]
    change _ = sign _ • (-(sign (j+1+1) • _))
    have he : tri (i+1)+(i+1)*(n-(i+1)) = tri i+i*(n-i)+(j+1) := by
      rw [tri_succ,← e]
      ring
    rw [neg_sign,neg_smul,neg_neg,he,← sign_mul (tri i+i*(n-i)) (j+1),← mul_smul,mul_assoc,sign_sq,mul_one]
end Adjoint

namespace Adjoint
open private shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G] {L M U V : Chains G}
  {f : SimpleMaps.Map U M} {g : SimpleMaps.Map V L}

theorem adjoint_simple (E : Dual n L U) (F : Dual n M V) (hg : ∀ i, adjRows E F f i (g.app i))
    (hf : SimpleMaps.torsion f 0) : SimpleMaps.torsion g 0 := by
  obtain ⟨K,c,T,P,hP⟩ := hf
  obtain ⟨a⟩ := layout_of_cone c
  obtain ⟨r,hr,δ,⟨b⟩⟩ := raw_cone g
  let d := (n : ℤ)+1
  let I (i j : ℤ) := i+j=d → (Fin (K.r i) ≃ Fin (r j))
  let m (i j : ℤ) : I (i+1) (j+1) := fun h =>
    (a.σ i).symm.trans ((swap E F i j (by dsimp [d] at h;omega)).trans (b.σ j))
  have aux (i : ℤ) := shiftExists (I (i+1)) (m i)
  choose e he using aux
  obtain ⟨idx,hi⟩ := shiftExists (fun i => ∀ j, I i j) e
  obtain ⟨w,hw⟩ := shiftExists (fun i => Fin (K.r i) → Transport.Weight G)
    (fun i x => blockWeight n i ((a.σ i).symm x))
  have bd (u v : ℤ) (h : u+(v+1)=d) (x : Fin (K.r u)) (y : Fin (K.r (u+1))) :
      Transport.unit (w u x) * δ v (Pi.single (idx u (v+1) h x) 1) (idx (u+1) v (by omega) y) =
        bar (K.d u (Pi.single y 1) x) * Transport.unit (w (u+1) y) := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, i+1=u := ⟨u-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, j+1=v := ⟨v-1,by omega⟩
    obtain ⟨x,rfl⟩ := (a.σ i).surjective x
    obtain ⟨y,rfl⟩ := (a.σ (i+1)).surjective y
    rw [hw,hw,hi i,hi (i+1),he,he]
    simp only [m,Equiv.trans_apply,Equiv.symm_apply_apply]
    have ha := a.entry i y x
    rw [b.entry]
    erw [ha]
    exact swap_blocks E F hg i j (by dsimp [d] at h; omega) x y
  let J := BasedComplex.ofBounded r hr δ (exact_reversal δ idx w bd T)
  let rev : Reversal d K J := ⟨idx,w,bd⟩
  let cone : Cone g J :=
    ⟨b.e,fun i => ⟨b.σ i,b.left i,b.right i⟩,b.boundary⟩
  obtain ⟨S⟩ := BasedComplex.hasSplit J
  obtain ⟨Q⟩ := BasedComplex.hasPresentation S
  exact ⟨J,cone,S,Q,rev.preserves_zero T P S Q hP⟩

end Adjoint

/-- For the same lifted sum and the same based cellular models, the
opposite cap is chain homotopic to the signed adjoint of the given cap. -/
theorem cap_homotopic_adjoint (w : ZChain (IdSpace b) n)
    (hw : relCycle A.carrier (pushL (down b) n w) ∨ relCycle B.carrier (pushL (down b) n w))
    {E : Dual n C U} {F : Dual n D V} {f : SimpleMaps.Map U D} {g : SimpleMaps.Map V C}
    (hf : capMatrix false P Q w E f) (hg : capMatrix false Q P w F g) :
    ∃ a : SimpleMaps.Map V C, (∀ i, Adjoint.adjRows E F f i (a.app i)) ∧ Homotopic g a := by
  obtain ⟨a,ha⟩ := Adjoint.adjoint_exists E F f
  obtain ⟨g',hg',h⟩ := flipCap Q P w hw.symm F a true (Adjoint.flipped_matrix hf ha)
  refine ⟨a,ha,?_⟩
  rw [SmoothCapTorsion.cap_unique Q P w F g g' hg hg']
  exact h

/-- The two cap maps have equivalent vanishing conditions even with the
models, bases, dual complexes and representative all fixed. -/
theorem cap_torsion_iff (w : ZChain (IdSpace b) n)
    (hw : relCycle A.carrier (pushL (down b) n w) ∨ relCycle B.carrier (pushL (down b) n w))
    {E : Dual n C U} {F : Dual n D V} {f : SimpleMaps.Map U D} {g : SimpleMaps.Map V C}
    (hf : capMatrix false P Q w E f) (hg : capMatrix false Q P w F g) :
    SimpleMaps.torsion f 0 ↔ SimpleMaps.torsion g 0 := by
  constructor
  · intro ht
    obtain ⟨a,ha,h⟩ := cap_homotopic_adjoint P Q w hw hf hg
    exact (chainHomotopyProof g a h 0).mpr (Adjoint.adjoint_simple E F ha ht)
  · intro ht
    obtain ⟨a,ha,h⟩ := cap_homotopic_adjoint Q P w hw.symm hg hf
    exact (chainHomotopyProof f a h 0).mpr (Adjoint.adjoint_simple F E ha ht)

lemma entry_boundary (w : ZChain (IdSpace b) (n+1))
    (hw : relCycle A.carrier (pushL (down b) (n+1) w) ∨
      relCycle B.carrier (pushL (down b) (n+1) w))
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    (∑ l : Fin (C.r (p+1)), bar (C.d p (Pi.single l 1) j) *
        entry P Q w (p+1) q (by omega) l k) +
    (-1 : ℤ)^p • (∑ l : Fin (D.r (q+1)), entry P Q w p (q+1) (by omega) j l *
        D.d q (Pi.single l 1) k) = 0 := by
  have h := tensor_vanishes P Q (diagonal n) e j k (chainBoundary ℤ (cover b) n w)
  have h0 : pushL (down b) n (chainBoundary ℤ (cover b) n w) =
      chainBoundary ℤ (TopCat.of X) n (pushL (down b) (n+1) w) :=
    congrArg (fun f => ModuleCat.Hom.hom f w)
      (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (down b)) n).symm
  specialize h (by rw [h0]; exact hw)
  have he := DFunLike.congr_fun (P202.CupProduct.chainDiagonal_boundary ℤ (cover b) n) w
  have hz := (congrArg (fun z : Total ℤ (cover b) (cover b) n =>
      evaluate P Q j k (z ⟨(p,q),e⟩)) he).trans h
  change evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p+1,q),by omega⟩) +
    (-1 : ℤ)^p • rightBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p,q+1),by omega⟩)) = 0 at hz
  rw [map_add,map_smul,evaluate_left,evaluate_right] at hz
  simpa only [cover,evaluate_diagonal] using hz

lemma cap_rows (w : ZChain (IdSpace b) n) (E : Dual n C U) :
    ∃ u : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V i,
      ∀ p q : ℕ, ∀ (e : p+q=n) j k,
        u q (Pi.single (E.index p q (by omega) j) 1) k = entry P Q w p q e j k := by
  let R (i : ℤ) := U.V i →ₗ[RingOf (Pi1 X b)] D.V i
  have aux (i : ℤ) : ∃ a : R i, ∀ p q : ℕ, ∀ (e : p+q=n) (t : i=q) j k,
      (t ▸ a : R q) (Pi.single (E.index p q (by omega) j) 1) k = entry P Q w p q e j k := by
    by_cases ok : ∃ p q : ℕ, p+q=n ∧ i=q
    · obtain ⟨p,q,e,rfl⟩ := ok
      let a := E.index p q (by omega)
      obtain ⟨v,hv⟩ := Adjoint.byEntries (fun j k => entry P Q w p q e (a.symm j) k)
      refine ⟨v,?_⟩
      intro p' q' e' t j k
      obtain rfl : q' = q := by omega
      obtain rfl : p' = p := by omega
      change v (Pi.single (a j) 1) k = _
      rw [hv,Equiv.symm_apply_apply]
    · exact ⟨0,fun p q e t => (ok ⟨p,q,e,t⟩).elim⟩
  choose u hu using aux
  exact ⟨u,fun p q e => hu q p q e rfl⟩

theorem cellular_cap (w : ZChain (IdSpace b) n)
    (hw : relCycle A.carrier (pushL (down b) n w) ∨ relCycle B.carrier (pushL (down b) n w))
    (E : Dual n C U) : ∃ f : SimpleMaps.Map U D, capMatrix false P Q w E f := by
  obtain ⟨u,hu⟩ := cap_rows P Q w E
  refine ⟨⟨u,?_⟩,fun p q e => hu p q e⟩
  intro i x
  suffices (D.d i).comp (u (i+1)) = (u i).comp (U.d i) from DFunLike.congr_fun this x
  apply Adjoint.extRows
  intro j k
  have hi : 0 ≤ i := by
    by_contra! h
    let := Q.cw
    have := Q.enum.negative i h
    have := k.isLt
    omega
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := ⟨i.toNat,by omega⟩
  have hj : q+1 ≤ n := by
    by_contra! h
    let l := (E.index ((n : ℤ)-(q+1)) (q+1) (by omega)).symm j
    let := P.cw
    have ha := P.enum.negative ((n : ℤ)-(q+1)) (by omega)
    have hb := l.isLt
    omega
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, n = p+q+1 := ⟨n-(q+1),by omega⟩
  obtain ⟨a,rfl⟩ := (E.index p (q+1) (by omega)).surjective j
  have h := entry_boundary P Q w hw (p := p) (q := q) rfl a k
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  erw [row_apply (D.d q),row_apply (u q),← Equiv.sum_comp (E.index (p+1) q (by omega))]
  have h' := congrArg (fun z => ((-1 : ℤ)^(p+1)) • z) (eq_neg_of_add_eq_zero_left h)
  rw [smul_neg,smul_smul,pow_succ,mul_right_comm,← pow_add,← two_mul,
    (even_two_mul p).neg_one_pow,one_mul,neg_one_smul,neg_neg,Finset.smul_sum] at h'
  refine (Finset.sum_congr rfl ?_).trans (h'.symm.trans (Finset.sum_congr rfl ?_))
  · intro l _
    erw [hu p (q+1) (by omega)]
  · intro l _
    erw [E.diff p q (by omega),hu (p+1) q (by omega)]
    rw [← smul_mul_assoc,← pow_succ,← Adjoint.sign_nat]
    rfl

theorem swap_zero (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n)
    (b : X) (r : Bool) (hz : zeroAt A z b r false) : zeroAt A z b (!r) false := by
  obtain ⟨R,T,hR,hT,c,w,hc,hw,C,D,U,P,Q,E,f,hf,ht⟩ := hz
  have hrel := projected_cycle_side hR c _ hw T r
  obtain ⟨V,⟨F⟩⟩ := Adjoint.dualExists n D
  obtain ⟨g,hg⟩ := cellular_cap Q P w hrel.symm F
  have htor := (cap_torsion_iff P Q w hrel hf hg).mp ht
  cases r <;> exact ⟨R,T,hR,hT,c,w,hc,hw,D,C,V,Q,P,F,g,hg,htor⟩

theorem equivalent : SmoothPDSpec.equivalent := by
  intro X _ _ A n z _ b
  exact ⟨swap_zero A z b true,swap_zero A z b false⟩

lemma simple_iff (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n) :
    simplePair A n z ↔ PDSpec.finitePair.{0,0} (X := TopCat.of X) A n z ∧ zeroCap A z true :=
  ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun b => (equivalent A n z h.1 b).mp (h.2 b)⟩⟩

lemma finite_smooth (M : Geometry.Space) (P : SimpleSpec.SmoothPair M (M.model.boundary M)) :
    letI := P.cw
    Finite (Σ i, Cell M i) := by
  let := P.cw
  let T : Subdivision.Tri M := ⟨P.V,P.K,P.finite,P.h,P.cells,P.interiors⟩
  exact T.finiteCells

omit [CWStructure X] in
/-- Pass from both cap isomorphisms with a particular cycle to duality
for every representative of its relative class, with arbitrary local systems. -/
theorem bothCaps_of_cycle {T : Set X} (z : PDSpec.cycles (X := TopCat.of X) T n)
    (h : ∀ L : LocalSpec.System.{0,0} X, duality L T ∅ z.val ∧ duality L ∅ T z.val) :
    PDSpec.bothCaps.{0,0} (X := TopCat.of X) T (PDSpec.cls z) := by
  intro c hc L
  obtain ⟨ha,hb⟩ := h L
  have he := SmoothBoundaryOrientation.representative_difference z c hc.symm
  have cy := SmoothBoundaryOrientation.representative_cycle c
  exact ⟨SmoothBoundaryOrientation.duality_bridge L T ∅ c.val
      (transfer_duality (Or.inl Subset.rfl) cy he ha),
    SmoothBoundaryOrientation.duality_bridge L ∅ T c.val
      (transfer_duality (Or.inr Subset.rfl) cy he hb)⟩

lemma component_pair (A : Subcomplex X) (b : X) :
    ∃ R T : Subcomplex X, R.carrier = A.carrier ∪ (connectedComponent b)ᶜ ∧
      T.carrier = (connectedComponent b)ᶜ := by
  let := JointTopology.CWTopology.localPaths X
  have cl : IsClopen (connectedComponent b)ᶜ := isClopen_connectedComponent.compl
  have out (m : ℕ) (j : Cell X m) (x) (hx : x ∈ openCell X m j)
      (ho : x ∈ (connectedComponent b)ᶜ) : openCell X m j ⊆ (connectedComponent b)ᶜ := by
    let := Subdivision.openCellConnected m j
    have cf : Continuous (fun x : ↥(openCell X m j) => x.val) := continuous_subtype_val
    have h := (cl.preimage cf).eq_univ ⟨⟨x,hx⟩,ho⟩
    exact fun y hy => h.symm.subset (mem_univ ⟨y,hy⟩)
  obtain ⟨T,hT⟩ := Subdivision.carrierOfCells (connectedComponent b)ᶜ cl.isClosed
    (fun m j ⟨x,hx,ho⟩ => out m j x hx ho)
  have h : ∃ R : Subcomplex X, R.carrier = A.carrier ∪ (connectedComponent b)ᶜ := by
    apply Subdivision.carrierOfCells _ ((P202.Topology.subcomplexClosed A).union cl.isClosed)
    rintro m j ⟨x,hx,ha|ho⟩
    · obtain ⟨v,rfl⟩ := hx
      rintro _ ⟨u,rfl⟩
      exact Or.inl ((DeckChains.cell_mem A j u).mp ((DeckChains.cell_mem A j v).mpr ha))
    · exact fun y hy => Or.inr (out m j x hx ho hy)
  obtain ⟨R,hR⟩ := h
  exact ⟨R,T,hR,hT⟩

/-- Once the two skeletal comparisons have been constructed, the lifted
fundamental sum always gives a based cellular chain map. -/
theorem realize_cap (A : Subcomplex X) (c : PDSpec.cycles (X := TopCat.of X) A.carrier n)
    (b : X) {R T : Subcomplex X} (hr : R.carrier = A.carrier ∪ (connectedComponent b)ᶜ)
    {C D : Chains (Pi1 X b)} (P : Model R b C) (Q : Model T b D)
    (w : ZChain (IdSpace b) n) (hw : supported (connectedComponent b)ᶜ
      (c.val - pushL (down b) n w)) :
    ∃ (U : Chains (Pi1 X b)) (E : Dual n C U) (f : SimpleMaps.Map U D),
      capMatrix false P Q w E f := by
  obtain ⟨U,⟨E⟩⟩ := Adjoint.dualExists n C
  exact ⟨U,E,cellular_cap P Q w (Or.inl (projected_cycle hr c _ hw)) E⟩

/-- A filtration with based integral acyclic quotients suffices for the
relative-to-absolute cap. The other cap is then simple by duality. -/
theorem filtered_cap (A : Subcomplex X) (c : PDSpec.cycles (X := TopCat.of X) A.carrier n)
    (b : X) {R T : Subcomplex X} (hr : R.carrier = A.carrier ∪ (connectedComponent b)ᶜ)
    (ht : T.carrier = (connectedComponent b)ᶜ)
    {C D U : Chains (Pi1 X b)} {P : Model R b C} {Q : Model T b D}
    {w : ZChain (IdSpace b) n} (hw : supported (connectedComponent b)ᶜ
      (c.val - pushL (down b) n w))
    {E : Dual n C U} {f : SimpleMaps.Map U D} (hf : capMatrix false P Q w E f)
    {K : BasedComplex (Pi1 X b)} (cone : Cone f K) (hK : Subdivision.IntegralFiltration K) :
    ∀ r : Bool, zeroAt A (PDSpec.cls c) b r false := by
  have h : zeroAt A (PDSpec.cls c) b true false :=
    ⟨R,T,hr,ht,c,w,rfl,hw,C,D,U,P,Q,E,f,hf,Subdivision.coneZero cone hK⟩
  rintro (_|_)
  · exact swap_zero A _ b true h
  · exact h

end IndexGeometry.TOP08.SmoothPD

namespace IndexGeometry.TOP08.SmoothPD.Skeletal
open P202.Cellular DualCells FlagComparison JointTopology.CellQuotients
open JointTopology.CellComparison Classical
open SmoothCapTorsion (post pushL push_single)
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] {n k : ℕ}
open P202Specs.SingularChains
open P202Specs.AlexanderWhitney
set_option maxHeartbeats 400000

lemma restrict_support (U V : Set X) (w : ZChain U n) :
    supported (Subtype.val ⁻¹' V) w ↔ supported V (includeChain U n w) := by
  have h := Finsupp.mapDomain_support_of_injective
    (P202.RelativeSingularChains.simplex_injective (subPair U) n) w
  change (includeChain U n w).support = _ at h
  constructor
  · intro hw s hs
    rw [h] at hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact hw t ht
  · intro hw t ht
    exact hw _ (h.symm ▸ Finset.mem_image_of_mem _ ht)

variable [CWStructure X] (A : Subcomplex X)

lemma mono_stage : Monotone (stage A) :=
  fun _ _ h => Set.union_subset_union_right _ (P202.Topology.skeletonLT_mono h)

lemma peel (x : ZChain X n) (hx : supported (stage A (k+1)) x)
    (hc : relCycle (stage A k) x) (h : n ≠ k) :
    ∃ y : ZChain X (n+1), supported (stage A (k+1)) y ∧
      supported (stage A k) (x - integralD X n y) := by
  obtain ⟨w,rfl⟩ := include_lift hx
  let T := (Subtype.val : stage A (k+1) → X) ⁻¹' stage A k
  have hw : relCycle T w := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported T (integralD _ n w)
      rw [restrict_support,include_boundary]
      exact hc
  obtain ⟨y,hy⟩ := FlagCap.relZero_of_vanish T (layerZero A ℤ ℤ k n h) w hw
  refine ⟨_,include_supported _ y,?_⟩
  rw [← include_boundary,← map_sub]
  exact (restrict_support _ _ _).mp hy

lemma descend (x : ZChain X n) (hx : supported (stage A k) x)
    (hc : relCycle (stage A n) x) :
    ∃ y : ZChain X (n+1), supported (stage A k) y ∧
      supported (stage A (n+1)) (x - integralD X n y) := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases h : k ≤ n+1
    · exact ⟨0,sup_zero,by rw [map_zero,sub_zero]; exact sup_mono (mono_stage A h) hx⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,hy,hs⟩ := peel A x hx (FlagCap.relCycle_le (mono_stage A (by omega)) hc) (by omega)
      have hc' : relCycle (stage A n) (x - integralD X n y) := by
        cases n with
        | zero => trivial
        | succ m =>
          change supported _ (integralD X m _)
          rw [map_sub,integralD_squared,sub_zero]
          exact hc
      obtain ⟨z,hz,hr⟩ := ih k (by omega) _ hs hc'
      exact ⟨y+z,sup_add hy (sup_mono (mono_stage A k.le_succ) hz),
        by rw [map_add,← sub_sub]; exact hr⟩

lemma simplex_bounded (s : S X n) : ∃ k, inside (stage A k) s := by
  obtain ⟨B,hB,h⟩ := P202.Topology.compactImageFiniteSupport (eval s)
  obtain ⟨k,hk⟩ := (Set.Finite.image Sigma.fst hB).bddAbove
  refine ⟨k+1,fun t => Or.inr ?_⟩
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (h (Set.mem_range_self t))
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hm
  have le : m ≤ k := hk (Set.mem_image_of_mem Sigma.fst
    (show (⟨m,c.val⟩ : Σ i, Cell X i) ∈ {d | d.2 ∈ B.cells d.1} from c.property))
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_le le,
    Set.mem_iUnion.mpr ⟨c.val,hc⟩⟩⟩

variable {A} {G : Type} [Group G] (a : Action G A)
abbrev tr (g : G) (s : S X n) := post (a.act g).map s
abbrev actZ (g : G) (n : ℕ) := pushL (a.act g).map n

lemma tr_mul (g h : G) (s : S X n) : tr a (g*h) s = tr a g (tr a h s) :=
  (P202Specs.SingularChains.simplexEquiv _ _).injective
    (ContinuousMap.ext fun t => a.mul g h (eval s t))

lemma tr_one (s : S X n) : tr a 1 s = s :=
  (P202Specs.SingularChains.simplexEquiv _ _).injective
    (ContinuousMap.ext fun t => a.one (eval s t))

lemma act_mul (g h : G) (z : ZChain X n) :
    actZ a (g*h) n z = actZ a g n (actZ a h n z) := by
  apply agree_support _ ((actZ a g n).comp (actZ a h n)) z
  intro s _
  rw [LinearMap.comp_apply,actZ,actZ,actZ,push_single,push_single,push_single]
  exact congrArg (fun t => Finsupp.single t (1 : ℤ)) (tr_mul a g h s)

lemma act_boundary (g : G) (z : ZChain X (n+1)) :
    integralD X n (actZ a g (n+1) z) = actZ a g n (integralD X n z) :=
  congrArg (fun f => f.hom z)
    ((P202Specs.SingularChains.chainMap ℤ ℤ (TopCat.ofHom (a.act g).map)).comm (n+1) n)

lemma tr_inside (g : G) (s : S X n) : inside (stage A k) (tr a g s) ↔ inside (stage A k) s := by
  have f (h : G) (t : S X n) (ht : inside (stage A k) t) :
      inside (stage A k) (tr a h t) :=
    fun x => JointTopology.CellChains.preserves A A (a.act h) (a.stable h) k (ht x)
  refine ⟨fun hs => ?_,f g s⟩
  simpa only [← tr_mul, inv_mul_cancel,tr_one] using f g⁻¹ _ hs

lemma act_support (g : G) {z : ZChain X n} (hz : supported (stage A k) z) :
    supported (stage A k) (actZ a g n z) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := map_support _ _ ht
  rw [actZ,push_single] at ht
  exact sup_single ((tr_inside a g s).mpr (hz s hs)) 1 t ht

structure Input (n : ℕ) where
  Z : ZChain X n →ₗ[ℤ] ZChain X n
  cycle : ∀ x, relCycle (stage A n) (Z x)
  fixed : ∀ x, relCycle (stage A n) x → Z x = x
  keep : ∀ {k x}, supported (stage A k) x → supported (stage A k) (Z x)
  equiv : ∀ g x, Z (actZ a g n x) = actZ a g n (Z x)

def Good (u : Input a n) (s : S X n) (y : ZChain X (n+1)) : Prop :=
  (∀ k, inside (stage A k) s → supported (stage A k) y) ∧
  (inside (stage A (n+1)) s → y = 0) ∧
  supported (stage A (n+1)) (u.Z (unitChain s) - integralD X n y)

variable {a}
lemma good_exists (u : Input a n) (s : S X n) : ∃ y, Good a u s y := by
  by_cases h : inside (stage A (n+1)) s
  · exact ⟨0,fun _ _ => sup_zero,fun _ => rfl,by
      rw [map_zero,sub_zero]; exact u.keep (sup_single h 1)⟩
  have hb := simplex_bounded A s
  obtain ⟨y,hy,hz⟩ := descend A _ (u.keep (sup_single (Nat.find_spec hb) 1)) (u.cycle _)
  exact ⟨y,fun _ hk => sup_mono (mono_stage A (Nat.find_min' hb hk)) hy,
    fun hh => (h hh).elim,hz⟩

lemma good_tr (u : Input a n) (g : G) (s : S X n) (y : ZChain X (n+1))
    (h : Good a u s y) : Good a u (tr a g s) (actZ a g _ y) := by
  refine ⟨fun k hk => act_support a g (h.1 k ((tr_inside a g s).mp hk)),
    fun hk => by rw [h.2.1 ((tr_inside a g s).mp hk),map_zero],?_⟩
  have e : unitChain (tr a g s) = actZ a g n (unitChain s) := (push_single _ _ _).symm
  rw [e,u.equiv,act_boundary,← map_sub]
  exact act_support a g h.2.2

lemma equivariant_choice (u : Input a n) :
    ∃ f : S X n → ZChain X (n+1), (∀ s, Good a u s (f s)) ∧
      ∀ g s, f (tr a g s) = actZ a g _ (f s) := by
  let I := {s : S X n // ¬ inside (stage A (n+1)) s}
  let ρ (g : G) (i : I) : I := ⟨tr a g i.val,mt (tr_inside a g _).mp i.property⟩
  have free (g : G) (i : I) (hi : ρ g i = i) : g = 1 := by
    obtain ⟨t,ht⟩ := not_forall.mp i.property
    exact pointFree a (x := eval i.val t) (fun h => ht (Or.inl h)) g
      (congrArg (fun s : I => eval s.val t) hi)
  obtain ⟨f,hf,he⟩ := chooseFree ρ (fun i => Subtype.ext (tr_one a i.val))
    (fun g h i => Subtype.ext (tr_mul a g h i.val)) free
    (fun g => ⇑(actZ a g (n+1))) (act_mul a)
    (fun i => Good a u i.val) (fun i => good_exists u i.val)
    (fun g i => good_tr u g i.val)
  refine ⟨fun s => if h : inside (stage A (n+1)) s then 0 else f ⟨s,h⟩,?_,?_⟩
  · intro s
    dsimp only
    split
    · rename_i h
      obtain ⟨y,hy⟩ := good_exists u s
      rwa [← hy.2.1 h]
    · rename_i h
      exact hf ⟨s,h⟩
  · intro g s
    dsimp only
    by_cases h : inside (stage A (n+1)) s
    · rw [dite_eq_left h,dite_eq_left ((tr_inside a g s).mpr h),map_zero]
    · rw [dite_eq_right h,dite_eq_right (mt (tr_inside a g s).mp h)]
      exact he g ⟨s,h⟩

structure Correction (u : Input a n) where
  H : ZChain X n →ₗ[ℤ] ZChain X (n+1)
  keep : ∀ {k x}, supported (stage A k) x → supported (stage A k) (H x)
  zero : ∀ {x}, supported (stage A (n+1)) x → H x = 0
  equiv : ∀ g x, H (actZ a g n x) = actZ a g (n+1) (H x)
  top : ∀ x, supported (stage A (n+1)) (u.Z x - integralD X n (H x))

lemma correction_exists (u : Input a n) : Nonempty (Correction u) := by
  obtain ⟨f,hf,he⟩ := equivariant_choice u
  let H := Finsupp.linearCombination ℤ f
  have e (s : S X n) : H (unitChain s) = f s := by
    unfold H unitChain
    rw [Finsupp.linearCombination_single,one_smul]
  refine ⟨H,?_,?_,?_,?_⟩
  · intro k x hx t ht
    obtain ⟨s,hs,ht⟩ := map_support H _ ht
    rw [show H (Finsupp.single s 1) = f s from e s] at ht
    exact (hf s).1 k (hx s hs) t ht
  · intro x hx
    apply agree_support H 0 x
    intro s hs
    exact (e s).trans ((hf s).2.1 (hx s hs))
  · intro g x
    apply agree_support (H.comp (actZ a g n)) ((actZ a g _).comp H) x
    intro s _
    rw [LinearMap.comp_apply,LinearMap.comp_apply,actZ,push_single]
    change H (unitChain (tr a g s)) = actZ a g _ (H (unitChain s))
    rw [e,e,he]
  · intro x t ht
    obtain ⟨s,_,hs⟩ := map_support (u.Z - (integralD X n).comp H) x ht
    change t ∈ (u.Z (unitChain s) - integralD X n (H (unitChain s))).support at hs
    rw [e] at hs
    exact (hf s).2.2 t hs

variable (a)
def start : Input a 0 where
  Z := LinearMap.id
  cycle _ := trivial
  fixed _ _ := rfl
  keep := fun h => h
  equiv _ _ := rfl

def advance (u : Input a n) (v : Correction u) : Input a (n+1) where
  Z := LinearMap.id - v.H.comp (integralD X n)
  cycle x := by
    change supported _ (integralD X n (x - v.H (integralD X n x)))
    rw [map_sub]
    have E : u.Z (integralD X n x) = integralD X n x := by
      -- supplied by the recursive construction
      exact u.fixed _ (by
        cases n with
        | zero => trivial
        | succ m =>
          change supported _ (integralD X m _)
          rw [integralD_squared]
          exact sup_zero)
    simpa only [E] using v.top (integralD X n x)
  keep := fun h => sup_sub h (v.keep (FlagCap.integralD_supported h))
  equiv g x := by
    simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      act_boundary,v.equiv,map_sub]
  fixed x h := by
    change x - v.H (integralD X n x) = x
    change supported (stage A (n+1)) (integralD X n x) at h
    rw [v.zero h,sub_zero]

def input : ∀ n, Input a n
  | 0 => start a
  | n+1 => advance a (input n) (correction_exists (input n)).some

def correction (n : ℕ) := (correction_exists (input a n)).some

def retract (n : ℕ) : ZChain X n →ₗ[ℤ] ZChain X n :=
  (input a n).Z - (integralD X n).comp (correction a n).H

lemma retract_top (x : ZChain X n) : supported (stage A (n+1)) (retract a n x) :=
  (correction a n).top x

lemma retract_keep {x : ZChain X n} (h : supported (stage A k) x) :
    supported (stage A k) (retract a n x) :=
  sup_sub ((input a n).keep h) (FlagCap.integralD_supported ((correction a n).keep h))

lemma retract_fixed {x : ZChain X n} (h : supported (stage A (n+1)) x)
    (hc : relCycle (stage A n) x) : retract a n x = x := by
  rw [retract,LinearMap.sub_apply,LinearMap.comp_apply,(correction a n).zero h,
    map_zero,sub_zero,(input a n).fixed x hc]

lemma retract_equiv (g : G) (x : ZChain X n) :
    retract a n (actZ a g n x) = actZ a g n (retract a n x) := by
  simp only [retract,LinearMap.sub_apply,LinearMap.comp_apply,
    Input.equiv,Correction.equiv,act_boundary,map_sub]

lemma retract_boundary (x : ZChain X (n+1)) :
    integralD X n (retract a (n+1) x) = retract a n (integralD X n x) := by
  have e : (input a n).Z (integralD X n x) = integralD X n x := by
    apply Input.fixed
    cases n with
    | zero => trivial
    | succ m =>
      change supported _ (integralD X m _)
      rw [integralD_squared]
      exact sup_zero
  change integralD X n (x - (correction a n).H (integralD X n x) -
    integralD X (n+1) ((correction a (n+1)).H x)) = _
  rw [map_sub,integralD_squared,sub_zero,map_sub,retract,LinearMap.sub_apply,
    LinearMap.comp_apply,e]

lemma retract_cycle (x : ZChain X n) : relCycle (stage A n) (retract a n x) := by
  cases n with
  | zero => trivial
  | succ m =>
    change supported _ (integralD X m _)
    rw [retract_boundary]
    exact retract_top a _

/-- Lift a homomorphism supported in a subspace, using injectivity to prove linearity. -/
def restrictTo {Y : Type} [TopologicalSpace Y] (U : Set Y)
    (f : ZChain X n →ₗ[ℤ] ZChain Y k) (h : ∀ x, supported U (f x)) :
    ZChain X n →ₗ[ℤ] ZChain U k :=
  let inj : Function.Injective (includeChain U k) :=
    P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair U) k
  { toFun := fun x => (include_lift (h x)).choose
    map_add' := fun x y => inj (by
      refine (include_lift (h (x+y))).choose_spec.trans ?_
      rw [map_add f,map_add (includeChain U k),(include_lift (h x)).choose_spec,
        (include_lift (h y)).choose_spec])
    map_smul' := fun m x => inj (by
      change includeChain U k _ = includeChain U k (m • _)
      refine (include_lift (h (m • x))).choose_spec.trans ?_
      rw [map_smul f,map_smul (includeChain U k),(include_lift (h x)).choose_spec]) }

def rep (n : ℕ) := restrictTo _ (retract a n) (retract_top a)

lemma rep_eq (x : ZChain X n) :
    includeChain (stage A (n+1)) n (rep a n x) = retract a n x :=
  (include_lift (retract_top a x)).choose_spec

abbrev lowerSet (A : Subcomplex X) (n : ℕ) :=
  (Subtype.val : stage A (n+1) → X) ⁻¹' stage A n

lemma rep_cycle (x : ZChain X n) : relCycle (lowerSet A n) (rep a n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported (lowerSet A _) (integralD _ n _)
    rw [lowerSet,restrict_support,include_boundary,rep_eq,retract_boundary]
    exact retract_top a _

lemma rep_lower {x : ZChain X n} (hx : supported (stage A n) x) :
    supported (lowerSet A n) (rep a n x) :=
  (restrict_support _ _ _).mpr (by rw [rep_eq]; exact retract_keep a hx)

lemma rep_fixed {x : ZChain (stage A (n+1)) n} (hc : relCycle (lowerSet A n) x) :
    rep a n (includeChain _ n x) = x := by
  apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair (stage A (n+1))) n
  change includeChain _ n (rep a n _) = includeChain _ n x
  rw [rep_eq]
  apply retract_fixed a (include_supported _ _)
  cases n with
  | zero => trivial
  | succ n =>
    change supported _ (integralD X n _)
    rw [← include_boundary]
    exact (restrict_support _ _ _).mp hc

lemma rep_boundary (x : ZChain X (n+1)) :
    includeChain (stage A (n+1)) n (rep a n (integralD X n x)) =
      includeChain (stage A (n+2)) n (integralD _ n (rep a (n+1) x)) := by
  rw [include_boundary,rep_eq,rep_eq,retract_boundary]

open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202.LefschetzAbsoluteCohomology
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open SmoothBoundaryOrientation (K π raw raw_map quotient_zero cyc cyc_eq cls inc connecting_class)

section Naturality
variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z]
variable {T : Set Y} {W : Set Z}
lemma cls_map (f : subPair T ⟶ subPair W) (x : ZChain Y n) (hc : relCycle T x)
    (hd : relCycle W (pushL f.map.hom n x)) :
    (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f (cls T x hc) =
      cls W (pushL f.map.hom n x) hd := by
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ)
    ((K T).homologyπ _ _) = (K W).homologyπ _ _
  rw [homologyMap_rep]
  apply congrArg ((K W).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K W).iCycles (n : ℤ))).mp inferInstance
  rw [cyclesMap_rep,cyc_eq,cyc_eq]
  have h := congrArg (fun m => (m.f (n : ℤ)).hom (raw Y n x))
    (projection_map (ordinaryFunctor ℤ ℤ) f)
  refine h.trans ?_
  change (π W).f (n : ℤ) (((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f.map.hom)).f
    (n : ℤ) (raw Y n x)) = _
  rw [raw_map]
  rfl

lemma cls_zero (x : ZChain Y n) (hc : relCycle T x) (h : supported T x) :
    cls T x hc = 0 := by
  have E : cyc T x hc = 0 := by
    apply (ModuleCat.mono_iff_injective ((K T).iCycles (n : ℤ))).mp inferInstance
    rw [cyc_eq,map_zero]
    exact (quotient_zero T x).mpr h
  rw [cls,E,map_zero]
end Naturality

open JointTopology.CellChains
def cellCycles (n : ℕ) : ZChain X n →+ (K (lowerSet A n)).cycles (n : ℤ) where
  toFun x := cyc _ _ (rep_cycle a x)
  map_add' x y := by
    apply (ModuleCat.mono_iff_injective ((K (lowerSet A n)).iCycles (n : ℤ))).mp inferInstance
    rw [cyc_eq,map_add,map_add]
    exact ((map_add ((K (lowerSet A n)).iCycles (n : ℤ)).hom _ _).trans
      (congrArg₂ (· + ·) (cyc_eq _ _ _) (cyc_eq _ _ _))).symm
  map_zero' := by
    apply (ModuleCat.mono_iff_injective ((K (lowerSet A n)).iCycles (n : ℤ))).mp inferInstance
    rw [cyc_eq,map_zero,map_zero,map_zero]

def readCell (n : ℕ) : ZChain X n →+ group A ℤ ℤ n :=
  ((K (lowerSet A n)).homologyπ (n : ℤ)).hom.toAddMonoidHom.comp (cellCycles a n)

lemma read_lower {x : ZChain X n} (h : supported (stage A n) x) :
    readCell a n x = 0 := cls_zero _ (rep_cycle a x) (rep_lower a h)

lemma read_fixed {x : ZChain (stage A (n+1)) n} (hc : relCycle (lowerSet A n) x) :
    readCell a n (includeChain _ n x) = cls _ x hc := by
  exact congrArg (fun y : {z // relCycle (lowerSet A n) z} => cls _ y.val y.property)
    (Subtype.ext (rep_fixed a hc) :
      (⟨_,rep_cycle a (includeChain _ n x)⟩ : {z // relCycle (lowerSet A n) z}) = ⟨x,hc⟩)

lemma push_comp {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(Y,Z)) (g : C(Z,W)) (x : ZChain Y n) :
    pushL g n (pushL f n x) = pushL (g.comp f) n x :=
  SmoothCapTorsion.Cell.push_comp f g (g.comp f) (fun _ => rfl) x

lemma cls_transport {Y : Type} [TopologicalSpace Y] (T : Set Y) (f : subPair T ⟶ subPair T)
    (x y : ZChain Y n) (hx : relCycle T x) (hy : relCycle T y)
    (e : pushL f.map.hom n x = y) :
    (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f (cls T x hx) = cls T y hy := by
  subst y
  exact cls_map f x hx hy

lemma read_equiv (g : G) (x : ZChain X n) :
    leftC a g n (readCell a n x) = readCell a n (actZ a g n x) := by
  let f := onLayer A A (a.act g) (a.stable g) n
  have E : pushL f.map.hom n (rep a n x) = rep a n (actZ a g n x) := by
    apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair (stage A (n+1))) n
    change pushL (inc _) n (pushL f.map.hom n _) = includeChain _ n (rep a n _)
    rw [rep_eq,retract_equiv,← rep_eq]
    let u : C(stage A (n+1),stage A (n+1)) := f.map.hom
    exact (push_comp u (inc _) (rep a n x)).trans
      (push_comp (inc _) (a.act g).map (rep a n x)).symm
  exact cls_transport (lowerSet A n) f _ _ (rep_cycle a x) (rep_cycle a (actZ a g n x)) E

lemma read_boundary (x : ZChain X (n+1)) :
    JointTopology.CellChains.boundary A ℤ ℤ n (readCell a (n+1) x) =
      readCell a n (integralD X n x) := by
  let T := lowerSet A (n+1)
  let V := stage A (n+2)
  let U := stage A (n+1)
  let l : C(T,U) := (JointTopology.CellChains.lower A (n+1)).hom
  have hs : supported T (integralD V n (rep a (n+1) x)) := rep_cycle a x
  obtain ⟨y,hy⟩ := include_lift hs
  obtain ⟨z,hz,he⟩ := connecting_class T _ (rep_cycle a x) y hy
  have E : pushL l n y = rep a n (integralD X n x) := by
    apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair U) n
    change pushL (inc U) n (pushL l n y) = includeChain (stage A (n+1)) n (rep a n _)
    rw [rep_boundary,← hy,push_comp]
    change _ = pushL (inc V) n (pushL (inc T) n y)
    rw [push_comp]
    rfl
  change homologyMap (π (lowerSet A n)) (n : ℤ)
    (homologyMap ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom l)) (n : ℤ)
      (pairConnecting ℤ ℤ (subPair T) n (cls _ _ (rep_cycle a x)))) =
    (K (lowerSet A n)).homologyπ (n : ℤ) (cyc _ _ (rep_cycle a _))
  erw [he,homologyMap_rep,homologyMap_rep]
  apply congrArg ((K (lowerSet A n)).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K (lowerSet A n)).iCycles (n : ℤ))).mp inferInstance
  erw [cyclesMap_rep,cyclesMap_rep,hz,raw_map,E,cyc_eq]
  rfl

end IndexGeometry.TOP08.SmoothPD.Skeletal

namespace IndexGeometry.TOP08.SmoothPD.Skeletal
open P202.Cellular DualCells FlagComparison JointTopology.CellQuotients
open JointTopology.CellComparison Classical CategoryTheory
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open SmoothPDSpec
open SmoothCapTorsion (post pushL push_single)
open SmoothBoundaryOrientation (cls cls_surj cls_multiple inc)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev rim (n : ℕ) : Set (Disk n) := {x | ‖x.val‖ = 1}
def diskIso (n : ℕ) : subPair (rim n) ≅ referenceDiskPair.{0} n where
  hom := ⟨TopCat.ofHom ⟨ULift.up,continuous_uliftUp⟩,fun _ h => h⟩
  inv := ⟨TopCat.ofHom ⟨ULift.down,continuous_uliftDown⟩,fun _ h => h⟩
  hom_inv_id := PairMap.ext _ _ rfl
  inv_hom_id := PairMap.ext _ _ rfl

abbrev RH (n : ℕ) := relativeHomologyFunctor.{0,0,0} ℤ ℤ (n : ℤ)

lemma disk_class (e : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (subPair (rim n)) (n : ℤ)) :
    ∃ x : ZChain (Disk n) n, diskGenerator n x ∧
      ∃ hx : relCycle (rim n) x, cls (rim n) x hx = e 1 := by
  obtain ⟨x,hx,h⟩ := cls_surj (rim n) (n := n) (e 1)
  refine ⟨x,⟨hx,?_⟩,hx,h⟩
  intro y hy
  have E (m : ℤ) : relZero (rim n) (y - m • x) ↔ cls (rim n) y hy = e m := by
    rw [cls_multiple _ _ _ hy hx,h,← map_zsmul,smul_eq_mul,mul_one]
  obtain ⟨m,hm⟩ := e.surjective (cls (rim n) y hy)
  exact ⟨m,(E m).mpr hm.symm,fun k hk => e.injective (((E k).mp hk).symm.trans hm.symm)⟩

open KTheoryFoundations.EquivariantPrismChainsSpec
variable [CWStructure X] {A : Subcomplex X} {G : Type} [Group G]
    (a : Action G A)

lemma read_disk (ω : DiskOrientation.{0} n) (i : Index A n) :
    ∃ x : ZChain (Disk n) n, diskGenerator n x ∧
      readCell a n (pushL (characteristic X n i.val) n x) =
      (RH n).map (diskMap A n i) (ω 1) := by
  let d := diskIso n
  let e := (RH n).mapIso d
  obtain ⟨x,hx,hc,h⟩ := disk_class (n := n) (ω.trans e.symm.toLinearEquiv)
  let f : subPair (rim n) ⟶ subPair (lowerSet A n) := d.hom ≫ diskMap A n i
  let u : C(Disk n,stage A (n+1)) := f.map.hom
  have hu : relCycle (lowerSet A n) (pushL u n x) :=
    SmoothCapTorsion.Cell.push_cycle u f.mapsTo hc
  have E : includeChain (stage A (n+1)) n (pushL u n x) =
      pushL (characteristic X n i.val) n x := push_comp u (inc _) x
  refine ⟨x,hx,?_⟩
  rw [← E,read_fixed a hu,← cls_map f x hc hu,h]
  change (RH n).map (d.hom ≫ diskMap A n i) (e.inv (ω 1)) = _
  rw [Functor.map_comp]
  exact congrArg ((RH n).map (diskMap A n i)) (e.toLinearEquiv.apply_symm_apply (ω 1))

open DeckSpec SimpleMaps SimpleMaps.GeometryRows P202Specs.Topology
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open scoped MonoidAlgebra

section Coordinates
variable {b : X} {ω : ∀ n, DiskOrientation.{0} n} {l : Choices (ContinuousMap.id X) b A}
  [CWStructure (IdSpace b)] {C : Chains (Pi1 X b)}
  (P : Frame (ContinuousMap.id X) b A ω l) (e : Enumeration P C)

def coordinates (n : ℕ) : ZChain (IdSpace b) n →ₗ[ℤ] C.V n :=
  ((readRows (b := b) (e.index n)).toAddEquiv.toAddMonoidHom.comp
    ((P.coord n).toAddMonoidHom.comp (readCell P.action n))).toIntLinearMap

lemma coordinates_eq (n : ℕ) (x : ZChain (IdSpace b) n) :
    coordinates P e n x = readRows (e.index n) (P.coord n (readCell P.action n x)) := rfl

def model : Model A b C where
  ω := ω
  lifts := l
  cw := inferInstanceAs (CWStructure (IdSpace b))
  frame := P
  enum := e
  read := coordinates P e
  lower := by
    intro n s hs
    have h : inside (stage P.B n) s := by
      intro u
      rcases hs u with hu|hu
      · exact Or.inl (by rw [P.carrier]; exact hu)
      · exact Or.inr ((skeletal P n _).mpr hu)
    rw [coordinates_eq,read_lower P.action (sup_single h 1),map_zero,map_zero]
  comm := by
    intro n x
    rw [coordinates_eq,coordinates_eq,enumBoundary,P.boundary_eq,read_boundary]
    rfl
  deck := by
    intro n g s t ht
    have ht' : post (P.action.act g).map s = t := by
      apply (P202Specs.SingularChains.simplexEquiv _ _).injective
      exact ContinuousMap.ext fun u => (P.acts g (eval s u)).trans (ht u).symm
    have E : Finsupp.single t (1 : ℤ) = actZ P.action g n (unitChain s) := by
      rw [actZ,unitChain,push_single,ht']
    rw [coordinates_eq,E,← read_equiv,P.equivariant,coordinates_eq]
    exact (readRows (b := b) (e.index n)).map_smul (MonoidAlgebra.single g 1) _
  degree := by
    intro n i
    let c := e.index n i
    obtain ⟨x,hx,H⟩ := read_disk P.action (ω n) (P.idx n ⟨c,l n c⟩)
    rw [P.chart] at H
    refine ⟨x,hx,?_⟩
    change coordinates P e n (pushL (l n c).val n x) = _
    rw [coordinates_eq,H]
    exact (congrArg (readRows (b := b) (e.index n)) (P.gen n c)).trans
      (readRows_single (b := b) (e.index n) i)

end Coordinates

/-- Only cells on the chosen component need lifts. The remaining
components already lie in the subcomplex defining the relative chains. -/
theorem component_model [Finite (Σ n, Cell X n)] (A : Subcomplex X) (b : X)
    (hA : (connectedComponent b)ᶜ ⊆ A.carrier) :
    ∃ C : Chains (Pi1 X b), Nonempty (Model A b C) := by
  obtain ⟨W,ω,l,⟨P⟩⟩ := ComponentFrame.existsFrame b A hA
  obtain ⟨C,⟨e⟩⟩ := enumerate P
  exact ⟨C,⟨model P e⟩⟩

theorem model_exists [ConnectedSpace X] [Finite (Σ n, Cell X n)] (A : Subcomplex X) (b : X) :
    ∃ C : Chains (Pi1 X b), Nonempty (Model A b C) :=
  component_model A b (by simp)

end IndexGeometry.TOP08.SmoothPD.Skeletal

namespace IndexGeometry.TOP08.SmoothPD
open SmoothPDSpec P202.Cellular

/-- Both based cap equivalences of a compact oriented smooth manifold
pair are simple, including for an empty boundary. -/
theorem smooth : SmoothPDSpec.smooth := by
  intro M _ P
  letI := P.cw
  intro z hz
  letI : Finite (Σ n, Cell M n) := finite_smooth M P
  refine (simple_iff P.sub (PDSpec.cls z)).mpr ⟨⟨inferInstance,
    bothCaps_of_cycle z (SmoothCapDuality.smooth M P z hz),
    SmoothBoundaryOrientation.smooth M P z hz⟩, ?_⟩
  intro b
  obtain ⟨R,T,hR,hT⟩ := component_pair P.sub b
  obtain ⟨C,⟨rel⟩⟩ := Skeletal.component_model R b (by rw [hR]; exact Set.subset_union_right)
  obtain ⟨D,⟨abs⟩⟩ := Skeletal.component_model T b hT.symm.subset
  obtain ⟨w,hw⟩ := SmoothCapTorsion.lift_chain b z.val
  obtain ⟨U,E,f,hf⟩ := realize_cap P.sub z b hR rel abs w hw
  exact ⟨R,T,hR,hT,z,w,rfl,hw,C,D,U,rel,abs,E,f,hf,
    SmoothCapTorsion.simple M P z hz b R T hR hT C D U rel abs E f w hw hf⟩

end IndexGeometry.TOP08.SmoothPD
