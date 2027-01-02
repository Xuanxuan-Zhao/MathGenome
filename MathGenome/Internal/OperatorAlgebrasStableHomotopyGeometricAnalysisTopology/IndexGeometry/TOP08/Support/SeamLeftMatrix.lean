import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamLeftMatrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData Set
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
open TOP05.CollarSpec TOP05.Collars
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P M : Manifold}
open Matrix Filter Topology Bundle TOP05.PlaneBundle
section MatrixChecks
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) (D : Target T m)
  [ConnectedSpace P] (hm : Even m) (o : GEO12.Orientation s.W)

lemma auxiliaryFrame {W : Manifold} [CompactSpace W] {u : W → V m} (hu : Embedded W u)
    (p : W) (b : Frame W p) :
    ∃ k : ℕ, ∃ h : m = W.dim + k, ∃ l : Module.Basis (Fin k) ℝ (normal W u p),
      ∃ H : V m ≃ₗ[ℝ] V m, ∀ j, H (Pi.basisFun ℝ _ j) =
        Fin.append (fun i => derivative W u p (b i)) (fun i => (l i).val) (Fin.cast h j) := by
  obtain ⟨e,he⟩ := ((NormalBundles.ambient W).2 _ _ hu).2 p
  let k := Module.finrank ℝ (normal W u p)
  have h : m = W.dim + k := by
    have hz := e.finrank_eq
    rw [Module.finrank_prod,Module.finrank_eq_card_basis b,Fintype.card_fin] at hz
    simpa [V,k] using hz.symm
  let l := Module.finBasis ℝ (normal W u p)
  let H := ((Pi.basisFun ℝ (Fin m)).equiv (orderedProd b l) (finCongr h)).trans e
  refine ⟨k,h,l,H,?_⟩
  intro j
  simp only [H,LinearEquiv.trans_apply,Module.Basis.equiv_apply,finCongr_apply]
  generalize Fin.cast h j = i
  cases i using Fin.addCases
  · erw [prodLeft,Fin.append_left]; simp [he]
  · erw [prodRight,Fin.append_right]; simp [he]; rfl

lemma readColumn {p : s.W} {y : P} {g : (model T).F ≃ₗ[ℝ] (model T).E y}
    {f : (model T).F ≃ₗ[ℝ] (model T).E (F p).1}
    (hf : MatchesFrame (T := T) (F := F) (m := m) p y g f)
    (H : V m ≃ₗ[ℝ] V m) (i : Fin (totalRank T m))
    (l : normal s.W u p) (r : V R.b.ambient) (q : V S.b.ambient) (z : V n)
    (he : see T F (J.iso p) l r q z =
      ⟨y,(g (fullFrame T m i).1,H (fullFrame T m i).2)⟩) :
    (adjustedFrame G p f H i).val = combine l.val r q z := by
  have eq : J.iso p (l,r,q,z) = (f.prodCongr H) (fullFrame T m i) :=
    Bundle.TotalSpace.mk_injective _ (he.trans (hf _ _).symm)
  have e := G.reads p l r q z
  rw [eq] at e
  unfold adjustedFrame
  rw [Module.Basis.map_apply]
  exact e

lemma paddedDet {j k : ℕ} (A : Square j) (B : Square k) :
    (NormalSpec.padded A B).det = A.det * B.det := by
  have eq : (NormalSpec.padded A B).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A 0 0 B := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix_apply,NormalSpec.padded]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,eq,Matrix.det_fromBlocks_zero₂₁]

def fourMatrix {j k : ℕ} (H : V m ≃ₗ[ℝ] V m)
    (U : V j ≃ₗ[ℝ] V j) (V' : V k ≃ₗ[ℝ] V k) (n : ℕ) :=
  NormalSpec.padded (LinearMap.toMatrix' H.toLinearMap)
    (NormalSpec.padded (LinearMap.toMatrix' U.toLinearMap)
      (NormalSpec.padded (LinearMap.toMatrix' V'.toLinearMap) (1 : Square n)))

lemma fourDet {j k : ℕ} (H : V m ≃ₗ[ℝ] V m)
    (U : V j ≃ₗ[ℝ] V j) (V' : V k ≃ₗ[ℝ] V k) (n : ℕ) :
    (fourMatrix H U V' n).det =
      H.toLinearMap.det * (U.toLinearMap.det * V'.toLinearMap.det) := by
  simp only [fourMatrix,paddedDet,LinearMap.det_toMatrix',Matrix.det_one,mul_one]

end MatrixChecks

section BlockSigns
variable {n r j k N : ℕ}
abbrev Six (n r j k : ℕ) := Fin n ⊕ Fin r ⊕ Fin j ⊕ Fin n ⊕ Fin n ⊕ Fin k

def sixVal : Six n r j k → ℕ
  | .inl i => i.val
  | .inr (.inl i) => n+i.val
  | .inr (.inr (.inl i)) => n+r+i.val
  | .inr (.inr (.inr (.inl i))) => n+r+j+i.val
  | .inr (.inr (.inr (.inr (.inl i)))) => n+r+j+n+i.val
  | .inr (.inr (.inr (.inr (.inr i)))) => n+r+j+n+n+i.val

def leftVal : Six n r j k → ℕ
  | .inl i => i.val
  | .inr (.inl i) => n+k+n+i.val
  | .inr (.inr (.inl i)) => n+k+n+r+i.val
  | .inr (.inr (.inr (.inl i))) => n+k+n+r+j+i.val
  | .inr (.inr (.inr (.inr (.inl i)))) => n+k+i.val
  | .inr (.inr (.inr (.inr (.inr i)))) => n+i.val

def rightVal : Six n r j k → ℕ
  | .inl i => i.val
  | .inr (.inl i) => n+k+j+n+i.val
  | .inr (.inr (.inl i)) => n+k+i.val
  | .inr (.inr (.inr (.inl i))) => n+k+j+n+r+i.val
  | .inr (.inr (.inr (.inr (.inl i)))) => n+k+j+i.val
  | .inr (.inr (.inr (.inr (.inr i)))) => n+i.val

def inversions (v : Six n r j k → ℕ) (a b : Six n r j k) : ℤˣ :=
  if sixVal a < sixVal b then (if v a < v b then 1 else -1) else 1

lemma sixSign (x y : Six n r j k ≃ Fin N) (v : Six n r j k → ℕ)
    (hx : ∀ a, (x a).val = sixVal a) (hy : ∀ a, (y a).val = v a) :
    Equiv.Perm.sign (x.symm.trans y) = ∏ b, ∏ a, inversions v a b := by
  let p := x.symm.trans y
  let f := fun i j => if i < j then (if p i < p j then (1 : ℤˣ) else -1) else 1
  have eq : Equiv.Perm.sign p = ∏ j, ∏ i, f i j := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    apply Finset.prod_congr rfl
    intro j _
    simp [f,← Finset.prod_filter]
    congr 1
    ext
    simp
  rw [eq,← Equiv.prod_comp x]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Equiv.prod_comp x]
  apply Finset.prod_congr rfl
  intro a _
  simp [f,p,inversions,Fin.lt_def,hx,hy,-Fin.val_fin_lt]

lemma leftParity (hr : Even r) (hj : Even (j+n)) (hk : Even (n+k)) :
    (∏ b : Six n r j k, ∏ a, inversions leftVal a b) = (-1 : ℤˣ)^n := by
  have vals (a b : Six n r j k) : inversions leftVal a b =
      (match a,b with
       | .inl _, _ => 1
       | .inr (.inr (.inr (.inr (.inr _)))), _ => 1
       | _, .inr (.inr (.inr (.inr (.inr _)))) => -1
       | .inr (.inr (.inr (.inr (.inl _)))), _ => 1
       | _, .inr (.inr (.inr (.inr (.inl _)))) => -1
       | _, _ => 1 : ℤˣ) := by
    rcases a with a|a|a|a|a|a <;> rcases b with b|b|b|b|b|b <;>
      simp [inversions,sixVal,leftVal,-Fin.val_fin_lt] <;> (try split_ifs) <;> first | rfl | omega
  simp [Fintype.prod_sum_type,vals,hr.neg_one_pow]
  by_cases hn : Even n
  · have h := Nat.even_add.mp hj |>.mpr hn
    simp [h.neg_one_pow,hn.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp hn
    have h := (Nat.even_add'.mp hj).mpr ho
    have g := (Nat.even_add'.mp hk).mp ho
    simp [h.neg_one_pow,ho.neg_one_pow,g.neg_one_pow]

lemma rightParity (hr : Even r) (hj : Even (j+n)) (hk : Even (n+k)) :
    (∏ b : Six n r j k, ∏ a, inversions rightVal a b) = 1 := by
  have vals (a b : Six n r j k) : inversions rightVal a b =
      (match a,b with
       | .inl _, _ => 1
       | .inr (.inr (.inr (.inr (.inr _)))), _ => 1
       | _, .inr (.inr (.inr (.inr (.inr _)))) => -1
       | .inr (.inl _), .inr (.inr (.inl _)) => -1
       | .inr (.inl _), .inr (.inr (.inr (.inr (.inl _)))) => -1
       | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inr (.inl _)))) => -1
       | _, _ => 1 : ℤˣ) := by
    rcases a with a|a|a|a|a|a <;> rcases b with b|b|b|b|b|b <;>
      simp [inversions,sixVal,rightVal,-Fin.val_fin_lt] <;> (try split_ifs) <;> first | rfl | omega
  simp [Fintype.prod_sum_type,vals,hr.neg_one_pow]
  by_cases hn : Even n
  · have h := Nat.even_add.mp hj |>.mpr hn
    simp [h.neg_one_pow,hn.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp hn
    have h := (Nat.even_add'.mp hj).mpr ho
    have g := (Nat.even_add'.mp hk).mp ho
    simp [h.neg_one_pow,ho.neg_one_pow,g.neg_one_pow]


def leftFactor : Six n r j k → ℝ
  | .inr (.inr (.inr (.inr (.inl _)))) => -1
  | _ => 1

lemma sixDet (x y : Six n r j k ≃ Fin N) (v : Six n r j k → ℕ)
    (hx : ∀ a, (x a).val = sixVal a) (hy : ∀ a, (y a).val = v a)
    (A B : Square N) (w : Six n r j k → ℝ)
    (cols : ∀ a i, A i (x a) = w a * B i (y a))
    (hs : (∏ a, w a) * (((∏ b, ∏ a, inversions v a b : ℤˣ) : ℤ) : ℝ) = 1) :
    A.det = B.det := by
  let p := x.symm.trans y
  have eq : A = Matrix.of fun i j => (w ∘ x.symm) j * (B.submatrix id p) i j := by
    ext i j
    obtain ⟨a,rfl⟩ := x.surjective j
    simp [cols,p]
  rw [eq,Matrix.det_mul_row,Matrix.det_permute',← Equiv.prod_comp x,
    ← mul_assoc,sixSign x y v hx hy]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hs, one_mul]

lemma sixLeftDet (x y : Six n r j k ≃ Fin N)
    (hx : ∀ a, (x a).val = sixVal a) (hy : ∀ a, (y a).val = leftVal a)
    (A B : Square N) (hr : Even r) (hj : Even (j+n)) (hk : Even (n+k))
    (cols : ∀ a i, A i (x a) = leftFactor a * B i (y a)) :
    A.det = B.det := by
  apply sixDet x y leftVal hx hy A B leftFactor cols
  rw [leftParity hr hj hk]
  simp [Fintype.prod_sum_type,leftFactor,← pow_add, (even_two_mul n).neg_one_pow,← two_mul]

lemma sixRightDet (x y : Six n r j k ≃ Fin N)
    (hx : ∀ a, (x a).val = sixVal a) (hy : ∀ a, (y a).val = rightVal a)
    (A B : Square N) (hr : Even r) (hj : Even (j+n)) (hk : Even (n+k))
    (cols : ∀ a i, A i (x a) = B i (y a)) :
    A.det = B.det := by
  apply sixDet x y rightVal hx hy A B (fun _ => 1) (by simpa using cols)
  rw [rightParity hr hj hk]
  simp

def catIndex {X Y : Type} {d e : ℕ} (a : X ≃ Fin d) (b : Y ≃ Fin e) :
    X ⊕ Y ≃ Fin (d+e) := (Equiv.sumCongr a b).trans finSumFinEquiv

variable {w m d l : ℕ}

def actualOrder : Six n r j k ≃ (Fin n ⊕ (((Fin r ⊕ Fin j) ⊕ Fin n) ⊕ (Fin n ⊕ Fin k))) where
  toFun
    | (.inl a) => (.inl a)
    | (.inr (.inl a)) => (.inr (.inl (.inl (.inl a))))
    | (.inr (.inr (.inl a))) => (.inr (.inl (.inl (.inr a))))
    | (.inr (.inr (.inr (.inl a)))) => (.inr (.inl (.inr a)))
    | (.inr (.inr (.inr (.inr (.inl a))))) => (.inr (.inr (.inl a)))
    | (.inr (.inr (.inr (.inr (.inr a))))) => (.inr (.inr (.inr a)))
  invFun
    | (.inl a) => (.inl a)
    | (.inr (.inl (.inl (.inl a)))) => (.inr (.inl a))
    | (.inr (.inl (.inl (.inr a)))) => (.inr (.inr (.inl a)))
    | (.inr (.inl (.inr a))) => (.inr (.inr (.inr (.inl a))))
    | (.inr (.inr (.inl a))) => (.inr (.inr (.inr (.inr (.inl a)))))
    | (.inr (.inr (.inr a))) => (.inr (.inr (.inr (.inr (.inr a)))))
  left_inv := by rintro (a|a|a|a|a|a) <;> rfl
  right_inv := by rintro (a|(((a|a)|a)|(a|a))) <;> rfl

def actualIndex (hw : w = n) (hm : m = w+k) (hl : l = r+j+n) (hN : N = w+(l+m)) :
    Six n r j k ≃ Fin N :=
  let f := finCongr hw.symm
  let g := (catIndex f (Equiv.refl _)).trans (finCongr hm.symm)
  actualOrder.trans ((catIndex f (catIndex ((catIndex finSumFinEquiv (Equiv.refl _)).trans (finCongr hl.symm)) g)).trans (finCongr hN.symm))

lemma actualIndexVal (hw : w = n) (hm : m = w+k) (hl : l = r+j+n) (hN : N = w+(l+m)) (a : Six n r j k) :
    (actualIndex hw hm hl hN a).val = sixVal a := by
  rcases a with a|a|a|a|a|a <;> simp [actualIndex,actualOrder,catIndex,sixVal] <;> omega

def leftOrder : Six n r j k ≃ ((Fin n ⊕ Fin k) ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin j ⊕ Fin n))) where
  toFun
    | (.inl a) => (.inl (.inl a))
    | (.inr (.inl a)) => (.inr (.inl (.inr a)))
    | (.inr (.inr (.inl a))) => (.inr (.inr (.inl a)))
    | (.inr (.inr (.inr (.inl a)))) => (.inr (.inr (.inr a)))
    | (.inr (.inr (.inr (.inr (.inl a))))) => (.inr (.inl (.inl a)))
    | (.inr (.inr (.inr (.inr (.inr a))))) => (.inl (.inr a))
  invFun
    | (.inl (.inl a)) => (.inl a)
    | (.inr (.inl (.inr a))) => (.inr (.inl a))
    | (.inr (.inr (.inl a))) => (.inr (.inr (.inl a)))
    | (.inr (.inr (.inr a))) => (.inr (.inr (.inr (.inl a))))
    | (.inr (.inl (.inl a))) => (.inr (.inr (.inr (.inr (.inl a)))))
    | (.inl (.inr a)) => (.inr (.inr (.inr (.inr (.inr a)))))
  left_inv := by rintro (a|a|a|a|a|a) <;> rfl
  right_inv := by rintro ((a|a)|((a|a)|(a|a))) <;> rfl

def leftIndex (hw : w = n) (hm : m = w+k) (hd : d = n+r) (hN : N = m+(d+(j+n))) :
    Six n r j k ≃ Fin N :=
  let f := finCongr hw.symm
  let g := (catIndex f (Equiv.refl _)).trans (finCongr hm.symm)
  leftOrder.trans ((catIndex g (catIndex (finSumFinEquiv.trans (finCongr hd.symm)) finSumFinEquiv)).trans (finCongr hN.symm))

lemma leftIndexVal (hw : w = n) (hm : m = w+k) (hd : d = n+r) (hN : N = m+(d+(j+n))) (a : Six n r j k) :
    (leftIndex hw hm hd hN a).val = leftVal a := by
  rcases a with a|a|a|a|a|a <;> simp [leftIndex,leftOrder,catIndex,leftVal] <;> omega

def rightOrder : Six n r j k ≃ ((Fin n ⊕ Fin k) ⊕ (Fin j ⊕ ((Fin n ⊕ Fin r) ⊕ Fin n))) where
  toFun
    | (.inl a) => (.inl (.inl a))
    | (.inr (.inl a)) => (.inr (.inr (.inl (.inr a))))
    | (.inr (.inr (.inl a))) => (.inr (.inl a))
    | (.inr (.inr (.inr (.inl a)))) => (.inr (.inr (.inr a)))
    | (.inr (.inr (.inr (.inr (.inl a))))) => (.inr (.inr (.inl (.inl a))))
    | (.inr (.inr (.inr (.inr (.inr a))))) => (.inl (.inr a))
  invFun
    | (.inl (.inl a)) => (.inl a)
    | (.inr (.inr (.inl (.inr a)))) => (.inr (.inl a))
    | (.inr (.inl a)) => (.inr (.inr (.inl a)))
    | (.inr (.inr (.inr a))) => (.inr (.inr (.inr (.inl a))))
    | (.inr (.inr (.inl (.inl a)))) => (.inr (.inr (.inr (.inr (.inl a)))))
    | (.inl (.inr a)) => (.inr (.inr (.inr (.inr (.inr a)))))
  left_inv := by rintro (a|a|a|a|a|a) <;> rfl
  right_inv := by rintro ((a|a)|(a|((a|a)|a))) <;> rfl

def rightIndex (hw : w = n) (hm : m = w+k) (hd : d = n+r) (hN : N = m+(j+(d+n))) :
    Six n r j k ≃ Fin N :=
  let f := finCongr hw.symm
  let g := (catIndex f (Equiv.refl _)).trans (finCongr hm.symm)
  rightOrder.trans ((catIndex g (catIndex (Equiv.refl _) (catIndex (finSumFinEquiv.trans (finCongr hd.symm)) (Equiv.refl _)))).trans (finCongr hN.symm))

lemma rightIndexVal (hw : w = n) (hm : m = w+k) (hd : d = n+r) (hN : N = m+(j+(d+n))) (a : Six n r j k) :
    (rightIndex hw hm hd hN a).val = rightVal a := by
  rcases a with a|a|a|a|a|a <;> simp [rightIndex,rightOrder,catIndex,rightVal] <;> omega

end BlockSigns

section ReadFrames
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) [ConnectedSpace P]

lemma zeros {m n : ℕ} : Fin.append (0 : V m) (0 : V n) = (0 : V (m+n)) := by
  funext i
  cases i using Fin.addCases <;> simp

lemma negCombine {m d j n : ℕ} (v : V d) :
    combine (0 : V m) (-v) (0 : V j) (0 : V n) =
    - combine (0 : V m) v (0 : V j) (0 : V n) := by
  funext i
  cases i using Fin.addCases
  · simp [combine]
  · rename_i i
    cases i using Fin.addCases <;> simp [combine,zeros]

lemma matrixCol {m : ℕ} (U : V m ≃ₗ[ℝ] V m) (i : Fin m) :
    (fun l => LinearMap.toMatrix' U.toLinearMap l i) = U (Pi.basisFun ℝ _ i) := by
  funext l
  simp [LinearMap.toMatrix'_apply]

lemma identityCol {m : ℕ} (i : Fin m) :
    (fun l => (1 : Square m) l i) = Pi.basisFun ℝ _ i := by
  funext l
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

lemma fourCol {j k : ℕ} (H : V m ≃ₗ[ℝ] V m)
    (U : V j ≃ₗ[ℝ] V j) (V' : V k ≃ₗ[ℝ] V k) (n : ℕ) (i : Fin (m+(j+(k+n)))) :
    (fun l => fourMatrix H U V' n l i) =
      Fin.append (fun a => combine (H (Pi.basisFun ℝ _ a)) (0 : V j) (0 : V k) (0 : V n))
        (Fin.append (fun a => combine (0 : V m) (U (Pi.basisFun ℝ _ a)) (0 : V k) (0 : V n))
          (Fin.append (fun a => combine (0 : V m) (0 : V j) (V' (Pi.basisFun ℝ _ a)) (0 : V n))
            (fun a => combine (0 : V m) (0 : V j) (0 : V k) (Pi.basisFun ℝ _ a)))) i := by
  cases i using Fin.addCases
  · simp only [fourMatrix,NormalSpec.padded,Fin.append_left,matrixCol,combine,zeros]
  rename_i i
  cases i using Fin.addCases
  · simp only [fourMatrix,NormalSpec.padded,Fin.append_left,Fin.append_right,matrixCol,combine,zeros]
  rename_i i
  cases i using Fin.addCases <;>
    simp only [fourMatrix,NormalSpec.padded,Fin.append_left,Fin.append_right,matrixCol,identityCol,combine]

lemma pushedFrame {W Y : Manifold} (i : C(Y,W)) (x : Y) (v : Tangent Y x) (w : Tangent W (i x))
    (h : tangentMap Y.model W.model i ⟨x,v⟩ = ⟨i x,w⟩) : push i x v = w :=
  Bundle.TotalSpace.mk_injective _ h

omit [ConnectedSpace P] in
lemma leftBasis (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (x : R.M) (i : Fin (T.a.r + S.b.ambient + n)) :
    leftFrame T x (padBasis S T.E T.b R.b.ambient (Fin.cast T.size.symm i)) =
      T.d.equiv (R.f x).1
        ((((normalFrame R T.D T.a (R.f x)).prodCongr (LinearEquiv.refl ℝ _)).prodCongr
          (LinearEquiv.refl ℝ _)) (padBasis R T.D T.a S.b.ambient i)) := by
  simp only [leftFrame,LinearEquiv.trans_apply]
  erw [Module.Basis.equiv_apply]
  rfl

lemma readLeft (x : R.M)
    {f : (model T).F ≃ₗ[ℝ] (model T).E (F (s.i x)).1}
    (hf : MatchesFrame (T := T) (F := F) (m := m) (s.i x) (R.f x).1 (leftFrame T x) f)
    (H : V m ≃ₗ[ℝ] V m) (i : Fin (totalRank T m))
    (l : normal s.W u (s.i x)) (t : Tangent R.M x) (v : normal R.M R.b.emb x)
    (q : V S.b.ambient) (z : V n)
    (h₁ : leftFrame T x (fullFrame T m i).1 =
      T.d.equiv (R.f x).1 ((T.D.equiv (R.f x) (R.b.iso x v),q),z))
    (h₂ : H (fullFrame T m i).2 = splitVec s.W u (s.i x) (-(push s.i x t)) l) :
    (adjustedFrame G (s.i x) f H i).val =
      combine l.val (splitVec R.M R.b.emb x t v) q z := by
  apply readColumn G hf
  rw [h₁,h₂]
  exact J.left x l t v q z

end ReadFrames

open Transport in
/-- The exchanged tangent columns contribute the sign of the left block permutation. -/
theorem leftMatrix : leftMatrixType := by
  intro P M n m A B R S a b c d inst h s T F u C J G conn hm hu x e b₀ g ht hg f hf
  let _ := s.compact
  obtain ⟨k,hk,l,H,hH⟩ := auxiliaryFrame hu (s.i x) e
  refine ⟨H,?_⟩
  have hw := s.dim.trans R.dim
  have hd := orderedSize R T.D T.a x
  have hkn : Even (n+k) := by rwa [← hw,← hk]
  let U := LinearEquiv.refl ℝ (V S.b.ambient)
  let L := ordered (uniformSize T m)
    (derivative s.W (padded R S (W := s.W) u) (s.i x)) e (adjustedFrame G (s.i x) f H)
  have eq : L.det = (fourMatrix H g U n).det := by
    apply sixLeftDet (actualIndex hw hk T.size (uniformSize T m))
      (leftIndex hw hk hd rfl) (actualIndexVal hw hk T.size (uniformSize T m)) (leftIndexVal hw hk hd rfl) _ _
      (orderedEven R T.D T.a (R.f x)) T.evenS hkn
    intro α
    suffices he : (fun i => L i (actualIndex hw hk T.size (uniformSize T m) α)) =
        leftFactor α • (fun i => fourMatrix H g U n i (leftIndex hw hk hd rfl α)) from
      fun i => congrFun he i
    rw [fourCol]
    -- In order, these are the glued tangent, original normal, second ambient,
    -- stabilizing, exchanged tangent and auxiliary normal columns.
    rcases α with i|i|i|i|i|i <;>
      simp [L,ordered,actualIndex,actualOrder,catIndex,leftIndex,leftOrder,leftFactor,
        Fin.append_left,Fin.append_right,U,-Fin.cast_natAdd_left,-Pi.basisFun_apply]
    · unfold padded paddedEmbedding
      erw [NormalBundles.orientedPadding.2 s.W m u hu]
      simp [-Pi.basisFun_apply,
        hH,combine,zeros]
      rfl
    · erw [hg.2 i]
      simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readLeft G x hf H
          (Fin.castAdd m (Fin.cast T.size.symm (Fin.castAdd n (Fin.castAdd S.b.ambient i)))) 0 0 (nc R x (Fin.cast (T.a.size (R.f x)).symm i)) 0 0
          (by rw [fullFrame,prodLeft]; dsimp only; rw [leftBasis]; simp only [prodLeft,padBasis,LinearEquiv.prodCongr_apply,
            LinearEquiv.refl_apply]; erw [normalCol R T.D T.a x i])
          (by simp [fullFrame,prodLeft,splitVec,push])
    · simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readLeft G x hf H
          (Fin.castAdd m (Fin.cast T.size.symm (Fin.castAdd n (Fin.natAdd T.a.r i)))) 0 0 0 (Pi.basisFun ℝ _ i) 0
          (by rw [fullFrame,prodLeft]; dsimp only; rw [leftBasis]; simp [prodLeft,prodRight,padBasis])
          (by simp [fullFrame,prodLeft,splitVec,push])
    · simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readLeft G x hf H
          (Fin.castAdd m (Fin.cast T.size.symm (Fin.natAdd (T.a.r+S.b.ambient) i))) 0 0 0 0 (Pi.basisFun ℝ _ i)
          (by rw [fullFrame,prodLeft]; dsimp only; rw [leftBasis]; simp [prodLeft,prodRight,padBasis])
          (by simp [fullFrame,prodLeft,splitVec,push])
    · erw [hg.1 i]
      have hp := pushedFrame s.i x _ _ (ht i)
      simpa only [splitVec,map_neg,Submodule.coe_zero,add_zero,negCombine] using
        readLeft G x hf H
          (Fin.natAdd (T.b.r+R.b.ambient+n) (Fin.cast hk.symm (Fin.castAdd k (Fin.cast hw.symm i)))) 0 (-(b₀ (Fin.cast R.dim.symm i))) 0 0 0
          (by simp [fullFrame,prodRight]; exact (map_zero _).symm)
          (by simp [fullFrame,prodRight,-Pi.basisFun_apply,hH,splitVec,push] at hp ⊢; exact congrArg _ hp.symm)
    · erw [hH,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readLeft G x hf H
          (Fin.natAdd (T.b.r+R.b.ambient+n) (Fin.cast hk.symm (Fin.natAdd s.W.dim i))) (l i) 0 0 0 0
          (by simp [fullFrame,prodRight]; exact (map_zero _).symm)
          (by simp [fullFrame,prodRight,-Pi.basisFun_apply,hH,splitVec,push])
  change polarity L.det = _
  rw [eq,fourDet]
  change polarity (H.toLinearMap.det * (g.toLinearMap.det * (LinearMap.id (R := ℝ)
    (M := V S.b.ambient)).det)) = _
  rw [LinearMap.det_id,mul_one,NormalBundles.pol_mul (det_nonzero H) (det_nonzero g)]

end IndexGeometry.TOP08.SeamNormalGlue
