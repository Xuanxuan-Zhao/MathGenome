import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottBlockSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelProducts
import Mathlib.Data.List.OfFn

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.BottBlockSigns
open BottDiagonalMapSpec BottDiagonalProductSpec BottBlockSignsSpec
open OrthogonalSpec ConfigurationSpec ConnectiveSpec CentralSpec PermutationSpec
open DiagonalSpec (shuffle block)
open KuLevelProductsSpec (coeff)
open KuStableProduct (B Cube)
open KuLevelProducts (mul mul_apply split blockSign)
open BottDiagonalMap (blockTimes blockTimes_surjective)
open List (ofFn)
set_option maxHeartbeats 1500000
variable {p q l r a b c d k n : ℕ}

def sg (e : Fin p ≃ Fin q) : ℤ :=
  (Equiv.Perm.sign (e.trans (finCongr (Fin.equiv_iff_eq.mp ⟨e.symm⟩))) : ℤ)

lemma sg_self (e : Fin p ≃ Fin p) : sg e = Equiv.Perm.sign e := by
  unfold sg
  congr 2

lemma sg_trans (e : Fin p ≃ Fin q) (f : Fin q ≃ Fin l) :
    sg (e.trans f) = sg f * sg e := by
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro e)
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro f)
  rw [sg_self,sg_self,sg_self,Equiv.Perm.sign_trans,Units.val_mul]

lemma sg_block (e : Fin p ≃ Fin q) (f : Fin l ≃ Fin r) :
    sg (block e f) = sg e * sg f := by
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro e)
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro f)
  rw [sg_self,sg_self,sg_self,blockSign,Units.val_mul]

@[simp] lemma sg_cast (h : p=q) : sg (finCongr h) = 1 := by
  subst q
  rw [sg_self]
  exact congrArg Units.val (Equiv.Perm.sign_one (α := Fin p))

lemma inversions (e : Fin p ≃ Fin q) :
    sg e = ∏ i, ∏ j, if i < j then (if e i < e j then (1:ℤ) else -1) else 1 := by
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro e)
  rw [sg_self,Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod,← Finset.filter_lt_eq_Ioi,Finset.prod_filter,apply_ite Units.val,
    Units.val_one,Units.val_neg]

lemma sg_swap (a b : ℕ) : sg (swapBlocks a b) = (-1:ℤ)^(a*b) := by
  rw [inversions,Fin.prod_univ_add]
  simp only [Fin.prod_univ_add,Diagonal.sl,Diagonal.sr,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_self,Finset.prod_const_one,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul,mul_one]
  rw [pow_mul]

lemma sg_shuffle (a b c d : ℕ) : sg (shuffle a b c d) = (-1:ℤ)^(b*c) := by
  rw [inversions]
  simp only [Fin.prod_univ_add,Diagonal.sh1,Diagonal.sh2,Diagonal.sh3,Diagonal.sh4,
    Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,Nat.add_lt_add_iff_left]
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_self,Finset.prod_const_one,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul,mul_one]
  rw [Nat.mul_comm b c,pow_mul]

lemma list_cast (h : p=q) (t : Cube q) : ofFn (t ∘ finCongr h) = ofFn t := by
  subst q
  rfl

lemma list_insert (z : Cube (d+2)) (s : Cube n) :
    ofFn (BottDiagonalMap.insertTimes d n z s) = ofFn z ++ (ofFn s).reverse := by
  induction n with
  | zero => simp [BottDiagonalMap.insertTimes]
  | succ n ih =>
    rw [List.ofFn_succ (f := s)]
    change ofFn (Fin.snoc (BottDiagonalMap.insertTimes d n z (fun i => s i.succ)) (s 0) :
      Cube (d+n+2+1)) = _
    rw [Fin.snoc_eq_append,List.ofFn_fin_append,ih]
    simp [List.ofFn_succ]

def flat (s : Blocks k) : Cube (k*3) :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma list_flat (s : Blocks k) :
    ofFn (flat s) = (ofFn (fun i => ofFn (s i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val*3+j.val,by omega⟩ : Fin (k*3)) = finProdFinEquiv (i,j) :=
    Fin.ext (by change i.val*3+j.val = j.val + 3*i.val; omega)
  simp only [flat,h,Equiv.symm_apply_apply]

lemma list_block (z : Cube (d+2)) (s : Blocks k) :
    ofFn (blockTimes z s) = ofFn z ++ (ofFn (flat s)).reverse :=
  list_insert z (flat s)

def ex (M : Model) (x : CubeAt M.Z k n) : B (n+k*3+2) (k+k) :=
  expandCube n (k*3) (level (k+k)) (mapLoop (M.w k) (mapLoop (backChart M k) x))

lemma ex_eval (M : Model) (x : CubeAt M.Z k n) (z : Cube (n+2)) (s : Blocks k) :
    ex M x (blockTimes z s) = evalBlock M k (x z) s :=
  BottDiagonalMap.expand_apply n (k*3) _ _ z (flat s)

lemma raw_eq (M : Model) (x : CubeAt M.Z k n) :
    raw M x = coeff M (k+k) (n+k*3+2) (ex M x) (by omega) :=
  (KuLevelSigns.coefficient M (d := n+k+2) (n := n+k*3) (l := k+k)
    (by omega) (by omega) (ex M x)).symm

open private act from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
lemma transport (M : Model) (x : B p l) (y : B q r) (h : l ≤ p) (hp : 2 ≤ p)
    (e : Fin q ≃ Fin p) (f : Fin l ≃ Fin r)
    (H : ∀ t : Cube p, y (t ∘ e) = M.a (permutation f) (x t)) :
    coeff M r q y (by have := Fin.equiv_iff_eq.mp ⟨e⟩; have := Fin.equiv_iff_eq.mp ⟨f⟩; omega) =
      sg e * sg f * coeff M l p x h := by
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro e.symm)
  obtain rfl := Fin.equiv_iff_eq.mp (Nonempty.intro f)
  obtain ⟨n,rfl⟩ : ∃ n, p=n+2 := ⟨p-2,by omega⟩
  let z := mapLoop (act M f) x
  have E : ∀ t : Cube (n+2), y t = z (t ∘ e.symm) := by
    intro t
    have g := H (t ∘ e.symm)
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at g
    exact g
  rw [coeff,coeff,KuLevelSigns.domain M l n h e.symm z y E,
    KuLevelSigns.target M l n h f x z (fun _ => rfl),sg_self,sg_self,
    Equiv.Perm.sign_symm,mul_assoc]

lemma rearrange (M : Model) (x : B p l) (y : B q r) (h : l ≤ p) (hp : 2 ≤ p)
    (a b c : ℕ) (hx : p = a+(b+c)) (hy : q = a+(c+b))
    (g : Equiv.Perm (Fin b)) (f : Fin l ≃ Fin r)
    (H : ∀ t : Cube p, ∃ (u : Cube a) (v : Cube b) (w : Cube c) (z : Cube q),
      ofFn t = ofFn u ++ ofFn v ++ ofFn w ∧
      ofFn z = ofFn u ++ ofFn w ++ ofFn (v ∘ g) ∧
      y z = M.a (permutation f) (x t)) :
    coeff M r q y (by have := Fin.equiv_iff_eq.mp ⟨f⟩; omega) =
      (-1:ℤ)^(b*c) * sg g * sg f * coeff M l p x h := by
  let i := Equiv.refl (Fin a)
  let j := Equiv.refl (Fin c)
  let e := (finCongr hy).trans ((block i ((block j g).trans (swapBlocks b c))).trans
    (finCongr hx.symm))
  have E : sg e = (-1:ℤ)^(b*c) * sg g := by
    simp only [e,sg_trans,sg_cast,sg_block,sg_swap,
      show sg i = 1 from sg_cast rfl,show sg j = 1 from sg_cast rfl,one_mul,mul_one]
  rw [← E]
  apply transport M x y h hp e f
  intro t
  obtain ⟨u,v,w,z,ht,hz,he⟩ := H t
  suffices t ∘ e = z by rw [this,he]
  have T : t ∘ finCongr hx.symm = Fin.append u (Fin.append v w) := by
    apply List.ofFn_injective
    rw [list_cast,ht,List.ofFn_fin_append,List.ofFn_fin_append,List.append_assoc]
  have W : (Fin.append u (Fin.append v w)) ∘ block i ((block j g).trans (swapBlocks b c)) =
      Fin.append u (Fin.append w (v ∘ g)) := by
    funext s
    cases s using Fin.addCases with
    | left s => simp [i]
    | right s =>
      cases s using Fin.addCases with
      | left s => simp [j]
      | right s => simp
  apply List.ofFn_injective
  change ofFn (((t ∘ finCongr hx.symm) ∘ block i ((block j g).trans (swapBlocks b c))) ∘
    finCongr hy) = _
  rw [list_cast,T,W,List.ofFn_fin_append,List.ofFn_fin_append,hz,List.append_assoc]

lemma prod (M : Model) (x : B p l) (y : B q r) (h : l ≤ p) (k : r ≤ q)
    (hp : 0 < p) (hq : 0 < q) :
    coeff M (l+r) (p+q) (mul M x y) (by omega) =
    (-1 : ℤ)^(l*r) * coeff M l p x h * coeff M r q y k :=
  KuLevelProducts.allLevels M x y h k hp hq

lemma rev_list (s : Cube k) :
    ofFn (s ∘ Fin.revPerm) = (ofFn s).reverse := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  apply congrArg s
  apply Fin.ext
  simp [Fin.revPerm,Fin.rev]
  omega

lemma flat_app (s : Blocks a) (t : Blocks b) :
    ofFn (flat (Fin.append s t)) = ofFn (flat s) ++ ofFn (flat t) := by
  rw [list_flat,list_flat,list_flat,List.ofFn_add]
  simp only [Fin.append_left',Fin.append_right,List.flatten_append]

lemma even_pow (k : ℕ) : (-1:ℤ)^(k+k) = 1 := (show Even (k+k) from ⟨k,rfl⟩).neg_one_pow

lemma pairSign (M : Model) : PairSign M := by
  intro i j n m x y z H
  rw [raw_eq,raw_eq,raw_eq]
  let X := ex M x
  let Y := ex M y
  let g := Equiv.refl (Fin (i*3))
  have E := rearrange M (mul M X Y) (ex M z) (by omega) (by omega)
    (n+2) (i*3) (m+j*3+2) (by omega) (by omega) g (shuffle i i j j)
  have F : ∀ t : Cube ((n+i*3+2)+(m+j*3+2)), ∃ (u : Cube (n+2)) (v : Cube (i*3))
      (w : Cube (m+j*3+2)) (o : Cube (n+2+m+(i+j)*3+2)),
      ofFn t = ofFn u ++ ofFn v ++ ofFn w ∧
      ofFn o = ofFn u ++ ofFn w ++ ofFn (v ∘ g) ∧
      ex M z o = M.a (permutation (shuffle i i j j)) (mul M X Y t) := by
    intro t
    obtain ⟨v,w,rfl⟩ := split t
    obtain ⟨s,A,rfl⟩ := blockTimes_surjective n i v
    obtain ⟨u,B',rfl⟩ := blockTimes_surjective m j w
    refine ⟨s,flat A ∘ Fin.revPerm,blockTimes u B',blockTimes (d := n+2+m)
      (show Cube ((n+2)+(m+2)) from Fin.append s u) (Fin.append A B'),?_,?_,?_⟩
    · rw [List.ofFn_fin_append,list_block,rev_list]
    · change _ = _ ++ ofFn (flat A ∘ Fin.revPerm)
      rw [list_block,List.ofFn_fin_append,flat_app,List.reverse_append,list_block,rev_list]
      simp only [List.append_assoc]
    · unfold X Y
      rw [mul_apply,ex_eval,ex_eval,ex_eval,H]
      have e : Fin.append A B' ∘ Fin.castAdd j = A := funext fun _ => Fin.append_left _ _ _
      have f : Fin.append A B' ∘ Fin.natAdd i = B' := funext fun _ => Fin.append_right _ _ _
      unfold combine
      rw [e,f]
      rfl
  have P := KuLevelProducts.parity M Y (by omega) (by omega)
  rw [even_pow,one_mul] at P
  rw [E F,prod M X Y (by omega) (by omega) (by omega) (by omega),
    sg_shuffle,show sg g = 1 from sg_cast rfl,pow_mul (-1:ℤ) (i+i),even_pow,one_pow]
  change _ = _ * (coeff M _ _ X _ * coeff M _ _ Y _)
  rw [Nat.mul_comm (i*3),pow_mul (-1:ℤ) (m+j*3+2)]
  have K (a : ℕ) : ((-1:ℤ)^(m+j*3+2))^a * coeff M _ _ Y (by omega) =
      coeff M _ _ Y (by omega) := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ,mul_assoc,P,ih]
  linear_combination (-1:ℤ)^(i*j) * coeff M _ _ X (by omega) * K (i*3)

lemma rev3 : sg (@Fin.revPerm 3) = -1 := by
  rw [inversions]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide

lemma rev6 : sg (@Fin.revPerm 6) = -1 := by
  rw [inversions]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide

lemma locSign (M : Model) : LocSign M := by
  intro n x y H
  rw [raw_eq,← KuLevelSigns.coefficient M (n := n) (l := 2) (d := n) (by omega) (by omega) x]
  let X := mul M (mul M x M.f) M.f
  have E := rearrange M X (ex M y) (by omega) (by omega)
    (n+2) 6 0 (by omega) (by omega) Fin.revPerm (swapBlocks 2 2)
  have F : ∀ t : Cube (n+2+3+3), ∃ (u : Cube (n+2)) (v : Cube 6)
      (w : Cube 0) (o : Cube (n+2*3+2)),
      ofFn t = ofFn u ++ ofFn v ++ ofFn w ∧
      ofFn o = ofFn u ++ ofFn w ++ ofFn (v ∘ Fin.revPerm) ∧
      ex M y o = M.a (permutation (swapBlocks 2 2)) (X t) := by
    intro t
    obtain ⟨v,w,rfl⟩ := split (p := n+2+3) (q := 3) t
    obtain ⟨s,u,rfl⟩ := split (p := n+2) (q := 3) v
    let A : Blocks 2 := Fin.cons u (fun _ => w)
    refine ⟨s,flat A,Fin.elim0,blockTimes s A,?_,?_,?_⟩
    · rw [List.ofFn_fin_append,List.ofFn_fin_append,list_flat,List.ofFn_zero,List.append_nil,List.append_assoc]
      rfl
    · rw [list_block,rev_list,List.ofFn_zero,List.append_nil]
    · unfold X
      erw [mul_apply,mul_apply,ex_eval,H,BottDiagonalMap.insertion]
      rfl
  rw [E F,rev6,sg_swap]
  unfold X
  rw [prod M _ M.f (by omega) (by decide) (by omega) (by decide),
    prod M x M.f (by omega) (by decide) (by omega) (by decide),
    (KuLevelProducts.product M).1]
  change _ = coeff M 2 (n+2) x (by omega)
  rcases M.sign with h|h <;> rw [h] <;> ring

lemma list_snoc (s : Cube n) (t : I) :
    ofFn (Fin.snoc s t : Cube (n+1)) = ofFn s ++ [t] := by
  rw [Fin.snoc_eq_append,List.ofFn_fin_append]
  rfl

lemma list_cons (u : Cube 3) (A : Blocks k) :
    ofFn (flat (Fin.cons u A)) = ofFn u ++ ofFn (flat A) := by
  rw [list_flat,list_flat,List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.flatten_cons]

lemma list_inner (s : Cube n) (u : Cube 3) :
    ofFn (Fin.append s u ∘ block (Equiv.refl (Fin n)) Fin.revPerm) =
    ofFn s ++ (ofFn u).reverse := by
  have E : Fin.append s u ∘ block (Equiv.refl (Fin n)) Fin.revPerm =
      Fin.append s (u ∘ Fin.revPerm) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [E,List.ofFn_fin_append,rev_list]

lemma onePair (M : Model) (z : level 1) :
    M.m.pair 0 1 M.m.one z = z := by
  erw [M.m.comm 0 1,M.m.rightUnit,
    show swapBlocks 0 1 = Equiv.refl _ by apply Equiv.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _,
    Diagonal.permId,(A M.a M.v).property.identity]

def rot (k : ℕ) := block (finRotate (k+1)) (finRotate (k+1))

lemma step_eval (M : Model) (x : CubeAt M.Z k n) (y : CubeAt M.Z (k+1) (n+1))
    (H : ∀ (v : Cube (n+2)) (s : I),
      evalBlock M (k+1) (y (Fin.snoc v s)) =
        rotatePoint (finRotate (k+1)) (combine M.m (evalBlock M k (x v))
          (insertPoint M.m (fun t => M.f t) (M.a (circle 0 s) M.m.one))))
    (e : Rep 0) (he : ∀ w, e w = M.a (circle 0 (w 0)) M.m.one)
    (s : Cube (n+2)) (A : Blocks k) (u : Cube 3) (w : Cube 1) :
    ex M y (blockTimes (d := n+1) (Fin.snoc s (w 0)) (Fin.cons u A)) =
      M.a (permutation ((shuffle k k 1 1).trans (rot k)))
        (mul M (ex M x) (mul M M.f e) (Fin.append (blockTimes s A) (Fin.append u w))) := by
  have L : ((Fin.cons u A : Blocks (k+1)) ∘ finRotate (k+1)) ∘ Fin.castAdd 1 = A := by
    rw [show (Fin.cons u A : Blocks (k+1)) ∘ finRotate (k+1) = Fin.snoc A u from
      (Fin.snoc_eq_cons_rotate A u).symm]
    funext i
    change (Fin.snoc A u : Blocks (k+1)) i.castSucc = _
    rw [Fin.snoc_castSucc]
  have R : ((Fin.cons u A : Blocks (k+1)) ∘ finRotate (k+1)) (Fin.natAdd k (0 : Fin 1)) = u := by
    change (Fin.cons u A : Blocks (k+1)) (finRotate (k+1) (Fin.last k)) = _
    rw [finRotate_last,Fin.cons_zero]
  erw [mul_apply,mul_apply,ex_eval,ex_eval,H,he,Diagonal.permComp]
  refine Eq.trans ?_ (M.v.composition (permutation (rot k)) (permutation (shuffle k k 1 1)) _).symm
  have pow (b : Blocks 1) : ringPower M.m (fun t => M.f t) 1 b = M.f (b 0) :=
    onePair M (M.f (b 0))
  unfold rotatePoint combine insertPoint
  rw [L,pow]
  exact congrArg (fun v => M.a (permutation (rot k)) (M.a (permutation (shuffle k k 1 1))
    (M.m.pair _ _ (evalBlock M k (x s) A)
      (M.m.pair 1 1 (M.f v) (M.a (circle 0 (w 0)) M.m.one))))) R

lemma rot_sign (k : ℕ) : sg (rot k) = 1 := by
  rw [rot,sg_block,sg_self]
  simp [← pow_add,even_pow]

lemma stepSign (M : Model) : StepSign M := by
  intro k n x y H
  obtain ⟨e,he,e1⟩ := (KuLevelProducts.product M).2.1
  rw [raw_eq,raw_eq]
  let X := mul M (ex M x) (mul M M.f e)
  let g := block (Equiv.refl (Fin (k*3))) (@Fin.revPerm 3)
  let f := (shuffle k k 1 1).trans (rot k)
  have E := rearrange M X (ex M y) (by omega) (by omega)
    (n+2) (k*3+3) 1 (by omega) (by omega) g f
  have F : ∀ t : Cube ((n+k*3+2)+(3+1)), ∃ (u : Cube (n+2)) (v : Cube (k*3+3))
      (w : Cube 1) (o : Cube (n+1+(k+1)*3+2)),
      ofFn t = ofFn u ++ ofFn v ++ ofFn w ∧
      ofFn o = ofFn u ++ ofFn w ++ ofFn (v ∘ g) ∧
      ex M y o = M.a (permutation f) (X t) := by
    intro t
    obtain ⟨v,r,rfl⟩ := split (p := n+k*3+2) (q := 3+1) t
    obtain ⟨s,A,rfl⟩ := blockTimes_surjective n k v
    obtain ⟨u,w,rfl⟩ := split (p := 3) (q := 1) r
    refine ⟨s,Fin.append (flat A ∘ Fin.revPerm) u,w,
      blockTimes (d := n+1) (Fin.snoc s (w 0)) (Fin.cons u A),?_,?_,step_eval M x y H e he s A u w⟩
    · simp only [List.ofFn_fin_append,list_block,rev_list,List.append_assoc]
    · unfold g
      rw [list_block,list_snoc,list_cons,List.reverse_append,list_inner,rev_list]
      rfl
  have G : sg g = -1 := by
    rw [sg_block,rev3,show sg (Equiv.refl (Fin (k*3))) = 1 from sg_cast rfl,one_mul]
  have J : sg f = (-1:ℤ)^k := by
    rw [sg_trans,rot_sign,sg_shuffle,one_mul,mul_one]
  rw [E F,G,J]
  unfold X
  erw [prod M (ex M x) (mul M M.f e) (by omega) (by decide) (by omega) (by decide),
    prod M M.f e (by decide) (by decide) (by decide) (by decide),
    (KuLevelProducts.product M).1,e1]
  rw [pow_mul (-1:ℤ) (k+k),even_pow,one_pow]
  have W : (-1:ℤ)^(k*3+3) * (-1:ℤ)^k = -1 := by
    rw [← pow_add,show k*3+3+k = (k*2+k*2)+3 by omega,pow_add,even_pow]
    decide
  rw [Nat.mul_one,mul_right_comm _ (-1:ℤ) ((-1:ℤ)^k),W]
  ring

theorem signs : BottBlockSignsSpec.signs := fun M => ⟨stepSign M,locSign M,pairSign M⟩
end IndexGeometry.TOP05.BottBlockSigns
