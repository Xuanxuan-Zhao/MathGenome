import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CornerFlip
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FiniteCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.CornerFlip
open StableData.Spec StableOperations ProjectionNormal FiniteCorners
open Spec (first flattening)
open scoped ComplexOrder CStarAlgebra
universe u
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
variable {A : Type u} [NonUnitalCStarAlgebra A] {n m k : ℕ}

/- The two cases use the same conjugation and lifting argument. True selects
projections, false selects units. We track the scalar part separately. -/
def Good (b : Bool) {D : Type*} [Ring D] [StarRing D] (x : D) : Prop :=
  if b then star x = x ∧ x*x = x else IsUnit x

lemma good_map {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    (g : D →⋆ₐ[ℂ] E) (hg : Function.Injective g) (b : Bool) (x : D) :
    Good b (g x) ↔ Good b x := by
  cases b
  · exact (respects_of_injective g hg).2.1 x
  · simp only [Good, ite_true, ← map_star, ← map_mul, hg.eq_iff]

lemma good_conj {D : Type*} [Ring D] [StarRing D] {x w : D} {b : Bool}
    (h : Good b x) (hw : w ∈ unitary D) : Good b (w*x*star w) := by
  cases b
  · have hu : IsUnit w := ⟨⟨w,star w,hw.2,hw.1⟩,rfl⟩
    exact (hu.mul (show IsUnit x from h)).mul hu.star
  · change star x = x ∧ x*x = x at h
    constructor
    · rw [star_mul,star_mul,star_star,h.1,mul_assoc]
    · simp only [mul_assoc]
      rw [← mul_assoc (star w) w,hw.1,one_mul,← mul_assoc x x,h.2]

def permMat (D : Type*) [Zero D] [One D] (e : Equiv.Perm (Fin n)) : M D n :=
  CStarMatrix.ofMatrix ((1 : Matrix (Fin n) (Fin n) D).submatrix e id)

open Matrix in
lemma perm_conj {D : Type*} [CStarAlgebra D] (e : Equiv.Perm (Fin n)) (x : M D n)
    (i j : Fin n) : (permMat D e * x * star (permMat D e)) i j = x (e i) (e j) := by
  let X := CStarMatrix.ofMatrix.symm x
  let W := (1 : Matrix (Fin n) (Fin n) D).submatrix e id
  change (W * X * Wᴴ) i j = X (e i) (e j)
  have hx : W * X = X.submatrix e id := by
    simpa [W] using (Matrix.submatrix_mul 1 X e id id Function.bijective_id).symm
  rw [hx,show Wᴴ = (1 : Matrix (Fin n) (Fin n) D).submatrix id e by simp [W],
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  simp

open Matrix in
lemma perm_unitary (e : Equiv.Perm (Fin n)) : permMat ℂ e ∈ unitary _ := by
  let W := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id
  have h : Wᴴ = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id e := by simp [W]
  constructor
  · change Wᴴ * W = 1
    rw [h,show W = _ from (rfl : W = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id),
      submatrix_mul_equiv]
    simp
  · change W * Wᴴ = 1
    rw [h,show W = _ from (rfl : W = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp

/- Apply the finite-spectrum stabilizer path to the scalar permutation.
For the flip this exponentiates the argument of a self-adjoint involution. -/
lemma move {x y : AugMat A n} {b : Bool} (h : Good b x)
    (hs : star (eps x) = eps x) (he : eps y = eps x)
    (e : Equiv.Perm (Fin n)) (hy : ∀ i j, y i j = x (e i) (e j)) :
    PathIn (fun z => Good b z ∧ eps z = eps x) x y := by
  have hw : permMat ℂ e * eps x * star (permMat ℂ e) = eps x := by
    apply CStarMatrix.ext
    intro i j
    rw [perm_conj]
    exact (congrArg (fun z : U A => z.fst) (hy i j)).symm.trans
      (congrArg (fun z : M ℂ n => z i j) he)
  obtain ⟨f,c,f0,f1,hf⟩ := stabilizer
    (Matrix.finite_spectrum (CStarMatrix.ofMatrix.symm (permMat ℂ e))) (perm_unitary e) hs hw
  have l : liftM A (permMat ℂ e) = permMat (U A) e := by
    apply CStarMatrix.ext
    intro i j
    change algebraMap ℂ (U A) ((1 : Matrix (Fin n) (Fin n) ℂ) (e i) j) =
      (1 : Matrix (Fin n) (Fin n) (U A)) (e i) j
    simp [Matrix.one_apply]
  have cl : Continuous (fun t => liftM A (f t)) := by
    change Continuous (fun t => fun i j => algebraMap ℂ (U A) (f t i j))
    have cf : Continuous (fun t i j => f t i j) := c
    exact continuous_pi fun i => continuous_pi fun j => (continuous_algebraMap ℂ (U A)).comp ((continuous_apply j).comp ((continuous_apply i).comp cf))
  refine ⟨fun t => liftM A (f t) * x * star (liftM A (f t)),
    (cl.mul continuous_const).mul cl.star,?_,?_,?_⟩
  · simp [f0,liftOne]
  · dsimp only
    rw [f1,l]
    exact CStarMatrix.ext fun i j => (perm_conj e x i j).trans (hy i j).symm
  · intro t
    refine ⟨good_conj h ⟨?_,?_⟩,?_⟩
    · rw [← map_star, ← map_mul,(hf t).1.1,liftOne]
    · rw [← map_star, ← map_mul,(hf t).1.2,liftOne]
    · rw [eps_mul,eps_mul,eps_star,epsLift]
      exact (hf t).2

local notation "K" => Compacts.Spec.B
local notation "pair" => finProdFinEquiv
local notation "T" => targetMap
local notation "S" => sourceMap

/- The source and target embeddings present the graph of Φ. -/
lemma paired {X : AugMat (K A) n} {Y : AugMat A (n*m)}
    (h : flattening A X Y) :
    ∃ z, S A n m z = X ∧ T A n m z = Y := by
  choose x hx hy using h
  let z : AugMat (M A m) n := CStarMatrix.ofMatrix fun i j =>
    ⟨(X i j).fst,CStarMatrix.ofMatrix (x i j)⟩
  refine ⟨z,CStarMatrix.ext fun i j => Unitization.ext (src_fst A z i j) ?_,?_⟩
  · rw [src_snd]
    exact Subtype.ext (hx i j).symm
  · apply CStarMatrix.ext
    intro i j
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [tgt_apply,hy]
    rfl

lemma eps_src (z : AugMat (M A m) n) : eps (S A n m z) = eps z :=
  CStarMatrix.ext (src_fst A z)

lemma eps_tgt (z : AugMat (M A m) n) (i j : Fin n) (a b : Fin m) :
    eps (T A n m z) (pair (i,a)) (pair (j,b)) =
      if a = b then eps z i j else 0 := tgt_fst A z i j a b

lemma tgt_one {z : AugMat (M A m) n} (h : eps z = 1) :
    eps (T A n m z) = 1 := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [eps_tgt,h]
  simp only [CStarMatrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split_ifs <;> simp_all

/- Only the conjugates have to lie in the range. Their scalar entries
determine membership, and isometry gives continuity of the inverse. -/
lemma pull {z w : AugMat (M A m) n} (hm : 0 < m) {b : Bool}
    (p : PathIn (fun y => Good b y ∧ eps y = eps (T A n m z))
      (T A n m z) (T A n m w)) :
    PathIn (fun y => Good b y ∧ eps y = eps (S A n m z))
      (S A n m z) (S A n m w) := by
  obtain ⟨f,c,f0,f1,h⟩ := p
  have hr (t) : f t ∈ Set.range (T A n m) := by
    refine (tgt_range A n m _).mpr ⟨eps z,?_⟩
    intro i j a d
    change eps (f t) _ _ = _
    rw [(h t).2,eps_tgt]
  choose g hg using hr
  have ht := tgt_inj A n m hm
  have ci := (respects_of_injective _ ht).1.isEmbedding
  have cg : Continuous g := ci.continuous_iff.mpr (by
    rw [show T A n m ∘ g = f from funext hg]
    exact c)
  have si := source_inj A n m
  refine ⟨_,(respects_of_injective _ si).1.continuous.comp cg,
    congrArg (S A n m) (ht ((hg 0).trans f0)),
    congrArg (S A n m) (ht ((hg 1).trans f1)),?_⟩
  intro t
  change Good b (S A n m (g t)) ∧ eps (S A n m (g t)) = _
  rw [good_map _ si,← good_map _ ht,hg,eps_src,eps_src]
  refine ⟨(h t).1,CStarMatrix.ext fun i j => ?_⟩
  let a : Fin m := ⟨0,hm⟩
  have e := congrArg (fun y : M ℂ (n*m) => y (pair (i,a)) (pair (j,a)))
    (show eps (T A n m (g t)) = eps (T A n m z) by rw [hg,(h t).2])
  simpa only [eps_tgt,ite_true] using e

variable [NeZero m]

/- Put the perturbation in copy zero and repeat the scalar in every copy. -/
def spread (z : AugMat (M A m) n) : AugMat (M A m) (n*m) :=
  CStarMatrix.ofMatrix fun r s =>
    let i := finProdFinEquiv.symm r
    let j := finProdFinEquiv.symm s
    ⟨if i.2 = j.2 then (z i.1 j.1).fst else 0,
     if i.2 = 0 ∧ j.2 = 0 then (z i.1 j.1).snd else 0⟩

lemma spread_entry (z : AugMat (M A m) n) (i j : Fin n) (a d : Fin m) :
    spread z (pair (i,a)) (pair (j,d)) =
    (⟨if a = d then (z i j).fst else 0,
      if a = 0 ∧ d = 0 then (z i j).snd else 0⟩ : U (M A m)) := by
  unfold spread
  change (fun r s : Fin (n*m) => (⟨if r.modNat = s.modNat then (z r.divNat s.divNat).fst else 0, if r.modNat = 0 ∧ s.modNat = 0 then (z r.divNat s.divNat).snd else 0⟩ : U (M A m))) (pair (i,a)) (pair (j,d)) = _
  have hd (l : Fin n) (t : Fin m) : (pair (l,t)).divNat = l := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l,t))
  have hm (l : Fin n) (t : Fin m) : (pair (l,t)).modNat = t := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l,t))
  simp only [hd,hm]

/- Put each perturbation entry in compact coordinate zero. -/
def narrow (m : ℕ) [NeZero m] (Y : AugMat A n) : AugMat (M A m) n :=
  CStarMatrix.ofMatrix fun i j =>
    ⟨(Y i j).fst,CStarMatrix.ofMatrix fun a d =>
      if a = 0 ∧ d = 0 then (Y i j).snd else 0⟩

lemma narrow_src (Y : AugMat A n) : S A n m (narrow m Y) = first A Y := by
  apply CStarMatrix.ext
  intro i j
  apply Unitization.ext (src_fst A _ i j)
  rw [src_snd]
  apply Subtype.ext
  change Compacts.finiteCorner A m (fun a d => if a = 0 ∧ d = 0 then (Y i j).snd else 0)
    = (Compacts.corner A (Y i j).snd).val
  rw [Compacts.corner_eq]
  simp [Compacts.finiteCorner,Compacts.Spec.finiteCorner,ite_and,apply_ite,show ∀ i j, Compacts.Spec.block A i j 0 = 0 from Compacts.block_zero A]

def swap : Equiv.Perm (Fin (n*m*m)) :=
  let p : (Fin n × Fin m) × Fin m ≃ Fin (n*m*m) :=
    (Equiv.prodCongr pair (Equiv.refl _)).trans pair
  let q : Equiv.Perm ((Fin n × Fin m) × Fin m) :=
    ⟨fun ((i,a),b) => ((i,b),a), fun ((i,a),b) => ((i,b),a),fun _ => rfl,fun _ => rfl⟩
  p.symm.trans (q.trans p)

lemma swap_apply (i : Fin n) (a b : Fin m) :
    swap (pair (pair (i,a),b)) = pair (pair (i,b),a) := by
  simp [swap]

lemma flipped (z : AugMat (M A m) n) (r s : Fin (n*m*m)) :
    T A (n*m) m (narrow m (T A n m z)) r s =
      T A (n*m) m (spread z) (swap r) (swap s) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,c⟩,rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,d⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [swap_apply,swap_apply]
  apply Unitization.ext
  · rw [tgt_fst,tgt_fst,spread_entry]
    change (if b = c then (T A n m z (pair (i,a)) (pair (j,d))).fst else 0) =
      if a = d then (if b = c then (z i j).fst else 0) else 0
    rw [tgt_fst]
    split_ifs <;> rfl
  · rw [tgt_snd,tgt_snd,spread_entry]
    change (if b = 0 ∧ c = 0 then (T A n m z (pair (i,a)) (pair (j,d))).snd else 0) =
      (if b = 0 ∧ c = 0 then (z i j).snd else (0 : M A m)) a d
    rw [tgt_snd]
    split <;> rfl

lemma flip_eps (z : AugMat (M A m) n) :
    eps (spread z) = eps (T A n m z) := by
  apply CStarMatrix.ext
  intro r s
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,d⟩,rfl⟩ := finProdFinEquiv.surjective s
  rw [eps_tgt]
  change (spread z _ _).fst = _
  rw [spread_entry]
  rfl

lemma flip_path (z : AugMat (M A m) n) {b : Bool}
    (h : Good b (S A (n*m) m (spread z)))
    (hi : b = false → eps z = 1) :
    PathIn (fun y => Good b y ∧ eps y = eps (S A (n*m) m (spread z)))
      (S A (n*m) m (spread z)) (first A (T A n m z)) := by
  have hm := NeZero.pos m
  rw [← narrow_src (m:=m)]
  apply pull hm
  have hg := (good_map _ (tgt_inj A (n*m) m hm) b (spread z)).mpr
    ((good_map _ (source_inj A (n*m) m) b (spread z)).mp h)
  refine move hg ?_ ?_ swap (flipped z)
  · cases b
    · rw [tgt_one (by rw [flip_eps,tgt_one (hi rfl)]),star_one]
    · exact (epsP (show Projection (U A) _ from hg)).1
  · apply CStarMatrix.ext
    intro r s
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨j,d⟩,rfl⟩ := finProdFinEquiv.surjective s
    rw [eps_tgt,eps_tgt,flip_eps]
    rfl

/- Separate the first copy from the remaining k copies. -/
def order : Fin (n*(k+1)) ≃ Fin (n+n*k) :=
  finProdFinEquiv.symm.trans <| (Equiv.prodCongr (Equiv.refl _) (finSuccEquiv k)).trans <|
    (Equiv.prodComm _ _).trans <| optionProdEquiv.trans <|
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans pair)).trans finSumFinEquiv

lemma order_zero (i : Fin n) : order (pair (i,(0 : Fin (k+1)))) = i.castAdd (n*k) := by
  simp [order]

lemma order_succ (i : Fin n) (a : Fin k) :
    order (pair (i,a.succ)) = (pair (i,a)).natAdd n := by simp [order]

def extra (k : ℕ) (X : AugMat A n) : AugMat A (n*k) :=
  liftM A (eps (T A n k (liftM (M A k) (eps X))))

lemma extra_entry (X : AugMat A n) (i j : Fin n) (a d : Fin k) :
    extra k X (pair (i,a)) (pair (j,d)) =
      (Unitization.inl (if a = d then (X i j).fst else 0) : U A) := by
  change algebraMap ℂ (U A) (eps (T A n k (liftM (M A k) (eps X))) _ _) = _
  rw [eps_tgt,epsLift]
  rfl

lemma extra_proj {X : AugMat A n} (h : Projection (U A) X) :
    Projection (U A) (extra k X) := by
  have p := liftP (A:=M A k) (epsP h)
  apply liftP
  apply epsP
  exact ⟨by rw [← map_star,p.1], by rw [← map_mul,p.2]⟩

lemma extra_one {X : AugMat A n} (h : eps X = 1) : extra k X = 1 := by
  unfold extra
  rw [h,liftOne,map_one,eps_one,liftOne]

lemma spread_src (z : AugMat (M A m) n) (i j : Fin n) (a d : Fin m) :
    S A (n*m) m (spread z) (pair (i,a)) (pair (j,d)) =
      (⟨if a = d then (S A n m z i j).fst else 0,
        if a = 0 ∧ d = 0 then (S A n m z i j).snd else 0⟩ : U (K A)) := by
  apply Unitization.ext
  · rw [src_fst,spread_entry,src_fst]
  · rw [src_snd,spread_entry,src_snd]
    change embed A m (if a = 0 ∧ d = 0 then (z i j).snd else 0) = if a = 0 ∧ d = 0 then embed A m (z i j).snd else 0
    split <;> simp

lemma spread_order (z : AugMat (M A (k+1)) n) (r s : Fin (n*(k+1))) :
    S A _ _ (spread z) r s =
      B (S A _ _ z) (extra k (S A _ _ z)) (order r) (order s) := by
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,d⟩,rfl⟩ := finProdFinEquiv.surjective s
  rw [spread_src]
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp only [order_zero,order_succ,Bll,Blr,Brl,Brr,extra_entry,Fin.succ_inj,
      Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),false_and,true_and,ite_true,ite_false] <;> rfl

lemma perm_proj {C : Type*} [CStarAlgebra C] {x : M C n} {y : M C k}
    (h : Projection C x) (e : Fin k ≃ Fin n)
    (a : ∀ i j, y i j = x (e i) (e j)) :
    ∃ g : Projection C y, v h = v g := by
  have en : k = n := by simpa using Fintype.card_congr e
  subst k
  have g : Projection C y := by
    obtain ⟨w,hw,hw'⟩ := perm_unit e a
    rw [← hw']
    exact good_conj (b:=true) h hw
  exact ⟨g,Quot.sound ((projTheory C).reindex (x:=⟨n,x,h⟩) (y:=⟨n,y,g⟩) e a)⟩

lemma perm_inv {x : AugMat A n} {y : AugMat A k}
    (h : RelativeInvertible A x) (hy : eps y = 1) (e : Fin k ≃ Fin n)
    (a : ∀ i j, y i j = x (e i) (e j)) :
    RelativeInvertible A y ∧
      ∀ {w : AugMat A k}, PathIn (RelativeInvertible A) y w →
      ∀ {l} (d : l ≤ n) (z : AugMat A l), identityPad (U A) d z = x →
        InvertiblePicture.Spec.Stable (RelativeInvertible A) z w := by
  have en : k = n := by simpa using Fintype.card_congr e
  subst k
  have he : eps x = 1 := h.2
  obtain ⟨f,c,f0,f1,hf⟩ := move (x:=x) (y:=y) (b:=false) h.1
    (by rw [he,star_one]) (hy.trans he.symm) e a
  have p : PathIn (RelativeInvertible A) x y :=
    ⟨f,c,f0,f1,fun t => ⟨(hf t).1,(hf t).2.trans he⟩⟩
  refine ⟨by rw [← f1]; exact ⟨(hf 1).1,(hf 1).2.trans he⟩,?_⟩
  intro w q l d z hz
  refine ⟨n,d,le_rfl,?_⟩
  rw [hz]
  change PathIn (RelativeInvertible A) x ((uTheory A).pad (le_refl n) w)
  rw [Theory.pad_self]
  exact InvertiblePicture.ij.mpr ((InvertiblePicture.ij.mp p).trans (InvertiblePicture.ij.mp q))

lemma ref_order (z : AugMat (M A (k+1)) n) (r s : Fin (n*(k+1))) :
    first A (liftM A (eps (T A n (k+1) z))) r s =
      B (liftM (K A) (eps (S A _ _ z))) (extra k (S A _ _ z)) (order r) (order s) := by
  have h : first A (liftM A (eps (T A n (k+1) z))) =
      liftM (K A) (eps (S A _ _ (spread z))) := by
    rw [eps_src,flip_eps]
    have hz : Compacts.corner A 0 = 0 :=
      Subtype.ext ((Compacts.corner_eq A 0).trans (Compacts.block_zero A 0 0))
    apply CStarMatrix.ext
    intro i j
    apply Unitization.ext
    · rfl
    exact hz
  rw [h]
  have eq (X : AugMat (K A) n) :
      liftM (K A) (eps (B X (extra k X))) =
        B (liftM (K A) (eps X)) (extra k X) := by
    rw [eps_B]
    unfold extra
    rw [epsLift]
    apply CStarMatrix.ext
    intro i j
    change algebraMap ℂ (U (K A)) (B _ _ i j) = _
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;> simp <;> rfl
  rw [← eq]
  exact congrArg (fun x : U (K A) => algebraMap ℂ (U (K A)) x.fst) (spread_order z r s)

open Algebra GrothendieckAddGroup D01.Groups

theorem projection : Spec.projection.{u} := by
  intro p A _ n m hm X Y f h
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨z,rfl,rfl⟩ := paired f
    have g := (good_map _ (tgt_inj A n _ hm) true z).mpr
      ((good_map _ (source_inj A n _) true z).mp h)
    have hs := liftP (A:=K A) (epsP h)
    have hd := extra_proj (k:=k) h
    obtain ⟨ha,ea⟩ := perm_proj (projB h hd) order (spread_order z)
    obtain ⟨hb,eb⟩ := perm_proj (projB hs hd) order (ref_order z)
    obtain ⟨q,c,q0,q1,hq⟩ := flip_path z (b:=true) ha (by simp)
    have hp (t) : Projection (U (K A)) (q t) := (hq t).1
    have hy : Projection (U (K A)) (first A (T A n (k+1) z)) := q1 ▸ hp 1
    have e := D01.Basics.vPath ha hy ⟨q,c,q0,q1,hp⟩
    refine ⟨g,hs,hy,hb,?_⟩
    change of (v h) - of (v hs) = of (v hy) - of (v hb)
    rw [← e,← ea,← eb,vadd h hd,vadd hs hd,map_add,map_add]
    abel

theorem invertible : Spec.invertible.{u} := by
  intro A _ n m hm X Y f h
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨z,rfl,rfl⟩ := paired f
    have g := (good_map _ (tgt_inj A n _ hm) false z).mpr
      ((good_map _ (source_inj A n _) false z).mp h.1)
    have he : eps (S A _ _ z) = 1 := h.2
    have hz : eps z = 1 := (eps_src z).symm.trans he
    have hy := tgt_one hz
    have hs : eps (S A _ _ (spread z)) = 1 := by rw [eps_src,flip_eps,hy]
    have d := spread_order z
    rw [extra_one he] at d
    obtain ⟨ha,ea⟩ := perm_inv (InvertiblePicture.iB h
      (InvertiblePicture.inc (rel_one (n:=n*k)))) hs order d
    obtain ⟨q,c,q0,q1,hq⟩ := flip_path z (b:=false) ha.1 (fun _ => hz)
    have hp (t) : RelativeInvertible (K A) (q t) := ⟨(hq t).1,(hq t).2.trans hs⟩
    refine ⟨⟨g,hy⟩,q1 ▸ hp 1,ea ⟨q,c,q0,q1,hp⟩ (Nat.le_add_right n (n*k)) _ ?_⟩
    exact InvertiblePicture.padB _ _
end IndexGeometry.AN10.CornerFlip
