import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open JointTopology unitInterval
open scoped ContinuousMap
namespace IndexGeometry.TOP08.SeamFrames
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec TOP05.PlaneBundle TOP05.Transport
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P W : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}
variable {X : Type} [TopologicalSpace X]
open Bundle
variable {Y : Type} [TopologicalSpace Y]

def pullOrientation (D : VBundle ℝ Y) (o : FrameOrientation D) (f : C(X,Y)) :
    FrameOrientation (D.pullback f) where
  sign a := ⟨fun z => o.sign (f a) ⟨f z.val,z.property⟩,
    (o.sign (f a)).continuous.comp ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  compatible a b x ha hb := by
    have h := o.compatible (f a) (f b) (f x) ha hb
    have eq : ((chart (D.pullback f) a).coordChangeL ℝ
        (chart (D.pullback f) b) x).toLinearEquiv.toLinearMap =
        ((chart D (f a)).coordChangeL ℝ (chart D (f b)) (f x)).toLinearEquiv.toLinearMap := by
      ext v
      change (chart (D.pullback f) a).coordChangeL ℝ (chart (D.pullback f) b) x v =
        (chart D (f a)).coordChangeL ℝ (chart D (f b)) (f x) v
      rw [(chart D (f a)).coordChangeL_apply (chart D (f b)) (show f x ∈ _ ∩ _ from ⟨ha,hb⟩),
        Trivialization.coordChangeL_apply' _ _ ⟨ha,hb⟩]
      rfl
    rw [eq]
    exact h

theorem pullPositive (D : VBundle ℝ Y) (o : FrameOrientation D) (f : C(X,Y))
    (x : X) (e : D.F ≃ₗ[ℝ] D.E (f x)) :
    Positive (pullOrientation D o f) x e ↔ Positive o (f x) e := by rfl

def addOrientation (D : VBundle ℝ X) (o : FrameOrientation D) (k : ℕ) :
    FrameOrientation (D.sum (VBundle.trivial ℝ X k)) where
  sign a := ⟨fun z => o.sign a ⟨z.val,z.property.1⟩,
    (o.sign a).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  compatible a b x ha hb := by
    let T := VBundle.trivial ℝ X k
    have eq : ((chart (D.sum T) a).coordChangeL ℝ (chart (D.sum T) b) x).toLinearEquiv.toLinearMap =
        LinearMap.prodMap ((chart D a).coordChangeL ℝ (chart D b) x).toLinearEquiv.toLinearMap
          (LinearMap.id : T.F →ₗ[ℝ] T.F) := by
      have h := Trivialization.coordChangeL_prod ℝ (chart D a) (chart D b) (chart T a)
        (chart T b) (b := x) ⟨ha,hb⟩
      have ht : (chart T a).coordChangeL ℝ (chart T b) x = ContinuousLinearEquiv.refl ℝ T.F :=
        Trivial.trivialization.coordChangeL X T.F x
      rw [ht] at h
      exact LinearMap.ext fun v => DFunLike.congr_fun h v
    erw [eq, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact o.compatible a b x ha.1 hb.1

theorem addPositive (D : VBundle ℝ X) (o : FrameOrientation D) (k : ℕ)
    (x : X) (e : D.F ≃ₗ[ℝ] D.E x) :
    Positive (addOrientation D o k) x (e.prodCongr (LinearEquiv.refl ℝ _)) ↔
      Positive o x e := by
  let T := VBundle.trivial ℝ X k
  have eq : ((e.prodCongr (LinearEquiv.refl ℝ T.F)).trans
      (VectorBundle.continuousLinearEquivAt ℝ (D.sum T).F (D.sum T).E x).toLinearEquiv).toLinearMap =
      LinearMap.prodMap (e.trans
        (VectorBundle.continuousLinearEquivAt ℝ D.F D.E x).toLinearEquiv).toLinearMap
        (LinearMap.id : T.F →ₗ[ℝ] T.F) := by rfl
  unfold Positive
  erw [eq, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  rfl

def paddedOrientation (D : VBundle ℝ X) (o : FrameOrientation D) (d k : ℕ) :=
  addOrientation _ (addOrientation D o d) k

theorem paddedPositive (R : Representative n A) (D : Red R) (a : Ordered R D) (d : ℕ) :
    Padded R D a d (paddedOrientation D.model a.ori d n) := by
  intro y f
  exact (addPositive _ (addOrientation D.model a.ori d) n y
    (f.prodCongr (LinearEquiv.refl ℝ _))).trans (addPositive D.model a.ori d y f)
def composeIso {A B C : VBundle ℝ X} (a : A.Iso B) (b : B.Iso C) : A.Iso C where
  equiv x := (a.equiv x).trans (b.equiv x)
  continuous := b.continuous.comp a.continuous
  continuous_inv := a.continuous_inv.comp b.continuous_inv

def padIso {A B : VBundle ℝ X} (a : A.Iso B) (k : ℕ) :
    (A.sum (VBundle.trivial ℝ X k)).Iso (B.sum (VBundle.trivial ℝ X k)) where
  equiv x := (a.equiv x).prodCongr (LinearEquiv.refl ℝ _)
  continuous := by
    let D := VBundle.trivial ℝ X k
    have h := (FiberBundle.Prod.isInducing_diag A.F A.E D.F D.E).continuous
    exact (FiberBundle.Prod.isInducing_diag B.F B.E D.F D.E).continuous_iff.mpr
      ((a.continuous.comp h.fst).prodMk h.snd)
  continuous_inv := by
    let D := VBundle.trivial ℝ X k
    have h := (FiberBundle.Prod.isInducing_diag B.F B.E D.F D.E).continuous
    exact (FiberBundle.Prod.isInducing_diag A.F A.E D.F D.E).continuous_iff.mpr
      ((a.continuous_inv.comp h.fst).prodMk h.snd)

def padPull (A : VBundle ℝ Y) (f : C(X,Y)) (k : ℕ) :
    ((A.pullback f).sum (VBundle.trivial ℝ X k)).Iso
      ((A.sum (VBundle.trivial ℝ Y k)).pullback f) where
  equiv _ := LinearEquiv.refl ℝ _
  continuous := by
    let N := A.pullback f
    let D := VBundle.trivial ℝ X k
    let E := VBundle.trivial ℝ Y k
    let B := A.sum E
    have h := (FiberBundle.Prod.isInducing_diag N.F N.E D.F D.E).continuous
    have c := FiberBundle.continuous_proj (N.sum D).F (N.sum D).E
    apply (inducing_pullbackTotalSpaceEmbedding B.F B.E f).continuous_iff.mpr
    refine c.prodMk ?_
    apply (FiberBundle.Prod.isInducing_diag A.F A.E E.F E.E).continuous_iff.mpr
    exact ((Pullback.continuous_lift A.F A.E f).comp h.fst).prodMk
      ((Trivial.homeomorphProd Y E.F).symm.continuous.comp
        ((f.continuous.comp c).prodMk ((Trivial.homeomorphProd X D.F).continuous.comp h.snd).snd))
  continuous_inv := by
    let N := A.pullback f
    let D := VBundle.trivial ℝ X k
    let E := VBundle.trivial ℝ Y k
    let B := A.sum E
    have h := (FiberBundle.Prod.isInducing_diag A.F A.E E.F E.E).continuous.comp
      (Pullback.continuous_lift B.F B.E f)
    have c := FiberBundle.continuous_proj (B.pullback f).F (B.pullback f).E
    apply (FiberBundle.Prod.isInducing_diag N.F N.E D.F D.E).continuous_iff.mpr
    exact ((inducing_pullbackTotalSpaceEmbedding A.F A.E f).continuous_iff.mpr
      (c.prodMk h.fst)).prodMk ((Trivial.homeomorphProd X D.F).symm.continuous.comp
        (c.prodMk ((Trivial.homeomorphProd Y E.F).continuous.comp h.snd).snd))

section Perm
variable {r s k d e : ℕ}

def three (hd : d = k+s) : Fin r ⊕ Fin k ⊕ Fin s ≃ Fin (r+d) :=
  (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.trans (finCongr hd.symm))).trans finSumFinEquiv

def reverseBlocks (r k s : ℕ) : Fin r ⊕ Fin k ⊕ Fin s ≃ Fin s ⊕ Fin k ⊕ Fin r where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  left_inv := by rintro (i|i|i) <;> rfl
  right_inv := by rintro (i|i|i) <;> rfl

def exchangePerm (hd : d = k+s) (he : e = k+r) (h : r+d = s+e) : Equiv.Perm (Fin (r+d)) :=
  (three hd).symm.trans ((reverseBlocks r k s).trans ((three he).trans (finCongr h.symm)))

theorem exchangeParity (hd : d = k+s) (he : e = k+r) (h : r+d = s+e)
    (hr : Even r) (hs : Even s) : (exchangePerm hd he h).sign = 1 := by
  let perm := exchangePerm hd he h
  let f := fun i j => if i < j then (if perm i < perm j then (1 : ℤˣ) else -1) else 1
  have eq : perm.sign = ∏ j, ∏ i, f i j := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    apply Finset.prod_congr rfl
    intro j _
    simp [f,← Finset.prod_filter]
    congr 1
    ext
    simp
  have applyperm (i : Fin r ⊕ Fin k ⊕ Fin s) :
      perm (three hd i) = Fin.cast h.symm (three he (reverseBlocks r k s i)) := by
    simp [perm,exchangePerm]
  have split (g : Fin (r+d) → ℤˣ) : (∏ i, g i) =
      (∏ i : Fin r, g (three hd (.inl i))) *
      ((∏ i : Fin k, g (three hd (.inr (.inl i)))) *
       (∏ i : Fin s, g (three hd (.inr (.inr i))))) := by
    rw [← Equiv.prod_comp (three hd) g,Fintype.prod_sum_type,Fintype.prod_sum_type]
  rw [eq,split]
  have vals (i j : Fin r ⊕ Fin k ⊕ Fin s) :
      f (three hd i) (three hd j) =
        (match i,j with
         | .inl _, .inr _ => -1
         | .inr (.inl _), .inr (.inr _) => -1
         | _, _ => 1 : ℤˣ) := by
    unfold f
    rw [applyperm,applyperm]
    rcases i with i|i|i <;> rcases j with j|j|j <;>
      simp [three,reverseBlocks,Fin.lt_def,-Fin.val_fin_lt] <;> (try split_ifs) <;> first | rfl | omega
  simp_rw [show ∀ j, (∏ i, f i j) = _ from fun j => split (fun i => f i j), vals]
  simp [hr.neg_one_pow,← pow_mul,(hs.mul_left k).neg_one_pow]
end Perm

lemma changePositive {D : VBundle ℝ X} (o : FrameOrientation D) (x : X)
    (e : D.F ≃ₗ[ℝ] D.E x) (g : D.F ≃ₗ[ℝ] D.F) :
    Positive o x (g.trans e) ↔ (Positive o x e ↔ 0 < g.toLinearMap.det) := by
  let F := e.trans (VectorBundle.continuousLinearEquivAt ℝ D.F D.E x).toLinearEquiv
  let b := o.sign x ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  change (b = true ↔ 0 < (F.toLinearMap.comp g.toLinearMap).det) ↔
    ((b = true ↔ 0 < F.toLinearMap.det) ↔ 0 < g.toLinearMap.det)
  rw [LinearMap.det_comp,mul_pos_iff]
  rcases lt_or_gt_of_ne (det_nonzero F) with h|h <;>
    rcases lt_or_gt_of_ne (det_nonzero g) with k|k <;>
    simp [h,k,not_lt.mpr h.le,not_lt.mpr k.le]

lemma oneFrame {D : VBundle ℝ X} {E : VBundle ℝ Y} (o : FrameOrientation D)
    (p : FrameOrientation E) (x : X) (y : Y) (m : E.F ≃ₗ[ℝ] D.F)
    (l : D.E x ≃ₗ[ℝ] E.E y) (e : D.F ≃ₗ[ℝ] D.E x)
    (h : Positive o x e ↔ Positive p y ((m.trans e).trans l))
    (f : D.F ≃ₗ[ℝ] D.E x) :
    Positive o x f ↔ Positive p y ((m.trans f).trans l) := by
  let g := f.trans e.symm
  have a := changePositive o x e g
  have b := changePositive p y ((m.trans e).trans l) ((m.trans g).trans m.symm)
  have eq : ((m.trans g).trans m.symm).toLinearMap.det = g.toLinearMap.det :=
    LinearMap.det_conj g.toLinearMap m.symm
  rw [eq,← h,← a] at b
  have h1 : g.trans e = f := by ext v; simp [g]
  have h2 : ((m.trans g).trans m.symm).trans ((m.trans e).trans l) =
      (m.trans f).trans l := by ext v; simp [g]
  rw [h1,h2] at b
  exact b.symm

lemma permDet {U : Type} [AddCommGroup U] [Module ℝ U]
    (b : Module.Basis (Fin n) ℝ U) (q : Equiv.Perm (Fin n)) (hq : q.sign = 1) :
    (b.equiv b q).toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix b]
  have eq : LinearMap.toMatrix b b (b.equiv b q).toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id q := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.one_apply, Finsupp.single_apply,eq_comm]
  rw [eq, Matrix.det_permute',hq]
  simp

lemma prodLeft {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d : ℕ} (b : Module.Basis (Fin r) ℝ U) (c : Module.Basis (Fin d) ℝ T) (i : Fin r) :
    orderedProd b c (Fin.castAdd d i) = (b i,0) := by
  change orderedProd b c (finSumFinEquiv (.inl i)) = _
  simp [orderedProd,Module.Basis.prod_apply]

lemma prodRight {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d : ℕ} (b : Module.Basis (Fin r) ℝ U) (c : Module.Basis (Fin d) ℝ T) (i : Fin d) :
    orderedProd b c (Fin.natAdd r i) = (0,c i) := by
  change orderedProd b c (finSumFinEquiv (.inr i)) = _
  simp [orderedProd,Module.Basis.prod_apply]

lemma appendCongr {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d k : ℕ} (b : Module.Basis (Fin r) ℝ U) (c : Module.Basis (Fin d) ℝ T)
    (h : r = d) :
    (orderedProd b (Pi.basisFun ℝ (Fin k))).equiv
        (orderedProd c (Pi.basisFun ℝ (Fin k))) (finCongr (congrArg (· + k) h)) =
      (b.equiv c (finCongr h)).prodCongr (LinearEquiv.refl ℝ _) := by
  subst d
  apply LinearEquiv.toLinearMap_injective
  apply (orderedProd b (Pi.basisFun ℝ (Fin k))).ext
  intro i
  simp only [LinearEquiv.coe_coe,Module.Basis.equiv_apply,finCongr_apply,Fin.cast_refl]
  cases i using Fin.addCases <;> simp [prodLeft,prodRight]

lemma compareThree {D : VBundle ℝ X} {E : VBundle ℝ Y}
    (o : FrameOrientation D) (p : FrameOrientation E) (x : X) (y : Y)
    {r s k d e : ℕ} (hd : d = k+s) (he : e = k+r) (h : r+d = s+e)
    (hr : Even r) (hs : Even s)
    (b : Module.Basis (Fin (r+d)) ℝ D.F) (c : Module.Basis (Fin (s+e)) ℝ E.F)
    (l : D.E x ≃ₗ[ℝ] E.E y)
    (F : D.F ≃ₗ[ℝ] D.E x) (G : E.F ≃ₗ[ℝ] E.E y)
    (sg : Positive o x F ↔ Positive p y G)
    (hl : ∀ i, l (F (b (three hd i))) = G (c (three he (reverseBlocks r k s i))))
    (f : D.F ≃ₗ[ℝ] D.E x) :
    Positive o x f ↔ Positive p y (((c.equiv b (finCongr h.symm)).trans f).trans l) := by
  let q := exchangePerm hd he h
  let m := c.equiv b (finCongr h.symm)
  let u := b.equiv b q
  have eq : F.trans l = (u.trans m.symm).trans G := by
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro j
    obtain ⟨i,rfl⟩ := (three hd).surjective j
    simpa [u,m,q,exchangePerm,Module.Basis.equiv_symm] using hl i
  refine oneFrame o p x y m l F ?_ f
  have eq' : (m.trans F).trans l = ((m.trans u).trans m.symm).trans G := by
    ext v
    exact DFunLike.congr_fun eq (m v)
  rw [eq',changePositive,show ((m.trans u).trans m.symm).toLinearMap.det = u.toLinearMap.det
    from LinearMap.det_conj u.toLinearMap m.symm,permDet b q (exchangeParity hd he h hr hs)]
  simpa using sg

lemma signWithAmbient (D : VBundle ℝ X) (o : FrameOrientation D) (d : ℕ)
    (x : X) (f : D.F ≃ₗ[ℝ] D.E x) (g : V d ≃ₗ[ℝ] V d) :
    Positive (addOrientation D o d) x (f.prodCongr g) ↔
      (Positive o x f ↔ 0 < g.toLinearMap.det) := by
  have a := changePositive (addOrientation D o d) x
    (f.prodCongr (LinearEquiv.refl ℝ (V d))) ((LinearEquiv.refl ℝ D.F).prodCongr g)
  have h : ((LinearEquiv.refl ℝ D.F).prodCongr g).toLinearMap.det = g.toLinearMap.det := by
    change (LinearMap.prodMap (LinearMap.id : D.F →ₗ[ℝ] D.F) g.toLinearMap).det = _
    rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  erw [h,addPositive] at a
  exact a

def nc (R : Representative n A) (x : R.M) :=
  ((blockFrame A R.b.extra (R.f x)).map (R.b.iso x).symm).reindex finSumFinEquiv

lemma ambientFrame (R : Representative n A) (x : R.M) (b : Frame R.M x) :
    ∃ g : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient,
      (∀ i, g (Pi.basisFun ℝ _ i) =
        Fin.append (fun k => derivative R.M R.b.emb x (b k))
          (fun k => (nc R x k).val) (Fin.cast (R.b.size x) i)) ∧
      R.o.sign x b * chartSign A (R.f x) = polarity g.toLinearMap.det := by
  let _ := R.compact
  obtain ⟨l,hl⟩ := ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2 x
  let g := ((Pi.basisFun ℝ (Fin R.b.ambient)).equiv (orderedProd b (nc R x))
    (finCongr (R.b.size x))).trans l
  have hg (i) : g (Pi.basisFun ℝ _ i) =
        Fin.append (fun k => derivative R.M R.b.emb x (b k))
          (fun k => (nc R x k).val) (Fin.cast (R.b.size x) i) := by
    simp only [g,LinearEquiv.trans_apply,Module.Basis.equiv_apply,finCongr_apply]
    generalize Fin.cast (R.b.size x) i = j
    cases j using Fin.addCases
    · erw [prodLeft,Fin.append_left]; simp [hl]
    · erw [prodRight,Fin.append_right]; simp [hl]
  refine ⟨g,hg,?_⟩
  rw [← LinearMap.det_toMatrix']
  have eq : LinearMap.toMatrix' g.toLinearMap =
      (fun i j => Fin.append (fun k => derivative R.M R.b.emb x (b k))
        (fun k => (nc R x k).val) (Fin.cast (R.b.size x) j) i :
        Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ) := by
    ext i j
    simpa [LinearMap.toMatrix'_apply] using congrFun (hg j) i
  rw [eq]
  exact R.b.tangentFirst x b

def normalFrame (R : Representative n A) (D : Red R) (a : Ordered R D) (p : cylinder P) :=
  a.basis.equiv ((refFrame R D p).reindex (finCongr (a.size p))) (Equiv.refl _)

lemma normalCol (R : Representative n A) (D : Red R) (a : Ordered R D) (x : R.M)
    (i : Fin a.r) :
    normalFrame R D a (R.f x) (a.basis i) =
      D.equiv (R.f x) (R.b.iso x (nc R x (Fin.cast (a.size (R.f x)).symm i))) := by
  simp [normalFrame,refFrame,nc]
  exact congrArg (D.equiv _) ((R.b.iso x).apply_symm_apply _).symm

lemma signArithmetic (x y u : ℝ) (hx : |x| = 1) (hy : |y| = 1)
    (h : x * y = polarity u) :
    (y = 1 ↔ 0 < u) ↔ x = 1 := by
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hx with rfl|rfl <;>
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hy with rfl|rfl <;>
    by_cases hu : 0 < u <;> norm_num [polarity,hu] at *
def tangentEquiv {A W : Manifold} {i : C(A,W)} (hi : Embedding A W i)
    (hd : W.dim = A.dim) (x : A) : Tangent A x ≃ₗ[ℝ] Tangent W (i x) :=
  LinearEquiv.ofBijective (mfderiv A.model W.model i x).toLinearMap
    ⟨hi.1.2 x,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      change Module.finrank ℝ (V A.dim) = Module.finrank ℝ (V W.dim)
      rw [hd])).mp (hi.1.2 x)⟩

lemma tangentFrame (R : Representative n A) {i : C(R.M,W)} (hi : Embedding R.M W i)
    {hw : W.dim = n} {o : GEO12.Orientation W} (ho : Agrees R i o hw)
    (x : R.M) (w : W) (h : i x = w) (c : Frame W w) :
    ∃ b : Frame R.M x, R.o.sign x b = o.sign w c ∧
      ∀ k : Fin n, tangentMap R.M.model W.model i ⟨x,b (Fin.cast R.dim.symm k)⟩ =
        ⟨w,c (Fin.cast hw.symm k)⟩ := by
  subst w
  let e := tangentEquiv hi (hw.trans R.dim.symm) x
  let b := (c.map e.symm).reindex (finCongr (hw.trans R.dim.symm))
  have hb (k) : e (b k) = c (Fin.cast (R.dim.trans hw.symm) k) := by simp [b]
  refine ⟨b,ho x b c hb,?_⟩
  intro k
  change (⟨i x,e (b _)⟩ : TangentBundle W.model W) = _
  rw [hb]
  rfl

lemma orderedSize (R : Representative n A) (D : Red R) (a : Ordered R D) (x : R.M) :
    R.b.ambient = n + a.r := by
  rw [R.b.size x,R.dim,a.size]

lemma orderedEven (R : Representative n A) (D : Red R) (a : Ordered R D) (p : cylinder P) :
    Even a.r := by
  rw [← a.size p,A.bundle.dimension]
  exact R.evenRank p

lemma chartUnit (p : cylinder P) : |chartSign A p| = 1 := by
  unfold chartSign
  dsimp only
  split <;> simp

lemma ambientCols (R : Representative n A) (D : Red R) (a : Ordered R D)
    (x : R.M) (b : Frame R.M x) (hd : R.b.ambient = n + a.r) :
    ∃ g : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient,
      (∀ k : Fin n, g (Pi.basisFun ℝ _ (Fin.cast hd.symm (Fin.castAdd a.r k))) =
        derivative R.M R.b.emb x (b (Fin.cast R.dim.symm k))) ∧
      (∀ k : Fin a.r, g (Pi.basisFun ℝ _ (Fin.cast hd.symm (Fin.natAdd n k))) =
        (nc R x (Fin.cast (a.size (R.f x)).symm k)).val) ∧
      ((Positive a.ori (R.f x).1 (normalFrame R D a (R.f x)) ↔ 0 < g.toLinearMap.det) ↔
        R.o.sign x b = 1) := by
  obtain ⟨g,hg,sg⟩ := ambientFrame R x b
  refine ⟨g,?_,?_,?_⟩
  · intro k
    erw [hg,show Fin.cast (R.b.size x) (Fin.cast hd.symm (Fin.castAdd a.r k)) =
      Fin.castAdd _ (Fin.cast R.dim.symm k) from rfl,Fin.append_left]
  · intro k
    erw [hg,show Fin.cast (R.b.size x) (Fin.cast hd.symm (Fin.natAdd n k)) =
      Fin.natAdd R.M.dim (Fin.cast (a.size (R.f x)).symm k) by
        ext; simp [R.dim],Fin.append_right]
  · unfold normalFrame
    rw [a.sign]
    exact signArithmetic _ _ _ (R.o.unit x b) (chartUnit _) sg

lemma leftCol {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d : ℕ} (b : Module.Basis (Fin r) ℝ U) (f : U ≃ₗ[ℝ] T)
    (g : V d ≃ₗ[ℝ] V d) (i : Fin r) :
    (f.prodCongr g) (orderedProd b (Pi.basisFun ℝ _) (Fin.castAdd d i)) = (f (b i),0) := by
  rw [prodLeft]; simp

lemma rightCol {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d : ℕ} (b : Module.Basis (Fin r) ℝ U) (f : U ≃ₗ[ℝ] T)
    (g : V d ≃ₗ[ℝ] V d) (i : Fin d) :
    (f.prodCongr g) (orderedProd b (Pi.basisFun ℝ _) (Fin.natAdd r i)) = (0,g (Pi.basisFun ℝ _ i)) := by
  rw [prodRight]; simp

lemma exchangeSign (R : Representative n A) (S : Representative n B)
    (D : Red R) (E : Red S) (a : Ordered R D) (b : Ordered S E)
    (x : R.M) (y : S.M) {i : C(R.M,W)} {j : C(S.M,W)}
    (hi : Embedding R.M W i) (hj : Embedding S.M W j)
    {hw : W.dim = n} {o : GEO12.Orientation W} (oi : Agrees R i o hw) (oj : Agrees S j o hw)
    (hxy : i x = j y) (h : b.r + R.b.ambient = a.r + S.b.ambient)
    (l : (D.model.E (R.f x).1 × V S.b.ambient) ≃ₗ[ℝ] (E.model.E (S.f y).1 × V R.b.ambient))
    (hl : ∀ (v₁ : Tangent R.M x) (v₂ : Tangent S.M y),
      tangentMap R.M.model W.model i ⟨x,v₁⟩ = tangentMap S.M.model W.model j ⟨y,v₂⟩ →
      ∀ (v : normal R.M R.b.emb x) (w : normal S.M S.b.emb y),
        l (D.equiv (R.f x) (R.b.iso x v), derivative S.M S.b.emb y v₂ + w.val) =
          (E.equiv (S.f y) (S.b.iso y w), derivative R.M R.b.emb x v₁ + v.val))
    (f : (D.model.F × V S.b.ambient) ≃ₗ[ℝ] (D.model.E (R.f x).1 × V S.b.ambient)) :
    Positive (addOrientation D.model a.ori S.b.ambient) (R.f x).1 f ↔
      Positive (addOrientation E.model b.ori R.b.ambient) (S.f y).1
        ((((orderedProd b.basis (Pi.basisFun ℝ (Fin R.b.ambient))).equiv
          (orderedProd a.basis (Pi.basisFun ℝ (Fin S.b.ambient))) (finCongr h)).trans f).trans l) := by
  let c : Frame W (j y) := Pi.basisFun ℝ _
  obtain ⟨u,su,hu⟩ := tangentFrame R hi oi x _ hxy c
  obtain ⟨v,sv,hv⟩ := tangentFrame S hj oj y _ rfl c
  have hd := orderedSize S E b y
  have he := orderedSize R D a x
  obtain ⟨g,tg,ng,sg⟩ := ambientCols R D a x u he
  obtain ⟨q,tq,nq,sq⟩ := ambientCols S E b y v hd
  let F := normalFrame R D a (R.f x)
  let G := normalFrame S E b (S.f y)
  refine compareThree (addOrientation D.model a.ori S.b.ambient) (addOrientation E.model b.ori R.b.ambient) (R.f x).1 (S.f y).1 hd he h.symm (orderedEven R D a (R.f x))
    (orderedEven S E b (S.f y)) (orderedProd a.basis (Pi.basisFun ℝ _)) (orderedProd b.basis (Pi.basisFun ℝ _)) l (F.prodCongr q) (G.prodCongr g) ?_ ?_ f
  · erw [signWithAmbient,signWithAmbient]
    have heq := sg.trans ((congrArg (· = 1) (su.trans sv.symm)).to_iff.trans sq.symm)
    change (Positive a.ori _ F ↔ _) ↔ (Positive b.ori _ G ↔ _) at heq
    tauto
  · have hz : tangentMap R.M.model W.model i ⟨x,0⟩ =
        tangentMap S.M.model W.model j ⟨y,0⟩ := by
      simp [tangentMap,hxy]
    change ∀ k, l ((F.prodCongr q) (orderedProd a.basis (Pi.basisFun ℝ _) (three hd k))) =
      (G.prodCongr g) (orderedProd b.basis (Pi.basisFun ℝ _) (three he (reverseBlocks _ _ _ k)))
    rintro (k|k|k)
    · have H := hl 0 0 hz (nc R x (Fin.cast (a.size (R.f x)).symm k)) 0
      simp [three,reverseBlocks,F,G,-LinearEquiv.prodCongr_apply]
      rw [leftCol a.basis _ q,rightCol b.basis _ g,normalCol,ng]
      simp at H; exact H
    · have H := hl _ _ ((hu k).trans (hv k).symm) 0 0
      simp [three,reverseBlocks,F,G,-LinearEquiv.prodCongr_apply]
      rw [rightCol a.basis _ q,rightCol b.basis _ g,tq,tg]
      simp at H; exact H
    · have H := hl 0 0 hz 0 (nc S y (Fin.cast (b.size (S.f y)).symm k))
      simp [three,reverseBlocks,F,G,-LinearEquiv.prodCongr_apply]
      rw [rightCol a.basis _ q,leftCol b.basis _ g,normalCol,nq]
      simp at H; exact H

lemma addComparison {D : VBundle ℝ X} {E : VBundle ℝ Y} (o : FrameOrientation D)
    (p : FrameOrientation E) (x : X) (y : Y) (m : E.F ≃ₗ[ℝ] D.F)
    (l : D.E x ≃ₗ[ℝ] E.E y)
    (h : ∀ f, Positive o x f ↔ Positive p y ((m.trans f).trans l)) (k : ℕ)
    (f : (D.F × V k) ≃ₗ[ℝ] (D.E x × V k)) :
    Positive (addOrientation D o k) x f ↔ Positive (addOrientation E p k) y
      (((m.prodCongr (LinearEquiv.refl ℝ (V k))).trans f).trans
        (l.prodCongr (LinearEquiv.refl ℝ (V k)))) := by
  let e := (VectorBundle.continuousLinearEquivAt ℝ D.F D.E x).symm.toLinearEquiv
  refine oneFrame (addOrientation D o k) (addOrientation E p k) x y
    (m.prodCongr (LinearEquiv.refl ℝ (V k))) (l.prodCongr (LinearEquiv.refl ℝ (V k)))
    (e.prodCongr (LinearEquiv.refl ℝ (V k))) ?_ f
  exact (addPositive D o k x e).trans ((h e).trans
    (addPositive E p k y ((m.trans e).trans l)).symm)

lemma evenAmbient [ConnectedSpace P] (R : Representative n A) : Even (R.b.ambient + n) := by
  let p : NormalMapSpec.cylinder P := (Classical.arbitrary P,0)
  obtain ⟨k,hk⟩ := R.evenRank p
  exact ⟨k+n,by have := R.size p; omega⟩

lemma modelSize [ConnectedSpace P] (R : Representative n A) (D : Red R) (a : Ordered R D) :
    R.b.ambient = n + a.r := by
  let p : NormalMapSpec.cylinder P := (Classical.arbitrary P,0)
  rw [R.size p,← a.size p,A.bundle.dimension]

lemma assembleTransport (make : ∀ {P : Manifold} [ConnectedSpace P] {n : ℕ}
    {A : Oriented (NormalMapSpec.cylinder P)} (R : Representative n A) (D : Red R),
    Nonempty (Ordered R D)) : transportType := by
  intro sc ot P W _ _ _ n A B R S X _ _ _ x y i j hi hj hw he eq o oi oj h
  obtain ⟨D,E,L,hL⟩ := sc R S x y i j hi hj hw he
  obtain ⟨a⟩ := make R D
  obtain ⟨b⟩ := make S E
  obtain ⟨e',he'⟩ := eq
  let e : X ≃ₕ P := ⟨baseMap R x,e'.invFun,by rw [he']; exact e'.left_inv,
    by rw [he']; exact e'.right_inv⟩
  let A' := paddedModel D.model S.b.ambient n
  let B' := paddedModel E.model R.b.ambient n
  let C := paddedModel (D.model.pullback (baseMap R x)) S.b.ambient n
  let left := paddedOrientation D.model a.ori S.b.ambient n
  let right := paddedOrientation E.model b.ori R.b.ambient n
  let l := composeIso (padIso (padPull D.model (baseMap R x) S.b.ambient) n)
    (padPull (D.model.sum (VBundle.trivial ℝ P S.b.ambient)) (baseMap R x) n)
  let r := composeIso (padIso (composeIso L (padPull E.model (baseMap S y) R.b.ambient)) n)
    (padPull (E.model.sum (VBundle.trivial ℝ P R.b.ambient)) (baseMap S y) n)
  have sz : b.r + R.b.ambient = a.r + S.b.ambient := by
    have := modelSize R D a
    have := modelSize S E b
    omega
  let m := (padBasis S E b R.b.ambient).equiv (padBasis R D a S.b.ambient)
    (finCongr (congrArg (· + n) sz))
  have compat : ∀ z (f : A'.F ≃ₗ[ℝ] C.E z), Positive left (baseMap R x z) (f.trans (l.equiv z)) ↔
      Positive right (baseMap S y z) ((m.trans f).trans (r.equiv z)) := by
    intro z f
    unfold m padBasis
    rw [appendCongr]
    exact addComparison (addOrientation D.model a.ori S.b.ambient)
      (addOrientation E.model b.ori R.b.ambient) (baseMap R x z) (baseMap S y z)
      ((orderedProd b.basis (Pi.basisFun ℝ _)).equiv
        (orderedProd a.basis (Pi.basisFun ℝ _)) (finCongr sz)) (L.equiv z)
      (exchangeSign R S D E a b (x z) (y z) hi hj oi oj (DFunLike.congr_fun he z) sz
        (L.equiv z) (hL z)) n f
  obtain ⟨d,u,h₀,h₁,sd,su⟩ := ot e h C A' B' l r left right m compat
  refine ⟨⟨evenAmbient R,evenAmbient S,D,E,a,b,left,right,paddedPositive R D a _,
    paddedPositive S E b _,congrArg (· + n) sz,d,u,h₀,?_,sd,su,
    pullOrientation B' right ContinuousMap.fst,pullPositive B' right ContinuousMap.fst⟩⟩
  intro z t s hts v w c
  refine (h₁ z ((D.equiv (R.f (x z)) (R.b.iso (x z) v),
    derivative S.M S.b.emb (y z) s + w.val),c)).trans ?_
  exact congrArg (fun t => (⟨baseMap S y z,(t,c)⟩ : B'.Total)) (hL z t s hts v w)

open Filter Topology
open scoped Classical

lemma signContinuous {D : VBundle ℝ Y} (o : FrameOrientation D) (x : C(X,Y))
    (e : ∀ z, D.F ≃ₗ[ℝ] D.E (x z))
    (ce : ∀ v, Continuous (fun z => (⟨x z,e z v⟩ : D.Total))) :
    Continuous fun z => decide (Positive o (x z) (e z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := x z
  let U := x ⁻¹' (chart D a).baseSet
  have hz : z ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ (((chart D a).open_baseSet.preimage x.continuous).mem_nhds hz)
  rw [continuousOn_iff_continuous_domRestrict]
  let m := fun w : U => inChart a (x w.val) w.property (e w.val)
  have cf : Continuous (fun w : U => (m w).toLinearMap.toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro v
    exact ((chart D a).continuousOn.comp_continuous ((ce v).comp continuous_subtype_val)
      (fun w : U => (chart D a).mem_source.mpr w.property)).snd
  let d := fun w => (m w).toLinearMap.det
  have cd : Continuous d := ContinuousLinearMap.continuous_det.comp cf
  let b := fun w : U => o.sign a ⟨x w.val,w.property⟩
  have cb : Continuous b :=
    (o.sign a).continuous.comp ((x.continuous.comp continuous_subtype_val).subtype_mk _)
  apply continuous_iff_continuousAt.mpr
  intro w
  have hb : ∀ᶠ u in 𝓝 w, b u = b w := cb.continuousAt.eventually
    ((isOpen_discrete {b w}).mem_nhds (Set.mem_singleton _))
  have hd : ∀ᶠ u in 𝓝 w, 0 < d u ↔ 0 < d w := by
    rcases lt_or_gt_of_ne (det_nonzero (m w)) with h|h
    · filter_upwards [cd.continuousAt.eventually (gt_mem_nhds (show d w < 0 from h))] with u hu
      exact iff_of_false (not_lt.mpr hu.le) (not_lt.mpr h.le)
    · filter_upwards [cd.continuousAt.eventually (lt_mem_nhds (show 0 < d w from h))] with u hu
      exact iff_of_true hu h
  apply (continuousAt_const (y := decide (Positive o (x w.val) (e w.val)))).congr_of_eventuallyEq
  filter_upwards [hb,hd] with u hu hd'
  change decide (Positive o (x u.val) (e u.val)) = _
  have eq : Positive o (x u.val) (e u.val) ↔ Positive o (x w.val) (e w.val) := by
    rw [positive_chart o a _ u.property,positive_chart o a _ w.property]
    change (b u = true ↔ 0 < d u) ↔ (b w = true ↔ 0 < d w)
    change 0 < d u ↔ 0 < d w at hd'
    rw [hu,hd']
  simp only [eq]

def localFrame (D : VBundle ℝ X) (a x : X) (h : x ∈ (chart D a).baseSet) :=
  ((chart D a).continuousLinearEquivAt ℝ x h).symm.toLinearEquiv

lemma localContinuous (D : VBundle ℝ X) (a : X) (v : D.F) :
    Continuous fun z : (chart D a).baseSet =>
      (⟨z.val,localFrame D a z.val z.property v⟩ : D.Total) := by
  refine (((chart D a).continuousOn_symm_prodMk_left (v := v)).comp_continuous
    continuous_subtype_val (fun z => z.property)).congr ?_
  intro z
  exact (Trivialization.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
    (chart D a) z.val z.property v)

lemma induceOrientation (D : VBundle ℝ X) (E : VBundle ℝ Y) (o : FrameOrientation E)
    (p : C(X,Y)) (m : E.F ≃ₗ[ℝ] D.F) (l : ∀ x, D.E x ≃ₗ[ℝ] E.E (p x))
    (cl : ∀ {Z : Type} [TopologicalSpace Z] (q : C(Z,X)) (v : ∀ z, D.E (q z)),
      Continuous (fun z => (⟨q z,v z⟩ : D.Total)) →
      Continuous (fun z => (⟨p (q z),l (q z) (v z)⟩ : E.Total))) :
    ∃ b : FrameOrientation D, ∀ x f,
      Positive b x f ↔ Positive o (p x) ((m.trans f).trans (l x)) := by
  let test := fun x (f : D.F ≃ₗ[ℝ] D.E x) => Positive o (p x) ((m.trans f).trans (l x))
  let s : ∀ a, C((chart D a).baseSet,Bool) := fun a =>
    ⟨fun z => decide (test z.val (localFrame D a z.val z.property)),by
      let q : C((chart D a).baseSet,X) := ⟨Subtype.val,continuous_subtype_val⟩
      exact signContinuous o (p.comp q)
        (fun z => (m.trans (localFrame D a z.val z.property)).trans (l z.val))
        (fun v => cl q (fun z => localFrame D a z.val z.property (m v)) (localContinuous D a _))⟩
  have comp : ∀ a b x (ha : x ∈ (chart D a).baseSet) (hb : x ∈ (chart D b).baseSet),
      s a ⟨x,ha⟩ = s b ⟨x,hb⟩ ↔
        0 < LinearMap.det ((chart D a).coordChangeL ℝ (chart D b) x).toLinearEquiv.toLinearMap := by
    intro a b x ha hb
    let u := localFrame D a x ha
    let v := localFrame D b x hb
    let g := ((chart D a).coordChangeL ℝ (chart D b) x).toLinearEquiv
    have eg : g = u.trans v.symm := Trivialization.coe_coordChangeL' _ _ ⟨ha,hb⟩
    have H := changePositive o (p x) ((m.trans v).trans (l x)) ((m.trans g).trans m.symm)
    have eq : ((m.trans g).trans m.symm).trans ((m.trans v).trans (l x)) =
        (m.trans u).trans (l x) := by ext z; simp [eg]
    rw [eq,show ((m.trans g).trans m.symm).toLinearMap.det = g.toLinearMap.det
      from LinearMap.det_conj g.toLinearMap m.symm] at H
    change decide (test x u) = decide (test x v) ↔ 0 < g.toLinearMap.det
    change test x u ↔ (test x v ↔ 0 < g.toLinearMap.det) at H
    by_cases ht : test x v <;> simp [H,ht]
  let b : FrameOrientation D := ⟨s,comp⟩
  refine ⟨b,fun x => oneFrame b o x (p x) m (l x)
    (localFrame D x x (FiberBundle.mem_baseSet_trivializationAt _ _ _)) ?_⟩
  let u := (VectorBundle.continuousLinearEquivAt ℝ D.F D.E x).toLinearEquiv
  change (decide (test x u.symm) = true ↔ 0 < (u.symm.trans u).toLinearMap.det) ↔ test x u.symm
  simp

section Assembly
open PlaneBundle.Assembly
variable {J : Type} [TopologicalSpace J] [DiscreteTopology J]
    (f : C(X,J)) (D : ∀ i, VBundle ℝ (Level f i)) (i : J)

def levelBase (x : Level f i) : Base f D (D i).rank :=
  ⟨x.val,congrArg (fun j => (D j).rank) x.property⟩

def unpack (x : Level f i) : (assemble f D).Fiber x.val ≃ₗ[ℝ] (D i).E x := by
  obtain ⟨x,h⟩ := x
  subst i
  exact (Assembly.fiberEquiv f D x).toLinearEquiv.symm

lemma unpackVal (x : Level f i) (v : (assemble f D).Fiber x.val) :
    coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E x
      (unpack f D i x v)) = atLevel (assemble f D) _ (levelBase f D i x) v := by
  obtain ⟨x,h⟩ := x
  subst i
  exact (Assembly.fiberEquiv f D x).apply_symm_apply _

lemma unpackChart (a x : Level f i) (h : x ∈ (chart (D i) a).baseSet)
    (v : (assemble f D).Fiber x.val) :
    coordinates (D i) _ rfl ((chart (D i) a) ⟨x,unpack f D i x v⟩).2 =
      ((chart ((assemble f D).part (D i).rank) (levelBase f D i a))
        ⟨levelBase f D i x,atLevel (assemble f D) _ (levelBase f D i x) v⟩).2 := by
  let n := (D i).rank
  let u (z : Level f i) : {_z : Level f i // (D i).rank = n} := ⟨z,rfl⟩
  have eq (z : Level f i) : (core f D n).indexAt (levelBase f D i z) = ⟨i,u z⟩ := by
    obtain ⟨z,hz⟩ := z
    subst i
    rfl
  let q := coordinates (D i) _ rfl
  let t := VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E x
  let w := unpack f D i x v
  change _ = (core f D n).coordChange ((core f D n).indexAt (levelBase f D i x))
    ((core f D n).indexAt (levelBase f D i a)) (levelBase f D i x)
    (atLevel (assemble f D) _ (levelBase f D i x) v)
  rw [eq,eq,← unpackVal]
  rw [show (core f D n).coordChange ⟨i,u x⟩ ⟨i,u a⟩ (levelBase f D i x) = _ from
    Assembly.same f D n (u x) (u a) (levelBase f D i x) x.property]
  change q _ = q ((chart (D i) x).coordChangeL ℝ (chart (D i) a) x (q.symm (q (t w))))
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  change _ = q (((chart (D i) a).continuousLinearEquivAt ℝ x h) (t.symm (t w)))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma unpackContinuous {Z : Type} [TopologicalSpace Z] (p : C(Z,Level f i))
    (v : ∀ z, (assemble f D).Fiber (p z).val)
    (hv : Continuous fun z => (assemble f D).point (p z).val (v z)) :
    Continuous fun z => (⟨p z,unpack f D i (p z) (v z)⟩ : (D i).Total) := by
  let y := fun z => levelBase f D i (p z)
  have hy := (level_cont (assemble f D) (D i).rank y v).mp hv
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨p.continuous.continuousAt,?_⟩
  have hc := (FiberBundle.continuousAt_totalSpace _ _).mp (hy.continuousAt (x := z))
  let q := coordinates (D i) _ rfl
  apply (q.symm.continuous.continuousAt.comp hc.2).congr_of_eventuallyEq
  filter_upwards [p.continuous.continuousAt (x := z) |>.eventually
    ((chart (D i) (p z)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with w hw
  exact (q.symm_apply_apply _).symm.trans (congrArg q.symm (unpackChart f D i _ _ hw (v w)))
end Assembly

section Block
variable (A : Oriented X) (k j : ℕ)

abbrev blockModel :=
  (A.bundle.part j).sum (VBundle.trivial ℝ (Level A.bundle.rank j) k)

abbrev jointRank := A.bundle.rank.prodMk (PlaneBundle.trivial ℝ X k).rank

abbrev jointBundle (i : ℕ × ℕ) :=
  (A.bundle.jointLeft (PlaneBundle.trivial ℝ X k) i).sum
    (A.bundle.jointRight (PlaneBundle.trivial ℝ X k) i)

def readBlock (x : Level A.bundle.rank j) :
    (stabilized A k).Fiber x.val ≃ₗ[ℝ] (blockModel A k j).E x :=
  unpack (jointRank A k) (jointBundle A k) (j,k) ⟨x.val,Prod.ext x.property rfl⟩

lemma readBlockContinuous (p : C(Y,Level A.bundle.rank j))
    (v : ∀ y, (stabilized A k).Fiber (p y).val)
    (h : Continuous fun y => (stabilized A k).point (p y).val (v y)) :
    Continuous fun y => (⟨p y,readBlock A k j (p y) (v y)⟩ : (blockModel A k j).Total) := by
  let q : C(Y,Level (jointRank A k) (j,k)) :=
    ⟨fun y => ⟨(p y).val,Prod.ext (p y).property rfl⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  have H := unpackContinuous (jointRank A k) (jointBundle A k) (j,k) q v h
  let T := PlaneBundle.trivial ℝ X k
  let L := A.bundle.jointLeft T (j,k)
  let U := A.bundle.jointRight T (j,k)
  let B := A.bundle.part j
  let C := VBundle.trivial ℝ (Level A.bundle.rank j) k
  let f : C(Level (jointRank A k) (j,k),Level A.bundle.rank j) :=
    ⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let g : C(Level (jointRank A k) (j,k),Level T.rank k) :=
    ⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have c := (FiberBundle.Prod.isInducing_diag L.F L.E U.F U.E).continuous.comp H
  have d := (Pullback.continuous_lift (T.part k).F (T.part k).E g).comp c.snd
  apply (FiberBundle.Prod.isInducing_diag B.F B.E C.F C.E).continuous_iff.mpr
  exact ((Pullback.continuous_lift B.F B.E f).comp c.fst).prodMk
    ((Trivial.homeomorphProd _ C.F).symm.continuous.comp
      (p.continuous.prodMk ((Trivial.homeomorphProd (Level T.rank k) C.F).continuous.comp d).snd))

def modelBasis := orderedProd (Module.finBasis ℝ (A.bundle.part j).F) (Pi.basisFun ℝ (Fin k))

lemma modelFrame (x : Level A.bundle.rank j)
    (h : (A.bundle.part (A.bundle.rank x.val)).rank + k = (A.bundle.part j).rank + k) :
    let b := ((blockFrame A k x.val).reindex finSumFinEquiv).reindex (finCongr h)
    (((modelBasis A k j).equiv b (Equiv.refl _)).trans (readBlock A k j x)) =
      (VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part j).F
        (A.bundle.part j).E x).symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (V k)) := by
  obtain ⟨x,hx⟩ := x
  subst j
  dsimp only
  apply LinearEquiv.toLinearMap_injective
  apply (modelBasis A k _).ext
  intro i
  simp only [LinearEquiv.coe_coe,LinearEquiv.trans_apply,Module.Basis.equiv_apply,
    Module.Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.cast_refl]
  let t := VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part (A.bundle.rank x)).F
    (A.bundle.part (A.bundle.rank x)).E ⟨x,rfl⟩
  let w := (frame A x).prod (Pi.basisFun ℝ (Fin k))
  change (Assembly.fiberEquiv (jointRank A k) (jointBundle A k) x).symm
    ((Assembly.fiberEquiv (jointRank A k) (jointBundle A k) x) (w (finSumFinEquiv.symm i))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  unfold modelBasis orderedProd
  rw [Module.Basis.reindex_apply]
  change w (finSumFinEquiv.symm i) = (t.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (V k)))
    (((Module.finBasis ℝ _).prod (Pi.basisFun ℝ (Fin k))) (finSumFinEquiv.symm i))
  cases finSumFinEquiv.symm i <;> simp [w,frame,t,Module.Basis.prod_apply]
  exact (map_zero t.symm).symm
end Block

lemma chartPositive {X : Type} [TopologicalSpace X] (A : Oriented X) (j : ℕ)
    (x : Level A.bundle.rank j) :
    Positive (A.orientation j) x
      (VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part j).F
        (A.bundle.part j).E x).symm.toLinearEquiv ↔ chartSign A x.val = 1 := by
  obtain ⟨x,hx⟩ := x
  subst j
  unfold Positive chartSign
  let t := VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part (A.bundle.rank x)).F
    (A.bundle.part (A.bundle.rank x)).E ⟨x,rfl⟩
  have eq : (t.symm.toLinearEquiv.trans t.toLinearEquiv) = LinearEquiv.refl ℝ _ :=
    LinearEquiv.symm_trans_self _
  rw [eq]
  dsimp only
  split <;> simp_all
  norm_num


lemma basisCancel {U T H G : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup G] [Module ℝ G]
    {ι κ τ : Type} (b : Module.Basis κ ℝ U) (c : Module.Basis κ ℝ T) (a : Module.Basis ι ℝ H)
    (e : H ≃ₗ[ℝ] G) (w : ι ≃ τ) (z : τ ≃ κ) :
    ((b.equiv c (Equiv.refl _)).trans (c.equiv (((a.map e).reindex w).reindex z) (Equiv.refl _))).trans
      e.symm = b.equiv ((a.reindex w).reindex z) (Equiv.refl _) := by
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  simp

set_option maxRecDepth 5000 in
lemma orientReduction [ConnectedSpace P] (R : Representative n A) (D : Red R) :
    Nonempty (Ordered R D) := by
  let k := R.b.extra
  let x₀ : NormalMapSpec.cylinder P := (Classical.arbitrary P,0)
  let j := A.bundle.rank x₀
  have constRank (x : NormalMapSpec.cylinder P) : A.bundle.rank x = j :=
    PreconnectedSpace.constant inferInstance A.bundle.rank.continuous
  let p : C(NormalMapSpec.cylinder P,Level A.bundle.rank j) :=
    ⟨fun x => ⟨x,constRank x⟩,continuous_id.subtype_mk _⟩
  let r := (A.bundle.part j).rank + k
  have sz (x : NormalMapSpec.cylinder P) :
      (A.bundle.part (A.bundle.rank x)).rank + R.b.extra = r :=
    congrArg (fun i => (A.bundle.part i).rank + k) (constRank x)
  let b : Module.Basis (Fin r) ℝ D.model.F :=
    ((refFrame R D x₀).reindex (finCongr (sz x₀))).map
      (VectorBundle.continuousLinearEquivAt ℝ D.model.F D.model.E x₀.1).toLinearEquiv
  let f : C(P × I,P) := ContinuousMap.fst
  let U := D.model.pullback f
  let V := blockModel A k j
  let m : V.F ≃ₗ[ℝ] U.F := (modelBasis A k j).equiv b (Equiv.refl _)
  let l : ∀ x : P × I, U.E x ≃ₗ[ℝ] V.E (p x) :=
    fun x => (D.equiv x).symm.trans (readBlock A k j (p x))
  have cl : ∀ {Z : Type} [TopologicalSpace Z] (q : C(Z,P × I)) (v : ∀ z, U.E (q z)),
      Continuous (fun z => (⟨q z,v z⟩ : U.Total)) →
      Continuous (fun z => (⟨p (q z),l (q z) (v z)⟩ : V.Total)) := by
    intro Z _ q v hv
    apply readBlockContinuous A k j (p.comp q) (fun z => (D.equiv (q z)).symm (v z))
    apply (D.families q _).mpr
    exact ((Pullback.continuous_lift D.model.F D.model.E f).comp hv).congr
      (fun z => congrArg (fun w => (⟨(q z).1,w⟩ : D.model.Total))
        ((D.equiv (q z)).apply_symm_apply (v z)).symm)
  obtain ⟨o,ho⟩ := induceOrientation U V (addOrientation _ (A.orientation j) k) p m l cl
  let s : C(P,P × I) := start P.carrier
  let ori : FrameOrientation D.model :=
    { sign := fun y => ⟨fun z => o.sign (s y) ⟨s z.val,z.property⟩,
        (o.sign (s y)).continuous.comp ((s.continuous.comp continuous_subtype_val).subtype_mk _)⟩
      compatible := by
        intro a b x ha hb
        have h := o.compatible (s a) (s b) (s x) ha hb
        have e : ((chart U (s a)).coordChangeL ℝ (chart U (s b)) (s x)).toLinearEquiv.toLinearMap =
            ((chart D.model a).coordChangeL ℝ (chart D.model b) x).toLinearEquiv.toLinearMap := by
          ext v
          change (chart U (s a)).coordChangeL ℝ (chart U (s b)) (s x) v =
            (chart D.model a).coordChangeL ℝ (chart D.model b) x v
          exact ((chart U (s a)).coordChangeL_apply' (chart U (s b)) (show s x ∈ _ ∩ _ from ⟨ha,hb⟩) v).trans
            ((chart D.model a).coordChangeL_apply (chart D.model b) ⟨ha,hb⟩ v).symm
        rw [e] at h
        exact h }
  refine ⟨⟨r,sz,b,ori,?_⟩⟩
  intro x
  let F := b.equiv ((refFrame R D x).reindex (finCongr (sz x))) (Equiv.refl _)
  have ht : Positive o x F ↔ Positive ori x.1 F := by
    let y : I → P × I := fun t => (x.1,t)
    have cy : Continuous y := continuous_const.prodMk continuous_id
    exact frame_constant o y cy (fun _ => F) (fun v =>
      (inducing_pullbackTotalSpaceEmbedding D.model.F D.model.E f).continuous_iff.mpr
        (cy.prodMk (continuous_const (y := (⟨x.1,F v⟩ : D.model.Total))))) x.2
  refine ht.symm.trans ((ho x F).trans ?_)
  let B := ((blockFrame A k x).reindex finSumFinEquiv).reindex (finCongr (sz x))
  have eq : (m.trans F).trans (l x) =
      ((modelBasis A k j).equiv B (Equiv.refl _)).trans (readBlock A k j (p x)) := by
    have hc := basisCancel (modelBasis A k j) b (blockFrame A k x) (D.equiv x) finSumFinEquiv (finCongr (sz x))
    have hh := congrArg (fun e : ((A.bundle.part j).F × (Fin k → ℝ)) ≃ₗ[ℝ] (stabilized A k).Fiber x =>
      e.trans (readBlock A k j (p x))) hc
    exact hh
  have ee := eq.trans (modelFrame A k j (p x) (sz x))
  refine (congrArg (Positive (addOrientation _ (A.orientation j) k) (p x)) ee).to_iff.trans ?_
  exact (addPositive _ (A.orientation j) k (p x) _).trans (chartPositive A j (p x))

theorem transport : transportType := assembleTransport orientReduction

namespace TransportData
variable {R : Representative n A} {S : Representative n B}
    {x : C(X,R.M)} {y : C(X,S.M)} {i : C(R.M,W)} {j : C(S.M,W)}
    [CompactSpace X] [T2Space X] {h : Path (baseMap R x) (baseMap S y)}
    (T : TransportData R S x y i j h)

abbrev target := (paddedModel T.E.model R.b.ambient n).pullback
    (ContinuousMap.fst : C(P × I,P))

def fromLeft (p : P × I) :
    (((stabilized A R.b.extra).Fiber p × V S.b.ambient) × V n) ≃ₗ[ℝ] T.target.E p :=
  (((T.D.equiv p).prodCongr (LinearEquiv.refl ℝ _)).prodCongr
    (LinearEquiv.refl ℝ _)).trans (T.d.equiv p.1)

def fromRight (p : P × I) :
    (((stabilized B S.b.extra).Fiber p × V R.b.ambient) × V n) ≃ₗ[ℝ] T.target.E p :=
  ((T.E.equiv p).prodCongr (LinearEquiv.refl ℝ _)).prodCongr (LinearEquiv.refl ℝ _)

lemma fromLeft_sign (p : P × I) :
    let m := (padBasis S T.E T.b R.b.ambient).equiv (padBasis R T.D T.a S.b.ambient)
      (finCongr T.size)
    let f := (normalFrame R T.D T.a p).trans (T.D.equiv p).symm
    Positive T.productOri p ((m.trans ((f.prodCongr (LinearEquiv.refl ℝ _)).prodCongr
      (LinearEquiv.refl ℝ _))).trans (T.fromLeft p)) ↔ chartSign A p = 1 := by
  let f := normalFrame R T.D T.a p
  let g := (f.prodCongr (LinearEquiv.refl ℝ (V S.b.ambient))).prodCongr
    (LinearEquiv.refl ℝ (V n))
  let m := (padBasis S T.E T.b R.b.ambient).equiv (padBasis R T.D T.a S.b.ambient)
      (finCongr T.size)
  have eq : (m.trans (((f.trans (T.D.equiv p).symm).prodCongr
      (LinearEquiv.refl ℝ (V S.b.ambient))).prodCongr
      (LinearEquiv.refl ℝ (V n)))).trans (T.fromLeft p) = (m.trans g).trans (T.d.equiv p.1) := by
    apply LinearEquiv.ext
    intro v
    simp [fromLeft,g]
    rfl
  refine (congrArg (Positive T.productOri p) eq).to_iff.trans ?_
  exact (T.productSign p _).trans ((T.transitionSign p.1 g).symm.trans
    ((T.leftSign p.1 f).trans (T.a.sign p)))

lemma fromRight_sign (p : P × I) :
    let f := (normalFrame S T.E T.b p).trans (T.E.equiv p).symm
    Positive T.productOri p (((f.prodCongr (LinearEquiv.refl ℝ _)).prodCongr
      (LinearEquiv.refl ℝ _)).trans (T.fromRight p)) ↔ chartSign B p = 1 := by
  let f := normalFrame S T.E T.b p
  have eq : (((f.trans (T.E.equiv p).symm).prodCongr
      (LinearEquiv.refl ℝ (V R.b.ambient))).prodCongr
      (LinearEquiv.refl ℝ (V n))).trans (T.fromRight p) =
      (f.prodCongr (LinearEquiv.refl ℝ (V R.b.ambient))).prodCongr (LinearEquiv.refl ℝ (V n)) := by
    apply LinearEquiv.ext
    intro v
    simp [fromRight]
    exact congrArg (fun z => ((z,v.1.2),v.2)) ((T.E.equiv p).apply_symm_apply (f v.1.1))
  refine (congrArg (Positive T.productOri p) eq).to_iff.trans ?_
  exact (T.productSign p _).trans ((T.rightSign p.1 f).trans (T.b.sign p))


omit [CompactSpace X] [T2Space X] in
lemma paddedFamilies {Y : Type} [TopologicalSpace Y] (D : VBundle ℝ Y) (d k : ℕ)
    (p : C(X,Y)) (v : ∀ x, D.E (p x)) (w : X → V d) (c : X → V k) :
    Continuous (fun x => (⟨p x,((v x,w x),c x)⟩ : (paddedModel D d k).Total)) ↔
      Continuous (fun x => (⟨p x,v x⟩ : D.Total)) ∧ Continuous w ∧ Continuous c := by
  let T := VBundle.trivial ℝ Y d
  let U := VBundle.trivial ℝ Y k
  let H := D.sum T
  have a := FiberBundle.Prod.isInducing_diag D.F D.E T.F T.E
  have b := FiberBundle.Prod.isInducing_diag H.F H.E U.F U.E
  constructor
  · intro h
    have g := b.continuous.comp h
    have j := a.continuous.comp g.fst
    exact ⟨j.fst, ((Trivial.homeomorphProd Y T.F).continuous.comp j.snd).snd,
      ((Trivial.homeomorphProd Y U.F).continuous.comp g.snd).snd⟩
  · rintro ⟨h,h₁,h₂⟩
    have g : Continuous (fun x => (⟨p x,(v x,w x)⟩ : H.Total)) :=
      a.continuous_iff.mpr (h.prodMk
        ((Trivial.homeomorphProd Y T.F).symm.continuous.comp (p.continuous.prodMk h₁)))
    exact b.continuous_iff.mpr (g.prodMk
      ((Trivial.homeomorphProd Y U.F).symm.continuous.comp (p.continuous.prodMk h₂)))

variable {Z : Type} [TopologicalSpace Z]
lemma targetFamilies (p : C(Z,P × I)) (v : ∀ z, T.target.E (p z)) :
    Continuous (fun z => (⟨p z,v z⟩ : T.target.Total)) ↔
      Continuous (fun z => (⟨(p z).1,v z⟩ : (paddedModel T.E.model R.b.ambient n).Total)) := by
  let C := paddedModel T.E.model R.b.ambient n
  let f : C(P × I,P) := ContinuousMap.fst
  exact ⟨fun h => (Pullback.continuous_lift C.F C.E f).comp h, fun h =>
    (inducing_pullbackTotalSpaceEmbedding C.F C.E f).continuous_iff.mpr (p.continuous.prodMk h)⟩

lemma fromRight_families (p : C(Z,P × I)) (v : ∀ z, (stabilized B S.b.extra).Fiber (p z))
    (w : Z → V R.b.ambient) (c : Z → V n) :
    Continuous (fun z => (⟨p z,T.fromRight (p z) ((v z,w z),c z)⟩ : T.target.Total)) ↔
      Continuous (fun z => (stabilized B S.b.extra).point (p z) (v z)) ∧
        Continuous w ∧ Continuous c := by
  refine (T.targetFamilies p _).trans ((paddedFamilies T.E.model R.b.ambient n
    (ContinuousMap.fst.comp p) (fun z => T.E.equiv (p z) (v z)) w c).trans ?_)
  exact and_congr (T.E.families p v).symm Iff.rfl

lemma fromLeft_families (p : C(Z,P × I)) (v : ∀ z, (stabilized A R.b.extra).Fiber (p z))
    (w : Z → V S.b.ambient) (c : Z → V n) :
    Continuous (fun z => (⟨p z,T.fromLeft (p z) ((v z,w z),c z)⟩ : T.target.Total)) ↔
      Continuous (fun z => (stabilized A R.b.extra).point (p z) (v z)) ∧
        Continuous w ∧ Continuous c := by
  let U := paddedModel T.D.model S.b.ambient n
  let a : Z → U.Total := fun z => ⟨(p z).1,((T.D.equiv (p z) (v z),w z),c z)⟩
  refine (T.targetFamilies p _).trans (Iff.trans (b := Continuous a) ?_ ?_)
  · refine ⟨fun h => (T.d.continuous_inv.comp h).congr ?_,fun h => T.d.continuous.comp h⟩
    intro z
    exact congrArg (fun t => (⟨(p z).1,t⟩ : U.Total))
      ((T.d.equiv (p z).1).symm_apply_apply (a z).2)
  · exact (paddedFamilies T.D.model S.b.ambient n (ContinuousMap.fst.comp p)
      (fun z => T.D.equiv (p z) (v z)) w c).trans (and_congr (T.D.families p v).symm Iff.rfl)
end TransportData
end IndexGeometry.TOP08.SeamFrames
