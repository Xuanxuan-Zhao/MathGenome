import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.InvertiblePicture
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Groups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Unitization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace IndexGeometry.AN10.InvertiblePicture
open StableData.Spec Star.Spec StableOperations InvertiblePicture.Spec
open scoped CStarAlgebra Ring ComplexOrder

universe u
set_option maxHeartbeats 800000
variable {A : Type u} [NonUnitalCStarAlgebra A] {m n : ℕ}
abbrev I {n} (x : AugMat A n) := RelativeInvertible A x
abbrev R {n} (x : AugMat A n) := RelativeUnitary A x
lemma inc {x : AugMat A n} (h : R x) : I x :=
  ⟨⟨⟨x,star x,h.1.2,h.1.1⟩,rfl⟩,h.2⟩


section Polar
variable {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
local instance ord (X : Type*) [CStarAlgebra X] : PartialOrder X := CStarAlgebra.spectralOrder X
local instance sord (X : Type*) [CStarAlgebra X] : StarOrderedRing X := CStarAlgebra.spectralOrderedRing X
abbrev GI (p : D →⋆ₐ[ℂ] E) (x : D) := IsUnit x ∧ p x = 1
abbrev GR (p : D →⋆ₐ[ℂ] E) (x : D) := x ∈ unitary D ∧ p x = 1
variable {eps : D →⋆ₐ[ℂ] E}
lemma ginc {x : D} (h : GR eps x) : GI eps x :=
  ⟨⟨⟨x,star x,h.1.2,h.1.1⟩,rfl⟩,h.2⟩
def polar (x : D) := x * (CFC.abs x)⁻¹ʳ

lemma au {x : D} (h : GI eps x) : IsUnit (CFC.abs x) :=
  (CFC.isUnit_sqrt_iff (star x * x)).mpr (h.1.star.mul h.1)

lemma ea {x : D} (h : GI eps x) : eps (CFC.abs x) = 1 := by
  have hp : 0 ≤ eps (CFC.abs x) := by
    let y := CFC.sqrt (CFC.abs x)
    have e : star y * y = CFC.abs x := by
      unfold y; rw [(CFC.sqrt_nonneg _).star_eq, CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)]
    exact e ▸ (show 0 ≤ eps (star y * y) by rw [map_mul,map_star]; exact star_mul_self_nonneg _)
  have e : eps (CFC.abs x) * eps (CFC.abs x) = 1 := by
    rw [← map_mul eps,CFC.abs_mul_abs,map_mul,map_star,show eps x = 1 from h.2,star_one,one_mul]
  exact ((CFC.sqrt_eq_iff 1 _ zero_le_one hp).mpr e).symm.trans CFC.sqrt_one

lemma pa {x : D} (h : GI eps x) : polar x * CFC.abs x = x := by
  rw [polar,mul_assoc,Ring.inverse_mul_cancel _ (au h),mul_one]

lemma gpr {x : D} (h : GI eps x) : GR eps (polar x) := by
  have u := au h
  have v : IsUnit (polar x) := h.1.mul u.ringInverse
  have s : star (polar x) * polar x = 1 := by
    apply u.star.mul_left_cancel
    apply u.mul_right_cancel
    rw [← mul_assoc,← star_mul,pa h,mul_assoc,pa h,mul_one,(CFC.abs_nonneg x).star_eq,CFC.abs_mul_abs]
  refine ⟨⟨s,v.mul_right_cancel (by rw [mul_assoc,s,mul_one,one_mul])⟩,?_⟩
  have e := congrArg eps (pa h)
  rw [map_mul,ea h,mul_one] at e
  exact e.trans h.2

lemma gfixP {x : D} (h : GR eps x) : polar x = x := by
  simpa [CFC.abs_of_mem_unitary h.1] using pa (ginc h)

lemma gimul {x y : D} (a : GI eps x) (b : GI eps y) : GI eps (x*y) :=
  ⟨a.1.mul b.1,show eps (x*y) = 1 by rw [map_mul,show eps x = 1 from a.2,
    show eps y = 1 from b.2,one_mul]⟩

lemma polCont {X : Type*} [TopologicalSpace X] {f : X → D} (c : Continuous f) (p : ∀ t, GI eps (f t)) :
    Continuous (fun t => polar (f t)) := by
  apply c.mul
  rw [continuous_iff_continuousAt]
  intro t
  have hc : ContinuousAt Ring.inverse (CFC.abs (f t)) := NormedRing.inverse_continuousAt (au (p t)).unit
  exact hc.comp (f := CFC.abs ∘ f)
    (CFC.continuous_abs.comp c).continuousAt

/-- Interpolate the positive factor linearly, leaving the polar unitary fixed. -/
def polarPath (x : D) (t : unitInterval) :=
  polar x * ((1-t.val) • CFC.abs x + t.val • (1 : D))

lemma polarPath_cont (p : D →⋆ₐ[ℂ] E) :
    Continuous (fun z : {x // GI p x} × unitInterval => polarPath z.1.val z.2) := by
  have c : Continuous (fun z : {x // GI p x} × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have d : Continuous (fun z : {x // GI p x} × unitInterval => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (polCont (eps := p) c (fun z => z.1.property)).mul
    (((continuous_const.sub d).smul (CFC.continuous_abs.comp c)).add (d.smul continuous_const))

lemma polarPath_mem {x : D} (h : GI eps x) (t : unitInterval) : GI eps (polarPath x t) := by
  unfold polarPath
  let f := fun t : unitInterval => (1-t.val) • CFC.abs x + t.val • (1 : D)
  change GI eps (polar x * f t)
  apply gimul (ginc (gpr h))
  constructor
  · rcases t.property.1.eq_or_lt with e|e
    · simpa [f,← e] using au h
    exact (IsStrictlyPositive.nonneg_add (smul_nonneg (sub_nonneg.mpr t.property.2)
      (CFC.abs_nonneg x)) (IsStrictlyPositive.smul e isStrictlyPositive_one)).isUnit
  · unfold f
    rw [map_add,show ∀ (r : ℝ) (d : D), eps (r • d) = r • eps d from fun r d => by rw [← Complex.coe_smul, map_smul,Complex.coe_smul],show eps (t.val • (1 : D)) = t.val • eps 1 by rw [← Complex.coe_smul,map_smul,Complex.coe_smul]]
    rw [ea h,map_one,← add_smul,sub_add_cancel,one_smul]


lemma gdeform {x : D} (h : GI eps x) : PathIn (GI eps) x (polar x) := by
  refine ⟨polarPath x,(polarPath_cont eps).comp
    ((continuous_const (y := (⟨x,h⟩ : {x // GI eps x}))).prodMk continuous_id),
    ?_,?_,polarPath_mem h⟩
  · simp [polarPath,pa h]
  · simp [polarPath]

end Polar

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

def ep (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) : AugMat A n →⋆ₐ[ℂ] Mat ℂ n where
  toFun := eps
  map_one' := eps_one
  map_mul' := eps_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' := eps_star
  commutes' r := by
    ext i j
    change Unitization.fstHom ℂ A _ = _
    simp [CStarMatrix.algebraMap_apply]; split <;> rfl

lemma deform {x : AugMat A n} (h : I x) : PathIn I x (polar x) :=
  gdeform (eps := ep A n) h

lemma pr {x : AugMat A n} (h : I x) : R (polar x) :=
  gpr (eps := ep A n) h

lemma fixP {x : AugMat A n} (h : R x) : polar x = x :=
  gfixP (eps := ep A n) h

lemma imul {x y : AugMat A n} (a : I x) (b : I y) : I (x*y) :=
  gimul (eps := ep A n) a b

lemma iB {x : AugMat A m} {y : AugMat A n} (a : I x) (b : I y) : I (B x y) := by
  refine ⟨⟨⟨B x y,B x⁻¹ʳ y⁻¹ʳ,?_,?_⟩,rfl⟩,show eps (B x y) = 1 by
    rw [eps_B,show eps x = 1 from a.2,show eps y = 1 from b.2,Bone]⟩
  · rw [Bmul,Ring.mul_inverse_cancel _ a.1,Ring.mul_inverse_cancel _ b.1,Bone]
  · rw [Bmul,Ring.inverse_mul_cancel _ a.1,Ring.inverse_mul_cancel _ b.1,Bone]

lemma ibPath {x y : AugMat A m} {z w : AugMat A n}
    (a : PathIn I x y) (b : PathIn I z w) : PathIn I (B x z) (B y w) := by
  obtain ⟨f,c,r,s,p⟩ := a
  obtain ⟨g,d,t,u,q⟩ := b
  exact ⟨_,contB c d,congrArg₂ B r t,congrArg₂ B s u,fun i => iB (p i) (q i)⟩

lemma ipPath {x y : AugMat A m} (h : m ≤ n) (a : PathIn I x y) :
    PathIn I ((uTheory A).pad h x) ((uTheory A).pad h y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Theory.pad_add,Theory.pad_add]
  exact ibPath a ⟨fun _ => 1,continuous_const,rfl,rfl,fun _ => inc rel_one⟩

lemma ij {x y : AugMat A n} : PathIn I x y ↔ JoinedIn {z | I z} x y := by
  constructor
  · rintro ⟨f,c,r,s,p⟩
    exact ⟨⟨⟨f,c⟩,r,s⟩,p⟩
  · rintro ⟨f,p⟩
    exact ⟨f,f.continuous,f.source,f.target,p⟩

abbrev uc (x : AugMat A n) (h : R x) : D01.Groups.K1 A :=
  Quot.mk (StableUnitaryPath A) ⟨n,x,h⟩
abbrev ic (x : AugMat A n) (h : I x) : D01.Groups.K1 A := uc (polar x) (pr h)

variable (L : StableOperations.Spec.UnitaryLaws A)

lemma ueq {x : AugMat A m} {y : AugMat A n} (a : R x) (b : R y)
    (l : StableOperations.Spec.UnitaryLaws A) :
    uc x a = uc y b ↔ Stable (RelativeUnitary A) x y :=
  ⟨fun e => @Quotient.exact _ ⟨_,l.equiv⟩ ⟨m,x,a⟩ ⟨n,y,b⟩ e,fun e => @Quot.sound _ (StableUnitaryPath A) ⟨m,x,a⟩ ⟨n,y,b⟩ e⟩

lemma liftP {x y : AugMat A n} (a : R x) (b : R y) (p : PathIn I x y) : PathIn R x y := by
  obtain ⟨f,c,r,s,h⟩ := p
  exact ⟨_,polCont (eps := ep A n) c h,(congrArg polar r).trans (fixP a),
    (congrArg polar s).trans (fixP b),fun t => pr (h t)⟩

lemma lowerP {x y : AugMat A n} (p : PathIn R x y) : PathIn I x y := by
  obtain ⟨f,c,r,s,h⟩ := p
  exact ⟨f,c,r,s,fun t => inc (h t)⟩

include L in
lemma ieq {x : AugMat A m} {y : AugMat A n} (a : I x) (b : I y) :
    ic x a = ic y b ↔ Stable (RelativeInvertible A) x y := by
  unfold ic
  rw [ueq _ _ L]
  constructor
  · rintro ⟨N,h,k,p⟩
    exact ⟨N,h,k,ij.mpr (((ij.mp (ipPath h (deform a))).trans
      (ij.mp (lowerP p))).trans (ij.mp (ipPath k (deform b))).symm)⟩
  · rintro ⟨N,h,k,p⟩
    exact ⟨N,h,k,liftP (L.pad ⟨m,_,pr a⟩ h).choose (L.pad ⟨n,_,pr b⟩ k).choose
      (ij.mpr (((ij.mp (ipPath h (deform a))).symm.trans (ij.mp p)).trans
        (ij.mp (ipPath k (deform b)))))⟩

lemma icU {x : AugMat A n} (a : R x) (b : I x) : ic x b = uc x a := by
  exact congrArg (Quot.mk (StableUnitaryPath A))
    (show (⟨n,_,pr b⟩ : Unitaries A) = ⟨n,x,a⟩ from
      congrArg (Sigma.mk n) (Subtype.ext (fixP a)))

include L in
lemma via {x y : AugMat A n} (a : I x) (b : R y) (p : PathIn I x y) :
    ic x a = uc y b := by
  refine ((ieq L a (inc b)).mpr ⟨n,le_rfl,le_rfl,?_⟩).trans (icU b _)
  change PathIn I ((uTheory A).pad le_rfl x) ((uTheory A).pad le_rfl y)
  rwa [Theory.pad_self,Theory.pad_self]

lemma uprod {x y : AugMat A n} (a : R x) (b : R y) :
    letI := L.group
    uc (x*y) (rel_mul a b) = uc x a + uc y b := by
  let := L.group
  refine Eq.trans ?_ (L.add ⟨n,x,a⟩ ⟨n,y,b⟩)
  apply (ueq (rel_mul a b) (rel_B a b) L).mpr
  refine ⟨n+n,Nat.le_add_right n n,le_rfl,?_⟩
  change PathIn R ((uTheory A).pad (Nat.le_add_right n n) (x*y))
    ((uTheory A).pad le_rfl (B x y))
  rw [Theory.pad_add,Theory.pad_self]
  exact L.product a b

def upic : Picture A (U A) L (RelativeUnitary A) where
  cls := uc
  onto := by
    intro z
    induction z using Quot.ind with
    | _ r => exact ⟨r.1,_,r.2.property,rfl⟩
  eq_iff a b := ueq a b L
  sum := by
    intro m n x y a b
    exact ⟨rel_B a b,L.add ⟨m,x,a⟩ ⟨n,y,b⟩⟩
  prod a b := ⟨rel_mul a b,uprod L a b⟩

def ipic : Picture A (U A) L (RelativeInvertible A) where
  cls := ic
  onto := by
    intro z
    obtain ⟨n,x,h,rfl⟩ := (upic L).onto z
    exact ⟨n,x,inc h,icU h _⟩
  eq_iff a b := ieq L a b
  sum := by
    intro m n x y a b
    exact ⟨iB a b,(via L (iB a b) (rel_B (pr a) (pr b))
      (ibPath (deform a) (deform b))).trans (L.add ⟨m,_,pr a⟩ ⟨n,_,pr b⟩)⟩
  prod := by
    intro n x y a b
    refine ⟨imul a b,(via L (imul a b) (rel_mul (pr a) (pr b)) ?_).trans
      (uprod L (pr a) (pr b))⟩
    obtain ⟨f,c,r,s,p⟩ := deform a
    obtain ⟨g,d,t,u,q⟩ := deform b
    exact ⟨_,c.mul d,congrArg₂ (· * ·) r t,congrArg₂ (· * ·) s u,fun i => imul (p i) (q i)⟩

theorem relative : InvertiblePicture.Spec.relative.{u} := by
  intro A _ L
  exact ⟨ipic L,fun h k => icU h k⟩

section Split
variable {C : Type u} [CStarAlgebra C]

def coord (C : Type u) [CStarAlgebra C] : U C ≃⋆ₐ[ℂ] (C × ℂ) :=
  (C02.Unitization.unitalCoordinates C).choose

lemma coord_apply (z : U C) :
    coord C z = (z.snd + z.fst • (1 : C),z.fst) :=
  (C02.Unitization.unitalCoordinates C).choose_spec.1 z

def down (x : AugMat C n) : Mat C n := amplify (fun z => (coord C z).1) x
def up (x : Mat C n) : AugMat C n :=
  CStarMatrix.ofMatrix fun i j => (coord C).symm (x i j,(1 : Mat ℂ n) i j)

lemma split_ext {x y : AugMat C n} (h : down x = down y) (k : eps x = eps y) : x = y := by
  refine CStarMatrix.ext fun i j => ?_
  apply (coord C).injective
  change coord C (x i j) = coord C (y i j)
  apply Prod.ext
  · exact congrArg (fun z : Mat C n => z i j) h
  · rw [coord_apply,coord_apply]
    exact congrArg (fun z : Mat ℂ n => z i j) k

@[simp] lemma du (x : Mat C n) : down (up x) = x := by
  ext i j
  exact congrArg Prod.fst ((coord C).apply_symm_apply (x i j,(1 : Mat ℂ n) i j))

@[simp] lemma eu (x : Mat C n) : eps (up x) = 1 := by
  ext i j
  have e := congrArg Prod.snd ((coord C).apply_symm_apply (x i j,(1 : Mat ℂ n) i j))
  rw [coord_apply] at e
  exact e

lemma ud {x : AugMat C n} (h : eps x = 1) : up (down x) = x :=
  split_ext (du _) ((eu _).trans h.symm)

@[simp] lemma d1 : down (1 : AugMat C n) = 1 := by
  ext i j
  change (coord C ((1 : AugMat C n) i j)).1 = _
  simp [CStarMatrix.one_apply]; split <;> rfl

lemma dm (x y : AugMat C n) : down (x*y) = down x * down y := by
  ext i j
  change (coord C ((x*y) i j)).1 = _
  rw [CStarMatrix.mul_apply,map_sum,Prod.fst_sum,CStarMatrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  rfl

lemma ds (x : AugMat C n) : down (star x) = star (down x) := by
  ext i j
  change (coord C ((star x) i j)).1 = _
  rw [CStarMatrix.star_apply,map_star]
  rfl

lemma db (x : AugMat C m) (y : AugMat C n) : down (B x y) = B (down x) (down y) := by
  ext i j
  change (coord C (B x y i j)).1 = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp <;> rfl

@[simp] lemma u1 : up (1 : Mat C n) = 1 := split_ext (by simp) (by simp)

lemma um (x y : Mat C n) : up (x*y) = up x * up y :=
  split_ext (by rw [dm,du,du,du]) (by rw [eps_mul,eu,eu,eu,one_mul])

lemma us (x : Mat C n) : up (star x) = star (up x) :=
  split_ext (by rw [ds,du,du]) (by rw [eps_star,eu,eu,star_one])

lemma ub (x : Mat C m) (y : Mat C n) : up (B x y) = B (up x) (up y) :=
  split_ext (by rw [db,du,du,du]) (by rw [eps_B,eu,eu,eu,Bone])

lemma upR {x : Mat C n} (a : x ∈ unitary _) : R (up x) :=
  ⟨⟨by rw [← us,← um,a.1,u1],by rw [← us,← um,a.2,u1]⟩,eu _⟩

lemma downR {x : AugMat C n} (a : R x) : down x ∈ unitary _ :=
  ⟨by rw [← ds,← dm,a.1.1,d1],by rw [← ds,← dm,a.1.2,d1]⟩

lemma upI {x : Mat C n} (a : IsUnit x) : I (up x) :=
  ⟨⟨⟨up x,up x⁻¹ʳ,by rw [← um,Ring.mul_inverse_cancel _ a,u1],
    by rw [← um,Ring.inverse_mul_cancel _ a,u1]⟩,rfl⟩,eu _⟩

lemma downI {x : AugMat C n} (a : I x) : IsUnit (down x) :=
  ⟨⟨down x,down x⁻¹ʳ,by rw [← dm,Ring.mul_inverse_cancel _ a.1,d1],
    by rw [← dm,Ring.inverse_mul_cancel _ a.1,d1]⟩,rfl⟩

lemma cup : Continuous (up (C:=C) (n:=n)) := by
  change Continuous (fun x : Mat C n => fun i j => (coord C).symm (x i j,(1 : Mat ℂ n) i j))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (StarAlgEquiv.isometry (coord C).symm).continuous.comp
    (((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const)

lemma cdown : Continuous (down (C:=C) (n:=n)) := by
  change Continuous (fun x : AugMat C n => fun i j => (coord C (x i j)).1)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((StarAlgEquiv.isometry (coord C)).continuous.comp ((continuous_apply j).comp (continuous_apply i))).fst

lemma padB (x : Mat C m) (k : ℕ) :
    identityPad C (Nat.le_add_right m k) x = B x (1 : Mat C k) := by
  have aux (l : ℕ) (e : m+l = m+k) :
      trM e (B x (1 : Mat C l)) = B x (1 : Mat C k) := by
    have := Nat.add_left_cancel e
    subst l
    rfl
  exact aux (m+k-m) (Nat.add_sub_of_le (Nat.le_add_right m k))

lemma upPad (h : m ≤ n) (x : Mat C m) :
    up (identityPad C h x) = identityPad (U C) h (up x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [padB,padB,ub,u1]

variable {P : Pred C} {Q : Pred (U C)}
  (liftP' : ∀ {n} {x : Mat C n}, P x → Q (up x))
  (dropP : ∀ {n} {x : AugMat C n}, Q x → P (down x))

include liftP' dropP in
lemma stableUp (x : Mat C m) (y : Mat C n) :
    Stable Q (up x) (up y) ↔ Stable P x y := by
  constructor
  · rintro ⟨N,h,k,f,c,r,s,p⟩
    rw [← upPad] at r s
    exact ⟨N,h,k,_,cdown.comp c,(congrArg down r).trans (du _),
      (congrArg down s).trans (du _),fun t => dropP (p t)⟩
  · rintro ⟨N,h,k,f,c,r,s,p⟩
    exact ⟨N,h,k,_,cup.comp c,(congrArg up r).trans (upPad h x),
      (congrArg up s).trans (upPad k y),fun t => liftP' (p t)⟩

variable {K : StableOperations.Spec.UnitaryLaws C}

lemma clsCongr (F : Picture C (U C) K Q) {x y : AugMat C n} (a : Q x) (b : Q y)
    (e : x = y) : F.cls x a = F.cls y b := by subst y; rfl

def transfer (scalar : ∀ {n} {x : AugMat C n}, Q x → eps x = 1)
    (F : Picture C (U C) K Q)
    (lift : ∀ {n} {x : Mat C n}, P x → Q (up x))
    (drop : ∀ {n} {x : AugMat C n}, Q x → P (down x)) : Picture C C K P where
  cls x a := F.cls (up x) (lift a)
  onto := by
    intro z
    obtain ⟨n,x,a,rfl⟩ := F.onto z
    exact ⟨n,down x,drop a,clsCongr F _ _ (ud (scalar a))⟩
  eq_iff := by
    intro m n x y a b
    exact (F.eq_iff _ _).trans (stableUp lift drop x y)
  sum := by
    intro m n x y a b
    obtain ⟨p,e⟩ := F.sum (lift a) (lift b)
    have d : P (down (B (up x) (up y))) := drop p
    rw [db,du,du] at d
    exact ⟨d,(clsCongr F _ p (ub x y)).trans e⟩
  prod := by
    intro n x y a b
    obtain ⟨p,e⟩ := F.prod (lift a) (lift b)
    have d := drop p
    rw [dm,du,du] at d
    exact ⟨d,(clsCongr F _ p (um x y)).trans e⟩

theorem ordinary : InvertiblePicture.Spec.ordinary.{u} := by
  intro D _ L
  refine ⟨transfer (P := fun x => x ∈ unitary _) (fun h => h.2) (upic L) upR downR,
    transfer (P := fun x => IsUnit x) (fun h => h.2) (ipic L) upI downI,?_⟩
  intro n x h
  have e : amplify (fun a : U D => a.snd + a.fst • (1 : D)) x = down x := by
    refine CStarMatrix.ext fun i j => ?_
    change _ = (coord D (x i j)).1
    rw [coord_apply]
    rfl
  dsimp only
  rw [e]
  refine ⟨downR h,downI (inc h),?_,?_⟩
  · exact clsCongr (upic L) (upR (downR h)) h (ud h.2)
  · exact icU (upR (downR h)) (upI (downI (inc h)))

end Split
end IndexGeometry.AN10.InvertiblePicture
