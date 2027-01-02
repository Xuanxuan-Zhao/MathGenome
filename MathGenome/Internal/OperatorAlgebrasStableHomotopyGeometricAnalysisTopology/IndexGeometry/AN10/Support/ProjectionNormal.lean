import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ProjectionNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Groups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Frame
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Abel

noncomputable section
namespace IndexGeometry.AN10.ProjectionNormal
open StableData.Spec Star.Spec StableOperations Algebra D01.Groups
universe u
set_option maxHeartbeats 800000
variable {A : Type u} [NonUnitalCStarAlgebra A] {C : Type u} [CStarAlgebra C] {n k : ℕ}

open AddLocalization GrothendieckAddGroup
lemma diffOf {D : Type*} [AddCommMonoid D] (z : GrothendieckAddGroup D) :
    ∃ x y : D, z = of x - of y := by
  induction z using AddLocalization.ind with
  | H p =>
    refine ⟨p.1,p.2.val,?_⟩
    change _ = mk p.1 (0 : (⊤ : AddSubmonoid D)) - mk p.2.val 0
    rw [mk_sub_mk]
    simp

lemma correct {D : Type*} [AddCommMonoid D] {x y : D} (h : of x = of y) :
    ∃ r, x + r = y + r := by
  change mk x (0 : (⊤ : AddSubmonoid D)) = mk y 0 at h
  obtain ⟨r,e⟩ := r_iff_exists.mp (mk_eq_mk_iff.mp h)
  exact ⟨r.val,by simpa [add_comm] using e⟩

abbrev v {x : M C n} (hx : Projection C x) : V C :=
  Quot.mk (StableEquivalent C) ⟨n,x,hx⟩

lemma vadd {x : M C n} {y : M C k} (hx : Projection C x) (hy : Projection C y) :
    v (projB hx hy) = v hx + v hy :=
  (Classical.choice (projectionMonoid C)).add ⟨_,_,hx⟩ ⟨_,_,hy⟩

lemma veq {x y : M C n} (hx : Projection C x) (hy : Projection C y)
    (h : Equivalent C x y) : v hx = v hy := by
  apply Quot.sound
  refine ⟨n,le_rfl,le_rfl,?_⟩
  change Equivalent C ((projTheory C).pad (le_refl n) x) ((projTheory C).pad (le_refl n) y)
  rwa [Theory.pad_self,Theory.pad_self]

lemma po : Projection C (1 : M C n) := ⟨star_one _,one_mul _⟩
lemma pz : Projection C (0 : M C n) := ⟨star_zero _,zero_mul _⟩
lemma vz : v (pz (n:=n) (C:=C)) = 0 := (Classical.choice (projectionMonoid C)).zero n pz

lemma complP {x : M C n} (hx : Projection C x) : Projection C (1-x) :=
  ⟨by rw [star_sub,star_one,hx.1],by rw [sub_mul,one_mul,mul_sub,mul_one,hx.2,sub_self,sub_zero]⟩

lemma complement {x : M C n} (hx : Projection C x) :
    v hx + v (complP hx) = v (po (n:=n) (C:=C)) := by
  have a : x*(1-x) = 0 := by rw [mul_sub,mul_one,hx.2,sub_self]
  have b : (1-x)*x = 0 := by rw [sub_mul,one_mul,hx.2,sub_self]
  rw [← vadd]
  have e := veq (projB hx (complP hx)) (projB (po (n:=n)) (pz (n:=n) (C:=C)))
  rw [← add_zero (v (po (n:=n) (C:=C))), ← vz (C:=C) (n:=n), ← vadd]
  apply e
  apply eqOf (v:=quad x (1-x) 0 0) (projB hx (complP hx)) (projB po pz)
  · rw [qstar,qmul,hx.1,(complP hx).1,hx.2,(complP hx).2,a,b]
    simp [quad,B,blockSum]
  · rw [qstar,qmul,hx.1,(complP hx).1,hx.2,(complP hx).2]
    simp [quad,B,blockSum]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
open LinearMap
lemma linPartial (p q : E →ₗ[ℂ] E) (hp : p.comp p = p) (hq : q.comp q = q)
    (sp : p.adjoint = p) (sq : q.adjoint = q)
    (r : Module.finrank ℂ p.range = Module.finrank ℂ q.range) :
    ∃ w : E →ₗ[ℂ] E, w.adjoint.comp w = p ∧ w.comp w.adjoint = q := by
  let e := (stdOrthonormalBasis ℂ p.range).equiv (stdOrthonormalBasis ℂ q.range) (finCongr r)
  let w := q.range.subtype.comp (e.toLinearEquiv.toLinearMap.comp p.rangeRestrict)
  let z := p.range.subtype.comp (e.symm.toLinearEquiv.toLinearMap.comp q.rangeRestrict)
  have fix {a : E →ₗ[ℂ] E} (h : a.comp a = a) (x : a.range) : a.rangeRestrict x = x := by
    obtain ⟨_,y,rfl⟩ := x
    exact Subtype.ext (DFunLike.congr_fun h y)
  have hz : z = w.adjoint := by
    apply (eq_adjoint_iff _ _).mpr
    intro x y
    have zp : p (z x) = z x := congrArg Subtype.val (fix hp (e.symm (q.rangeRestrict x)))
    have wq : q (w y) = w y := congrArg Subtype.val (fix hq (e (p.rangeRestrict y)))
    calc
      _ = inner ℂ (z x) (p y) := by rw [← adjoint_inner_left,sp,zp]
      _ = inner ℂ (q x) (w y) := by
        change inner ℂ (e.symm (q.rangeRestrict x)) (p.rangeRestrict y) =
          inner ℂ (q.rangeRestrict x) (e (p.rangeRestrict y))
        rw [← e.inner_map_map, e.apply_symm_apply]
      _ = _ := by rw [← adjoint_inner_right,sq,wq]
  refine ⟨w,?_⟩
  rw [← hz]
  constructor
  · apply LinearMap.ext
    intro x
    change (e.symm (q.rangeRestrict (e (p.rangeRestrict x)))).val = _
    rw [fix hq,e.symm_apply_apply]
    rfl
  · apply LinearMap.ext
    intro x
    change (e (p.rangeRestrict (e.symm (q.rangeRestrict x)))).val = _
    rw [fix hp,e.apply_symm_apply]
    rfl
end

abbrev raw (x : M ℂ n) := CStarMatrix.ofMatrix.symm x
abbrev op (x : M ℂ n) := (raw x).toEuclideanLin
lemma opmul (x y : M ℂ n) : op (x*y) = (op x).comp (op y) :=
  Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis _ _
lemma opstar (x : M ℂ n) : op (star x) = (op x).adjoint :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint (raw x)
lemma scalarEq {x y : M ℂ n} (hx : Projection ℂ x) (hy : Projection ℂ y)
    (h : (raw x).rank = (raw y).rank) : Equivalent ℂ x y := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.rank_eq_finrank_range_toLin _ b b] at h
  obtain ⟨w,a,d⟩ := linPartial (op x) (op y) (by rw [← opmul,hx.2])
    (by rw [← opmul,hy.2]) (by rw [← opstar,hx.1]) (by rw [← opstar,hy.1]) h
  obtain ⟨m,rfl⟩ := Matrix.toEuclideanLin.surjective w
  obtain ⟨v,rfl⟩ := CStarMatrix.ofMatrix.symm.surjective m
  have inj : Function.Injective (op (n:=n)) :=
    Matrix.toEuclideanLin.injective.comp CStarMatrix.ofMatrix.symm.injective
  apply eqOf (v:=v) hx hy <;> apply inj <;> rw [opmul,opstar]
  · exact a
  · exact d

def liftM (A : Type u) [NonUnitalCStarAlgebra A] {n : ℕ} :
    M ℂ n →⋆ₙₐ[ℂ] M (U A) n :=
  CStarMatrix.mapₙₐ (StarAlgHom.ofId ℂ (U A)).toNonUnitalStarAlgHom

lemma epsLift (x : M ℂ n) : eps (liftM A x) = x := rfl
lemma liftOne : liftM A (1 : M ℂ n) = 1 := by
  ext i j : 1
  change algebraMap ℂ (U A) ((1 : M ℂ n) i j) = _
  simp [CStarMatrix.one_apply]

lemma epsP {x : M (U A) n} (hx : Projection (U A) x) : Projection ℂ (eps x) :=
  ⟨by rw [← eps_star,hx.1],by rw [← eps_mul,hx.2]⟩
lemma liftP {x : M ℂ n} (hx : Projection ℂ x) : Projection (U A) (liftM A x) :=
  ⟨by rw [← map_star,hx.1],by rw [← map_mul,hx.2]⟩

lemma liftEq {x y : M ℂ n} (h : Equivalent ℂ x y) :
    Equivalent (U A) (liftM A x) (liftM A y) := by
  obtain ⟨w,⟨a,b⟩,rfl,rfl⟩ := h
  exact eqOf (v:=liftM A w) (liftP a) (liftP b)
    (by rw [map_mul,map_star]) (by rw [map_mul,map_star])

lemma liftScalar : liftM A (eps (B (0 : M (U A) n) (1 : M (U A) k))) =
    B (0 : M (U A) n) (1 : M (U A) k) := by
  rw [eps_B,eps_zero,eps_one]
  ext i j : 1
  change algebraMap ℂ (U A) (B (0 : M ℂ n) (1 : M ℂ k) i j) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [CStarMatrix.one_apply]

lemma normalAux (z : K0 A) :
    ∃ (n : ℕ) (x : M (U A) n) (hx : Projection (U A) x),
      z.val = of (v hx) - of (v (liftP (A:=A) (epsP hx))) := by
  obtain ⟨a,b,h⟩ := diffOf (D := V (U A)) z.val
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨k,y,hy⟩,rfl⟩ := Quot.exists_rep b
  change z.val = of (v hx) - of (v hy) at h
  have ht := projB hx (complP hy)
  have hs := projB (pz (n:=n) (C:=U A)) (po (n:=k))
  have e : z.val = of (v ht) - of (v hs) := by
    rw [h,vadd hx (complP hy),vadd (pz (n:=n)) (po (n:=k)),vz,zero_add,← complement hy,map_add,map_add]
    abel
  have r : epsilonStar A z.val = 0 := z.property
  rw [e,map_sub,sub_eq_zero] at r
  have rank : (raw (eps (B x (1-y)))).rank = (raw (eps (B (0 : M (U A) n) (1 : M (U A) k)))).rank := by
    apply Int.ofNat_injective
    exact ((epsilonStar_of A ⟨_,_,ht⟩).symm.trans r).trans (epsilonStar_of A ⟨_,_,hs⟩)
  have he := liftEq (A:=A) (scalarEq (epsP ht) (epsP hs) rank)
  rw [liftScalar] at he
  refine ⟨_,_,ht,?_⟩
  rw [veq (liftP (epsP ht)) hs he]
  exact e

theorem normalForm : ProjectionNormal.Spec.normalForm.{u} := by
  intro l r D _ z
  obtain ⟨n,x,hx,h⟩ := normalAux (A:=D) z
  exact ⟨n,x,hx,liftP (A:=D) (epsP hx),h⟩

section
open Complex selfAdjoint Unitary
-- Adapted from Mathlib, Analysis/CStarAlgebra/Unitary/Connected.lean,
-- expUnitary_argSelfAdjoint (Jireh Loreaux, Apache 2.0).
-- The spectrum is finite, so the argument is continuous on it even at -1.
lemma expArg (u : unitary C) (fin : (spectrum ℂ u.val).Finite) : expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have : ContinuousOn arg (spectrum ℂ (u : C)) := fin.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : C)]
  congr! 1 with y hy
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have : I * y.arg = log y :=
    Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ, this] using exp_log (by aesop)

lemma stabilizer {w p : C} (fin : (spectrum ℂ w).Finite) (hw : w ∈ unitary _) (hp : star p = p)
    (h : w*p*star w = p) :
    PathIn (fun u => u ∈ unitary _ ∧ u*p*star u = p) 1 w := by
  let u : unitary C := ⟨w,hw⟩
  have c : Commute w p := by
    change w*p = p*w
    calc
      _ = w*p*star w*w := by rw [mul_assoc,hw.1,mul_one]
      _ = _ := by rw [h]
  have d : Commute (star w) p := by
    have e := congrArg star c.eq
    rwa [star_mul,star_mul,hp,eq_comm] at e
  let a := argSelfAdjoint u
  let γ := expUnitaryPathToOne a
  refine ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous,
    congrArg Subtype.val γ.source, congrArg Subtype.val (γ.target.trans (expArg u fin)),?_⟩
  intro t
  have ca : Commute (a : C) p := c.cfc d (ofReal ∘ arg)
  have ct : Commute (γ t).val p := ((ca.smul_left (t : ℝ)).smul_left I).exp_left
  exact ⟨(γ t).property,by rw [ct.eq,mul_assoc,(γ t).property.2,mul_one]⟩
end

lemma contEps : Continuous (eps (A:=A) (n:=n)) := by
  change Continuous (fun x : M (U A) n => fun i j => (x i j).fst)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Unitization.continuous_fst.comp ((continuous_apply j).comp (continuous_apply i))

def undo (w : M ℂ n) (x : M (U A) n) :=
  star (liftM A w) * x * liftM A w

lemma undoPath (f : unitInterval → M (U A) n) (w : unitInterval → M ℂ n)
    (cf : Continuous f) (cw : Continuous w) (hw : w 0 = 1)
    (hf : ∀ t, Projection (U A) (f t))
    (h : ∀ t, w t ∈ unitary _ ∧ w t * eps (f 0) * star (w t) = eps (f t)) :
    JoinedIn {z | Projection (U A) z ∧ eps z = eps (f 0)} (f 0) (undo (w 1) (f 1)) := by
  have c : Continuous (fun t => liftM A (w t)) := by
    change Continuous (fun t => fun i j => algebraMap ℂ (U A) (w t i j))
    have cw' : Continuous (fun t i j => w t i j) := cw
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_algebraMap ℂ (U A)).comp ((continuous_apply j).comp ((continuous_apply i).comp cw'))
  refine ⟨⟨⟨fun t => undo (w t) (f t),(c.star.mul cf).mul c⟩,?_,rfl⟩,?_⟩
  · change undo (w 0) (f 0) = _
    rw [undo,hw,liftOne,star_one,one_mul,mul_one]
  intro t
  have hu := (h t).1
  have a : liftM A (w t) * star (liftM A (w t)) = 1 := by
    rw [← map_star,← map_mul,hu.2,liftOne]
  change Projection (U A) (undo (w t) (f t)) ∧ eps (undo (w t) (f t)) = _
  unfold undo
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [star_mul,star_mul,star_star,(hf t).1,mul_assoc]
  · simp only [mul_assoc]
    rw [← mul_assoc (liftM A _) (star _),a,one_mul,← mul_assoc (f t),(hf t).2]
  · rw [eps_mul,eps_mul,eps_star,epsLift,← (h t).2,← mul_assoc,← mul_assoc,hu.1,
      one_mul,mul_assoc,hu.1,mul_one]

open scoped ComplexOrder
lemma fixedPath {x y : M (U A) n} (he : eps x = eps y)
    (h : PathIn (Projection (U A)) x y) :
    PathIn (fun z => Projection (U A) z ∧ eps z = eps x) x y := by
  obtain ⟨f,cf,rfl,rfl,hf⟩ := h
  obtain ⟨w,cw,w0,hw,_⟩ := FramePath.single.{0,0} (M ℂ n) (fun t => eps (f t))
    (contEps.comp cf) (fun t => ⟨(epsP (hf t)).2,(epsP (hf t)).1⟩)
  have first := undoPath f w cf cw w0 hf hw
  obtain ⟨g,cg,g0,g1,hg⟩ := stabilizer (C:=M ℂ n) (w:=w 1) (Matrix.finite_spectrum (raw (w 1))) (hw 1).1 (epsP (hf 1)).1
    (show w 1 * eps (f 1) * star (w 1) = eps (f 1) by
      conv_lhs => rw [← he]
      exact (hw 1).2)
  have last := undoPath (fun _ => f 1) g continuous_const cg g0 (fun _ => hf 1) hg
  rw [g1,← he] at last
  obtain ⟨p,hp⟩ := first.trans last.symm
  exact ⟨p,p.continuous,p.source,p.target,hp⟩

lemma stableOfEq {x y : M C n} (hx : Projection C x) (hy : Projection C y)
    (h : v hx = v hy) :
    StableProjectionPath C ⟨n,x,hx⟩ ⟨n,y,hy⟩ := by
  apply (D01.Frame.stableIff _ _).mp
  exact Quotient.exact (s:=⟨StableEquivalent C,(projTheory C).equiv⟩) h

lemma padEq {x y : M (U A) n} (he : eps x = eps y) (h : n ≤ k) :
    eps (zeroPad (U A) h x) = eps (zeroPad (U A) h y) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let T := projTheory (U A)
  change eps (T.pad h x) = eps (T.pad h y)
  rw [Theory.pad_add,Theory.pad_add,eps_B,eps_B,he]

lemma stabilize {x y : M C n} (hx : Projection C x) (hy : Projection C y)
    (h : of (v hx) = of (v hy)) :
    ∃ k : ℕ, v (projB hx (po (n:=k))) = v (projB hy (po (n:=k))) := by
  obtain ⟨r,e⟩ := correct h
  obtain ⟨⟨k,t,ht⟩,rfl⟩ := Quot.exists_rep r
  change v hx + v ht = v hy + v ht at e
  refine ⟨k,?_⟩
  rw [vadd hx po,vadd hy po,← complement ht,← add_assoc,← add_assoc,e]

theorem stableConverse : ProjectionNormal.Spec.stableConverse.{u} := by
  intro l D _ n x y hx hy k N h g
  have path : StableProjectionPath (U D)
      ⟨_,_,projB hx (po (n:=k))⟩ ⟨_,_,projB hy (po (n:=k))⟩ :=
    ⟨N,h,h,g⟩
  have e : v (projB hx (po (n:=k))) = v (projB hy (po (n:=k))) :=
    Quot.sound ((D01.Frame.stableIff _ _).mpr path)
  rw [vadd hx po,vadd hy po] at e
  have t := congrArg (of (M:=V (U D))) e
  rw [map_add,map_add] at t
  exact add_right_cancel t

theorem stableEquality : ProjectionNormal.Spec.stableEquality.{u} := by
  intro l D _ n x y hx hy he
  change eps x = eps y at he
  constructor
  · intro h
    obtain ⟨k,e⟩ := stabilize hx hy h
    obtain ⟨N,a,b,g⟩ := stableOfEq (projB hx (po (n:=k))) (projB hy po) e
    refine ⟨k,N,a,?_⟩
    have hB : eps (B x (1 : M (U D) k)) = eps (B y (1 : M (U D) k)) := by
      rw [eps_B,eps_B,he]
    exact fixedPath (padEq hB a) g
  · rintro ⟨k,N,h,f,c,f0,f1,hf⟩
    exact stableConverse l D n x y hx hy k N h ⟨f,c,f0,f1,fun t => (hf t).1⟩

end IndexGeometry.AN10.ProjectionNormal
