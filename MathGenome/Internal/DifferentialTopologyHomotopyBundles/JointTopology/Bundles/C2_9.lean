import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DLinearSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_1

noncomputable section
namespace JointTopology.Bundles.LineEuler
open LineClass LineSpaces Operations P202.Cellular
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
variable {K R X Y : Type} [RCLike K] [CommRing R]
  [TopologicalSpace X] [TopologicalSpace Y] {q : ℤ}

lemma dualRank (V : VBundle K X) (v : V.rank = 1) : V.dual.rank = 1 := by
  change Module.finrank K (V.F →L[K] K) = 1
  rw [← (LinearMap.toContinuousLinearMap : (V.F →ₗ[K] K) ≃ₗ[K] _).finrank_eq,
    Module.finrank_linearMap, Module.finrank_self, mul_one]
  exact v

lemma tensorRank (V W : VBundle K X) (v : V.rank = 1) (w : W.rank = 1) :
    (V.tensor W).rank = 1 := by
  change Module.finrank K (V.dual.F →L[K] W.F) = 1
  rw [← (LinearMap.toContinuousLinearMap : (V.dual.F →ₗ[K] W.F) ≃ₗ[K] _).finrank_eq,
    Module.finrank_linearMap]
  exact (congrArg₂ (· * ·) (dualRank V v) w).trans (one_mul _)

lemma pullSum (f : C(X,Y)) (a b : H R q Y) : pull f (a+b) = pull f a + pull f b :=
  map_add _ _ _

lemma pullNeg (f : C(X,Y)) (a : H R q Y) : pull f (-a) = -pull f a := map_neg _ _

structure Natural (E : Classes K R q) : Prop where
  iso : ∀ {B : Type} [TopologicalSpace B] (V W : VBundle K B)
    (v : V.rank = 1) (w : W.rank = 1), Nonempty (V.Iso W) → E V v = E W w
  baseChange : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (V : VBundle K B) (v : V.rank = 1) (f : C(A,B)),
    E (V.pullback f) v = pull f (E V v)

abbrev onCW (E : Classes K R q) : Classifier K R q := fun V h => E V h

variable {E : Classes K R q} {a : H R q (LineSpaces.Infinite K)} {c : Classifier K R q}

/-- The surjectivity part of universal line classification. -/
def Universal (K : Type) [RCLike K] : Prop :=
  ∃ T : VBundle K (LineSpaces.Infinite K), Taut T ∧ T.rank = 1 ∧
    ∀ {B : Type} [TopologicalSpace B] [CWStructure B] (V : VBundle K B), V.rank = 1 →
      ∃ f : C(B,LineSpaces.Infinite K), Nonempty (V.Iso (T.pullback f))

/-- The injectivity needed from singular weak invariance. -/
def Detected (R : Type) [CommRing R] (q : ℤ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B],
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : CWStructure A) (p : C(A,B)),
      Function.Injective (fun b : H R q B => pull p b)

/-- Classify the dual and use the classifier's exact fibers to identify
the original line with the pullback of the dual universal line. -/
lemma normalization (U : Universal K) (ops : vectorStatement.{0})
    (N : Natural E) (hc : Classifies a @c) (laws : AdditiveLaws @c)
    (test : ∀ (T : VBundle K (LineSpaces.Infinite K)), Taut T → ∀ t : T.rank = 1,
      E T.dual (dualRank T t) = -a) : @onCW K R _ _ q @E = @c := by
  obtain ⟨T,ht,t,u⟩ := U
  funext B _ _ V v
  obtain ⟨d,hd⟩ := (laws V v).2
  obtain ⟨f,i⟩ := u V.dual d
  have eq := (hc.2.2 V.dual d).2.2 T ht f i
  obtain ⟨r,hr⟩ := (laws (T.pullback f) t).2
  have he : c V v = c (T.pullback f).dual r := by
    have h := ((hc.2.2 V.dual d).1 _ t).mpr i
    rw [hr,← h,hd,neg_neg]
  obtain ⟨j,_⟩ := (ops T T f).2.2.2.2.1
  change E V v = _
  rw [N.iso V _ v r (((hc.2.2 V v).1 _ r).mp he),
    ← N.iso (T.dual.pullback f) _ (dualRank T t) r ⟨j⟩, N.baseChange, test T ht t,
    pullNeg, ← eq, hd, neg_neg]

lemma transfer (N : Natural E) (laws : AdditiveLaws (onCW E))
    (D : Detected R q) (ops : vectorStatement.{0}) (V : VBundle K X) (v : V.rank = 1) :
    (∃ d, E V.dual d = -E V v) ∧
    ∀ (W : VBundle K X) (w : W.rank = 1), ∃ t, E (V.tensor W) t = E V v + E W w := by
  obtain ⟨B,t,s,f,inj⟩ := D X
  obtain ⟨add,d,hd⟩ := laws (V.pullback f) v
  constructor
  · refine ⟨dualRank V v,inj ?_⟩
    change pull f _ = pull f _
    rw [← N.baseChange,pullNeg,← N.baseChange,N.iso _ _ _ d ⟨(ops V V f).2.2.2.2.1.choose⟩]
    exact hd
  intro W w
  obtain ⟨r,hr⟩ := add (W.pullback f) w
  refine ⟨tensorRank V W v w, inj ?_⟩
  change pull f _ = pull f _
  rw [← N.baseChange,pullSum,← N.baseChange,← N.baseChange,
    N.iso _ _ _ r ⟨(ops V W f).2.2.2.2.2.choose⟩]
  exact hr


lemma negModTwo (b : H (ZMod 2) q X) : -b = b := by
  rw [← neg_one_smul (ZMod 2) b, show -(1 : ZMod 2) = 1 by decide, one_smul]

/-- The existence of one perfect evaluation on the projective line
makes every evaluation attaining -1 injective. -/
lemma evalDetect {M : Type} [AddCommGroup M] [Module ℤ M]
    (e d : M →ₗ[ℤ] ℤ) (he : Function.Bijective e)
    (a : M) (ha : d a = -1) : Function.Injective d := by
  obtain ⟨b,hb⟩ := he.2 1
  have span (x : M) : x = e x • b := he.1 (by rw [map_zsmul,hb,zsmul_eq_mul,Int.cast_id,mul_one])
  have formula (x : M) : d x = e x * d b := by
    calc
      _ = d (e x • b) := congrArg d (span x)
      _ = _ := by rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
  have hn : d b ≠ 0 := by
    intro h
    rw [formula,h,mul_zero] at ha
    omega
  intro x y h
  rw [formula x,formula y] at h
  exact he.1 (mul_right_cancel₀ hn h)

lemma complexDetect (restriction : complexRestrictionType)
    {a : H ℤ 2 (LineSpaces.Infinite ℂ)}
    {g : P202Specs.SingularChains.homology ℤ ℤ (TopCat.of CP) 2}
    (ha : eval (res ℂ ℤ 2 a) g = -1)
    {b : H ℤ 2 (LineSpaces.Infinite ℂ)}
    (hb : eval (res ℂ ℤ 2 b) g = 1) : b = -a := by
  obtain ⟨r,z,_,hz,_⟩ := restriction
  let ev := fun w => (LinearMap.applyₗ (R := ℤ) w).comp (eval.comp (res ℂ ℤ 2))
  apply evalDetect (ev z) (ev g) (hz.comp r) a ha
  rw [map_neg]
  change eval (res ℂ ℤ 2 b) g = -eval (res ℂ ℤ 2 a) g
  rw [hb,ha,neg_neg]

lemma realDetect (restriction : realRestrictionType)
    {a b : H (ZMod 2) 1 (LineSpaces.Infinite ℝ)}
    (ha : res ℝ (ZMod 2) 1 a ≠ 0) (hb : res ℝ (ZMod 2) 1 b ≠ 0) : b = -a :=
  (restriction.2.unique hb ha).trans (negModTwo a).symm

lemma resDual (ops : vectorStatement.{0}) (N : Natural E)
    (T : VBundle K (LineSpaces.Infinite K)) (t : T.rank = 1) :
    res K R q (E T.dual (dualRank T t)) =
      E (T.pullback (incl K)).dual (dualRank _ t) := by
  change pull (incl K) _ = _
  rw [← N.baseChange]
  exact N.iso _ _ _ _ ⟨(ops T T (incl K)).2.2.2.2.1.choose⟩

lemma realReduction (U : Universal ℝ) (ops : vectorStatement.{0})
    (D : Detected (ZMod 2) 1) (cls : realLinesType) (rs : realRestrictionType)
    {F : Classes ℝ (ZMod 2) 1} (N : Natural F)
    (eu : ∀ {B : Type} [TopologicalSpace B] (V : VBundle ℝ B) (v : V.rank = 1),
      RealEuler V v (F V v))
    (test : ∀ (T : VBundle ℝ (LineSpaces.Infinite ℝ)), Taut T → ∀ t : T.rank = 1,
      F (T.pullback (incl ℝ)).dual (dualRank _ t) ≠ 0) : LineEuler.realType := by
  obtain ⟨w,C,nz,hc,laws⟩ := cls
  have eq := normalization U ops N hc laws (fun T h t =>
    realDetect rs nz ((resDual ops N T t).symm ▸ test T h t))
  have law : AdditiveLaws (onCW F) := eq.symm ▸ laws
  refine ⟨@F,?_,w,nz,?_,law⟩
  · intro B _ V v
    obtain ⟨⟨d,hd⟩,add⟩ := transfer N law D ops V v
    exact ⟨eu V v,⟨d,hd.trans (negModTwo _)⟩,add⟩
  · exact (show Classifies _ (onCW F) from eq.symm ▸ hc)

lemma conjugatePull {V W : VBundle ℂ X} (h : Conjugate V W) (f : C(Y,X)) :
    Conjugate (V.pullback f) (W.pullback f) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨⟨fun y => i.equiv (f y),?_,?_⟩,fun y => hi (f y)⟩
  · exact (inducing_pullbackTotalSpaceEmbedding W.F W.E f).continuous_iff.mpr
      ((Pullback.continuous_proj V.F V.E f).prodMk
        (i.continuous.comp (Pullback.continuous_lift V.F V.E f)))
  · exact (inducing_pullbackTotalSpaceEmbedding V.F V.E f).continuous_iff.mpr
      ((Pullback.continuous_proj W.F W.E f).prodMk
        (i.continuous_inv.comp (Pullback.continuous_lift W.F W.E f)))

lemma complexReduction (U : Universal ℂ) (ops : vectorStatement.{0})
    (D : Detected ℤ 2) (cls : complexLinesType) (rs : complexRestrictionType)
    {F : Classes ℂ ℤ 2} (N : Natural F)
    (eu : ∀ {B : Type} [TopologicalSpace B] (V : VBundle ℂ B) (v : V.rank = 1),
      ComplexEuler V v (F V v))
    (conjLaw : ∀ {B : Type} [TopologicalSpace B] (V W : VBundle ℂ B) (v : V.rank = 1)
      (w : W.rank = 1), Conjugate V W → F W w = -F V v)
    (test : ∀ g, fundamental g → ∀ (T : VBundle ℂ (LineSpaces.Infinite ℂ)), Taut T →
      ∀ t : T.rank = 1, eval (F (T.pullback (incl ℂ)).dual (dualRank _ t)) g = 1) :
    LineEuler.complexType := by
  obtain ⟨a,C,hc,laws,g,hg,ev,_⟩ := cls
  have eq := normalization U ops N hc laws (by
    intro T ht t
    apply complexDetect rs ev
    rw [resDual ops N T t]
    exact test g hg T ht t)
  have law : AdditiveLaws (onCW F) := eq.symm ▸ laws
  refine ⟨@F,?_,a,?_,law,g,hg,ev,fun T ht t => ⟨_,test g hg T ht t⟩⟩
  · intro B _ V v
    obtain ⟨dual,add⟩ := transfer N law D ops V v
    refine ⟨eu V v,dual,?_,add⟩
    intro W w h
    exact conjLaw V W v w h
  · exact (show Classifies _ (onCW F) from eq.symm ▸ hc)

open CategoryTheory P202Specs.CohomologyPairs P202Specs.SingularChains
  P202Specs.UniversalCoefficientsCohomology EulerSpec BOrientationSpec
open Top03Specs.LocalSingular (vertex)
attribute [-instance] AddCommGroup.toIntModule

/-- Specifying the values on simplices determines the ordinary class. -/
lemma Reads.unique {V : VBundle ℝ X} {n : ℕ} {h : V.rank = n}
    {hr : 0 < V.rank} {O : Orientation V}
    {φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ R)}
    {b d : LineClass.H R n X} (hb : Reads V R n h hr O φ b)
    (hd : Reads V R n h hr O φ d) : b = d := by
  subst n
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O hr)
  obtain ⟨z,hz,fz⟩ := hb a ha
  obtain ⟨w,hw,fw⟩ := hd a ha
  have eq : z = w := by
    apply Subtype.ext
    apply (ordinaryCochainsEquiv R R (TopCat.of X) V.rank).injective
    apply (Finsupp.llift R R R _).symm.injective
    exact funext fun s => (fz s).trans (fw s).symm
  apply (cohomologyQuotientEquiv R (ordinaryCochains R R (TopCat.of X)) V.rank).injective
  exact hz.symm.trans ((congrArg Submodule.Quotient.mk eq).trans hw)

/-- The P202 evaluation on an integral cycle agrees with evaluation of
the untwisted Euler representative on its finite singular chain. -/
lemma Reads.evaluate {V : VBundle ℝ X} {n : ℕ} {h : V.rank = n}
    {hr : 0 < V.rank} {O : Orientation V}
    {φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ)}
    {b : LineClass.H ℤ n X} (hb : Reads V ℤ n h hr O φ b)
    (a : ThomSpec.cycles ℤ (EulerSpec.base X) O.system V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler V O hr)
    (z : Algebraic.cycles (ordinaryComplex ℤ ℤ (TopCat.of X)) (V.rank : ℤ)) :
    evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (TopCat.of X)) V.rank
      (h.symm ▸ b : LineClass.H ℤ V.rank X) (cycleClass ℤ _ _ z) =
    Compare.evaluate (TopCat.of X) (ModuleCat.of ℤ ℤ) V.rank
      (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s))
      ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) V.rank).hom z.val) := by
  obtain ⟨w,hw,fw⟩ := hb a ha
  let C := ordinaryComplex ℤ ℤ (TopCat.of X)
  let D := dualChain ℤ ℤ C
  have eq : quotientHomologyEquiv ℤ D V.rank (h.symm ▸ b : LineClass.H ℤ V.rank X) =
      Algebraic.homologyClass D V.rank w := by
    unfold quotientHomologyEquiv
    rw [LinearEquiv.trans_apply]
    change Submodule.Quotient.mk w = (D.sc (V.rank : ℤ)).moduleCatHomologyIso.toLinearEquiv (h.symm ▸ b : LineClass.H ℤ V.rank X) at hw
    erw [← hw]
    rfl
  have read : ordinaryCochainsEquiv ℤ ℤ (TopCat.of X) V.rank w.val =
      Compare.evaluate (TopCat.of X) (ModuleCat.of ℤ ℤ) V.rank
        (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s)) := by
    exact (Finsupp.llift ℤ ℤ ℤ _).eq_symm_apply.mp (funext fun s => (fw s).symm) |>.symm
  rw [← read]
  simp only [P202Specs.UniversalCoefficientsCohomology.evaluation, cycleClass, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  erw [eq]
  change (show C.X V.rank →ₗ[ℤ] ℤ from w.val) z.val =
    (show C.X V.rank →ₗ[ℤ] ℤ from w.val)
      ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) V.rank).toLinearEquiv.symm
        ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) V.rank).toLinearEquiv z.val))
  rw [LinearEquiv.symm_apply_apply]

end JointTopology.Bundles.LineEuler
end
noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory P202Specs.CohomologyPairs P202Specs.SingularChains
  EulerSpec BOrientationSpec LocalSystems
open Top03Specs.LocalSingular (vertex simplexArrow postcompose)
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  {L : System.{0,0,0} ℤ X} {M : System.{0,0,0} ℤ Y}

abbrev ScalarMap (L : System.{0,0,0} ℤ X) (R : Type) [CommRing R] :=
  L ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R)

abbrev CX (R X : Type) [CommRing R] [TopologicalSpace X] :=
  ordinaryCochains R R (TopCat.of X)

def readSimplex (R X : Type) [CommRing R] [TopologicalSpace X] (n : ℕ) :
    (CX R X).X (n : ℤ) ≃ₗ[R] (Simplex (TopCat.of X) n → R) :=
  (ordinaryCochainsEquiv R R (TopCat.of X) n).trans (Finsupp.llift R R R _).symm

variable (φ : ScalarMap L R)

def untwist (n : ℕ) : RelativeCochain (base X) L n →+ (CX R X).X (n : ℤ) where
  toFun b := (readSimplex R X n).symm (fun s => φ.app ⟨vertex s 0⟩ (b.val s))
  map_zero' := by
    apply (readSimplex R X n).injective
    rw [LinearEquiv.apply_symm_apply,map_zero]
    exact funext fun s => map_zero (φ.app ⟨vertex s 0⟩).hom
  map_add' b c := by
    apply (readSimplex R X n).injective
    rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact funext fun s => map_add (φ.app ⟨vertex s 0⟩).hom _ _

lemma untwist_apply (n : ℕ) (b : RelativeCochain (base X) L n) (s : Simplex (TopCat.of X) n) :
    readSimplex R X n (untwist φ n b) s = φ.app ⟨vertex s 0⟩ (b.val s) :=
  congrFun ((readSimplex R X n).apply_symm_apply _) s

lemma untwist_d (n : ℕ) (b : RelativeCochain (base X) L n) :
    (CX R X).d (n : ℤ) ((n+1 : ℕ) : ℤ) (untwist φ n b) =
    untwist φ (n+1) (relativeCoboundary _ _ n b) := by
  apply (readSimplex R X (n+1)).injective
  funext s
  rw [untwist_apply]
  let l : (ordinaryComplex R R (TopCat.of X)).X (n : ℤ) →ₗ[R] R := untwist φ n b
  change l ((ordinaryComplex R R (TopCat.of X)).d _ _
    ((ordinaryNonnegativeIso R R (TopCat.of X) (n+1)).inv (Finsupp.single s 1))) =
    (φ.app ⟨vertex s 0⟩).hom (coboundary L n b.val s)
  rw [P202.CapProducts.ordinary_boundary_inv,P202.SingularChains.boundary_single,
    map_sum,map_sum,Compare.coboundary_eval,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul]
  apply congrArg (fun x : R => (-1 : ℤ)^i.val • x)
  change readSimplex R X n (untwist φ n b) (face i s) = _
  rw [untwist_apply]
  let v := (faceTransport L i s).symm (b.val (face i s))
  have e := ConcreteCategory.congr_hom (φ.naturality (simplexArrow (SimplexCategory.δ i).op s)) v
  change φ.app ⟨vertex (face i s) 0⟩ ((faceTransport L i s) v) = φ.app ⟨vertex s 0⟩ v at e
  unfold v at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e

abbrev Z (R X : Type) [CommRing R] [TopologicalSpace X] (n : ℕ) :=
  ((CX R X).sc (n : ℤ)).g.hom.ker

def untwistCycle (n : ℕ) (a : ThomSpec.cycles ℤ (base X) L n) : Z R X n :=
  ⟨untwist φ n a.val, by
    change (CX R X).d n ((ComplexShape.up ℤ).next n) _ = 0
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ)
      by simp),untwist_d,LinearMap.mem_ker.mp a.property,map_zero]⟩

lemma untwist_eq (n : ℕ) (a b : ThomSpec.cycles ℤ (base X) L n)
    (h : (Submodule.Quotient.mk a : ThomSpec.localH ℤ (base X) L n) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (untwistCycle φ n a) : cohomologyQuotient R (CX R X) n) =
      Submodule.Quotient.mk (untwistCycle φ n b) := by
  have h' := (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ ThomSpec.boundaries ℤ (base X) L n at h'
  apply (Submodule.Quotient.eq _).mpr
  cases n with
  | zero =>
    change a.val - b.val = 0 at h'
    rw [show a = b from Subtype.ext (sub_eq_zero.mp h'),sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨c,hc⟩ := h'
    have aux : ∃ x : (CX R X).X ((ComplexShape.up ℤ).prev ((n+1 : ℕ) : ℤ)),
        (CX R X).d _ ((n+1 : ℕ) : ℤ) x = untwist φ (n+1) a.val - untwist φ (n+1) b.val := by
      rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ)
        by simp)]
      exact ⟨untwist φ n c, by rw [untwist_d,hc,map_sub]⟩
    obtain ⟨x,hx⟩ := aux
    exact ⟨x,Subtype.ext hx⟩

lemma Reads.exists_unique (V : VBundle ℝ X) {n : ℕ} (h : V.rank = n)
    (hr : 0 < V.rank) (O : Orientation V) (ψ : ScalarMap O.system R) :
    ∃! b, Reads V R n h hr O ψ b := by
  subst n
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O hr)
  let e := cohomologyQuotientEquiv R (CX R X) V.rank
  let b := e.symm (Submodule.Quotient.mk (untwistCycle ψ V.rank a))
  have hb : Reads V R V.rank rfl hr O ψ b := by
    intro c hc
    exact ⟨untwistCycle ψ V.rank c,(untwist_eq ψ V.rank c a (hc.trans ha.symm)).trans
      (e.apply_symm_apply _).symm, untwist_apply ψ V.rank c.val⟩
  exact ⟨b,hb,fun _ hd => hd.unique hb⟩

abbrev classOf (n : ℕ) (z : Z R X n) : LineClass.H R n X :=
  (cohomologyQuotientEquiv R (CX R X) n).symm (Submodule.Quotient.mk z)

lemma classOf_π (n : ℕ) (z : Z R X n) :
    (CX R X).homologyπ n (((CX R X).sc n).moduleCatCyclesIso.inv z) = classOf n z :=
  ConcreteCategory.congr_hom ((CX R X).sc n).moduleCatCyclesIso_inv_π z

lemma classOf_pull (n : ℕ) (f : C(X,Y)) (z : Z R X n) (w : Z R Y n)
    (h : ∀ s, readSimplex R X n z.val s =
      readSimplex R Y n w.val (postcompose (TopCat.ofHom f) s)) :
    classOf n z = LineClass.pull f (classOf n w) := by
  let g := (ordinaryCochainFunctor R R).map (TopCat.ofHom f).op
  have he : z.val = g.f n w.val := by
    apply (readSimplex R X n).injective
    funext s
    rw [h]
    symm
    let l : (ordinaryComplex R R (TopCat.of Y)).X (n : ℤ) →ₗ[R] R := w.val
    change l (((ordinaryFunctor R R).map (TopCat.ofHom f)).f n
      ((ordinaryNonnegativeIso R R (TopCat.of X) n).inv (Finsupp.single s 1))) = _
    rw [P202.CapProducts.ordinary_chainMap_inv,P202.SingularChains.chainMap_single]
    rfl
  rw [← classOf_π,← classOf_π]
  change _ = HomologicalComplex.homologyMap g n ((CX R Y).homologyπ n _)
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,ModuleCat.comp_apply]
  apply congrArg
  apply (ModuleCat.mono_iff_injective ((CX R X).iCycles n)).mp inferInstance
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,ModuleCat.comp_apply]
  have hw : (CX R Y).iCycles n (((CX R Y).sc n).moduleCatCyclesIso.inv w) = w.val :=
    ConcreteCategory.congr_hom ((CX R Y).sc n).moduleCatCyclesIso_inv_iCycles w
  rw [hw,← he]
  exact ConcreteCategory.congr_hom ((CX R X).sc n).moduleCatCyclesIso_inv_iCycles z

lemma Reads.eq_class {V : VBundle ℝ X} {n : ℕ} {h : V.rank = n}
    {hr : 0 < V.rank} {O : Orientation V} {ψ : ScalarMap O.system R}
    {b : LineClass.H R n X} (hb : Reads V R n h hr O ψ b)
    (a : ThomSpec.cycles ℤ (base X) O.system V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler V O hr) :
    (h.symm ▸ b : LineClass.H R V.rank X) = classOf V.rank (untwistCycle ψ V.rank a) := by
  obtain ⟨z,hz,fz⟩ := hb a ha
  have eq : z = untwistCycle ψ V.rank a := by
    apply Subtype.ext
    apply (readSimplex R X V.rank).injective
    exact funext fun s => (fz s).trans (untwist_apply ψ V.rank a.val s).symm
  subst z
  exact (cohomologyQuotientEquiv R (CX R X) V.rank).eq_symm_apply.mpr hz.symm

lemma classOf_natural (f : C(X,Y)) (η : L ≅ LocalSystems.pullback (TopCat.ofHom f) M)
    (ψ : ScalarMap M R)
    (he : ∀ x (z : L.obj ⟨x⟩), φ.app ⟨x⟩ z = ψ.app ⟨f x⟩ (η.hom.app ⟨x⟩ z))
    {n m k : ℕ} (hn : n = k) (hm : m = k)
    (a : ThomSpec.cycles ℤ (base X) L n) (b : ThomSpec.cycles ℤ (base Y) M m)
    (ha : a.val.val = cast (congrArg (Cochain (X := TopCat.of X) L) (hm.trans hn.symm))
      (pull (TopCat.ofHom f) (K := M) η.inv m b.val.val))
    (u : LineClass.H R k X) (v : LineClass.H R k Y)
    (hu : (hn.symm ▸ u : LineClass.H R n X) = classOf n (untwistCycle φ n a))
    (hv : (hm.symm ▸ v : LineClass.H R m Y) = classOf m (untwistCycle ψ m b)) :
    u = LineClass.pull f v := by
  subst n m
  change u = _ at hu
  change v = _ at hv
  rw [hu,hv]
  apply classOf_pull
  intro s
  rw [show readSimplex R X k (untwistCycle φ k a).val s = _ from untwist_apply φ k a.val s,
    show readSimplex R Y k (untwistCycle ψ k b).val _ = _ from untwist_apply ψ k b.val _]
  change a.val.val = pull (TopCat.ofHom f) (K := M) η.inv k b.val.val at ha
  rw [ha,he]
  let w := b.val.val (postcompose (TopCat.ofHom f) s)
  exact congrArg (ψ.app ⟨f (vertex s 0)⟩) (ConcreteCategory.congr_hom
    (η.inv_hom_id_app ⟨vertex s 0⟩) w)

lemma Reads.natural (nat : EulerLawsSpec.naturalType.{0,0})
    {V : VBundle ℝ X} {W : VBundle ℝ Y} {O : Orientation V} {D : Orientation W}
    {n : ℕ} {h : V.rank = n} {k : W.rank = n} {hv : 0 < V.rank} {hw : 0 < W.rank}
    {α : ScalarMap O.system R} {β : ScalarMap D.system R}
    {b : LineClass.H R n X} {d : LineClass.H R n Y}
    (hb : Reads V R n h hv O α b) (hd : Reads W R n k hw D β d)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (cont : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (he : ∀ x z, α.app ⟨x⟩ (O.fiber x z) = β.app ⟨f x⟩
      (D.fiber (f x) (ThomClassSpec.homologyMap V W f a (h.trans k.symm) x z))) :
    b = LineClass.pull f d := by
  obtain ⟨η,e,⟨u,v,hu,hv',eq⟩,_⟩ := nat V O W D f a cont (h.trans k.symm) hv R
  refine classOf_natural α f η β ?_ h k u v eq b d (hb.eq_class u hu) (hd.eq_class v hv')
  intro x z
  obtain ⟨w,rfl⟩ := (O.fiber x).surjective z
  rw [e,he]

open P202Specs.LocalOrientation (IsGenerator localPair)
open BundleOrientationSpec

abbrev Reduction (V : VBundle ℝ X) (O : Orientation V) (α : ScalarMap O.system (ZMod 2)) :=
  ∀ x z, IsGenerator ℤ z → α.app ⟨x⟩ (O.fiber x z) = (1 : ZMod 2)

def linearInt {A B : ModuleCat.{0} ℤ} (g : A →+ B) : A ⟶ B :=
  ModuleCat.ofHom {
    toFun := g
    map_add' := g.map_add
    map_smul' := by
      intro r x
      simpa only [Int.cast_id,RingHom.id_apply] using
        (map_intCast_smul g ℤ ℤ r x) }

lemma reduction_exists (modTwo : modTwoType.{0}) (V : VBundle ℝ X) (O : Orientation V) :
    ∃ α, Reduction V O α := by
  obtain ⟨e,h⟩ := modTwo V O
  let α : ScalarMap O.system (ZMod 2) := {
    app x := linearInt ((e.hom.app x).hom.toAddMonoidHom.comp (scalarMap (ZMod 2) (O.system.obj x)))
    naturality := by
      intro x y p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      exact ConcreteCategory.congr_hom (e.hom.naturality p)
        (scalarMap (ZMod 2) (O.system.obj x) v) }
  exact ⟨α,h⟩

lemma hasGen (fib : fiberType.{0}) (V : VBundle ℝ X) (x : X) :
    ∃ z : BOrientationSpec.H V x, IsGenerator ℤ z := by
  let b := (model V).trans (VectorBundle.continuousLinearEquivAt ℝ V.F V.E x).symm
  obtain ⟨z,⟨_,hz⟩,_⟩ := (fib V x).1 b
  exact ⟨z,hz⟩

lemma pushGen {S : Type} [CommRing S] {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module S A] [Module S B]
    (e : A ≃ₗ[S] B) {z : A} (h : IsGenerator S z) : IsGenerator S (e z) := by
  have hh := e.bijective.comp h
  unfold IsGenerator
  rw [show (fun r : S => r • e z) = e ∘ (fun r : S => r • z) from
    funext fun r => (e.map_smul r z).symm]
  exact hh

lemma gen_apply {S A B : Type} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] {y : A} (hy : IsGenerator S y) (u v : A →ₗ[S] B)
    (h : u y = v y) (x : A) : u x = v x := by
  obtain ⟨r,rfl⟩ := hy.2 x
  simp only [map_smul,h]

lemma real_compare (nat : EulerLawsSpec.naturalType.{0,0}) (fib : fiberType.{0})
    {V : VBundle ℝ X} {W : VBundle ℝ Y} {O : Orientation V} {D : Orientation W}
    {h : V.rank = 1} {k : W.rank = 1} {hv : 0 < V.rank} {hw : 0 < W.rank}
    {α : ScalarMap O.system (ZMod 2)} {β : ScalarMap D.system (ZMod 2)}
    {b : LineClass.H (ZMod 2) 1 X} {d : LineClass.H (ZMod 2) 1 Y}
    (hα : Reduction V O α) (hβ : Reduction W D β)
    (hb : Reads V (ZMod 2) 1 h hv O α b) (hd : Reads W (ZMod 2) 1 k hw D β d)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (cont : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total))) :
    b = LineClass.pull f d := by
  obtain ⟨η,_,⟨u,v,hu,hv',eq⟩,_⟩ := nat V O W D f a cont (h.trans k.symm) hv (ZMod 2)
  refine classOf_natural α f η β ?_ h k u v eq b d (hb.eq_class u hu) (hd.eq_class v hv')
  intro x z
  obtain ⟨y,hy⟩ := hasGen fib V x
  have gy := pushGen (O.fiber x) hy
  let t := (η.app ⟨x⟩).toLinearEquiv
  let l : O.system.obj ⟨x⟩ ≃ₗ[ℤ] BOrientationSpec.H W (f x) := t.trans (D.fiber (f x)).symm
  have ht := hβ (f x) _ (pushGen l gy)
  change β.app ⟨f x⟩ (D.fiber (f x) ((D.fiber (f x)).symm (η.hom.app ⟨x⟩ (O.fiber x y)))) = _ at ht
  rw [LinearEquiv.apply_symm_apply] at ht
  exact gen_apply gy (α.app ⟨x⟩).hom
    ((β.app ⟨f x⟩).hom.comp (η.hom.app ⟨x⟩).hom) ((hα x y hy).trans ht.symm) z

lemma pull_identity {q : ℤ} (b : LineClass.H R q X) :
    LineClass.pull (ContinuousMap.id X) b = b := by
  let F := ordinaryCohomologyFunctor R R q
  change F.map (𝟙 (Opposite.op (TopCat.of X))) b = b
  rw [F.map_id]
  rfl

lemma real_family (nat : EulerLawsSpec.naturalType.{0,0})
    (orient : BundleOrientationSpec.existsType.{0}) (modTwo : modTwoType.{0}) :
    ∃ F : Classes ℝ (ZMod 2) 1, Natural F ∧
      ∀ {B : Type} [TopologicalSpace B] (V : VBundle ℝ B) (v : V.rank = 1),
        RealEuler V v (F V v) := by
  have aux {B : Type} [TopologicalSpace B] (V : VBundle ℝ B) (v : V.rank = 1) :
      ∃ b, RealEuler V v b := by
    obtain ⟨O⟩ := orient.1 V
    obtain ⟨α,hα⟩ := reduction_exists modTwo V O
    obtain ⟨b,hb,_⟩ := Reads.exists_unique V v (by omega) O α
    refine ⟨b,?_⟩
    intro D
    obtain ⟨β,hβ⟩ := reduction_exists modTwo V D
    obtain ⟨d,hd,_⟩ := Reads.exists_unique V v (by omega) D β
    have e := real_compare nat orient.2.2 hα hβ hb hd (ContinuousMap.id B)
      (fun _ => ContinuousLinearEquiv.refl ℝ _) continuous_id
    rw [pull_identity] at e
    exact ⟨β,hβ,e.symm ▸ hd⟩
  let F : Classes ℝ (ZMod 2) 1 := fun V v => (aux V v).choose
  have eu {B : Type} [TopologicalSpace B] (V : VBundle ℝ B) (v : V.rank = 1) :
      RealEuler V v (F V v) := (aux V v).choose_spec
  refine ⟨@F,⟨?_,?_⟩,@eu⟩
  · rintro B _ V W v w ⟨i⟩
    obtain ⟨α,hα,hb⟩ := eu V v (orient.1 V).some
    obtain ⟨β,hβ,hd⟩ := eu W w (orient.1 W).some
    exact (real_compare nat orient.2.2 hα hβ hb hd (ContinuousMap.id B)
      (fun x => (i.equiv x).toContinuousLinearEquiv) i.continuous).trans (pull_identity _)
  · intro A B _ _ V v f
    obtain ⟨α,hα,hb⟩ := eu (V.pullback f) v (orient.1 _).some
    obtain ⟨β,hβ,hd⟩ := eu V v (orient.1 V).some
    exact real_compare nat orient.2.2 hα hβ hb hd f
      (fun x => ContinuousLinearEquiv.refl ℝ (V.E (f x)))
      (Pullback.continuous_lift V.F V.E f)
end JointTopology.Bundles.LineEuler
end
noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory BOrientationSpec BundleOrientationSpec LinearSignSpec
open P202Specs.LocalOrientation (IsGenerator)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X]

lemma realRank (V : VBundle ℂ X) (h : V.rank = 1) : V.underlyingReal.rank = 2 := by
  change Module.finrank ℝ V.F = 2
  rw [finrank_real_of_complex, show Module.finrank ℂ V.F = 1 from h,mul_one]

def standardC {n : ℕ} (h : n = 2) : DiskSpec.E n ≃L[ℝ] ℂ := by
  subst n
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv).trans Complex.equivRealProdCLM.symm

lemma standardC_formula {n : ℕ} (h : n = 2) (z : DiskSpec.E n) :
    standardC h z = ∑ i : Fin n, (if i.val = 0 then (z i : ℂ) else (z i : ℂ) * Complex.I) := by
  subst n
  rw [Fin.sum_univ_two]
  exact Complex.equivRealProdCLM_symm_apply (z 0,z 1)

lemma square_sign {n : ℕ} (e : DiskSpec.E n ≃L[ℝ] ℂ)
    (g : DiskSpec.E n ≃L[ℝ] DiskSpec.E n) (c : ℂ) (he : ∀ z, e (g z) = e z * c) :
    sign g = 1 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  let F := e.toLinearEquiv.symm.toLinearMap.comp
    ((LinearMap.mulRight ℝ a).comp e.toLinearEquiv.toLinearMap)
  have hf (z : DiskSpec.E n) : e (F z) = e z * a := e.apply_symm_apply _
  have hg : g.toLinearEquiv.toLinearMap = F.comp F := by
    apply LinearMap.ext
    intro z
    apply e.injective
    change e (g z) = e (F (F z))
    rw [hf,hf,he,← ha,pow_two,mul_assoc]
  have hn := (LinearEquiv.det g.toLinearEquiv).ne_zero
  have hp : 0 < (LinearEquiv.det g.toLinearEquiv).val := by
    apply lt_of_le_of_ne _ (Ne.symm hn)
    rw [LinearEquiv.coe_det,hg,LinearMap.det_comp]
    exact mul_self_nonneg _
  exact ite_eq_left hp

variable (V : VBundle ℂ X) (v : V.rank = 1)
include v in
lemma positive_sign (x : X) {b d : Frame V.underlyingReal x}
    (hb : Positive V x b) (hd : Positive V x d) : sign (b.trans d.symm) = 1 := by
  obtain ⟨w,_,hw⟩ := hb
  obtain ⟨u,hu,he⟩ := hd
  let e := standardC (realRank V v)
  obtain ⟨y,hy⟩ := d.surjective w
  have h : w = e y • u := hy.symm.trans ((he y).trans
    (congrArg (fun c : ℂ => c • u) (standardC_formula _ _).symm))
  apply square_sign e _ (e y)
  intro z
  apply smul_left_injective ℂ hu
  have eq (t : DiskSpec.E V.underlyingReal.rank) : e t • u = d t := by
    rw [he,← standardC_formula (realRank V v)]
  dsimp only
  rw [eq,ContinuousLinearEquiv.trans_apply,d.apply_symm_apply,hw,← standardC_formula (realRank V v),h,
    mul_smul]

def modelC (v : V.rank = 1) : DiskSpec.E V.underlyingReal.rank ≃L[ℝ] V.underlyingReal.F :=
  let e := (LinearEquiv.ofFinrankEq ℂ V.F (show Module.finrank ℂ ℂ = Module.finrank ℂ V.F
    from (Module.finrank_self ℂ).trans v.symm)).toContinuousLinearEquiv
  (standardC (realRank V v)).trans (e.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

def chartC (x : X) : Chart V.underlyingReal :=
  ⟨trivializationAt V.underlyingReal.F V.underlyingReal.E x, inferInstance⟩

def localC (v : V.rank = 1) (x y : X) (h : y ∈ (chartC V x).val.baseSet) :
    Frame V.underlyingReal y :=
  letI := (chartC V x).property
  (modelC V v).trans ((chartC V x).val.continuousLinearEquivAt ℝ y h).symm

include v in
lemma localC_pos (x y : X) (h : y ∈ (chartC V x).val.baseSet) :
    Positive V y (localC V v x y h) := by
  let e := (LinearEquiv.ofFinrankEq ℂ V.F (show Module.finrank ℂ ℂ = Module.finrank ℂ V.F
    from (Module.finrank_self ℂ).trans v.symm)).toContinuousLinearEquiv
  let i := e.trans ((trivializationAt V.F V.E x).continuousLinearEquivAt ℂ y h).symm
  refine ⟨i 1,i.map_ne_zero_iff.mpr one_ne_zero,fun z => ?_⟩
  change i (standardC (realRank V v) z) = _
  rw [← standardC_formula (realRank V v),← map_smul,smul_eq_mul,mul_one]

include v in
lemma complexChoices (orient : BundleOrientationSpec.existsType.{0}) :
    ∃ a : ∀ x, H V.underlyingReal x, LocalChoice V.underlyingReal a ∧
      (∀ x, IsGenerator ℤ (a x)) ∧
      ∀ x (b : Frame V.underlyingReal x), Positive V x b → ∀ z, Oriented ℤ b 1 z → z = a x := by
  let f := fun x => localC V v x x (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  choose a ha using fun x => ((orient.2.2 V.underlyingReal x).1 (f x)).exists
  have eq (x : X) (b : Frame V.underlyingReal x) (hb : Positive V x b)
      (z : H V.underlyingReal x) (hz : Oriented ℤ b 1 z) : z = a x := by
    have he := orient.2.1 _ x b (f x) z (a x) hz (ha x).1
    rw [positive_sign V v x hb (localC_pos V v x x _),one_smul] at he
    exact he
  refine ⟨a,?_,fun x => (ha x).2,eq⟩
  intro x
  let j := chartC V x
  let g := (modelC V v).trans (model V.underlyingReal).symm
  have hu : ∃ s : ℤˣ, s.val = sign g := by
    unfold sign
    split
    · exact ⟨1,rfl⟩
    · exact ⟨-1,rfl⟩
  obtain ⟨s,hs⟩ := hu
  refine ⟨j,j.val.baseSet,j.val.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,
    Set.Subset.rfl,s,?_⟩
  intro y hy
  let b := frame V.underlyingReal j y hy
  let d := localC V v x y hy
  obtain ⟨z,⟨hz,_⟩,_⟩ := (orient.2.2 _ y).1 b
  obtain ⟨w,⟨hw,_⟩,_⟩ := (orient.2.2 _ y).1 d
  refine ⟨z,hz,?_⟩
  have e : d.trans b.symm = g := by
    let := j.property
    apply ContinuousLinearEquiv.ext
    funext t
    let l := j.val.continuousLinearEquivAt ℝ y hy
    exact congrArg (model V.underlyingReal).symm (l.apply_symm_apply (modelC V v t))
  rw [← eq y d (localC_pos V v x y hy) w hw,hs,← e]
  exact orient.2.1 _ y d b w z hw hz

include v in
lemma complexScalar (orient : BundleOrientationSpec.existsType.{0})
    (triv : orientationType.{0}) (O : Orientation V.underlyingReal) :
    ∃ φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ),
      ∀ x b, Positive V x b → ∀ a, Oriented ℤ b 1 a →
        φ.app ⟨x⟩ (O.fiber x a) = (1 : ℤ) := by
  obtain ⟨a,loc,_,eq⟩ := complexChoices V v orient
  obtain ⟨_,e,he⟩ := triv V.underlyingReal O a loc
  refine ⟨e.inv,?_⟩
  intro x b hb z hz
  rw [eq x b hb z hz,← he]
  exact ConcreteCategory.congr_hom (e.hom_inv_id_app ⟨x⟩) (1 : ℤ)

end JointTopology.Bundles.LineEuler
end

noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory BOrientationSpec BundleOrientationSpec LinearSignSpec
open P202Specs.LocalOrientation (IsGenerator localPair)
open P202Specs.RelativeSingularChains
open EulerSpec
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def scalarC (r : Bool) : ℂ ≃L[ℝ] ℂ :=
  if r then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

def parityC (r : Bool) : ℤ := if r then -1 else 1

lemma sign_coordinate {n : ℕ} (h : n = 2) (r : Bool) :
    sign (((standardC h).trans (scalarC r)).trans (standardC h).symm) = parityC r := by
  let e := (standardC h).symm.toLinearEquiv
  have hd : LinearEquiv.det (((standardC h).trans (scalarC r)).trans
      (standardC h).symm).toLinearEquiv = (scalarC r).toLinearEquiv.det :=
    LinearEquiv.det_conj (scalarC r).toLinearEquiv e
  unfold sign
  rw [hd]
  cases r
  · change (if 0 < (LinearEquiv.det (LinearEquiv.refl ℝ ℂ)).val then (1 : ℤ) else -1) = 1
    simp
  · change (if 0 < (LinearEquiv.det Complex.conjAe.toLinearEquiv).val then (1 : ℤ) else -1) = -1
    simp

def pushedFrame {n m : ℕ} {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace B] [AddCommGroup B] [Module ℝ B] (h : n = 2) (k : m = 2)
    (r : Bool) (b : DiskSpec.E n ≃L[ℝ] A) (a : A ≃L[ℝ] B) : DiskSpec.E m ≃L[ℝ] B :=
  (((standardC k).trans (scalarC r).symm).trans (standardC h).symm).trans (b.trans a)

lemma push_value {n m : ℕ} {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace B] [AddCommGroup B] [Module ℝ B] (h : n = 2) (k : m = 2)
    (r : Bool) (b : DiskSpec.E n ≃L[ℝ] A) (a : A ≃L[ℝ] B)
    (z : relativeHomology ℤ ℤ (localPair A 0) n) (w : relativeHomology ℤ ℤ (localPair B 0) m)
    (hz : Oriented ℤ b 1 z) (hw : Oriented ℤ (pushedFrame h k r b a) 1 w) :
    cast (congrArg (fun j : ℕ => ↥(relativeHomology ℤ ℤ (localPair B 0) j)) (h.trans k.symm))
      ((relativeHomologyFunctor ℤ ℤ n).map (induced a) z) = parityC r • w := by
  subst n m
  have he : (b.trans a).trans (pushedFrame rfl rfl r b a).symm =
      ((standardC rfl).trans (scalarC r)).trans (standardC rfl).symm := by
    apply ContinuousLinearEquiv.ext
    funext t
    apply (pushedFrame rfl rfl r b a).injective
    simp [pushedFrame]
  have act := DLinearSign.action ℤ _ _ _ b _ a 1 1 z w hz hw
  rw [he,sign_coordinate,Units.val_one,one_mul,one_mul] at act
  exact act

abbrev Semi (V : VBundle ℂ X) (W : VBundle ℂ Y) (f : C(X,Y))
    (a : ∀ x, V.underlyingReal.E x ≃L[ℝ] W.underlyingReal.E (f x)) (r : Bool) :=
  ∀ x (c : ℂ) (v : V.E x), a x (c • v) =
    (fun w : W.E (f x) => scalarC r c • w) (a x v)

lemma push_positive {V : VBundle ℂ X} {W : VBundle ℂ Y} {f : C(X,Y)}
    {a : ∀ x, V.underlyingReal.E x ≃L[ℝ] W.underlyingReal.E (f x)} {r : Bool}
    (ha : Semi V W f a r) (h : V.underlyingReal.rank = 2) (k : W.underlyingReal.rank = 2)
    (x : X) (b : Frame V.underlyingReal x) (hb : Positive V x b) :
    Positive W (f x) (pushedFrame h k r b (a x)) := by
  obtain ⟨z,hz,hb⟩ := hb
  refine ⟨a x z,(a x).map_ne_zero_iff.mpr hz,?_⟩
  intro t
  simp only [pushedFrame,ContinuousLinearEquiv.trans_apply,hb,← standardC_formula h,
    ← standardC_formula k,ContinuousLinearEquiv.apply_symm_apply,ha]

lemma Reads.neg {V : VBundle ℝ X} {n : ℕ} {h : V.rank = n}
    {hr : 0 < V.rank} {O : Orientation V} {ψ : ScalarMap O.system ℤ}
    {b : LineClass.H ℤ n X} (hb : Reads V ℤ n h hr O ψ b) :
    Reads V ℤ n h hr O (-ψ) (-b) := by
  subst n
  intro a ha
  obtain ⟨z,hz,fz⟩ := hb a ha
  refine ⟨-z,?_,?_⟩
  · change _ = P202Specs.CohomologyPairs.cohomologyQuotientEquiv ℤ (CX ℤ X) V.rank (-b)
    rw [map_neg,← hz]
    rfl
  intro s
  change readSimplex ℤ X V.rank (-z.val) s = _
  rw [map_neg,Pi.neg_apply]
  exact congrArg Neg.neg (fz s)

abbrev Respect (V : VBundle ℂ X) (O : Orientation V.underlyingReal)
    (α : ScalarMap O.system ℤ) (r : Bool) : Prop :=
  ∀ x b, Positive V x b → ∀ z, Oriented ℤ b 1 z →
    α.app ⟨x⟩ (O.fiber x z) = parityC r

lemma complex_compare (nat : EulerLawsSpec.naturalType.{0,0}) (fib : fiberType.{0})
    {V : VBundle ℂ X} {W : VBundle ℂ Y}
    {O : Orientation V.underlyingReal} {D : Orientation W.underlyingReal}
    {h : V.underlyingReal.rank = 2} {k : W.underlyingReal.rank = 2}
    {hv : 0 < V.underlyingReal.rank} {hw : 0 < W.underlyingReal.rank}
    {α : ScalarMap O.system ℤ} {β : ScalarMap D.system ℤ}
    {b : LineClass.H ℤ 2 X} {d : LineClass.H ℤ 2 Y} {r : Bool}
    (v : V.rank = 1) (hα : Respect V O α false) (hβ : Respect W D β r)
    (hb : Reads V.underlyingReal ℤ 2 h hv O α b)
    (hd : Reads W.underlyingReal ℤ 2 k hw D β d)
    (f : C(X,Y)) (a : ∀ x, V.underlyingReal.E x ≃L[ℝ] W.underlyingReal.E (f x))
    (ha : Semi V W f a r)
    (cont : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total))) :
    b = LineClass.pull f d := by
  obtain ⟨η,e,⟨u,t,hu,ht,eq⟩,_⟩ := nat V.underlyingReal O W.underlyingReal D f a cont
    (h.trans k.symm) hv ℤ
  refine classOf_natural α f η β ?_ h k u t eq b d (hb.eq_class u hu) (hd.eq_class t ht)
  intro x z
  let c := localC V v x x (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hc : Positive V x c := localC_pos V v _ _ _
  let j := pushedFrame h k r c (a x)
  have hj : Positive W (f x) j := push_positive ha h k x c hc
  obtain ⟨y,⟨hy,gy⟩,_⟩ := (fib _ x).1 c
  obtain ⟨w,⟨hw',_⟩,_⟩ := (fib _ (f x)).1 j
  apply gen_apply (pushGen (O.fiber x) gy) (α.app ⟨x⟩).hom
    ((β.app ⟨f x⟩).hom.comp (η.hom.app ⟨x⟩).hom) _ z
  change α.app ⟨x⟩ (O.fiber x y) = β.app ⟨f x⟩ (η.hom.app ⟨x⟩ (O.fiber x y))
  have hp : ThomClassSpec.homologyMap V.underlyingReal W.underlyingReal f a (h.trans k.symm)
      x y = parityC r • w := push_value h k r c (a x) y w hy hw'
  rw [hα x c hc y hy,e,hp]
  cases r
  · simp only [parityC,Bool.false_eq_true,↓reduceIte,one_smul]
    exact (hβ _ j hj w hw').symm
  · change (1 : ℤ) = (β.app ⟨f x⟩).hom (D.fiber (f x) ((-1 : ℤ) • w))
    rw [neg_one_zsmul,map_neg,map_neg]
    exact (neg_neg (1 : ℤ)).symm.trans (congrArg Neg.neg (hβ _ j hj w hw').symm)

def realEquiv {V : VBundle ℂ X} {W : VBundle ℂ Y} {x : X} {y : Y}
    (i : V.E x ≃ₗ[ℂ] W.E y) : V.underlyingReal.E x ≃L[ℝ] W.underlyingReal.E y :=
  let e : V.underlyingReal.E x ≃ₗ[ℝ] W.underlyingReal.E y := i.restrictScalars ℝ
  e.toContinuousLinearEquiv

lemma complex_family (nat : EulerLawsSpec.naturalType.{0,0})
    (orient : BundleOrientationSpec.existsType.{0}) (triv : orientationType.{0}) :
    ∃ F : Classes ℂ ℤ 2, Natural F ∧
      ∀ {B : Type} [TopologicalSpace B] (V : VBundle ℂ B) (v : V.rank = 1),
        ComplexEuler V v (F V v) := by
  have aux {B : Type} [TopologicalSpace B] (V : VBundle ℂ B) (v : V.rank = 1) :
      ∃ b, ComplexEuler V v b := by
    have h := realRank V v
    obtain ⟨O⟩ := orient.1 V.underlyingReal
    obtain ⟨α,hα⟩ := complexScalar V v orient triv O
    obtain ⟨b,hb,_⟩ := Reads.exists_unique _ h (by omega) O α
    refine ⟨b,h,?_⟩
    intro D
    obtain ⟨β,hβ⟩ := complexScalar V v orient triv D
    obtain ⟨d,hd,_⟩ := Reads.exists_unique _ h (by omega) D β
    have e := complex_compare nat orient.2.2 (W := V) (r := false) v hα hβ hb hd
      (ContinuousMap.id B) (fun _ => ContinuousLinearEquiv.refl ℝ _)
      (fun _ _ _ => rfl) continuous_id
    rw [pull_identity] at e
    exact ⟨β,hβ,e.symm ▸ hd⟩
  let F : Classes ℂ ℤ 2 := fun V v => (aux V v).choose
  have eu {B : Type} [TopologicalSpace B] (V : VBundle ℂ B) (v : V.rank = 1) :
      ComplexEuler V v (F V v) := (aux V v).choose_spec
  refine ⟨@F,⟨?_,?_⟩,@eu⟩
  · rintro B _ V W v w ⟨i⟩
    obtain ⟨α,hα,hb⟩ := (eu V v).choose_spec (orient.1 _).some
    obtain ⟨β,hβ,hd⟩ := (eu W w).choose_spec (orient.1 _).some
    exact (complex_compare nat orient.2.2 (W := W) (r := false) v hα hβ hb hd
      (ContinuousMap.id B) (fun x => realEquiv (V := V) (W := W) (i.equiv x))
      (fun x c z => map_smul (i.equiv x) c z) i.continuous).trans (pull_identity _)
  · intro A B _ _ V v f
    obtain ⟨α,hα,hb⟩ := (eu (V.pullback f) v).choose_spec (orient.1 _).some
    obtain ⟨β,hβ,hd⟩ := (eu V v).choose_spec (orient.1 _).some
    exact complex_compare nat orient.2.2 (V := V.pullback f) (W := V) (r := false)
      v hα hβ hb hd f (fun x => ContinuousLinearEquiv.refl ℝ (V.underlyingReal.E (f x)))
      (fun _ _ _ => rfl) (Pullback.continuous_lift V.F V.E f)

lemma conjugate_euler (nat : EulerLawsSpec.naturalType.{0,0})
    (orient : BundleOrientationSpec.existsType.{0}) {V W : VBundle ℂ X}
    {v : V.rank = 1} {w : W.rank = 1} {b d : LineClass.H ℤ 2 X}
    (hb : ComplexEuler V v b) (hd : ComplexEuler W w d)
    (hc : Conjugate V W) : d = -b := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨α,hα,hu⟩ := hb.choose_spec (orient.1 _).some
  obtain ⟨β,hβ,ht⟩ := hd.choose_spec (orient.1 _).some
  have hneg : Respect W (orient.1 _).some (-β) true := by
    intro x j hj z hz
    exact congrArg Neg.neg (hβ x j hj z hz)
  have eq := complex_compare nat orient.2.2 v hα hneg hu ht.neg (ContinuousMap.id X)
    (fun x => (i.equiv x).toContinuousLinearEquiv) hi i.continuous
  rw [pull_identity] at eq
  exact neg_eq_iff_eq_neg.mp eq.symm

end JointTopology.Bundles.LineEuler
end
noncomputable section
namespace JointTopology.Bundles.LineEuler
open LineClass LineSpaces Frames Grass FrameEquivalence Projective
open Specs.Geo0702.Core.Principal Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {K : Type} [RCLike K]

/-- A fiberwise identification of the associated line with the concrete
subspace of sequences, continuous in each coordinate. -/
structure InSpan {B : Type} [TopologicalSpace B] (T : VBundle K B)
    (U : B → Submodule K (ℕ → K)) where
  lin : ∀ x, T.E x ≃ₗ[K] U x
  cont : ∀ j : ℕ, Continuous (fun t : T.Total => (lin t.1 t.2).val j)

lemma spanRepresentation (corr : FrameEquivalence.statement)
    (cols : Continuous (columns : Stiefel K 1 ⊤ → _))
    (T : VBundle K (LineSpaces.Infinite K)) (ht : Taut T) :
    Nonempty (InSpan T (fun p => p.space)) := by
  obtain ⟨B,hp,ha,m,⟨L⟩⟩ := ht
  obtain ⟨e,he⟩ := (((corr K).1 1).2.2 rfl L).1
  let ρ := (isometryGroup K 1).subtype
  let F : AssociatedTotal B (standardPerm ρ) → (ℕ → K) :=
    Quotient.lift (s := associatedSetoid B (standardPerm ρ))
      (fun t => t.1.eval t.2) (by
        rintro ⟨p,v⟩ ⟨q,w⟩ ⟨g,h,k⟩
        change q = B.action.act p g at h
        change w = ρ g⁻¹ v at k
        subst q w
        change p.eval v = (B.action.act p g).eval (ρ g⁻¹ v)
        rw [ha,map_inv]
        exact congrArg p.eval ((ρ g).apply_symm_apply v).symm)
  have cf (j : ℕ) : Continuous (fun t => F t j) := by
    apply (isQuotientMap_quotient_mk' (s := associatedSetoid B (standardPerm ρ))).continuous_iff.mpr
    let G := fun t : Stiefel K 1 ⊤ × Std K 1 => t.2 0 * columns t.1 0 j
    have cg : Continuous G := ((continuous_apply 0).comp continuous_snd).mul
      ((continuous_apply j).comp ((continuous_apply 0).comp (cols.comp continuous_fst)))
    apply cg.congr
    intro t
    change (t.2 0 • columns t.1 0) j = t.1.eval t.2 j
    rw [columns,← map_smul,show t.2 0 • (Pi.single 0 1 : Std K 1) = t.2 from by
      funext i; fin_cases i; simp]
  have point (x : LineSpaces.Infinite K) :
      ∃ l : T.E x ≃ₗ[K] x.space, ∀ z, (l z).val = F (e.symm ⟨x,z⟩) := by
    obtain ⟨p,ep⟩ := x.represented
    have h : B.proj p = x := by
      rw [hp]
      cases x; simp only [spanMap,Plane.mk.injEq]; exact ep
    obtain ⟨l,hl,_⟩ := L.linear x p h
    let a := (LinearEquiv.ofInjective p.eval p.inj).trans (LinearEquiv.ofEq _ _ ep)
    refine ⟨l.symm.trans a,?_⟩
    intro z
    obtain ⟨v,rfl⟩ := l.surjective z
    rw [LinearEquiv.trans_apply,l.symm_apply_apply,← hl,← he,e.symm_apply_apply]
    rfl
  choose l hl using point
  refine ⟨⟨l,fun j => ?_⟩⟩
  exact ((cf j).comp e.symm.continuous).congr fun t => congrFun (hl t.1 t.2).symm j

def restrictSpan {T : VBundle K (LineSpaces.Infinite K)} (h : InSpan T (fun p => p.space)) :
    InSpan (T.pullback (incl K)) (fun p => p.space) where
  lin x := h.lin (incl K x)
  cont j := (h.cont j).comp (Pullback.continuous_lift T.F T.E (incl K))

variable (V : VBundle K (Lines K 1)) (u : InSpan V (fun p => p.space))

def dualEquiv (p : Lines K 1) : V.dual.E p ≃ₗ[K] (p.space →ₗ[K] K) :=
  (LinearMap.toContinuousLinearMap : (V.E p →ₗ[K] K) ≃ₗ[K] _).symm.trans
    ((u.lin p).arrowCongr (LinearEquiv.refl K K))

def functional (i : Fin 2) (p : Lines K 1) (t : K) : V.dual.E p :=
  (dualEquiv V u p).symm (t • ((LinearMap.proj i.val).comp p.space.subtype))

lemma functional_apply (i : Fin 2) (p : Lines K 1) (t : K) (v : V.E p) :
    (show V.E p →L[K] K from functional V u i p t) v = t * (u.lin p v).val i.val := rfl

lemma functional_lin (i : Fin 2) (p : Lines K 1) (t : K) :
    functional V u i p t = t • functional V u i p 1 := by
  unfold functional
  rw [one_smul,map_smul]

/-- Section criterion for the topology of a Hom bundle, specialized to duals. -/
def DualContinuity (K : Type) [RCLike K] : Prop :=
  ∀ (V : VBundle K (Lines K 1)) (l : ∀ z : Lines K 1 × K, V.E z.1 →L[K] K),
    (∀ z : Lines K 1 × K, ∀ v : ∀ t : Lines K 1 × K, V.E t.1,
      ContinuousAt (fun t => (⟨t.1,v t⟩ : V.Total)) z →
      ContinuousAt (fun t => (⟨t.1,l t (v t)⟩ : (VBundle.scalar K (Lines K 1)).Total)) z) →
    Continuous (fun t : Lines K 1 × K => (⟨t.1,l t⟩ : V.dual.Total))

lemma functional_cont (crit : DualContinuity K) (i : Fin 2) :
    Continuous (fun z : Lines K 1 × K => (⟨z.1, functional V u i z.1 z.2⟩ : V.dual.Total)) := by
  apply crit V (fun z => functional V u i z.1 z.2)
  intro z v hv
  have h := continuousAt_snd.mul ((u.cont i.val).continuousAt.comp hv)
  exact (Bundle.Trivial.homeomorphProd (Lines K 1) K).symm.continuous.continuousAt.comp
    (continuousAt_fst.prodMk_nhds h)

open LineValueSpec
def dualReal (V : VBundle ℝ (Lines ℝ 1)) (u : InSpan V (fun p => p.space))
    (crit : DualContinuity ℝ) : Dual V.dual where
  identify p := (dualEquiv V u p).toAddEquiv
  scalar p t v := map_smul (dualEquiv V u p) t v
  coord := functional V u
  formula i p t v := by
    change dualEquiv V u p ((dualEquiv V u p).symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  cont := functional_cont V u crit

def dualComplex (V : VBundle ℂ (Lines ℂ 1)) (u : InSpan V (fun p => p.space))
    (crit : DualContinuity ℂ) : Dual V.dual.underlyingReal where
  identify p := (dualEquiv V u p).toAddEquiv
  scalar p t v := (show ∀ z : V.dual.E p, dualEquiv V u p ((t : ℂ) • z) = (t : ℂ) • dualEquiv V u p z from fun z => map_smul _ _ _) v
  coord := functional V u
  formula i p t v := by
    change dualEquiv V u p ((dualEquiv V u p).symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  cont := functional_cont V u crit

lemma pivot_ne (p : Lines K 1)
    (hp : p.space = Submodule.span K {pad (n := 1) (affineVector 0)}) :
    functional V u 0 p 1 ≠ 0 := by
  intro e
  let z : p.space := ⟨pad (n := 1) (affineVector 0),by rw [hp]; exact Submodule.subset_span rfl⟩
  have h := congrArg (dualEquiv V u p) e
  unfold functional at h
  rw [LinearEquiv.apply_symm_apply,map_zero] at h
  have hz := DFunLike.congr_fun h z
  change (1 : K) * 1 = 0 at hz
  exact one_ne_zero ((one_mul _).symm.trans hz)

def pivotFrame (v : V.rank = 1) (p : Lines K 1)
    (hp : p.space = Submodule.span K {pad (n := 1) (affineVector 0)}) :
    K ≃L[K] V.dual.E p :=
  (LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.toSpanSingleton K _ (functional V u 0 p 1))
    (fun _ _ h => smul_left_injective K (pivot_ne V u p hp) h)
    ((Module.finrank_self K).trans ((VectorBundle.finrank_eq K V.dual.F V.dual.E p).trans
      (dualRank V v)).symm)).toContinuousLinearEquiv

lemma pivotFrame_apply (v : V.rank = 1) (p : Lines K 1)
    (hp : p.space = Submodule.span K {pad (n := 1) (affineVector 0)}) (t : K) :
    pivotFrame V u v p hp t = functional V u 0 p t := (functional_lin V u 0 p t).symm
end JointTopology.Bundles.LineEuler
end
noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory P202Specs.SingularChains P202Specs.CohomologyPairs
  P202Specs.UniversalCoefficientsCohomology EulerSpec BOrientationSpec
open Top03Specs.LocalSingular (vertex)
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X R : Type} [TopologicalSpace X] [CommRing R]

abbrev intEval (n : ℕ) (l : (CX R X).X (n : ℤ)) :=
  Compare.evaluate (TopCat.of X) (ModuleCat.of ℤ R) n (readSimplex R X n l)

lemma intEval_d (n : ℕ) (l : (CX R X).X (n : ℤ))
    (c : Chains ℤ (TopCat.of X) (n+1)) :
    intEval (R := R) (X := X) (n+1) ((CX R X).d n ((n+1 : ℕ) : ℤ) l) c =
      intEval (R := R) (X := X) n l (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of X) n c) := by
  let B := TopCat.of X
  let M := ModuleCat.of ℤ R
  let K := LocalSystems.constant B M
  have he : readSimplex R X (n+1) ((CX R X).d n ((n+1 : ℕ) : ℤ) l) =
      LocalSystems.coboundary K n (readSimplex R X n l) := by
    funext s
    rw [Compare.coboundary_eval]
    let a : (ordinaryComplex R R B).X (n : ℤ) →ₗ[R] R := l
    change a ((ordinaryComplex R R B).d _ _
      ((ordinaryNonnegativeIso R R B (n+1)).inv (Finsupp.single s 1))) = _
    rw [P202.CapProducts.ordinary_boundary_inv,P202.SingularChains.boundary_single,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul]
    rfl
  unfold intEval
  rw [he]
  exact ((Compare.constants M n).1 B).2.2.2 _ c

abbrev integralCycle (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ((ordinaryComplex ℤ ℤ (TopCat.of X)).sc (n : ℤ)).g.hom.ker

def chainOf (n : ℕ) (z : integralCycle X n) : Chains ℤ (TopCat.of X) n :=
  (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).hom z.val

lemma zero_on_cycle (n : ℕ) (l : Z R X (n+1))
    (hl : (Submodule.Quotient.mk l : cohomologyQuotient R (CX R X) (n+1 : ℕ)) = 0)
    (z : integralCycle X (n+1)) :
    intEval (R := R) (X := X) (n+1) l.val (chainOf (n+1) z) = 0 := by
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hl
  let B := TopCat.of X
  have dz : P202Specs.SingularChains.boundary ℤ ℤ B n (chainOf (n+1) z) = 0 := by
    have hh := LinearMap.mem_ker.mp z.property
    change (ordinaryComplex ℤ ℤ B).d _ ((ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ)) z.val = 0 at hh
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) n by simp)] at hh
    rw [chainOf,← P202.CapProducts.ordinary_boundary_hom,hh,map_zero]
  have hu' : (CX R X).d _ ((n+1 : ℕ) : ℤ) u = l.val := congrArg Subtype.val hu
  rw [← hu']
  revert hu'
  clear hu
  revert u
  change ∀ u : (CX R X).X ((ComplexShape.up ℤ).prev ((n+1 : ℕ) : ℤ)), _ → _
  rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ)
    by simp)]
  intro u _
  rw [intEval_d,dz,map_zero]

lemma Reads.nonzero {V : VBundle ℝ X} {n : ℕ} {h : V.rank = n}
    {hr : 0 < V.rank} {O : Orientation V} {ψ : ScalarMap O.system R}
    {b : LineClass.H R n X} (hb : Reads V R n h hr O ψ b)
    (a : ThomSpec.cycles ℤ (base X) O.system V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler V O hr)
    (z : integralCycle X V.rank)
    (hne : Compare.evaluate (TopCat.of X) (ModuleCat.of ℤ R) V.rank
      (fun s => ψ.app ⟨vertex s 0⟩ (a.val.val s)) (chainOf V.rank z) ≠ 0) : b ≠ 0 := by
  subst n
  intro hzero
  subst b
  obtain ⟨l,hl,e⟩ := hb a ha
  change _ = cohomologyQuotientEquiv R (CX R X) V.rank 0 at hl
  rw [map_zero] at hl
  apply hne
  rw [← (show readSimplex R X V.rank l.val = _ from funext e)]
  suffices ∀ (m : ℕ), 0 < m → ∀ (w : Z R X m),
      (Submodule.Quotient.mk w : cohomologyQuotient R (CX R X) m) = 0 →
      ∀ y : integralCycle X m, intEval (R := R) (X := X) m w.val (chainOf m y) = 0 from
    this _ hr l hl z
  rintro (_|m) hm
  · omega
  · exact zero_on_cycle m

open P202Specs.RelativeSingularChains BundleOrientationSpec

lemma ordinary_cycleClass (n : ℕ) (z : integralCycle X n) :
    cycleClass ℤ (ordinaryComplex ℤ ℤ (TopCat.of X)) n z =
      cycleValue (ordinaryComplex ℤ ℤ (TopCat.of X)) n z := by
  apply (quotientHomologyEquiv ℤ (ordinaryComplex ℤ ℤ (TopCat.of X)) n).injective
  unfold cycleClass
  rw [LinearEquiv.apply_symm_apply]
  unfold quotientHomologyEquiv cycleValue
  erw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

def projectCycle (n : ℕ) (z : integralCycle X n) :=
  ThomClass.kerMap (projection (ordinaryFunctor ℤ ℤ) (base X)) n z

lemma projectCycle_coords (n : ℕ) (z : integralCycle X n) :
    coords (base X) n (projectCycle n z).val = Submodule.Quotient.mk (chainOf n z) := by
  refine Eq.trans ?_ (BundleOrientation.coords_project (base X) n (chainOf n z))
  unfold projectCycle ThomClass.kerMap BundleOrientation.project chainOf
  dsimp only
  rw [Iso.hom_inv_id_apply]

abbrev localization (x : X) (n : ℕ) :=
  HomologicalComplex.homologyMap (projection (ordinaryFunctor ℤ ℤ)
    (P202Specs.LocalOrientation.localPair X x)) (n : ℤ)

open Projective LineValueSpec
lemma projectCycle_local {K : Type} [RCLike K] (p : Lines K 1) (n : ℕ)
    (z : integralCycle (Lines K 1) n) :
    (relativeHomologyFunctor ℤ ℤ n).map (localize p)
      (cycleValue _ (n : ℤ) (projectCycle n z)) =
    localization p n (cycleClass ℤ (ordinaryComplex ℤ ℤ (TopCat.of (Lines K 1))) n z) := by
  rw [ordinary_cycleClass,projectCycle,← ThomClass.kerMap_class]
  change HomologicalComplex.homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) (localize p)) _
    (HomologicalComplex.homologyMap (projection (ordinaryFunctor ℤ ℤ) (base (Lines K 1))) n (cycleValue _ (n : ℤ) z)) = _
  rw [← ModuleCat.comp_apply,← HomologicalComplex.homologyMap_comp,
    projection_map]
  have e : (localize p).map = 𝟙 _ := rfl
  erw [e,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

end JointTopology.Bundles.LineEuler
end

noncomputable section
namespace JointTopology.Bundles.LineEuler
open LineClass LineSpaces Operations

theorem realFromTest (U : Universal ℝ) (ops : vectorStatement.{0})
    (D : Detected (ZMod 2) 1) (cls : realLinesType) (rs : realRestrictionType)
    (test : ∀ (T : VBundle ℝ (LineSpaces.Infinite ℝ)), Taut T → ∀ t : T.rank = 1,
      ∀ b, RealEuler (T.pullback (incl ℝ)).dual (dualRank _ t) b → b ≠ 0) :
    LineEuler.realType := by
  obtain ⟨F,N,eu⟩ := real_family EulerLaws.natural BundleOrientation.construction
    BundleOrientation.modTwo
  exact realReduction U ops D cls rs N eu (fun T ht t => test T ht t _ (eu _ _))

theorem complexFromTest (U : Universal ℂ) (ops : vectorStatement.{0})
    (D : Detected ℤ 2) (cls : complexLinesType) (rs : complexRestrictionType)
    (test : ∀ g, fundamental g → ∀ (T : VBundle ℂ (LineSpaces.Infinite ℂ)), Taut T →
      ∀ t : T.rank = 1, ∀ b, ComplexEuler (T.pullback (incl ℂ)).dual (dualRank _ t) b →
        eval b g = 1) : LineEuler.complexType := by
  obtain ⟨F,N,eu⟩ := complex_family EulerLaws.natural BundleOrientation.construction
    BundleOrientation.orientation
  exact complexReduction U ops D cls rs N eu
    (fun V W v w => conjugate_euler EulerLaws.natural BundleOrientation.construction
      (eu V v) (eu W w)) (fun g hg T ht t => test g hg T ht t _ (eu _ _))

end JointTopology.Bundles.LineEuler
end

noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory P202Specs.SingularChains P202Specs.CohomologyPairs
  P202Specs.UniversalCoefficientsCohomology EulerSpec BundleOrientationSpec
  P202Specs.RelativeSingularChains Projective LineValueSpec LinearSignSpec
open P202Specs.LocalOrientation (localPair)
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {K : Type} [RCLike K]

def vector (z : K) : NZ K 1 :=
  ⟨affineVector z,fun e => one_ne_zero (congrFun e 0)⟩

def origin (K : Type) [RCLike K] : Lines K 1 := line (vector 0)

def param {n : ℕ} (e : DiskSpec.E n ≃L[ℝ] K) :
    DiskSpec.punctured n ⟶ localPair (Lines K 1) (origin K) where
  map := TopCat.ofHom ⟨fun z => line (vector (e z)),line_quotient.continuous.comp
    (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact e.continuous) _)⟩
  mapsTo := by
    intro z hz h
    have eq := (line_minor (vector (e z)) (vector (0 : K))).mp h 1 0
    change e z * 1 = 0 * 1 at eq
    exact hz (e.map_eq_zero_iff.mp (by simpa using eq))

lemma param_zero {n : ℕ} (e : DiskSpec.E n ≃L[ℝ] K) :
    (param e).map (0 : DiskSpec.E n) = origin K := by
  change line (vector (e 0)) = _
  rw [map_zero]
  rfl

lemma param_span {n : ℕ} (e : DiskSpec.E n ≃L[ℝ] K) (z : DiskSpec.E n) :
    ((param e).map z : Lines K 1).space =
      Submodule.span K {pad (n := 1) (affineVector (e z))} := line_span (vector (e z))

lemma origin_compl (p : Lines K 1) : p ≠ origin K ↔ p ∈ domain 1 := by
  obtain ⟨v,rfl⟩ := line_quotient.surjective p
  rw [line_domain]
  constructor
  · intro h he
    apply h
    apply (line_minor v (vector 0)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vector,affineVector,he]
  · intro h he
    have eq := (line_minor v (vector 0)).mp he 1 0
    change v.val 1 * 1 = 0 * v.val 0 at eq
    exact h (by simpa using eq)

abbrev RP := Lines ℝ 1
abbrev RPpair := localPair RP (origin ℝ)

def otherChart : C((Fin 1 → ℝ),RPpair.sub) :=
  ⟨fun z => ⟨line (Projective.insert 1 z),
    (origin_compl _).mpr ((line_domain _ _).mpr (by rw [insert_i]; exact one_ne_zero))⟩,
    (line_quotient.continuous.comp (insert_cont 1)).subtype_mk _⟩

def contractRP : RPpair.space ⟶ RPpair.sub :=
  TopCat.ofHom (ContinuousMap.const _ (otherChart 0))

def complementHomotopy : TopCat.Homotopy (RPpair.inclusion ≫ contractRP) (𝟙 RPpair.sub) where
  toFun t := otherChart (t.1.val • affine 1 t.2.val)
  continuous_toFun := by
    have h : Continuous (fun p : RPpair.sub => affine 1 p.val) :=
      continuous_pi fun j => (ratio_cont 1 ((1 : Fin 2).succAbove j)).comp_continuous
        continuous_subtype_val (fun p => (origin_compl _).mp p.property)
    exact otherChart.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).smul (h.comp continuous_snd))
  map_zero_left x := by
    change otherChart ((0 : ℝ) • affine 1 x.val) = otherChart 0
    rw [zero_smul]
  map_one_left x := by
    change otherChart ((1 : ℝ) • affine 1 x.val) = x
    rw [one_smul]
    exact Subtype.ext (insert_affine 1 x.val ((origin_compl _).mp x.property))

lemma real_local_onto : Function.Surjective (localization (origin ℝ) 1) := by
  let F := homologyFunctor ℤ ℤ 0
  have left : F.map RPpair.inclusion ≫ F.map contractRP = 𝟙 _ := by
    rw [← F.map_comp]
    exact (P202.PrismHomotopy.homology ℤ ℤ complementHomotopy 0).1.trans (F.map_id _)
  let S := sequence (ordinaryFunctor ℤ ℤ) RPpair
  let hs := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ RPpair)
  have rel : (ComplexShape.down ℤ).Rel 1 0 := by simp
  have hδ : hs.δ 1 0 rel = 0 := by
    have h : hs.δ 1 0 rel ≫ F.map RPpair.inclusion = 0 := hs.δ_comp 1 0 rel
    erw [← Category.comp_id (hs.δ 1 0 rel),← left,← Category.assoc,h,Limits.zero_comp]
  exact (ModuleCat.epi_iff_surjective _).mp ((hs.homology_exact₃ 1 0 rel).epi_f hδ)

open DLinearSign
lemma model_orientation (n : ℕ) :
    Oriented ℤ (ContinuousLinearEquiv.refl ℝ (DiskSpec.E n)) 1 (model ℤ n) := by
  have h := oriented ℤ (ContinuousLinearEquiv.refl ℝ (DiskSpec.E n)) 1
  have e : induced (ContinuousLinearEquiv.refl ℝ (DiskSpec.E n)) = 𝟙 _ := by
    apply PairMap.ext
    ext x
    rfl
  simpa only [framed,e,CategoryTheory.Functor.map_id,ModuleCat.id_apply,
    Units.val_one,one_smul] using h

lemma real_value (V : VBundle ℝ RP) (u : InSpan V (fun p => p.space))
    (crit : DualContinuity ℝ) (v : V.rank = 1) (b)
    (hb : RealEuler V.dual (dualRank _ v) b) : b ≠ 0 := by
  obtain ⟨O⟩ := BundleOrientation.construction.1 V.dual
  obtain ⟨φ,hφ,reads⟩ := hb O
  have r := dualRank V v
  have hr : 0 < V.dual.rank := by omega
  let std := (LinearEquiv.ofFinrankEq (DiskSpec.E V.dual.rank) ℝ
    (show Module.finrank ℝ (DiskSpec.E V.dual.rank) = Module.finrank ℝ ℝ by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]; exact r)).toContinuousLinearEquiv
  let p := origin ℝ
  have hp := line_span (vector (0 : ℝ))
  let f := std.trans (pivotFrame V u v p hp)
  have gen : P202Specs.LocalOrientation.IsGenerator ℤ (framed ℤ f) := by
    obtain ⟨w,⟨hw,gw⟩,_⟩ := generators ℤ V.dual.rank _ f 1
    rw [oriented_eq ℤ f 1 hw,Units.val_one,one_smul] at gw
    exact gw
  have surj : Function.Surjective (localization p V.dual.rank) := by
    rw [r]
    exact real_local_onto
  obtain ⟨y,hy⟩ := surj ((relativeHomologyFunctor ℤ ℤ V.dual.rank).map (param std)
    (model ℤ V.dual.rank))
  obtain ⟨z,hz⟩ := ThomClass.cycleValue_surj (ordinaryComplex ℤ ℤ (TopCat.of RP)) V.dual.rank y
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V.dual O hr)
  apply reads.nonzero a ha z
  refine ne_of_eq_of_ne (LineValue.real V.dual std (dualReal V u crit) hr O p (param std)
    (param_zero std) (param_span std) f (fun z => pivotFrame_apply V u v p hp (std z))
    _ (model_orientation _) φ (hφ p _ gen) _ _ (projectCycle_coords _ z) ?_ a ha) one_ne_zero
  rw [projectCycle_local,ordinary_cycleClass,hz]
  exact hy
end JointTopology.Bundles.LineEuler
end

noncomputable section
namespace JointTopology.Bundles.LineEuler
open CategoryTheory P202Specs.SingularChains P202Specs.CohomologyPairs
  P202Specs.UniversalCoefficientsCohomology EulerSpec BundleOrientationSpec
  P202Specs.RelativeSingularChains Projective LineValueSpec LinearSignSpec
open P202Specs.LocalOrientation (localPair)
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open P202Specs.LocalOrientation P202Specs.CompactOrientation LineSpaces DLinearSign
open OrientationSpec

lemma standardC_coord {n : ℕ} (h : n = 2) (z : DiskSpec.E n) :
    (standardC h z).re = z ⟨0, by omega⟩ ∧ (standardC h z).im = z ⟨1, by omega⟩ := by
  subst n
  rw [standardC_formula,Fin.sum_univ_two]
  simp

variable (G : Geometry ℂ 1 2)
def originPt : (G.chart 0).source :=
  ⟨origin ℂ,by rw [G.source,origin,line_domain]; exact one_ne_zero⟩

lemma chart_param (coord : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    (t : DiskSpec.E 2) :
    (G.chart 0 ((param (standardC rfl)).map t)).val = frame 2 t := by
  let z := standardC rfl t
  change (G.chart 0 (line (vector z))).val = _
  have h : pad (n := 1) (affineVector z) ∈ (line (vector z)).space := by
    rw [line_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [G.formula 0 _ _ h one_ne_zero]
  funext i
  fin_cases i
  · erw [(coord _).1]
    change (z / 1).re = t 0
    rw [div_one]
    exact (standardC_coord rfl t).1
  · erw [(coord _).2]
    change (z / 1).im = t 1
    rw [div_one]
    exact (standardC_coord rfl t).2

lemma chart_factor (coord : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im) :
    chartInclusion (G.chart 0) (originPt G) =
      centered (G.chart 0) (originPt G) ≫ induced (frame 2).symm ≫ param (standardC rfl) := by
  have h0 := chart_param G coord 0
  rw [param_zero,map_zero] at h0
  apply PairMap.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro y
  change y.val = (param (standardC rfl)).map ((frame 2).symm
    ((G.chart 0 y.val).val - (G.chart 0 (origin ℂ)).val))
  rw [h0,sub_zero]
  apply (G.chart 0).injOn y.property
  · have hm (t : DiskSpec.E 2) : (param (standardC rfl)).map t ∈ (G.chart 0).source := by
      rw [G.source]
      exact (line_domain 0 (vector (standardC rfl t))).mpr one_ne_zero
    exact hm _
  · apply Subtype.ext
    rw [chart_param G coord,ContinuousLinearEquiv.apply_symm_apply]

lemma complex_local (g) (hg : fundamental g) :
    localization (origin ℂ) 2 g =
      (relativeHomologyFunctor ℤ ℤ 2).map (param (standardC rfl)) (model ℤ 2) := by
  obtain ⟨G,s,o,coord,signs,matchesChart,localValues⟩ := hg
  obtain ⟨a,ha,ho⟩ := matchesChart (G.chart 0) (G.smooth 0) (originPt G)
  rw [signs,show unitSign true = 1 from rfl] at ho
  have h := oriented_eq ℤ _ _ ho
  rw [Units.val_one,one_smul] at h
  have hl : localization (origin ℂ) 2 g = o.val (origin ℂ) := by
    have hx := Set.mem_univ (origin ℂ)
    refine Eq.trans ?_ (localValues _ hx)
    symm
    change HomologicalComplex.homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) (pointMap hx)) _
      (HomologicalComplex.homologyMap (projection (ordinaryFunctor ℤ ℤ) (supportedPair CP Set.univ))
        (2 : ℤ) g) = _
    rw [← ModuleCat.comp_apply,← HomologicalComplex.homologyMap_comp,projection_map]
    have e : (pointMap hx).map = 𝟙 _ := rfl
    erw [e,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  refine hl.trans (ha.symm.trans ?_)
  rw [chart_factor G coord,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,h,framed,
    ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,← Category.assoc]
  have inv : induced (frame 2) ≫ induced (frame 2).symm = 𝟙 _ := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact (frame 2).symm_apply_apply z
  rw [inv,Category.id_comp]
  rfl

lemma complex_cycle (g) (hg : fundamental g) {n : ℕ} (h : n = 2) :
    ∃ z : integralCycle CP n,
      localization (origin ℂ) n (cycleClass ℤ (ordinaryComplex ℤ ℤ (TopCat.of CP)) n z) =
        (relativeHomologyFunctor ℤ ℤ n).map (param (standardC h)) (model ℤ n) ∧
      ∀ b : LineClass.H ℤ 2 CP, LineSpaces.eval b g =
        evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (TopCat.of CP)) n
          (h.symm ▸ b : LineClass.H ℤ n CP) (cycleClass ℤ _ _ z) := by
  subst n
  obtain ⟨z,hz⟩ := ThomClass.cycleValue_surj (ordinaryComplex ℤ ℤ (TopCat.of CP)) 2 g
  refine ⟨z,?_,fun b => ?_⟩
  · erw [ordinary_cycleClass,hz]
    exact complex_local g hg
  · erw [ordinary_cycleClass,hz]
    rfl

lemma complex_value (g) (hg : fundamental g) (V : VBundle ℂ CP)
    (u : InSpan V (fun p => p.space)) (crit : DualContinuity ℂ)
    (v : V.rank = 1) (b) (hb : ComplexEuler V.dual (dualRank _ v) b) :
    LineSpaces.eval b g = 1 := by
  obtain ⟨O⟩ := BundleOrientation.construction.1 V.dual.underlyingReal
  obtain ⟨r,hh⟩ := hb
  obtain ⟨φ,hφ,reads⟩ := hh O
  have hr : 0 < V.dual.underlyingReal.rank := by omega
  let p := origin ℂ
  have hp := line_span (vector (0 : ℂ))
  let e : ℂ ≃ₗ[ℝ] V.dual.underlyingReal.E p := (pivotFrame V u v p hp).toLinearEquiv.restrictScalars ℝ
  let f : BOrientationSpec.Frame V.dual.underlyingReal p :=
    (standardC r).trans e.toContinuousLinearEquiv
  have hf (t) : f t = functional V u 0 p (standardC r t) :=
    pivotFrame_apply V u v p hp (standardC r t)
  have pos : Positive V.dual p f := by
    refine ⟨_,pivot_ne V u p hp,fun t => ?_⟩
    rw [hf,← standardC_formula r]
    exact functional_lin V u 0 p _
  have ori : Oriented ℤ f 1 (framed ℤ f) := by
    simpa only [Units.val_one,one_smul] using oriented ℤ f 1
  obtain ⟨z,hz,ev⟩ := complex_cycle g hg r
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V.dual.underlyingReal O hr)
  refine (ev b).trans ((reads.evaluate a ha z).trans ?_)
  exact LineValue.complex _ (standardC r) r (standardC_coord r) (dualComplex V u crit)
    hr O p _ (param_zero _) (param_span _) f hf _ (model_orientation _) φ
    (hφ p f pos _ ori) _ _ (projectCycle_coords _ z) ((projectCycle_local p _ z).trans hz) a ha

end JointTopology.Bundles.LineEuler
end

noncomputable section
namespace JointTopology.Bundles.LineEuler
open LineSpaces
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

lemma universal_of_lines (K : Type) [RCLike K] : Universal K := by
  obtain ⟨T,h,t,u⟩ := LineClass.universalLine K
  exact ⟨T,h,t,fun V v => u.1 V v⟩

lemma detected_of_approximation (R : Type) [CommRing R] (n : ℕ) : Detected R n := by
  intro B _
  obtain ⟨W,t,s,p,hp⟩ := LineClass.approximation B
  exact ⟨W,t,s,p,(LineClass.weakBij (R := R) p hp n).1⟩

lemma dual_continuity (K : Type) [RCLike K] : DualContinuity K := by
  intro V l h
  exact LineClass.continuousHom V (VBundle.scalar K _) Prod.fst continuous_fst l h

theorem real : LineEuler.realType := by
  apply realFromTest (universal_of_lines ℝ) Operations.vector (detected_of_approximation _ 1)
    LineClass.realLines LineSpaces.realRestriction
  intro T ht t b hb
  obtain ⟨u⟩ := spanRepresentation FrameEquivalence.frameEquivalence Grass.Charts.union_columns T ht
  exact real_value (T.pullback (incl ℝ)) (restrictSpan u) (dual_continuity ℝ) t b hb

theorem complex : LineEuler.complexType := by
  apply complexFromTest (universal_of_lines ℂ) Operations.vector (detected_of_approximation _ 2)
    LineClass.complexLines LineSpaces.complexRestriction
  intro g hg T ht t b hb
  obtain ⟨u⟩ := spanRepresentation FrameEquivalence.frameEquivalence Grass.Charts.union_columns T ht
  exact complex_value g hg (T.pullback (incl ℂ)) (restrictSpan u) (dual_continuity ℂ) t b hb

end JointTopology.Bundles.LineEuler
end
