import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import Mathlib.LinearAlgebra.Complex.Determinant
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
/-!
# Comparison of characteristic classes (TOP06-2.15)

We compare the defining projective equations directly. On real lines in a
complex bundle, taking complex span pulls the complex dual line back to
two copies of the real dual line after restriction of scalars. The Euler
and Whitney identities therefore send the reduced generator to a square.
On conjugate lines, conjugating a dual functional reverses the oriented
frame, so the generator changes sign. Injectivity of the projective basis
expansions then detects each coefficient. This works without choosing a metric.
-/

noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.Characteristic
open ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
universe w

theorem comparisonReal_conditional : topRealType.{w} → comparisonRealType.{w} := id
theorem comparisonComplex_conditional : topComplexType.{w} → comparisonComplexType.{w} := id

namespace Comparison
variable {X : Type w} [TopologicalSpace X]
  (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
  (W : VBundle ℂ X)

def Reduces {Y : TopCat.{w}} {n : ℕ} (a : H ℤ Y n) (b : H (ZMod 2) Y n) :=
  ∀ f, Rep a f → Rep b (fun s => (f s : ZMod 2))

open P202.CupProduct P202Specs.SingularChains

lemma of_rep {Y : TopCat.{w}} {n : ℕ} {a : H ℤ Y n} {b : H (ZMod 2) Y n}
    {f} (ha : Rep a f) (hb : Rep b (fun s => (f s : ZMod 2))) : Reduces a b := by
  cases n with
  | succ n =>
    obtain ⟨z,hz⟩ := change_exists (ZMod 2) a
    rw [rep_unique hb (hz f ha)]
    exact hz
  | zero =>
    obtain ⟨u,hu,hf⟩ := ha
    rintro g ⟨v,hv,hg⟩
    have h : u = v := by
      apply sub_eq_zero.mp
      apply (P202.CupProduct.homologyπ_eq_zero_iff_zero ℤ Y _).mp
      rw [map_sub]; exact sub_eq_zero.mpr (hu.trans hv.symm)
    subst v
    rw [show g = f from funext fun s => (hg s).symm.trans (hf s)]
    exact hb

lemma unitReduces (Y : TopCat.{w}) :
    letI := (μ.ring Y).gradedRing
    letI := (ν.ring Y).gradedRing
    Reduces (Y := Y) (n := 0) GradedMonoid.GOne.one GradedMonoid.GOne.one := by
  obtain ⟨x,hx,ex⟩ := (μ.ring Y).unit_represents
  obtain ⟨y,hy,ey⟩ := (ν.ring Y).unit_represents
  apply of_rep (f := fun _ => 1)
  · refine ⟨x,ex.symm,fun s => ?_⟩
    rw [hx,oneCochain,P202.SingularChains.augmentationLinear_single]
  · refine ⟨y,ey.symm,fun s => ?_⟩
    rw [hy,oneCochain,P202.SingularChains.augmentationLinear_single,Int.cast_one]

lemma zeroReduces (Y : TopCat.{w}) (n : ℕ) :
    Reduces (Y := Y) (n := n) 0 0 := by
  apply of_rep (f := fun _ => 0)
  · refine ⟨0,map_zero _,fun s => ?_⟩
    change P202.CupProduct.cocycleValueLinear ℤ Y n 0 _ = 0
    rw [map_zero]; rfl
  · refine ⟨0,map_zero _,fun s => ?_⟩
    change P202.CupProduct.cocycleValueLinear (ZMod 2) Y n 0 _ = ((0 : ℤ) : ZMod 2)
    rw [map_zero,Int.cast_zero]; rfl

def evenPart (i : ℕ) := Reduces (chern μ W i)
  (Nat.one_mul (2*i) ▸ sw ν W.underlyingReal (2*i))

section Bounds
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  (η : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K) (V : VBundle K X)

private lemma atZero :
    letI := (η.ring (TopCat.of X)).gradedRing
    classes η std V 0 = (GradedMonoid.GOne.one : H R (TopCat.of X) 0) := by
  simp only [classes,dite_true]

private lemma above (i : ℕ) (hi : V.rank < i) : classes η std V i = 0 := by
  simp [classes, Nat.ne_of_gt (Nat.zero_lt_of_lt hi), Nat.not_le.mpr hi]
end Bounds

lemma evenZero : evenPart μ ν W 0 := by
  unfold evenPart chern sw
  rw [atZero,atZero]
  exact unitReduces μ ν _

lemma evenAbove (h : W.underlyingReal.rank = 2 * W.rank) (i : ℕ) (hi : W.rank < i) :
    evenPart μ ν W i := by
  unfold evenPart chern sw
  rw [above μ _ W i hi, above ν _ W.underlyingReal _ (by omega)]
  have hz {m n : ℕ} (e : m = n) : (e ▸ (0 : H (ZMod 2) (TopCat.of X) m) : H (ZMod 2) (TopCat.of X) n) = 0 := by cases e; rfl
  rw [hz]
  exact zeroReduces (TopCat.of X) (2*i)

lemma oddAbove (h : W.underlyingReal.rank = 2 * W.rank) (i : ℕ) (hi : W.rank ≤ i) :
    sw ν W.underlyingReal (2*i+1) = 0 := above ν _ _ _ (by omega)

lemma conjugateZero (U : VBundle ℂ X) :
    chern μ U 0 = (-1 : ℤ)^0 • chern μ W 0 := by
  unfold chern
  rw [atZero,atZero,pow_zero,one_smul]

lemma conjugateAbove (U : VBundle ℂ X) (i : ℕ) (hw : W.rank < i) (hu : U.rank < i) :
    chern μ U i = (-1 : ℤ)^i • chern μ W i := by
  unfold chern
  rw [above μ _ U _ hu,above μ _ W _ hw]
  exact (zsmul_zero _).symm

lemma conjugateLine (lineLaw : complexLineType) (η : NaturalCohomologyRing.{0,0} ℤ)
    {B : Type} [TopologicalSpace B] (V U : VBundle ℂ B)
    (hv : V.rank = 1) (hu : U.rank = 1) (hc : Bundles.LineEuler.Conjugate V U)
    (i : ℕ) : chern η U i = (-1 : ℤ)^i • chern η V i := by
  by_cases z : i = 0
  · subst i; exact conjugateZero η V U
  by_cases t : i = 1
  · subst i
    obtain ⟨E,H,_⟩ := lineLaw
    rw [(H U hu).2.1 η, (H V hv).2.1 η, (H V hv).2.2.2.1 U hu hc, pow_one]
    exact (neg_one_zsmul (E V hv)).symm
  exact conjugateAbove η V U i (by omega) (by omega)

lemma realRank : W.underlyingReal.rank = 2 * W.rank := by
  exact finrank_real_of_complex W.F

lemma frameExists (h : W.underlyingReal.rank = 2 * W.rank) (x : X) :
    ∃ b, ComplexFrame W h x b := by
  let V := W.underlyingReal
  let v : Module.Basis (Fin W.rank) ℂ (W.E x) :=
    (Module.finBasis ℂ W.F).map
      (VectorBundle.continuousLinearEquivAt ℂ W.F W.E x).symm.toLinearEquiv
  let e : Fin W.rank → Fin V.rank := fun j => ⟨2*j.val,by unfold V; omega⟩
  let o : Fin W.rank → Fin V.rank := fun j => ⟨2*j.val+1,by unfold V; omega⟩
  let c : DiskSpec.E V.rank → Fin W.rank → ℂ :=
    fun z j => (z (e j) : ℂ) + Complex.I * z (o j)
  let b : DiskSpec.E V.rank →ₗ[ℝ] V.E x :=
    { toFun := fun z => v.equivFun.symm (c z)
      map_add' := by
        intro z y
        change v.equivFun.symm _ = v.equivFun.symm _ + v.equivFun.symm _
        rw [← map_add]
        congr 1
        ext j
        simp [c]; ring
      map_smul' := by
        intro r z
        change v.equivFun.symm _ = (r : ℂ) • v.equivFun.symm _
        rw [← map_smul]
        congr 1
        funext j
        simp [c]; ring }
  have sur : Function.Surjective b := by
    intro a
    let y := v.equivFun a
    let j : Fin V.rank → Fin W.rank := fun k =>
      ⟨k.val / 2, by have := k.isLt; unfold V at *; omega⟩
    let z : DiskSpec.E V.rank := WithLp.toLp 2 (fun k =>
      if k.val % 2 = 0 then (y (j k)).re else (y (j k)).im)
    refine ⟨z,?_⟩
    have eq : c z = y := by
      funext i
      have he : j (e i) = i := Fin.ext (by simp [e,j])
      have ho : j (o i) = i := Fin.ext (by simp [o,j]; omega)
      change (↑(if (2*i.val)%2 = 0 then (y (j (e i))).re else (y (j (e i))).im) : ℂ) +
        Complex.I * ↑(if (2*i.val+1)%2 = 0 then (y (j (o i))).re else (y (j (o i))).im) = _
      rw [ite_eq_left (by omega),ite_eq_right (by omega),he,ho,mul_comm,Complex.re_add_im]
    change v.equivFun.symm (c z) = a
    rw [eq]; exact v.equivFun.symm_apply_apply _
  have dim : Module.finrank ℝ (DiskSpec.E V.rank) = Module.finrank ℝ (V.E x) := by
    rw [finrank_euclideanSpace_fin,VectorBundle.finrank_eq ℝ V.F V.E x]; rfl
  let B := LinearEquiv.ofBijective b
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  exact ⟨B.toContinuousLinearEquiv,v,fun z => v.equivFun_symm_apply (c z)⟩

open BOrientationSpec EulerSpec
attribute [-instance] AddCommGroup.toIntModule

private lemma transportReduction {Y : TopCat.{w}} {m n : ℕ} (e : m = n)
    (a : P202Specs.CupProduct.H ℤ Y n)
    (b : P202Specs.CupProduct.H (ZMod 2) Y (1*m))
    (h : Reduces (n := m) (e.symm ▸ a) ((Nat.one_mul m) ▸ b)) :
    Reduces a ((Nat.one_mul n) ▸ (e ▸ b : P202Specs.CupProduct.H (ZMod 2) Y (1*n))) := by
  cases e
  exact h

lemma evenTop (tr : topRealType.{w}) (tc : topComplexType.{w}) :
    evenPart μ ν W W.rank := by
  obtain ⟨h,_,hc⟩ := tc μ W
  by_cases hz : W.rank = 0
  · rw [hz]; exact evenZero μ ν W
  have hr : 0 < W.underlyingReal.rank := by omega
  obtain ⟨O⟩ := BOrientation.assembly W.underlyingReal
  obtain ⟨φ,hφ,rφ⟩ := hc hr O
  obtain ⟨ψ,hψ,rψ⟩ := (tr ν W.underlyingReal).2 hr O
  have maps (x : X) (y : O.system.obj ⟨x⟩) :
      ψ.app ⟨x⟩ y = Int.cast (R := ZMod 2) (φ.app ⟨x⟩ y) := by
    obtain ⟨b,hb⟩ := frameExists W h x
    obtain ⟨a,⟨ha,hg⟩,_⟩ := (BOrientation.fiber W.underlyingReal x).1 b
    obtain ⟨z,hz⟩ := (O.fiber x).surjective y
    obtain ⟨k,hk⟩ := hg.2 z
    dsimp only at hk
    rw [← hz,← hk,(O.fiber x).map_smul k a, (ψ.app ⟨x⟩).hom.map_smul k _, (φ.app ⟨x⟩).hom.map_smul k _,hφ x b hb a ha,hψ x a hg]
    simp
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler _ O hr)
  unfold evenPart
  have ra := rφ a ha
  have rb := rψ a ha
  simp only [maps] at rb
  have red := of_rep ra rb
  have t := transportReduction h (chern μ W W.rank)
    (sw ν W.underlyingReal W.underlyingReal.rank) red
  have castSW {m n : ℕ} (e : m = n) :
      (e ▸ sw ν W.underlyingReal m : P202Specs.CupProduct.H (ZMod 2) (TopCat.of X) (1*n)) =
        sw ν W.underlyingReal n := by cases e; rfl
  rw [castSW] at t
  exact t

section Relations
variable {A B C D : Type*} [Ring A] [Ring B] [Ring C] [Ring D]
  {m r : ℕ}

def insertEven {T : Type*} [Zero T] (h : r = 2*m) (a : Fin m → T) (j : Fin r) : T :=
  if j.val % 2 = 0 then a ⟨j.val/2,by omega⟩ else 0

/-- A square pullback of the projective generator doubles all exponents.
This argument works in the full, possibly noncommutative, graded rings. -/
lemma squareComparison (h : r = 2*m) (f : A →+* B) (g : C →+* D)
    (ρ : A →+* C) (p : B →+* D) (comm : ∀ a, p (f a) = g (ρ a))
    (x : B) (y : D) (sq : p x = y^2)
    (a : Fin m → A) (b : Fin r → C)
    (ha : x^m + expand f x m a = 0)
    (hb : y^r + expand g y r b = 0)
    (inj : Function.Injective (expand g y r)) :
    b = insertEven h (ρ ∘ a) := by
  have hp := congrArg p ha
  rw [map_add,map_pow,sq,← pow_mul,← h,map_zero] at hp
  apply inj
  apply add_left_cancel (a := y^r)
  rw [hb,← hp]
  congr 1
  unfold expand
  rw [map_sum]
  let e : Fin m → Fin r := fun i => ⟨2*i.val,by omega⟩
  apply Fintype.sum_of_injective e
  · intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp [e] at this
    omega
  · intro j hj
    have ne : j.val % 2 ≠ 0 := by
      intro he
      exact hj ⟨⟨j.val/2,by omega⟩,Fin.ext (by dsimp [e]; omega)⟩
    simp [insertEven,ne]
  · intro i
    simp [map_mul,comm,sq,← pow_mul,insertEven,e]

private lemma signedPower (x : B) (n : ℕ) :
    (-x)^n = (-1 : ℤ)^n • x^n := by
  rw [neg_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Under a pullback negating the generator, uniqueness forces alternating
signs on the coefficients, indexed here by the exponent of the variable. -/
lemma negativeComparison (f : A →+* B) (g : A →+* D)
    (p : B →+* D) (comm : ∀ a, p (f a) = g a)
    (x : B) (y : D) (neg : p x = -y)
    (a b : Fin m → A)
    (ha : x^m + expand f x m a = 0)
    (hb : y^m + expand g y m b = 0)
    (inj : Function.Injective (expand g y m)) :
    b = fun j => (-1 : ℤ)^(m-j.val) • a j := by
  have hp := congrArg p ha
  rw [map_add,map_pow,neg,signedPower,map_zero] at hp
  have hs (i : ℕ) : (-1 : ℤ)^i * (-1 : ℤ)^i = 1 := by
    rw [← mul_pow]; simp
  have ht := congrArg (fun z : D => (-1 : ℤ)^m • z) hp
  rw [smul_add,smul_smul,hs,one_smul,smul_zero] at ht
  apply inj
  apply add_left_cancel (a := y^m)
  rw [hb,← ht]
  congr 1
  unfold expand
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have sign : (-1 : ℤ)^m * (-1 : ℤ)^j.val = (-1 : ℤ)^(m-j.val) := by
    conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel j.isLt.le]
    rw [pow_add,mul_assoc,hs,mul_one]
  rw [map_mul,comm,map_pow,neg,signedPower y,mul_smul_comm,smul_smul,sign,
    map_zsmul,smul_mul_assoc]

end Relations

section Extraction
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  (η : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K) (V : VBundle K X)

private lemma liftAt (i : ℕ) (hi : 0 < i) (hr : i ≤ V.rank) :
    DirectSum.of _ _ (classes η std V i) =
      liftCoeff V (coeff η std V) ⟨V.rank-i,by omega⟩ := by
  have aux {a b : ℕ} (e : a = b) (v : P202Specs.CupProduct.H R (TopCat.of X) a) :
      DirectSum.of (P202Specs.CupProduct.H R (TopCat.of X)) b (e ▸ v) = DirectSum.of _ a v := by
    cases e; rfl
  unfold classes
  rw [dite_eq_right hi.ne',dite_eq_left hr]
  exact aux _ _

abbrev realCoeffs := liftCoeff W.underlyingReal
  (coeff ν (d := 1) (fun z => z 0) W.underlyingReal)
abbrev complexCoeffs := liftCoeff W
  (coeff μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) W)

lemma oddOfCoefficients (ρ : HStar ℤ (TopCat.of X) → HStar (ZMod 2) (TopCat.of X))
    (eq : realCoeffs ν W = insertEven (realRank W) (ρ ∘ complexCoeffs μ W))
    (i : ℕ) : sw ν W.underlyingReal (2*i+1) = 0 := by
  have h := realRank W
  by_cases hi : W.rank ≤ i
  · exact oddAbove ν W h i hi
  apply DirectSum.of_injective (β := P202Specs.CupProduct.H (ZMod 2) (TopCat.of X)) _
  rw [map_zero]
  unfold sw
  rw [liftAt _ _ _ _ (by omega) (by omega)]
  unfold realCoeffs at eq
  rw [eq,insertEven,ite_eq_right (by dsimp; omega)]

lemma evenOfCoefficients (ρ : HStar ℤ (TopCat.of X) → HStar (ZMod 2) (TopCat.of X))
    (hr : ∀ n (a : P202Specs.CupProduct.H ℤ (TopCat.of X) n) (b : P202Specs.CupProduct.H (ZMod 2) (TopCat.of X) n),
      DirectSum.of _ n b = ρ (DirectSum.of _ n a) → Reduces a b)
    (eq : realCoeffs ν W = insertEven (realRank W) (ρ ∘ complexCoeffs μ W))
    (i : ℕ) : evenPart μ ν W i := by
  have h := realRank W
  by_cases hi : i = 0
  · subst i; exact evenZero μ ν W
  by_cases ht : W.rank < i
  · exact evenAbove μ ν W h i ht
  apply hr
  have aux {a b : ℕ} (e : a = b) (v : P202Specs.CupProduct.H (ZMod 2) (TopCat.of X) a) :
      DirectSum.of (P202Specs.CupProduct.H (ZMod 2) (TopCat.of X)) b (e ▸ v) = DirectSum.of _ a v := by
    cases e; rfl
  unfold sw chern
  rw [aux,liftAt ν _ _ _ (by omega) (by omega),liftAt μ _ _ _ (by omega) (by omega)]
  unfold realCoeffs complexCoeffs at eq
  rw [eq,insertEven,ite_eq_left (by dsimp; omega),Function.comp_apply]
  exact congrArg ρ (congrArg (complexCoeffs μ W) (Fin.ext (by dsimp; omega)))

lemma conjugateOfCoefficients (U : VBundle ℂ X) (h : U.rank = W.rank)
    (eq : ∀ j : Fin U.rank, complexCoeffs μ U j =
      (-1 : ℤ)^(U.rank-j.val) • complexCoeffs μ W (j.cast h)) (i : ℕ) :
    chern μ U i = (-1 : ℤ)^i • chern μ W i := by
  by_cases hi : i = 0
  · subst i; exact conjugateZero μ W U
  by_cases ht : W.rank < i
  · exact conjugateAbove μ W U i ht (by omega)
  apply DirectSum.of_injective (β := P202Specs.CupProduct.H ℤ (TopCat.of X)) _
  rw [map_zsmul]
  unfold chern
  rw [liftAt μ _ U _ (by omega) (by omega),liftAt μ _ W _ (by omega) (by omega)]
  let j : Fin U.rank := ⟨U.rank-i,by omega⟩
  have hj : U.rank-j.val = i := by dsimp [j]; omega
  have ej : j.cast h = (⟨W.rank-i,by omega⟩ : Fin W.rank) := Fin.ext (by dsimp [j]; omega)
  specialize eq j
  rw [hj,ej] at eq
  exact eq

end Extraction
end Comparison
end JointTopology.Characteristic
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.Characteristic.Comparison
open ProjectiveFormula P202.CupProduct P202Specs.SingularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

section Reduction
variable {Y Z : TopCat.{w}} {n : ℕ}
  (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))

lemma Reduces.unique {a : H ℤ Y n} {b c : H (ZMod 2) Y n}
    (hb : Reduces a b) (hc : Reduces a c) : b = c := by
  obtain ⟨f,hf⟩ := ProjectiveFormula.rep_exists a
  exact rep_unique (hb f hf) (hc f hf)

lemma existsReduction (a : H ℤ Y n) : ∃ b, Reduces a b := by
  obtain ⟨f,x,hx,hf⟩ := ProjectiveFormula.rep_exists a
  let z := extendCycle (ZMod 2) x
  refine ⟨(ordinaryCochains (ZMod 2) (ZMod 2) Y).homologyπ (n : ℤ) z,
    of_rep (f := f) ⟨x,hx,hf⟩ ⟨z,rfl,fun s => ?_⟩⟩
  unfold z extendCycle
  rw [cocycleValue_cycleOfCochain,extend_single,hf]

lemma Reduces.add {a b : H ℤ Y n} {c d : H (ZMod 2) Y n}
    (h : Reduces a c) (k : Reduces b d) : Reduces (a+b) (c+d) := by
  obtain ⟨f,hf⟩ := ProjectiveFormula.rep_exists a
  obtain ⟨g,hg⟩ := ProjectiveFormula.rep_exists b
  obtain ⟨z,rfl,hz⟩ := h f hf
  obtain ⟨t,rfl,ht⟩ := k g hg
  obtain ⟨x,rfl,hx⟩ := hf
  obtain ⟨y,rfl,hy⟩ := hg
  apply of_rep (f := f+g)
  · exact ⟨x+y,map_add _ _ _,fun s => by rw [cocycleValue_add,LinearMap.add_apply,hx,hy]; rfl⟩
  · exact ⟨z+t,map_add _ _ _,fun s => by
      rw [cocycleValue_add,LinearMap.add_apply,hz,ht]; exact (Int.cast_add _ _).symm⟩

lemma Reduces.cup {p q : ℕ} {a : H ℤ Y p} {b : H ℤ Y q}
    {c : H (ZMod 2) Y p} {d : H (ZMod 2) Y q}
    (h : Reduces a c) (k : Reduces b d) :
    Reduces ((μ.ring Y).product p q a b) ((ν.ring Y).product p q c d) := by
  obtain ⟨f,hf⟩ := ProjectiveFormula.rep_exists a
  obtain ⟨g,hg⟩ := ProjectiveFormula.rep_exists b
  obtain ⟨z,rfl,hz⟩ := h f hf
  obtain ⟨t,rfl,ht⟩ := k g hg
  obtain ⟨x,rfl,hx⟩ := hf
  obtain ⟨y,rfl,hy⟩ := hg
  obtain ⟨u,hu,eu⟩ := (μ.ring Y).represents p q x y
  obtain ⟨v,hv,ev⟩ := (ν.ring Y).represents p q z t
  apply of_rep (f := fun s => P202Specs.CupProduct.cup ℤ Y p q (cocycleValue ℤ Y p x)
    (cocycleValue ℤ Y q y) (Finsupp.single s 1))
  · exact ⟨u,eu.symm,fun s => by rw [hu]⟩
  · refine ⟨v,ev.symm,fun s => ?_⟩
    simp only [hv,cup_single,hz,ht,hx,hy,Int.cast_mul,Int.cast_one]

lemma Reduces.pull {a : H ℤ Y n} {b : H (ZMod 2) Y n} (h : Reduces a b) (g : Z ⟶ Y) :
    Reduces (hPullback ℤ g n a) (hPullback (ZMod 2) g n b) := by
  obtain ⟨f,hf⟩ := ProjectiveFormula.rep_exists a
  exact of_rep (rep_pullback g hf) (rep_pullback g (h f hf))

def modTwo (Y : TopCat.{w}) (n : ℕ) : H ℤ Y n →+ H (ZMod 2) Y n where
  toFun a := (existsReduction a).choose
  map_zero' := (existsReduction _).choose_spec.unique (zeroReduces Y n)
  map_add' a b := (existsReduction _).choose_spec.unique
    ((existsReduction a).choose_spec.add (existsReduction b).choose_spec)

lemma modTwo_spec (a : H ℤ Y n) : Reduces a (modTwo Y n a) := (existsReduction a).choose_spec

def reduceStar (Y : TopCat.{w}) :
    letI := (μ.ring Y).gradedRing
    letI := (ν.ring Y).gradedRing
    HStar ℤ Y →+* HStar (ZMod 2) Y := by
  letI := (μ.ring Y).gradedRing
  letI := (ν.ring Y).gradedRing
  refine DirectSum.toSemiring (fun i => (DirectSum.of _ i).comp (modTwo Y i)) ?_ ?_
  · rw [AddMonoidHom.comp_apply,(modTwo_spec _).unique (unitReduces μ ν Y)]
    exact DirectSum.of_zero_one _
  · intro i j a b
    simp only [AddMonoidHom.comp_apply,DirectSum.of_mul_of,(μ.ring Y).product_eq,
      (ν.ring Y).product_eq]
    exact congrArg (DirectSum.of _ _) ((modTwo_spec _).unique
      (Reduces.cup μ ν (modTwo_spec a) (modTwo_spec b)))

lemma reduceStar_of (a : H ℤ Y n) :
    reduceStar μ ν Y (DirectSum.of _ n a) = DirectSum.of _ n (modTwo Y n a) := by
  letI := (μ.ring Y).gradedRing
  letI := (ν.ring Y).gradedRing
  unfold reduceStar
  rw [DirectSum.toSemiring_of]
  rfl

lemma reduceStar_spec (a : H ℤ Y n) (b : H (ZMod 2) Y n)
    (e : DirectSum.of _ n b = reduceStar μ ν Y (DirectSum.of _ n a)) : Reduces a b := by
  rw [reduceStar_of] at e
  rw [DirectSum.of_injective _ e]
  exact modTwo_spec _

lemma reduceStar_natural (g : Z ⟶ Y) (a : HStar ℤ Y) :
    reduceStar μ ν Z (μ.pullback g a) = ν.pullback g (reduceStar μ ν Y a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | of i x =>
    rw [μ.pullback_homogeneous,reduceStar_of,reduceStar_of,ν.pullback_homogeneous]
    exact congrArg (DirectSum.of _ _) ((modTwo_spec _).unique ((modTwo_spec x).pull g))

end Reduction

section ProjectiveComparison
open Bundles.Frames
variable {X : Type w} [TopologicalSpace X]
  {R K : Type} [CommRing R] [RCLike K] {d : ℕ}
  (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
  (W : VBundle ℂ X)

lemma presentationData (η : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
    (V : VBundle K X) (formula : Formula V R std) :
    ∃ (π : P V ⟶ TopCat.of X) (v : H R (P V) d),
      Projection V π ∧ Euler V std v ∧ BasisLaw V π η v ∧
        Equation V π η v (coeff η std V) := by
  obtain ⟨π,hπ,_,v,hv,h⟩ := formula
  obtain ⟨basis,a,ha,_⟩ := h η
  have chosen : IsCoeff η std V (coeff η std V) :=
    Classical.epsilon_spec (show ∃ b, IsCoeff η std V b from ⟨a,π,hπ,v,hv,ha⟩)
  obtain ⟨q,hq,z,hz,eq⟩ := chosen
  have ep : q = π := TopCat.hom_ext (ContinuousMap.ext fun t => (hq t).trans (hπ t).symm)
  subst q
  rw [euler_unique V hz hv] at eq
  exact ⟨π,v,hπ,hv,basis,eq⟩

lemma pullSquare {Y Z T : TopCat.{w}} (η : NaturalCohomologyRing.{0,w} R)
    (π : Y ⟶ T) (q : Z ⟶ T) (f : Z ⟶ Y) (hf : f ≫ π = q) (a : HStar R T) :
    η.pullback f (η.pullback π a) = η.pullback q a := by
  subst q
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | of i x =>
    rw [η.pullback_homogeneous,η.pullback_homogeneous,η.pullback_homogeneous]
    exact congrArg (DirectSum.of _ _) (ConcreteCategory.congr_hom
      ((ordinaryCohomologyFunctor R R (i : ℤ)).map_comp π.op f.op).symm x)

abbrev cStd (z : DiskSpec.E 2) := (z 0 : ℂ) + Complex.I * z 1
abbrev rStd (z : DiskSpec.E 1) := z 0

def SquareMap : Prop :=
  ∃ f : P W.underlyingReal ⟶ P W, (∀ t : Projective W.underlyingReal, (f t).base = t.base) ∧
    ∀ (x : H ℤ (P W) 2) (y : H (ZMod 2) (P W.underlyingReal) 1),
      Euler W cStd x → Euler W.underlyingReal rStd y →
      Reduces (hPullback ℤ f 2 x) ((ν.ring (P W.underlyingReal)).product 1 1 y y)

lemma ofSquareMap (cf : ProjectiveFormula.complexType.{w})
    (rf : ProjectiveFormula.realType.{w})
    (sm : SquareMap ν W) :
    (∀ i, evenPart μ ν W i) ∧ (∀ i, sw ν W.underlyingReal (2*i+1) = 0) := by
  obtain ⟨π,x,hπ,hx,_,ex⟩ := presentationData μ cStd W (cf X W)
  obtain ⟨q,y,hq,hy,by',ey⟩ :=
    presentationData ν rStd W.underlyingReal (rf X _)
  obtain ⟨f,hf,sq⟩ := sm
  have comm : f ≫ π = q := TopCat.hom_ext (ContinuousMap.ext
    fun t => (hπ (f t)).trans ((hf t).trans (hq t).symm))
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (ν.ring (TopCat.of X)).gradedRing
  letI := (ν.ring (TopCat.of X)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  letI := (μ.ring (P W.underlyingReal)).gradedRing
  letI := (μ.ring (P W.underlyingReal)).algebra
  letI := (ν.ring (P W.underlyingReal)).gradedRing
  letI := (ν.ring (P W.underlyingReal)).algebra
  let p := (reduceStar μ ν (P W.underlyingReal)).comp (μ.pullback f).toRingHom
  have compat (a : HStar ℤ (TopCat.of X)) :
      p (μ.pullback π a) = ν.pullback q (reduceStar μ ν _ a) := by
    change reduceStar μ ν _ (μ.pullback f (μ.pullback π a)) = _
    rw [pullSquare μ π q f comm,reduceStar_natural]
  have image : p (DirectSum.of _ 2 x) = DirectSum.of _ 1 y ^ 2 := by
    change reduceStar μ ν _ (μ.pullback f (DirectSum.of _ 2 x)) = _
    rw [μ.pullback_homogeneous,reduceStar_of,pow_two,DirectSum.of_mul_of,
      (ν.ring _).product_eq]
    exact congrArg (DirectSum.of _ _) ((modTwo_spec _).unique (sq x y hx hy))
  have eq := squareComparison (realRank W) (μ.pullback π).toRingHom
    (ν.pullback q).toRingHom (reduceStar μ ν _) p compat _ _ image
    (complexCoeffs μ W) (realCoeffs ν W) ex ey by'.1
  exact ⟨evenOfCoefficients μ ν W _ (fun _ => reduceStar_spec μ ν) eq,
    oddOfCoefficients μ ν W _ eq⟩

/-- Change the finite indexing type, without transporting the bundles. -/
private lemma negativeReindex {A B D : Type*} [Ring A] [Ring B] [Ring D]
    {m r : ℕ} (e : r = m) (f : A →+* B) (g : A →+* D)
    (p : B →+* D) (comm : ∀ a, p (f a) = g a)
    (x : B) (y : D) (neg : p x = -y)
    (a : Fin m → A) (b : Fin r → A)
    (ha : x^m + expand f x m a = 0)
    (hb : y^r + expand g y r b = 0)
    (inj : Function.Injective (expand g y r)) (j : Fin r) :
    b j = (-1 : ℤ)^(r-j.val) • a (j.cast e) := by
  subst r
  exact congrFun (negativeComparison f g p comm x y neg a b ha hb inj) j

def NegativeMap (U : VBundle ℂ X) : Prop :=
  ∃ f : P U ⟶ P W, (∀ t : Projective U, (f t).base = t.base) ∧
    ∀ (x : H ℤ (P W) 2) (y : H ℤ (P U) 2),
      Euler W cStd x → Euler U cStd y → hPullback ℤ f 2 x = -y

lemma ofNegativeMap (cf : ProjectiveFormula.complexType.{w})
    (U : VBundle ℂ X)
    (e : U.rank = W.rank) (nm : NegativeMap W U) :
    ∀ i : ℕ, chern μ U i = (-1 : ℤ)^i • chern μ W i := by
  obtain ⟨π,x,hπ,hx,_,ex⟩ := presentationData μ cStd W (cf X W)
  obtain ⟨q,y,hq,hy,basis,ey⟩ := presentationData μ cStd U (cf X U)
  obtain ⟨f,hf,neg⟩ := nm
  have comm : f ≫ π = q := TopCat.hom_ext (ContinuousMap.ext
    fun t => (hπ (f t)).trans ((hf t).trans (hq t).symm))
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  letI := (μ.ring (P U)).gradedRing
  letI := (μ.ring (P U)).algebra
  have image : μ.pullback f (DirectSum.of _ 2 x) = -DirectSum.of _ 2 y := by
    rw [μ.pullback_homogeneous,neg x y hx hy,map_neg]
  exact conjugateOfCoefficients μ W U e
    (negativeReindex e (μ.pullback π).toRingHom (μ.pullback q).toRingHom
      (μ.pullback f).toRingHom (pullSquare μ π q f comm) _ _ image
      (complexCoeffs μ W) (complexCoeffs μ U) ex ey basis.1)

lemma rankOfRealIso (U : VBundle ℂ X) (x : X)
    (e : W.underlyingReal.Iso U.underlyingReal) : U.rank = W.rank := by
  have h := (e.equiv x).finrank_eq
  rw [VectorBundle.finrank_eq ℝ W.underlyingReal.F W.underlyingReal.E x,
    VectorBundle.finrank_eq ℝ U.underlyingReal.F U.underlyingReal.E x] at h
  change W.underlyingReal.rank = U.underlyingReal.rank at h
  rw [realRank,realRank] at h
  omega

lemma emptyCohomology [IsEmpty X] (i : ℕ) : Subsingleton (H R (TopCat.of X) i) := by
  constructor
  intro a b
  obtain ⟨_,x,rfl,_⟩ := ProjectiveFormula.rep_exists a
  obtain ⟨_,y,rfl,_⟩ := ProjectiveFormula.rep_exists b
  apply congrArg _
  apply cocycleValue_injective R (TopCat.of X) i
  apply (Finsupp.basisSingleOne : Module.Basis _ R _).ext
  intro s
  exact isEmptyElim (Top03Specs.LocalSingular.vertex s 0 : X)

end ProjectiveComparison

section LineMaps
open Bundles.Frames Bundle
variable {X : Type w} [TopologicalSpace X] {K L : Type} [RCLike K] [RCLike L]
  (V : VBundle K X) (U : VBundle L X)

/-- Local nonzero sections as provided by ProjectiveFormula.taut_section. -/
def LocalVectors : Prop :=
  ∀ p : Projective V, ∃ (s : Set (Projective V)) (v : ∀ q : Projective V, q.line.val),
    IsOpen s ∧ p ∈ s ∧ (∀ q, v q ≠ 0) ∧
    ContinuousOn (fun q => (⟨q,v q⟩ : Tautological V)) s

def spanOf {A : Type} [AddCommGroup A] [Module L A] (z : {v : A // v ≠ 0}) : Line L A :=
  ⟨Submodule.span L {z.val},finrank_span_singleton z.property⟩

def ContinuousSpan (L : Type) [RCLike L] : Prop :=
  ∀ n : ℕ, Continuous (spanOf (L := L) (A := Std L (n+1)))

lemma continuousSpanAll (hs : ContinuousSpan L) (r : ℕ) :
    Continuous (spanOf (L := L) (A := Std L r)) := by
  cases r with
  | succ n => exact hs n
  | zero =>
    haveI : IsEmpty {v : Std L 0 // v ≠ 0} :=
      ⟨fun v => v.property (Subsingleton.elim _ _)⟩
    exact continuous_of_discreteTopology

lemma continuousWithVector {Y : Type*} [TopologicalSpace Y] (hs : ContinuousSpan L)
    (p : Y → Projective U) (v : ∀ y, (p y).line.val)
    (hn : ∀ y, v y ≠ 0)
    (hv : Continuous (fun y => (⟨(p y).base,(v y).val⟩ : U.Total))) :
    Continuous p := by
  have hb : Continuous (Projective.base ∘ p) :=
    (FiberBundle.continuous_proj U.F U.E).comp hv
  apply chart_in U Projective.base (lineCoordinates U) p hb
  intro e he
  let S := {y // (p y).base ∈ e.baseSet}
  let l (y : S) := coordinates U e (p y.val).base y.property
  let z (y : S) : Std L U.rank := l y (v y.val).val
  have hz (y : S) : z y ≠ 0 :=
    (map_ne_zero_iff _ (l y).injective).mpr (Subtype.coe_injective.ne (hn y.val))
  have hc : Continuous z :=
    to_std U e (x := fun y : S => (p y.val).base) (fun y => y.property)
      (v := fun y => (v y.val).val) (hv.comp continuous_subtype_val)
  apply ((continuousSpanAll hs U.rank).comp (hc.subtype_mk hz)).congr
  intro y
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨_,(v y.val).property,rfl⟩
  · exact (spanOf (L := L) ⟨z y,hz y⟩).property.trans
      (lineCoordinates U e (p y.val) y.property).property.symm

/-- The real-to-complex inclusion and an inverse conjugate-linear isomorphism
both send nonzero vectors to nonzero vectors and lines into lines. -/
structure LineAction where
  vec : ∀ x, V.E x → U.E x
  cont : Continuous (fun z : V.Total => (⟨z.1,vec z.1 z.2⟩ : U.Total))
  nz : ∀ x v, v ≠ 0 → vec x v ≠ 0
  scale : ∀ x (c : K) v, ∃ d : L, vec x (c • v) = d • vec x v

namespace LineAction
variable {V U} (a : LineAction V U)

def image (p : Projective V) : Projective U :=
  let v := (finrank_eq_one_iff'.mp p.line.property).choose
  let h := (finrank_eq_one_iff'.mp p.line.property).choose_spec.1
  ⟨p.base,spanOf (L := L) ⟨a.vec p.base v.val,a.nz _ _ (Subtype.coe_injective.ne h)⟩⟩

lemma image_mem (p : Projective V) (u : p.line.val) :
    a.vec p.base u.val ∈ (a.image p).line.val := by
  let v := (finrank_eq_one_iff'.mp p.line.property).choose
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff'.mp p.line.property).choose_spec.2 u
  obtain ⟨d,hd⟩ := a.scale p.base c v.val
  exact Submodule.mem_span_singleton.mpr
    ⟨d,hd.symm.trans (congrArg (a.vec p.base) (congrArg Subtype.val hc))⟩

def send (p : Projective V) (u : p.line.val) : (a.image p).line.val :=
  ⟨_,a.image_mem p u⟩

lemma image_continuous (loc : LocalVectors V) (hs : ContinuousSpan L) :
    Continuous a.image := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨s,v,op,hp,hn,hv⟩ := loc p
  apply ContinuousOn.continuousAt _ (op.mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  let u (q : s) := a.send q.val (v q.val)
  apply continuousWithVector U hs _ u
  · intro q h
    exact a.nz _ _ (Subtype.coe_injective.ne (hn q.val)) (congrArg Subtype.val h)
  · have hc : Continuous (fun t : Tautological V =>
        (t.base,(⟨t.base.base,t.vector.val⟩ : V.Total))) := continuous_induced_dom
    exact a.cont.comp (hc.snd.comp (continuousOn_iff_continuous_domRestrict.mp hv))

end LineAction
end LineMaps
end JointTopology.Characteristic.Comparison
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.Characteristic.Comparison
open ProjectiveFormula P202.CupProduct P202Specs.SingularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
open Bundles.Frames
open scoped ComplexConjugate
variable {X : Type w} [TopologicalSpace X] {W U : VBundle ℂ X}

def complexSpan (W : VBundle ℂ X) : LineAction W.underlyingReal W where
  vec _ v := v
  cont := continuous_id
  nz _ _ h := h
  scale _ r _ := ⟨(r : ℂ),rfl⟩

def Anti (e : W.underlyingReal.Iso U.underlyingReal) : Prop :=
  ∀ x (c : ℂ) (v : W.E x), e.equiv x (c • v) =
    (fun u : U.E x => star c • u) (e.equiv x v)

lemma Anti.inverse {e : W.underlyingReal.Iso U.underlyingReal} (he : Anti e)
    (x : X) (c : ℂ) (v : U.E x) :
    (e.equiv x).symm (c • v) =
      (fun u : W.E x => star c • u) ((e.equiv x).symm v) := by
  apply (e.equiv x).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (he x (star c) ((e.equiv x).symm v)).symm
  rw [star_star,LinearEquiv.apply_symm_apply]

def antiAction (e : W.underlyingReal.Iso U.underlyingReal) (he : Anti e) :
    LineAction U W where
  vec x v := (e.equiv x).symm v
  cont := e.continuous_inv
  nz x _ h := (e.equiv x).symm.map_ne_zero_iff.mpr h
  scale x c v := ⟨star c,he.inverse x c v⟩

namespace Conjugation
variable (e : W.underlyingReal.Iso U.underlyingReal) (he : Anti e)
  (p : Projective U)

abbrev dest := (antiAction e he).image p

def restrict :
    ((dest e he p).line.val →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] (p.line.val →ₗ[ℂ] ℂ) where
  toFun l := {
    toFun v := conj (l ((antiAction e he).send p v))
    map_add' := by
      intro v w
      have ha : (antiAction e he).send p (v+w) =
          (antiAction e he).send p v + (antiAction e he).send p w :=
        Subtype.ext ((e.equiv _).symm.map_add v.val w.val)
      rw [ha,map_add,map_add]
    map_smul' := by
      intro c v
      have hm : (antiAction e he).send p (c • v) =
          star c • (antiAction e he).send p v := Subtype.ext (he.inverse _ _ _)
      rw [hm,map_smul,smul_eq_mul,map_mul]
      simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma restrict_inj : Function.Injective (restrict e he p) := by
  intro l k h
  obtain ⟨v,hv,_⟩ := finrank_eq_one_iff'.mp p.line.property
  let w := (antiAction e he).send p v
  have hw : w ≠ 0 := fun z =>
    (antiAction e he).nz _ _ (Subtype.coe_injective.ne hv) (congrArg Subtype.val z)
  have eq : l w = k w := (starRingEnd ℂ).injective (DFunLike.congr_fun h v)
  apply LinearMap.ext
  intro t
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp (dest e he p).line.property t
  rw [map_smul,map_smul,eq]

def dual : ((dest e he p).line.val →ₗ[ℂ] ℂ) ≃+ (p.line.val →ₗ[ℂ] ℂ) :=
  AddEquiv.ofBijective (restrict e he p).toAddMonoidHom
    ⟨restrict_inj e he p,by
      intro l
      obtain ⟨v,hv,_⟩ := finrank_eq_one_iff'.mp p.line.property
      let w := (antiAction e he).send p v
      have hw : w ≠ 0 := fun z =>
        (antiAction e he).nz _ _ (Subtype.coe_injective.ne hv) (congrArg Subtype.val z)
      obtain ⟨k,hk⟩ := Module.Projective.exists_dual_eq_one ℂ hw
      refine ⟨conj (l v) • k,?_⟩
      change restrict e he p _ = l
      apply LinearMap.ext
      intro u
      obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp p.line.property u
      rw [map_smul,l.map_smul c v]
      change c • conj ((conj (l v) • k) w) = _
      simp [hk]⟩


open LinearSignSpec DiskSpec P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open LocalSystems EulerSpec
attribute [-instance] AddCommGroup.toIntModule

def flip {n : ℕ} (h : n = 2) : E n ≃L[ℝ] E n := by
  subst n
  let j := ProjectiveDualExistence.complexStd.toContinuousLinearEquiv
  exact (j.trans Complex.conjCLE).trans j.symm

lemma flip_apply {n : ℕ} (h : n = 2) (z : E n) :
    cStd (h ▸ flip h z) = conj (cStd (h ▸ z)) := by
  subst n
  let j := ProjectiveDualExistence.complexStd.toContinuousLinearEquiv
  exact j.apply_symm_apply (Complex.conjCLE (j z))

lemma flip_sign {n : ℕ} (h : n = 2) : sign (flip h) = -1 := by
  subst n
  let j := ProjectiveDualExistence.complexStd.toContinuousLinearEquiv
  have eq : LinearEquiv.det (flip rfl).toLinearEquiv = Complex.conjCLE.toLinearEquiv.det :=
    LinearEquiv.det_conj Complex.conjCLE.toLinearEquiv j.symm.toLinearEquiv
  rw [sign,eq]
  change (if 0 < (LinearEquiv.det Complex.conjAe.toLinearEquiv).val then (1 : ℤ) else -1) = -1
  simp

variable (hc : Continuous (dest e he)) (D : DualData W ℤ cStd)

def mapBase : C(Projective U,Projective W) := ⟨_,hc⟩

lemma evaluation :
    Continuous (fun z : {z : (D.W.pullback (mapBase e he hc)).Total × Tautological U //
      z.1.1 = z.2.base} =>
      ((D.identify (dest e he z.val.2.base)).trans (dual e he z.val.2.base))
        (z.property ▸ z.val.1.2) z.val.2.vector) := by
  let f := mapBase e he hc
  let T : Tautological U → Tautological W :=
    fun t => ⟨f t.base,(antiAction e he).send t.base t.vector⟩
  have ht : Continuous T := by
    have h : Continuous (fun t : Tautological U =>
        (t.base,(⟨t.base.base,t.vector.val⟩ : U.Total))) := continuous_induced_dom
    exact continuous_induced_rng.mpr
      ((hc.comp h.fst).prodMk ((antiAction e he).cont.comp h.snd))
  let A := {z : (D.W.pullback f).Total × Tautological U // z.1.1 = z.2.base}
  let B := {z : D.W.Total × Tautological W // z.1.1 = z.2.base}
  let F : A → B := fun z => ⟨(⟨f z.val.1.1,z.val.1.2⟩,T z.val.2),congrArg f z.property⟩
  have hF : Continuous F :=
    (((Pullback.continuous_lift D.W.F D.W.E f).comp continuous_subtype_val.fst).prodMk
      (ht.comp continuous_subtype_val.snd)).subtype_mk _
  apply (Complex.continuous_conj.comp (D.evaluation.comp hF)).congr
  rintro ⟨⟨⟨p,v⟩,⟨q,u⟩⟩,hp⟩
  change p = q at hp
  subst p
  rfl

def reverseData (O : BOrientationSpec.Orientation (D.W.pullback (mapBase e he hc)))
    (η : O.system ≅ pullback (TopCat.ofHom (mapBase e he hc)) D.O.system)
    (hη : ∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) = D.O.fiber (dest e he x) z) :
    DualData U ℤ cStd where
  W := D.W.pullback (mapBase e he hc)
  rank := D.rank
  pos := D.pos
  identify q := (D.identify (dest e he q)).trans (dual e he q)
  scalar := by
    intro q t v
    change restrict e he q (D.identify (dest e he q) (t • (v : D.W.E (dest e he q)))) = (RCLike.ofReal t : ℂ) • restrict e he q (D.identify _ v)
    rw [D.scalar,map_smulₛₗ]
    simp
  evaluation := evaluation e he hc D
  O := O
  φ := -(η.hom ≫ Functor.whiskerLeft (FundamentalGroupoid.map (mapBase e he hc)) D.φ)
  normalized := by
    intro q
    obtain ⟨b,l,hl,hb,hφ⟩ := D.normalized (dest e he q)
    refine ⟨(flip D.rank).trans b,dual e he q l,(dual e he q).map_ne_zero_iff.mpr hl,?_,?_⟩
    · intro z
      change restrict e he q (D.identify _ (b (flip D.rank z))) = _ • restrict e he q l
      rw [hb,map_smulₛₗ,flip_apply,starRingEnd_self_apply]
    · intro g hg
      obtain ⟨a,⟨ha,_⟩,_⟩ := (BOrientation.fiber D.W (dest e he q)).1 b
      have ht := BOrientation.transition D.W (dest e he q) ((flip D.rank).trans b) b g a hg ha
      have eq : ((flip D.rank).trans b).trans b.symm = flip D.rank := by ext; simp
      rw [eq,flip_sign,neg_one_zsmul] at ht
      change -((D.φ.app ⟨dest e he q⟩) (η.hom.app ⟨q⟩ (O.fiber q g))) = (1 : ℤ)
      rw [hη,ht,map_neg,map_neg,hφ _ ha,neg_neg]

end Conjugation

section Double
variable (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) (V : VBundle ℝ X)

lemma rankDouble (h : V.rank = 1) : (V.sum V).rank = 2 := by
  change Module.finrank ℝ (V.F × V.F) = 2
  rw [Module.finrank_prod]
  change V.rank + V.rank = 2
  omega

private lemma singleSum {n : ℕ} (h : n = 1) {A : Type*} [AddCommMonoid A]
    (f : Fin n → A) : ∑ i, f i = f ⟨n-1,by omega⟩ := by
  subst n
  exact Fintype.sum_unique f

private lemma classAtRank {i : ℕ} (hi : 0 < i) (h : i ≤ V.rank) :
    DirectSum.of _ _ (sw ν V i) =
      liftCoeff V (coeff ν rStd V) ⟨V.rank-i,by omega⟩ := by
  exact liftAt ν rStd V i hi h

lemma squareWhitney (wh : whitneyRealType.{w}) (h : V.rank = 1) :
    sw ν (V.sum V) 2 = (ν.ring (TopCat.of X)).product 1 1 (sw ν V 1) (sw ν V 1) := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  have t : total ν rStd V = 1 + DirectSum.of _ _ (sw ν V 1) := by
    unfold total
    rw [singleSum h,classAtRank ν V (i := 1) one_pos h.ge]
  have he : total ν rStd (V.sum V) = total ν rStd V * total ν rStd V := wh ν V V
  rw [t,add_mul,one_mul,mul_add,mul_one (DirectSum.of _ _ (sw ν V 1)),DirectSum.of_mul_of,(ν.ring _).product_eq] at he
  have h2 := rankDouble V h
  let ev : HStar (ZMod 2) (TopCat.of X) →+ H (ZMod 2) (TopCat.of X) 2 := DFinsupp.evalAddMonoidHom (β := H (ZMod 2) (TopCat.of X)) 2
  have same (a : H (ZMod 2) (TopCat.of X) 2) : ev (DirectSum.of _ 2 a) = a := DirectSum.of_eq_same 2 a
  have diff {n : ℕ} (a : H (ZMod 2) (TopCat.of X) n) (h : 2 ≠ n) : ev (DirectSum.of _ n a) = 0 := DirectSum.of_eq_of_ne n 2 a h
  have top : ev (total ν rStd (V.sum V)) = sw ν (V.sum V) 2 := by
    let j : Fin (V.sum V).rank := ⟨(V.sum V).rank-2,by omega⟩
    have unit : ev 1 = 0 := by
      rw [← DirectSum.of_zero_one]
      exact diff (n := 0) GradedMonoid.GOne.one (by decide)
    unfold total
    rw [map_add,unit,zero_add,map_sum,Finset.sum_eq_single j]
    · have a := classAtRank ν (V.sum V) (i := 2) (by decide) h2.ge
      change ev (liftCoeff _ _ _) = _
      rw [← a]
      exact same _
    · intro i _ ne
      apply diff
      intro e
      apply ne
      apply Fin.ext
      dsimp [j]; omega
    · simp
  rw [← top,he]
  have unit : ev 1 = 0 := by
    rw [← DirectSum.of_zero_one]
    exact diff (n := 0) GradedMonoid.GOne.one (by decide)
  have lin : ev (DirectSum.of _ _ (sw ν V 1)) = 0 :=
    diff (sw ν V 1) (by decide)
  rw [map_add,map_add,map_add,unit,lin,zero_add,zero_add,zero_add]
  exact same _

end Double

section EulerTransport
open LocalSystems EulerSpec
open Top03Specs.LocalSingular (vertex)
attribute [-instance] AddCommGroup.toIntModule

lemma eqFromRep {Y : TopCat.{w}} {R : Type} [CommRing R] {n m : ℕ}
    (e : n = m) {a b : H R Y m} {f}
    (ha : Rep (n := n) (e.symm ▸ a) f) (hb : Rep (n := n) (e.symm ▸ b) f) :
    a = b := by
  subst n
  exact rep_unique ha hb

lemma repNeg {Y : TopCat.{w}} {n m : ℕ} (e : n = m) {a : H ℤ Y m} {f}
    (h : Rep (n := n) (e.symm ▸ a) f) :
    Rep (n := n) (e.symm ▸ -a) (fun s => -f s) := by
  subst n
  obtain ⟨x,rfl,hx⟩ := h
  refine ⟨-x,map_neg _ _,fun s => ?_⟩
  change cocycleValueLinear ℤ Y m (-x) _ = _
  rw [map_neg,LinearMap.neg_apply]
  exact congrArg Neg.neg (hx s)

lemma spanContinuous : ContinuousSpan ℂ :=
  fun _ => ProjectiveFormula.spanLine_cont

namespace Conjugation
lemma negativeMap (e : W.underlyingReal.Iso U.underlyingReal) (he : Anti e) :
    NegativeMap W U := by
  have hc : Continuous (dest e he) :=
    (antiAction e he).image_continuous (taut_section U) spanContinuous
  let f := mapBase e he hc
  refine ⟨TopCat.ofHom f,fun _ => rfl,?_⟩
  intro x y hx hy
  obtain ⟨D⟩ := hx.1
  let V := D.W.pullback f
  obtain ⟨O⟩ := BOrientation.assembly V
  let l := fun p => ContinuousLinearEquiv.refl ℝ (D.W.E (f p))
  obtain ⟨η,hη,hp,_⟩ := EulerLaws.natural V O D.W D.O f l
    (Pullback.continuous_lift _ _ _) rfl D.pos ℤ
  have hη' : ∀ q z, η.hom.app ⟨q⟩ (O.fiber q z) = D.O.fiber (dest e he q) z := by
    intro q z
    rw [hη]
    have hi : LinearSignSpec.induced (l q) = 𝟙 _ := by apply P202Specs.RelativeSingularChains.PairMap.ext; rfl
    unfold ThomClassSpec.homologyMap
    rw [hi]
    erw [(P202Specs.RelativeSingularChains.relativeHomologyFunctor ℤ ℤ (V.rank : ℤ)).map_id]
    rfl
  let C := reverseData e he hc D O η hη'
  have pull : IsImage (-C.φ) (integralEuler C.W C.O C.pos) C.rank
      (hPullback ℤ (TopCat.ofHom f) 2 x) := by
    refine image_pullback _ D.φ f η ?_ C.pos C.rank D.rank hp (hx.2 D)
    intro q v
    change -(-((D.φ.app ⟨f q⟩) (η.hom.app ⟨q⟩ (η.inv.app ⟨q⟩ v)))) = _
    rw [neg_neg]
    exact congrArg (D.φ.app ⟨f q⟩) (ConcreteCategory.congr_hom (η.inv_hom_id_app ⟨q⟩) v)
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler C.W C.O C.pos)
  exact eqFromRep C.rank (pull a ha) (repNeg C.rank (a := y) (hy.2 C a ha))
end Conjugation
end EulerTransport

end JointTopology.Characteristic.Comparison
namespace JointTopology.Characteristic
open Comparison

theorem comparisonConjugate_conditional : comparisonConjugateType.{w} := by
  intro μ X _ W U hc i
  obtain ⟨e,he⟩ := hc
  cases isEmpty_or_nonempty X with
  | inl h =>
    have := emptyCohomology (X := X) (R := ℤ) (2*i)
    exact Subsingleton.elim _ _
  | inr h =>
    exact ofNegativeMap μ W ProjectiveFormula.complex U (rankOfRealIso W U h.some e)
      (Conjugation.negativeMap e he) i
end JointTopology.Characteristic
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.Characteristic.Comparison
open ProjectiveFormula P202.CupProduct P202Specs.SingularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
open Bundles.Frames
variable {X : Type w} [TopologicalSpace X] (W : VBundle ℂ X)

namespace Realification

def spanProjection : C(Projective W.underlyingReal, Projective W) :=
  ⟨(complexSpan W).image,(complexSpan W).image_continuous
    (taut_section W.underlyingReal) spanContinuous⟩

variable (C : DualData W.underlyingReal (ZMod 2) rStd) (D : DualData W ℤ cStd)

lemma send_ne (p : Projective W.underlyingReal) (v : p.line.val) (hv : v ≠ 0) :
    (complexSpan W).send p v ≠ 0 := by
  intro h
  exact (complexSpan W).nz _ _ (Subtype.coe_injective.ne hv) (congrArg Subtype.val h)

def doubleMap (p : Projective W.underlyingReal) :
    (C.W.sum C.W).E p ≃L[ℝ] D.W.E (spanProjection W p) :=
  let v := (finrank_eq_one_iff'.mp p.line.property).choose
  let hv := (finrank_eq_one_iff'.mp p.line.property).choose_spec.1
  let a := evalIso _ C p v hv
  let b := evalIso _ D (spanProjection W p) ((complexSpan W).send p v) (send_ne W p v hv)
  ((a.prodCongr a).trans Complex.equivRealProdCLM.symm).trans b.symm

lemma double_eval (p : Projective W.underlyingReal) (z : (C.W.sum C.W).E p)
    (v : p.line.val) :
    D.identify (spanProjection W p) (doubleMap W C D p z) ((complexSpan W).send p v) =
      (C.identify p z.1 v : ℂ) + (C.identify p z.2 v : ℂ) * Complex.I := by
  let u := (finrank_eq_one_iff'.mp p.line.property).choose
  have hu := (finrank_eq_one_iff'.mp p.line.property).choose_spec.1
  let a := evalIso _ C p u hu
  let b := evalIso _ D (spanProjection W p) ((complexSpan W).send p u) (send_ne W p u hu)
  have eq : D.identify (spanProjection W p) (doubleMap W C D p z) ((complexSpan W).send p u) =
      (C.identify p z.1 u : ℂ) + (C.identify p z.2 u : ℂ) * Complex.I :=
    (b.apply_symm_apply (Complex.equivRealProdCLM.symm ((a.prodCongr a) z))).trans
      (Complex.equivRealProdCLM_symm_apply _)
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp p.line.property v
  have h : (complexSpan W).send p (c • u) = (c : ℂ) • (complexSpan W).send p u := rfl
  rw [h,map_smul,eq,map_smul,map_smul]
  simp only [smul_eq_mul,Complex.ofReal_mul]
  ring

lemma double_cont :
    Continuous (fun z : (C.W.sum C.W).Total =>
      (⟨spanProjection W z.1,doubleMap W C D z.1 z.2⟩ : D.W.Total)) := by
  let f := spanProjection W
  let S := C.W.sum C.W
  have hp : Continuous (fun z : S.Total => z.1) := FiberBundle.continuous_proj _ _
  have hc : Continuous (fun z : S.Total =>
      ((⟨z.1,z.2.1⟩ : C.W.Total),(⟨z.1,z.2.2⟩ : C.W.Total))) := continuous_induced_dom
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨s,v,ho,hz,hn,hv⟩ := taut_section W.underlyingReal z.1
  have op := ho.preimage hp
  apply ContinuousOn.continuousAt _ (op.mem_nhds hz)
  have ht : ContinuousOn (fun z : S.Total => (⟨z.1,v z.1⟩ : Tautological W.underlyingReal))
      (S.proj ⁻¹' s) := hv.comp hp.continuousOn (fun _ h => h)
  refine lift_by_evaluation W D (f.continuous.comp hp)
    (fun z => (complexSpan W).send z.1 (v z.1)) (fun z => send_ne W _ _ (hn _))
    (fun z => doubleMap W C D z.1 z.2) op ?_ ?_
  · have hu : Continuous (fun t : Tautological W.underlyingReal =>
        (t.base,(⟨t.base.base,t.vector.val⟩ : W.underlyingReal.Total))) := continuous_induced_dom
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.mpr
      (((f.continuous.comp hp).comp continuous_subtype_val).prodMk
        (hu.snd.comp (continuousOn_iff_continuous_domRestrict.mp ht)))
  · have cr := eval_continuousOn _ C (f := fun z : S.Total => z.1)
      (fun z => v z.1) (fun z => z.2.1) ht hc.fst.continuousOn
    have ci := eval_continuousOn _ C (f := fun z : S.Total => z.1)
      (fun z => v z.1) (fun z => z.2.2) ht hc.snd.continuousOn
    exact ((Complex.continuous_ofReal.comp_continuousOn cr).add
      ((Complex.continuous_ofReal.comp_continuousOn ci).mul continuousOn_const)).congr
        (fun z _ => double_eval W C D z.1 z.2 _)
end Realification

section ModTwoEuler
open LinearSignSpec P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open LocalSystems EulerSpec
attribute [-instance] AddCommGroup.toIntModule
variable (ν : NaturalCohomologyRing.{0,w} (ZMod 2))

lemma readSW (tr : topRealType.{w}) (V : VBundle ℝ X) (O : BOrientationSpec.Orientation V)
    {d : ℕ} (h : V.rank = d) (hr : 0 < V.rank) :
    ∃ φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)),
      (∀ x a, IsGenerator ℤ a → φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2)) ∧
      IsImage φ (integralEuler V O hr) h (Nat.one_mul d ▸ sw ν V d) := by
  subst d
  obtain ⟨φ,hφ,rφ⟩ := (tr ν V).2 hr O
  exact ⟨φ,hφ,rφ⟩

lemma imageUnique {Y : Type w} [TopologicalSpace Y] {n d : ℕ}
    {A : System.{0,0,w} ℤ Y} {φ : A ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ (ZMod 2))}
    {c : ThomSpec.localH ℤ (base Y) A n} {h : n = d} {a b : H (ZMod 2) (TopCat.of Y) d}
    (ha : IsImage φ c h a) (hb : IsImage φ c h b) : a = b := by
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ c
  exact eqFromRep h (ha x hx) (hb x hx)

lemma modTwoFrames {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace B] [AddCommGroup B] [Module ℝ B] {n m : ℕ} (e : n = m)
    (a : A ≃L[ℝ] B) (u : DiskSpec.E n ≃L[ℝ] A) (v : DiskSpec.E m ≃L[ℝ] B)
    (φ : relativeHomology ℤ ℤ (localPair A 0) n →ₗ[ℤ] ZMod 2)
    (ψ : relativeHomology ℤ ℤ (localPair B 0) m →ₗ[ℤ] ZMod 2)
    (hφ : ∀ g, IsGenerator ℤ g → φ g = 1)
    (hψ : ∀ g, Oriented ℤ v 1 g → ψ g = 1)
    (z : relativeHomology ℤ ℤ (localPair A 0) n) :
    φ z = ψ (cast (congrArg (fun k : ℕ => ↥(relativeHomology ℤ ℤ (localPair B 0) k))
      e) ((relativeHomologyFunctor ℤ ℤ n).map (induced a) z)) := by
  subst m
  obtain ⟨g,⟨hg,gen⟩,_⟩ := DLinearSign.generators ℤ _ _ u 1
  obtain ⟨b,⟨hb,_⟩,_⟩ := DLinearSign.generators ℤ _ _ v 1
  obtain ⟨k,hk⟩ := gen.2 z
  have act := DLinearSign.action ℤ _ _ _ u v a 1 1 g b hg hb
  rw [Units.val_one,one_mul,one_mul] at act
  have hs : (sign ((u.trans a).trans v.symm) : ZMod 2) = 1 := by
    unfold sign
    split <;> norm_num
    decide
  have eq : k • g = z :=
    (int_smul_eq_zsmul (inferInstance : Module ℤ (relativeHomology ℤ ℤ (localPair A 0) n)) _ _).symm.trans hk
  simp only [cast_eq,← eq,map_zsmul,act,hφ g gen,hψ b hb,zsmul_eq_mul,hs,mul_one]

lemma lineGenerator (tr : topRealType.{w})
    (C : DualData W.underlyingReal (ZMod 2) rStd) (y : H (ZMod 2) (P W.underlyingReal) 1)
    (hy : Euler W.underlyingReal rStd y) :
    sw ν C.W 1 = y := by
  obtain ⟨φ,hφ,rφ⟩ := readSW ν tr C.W C.O C.rank C.pos
  have eq : φ = C.φ := by
    ext p a
    obtain ⟨b,_,_,_,hb⟩ := C.normalized p.as
    obtain ⟨g,⟨hg,gen⟩,_⟩ := (BOrientation.fiber C.W p.as).1 b
    obtain ⟨z,hz⟩ := (C.O.fiber p.as).surjective a
    obtain ⟨k,hk⟩ := gen.2 z
    dsimp only at hk
    rw [← hz,← hk,(C.O.fiber p.as).map_smul k g,(φ.app p).hom.map_smul k _,
      (C.φ.app p).hom.map_smul k _,hφ _ g gen,hb g hg]
  subst φ
  exact imageUnique rφ (hy.2 C)

def castMap (Y : TopCat.{w}) :
    constant Y (ModuleCat.of ℤ ℤ) ⟶ constant Y (ModuleCat.of ℤ (ZMod 2)) :=
  Functor.whiskerLeft (𝟭 (FundamentalGroupoid Y))
    ((Functor.const (FundamentalGroupoid Y)).map
      (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap))

lemma castImage (D : DualData W ℤ cStd) (x : H ℤ (P W) 2) (hx : Euler W cStd x) :
    IsImage (D.φ ≫ castMap _) (integralEuler D.W D.O D.pos) D.rank (modTwo _ 2 x) := by
  intro a ha
  have aux {n m : ℕ} (e : n = m) (z : H ℤ (P W) m) :
      Reduces (n := n) (e.symm ▸ z) (e.symm ▸ modTwo _ m z) := by
    subst m; exact modTwo_spec _
  exact aux D.rank x _ (hx.2 D a ha)

end ModTwoEuler

namespace Realification
open LocalSystems EulerSpec
attribute [-instance] AddCommGroup.toIntModule

lemma squareMap (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    (tr : topRealType.{w}) (wh : whitneyRealType.{w}) : SquareMap ν W := by
  let f := spanProjection W
  refine ⟨TopCat.ofHom f,fun _ => rfl,?_⟩
  intro x y hx hy
  obtain ⟨C⟩ := hy.1
  obtain ⟨D⟩ := hx.1
  let S := C.W.sum C.W
  have hs : S.rank = 2 := rankDouble C.W C.rank
  have pos : 0 < S.rank := by omega
  obtain ⟨O⟩ := BOrientation.assembly S
  obtain ⟨φ,hφ,rφ⟩ := readSW ν tr S O hs pos
  let ψ := D.φ ≫ castMap (P W)
  have compat (p : Projective W.underlyingReal) (z : BOrientationSpec.H S p) :
      φ.app ⟨p⟩ (O.fiber p z) = ψ.app ⟨f p⟩ (D.O.fiber (f p)
        (ThomClassSpec.homologyMap S D.W f (doubleMap W C D) (hs.trans D.rank.symm) p z)) := by
    let u := BOrientationSpec.frame S (BOrientation.center S p) p (BOrientation.mem S p)
    obtain ⟨v,_,_,_,hv⟩ := D.normalized (f p)
    refine modTwoFrames (hs.trans D.rank.symm) (doubleMap W C D p) u v
      ((φ.app ⟨p⟩).hom.comp (O.fiber p).toLinearMap)
      ((ψ.app ⟨f p⟩).hom.comp (D.O.fiber (f p)).toLinearMap) (hφ p) ?_ z
    intro g hg
    change Int.cast (R := ZMod 2) (D.φ.app ⟨f p⟩ (D.O.fiber (f p) g)) = 1
    rw [hv g hg,Int.cast_one]
  have im := image_of_bundle_map S O D.W D.O φ ψ f (doubleMap W C D)
    (double_cont W C D) pos D.pos hs D.rank compat (castImage W D x hx)
  have eq : sw ν (C.W.sum C.W) 2 = hPullback (ZMod 2) (TopCat.ofHom f) 2 (modTwo _ 2 x) :=
    imageUnique rφ im
  rw [squareWhitney ν C.W wh C.rank,lineGenerator W ν tr C y hy] at eq
  rw [eq]
  exact (modTwo_spec x).pull (TopCat.ofHom f)

end Realification
end JointTopology.Characteristic.Comparison

namespace JointTopology.Characteristic
open Comparison

theorem comparisonEven_conditional :
    topRealType.{w} → whitneyRealType.{w} → comparisonEvenType.{w} := by
  intro tr wh μ ν X _ W i
  exact (ofSquareMap μ ν W ProjectiveFormula.complex ProjectiveFormula.real
    (Realification.squareMap W ν tr wh)).1 i

theorem comparisonOdd_conditional :
    topRealType.{w} → whitneyRealType.{w} → comparisonOddType.{w} := by
  intro tr wh ν X _ W i
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,w} ℤ
  exact (ofSquareMap μ ν W ProjectiveFormula.complex ProjectiveFormula.real
    (Realification.squareMap W ν tr wh)).2 i

end JointTopology.Characteristic

universe v8_closure_c92997551ffafd33_u0
theorem _root_.«JointTopology».«Characteristic».«comparisonComplex» : _root_.«JointTopology».«Characteristic».«comparisonComplexType».{v8_closure_c92997551ffafd33_u0} :=
  @_root_.«JointTopology».«Characteristic».«comparisonComplex_conditional».{v8_closure_c92997551ffafd33_u0} (@_root_.«JointTopology».«Characteristic».«topComplex».{v8_closure_c92997551ffafd33_u0})
theorem _root_.«JointTopology».«Characteristic».«comparisonConjugate» : _root_.«JointTopology».«Characteristic».«comparisonConjugateType».{v8_closure_c92997551ffafd33_u0} :=
  @_root_.«JointTopology».«Characteristic».«comparisonConjugate_conditional».{v8_closure_c92997551ffafd33_u0}
theorem _root_.«JointTopology».«Characteristic».«comparisonEven» : _root_.«JointTopology».«Characteristic».«comparisonEvenType».{v8_closure_c92997551ffafd33_u0} :=
  @_root_.«JointTopology».«Characteristic».«comparisonEven_conditional».{v8_closure_c92997551ffafd33_u0} (@_root_.«JointTopology».«Characteristic».«topReal».{v8_closure_c92997551ffafd33_u0}) (@_root_.«JointTopology».«Characteristic».«whitneyReal».{v8_closure_c92997551ffafd33_u0})
theorem _root_.«JointTopology».«Characteristic».«comparisonOdd» : _root_.«JointTopology».«Characteristic».«comparisonOddType».{v8_closure_c92997551ffafd33_u0} :=
  @_root_.«JointTopology».«Characteristic».«comparisonOdd_conditional».{v8_closure_c92997551ffafd33_u0} (@_root_.«JointTopology».«Characteristic».«topReal».{v8_closure_c92997551ffafd33_u0}) (@_root_.«JointTopology».«Characteristic».«whitneyReal».{v8_closure_c92997551ffafd33_u0})
theorem _root_.«JointTopology».«Characteristic».«comparisonReal» : _root_.«JointTopology».«Characteristic».«comparisonRealType».{v8_closure_c92997551ffafd33_u0} :=
  @_root_.«JointTopology».«Characteristic».«comparisonReal_conditional».{v8_closure_c92997551ffafd33_u0} (@_root_.«JointTopology».«Characteristic».«topReal».{v8_closure_c92997551ffafd33_u0})
