import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveProducts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_4
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Expand
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace JointTopology.OrientedTorus
set_option linter.style.haveILetI false
section Roots
open MvPolynomial
variable {K : Type} [CommRing K] {n : ℕ}

private def sqLast (K : Type) [CommRing K] (n : ℕ) : Pol K (n+1) →ₐ[K] Pol K (n+1) :=
  aeval (fun i => if i = Fin.last n then X i ^ 2 else X i)

private lemma splitLast (p : Pol K (n+1)) :
    ∃ a b, p = sqLast K n a + X (Fin.last n) * sqLast K n b := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,0,by simp [sqLast]⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    exact ⟨a+c,b+d,by rw [map_add,map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,rfl⟩ := hp
    by_cases h : i = Fin.last n
    · subst i
      refine ⟨X (Fin.last n) * b,a,?_⟩
      rw [map_mul,show sqLast K n (X (Fin.last n)) = X (Fin.last n) ^ 2 by simp [sqLast]]
      ring
    · refine ⟨a * X i,b * X i,?_⟩
      rw [map_mul,map_mul (sqLast K n) b, show sqLast K n (X i) = X i by simp [sqLast,h]]
      ring

private lemma separate (ht : IsUnit (2 : K)) (a b : Pol K (n+1))
    (h : expand 2 a + volume K (n+1) * expand 2 b = 0) : a = 0 ∧ b = 0 := by
  let s : Pol K (n+1) →ₐ[K] Pol K (n+1) :=
    aeval (fun i => if i = 0 then -X i else X i)
  have he : s.comp (expand 2) = expand 2 := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = 0 <;> simp [s,hi]
  have hx (p : Pol K (n+1)) : s (expand 2 p) = expand 2 p := DFunLike.congr_fun he p
  have hv : s (volume K (n+1)) = -volume K (n+1) := by
    simp [volume,Fin.prod_univ_succ,s]
  have h' := congrArg s h
  rw [map_add,map_mul,hx,hx,hv,map_zero] at h'
  have ha : expand 2 a = 0 := by
    have hu : IsUnit (2 : Pol K (n+1)) := by simpa only [map_ofNat] using ht.map (C : K →+* Pol K (n+1))
    apply hu.mul_right_inj.mp
    linear_combination h + h'
  rw [ha,zero_add] at h
  have reg : IsRegular (volume K (n+1)) := IsRegular.prod fun _ _ => isRegular_X
  have hb := reg.left (h.trans (mul_zero _).symm)
  exact ⟨(expand_eq_zero (by decide : 0 < 2)).mp ha,(expand_eq_zero (by decide : 0 < 2)).mp hb⟩

theorem injectiveOnRoots (ht : IsUnit (2 : K)) (r : Pol K (n+1) →ₐ[K] Pol K (n+1))
    (lo : ∀ i : Fin n, r (X i.castSucc) = sigma K (n+1) (i.val+1))
    (top : r (X (Fin.last n)) = volume K (n+1)) : Function.Injective r := by
  let t := (symmetricSubalgebra (Fin (n+1)) K).val.comp
    (esymmAlgEquiv (Fin (n+1)) K (Fintype.card_fin _)).toAlgHom
  have tx (i : Fin (n+1)) : t (X i) = esymm (Fin (n+1)) K (i.val+1) := by
    simp [t,esymmAlgHom]
  have comp : r.comp (sqLast K n) = (expand 2).comp t := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,tx]
    induction i using Fin.lastCases with
    | cast i => simp [sqLast,lo,sigma]
    | last =>
      have e : esymm (Fin (n+1)) K (n+1) = volume K (n+1) := by
        have hc := Finset.powersetCard_self (Finset.univ : Finset (Fin (n+1)))
        rw [Finset.card_univ,Fintype.card_fin] at hc
        simp [esymm,hc,volume]
      simp [sqLast,top,e,volume,Finset.prod_pow]
  have hsq (p) : r (sqLast K n p) = expand 2 (t p) := DFunLike.congr_fun comp p
  have inj : Function.Injective t := fun _ _ h =>
    (esymmAlgEquiv (Fin (n+1)) K (Fintype.card_fin _)).injective (Subtype.ext h)
  intro p q h
  have hz : r (p-q) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨a,b,hab⟩ := splitLast (p-q)
  rw [hab,map_add,map_mul,top,hsq,hsq] at hz
  obtain ⟨ha,hb⟩ := separate ht _ _ hz
  apply sub_eq_zero.mp
  rw [hab,inj (ha.trans (map_zero t).symm),inj (hb.trans (map_zero t).symm)]
  simp

theorem injectivePresentation (ht : IsUnit (2 : K))
    (r : Polynomial (Pol K n) →ₐ[K] Pol K (n+1))
    (lo : ∀ i : Fin n, r (Polynomial.C (X i)) = sigma K (n+1) (i.val+1))
    (top : r Polynomial.X = volume K (n+1)) : Function.Injective r := by
  let e := (renameEquiv K (finRotate (n+1))).trans (finSuccEquiv K n)
  have inj : Function.Injective (r.comp e.toAlgHom) := by
    apply injectiveOnRoots ht
    · intro i
      have he : finRotate (n+1) i.castSucc = i.succ := by
        exact finRotate_of_lt i.isLt
      simp [e,he,finSuccEquiv_X_succ,lo]
    · simp [e,finSuccEquiv_X_zero,top]
  intro a b hab
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  exact congrArg e (inj hab)
end Roots
section Coordinates
open MvPolynomial
variable {K : Type} [CommRing K] {n : ℕ}
private lemma orderedMul {A : Type} [Ring A] (x : Fin n → A)
    (hc : ∀ i j, Commute (x i) (x j)) (d : Fin n → ℕ) (j : Fin n) :
    (List.ofFn fun i => x i ^ (d i + if j = i then 1 else 0)).prod =
      (List.ofFn fun i => x i ^ d i).prod * x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have h : Commute (x 0) (List.ofFn fun i : Fin n => x i.succ ^ d i.succ).prod := by
        apply Commute.list_prod_right
        intro y hy
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
        exact (hc _ _).pow_right _
      simp [List.ofFn_succ,pow_succ,mul_assoc,Ne.symm (Fin.succ_ne_zero _),h.eq]
    | succ j =>
      simpa [List.ofFn_succ,mul_assoc] using congrArg (fun y => x 0 ^ d 0 * y)
        (ih (fun i => x i.succ) (fun i j => hc _ _) (fun i => d i.succ) j)

theorem polynomialOfBasis {A : Type} [Ring A] [Algebra K A] (x : Fin n → A)
    (hc : ∀ i j, Commute (x i) (x j))
    (b : Module.Basis (Fin n →₀ ℕ) K A)
    (hb : ∀ d, b d = (List.ofFn fun i => x i ^ d i).prod) :
    ∃ D : Pol K n ≃ₐ[K] A, ∀ i, D (X i) = x i := by
  let e := (basisMonomials (Fin n) K).equiv b (Equiv.refl _)
  have em (d : Fin n →₀ ℕ) : e (monomial d 1) = (List.ofFn fun i => x i ^ d i).prod := by
    simpa only [coe_basisMonomials,Equiv.refl_apply,hb] using
      (basisMonomials (Fin n) K).equiv_apply d b (Equiv.refl _)
  have one : e 1 = 1 := by simpa using em 0
  have step (p : Pol K n) (i) : e (p * X i) = e p * x i := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul,map_add,hp,hq,map_add,add_mul]
    | monomial d a =>
      have h : monomial d a = a • monomial d (1 : K) := by simp [smul_monomial]
      rw [h,smul_mul_assoc,map_smul,map_smul,smul_mul_assoc,← pow_one (X i),
        ← monomial_add_single,em,em]
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      rw [orderedMul x hc]
  have mul (p q : Pol K n) : e (p*q) = e p * e q := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have h : (C c : Pol K n) = c • (1 : Pol K n) := (Algebra.algebraMap_eq_smul_one c)
      rw [h,mul_smul_comm,map_smul,map_smul,one,mul_smul_comm,mul_one,mul_one]
    | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | mul_X a i ha => rw [← mul_assoc,step,ha,step,mul_assoc]
  refine ⟨AlgEquiv.ofLinearEquiv e one mul,fun i => ?_⟩
  change e (X i) = _
  simpa [one] using step 1 i
open P202Specs.CupProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
private def indexEquiv (m : ℕ) : (Fin m →₀ ℕ) ≃
    Σ k : ℕ, {a : Fin m → ℕ // (∀ _i : Fin m, True) ∧ ∑ i, 2 * a i = k} where
  toFun d := ⟨_,d,fun _ => trivial,rfl⟩
  invFun a := Finsupp.equivFunOnFinite.symm a.2.val
  left_inv d := Finsupp.equivFunOnFinite.symm_apply_apply d
  right_inv := by
    rintro ⟨k,a,_,rfl⟩
    simp

theorem gradedPolynomial {Y : TopCat.{0}} (ν : NaturalCohomologyRing.{0,0} K)
    (x : Fin n → HStar K Y) :
    letI := (ν.ring Y).gradedRing
    letI := (ν.ring Y).algebra
    (∀ i j, Commute (x i) (x j)) →
    (∀ k, ∃ b : Module.Basis
      {a : Fin n → ℕ // (∀ _i : Fin n, True) ∧ ∑ i, 2 * a i = k} K (H K Y k),
      ∀ a, DirectSum.of _ k (b a) = (List.ofFn fun i => x i ^ a.val i).prod) →
    ∃ D : Pol K n ≃ₐ[K] HStar K Y, ∀ i, D (X i) = x i := by
  letI := (ν.ring Y).gradedRing
  letI := (ν.ring Y).algebra
  intro hc h
  choose b hb using h
  let B : Module.Basis _ K (HStar K Y) := DFinsupp.basis b
  apply polynomialOfBasis x hc (B.reindex (indexEquiv n).symm)
  intro d
  rw [Module.Basis.reindex_apply,Equiv.symm_symm]
  let s := indexEquiv n d
  have hs : B s = DirectSum.of _ _ (b s.1 s.2) := by
    apply B.repr.injective
    rw [Module.Basis.repr_self]
    change _ = (DFinsupp.basis b).repr (DFinsupp.single s.1 (b s.1 s.2))
    simp [DFinsupp.basis]
    rw [Equiv.eq_symm_apply, sigmaFinsuppEquivDFinsupp_single]
  exact hs.trans (hb s.1 s.2)
end Coordinates

section
variable {K : Type} [CommRing K] {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

theorem injectiveOfImages {n : ℕ} (ht : IsUnit (2 : K))
    (E : Polynomial (Pol K n) ≃ₐ[K] A) (D : Pol K (n+1) ≃ₐ[K] B)
    (r : A →ₐ[K] B)
    (lo : ∀ i : Fin n, r (E (Polynomial.C (MvPolynomial.X i))) = D (sigma K (n+1) (i.val+1)))
    (top : r (E Polynomial.X) = D (volume K (n+1))) : Function.Injective r := by
  have inj : Function.Injective (D.symm.toAlgHom.comp (r.comp E.toAlgHom)) := by
    apply injectivePresentation ht
    · intro i
      simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,lo,AlgEquiv.symm_apply_apply]
    · simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,top,AlgEquiv.symm_apply_apply]
  intro a b hab
  obtain ⟨p,rfl⟩ := E.surjective a
  obtain ⟨q,rfl⟩ := E.surjective b
  exact congrArg E (inj (congrArg D.symm hab))
end

open CategoryTheory P202Specs.CupProduct
open ProjectiveProducts ProjectiveFormula Characteristic OddRing SphereRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-instance] AddCommGroup.toIntModule

theorem torusPolynomial {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)
    (v : H K (infinite ℂ) 2) (hv : Products ν v) (m : ℕ) :
    letI := (ν.ring (TopCat.of (BT m))).gradedRing
    letI := (ν.ring (TopCat.of (BT m))).algebra
    ∃ D : Pol K m ≃ₐ[K] HStar K (TopCat.of (BT m)), ∀ i : Fin m,
      D (MvPolynomial.X i) = DirectSum.of _ 2 (hPullback K (ProjectiveProducts.proj (infinite ℂ) i) 2 v) := by
  obtain ⟨hc,_,hb⟩ := (hv m).1
  exact gradedPolynomial ν _ hc hb

theorem injectiveOfClassFormulas (pres : OrientedRings.presentationType)
    {K : Type} [CommRing K] (ht : IsUnit (2 : K))
    (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K)
    (m : ℕ) (hm : 0 < m) {Y P : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace P] [ContractibleSpace P] (U : Plane Y) (M : Model U (2*m) P)
    (A : Complexification U.V) (f : C(BT m,Y)) :
    letI := (ν.ring (TopCat.of (BT m))).gradedRing
    letI := (ν.ring (TopCat.of (BT m))).algebra
    let r := ν.pullback (TopCat.ofHom f)
    ∀ D : Pol K m ≃ₐ[K] HStar K (TopCat.of (BT m)),
    (∀ i p, IsP μ A i p → r p = D (sigma K m i)) →
    (∀ e, IsEuler U e → r e = D (volume K m)) → Function.Injective r := by
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ n =>
    letI := (ν.ring (TopCat.of (BT (n+1)))).gradedRing
    letI := (ν.ring (TopCat.of (BT (n+1)))).algebra
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    intro r D hp he
    obtain ⟨E,hlo,htop,_⟩ := (pres ht μ ν (n+1) hm).1 U M A
    exact injectiveOfImages ht E D (ν.pullback (TopCat.ofHom f))
      (fun i => hp _ _ (hlo i)) (he _ htop)

private lemma constantOne {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)
    (Y : TopCat.{0}) :
    letI := (ν.ring Y).gradedRing
    Rep (Y := Y) (n := 0) (GradedMonoid.GOne.one : H K Y 0) (fun _ => 1) := by
  letI := (ν.ring Y).gradedRing
  obtain ⟨a,ha,ea⟩ := (ν.ring Y).unit_represents
  refine ⟨a,ea.symm,fun s => ?_⟩
  rw [ha,oneCochain,P202.SingularChains.augmentationLinear_single]

private lemma emptySigma (K : Type) [CommRing K] (i : ℕ) : sigma K 0 (i+1) = 0 := by
  have h : Finset.powersetCard (i+1) (Finset.univ : Finset (Fin 0)) = ∅ := by
    apply Finset.powersetCard_eq_empty.mpr
    simp
  simp only [sigma,MvPolynomial.esymm,h,Finset.sum_empty,map_zero]

theorem emptyRestriction (prod : ProjectiveProducts.complexType)
    (ez : EulerLawsSpec.zeroType.{0,0}) (pz : pontryaginZeroType.{0})
    (zeroChange : ∀ (K : Type) [CommRing K] (i : ℕ) g,
       Rep (0 : H ℤ (TopCat.of (BT 0)) (4*(i+1))) g →
       Rep (0 : H K (TopCat.of (BT 0)) (4*(i+1))) (fun s => (g s : K))) :
    trivialType := by
  intro K _ μ ν V h A
  let Y := TopCat.of (BT 0)
  letI := (ν.ring Y).gradedRing
  letI := (ν.ring Y).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  obtain ⟨v,_,_,_,hv⟩ := prod K ν
  obtain ⟨D,_⟩ := torusPolynomial ν v hv 0
  let r := ν.pullback (𝟙 Y)
  have hid : r.comp D.toAlgHom = D.toAlgHom :=
    MvPolynomial.algHom_ext fun i => Fin.elim0 i
  have fixed (p : HStar K Y) : r p = p := by
    obtain ⟨q,rfl⟩ := D.surjective p
    exact DFunLike.congr_fun hid q
  refine ⟨fun a b hab => (fixed a).symm.trans (hab.trans (fixed b)),D,?_,?_⟩
  · intro i
    cases i with
    | zero =>
      refine ⟨1,⟨(GradedMonoid.GOne.one : H K Y 0),rfl,?_⟩,?_⟩
      · rw [pz μ A]
        intro g hg
        obtain ⟨a,ha,fa⟩ := hg
        obtain ⟨b,hb,fb⟩ := constantOne μ Y
        have eq : a = b := by
          apply sub_eq_zero.mp
          apply (P202.CupProduct.homologyπ_eq_zero_iff_zero ℤ Y _).mp
          rw [map_sub]
          exact sub_eq_zero.mpr (ha.trans hb.symm)
        have e : g = fun _ => 1 := funext fun s => (fa s).symm.trans (eq.symm ▸ fb s)
        rw [e]
        simpa only [Int.cast_one] using constantOne ν Y
      · simp [sigma,MvPolynomial.esymm_zero]
    | succ i =>
      refine ⟨0,⟨0,map_zero _,?_⟩,by rw [map_zero,emptySigma,map_zero]⟩
      have hi : A.W.rank < 2*(i+1) := by rw [A.rank,h]; omega
      have hz : chern μ A.W (2*(i+1)) = 0 := by
        unfold chern classes
        simp [show 2*(i+1) ≠ 0 by omega,not_le.mpr hi]
      have hp : pontryaginValue μ A (i+1) = 0 := by
        unfold pontryaginValue
        rw [hz]
        have castZero {k l : ℕ} (e : k = l) : (e ▸ (0 : H ℤ Y k) : H ℤ Y l) = 0 := by cases e; rfl
        rw [castZero,zsmul_zero]
      rw [hp]
      exact zeroChange K i
  · obtain ⟨a,ha,fa⟩ := (ez V h K).2.1
    refine ⟨a,ha,GradedMonoid.GOne.one,?_,?_⟩
    · rw [funext fa]
      exact constantOne ν Y
    · change r 1 = _
      simp [volume]

open Bundles.LineSpaces
/-- A functional taking the normalized class to -1 detects that it
generates a free rank-one module. -/
private lemma normalizedGenerator {A : Type} [AddCommGroup A] [Module ℤ A]
    (l : A →ₗ[ℤ] ℤ) (a b : A) (ha : l a = -1)
    (hb : Function.Bijective (fun z : ℤ => z • b)) :
    Function.Bijective (fun z : ℤ => z • a) := by
  obtain ⟨k,hk⟩ := hb.2 a
  change k • b = a at hk
  have h : k * l b = -1 := by simpa only [map_zsmul,zsmul_eq_mul,Int.cast_id,ha] using congrArg l hk
  have hu : IsUnit k := isUnit_of_dvd_one ⟨-l b,by rw [mul_neg,h,neg_neg]⟩
  rw [← hk]
  simpa only [Function.comp_def,mul_smul] using hb.comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)

theorem tautGenerator (line : complexLineType) (cells : ProjectiveRingSpec.cellsType)
    (μ : NaturalCohomologyRing.{0,0} ℤ) (L : VBundle ℂ (Line ℂ))
    (hl : Bundles.LineClass.Taut L) (hr : L.rank = 1)
    (naturality : Characteristic.complexType.{0})
    (cyclic : ∃ b : H ℤ (ProjectiveRingSpec.X ℂ 1) 2,
       Function.Bijective (fun z : ℤ => z • b)) :
    Function.Bijective (fun z : ℤ =>
      z • hPullback ℤ (stage ℂ 1) 2 (chern μ L 1)) := by
  obtain ⟨E,laws,a,cl,_,g,_,ev,_⟩ := line
  obtain ⟨cw,_⟩ := cells ℂ
  letI := cw 1
  let V := L.pullback (incl ℂ)
  have iso : Nonempty (V.Iso (L.pullback (incl ℂ))) :=
    ⟨⟨fun x => LinearEquiv.refl ℂ (V.E x),continuous_id,continuous_id⟩⟩
  have hv := (cl.2.2 V hr).2.2 L hl (incl ℂ) iso
  have hc : hPullback ℤ (stage ℂ 1) 2 (chern μ L 1) = res ℂ ℤ 2 a :=
    ((naturality μ L).2.2.2.2.2 (incl ℂ) 1).symm.trans
      (((laws V hr).2.1 μ).trans hv)
  rw [hc]
  obtain ⟨b,hb⟩ := cyclic
  exact normalizedGenerator ((LinearMap.applyₗ (R := ℤ) g).comp eval) _ b ev hb

theorem coordinatesOfProducts (line : complexLineType) (naturality : Characteristic.complexType.{0})
    (transport : ∀ {K : Type} [CommRing K] (μ : NaturalCohomologyRing.{0,0} ℤ)
       (ν : NaturalCohomologyRing.{0,0} K) (L : VBundle ℂ (Line ℂ)),
       Bundles.LineClass.Taut L → L.rank = 1 →
       ∃ v : H K (infinite ℂ) 2, Products ν v ∧
       ∀ {m : ℕ} (i : Fin m) g,
       Rep (hPullback ℤ (ProjectiveProducts.proj (infinite ℂ) i) 2 (chern μ L 1)) g →
       Rep (hPullback K (ProjectiveProducts.proj (infinite ℂ) i) 2 v) (fun s => (g s : K))) :
    coordinatesType := by
  intro K _ μ ν m L hl hr
  obtain ⟨v,hv,ht⟩ := transport μ ν L hl hr
  obtain ⟨D,hD⟩ := torusPolynomial ν v hv m
  obtain ⟨E,laws,_⟩ := line
  refine ⟨D,fun i => ⟨⟨hr,?_⟩,_,(hD i).symm,?_⟩⟩
  · rw [(laws (factor L i) hr).2.1 μ]
    exact (laws (factor L i) hr).1
  · have e : chern μ (factor L i) 1 =
        hPullback ℤ (ProjectiveProducts.proj (infinite ℂ) i) 2 (chern μ L 1) :=
      (naturality μ L).2.2.2.2.2 _ 1
    rw [e]
    exact ht i

private lemma zeroRep {R : Type} [CommRing R] (Y : TopCat.{0}) (d : ℕ) :
    Rep (0 : H R Y d) (fun _ => (0 : R)) := by
  refine ⟨0,map_zero _,fun s => ?_⟩
  change P202.CupProduct.cocycleValueLinear R Y d 0 _ = 0
  rw [map_zero]
  rfl

private lemma trivialFromChange (products : ProjectiveProducts.complexType)
    (ez : EulerLawsSpec.zeroType.{0,0})
    (change : ∀ {Y : TopCat.{0}} {n : ℕ} (S : Type) [CommRing S] (v : H ℤ Y (n+1)),
       ∃ z : H S Y (n+1), ∀ f, Rep v f → Rep z (fun s => (f s : S)))
    (unique : ∀ {Y : TopCat.{0}} {n : ℕ} {S : Type} [CommRing S]
       {v z : H S Y n} {f}, Rep v f → Rep z f → v = z)
    (pz : pontryaginZeroType.{0}) : trivialType := by
  apply emptyRestriction products ez pz
  intro K _ i
  let Y := TopCat.of (BT 0)
  have aux (k : ℕ) : ∀ g, Rep (0 : H ℤ Y (k+1)) g →
      Rep (0 : H K Y (k+1)) (fun s => (g s : K)) := by
    obtain ⟨z,hz⟩ := change K (0 : H ℤ Y (k+1))
    have h := hz _ (zeroRep Y _)
    simp only [Int.cast_zero] at h
    rwa [unique h (zeroRep Y _)] at hz
  rw [show 4*(i+1) = (4*i+3)+1 by omega]
  exact aux _

private lemma coordinatesFromChange
    (line : complexLineType) (naturality : Characteristic.complexType.{0})
    (cells : ProjectiveRingSpec.cellsType)
    (cyclic : ∃ b : H ℤ (ProjectiveRingSpec.X ℂ 1) 2,
       Function.Bijective (fun z : ℤ => z • b))
    (change : ∀ {Y : TopCat.{0}} {n : ℕ} (S : Type) [CommRing S] (v : H ℤ Y (n+1)),
       ∃ z : H S Y (n+1), ∀ f, Rep v f → Rep z (fun s => (f s : S)))
    (pull : ∀ {S : Type} [CommRing S] {Y Z : TopCat.{0}} {n : ℕ}
       (g : Z ⟶ Y) {v : H ℤ Y (n+1)} {z : H S Y (n+1)},
       (∀ f, Rep v f → Rep z (fun s => (f s : S))) →
       ∀ f, Rep (hPullback ℤ g (n+1) v) f → Rep (hPullback S g (n+1) z) (fun s => (f s : S)))
    (rep : ∀ {Y : TopCat.{0}} (v : H ℤ Y 2), ∃ f, Rep v f)
    (reduce : ∀ (K : Type) [CommRing K] (a : H ℤ (ProjectiveRingSpec.X ℂ 1) 2)
       (b : H K (ProjectiveRingSpec.X ℂ 1) 2),
       (∃ f, Rep a f ∧ Rep b (fun s => (f s : K))) →
       Function.Bijective (fun r : ℤ => r • a) → Function.Bijective (fun r : K => r • b))
    (liftGen : ∀ {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)
      (v : H K (infinite ℂ) 2),
      Function.Bijective (fun r : K => r • hPullback K (stage ℂ 1) 2 v) → Products ν v) :
    coordinatesType := by
  apply coordinatesOfProducts line naturality
  intro K _ μ ν L hl hr
  obtain ⟨v,hv⟩ := change (n := 1) K (chern μ L 1)
  refine ⟨v,liftGen ν v ?_,fun i => pull (n := 1) _ hv⟩
  refine reduce K _ _ ?_ (tautGenerator line cells μ L hl hr naturality cyclic)
  obtain ⟨f,hf⟩ := rep (hPullback ℤ (stage ℂ 1) 2 (chern μ L 1))
  exact ⟨f,hf,pull (n := 1) (stage ℂ 1) hv f hf⟩

section Pairing
open Polynomial
variable (K : Type) [CommRing K] (m : ℕ)

private lemma expandPair {R : Type} [CommRing R] (x : R) :
    (X + C x) * (X + C (-x)) = expand R 2 (X + C (-(x ^ 2))) := by
  simp only [map_add,expand_X,expand_C,map_neg,map_pow]
  ring

theorem pairedCoefficient (i : ℕ) (hi : i ≤ m) :
    (∏ j : Fin m, ((X + C (MvPolynomial.X j)) * (X + C (-MvPolynomial.X j))) :
      Polynomial (Pol K m)).coeff (2 * (m-i)) = (-1)^i * sigma K m i := by
  let y : Fin m → Pol K m := fun j => -(MvPolynomial.X j ^ 2)
  have eq : (∏ j : Fin m, ((X + C (MvPolynomial.X j)) * (X + C (-MvPolynomial.X j))) :
      Polynomial (Pol K m)) = expand (Pol K m) 2 (∏ j, (X + C (y j))) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact expandPair (MvPolynomial.X j)
  rw [eq,coeff_expand_mul' (by decide : 0 < 2),Finset.prod_X_add_C_coeff _ y
    (by simp),Finset.card_univ,Fintype.card_fin,Nat.sub_sub_self hi]
  simp only [sigma,MvPolynomial.esymm,map_sum,map_prod,MvPolynomial.expand_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [y,Finset.prod_neg,(Finset.mem_powersetCard.mp ht).2]

theorem lineConstant :
    (∏ j : Fin m, (X + C (MvPolynomial.X j)) : Polynomial (Pol K m)).coeff 0 =
      volume K m := by
  rw [Finset.prod_X_add_C_coeff _ (fun j => MvPolynomial.X j) (Nat.zero_le _),Nat.sub_zero,Finset.powersetCard_self]
  simp [volume]

end Pairing

/-- Transport of a degree-two generator detected on the projective line
to all finite stages. -/
private theorem liftGenerator {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)
    (v : H K (infinite ℂ) 2)
    (h : Function.Bijective (fun r : K => r • hPullback K (stage ℂ 1) 2 v))
    (stable : ∀ n, 0 < n → Function.Bijective (hPullback K (stage ℂ n) 2))
    (powers : (∀ n, 0 < n → Function.Surjective
       (fun r : K => r • hPullback K (stage ℂ n) 2 v)) → Products ν v) :
    Products ν v := by
  apply powers
  intro n hn z
  obtain ⟨w,rfl⟩ := (stable n hn).2 z
  obtain ⟨a,ha⟩ := h.2 (hPullback K (stage ℂ 1) 2 w)
  have he : a • v = w := (stable 1 (by decide)).1 (by rw [map_smul]; exact ha)
  exact ⟨a,(map_smul (hPullback K (stage ℂ n) 2) a v).symm.trans (congrArg _ he)⟩

/-- The top coefficient of the actual split complex projective relation.
This uses the order of the summands, without assuming that the whole cup
product ring is commutative. -/
theorem splitTop {Y : Type} [TopologicalSpace Y] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (W : VBundle ℂ Y) (h : 0 < W.rank) (L : Fin W.rank → VBundle ℂ Y)
    (law : Characteristic.complexType.{0}) (split : splitComplexType.{0})
    (s : LineSplitting W L) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    DirectSum.of _ _ (chern μ W W.rank) =
      ((List.finRange W.rank).map fun j => DirectSum.of _ _ (chern μ (L j) 1)).prod := by
  letI := (μ.ring (TopCat.of Y)).gradedRing
  have e := split μ W L s
  unfold SplitFormula at e
  have hc := congrArg Polynomial.constantCoeff e
  let j : Fin W.rank := ⟨0,h⟩
  have hv := (law μ W).2.2.1 j
  change classes μ _ W W.rank = _ at hv
  unfold chern
  rw [hv]
  have cx : Polynomial.constantCoeff (Polynomial.X : Polynomial (HStar ℤ (TopCat.of Y))) = 0 := by simp
  have cc (a : HStar ℤ (TopCat.of Y)) : Polynomial.constantCoeff (Polynomial.C a) = a := by simp
  simp only [relation,map_add,map_pow,cx,zero_pow h.ne',
    zero_add,map_sum,map_mul,cc,map_list_prod,List.map_map,
    Function.comp_def] at hc
  rw [Finset.sum_eq_single j] at hc
  · simp only [j,Fin.val_mk,pow_zero,mul_one,liftCoeff] at hc
    exact hc
  · intro i _ hij
    have hn : i.val ≠ 0 := fun he => hij (Fin.ext he)
    rw [zero_pow hn,mul_zero]
  · simp
set_option backward.defeqAttrib.useBackward true
section EulerImage
open LocalSystems BundleOrientationSpec EulerSpec ThomSpec
open Top03Specs.LocalSingular (postcompose vertex)
open BOrientationSpec (Orientation)
variable {K : Type} [CommRing K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma normalizedAtOne {A : ModuleCat.{0} ℤ} (e : A ≅ ModuleCat.of ℤ ℤ)
    (l : A ⟶ ModuleCat.of ℤ ℤ) (w : A) (he : e.hom w = 1) (hl : l w = 1) :
    ∀ v : A, l v = e.hom v := by
  have hw : e.inv 1 = w := by
    rw [← he]
    exact ConcreteCategory.congr_hom e.hom_inv_id w
  have idl : e.inv ≫ l = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change l (e.inv 1) = 1
    rwa [hw]
  intro v
  exact ConcreteCategory.congr_hom (show l = e.hom by
    calc l = e.hom ≫ (e.inv ≫ l) := by rw [← Category.assoc,e.hom_inv_id,Category.id_comp]
         _ = e.hom := by rw [idl,Category.comp_id]) v

private lemma mappedCochain {A : System.{0,0,0} ℤ X} {B : System.{0,0,0} ℤ Y}
    (f : C(X,Y)) (η : A ≅ LocalSystems.pullback (TopCat.ofHom f) B)
    (t : constLine ℤ Y ≅ B) (φ : A ⟶ constLine ℤ X)
    (eq : ∀ x (z : A.obj ⟨x⟩), φ.app ⟨x⟩ z = t.inv.app ⟨f x⟩ (η.hom.app ⟨x⟩ z))
    {n k : ℕ} (h : n = k)
    (a : cycles ℤ (base X) A n) (b : cycles ℤ (base Y) B k)
    (hab : a.val.val = cast (congrArg (LocalSystems.Cochain (X := TopCat.of X) A) h.symm)
       (pull (TopCat.ofHom f) (K := B) η.inv k b.val.val))
    (e : H K (TopCat.of Y) k)
    (he : Rep e (fun s => (Int.castRingHom K) (t.inv.app ⟨vertex s 0⟩ (b.val.val s))))
    (hp : ∀ {d : ℕ} {v : H K (TopCat.of Y) d} {g}, Rep v g →
      Rep (hPullback K (TopCat.ofHom f) d v) (fun s => g (postcompose (TopCat.ofHom f) s))) :
    Rep (n := n) (h.symm ▸ hPullback K (TopCat.ofHom f) k e)
      (fun s => (Int.castRingHom K) (φ.app ⟨vertex s 0⟩ (a.val.val s))) := by
  subst k
  change a.val.val = pull (TopCat.ofHom f) (K := B) η.inv n b.val.val at hab
  have hs (s : P202Specs.SingularChains.Simplex (TopCat.of X) n) :
      φ.app ⟨vertex s 0⟩ (a.val.val s) =
        t.inv.app ⟨vertex (postcompose (TopCat.ofHom f) s) 0⟩
          (b.val.val (postcompose (TopCat.ofHom f) s)) := by
    rw [hab,eq]
    exact congrArg (t.inv.app ⟨f (vertex s 0)⟩)
      (ConcreteCategory.congr_hom (η.inv_hom_id_app ⟨vertex s 0⟩)
        (b.val.val (postcompose (TopCat.ofHom f) s)))
  simp only [hs]
  exact hp he

theorem eulerRepresentative (ori : BundleOrientationSpec.existsType.{0})
    (nat : EulerLawsSpec.naturalType.{0,0}) (images : EulerSpec.imagesType.{0,0})
    (compare : comparisonComplexType.{0})
    (frames : ∀ {Z : Type} [TopologicalSpace Z] (V : VBundle ℂ Z)
       (h : V.underlyingReal.rank = 2*V.rank) (x : Z), ∃ b, ComplexFrame V h x b)
    (μ : NaturalCohomologyRing.{0,0} ℤ) {m : ℕ} {U : Plane Y}
    {L : VBundle ℂ (Line ℂ)} {f : C(BT m,Y)} (B : Block U L f)
    (hp : ∀ {d : ℕ} {v : H K (TopCat.of Y) d} {g}, Rep v g →
      Rep (hPullback K (TopCat.ofHom f) d v) (fun s => g (postcompose (TopCat.ofHom f) s)))
    {e : HStar K (TopCat.of Y)} (he : IsEuler U e) :
    ∃ (g : P202Specs.SingularChains.Simplex (TopCat.of (BT m)) B.W.underlyingReal.rank → ℤ)
      (u : H K (TopCat.of (BT m)) B.W.underlyingReal.rank),
      Rep (n := B.W.underlyingReal.rank) (B.realRank.symm ▸ chern μ B.W B.W.rank) g ∧
      Rep u (fun s => (g s : K)) ∧ ∀ ν : NaturalCohomologyRing.{0,0} K,
        DirectSum.of _ _ u = ν.pullback (TopCat.ofHom f) e := by
  obtain ⟨h,e,rfl,he⟩ := he
  obtain ⟨O⟩ := ori.1 B.W.underlyingReal
  have pos : 0 < B.W.underlyingReal.rank := B.eqRank.symm ▸ h
  obtain ⟨η,eη,⟨a,b,ha,hb,hab⟩,_⟩ :=
    nat _ O U.V U.O f B.a B.cont B.eqRank pos K
  obtain ⟨r,_,c⟩ := compare μ B.W
  obtain ⟨φ,hφ,read⟩ := c pos O
  have eq (x : BT m) (v : O.system.obj ⟨x⟩) :
      φ.app ⟨x⟩ v = U.t.inv.app ⟨f x⟩ (η.hom.app ⟨x⟩ v) := by
    obtain ⟨d,hd⟩ := frames B.W r x
    obtain ⟨z,⟨hz,_⟩,_⟩ := (ori.2.2 _ x).1 d
    let j : O.system.obj ⟨x⟩ ≅ ModuleCat.of ℤ ℤ := η.app ⟨x⟩ ≪≫ (U.t.app ⟨f x⟩).symm
    apply normalizedAtOne j (φ.app ⟨x⟩) (O.fiber x z) _ (hφ x d hd z hz) v
    change U.t.inv.app ⟨f x⟩ (η.hom.app ⟨x⟩ (O.fiber x z)) = _
    rw [eη,B.positive x d hd z hz,SphereRank.generator,LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (U.t.hom_inv_id_app ⟨f x⟩) (1 : ℤ)
  obtain ⟨b',hb',eb⟩ := (images _ U.O K h).2 U.t b hb
  have hrep := he b' hb'
  rw [funext eb] at hrep
  refine ⟨_,_,read a ha,mappedCochain f η U.t φ eq B.eqRank a b hab e hrep hp,?_⟩
  intro ν
  rw [ν.pullback_homogeneous]
  exact (show ∀ {n k : ℕ} (h : n = k) (v : H K (TopCat.of (BT m)) k),
    DirectSum.of _ n (h.symm ▸ v) = DirectSum.of _ k v from
    fun h v => by cases h; rfl) B.eqRank _
end EulerImage
section Coefficients
open P202Specs.CohomologyPairs P202.CupProduct
variable {K : Type} [CommRing K] {Y : TopCat.{0}}

def SameCycle {n : ℕ} (a : H ℤ Y n) (b : H K Y n) : Prop :=
  ∃ g, Rep a g ∧ Rep b (fun s => (g s : K))

private theorem sameCycle_add {n : ℕ} {a b : H ℤ Y n} {x y : H K Y n}
    (h : SameCycle a x) (k : SameCycle b y) : SameCycle (a+b) (x+y) := by
  obtain ⟨f,⟨u,rfl,hu⟩,⟨v,rfl,hv⟩⟩ := h
  obtain ⟨g,⟨w,rfl,hw⟩,⟨z,rfl,hz⟩⟩ := k
  refine ⟨fun s => f s + g s,⟨u+w,map_add _ _ _,?_⟩,⟨v+z,map_add _ _ _,?_⟩⟩
  · intro s
    rw [cocycleValue_add,LinearMap.add_apply,hu,hw]
  · intro s
    simp only [cocycleValue_add,LinearMap.add_apply,hv,hz,Int.cast_add]

theorem changeAllDegrees
    (pos : ∀ {n : ℕ} (a : H ℤ Y (n+1)),
       ∃ b : H K Y (n+1), ∀ f, Rep a f → Rep b (fun s => (f s : K)))
    (zero : ∀ u : (ordinaryCochains ℤ ℤ Y).cycles 0,
       ∃ v : (ordinaryCochains K K Y).cycles 0, ∀ s,
       cocycleValue K Y 0 v (Finsupp.single s 1) =
         (cocycleValue ℤ Y 0 u (Finsupp.single s 1) : K))
    (rep : ∀ a : H ℤ Y 0, ∃ g, Rep a g)
    (n : ℕ) (a : H ℤ Y n) :
    ∃ b : H K Y n, ∀ f, Rep a f → Rep b (fun s => (f s : K)) := by
  cases n with
  | succ n => exact pos a
  | zero =>
    obtain ⟨_,u,rfl,_⟩ := rep a
    obtain ⟨v,hv⟩ := zero u
    refine ⟨(ordinaryCochains K K Y).homologyπ 0 v,?_⟩
    rintro f ⟨w,hw,hf⟩
    have : w = u := sub_eq_zero.mp ((homologyπ_eq_zero_iff_zero ℤ Y _).mp
      (by rw [map_sub]; exact sub_eq_zero.mpr hw))
    subst w
    exact ⟨v,rfl,fun s => (hv s).trans (congrArg (Int.castRingHom K) (hf s))⟩

theorem coefficientHom (μ : NaturalCohomologyRing.{0,0} ℤ)
    (ν : NaturalCohomologyRing.{0,0} K) (Y : TopCat.{0})
    (ex : ∀ n (a : H ℤ Y n),
       ∃ b : H K Y n, ∀ f, Rep a f → Rep b (fun s => (f s : K)))
    (rep : ∀ {n : ℕ} (a : H ℤ Y n), ∃ g, Rep a g)
    (unique : ∀ {n : ℕ} {a b : H K Y n} {f}, Rep a f → Rep b f → a = b)
    (mul : ∀ {p q : ℕ} {a : H ℤ Y p} {b : H ℤ Y q} {x : H K Y p} {y : H K Y q},
       SameCycle a x → SameCycle b y →
       SameCycle ((μ.ring Y).product p q a b) ((ν.ring Y).product p q x y)) :
    letI := (μ.ring Y).gradedRing
    letI := (ν.ring Y).gradedRing
    ∃ ρ : HStar ℤ Y →+* HStar K Y, ∀ {n : ℕ} {a : H ℤ Y n} {x : H K Y n},
       SameCycle a x → ρ (DirectSum.of _ n a) = DirectSum.of _ n x := by
  letI := (μ.ring Y).gradedRing
  letI := (ν.ring Y).gradedRing
  choose c hc using ex
  have eq {n : ℕ} {a : H ℤ Y n} {x : H K Y n} (h : SameCycle a x) : c n a = x := by
    obtain ⟨g,hg,hx⟩ := h
    exact unique (hc n a g hg) hx
  have spec {n : ℕ} (a : H ℤ Y n) : SameCycle a (c n a) := by
    obtain ⟨g,hg⟩ := rep a
    exact ⟨g,hg,hc n a g hg⟩
  let d (n : ℕ) : H ℤ Y n →+ H K Y n :=
    AddMonoidHom.mk' (c n) (fun a b => eq (sameCycle_add (spec a) (spec b)))
  have hd : d 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one := by
    apply eq
    obtain ⟨a,ha,ea⟩ := (μ.ring Y).unit_represents
    obtain ⟨b,hb,eb⟩ := (ν.ring Y).unit_represents
    refine ⟨fun _ => 1,⟨a,ea.symm,?_⟩,⟨b,eb.symm,?_⟩⟩ <;> intro s <;>
      simp only [ha,hb,oneCochain,P202.SingularChains.augmentationLinear_single,Int.cast_one]
  let F := fun i => (DirectSum.of (H K Y) i).comp (d i)
  have hm {i j : ℕ} (x : H ℤ Y i) (y : H ℤ Y j) :
      F (i+j) (GradedMonoid.GMul.mul x y) = F i x * F j y := by
    simp only [F,AddMonoidHom.comp_apply,DirectSum.of_mul_of,(μ.ring Y).product_eq,
      (ν.ring Y).product_eq]
    exact congrArg (DirectSum.of _ _) (eq (mul (spec x) (spec y)))
  refine ⟨DirectSum.toSemiring F (by simp only [F,AddMonoidHom.comp_apply,hd]; rfl) hm,?_⟩
  intro n a x h
  rw [DirectSum.toSemiring_of]
  exact congrArg (DirectSum.of _ _) (eq h)

lemma castOf {n k : ℕ} (h : n = k) (x : H K Y n) :
    DirectSum.of _ k (h ▸ x) = DirectSum.of _ n x := by cases h; rfl
end Coefficients
section RootImages
variable {X : Type} [TopologicalSpace X] {K : Type} [CommRing K] {m : ℕ}
  (μ : NaturalCohomologyRing.{0,0} ℤ)
abbrev cStar (W : VBundle ℂ X) (i : ℕ) :=
  DirectSum.of (H ℤ (TopCat.of X)) _ (chern μ W i)

theorem splitCoefficient (split : splitComplexType.{0}) (V : VBundle ℂ X)
    (L : Fin V.rank → VBundle ℂ X) (s : LineSplitting V L) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    ∀ F : HStar ℤ (TopCat.of X) →+* Pol K m, ∀ i : ℕ, 0 < i → i ≤ V.rank →
    F (cStar μ V i) = (∏ j, (Polynomial.X + Polynomial.C (F (cStar μ (L j) 1))) :
      Polynomial (Pol K m)).coeff (V.rank-i) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  intro F i hi hr
  have hs := split μ V L s
  unfold SplitFormula at hs
  let j : Fin V.rank := ⟨V.rank-i,by omega⟩
  let a := liftCoeff V (Characteristic.coeff μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) V)
  have ha : (relation V.rank a).coeff j.val = a j := by
    simp only [relation,Polynomial.coeff_add,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,
      ite_eq_right j.isLt.ne,zero_add,Polynomial.coeff_C_mul_X_pow,← Fin.ext_iff,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  have hc : cStar μ V i = a j := by
    unfold cStar chern classes
    simp only [dite_eq_right hi.ne',dite_eq_left hr]
    exact castOf _ _
  rw [hc,← ha,← Polynomial.coeff_map]
  unfold a
  rw [hs,Polynomial.map_list_prod,List.map_map,← List.ofFn_eq_map,List.prod_ofFn]
  simp only [Function.comp_def,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  rfl

def conjugateFactors (L : VBundle ℂ (Line ℂ)) (m : ℕ) :
    Fin m ⊕ Fin m → VBundle ℂ (BT m) :=
  Sum.elim (factor L) (fun i => (factor L i).dual)

def Paired {V : VBundle ℝ (BT m)} (T : Complexification V)
    (L : VBundle ℂ (Line ℂ)) : Prop :=
  ∃ e : Fin T.W.rank ≃ Fin m ⊕ Fin m,
    Nonempty (LineSplitting T.W (conjugateFactors L m ∘ e))

theorem pairedImage (split : splitComplexType.{0}) (line : complexLineType)
    (pz : pontryaginZeroType.{0}) {V : VBundle ℝ (BT m)}
    (T : Complexification V) (L : VBundle ℂ (Line ℂ)) (hr : L.rank = 1)
    (s : Paired T L) :
    letI := (μ.ring (TopCat.of (BT m))).gradedRing
    ∀ F : HStar ℤ (TopCat.of (BT m)) →+* Pol K m,
    (∀ j : Fin m, F (cStar μ (factor L j) 1) = MvPolynomial.X j) →
    ∀ i, F (DirectSum.of _ _ (pontryaginValue μ T i)) = sigma K m i := by
  letI := (μ.ring (TopCat.of (BT m))).gradedRing
  intro F hf i
  obtain ⟨e,⟨s⟩⟩ := s
  have hT : T.W.rank = m+m := by simpa using Fintype.card_congr e
  by_cases hi : i = 0
  · subst i
    rw [pz μ T]
    change F 1 = _
    rw [map_one]
    simp [sigma,MvPolynomial.esymm_zero]
  have hp : F (DirectSum.of _ _ (pontryaginValue μ T i)) =
      (-1)^i * F (cStar μ T.W (2*i)) := by
    unfold pontryaginValue
    rw [map_zsmul,map_zsmul,castOf,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [hp]
  by_cases h : i ≤ m
  · have neg (j : Fin m) : F (cStar μ (factor L j).dual 1) = -MvPolynomial.X j := by
      obtain ⟨E,laws,_⟩ := line
      obtain ⟨r,he⟩ := (laws (factor L j) hr).2.2.1
      have hc : chern μ (factor L j).dual 1 = -chern μ (factor L j) 1 :=
        ((laws (factor L j).dual r).2.1 μ).trans
          (he.trans (congrArg Neg.neg ((laws (factor L j) hr).2.1 μ).symm))
      rw [← hf j]
      unfold cStar
      rw [hc,map_neg,map_neg]
    let g (j : Fin m ⊕ Fin m) : Polynomial (Pol K m) :=
      Polynomial.X + Polynomial.C (F (cStar μ (conjugateFactors L m j) 1))
    have hpairs : (∏ j, g (e j)) =
        ∏ j : Fin m, ((Polynomial.X + Polynomial.C (MvPolynomial.X j)) *
          (Polynomial.X + Polynomial.C (-MvPolynomial.X j))) := by
      rw [Fintype.prod_equiv e _ g (fun _ => rfl),Fintype.prod_sum_type,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      simp only [g,conjugateFactors,Sum.elim_inl,Sum.elim_inr,hf,neg]
    have eq := splitCoefficient μ split T.W _ s F (2*i) (by omega) (by omega)
    change _ = (∏ j, g (e j)).coeff _ at eq
    rw [hpairs,show T.W.rank-2*i = 2*(m-i) by omega,pairedCoefficient K m i h] at eq
    rw [eq,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  · have hz : chern μ T.W (2*i) = 0 := by
      unfold chern classes
      simp [show 2*i ≠ 0 by omega,show ¬ 2*i ≤ T.W.rank by omega]
    have hc : Finset.powersetCard i (Finset.univ : Finset (Fin m)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge h)
    simp only [cStar,hz,map_zero,mul_zero,sigma,MvPolynomial.esymm,hc,Finset.sum_empty]

theorem volumeImage (split : splitComplexType.{0}) (law : Characteristic.complexType.{0})
    {Y : Type} [TopologicalSpace Y] {U : Plane Y}
    {L : VBundle ℂ (Line ℂ)} {f : C(BT m,Y)} (B : Block U L f) (hm : 0 < m) :
    letI := (μ.ring (TopCat.of (BT m))).gradedRing
    ∀ F : HStar ℤ (TopCat.of (BT m)) →+* Pol K m,
    (∀ j : Fin m, F (cStar μ (factor L j) 1) = MvPolynomial.X j) →
    F (cStar μ B.W B.W.rank) = volume K m := by
  letI := (μ.ring (TopCat.of (BT m))).gradedRing
  intro F hf
  unfold cStar
  rw [splitTop μ B.W (B.rank.symm ▸ hm) _ law split B.split,map_list_prod,
    List.map_map,← List.ofFn_eq_map,List.prod_ofFn]
  exact Fintype.prod_equiv (finCongr B.rank) _ _ (fun i => hf (Fin.cast B.rank i))
end RootImages
section Geometry
attribute [local instance] AddCommGroup.toIntModule
open Bundle
open scoped ComplexConjugate
variable {X : Type} [TopologicalSpace X]
private def antiDual (L : VBundle ℂ X) (g : L.Metric) (x : X) (v : L.E x) : L.dual.E x :=
  LinearMap.toContinuousLinearMap
    (show L.E x →ₗ[ℂ] ℂ from
      { toFun := g.inner x v
        map_add' := g.add x v
        map_smul' := g.smul x v })

private lemma antiAdd (L : VBundle ℂ X) (g : L.Metric) (x : X) (v w : L.E x) :
    antiDual L g x (v+w) = antiDual L g x v + antiDual L g x w := by
  apply ContinuousLinearMap.ext
  intro u
  change g.inner x (v+w) u = g.inner x v u + g.inner x w u
  rw [← g.symm x u (v+w),g.add,star_add,g.symm,g.symm]

private lemma antiMul (L : VBundle ℂ X) (g : L.Metric) (x : X) (v : L.E x) (c : ℂ) :
    antiDual L g x (c • v) = star c • antiDual L g x v := by
  apply ContinuousLinearMap.ext
  intro u
  change g.inner x (c • v) u = star c * g.inner x v u
  rw [← g.symm x u (c • v),g.smul,star_mul,g.symm,mul_comm]

private lemma antiZero (L : VBundle ℂ X) (g : L.Metric) (x : X) (v : L.E x)
    (h : antiDual L g x v = 0) : v = 0 := by
  by_contra hne
  have p := g.pos x v hne
  have e : g.inner x v v = 0 := congrArg (fun t : L.E x →L[ℂ] ℂ => t v) h
  rw [e,map_zero] at p
  exact (lt_irrefl _) p

private lemma antiCont (L : VBundle ℂ X) (g : L.Metric)
    (test : ∀ (l : ∀ p : L.Total, L.E p.1 →L[ℂ] (VBundle.scalar ℂ X).E p.1),
      (∀ z : L.Total, ∀ v : ∀ t : L.Total, L.E t.1,
        ContinuousAt (fun t => (⟨t.1,v t⟩ : L.Total)) z →
        ContinuousAt (fun t => (⟨t.1,l t (v t)⟩ : (VBundle.scalar ℂ X).Total)) z) →
      Continuous (fun t : L.Total => (⟨t.1,l t⟩ : L.dual.Total))) :
    Continuous (fun p : L.Total => (⟨p.1,antiDual L g p.1 p.2⟩ : L.dual.Total)) := by
  apply test
  intro z v hv
  have hp : ContinuousAt (fun p : L.Total => (⟨p.1,(p.2,v p)⟩ : (L.sum L).Total)) z :=
    (FiberBundle.Prod.isInducing_diag L.F L.E L.F L.E).continuousAt_iff.mpr
      (continuousAt_id.prodMk_nhds hv)
  have h := g.continuous.continuousAt.comp hp
  apply (Bundle.Trivial.isInducing_toProd X ℂ).continuousAt_iff.mpr
  exact (FiberBundle.continuous_proj L.F L.E).continuousAt.prodMk_nhds h

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {U : Plane Y}
    {L : VBundle ℂ (Line ℂ)} {f : C(BT m,Y)} (B : Block U L f)
    (T : Complexification (U.V.pullback f))

private def component (x : BT m) (u : (U.V.pullback f).E x) : B.W.E x :=
  (B.a x).symm u

private def part (x : BT m) (z : T.W.E x) : B.W.E x × B.W.E x :=
  (component B x (T.parts.equiv x z).1,component B x (T.parts.equiv x z).2)

private def combine (c : ℂ) (x : BT m) (z : T.W.E x) : B.W.E x :=
  (part B T x z).1 + c • (part B T x z).2

private lemma combineAdd (c : ℂ) (x : BT m) (z w : T.W.E x) :
    combine B T c x (z+w) = combine B T c x z + combine B T c x w := by
  unfold combine part component
  have he := map_add (T.parts.equiv x) z w
  have h1 : (T.parts.equiv x (z + w)).1 = (T.parts.equiv x z).1 + (T.parts.equiv x w).1 :=
    congrArg (fun p : ((U.V.pullback f).sum (U.V.pullback f)).E x => p.1) he
  have h2 : (T.parts.equiv x (z + w)).2 = (T.parts.equiv x z).2 + (T.parts.equiv x w).2 :=
    congrArg (fun p : ((U.V.pullback f).sum (U.V.pullback f)).E x => p.2) he
  dsimp only
  erw [h1,h2]
  rw [map_add,map_add,smul_add]
  abel

private lemma partSmul (x : BT m) (c : ℂ) (v : T.W.E x) :
    part B T x (c • v) =
      ((c.re : ℂ) • (part B T x v).1 - (c.im : ℂ) • (part B T x v).2,
       (c.im : ℂ) • (part B T x v).1 + (c.re : ℂ) • (part B T x v).2) := by
  unfold part component
  rw [T.action]
  simp only [map_sub,map_add,map_smul]
  rfl

private lemma combineSmul (x : BT m) (c : ℂ) (v : T.W.E x) :
    combine B T Complex.I x (c • v) = c • combine B T Complex.I x v ∧
    combine B T (-Complex.I) x (c • v) = star c • combine B T (-Complex.I) x v := by
  unfold combine
  rw [partSmul]
  dsimp only
  have a : (c.re : ℂ) + Complex.I * c.im = c := by rw [mul_comm,Complex.re_add_im]
  have b : (c.re : ℂ) - Complex.I * c.im = star c := by
    apply Complex.ext <;> simp
  constructor
  · conv_rhs => lhs; rw [← a]
    match_scalars <;> ring_nf; rw [Complex.I_sq]; ring
  · rw [← b]
    match_scalars <;> ring_nf; rw [Complex.I_sq]; ring

open Bundles.Frames Bundles.FrameEquivalence
private lemma inverseFamily (V : VBundle ℝ X) (D : VBundle ℝ Y) (p : C(X,Y))
    (a : ∀ x, V.E x ≃L[ℝ] D.E (p x)) (r : V.rank = D.rank)
    (ha : Continuous fun z : V.Total => (⟨p z.1,a z.1 z.2⟩ : D.Total))
    {Z : Type} [TopologicalSpace Z] (x : Z → X) (hx : Continuous x)
    (v : ∀ z, D.E (p (x z))) (hv : Continuous fun z => (⟨p (x z),v z⟩ : D.Total)) :
    Continuous fun z => (⟨x z,(a (x z)).symm (v z)⟩ : V.Total) := by
  apply localCont
  intro z
  let e := trivializationAt V.F V.E (x z)
  let S := x ⁻¹' e.baseSet
  refine ⟨S,e.open_baseSet.preimage hx,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  let q := LinearEquiv.funCongrLeft ℝ ℝ (finCongr r.symm)
  let d (w : S) := coordinates V e (x w.val) w.property
  let j (w : S) := (q.symm.trans (d w).symm).trans (a (x w.val)).toLinearEquiv
  have hc : ∀ u, Continuous (fun w : S => (⟨p (x w.val),j w u⟩ : D.Total)) := by
    intro u
    exact ha.comp (from_std V e (hx.comp continuous_subtype_val) (fun w : S => w.property)
      (continuous_const (y := q.symm u)))
  have h := inverse_cont (V := D) (fun w : S => p (x w.val))
    (p.continuous.comp (hx.comp continuous_subtype_val)) j hc (fun w => v w.val)
    (hv.comp continuous_subtype_val)
  have h' := from_std V e (hx.comp continuous_subtype_val) (fun w : S => w.property)
    (q.symm.toContinuousLinearEquiv.continuous.comp h)
  apply h'.congr
  intro w
  simp only [Function.comp_apply,j,LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm,d]
  have qe (u : Std ℝ V.rank) : q.symm.toContinuousLinearEquiv (q u) = u := q.symm_apply_apply u
  rw [qe,LinearEquiv.symm_apply_apply]
  rfl

private lemma combinationCont (V : VBundle ℂ X) {Z : Type} [TopologicalSpace Z]
    (x : Z → X) (hx : Continuous x) (u v : ∀ z, V.E (x z)) (c : ℂ)
    (hu : Continuous fun z => (⟨x z,u z⟩ : V.Total))
    (hv : Continuous fun z => (⟨x z,v z⟩ : V.Total)) :
    Continuous fun z => (⟨x z,u z + c • v z⟩ : V.Total) := by
  apply localCont
  intro z
  let e := trivializationAt V.F V.E (x z)
  let S := x ⁻¹' e.baseSet
  refine ⟨S,e.open_baseSet.preimage hx,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have h := from_std V e (hx.comp continuous_subtype_val) (fun w : S => w.property)
    ((to_std V e (fun w : S => w.property) (hu.comp continuous_subtype_val)).add
      ((to_std V e (fun w : S => w.property) (hv.comp continuous_subtype_val)).const_smul c))
  apply h.congr
  intro w
  dsimp only [Function.comp_apply]
  simp only [Pi.add_apply,Pi.smul_apply]
  let d := coordinates V e (x w.val) w.property
  have hdm : d.symm (d (u w.val) + c • d (v w.val)) = u w.val + c • v w.val := by
    rw [← map_smul,← map_add,LinearEquiv.symm_apply_apply]
  exact congrArg (fun a : V.E (x w.val) => (⟨x w.val,a⟩ : V.Total)) hdm

private lemma combineCont (c : ℂ) : Continuous fun p : T.W.Total =>
    (⟨p.1,combine B T c p.1 p.2⟩ : B.W.Total) := by
  have hp : Continuous fun p : T.W.Total => p.1 := FiberBundle.continuous_proj _ _
  let V := U.V.pullback f
  have hs := (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous.comp T.parts.continuous
  apply combinationCont B.W _ hp
  · exact inverseFamily B.W.underlyingReal U.V f B.a B.eqRank B.cont _ hp _
      ((Bundles.Operations.lift_cont U.V f).comp hs.fst)
  · exact inverseFamily B.W.underlyingReal U.V f B.a B.eqRank B.cont _ hp _
      ((Bundles.Operations.lift_cont U.V f).comp hs.snd)

variable (g : ∀ i : Fin m, (factor L i).Metric)
private def rootCoord (x : BT m) (z : T.W.E x) :
    ∀ j : Fin m ⊕ Fin m, (conjugateFactors L m j).E x
  | .inl i => B.split.coord x (combine B T Complex.I x z) (Fin.cast B.rank.symm i)
  | .inr i => antiDual (factor L i) (g i) x
      (B.split.coord x (combine B T (-Complex.I) x z) (Fin.cast B.rank.symm i))

private def roots (x : BT m) :
    T.W.E x →ₗ[ℂ] (∀ j : Fin m ⊕ Fin m, (conjugateFactors L m j).E x) where
  toFun := rootCoord B T g x
  map_add' z w := by
    funext j
    cases j with
    | inl i =>
      simp only [Pi.add_apply,rootCoord,combineAdd,map_add]
    | inr i =>
      simp only [Pi.add_apply,rootCoord,combineAdd,map_add]
      exact antiAdd _ _ _ _ _
  map_smul' c z := by
    funext j
    cases j with
    | inl i =>
      simp only [RingHom.id_apply,Pi.smul_apply,rootCoord,(combineSmul B T x c z).1,map_smul]
    | inr i =>
      simp only [RingHom.id_apply,Pi.smul_apply,rootCoord,(combineSmul B T x c z).2,map_smul]
      erw [antiMul,star_star]

private theorem rootsInj (x : BT m) : Function.Injective (roots B T g x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hp : combine B T Complex.I x z = 0 := by
    apply (B.split.coord x).injective
    rw [map_zero]
    funext j
    obtain ⟨i,rfl⟩ := (finCongr B.rank.symm).surjective j
    exact congrFun hz (.inl i)
  have hn : combine B T (-Complex.I) x z = 0 := by
    apply (B.split.coord x).injective
    rw [map_zero]
    funext j
    obtain ⟨i,rfl⟩ := (finCongr B.rank.symm).surjective j
    exact antiZero _ (g i) x _ (congrFun hz (.inr i))
  unfold combine at hp hn
  rw [neg_smul,← sub_eq_add_neg,sub_eq_zero] at hn
  rw [hn,← two_smul ℂ] at hp
  have hz2 := (smul_eq_zero.mp hp).resolve_left (by norm_num)
  have hz3 := (smul_eq_zero.mp hz2).resolve_left Complex.I_ne_zero
  rw [hz3,smul_zero] at hn
  apply (T.parts.equiv x).injective
  rw [map_zero]
  apply Prod.ext
  · exact (B.a x).symm.injective (hn.trans (map_zero _).symm)
  · exact (B.a x).symm.injective (hz3.trans (map_zero _).symm)

private lemma rootsCont
    (hg : ∀ i : Fin m, Continuous (fun p : (factor L i).Total =>
      (⟨p.1,antiDual (factor L i) (g i) p.1 p.2⟩ : (factor L i).dual.Total)))
    (j : Fin m ⊕ Fin m) :
    Continuous (fun p : T.W.Total =>
      (⟨p.1,roots B T g p.1 p.2 j⟩ : (conjugateFactors L m j).Total)) := by
  have h (i : Fin m) (c : ℂ) : Continuous (fun p : T.W.Total =>
      (⟨p.1,B.split.coord p.1 (combine B T c p.1 p.2) (Fin.cast B.rank.symm i)⟩ :
        (factor L i).Total)) :=
    (B.split.continuous (Fin.cast B.rank.symm i)).comp (combineCont B T c)
  cases j with
  | inl i => exact h i Complex.I
  | inr i => exact (hg i).comp (h i (-Complex.I))

include B in
private theorem geometricPairs
    (hg : ∀ i : Fin m, Continuous (fun p : (factor L i).Total =>
      (⟨p.1,antiDual (factor L i) (g i) p.1 p.2⟩ : (factor L i).dual.Total)))
    (hr : L.rank = 1) (line : complexLineType) : Paired T L := by
  have dim : T.W.rank = m+m :=
    T.rank.trans (B.eqRank.symm.trans (B.realRank.trans (by rw [B.rank,two_mul])))
  let e : Fin T.W.rank ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by simp [dim])
  let M := conjugateFactors L m
  have r (j : Fin m ⊕ Fin m) : (M j).rank = 1 := by
    cases j with
    | inl i => exact hr
    | inr i =>
      obtain ⟨E,laws,_⟩ := line
      exact (laws (factor L i) hr).2.2.1.choose
  have dims (x : BT m) :
      Module.finrank ℂ (T.W.E x) = Module.finrank ℂ (∀ j, (M j).E x) := by
    rw [VectorBundle.finrank_eq ℂ T.W.F T.W.E x,Module.finrank_pi_fintype]
    have hm (j) : Module.finrank ℂ ((M j).E x) = 1 :=
      (VectorBundle.finrank_eq ℂ (M j).F (M j).E x).trans (r j)
    simp only [hm,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_sum,
      Fintype.card_fin]
    exact dim
  let d (x : BT m) := LinearEquiv.ofInjectiveOfFinrankEq (roots B T g x) (rootsInj B T g x) (dims x)
  let k (x : BT m) := LinearEquiv.piCongrLeft ℂ (fun j => (M j).E x) e
  refine ⟨e,⟨⟨fun j => r (e j),fun x => (d x).trans (k x).symm,?_⟩⟩⟩
  intro j
  exact rootsCont B T g hg (e j)
end Geometry

open Top03Specs.LocalSingular (postcompose)
private theorem restrictionFromSplitting (coordinates : coordinatesType)
    (ori : BundleOrientationSpec.existsType.{0})
    (natural : EulerLawsSpec.naturalType.{0,0}) (images : EulerSpec.imagesType.{0,0})
    (compare : comparisonComplexType.{0})
    (frames : ∀ {Z : Type} [TopologicalSpace Z] (V : VBundle ℂ Z)
       (h : V.underlyingReal.rank = 2*V.rank) (x : Z), ∃ b, ComplexFrame V h x b)
    (split : splitComplexType.{0}) (line : complexLineType) (law : Characteristic.complexType.{0})
    (pairs : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] {U : Plane Y}
       {L : VBundle ℂ (Line ℂ)} {f : C(BT m,Y)}, Block U L f →
       ∀ T : Complexification (U.V.pullback f), Bundles.LineClass.Taut L → L.rank = 1 → Paired T L)
    (rep : ∀ {Y : TopCat.{0}} {n : ℕ} (a : H ℤ Y n), ∃ g, Rep a g)
    (pull : ∀ {K : Type} [CommRing K] {Y Z : TopCat.{0}} (f : Z ⟶ Y)
       {d : ℕ} {v : H K Y d} {g}, Rep v g →
       Rep (hPullback K f d v) (fun s => g (postcompose f s)))
    (ex : ∀ {K : Type} [CommRing K] {Y : TopCat.{0}} (n : ℕ) (a : H ℤ Y n),
       ∃ b : H K Y n, ∀ f, Rep a f → Rep b (fun s => (f s : K)))
    (coefs : ∀ {K : Type} [CommRing K] (μ : NaturalCohomologyRing.{0,0} ℤ)
       (ν : NaturalCohomologyRing.{0,0} K) (Y : TopCat.{0}),
       letI := (μ.ring Y).gradedRing
       letI := (ν.ring Y).gradedRing
       ∃ ρ : HStar ℤ Y →+* HStar K Y, ∀ {n : ℕ} {a : H ℤ Y n} {x : H K Y n},
         SameCycle a x → ρ (DirectSum.of _ n a) = DirectSum.of _ n x)
    (pres : OrientedRings.presentationType) (existsComplex : complexificationExistsType.{0})
    (nat : pontryaginNaturalType.{0}) (pz : pontryaginZeroType.{0}) : restrictionType := by
  intro K _ ht μ ν m hm Y P _ _ _ _ U M A L hl hr f B
  letI := (ν.ring (TopCat.of (BT m))).gradedRing
  letI := (ν.ring (TopCat.of (BT m))).algebra
  letI := (μ.ring (TopCat.of (BT m))).gradedRing
  letI := (ν.ring (TopCat.of Y)).gradedRing
  letI := (ν.ring (TopCat.of Y)).algebra
  obtain ⟨D,hD⟩ := coordinates μ ν m L hl hr
  obtain ⟨ρ,hρ⟩ := coefs μ ν (TopCat.of (BT m))
  let F := D.symm.toAlgHom.toRingHom.comp ρ
  have hf (j : Fin m) : F (cStar μ (factor L j) 1) = MvPolynomial.X j := by
    obtain ⟨x,hx,hxg⟩ := (hD j).2
    obtain ⟨g,hg⟩ := rep (chern μ (factor L j) 1)
    apply D.injective
    change D (D.symm (ρ _)) = _
    rw [D.apply_symm_apply,← hx]
    exact hρ ⟨g,hg,hxg g hg⟩
  obtain ⟨T⟩ := existsComplex (U.V.pullback f)
  have sp := pairs B T hl hr
  have hp (i : ℕ) (p : HStar K (TopCat.of Y)) (h : IsP μ A i p) :
      ν.pullback (TopCat.ofHom f) p = D (sigma K m i) := by
    obtain ⟨y,rfl,hy⟩ := h
    obtain ⟨g,hg⟩ := rep (pontryaginValue μ A i)
    have hz : SameCycle (pontryaginValue μ T i) (hPullback K (TopCat.ofHom f) _ y) := by
      rw [(nat μ A A i).2 f T]
      exact ⟨_,pull _ hg,pull _ (hy g hg)⟩
    rw [ν.pullback_homogeneous,← hρ hz,← pairedImage μ split line pz T L hr sp F hf i]
    exact (D.apply_symm_apply _).symm
  have he (e : HStar K (TopCat.of Y)) (h : IsEuler U e) :
      ν.pullback (TopCat.ofHom f) e = D (volume K m) := by
    obtain ⟨g,u,hg,hu,hs⟩ := eulerRepresentative ori natural images compare frames μ B
      (fun hv => pull _ hv) h
    have hu' : SameCycle (B.realRank.symm ▸ chern μ B.W B.W.rank) u := ⟨g,hg,hu⟩
    rw [← hs ν,← hρ hu',castOf,← volumeImage μ split law B hm F hf]
    exact (D.apply_symm_apply _).symm
  obtain ⟨E,_,hel,_⟩ := (pres ht μ ν m hm).1 U M A
  refine ⟨injectiveOfClassFormulas pres ht μ ν m hm U M A f D hp he,D,
    fun i => (hD i).2,?_,_,hel,he _ hel⟩
  intro i
  obtain ⟨p,hp'⟩ := ex (K := K) _ (pontryaginValue μ A i)
  have h : IsP μ A i (DirectSum.of _ _ p) := ⟨p,rfl,hp'⟩
  exact ⟨_,h,hp _ _ h⟩

theorem trivial_conditional (pz : pontryaginZeroType.{0}) : trivialType :=
  trivialFromChange ProjectiveProducts.complex EulerLaws.zero
    (fun S _ v => ProjectiveFormula.change_exists S v)
    (fun h k => ProjectiveFormula.rep_unique h k) pz

theorem coordinates_conditional : coordinatesType := by
  obtain ⟨u,_,hu,_⟩ :=
    ProjectiveProducts.complexFinite ℤ
      (Classical.choice (P202.CupProduct.cohomologyRing.{0,0} ℤ)) 1
  refine coordinatesFromChange Characteristic.complexLine Characteristic.complex
    ProjectiveRing.cells ⟨u,by
      convert basisGenerator (n := 1) _ u (by decide) (by decide) hu using 1
      funext z
      exact (int_smul_eq_zsmul (inferInstanceAs (Module ℤ (H ℤ (ProjectiveRingSpec.X ℂ 1) 2))) z u).symm⟩
    (fun S _ v => ProjectiveFormula.change_exists S v)
    (by intro S inst Y Z n g v z h; exact ProjectiveFormula.change_pullback g h)
    (fun v => ProjectiveFormula.rep_exists v)
    (fun K _ a b h => ProjectiveRing.reduced_gen 1 K 1 (by decide) a b h) ?_
  intro K _ ν v hv
  apply liftGenerator ν v hv
  · intro n hn
    have t : 2+1 < Module.finrank ℝ ℂ * (n+1) := by rw [Complex.finrank_real_complex]; omega
    have q := oneRange ℂ K n 2 (by omega)
    exact ⟨q.1,q.2 t⟩
  · intro hh
    apply allPowers ν v (by decide) (by norm_num) (eventuallyStable ℂ K)
    intro n
    obtain ⟨y,_,hy,_⟩ := complexFinite K ν n
    exact replaceGenerator ν y (by decide) hy _ (hh n)

private theorem changeRep {K : Type} [CommRing K] {Y : TopCat.{0}} (n : ℕ) (a : H ℤ Y n) :
    ∃ b : H K Y n, ∀ f, Rep a f → Rep b (fun s => (f s : K)) := by
  refine changeAllDegrees (fun v => ProjectiveFormula.change_exists K v) ?_
    (fun v => ProjectiveFormula.rep_exists v) n a
  intro u
  refine ⟨ProjectiveFormula.extendCycle (n := 0) K u,fun s => ?_⟩
  rw [ProjectiveFormula.extendCycle,P202.CupProduct.cocycleValue_cycleOfCochain,
    ProjectiveFormula.extend_single]

theorem restriction_conditional (pres : OrientedRings.presentationType)
    (existsComplex : complexificationExistsType.{0}) (nat : pontryaginNaturalType.{0})
    (pz : pontryaginZeroType.{0}) : restrictionType := by
  refine restrictionFromSplitting coordinates_conditional BundleOrientation.construction
    EulerLaws.natural Euler.images Characteristic.comparisonComplex
    (fun W h x => Characteristic.Comparison.frameExists W h x)
    Characteristic.splitComplex Characteristic.complexLine Characteristic.complex ?_
    (fun v => ProjectiveFormula.rep_exists v) (by intro K inst Y Z f d v g h; exact ProjectiveFormula.rep_pullback f h)
    (fun n a => changeRep n a) ?_ pres existsComplex nat pz
  · intro m Y _ U L f B T hl hr
    obtain ⟨_,_,_,g0,_⟩ := hl
    let g (i : Fin m) : (factor L i).Metric :=
      Bundles.Operations.pullMetric L (ProjectiveProducts.proj (infinite ℂ) i).hom g0
    refine geometricPairs B T g ?_ hr Characteristic.complexLine
    intro i
    apply antiCont (factor L i) (g i)
    intro l he
    exact Bundles.LineClass.continuousHom (factor L i) (VBundle.scalar ℂ (BT m))
      (fun p : (factor L i).Total => p.1) (FiberBundle.continuous_proj _ _) l he
  · intro K _ μ ν Y
    exact coefficientHom μ ν Y (fun n a => changeRep n a)
      (fun v => ProjectiveFormula.rep_exists v)
      (fun h k => ProjectiveFormula.rep_unique h k)
      (fun a b => ProjectiveRing.reduced_mul (μ.ring Y) (ν.ring Y) a b)
end JointTopology.OrientedTorus

theorem _root_.«JointTopology».«OrientedTorus».«coordinates» : _root_.«JointTopology».«OrientedTorus».«coordinatesType» :=
  @_root_.«JointTopology».«OrientedTorus».«coordinates_conditional»

theorem _root_.«JointTopology».«OrientedTorus».«restriction» : _root_.«JointTopology».«OrientedTorus».«restrictionType» :=
  @_root_.«JointTopology».«OrientedTorus».«restriction_conditional» (@_root_.«JointTopology».«OrientedRings».«presentation») (@_root_.«JointTopology».«Characteristic».«complexificationExists».{0}) (@_root_.«JointTopology».«Characteristic».«pontryaginNatural».{0}) (@_root_.«JointTopology».«Characteristic».«pontryaginZero».{0})

theorem _root_.«JointTopology».«OrientedTorus».«trivial» : _root_.«JointTopology».«OrientedTorus».«trivialType» :=
  @_root_.«JointTopology».«OrientedTorus».«trivial_conditional» (@_root_.«JointTopology».«Characteristic».«pontryaginZero».{0})
