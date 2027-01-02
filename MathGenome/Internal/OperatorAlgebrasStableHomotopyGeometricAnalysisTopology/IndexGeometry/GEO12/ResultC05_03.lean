import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_01
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CliffordContraction
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C0503
open Geometry Spin Support.CompatibleDirac Set Transport.Native SpinAction
open scoped _root_.Manifold TensorProduct ContDiff
open private contraction_sum from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CliffordContraction
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
  {E W T : SmoothBundle M ℂ} (C : CliffordModule g E)
  (P : FrameLift g o false) (f : SpinCoordinates E)
open TensorCalculus
variable {U : Set M} {x : M} {X Y : TangentField M}
abbrev e (a : M) (i : Fin M.dim) : TangentField M := fun y => P.e a y i

def A (a x : M) (v : Tangent M x) : Module.End ℂ (E.fiber x) :=
  (1/4 : ℂ) • ∑ i, C.c x (P.e a x i) * C.c x (leviCivita g (e P a i) x v)

lemma expandC (a : M) (hx : x ∈ P.U a) (v : Tangent M x) :
    C.c x v = ∑ j, (g.g x v (P.e a x j) : ℂ) • C.c x (P.e a x j) := by
  conv_lhs => rw [← (P.e a x).sum_repr v]
  apply map_sum _ _ _ |>.trans
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,g.symm x v,orthCoord P a x hx,Complex.coe_smul]

lemma expanded (a : M) (hx : x ∈ P.U a) (v : Tangent M x) :
    A C P a x v = (1/4 : ℂ) • ∑ i, ∑ j, (omegaEntry P a x v i j : ℂ) •
      (C.c x (P.e a x i) * C.c x (P.e a x j)) := by
  unfold A
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expandC C P a hx (leviCivita g _ _ _)]
  simp only [Finset.mul_sum,mul_smul_comm]
  rfl

lemma matrixA (ha : SpinAction P f C.c) (a : M) (hx : x ∈ P.U a)
    (v : Tangent M x) (u : E.fiber x) :
    f a x (A C P a x v u) = (spinMatrix P a x v).mulVec (f a x u) := by
  rw [expanded C P a hx,spinMatrixEq]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    map_smul,map_sum,ha a x hx,Matrix.smul_mulVec,Matrix.sum_mulVec,Matrix.mulVec_mulVec]

lemma commA (ha : SpinAction P f C.c) (a : M) (hx : x ∈ P.U a)
    (v : Tangent M x) (i : Fin M.dim) :
    A C P a x v * C.c x (P.e a x i) - C.c x (P.e a x i) * A C P a x v =
      C.c x (leviCivita g (e P a i) x v) := by
  ext u
  apply (f a x).injective
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,map_sub,
    matrixA C P f ha a hx, ha a x hx,ha a x hx,matrixA C P f ha a hx,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.sub_mulVec,spinMatrixComm P a x hx]
  rw [expandC C P a hx]
  simp only [vectorMatrix, Matrix.sum_mulVec,Matrix.smul_mulVec,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,ha a x hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.symm,orthCoord P a x hx]

def flat (a : M) (u : Spinor M.dim) : Sec E := fun y => (f a y).symm u

lemma flatD (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (a : M) (hx : x ∈ P.U a) (v : Tangent M x) (u : Spinor M.dim) :
    covD C.D (flat f a u) x v = A C P a x v (flat f a u x) := by
  apply (f a x).injective
  rw [matrixA C P f ha a hx]
  funext I
  rw [hd.2 a _ (P.opened a) Subset.rfl (flat f a u) (hf.2 a u) x hx]
  have hh : (fun y => f a y (flat f a u y) I) = fun _ => u I := by
    funext y
    exact congrFun ((f a y).apply_symm_apply u) I
  rw [hh]
  simp [diff,mfderiv_const]

lemma sumD {ι : Type} [Fintype ι] (ho : IsOpen U) (hx : x ∈ U)
    (s : ι → Sec E) (hs : ∀ i, E.SectionOn U (s i)) (v : Tangent M x) :
    E.SectionOn U (∑ i, s i) ∧ covD C.D (∑ i, s i) x v = ∑ i, covD C.D (s i) x v := by
  classical
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have hz : E.SectionOn U 0 := by
      intro a j
      simp only [Pi.zero_apply,map_zero]
      exact contMDiffOn_const
    refine ⟨hz,?_⟩
    have h := C.D.add U ho 0 0 hz hz x hx
    change C.D.D (0+0) x = _ at h
    rw [add_zero,eq_comm,add_eq_left] at h
    simp [covD,h]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨C0501.secAdd (hs i) ih.1,?_⟩
    rw [← ih.2]
    exact LinearMap.congr_fun (C.D.add U ho _ _ (hs i) ih.1 x hx) v

lemma commSum {ι R : Type} [Fintype ι] [Ring R] [Algebra ℂ R]
    (c p q : ι → R) (w : ι → ι → ℂ) (B : R)
    (hw : ∀ i j, w i j = -w j i) (hq : ∀ i, q i = ∑ j, w i j • c j)
    (hp : ∀ i, B * c i - c i * B = p i) :
    B * (∑ i, c i * q i) - (∑ i, c i * q i) * B =
    (∑ i, p i * q i) - ∑ i, q i * p i := by
  have h (i j) : B * (c i * c j) - c i * c j * B = p i * c j + c i * p j := by
    rw [← hp, ← hp]
    noncomm_ring
  simp only [hq, Finset.mul_sum, Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  simp only [← Finset.sum_sub_distrib,← smul_sub,h,smul_add]
  simp only [smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw,neg_smul]

def crossTerm (a x : M) (X Y : TangentField M) :=
  ∑ i, C.c x (nabla g X (e P a i) x) * C.c x (nabla g Y (e P a i) x)

lemma crossEq (ha : SpinAction P f C.c) (a : M) (hx : x ∈ P.U a)
    (X Y : TangentField M) :
    A C P a x (X x) * A C P a x (Y x) - A C P a x (Y x) * A C P a x (X x) =
    (1/4 : ℂ) • (crossTerm C P a x X Y - crossTerm C P a x Y X) := by
  have h := commSum (fun i => C.c x (P.e a x i))
    (fun i => C.c x (nabla g X (e P a i) x)) (fun i => C.c x (nabla g Y (e P a i) x))
    (fun i j => (omegaEntry P a x (Y x) i j : ℂ)) (A C P a x (X x))
    (fun i j => by rw [omegaSkew P a x hx _ i j, Complex.ofReal_neg])
    (fun i => expandC C P a hx _) (commA C P f ha a hx _)
  exact (show _ = _ from by
    rw [show A C P a x (Y x) = (1/4 : ℂ) • ∑ i,
      C.c x (P.e a x i) * C.c x (nabla g Y (e P a i) x) from rfl,
      mul_smul_comm,smul_mul_assoc,← smul_sub,h]
    rfl)

lemma twiceFlat (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (a : M) (ho : IsOpen U) (hu : U ⊆ P.U a) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (u : Spinor M.dim) :
    let s := flat f a u
    covD C.D (bundleNabla C.D Y s) x (X x) =
      (1/4 : ℂ) • (crossTerm C P a x X Y (s x) +
        ∑ i, C.c x (P.e a x i) (C.c x (nabla g X (nabla g Y (e P a i)) x) (s x))) +
      A C P a x (Y x) (A C P a x (X x) (s x)) := by
  intro s
  have hs : E.SectionOn U s := restrictSec (hf.2 a u) hu
  let Z := fun i => nabla g Y (e P a i)
  let t := fun i => mult C (e P a i) (mult C (Z i) s)
  have he (i) : VectorFieldOn M U (e P a i) := (P.smooth a i).mono hu
  have hz (i) : VectorFieldOn M U (Z i) := nabla_smooth g ho hY (he i)
  have hw (i) : E.SectionOn U (mult C (Z i) s) := C.smooth U ho _ _ (hz i) hs
  have ht (i) : E.SectionOn U (t i) := C.smooth U ho _ _ (he i) (hw i)
  obtain ⟨hS,hD⟩ := sumD C ho hx t ht (X x)
  have hc : ScalarOn M U (fun _ => (1/4 : ℂ)) := contMDiffOn_const
  have eq := C.D.locality U ho (bundleNabla C.D Y s) _ (C.D.smooth U ho _ _ hs hY)
    (C0501.secSmul hc hS) (by
      intro y hy
      rw [bundleNabla,flatD C P f ha hd hf a (hu hy) _ u]
      simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply]
      rfl) x hx
  have de : covD C.D (bundleNabla C.D Y s) x (X x) =
      (1/4 : ℂ) • ∑ i, covD C.D (t i) x (X x) := by
    rw [← hD]
    unfold covD
    rw [eq,C.D.leibniz U ho _ _ hc hS x hx]
    simp [mfderiv_const]
  have dt (i) : covD C.D (t i) x (X x) =
      C.c x (nabla g X (e P a i) x) (C.c x (Z i x) (s x)) +
      C.c x (P.e a x i) (C.c x (nabla g X (Z i) x) (s x) +
        C.c x (Z i x) (A C P a x (X x) (s x))) := by
    refine (C.compatible U ho _ _ (he i) (hw i) x hx (X x)).trans ?_
    unfold mult
    rw [C.compatible U ho _ _ (hz i) hs x hx,flatD C P f ha hd hf a (hu hx) _ u]
    rfl
  rw [de]
  simp only [dt,map_add,Finset.sum_add_distrib,smul_add,crossTerm,A,
    LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,add_assoc]
  rfl

lemma flatCurv (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (a : M) (ho : IsOpen U) (hu : U ⊆ P.U a) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (u : Spinor M.dim) :
    bundleCurvature C.D X Y (flat f a u) x =
      (1/4 : ℂ) • ∑ i, C.c x (P.e a x i)
        (C.c x (curvature g X Y (e P a i) x) (flat f a u x)) := by
  have h := LinearMap.congr_fun (crossEq C P f ha a (hu hx) X Y) (flat f a u x)
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,smul_sub] at h
  have hh : covD C.D (flat f a u) x (bracket X Y x) =
      (1/4 : ℂ) • ∑ i, C.c x (P.e a x i)
        (C.c x (nabla g (bracket X Y) (e P a i) x) (flat f a u x)) := by
    rw [flatD C P f ha hd hf a (hu hx)]
    simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply]
    rfl
  change covD C.D (bundleNabla C.D Y _) x (X x) -
    covD C.D (bundleNabla C.D X _) x (Y x) - covD C.D _ x (bracket X Y x) = _
  rw [twiceFlat C P f ha hd hf a ho hu hx hY,twiceFlat C P f ha hd hf a ho hu hx hX,hh]
  simp only [curvature,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib,smul_sub,smul_add]
  rw [sub_eq_iff_eq_add.mp h]
  abel

lemma spinLift (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (a : M) (hx : x ∈ P.U a) (v w : Tangent M x) (u : Spinor M.dim) :
    bundleCurvature C.D (extend x v) (extend x w) (flat f a u) x =
      (1/4 : ℂ) • ∑ i, ∑ j, (rm g x v w (P.e a x i) (P.e a x j) : ℂ) •
        C.c x (P.e a x i) (C.c x (P.e a x j) (flat f a u x)) := by
  have ho := (P.opened a).inter (isOpen_extChartAt_source (I := M.model) x)
  have hp : x ∈ P.U a ∩ (extChartAt M.model x).source := ⟨hx,mem_extChartAt_source x⟩
  have he (z) := (extend_smooth x z).mono (Set.inter_subset_right (s := P.U a))
  rw [flatCurv C P f ha hd hf a ho inter_subset_left hp (he v) (he w)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expandC C P a hx (curvature _ _ _ _ _)]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [representsCurvature M g _ ho _ _ _ (he v) (he w)
    ((P.smooth a i).mono inter_subset_left) x hp,extend_self,extend_self]

lemma scalarTrace (g : RiemannianMetric M) (b : Frame M x) (hb : orthonormal g x b) :
    (∑ i, ∑ j, rm g x (b i) (b j) (b j) (b i)) = scalar g x := by
  open Transport in
    obtain ⟨T,ht,_⟩ := canonical_representative g
  obtain ⟨h1,h2⟩ := Transport.contractions g _ _ (Transport.pairing_eq g)
    (Transport.isLeviCivita g) T ht x b hb
  rw [Finset.sum_comm,h2]
  simp only [h1]

lemma contract (b : Frame M x) (hb : orthonormal g x b) (u : E.fiber x) :
    (∑ i, ∑ j, ∑ k, ∑ l, (rm g x (b i) (b j) (b k) (b l) : ℂ) •
      C.c x (b i) (C.c x (b j) (C.c x (b k) (C.c x (b l) u)))) =
    (2 * (scalar g x : ℂ)) • u := by
  let c := fun i => C.c x (b i)
  have anti (i j) : c i * c j + c j * c i =
      if i = j then (-2 : ℝ) • (1 : Module.End ℂ (E.fiber x)) else 0 := by
    have hg : g.g x (b i) (b j) = if i = j then 1 else 0 :=
      congrArg (fun A : Rotation M.dim => A i j) hb
    unfold c
    rw [C.clifford,hg]
    split <;> simp [← Complex.coe_smul]
  have h := contraction_sum c anti (fun i j k l => rm g x (b i) (b j) (b k) (b l))
    (fun i j k l => firstSkew M g x _ _ _ _)
    (fun i j k l => (curvatureIdentities M g x _ _ _ _).1)
    (fun i j k l => (curvatureIdentities M g x _ _ _ _).2.1)
    (fun i j k l => (curvatureIdentities M g x _ _ _ _).2.2.1)
  rw [scalarTrace g b hb] at h
  have hu := LinearMap.congr_fun h u
  simpa only [c,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Module.End.one_apply,← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.coe_smul] using hu

lemma flatQ (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (a : M) (hx : x ∈ P.U a) (u : Spinor M.dim) :
    potential C (flat f a u) x = ((scalar g x : ℂ)/4) • flat f a u x := by
  have h := qTwice C (P.opened a) hx (hf.2 a u) (P.e a x) (P.orth a x hx)
  change Q C (P.e a x) (flat f a u) = potential C (flat f a u) x + potential C (flat f a u) x at h
  calc
    _ = (1/2 : ℂ) • Q C (P.e a x) (flat f a u) := by rw [h]; module
    _ = _ := ?_
  unfold Q F
  simp only [spinLift C P f ha hd hf a hx,map_smul,map_sum]
  simp only [← Finset.smul_sum]
  rw [contract C _ (P.orth a x hx)]
  module

lemma untwisted (ha : SpinAction P f C.c) (hd : SpinConnection P f (fun _ _ _ => 0) C.D)
    (hf : Associated P f) (ho : IsOpen U) (hx : x ∈ U) {s : Sec E} (hs : E.SectionOn U s) :
    dirac C (dirac C s) x = roughLaplacian g C.D s x + ((scalar g x : ℂ)/4) • s x := by
  have he := flatQ C P f ha hd hf x (P.covers x) (f x x (s x))
  rw [← endomorphism_apply C (P.opened x) (P.covers x)
    (show E.SectionOn _ (flat f x (f x x (s x))) from hf.2 _ _),
    show flat f x (f x x (s x)) x = s x from (f x x).symm_apply_apply _,
    endomorphism_apply C ho hx hs] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

section Product
variable {C : CliffordModule g E} {h : W.Metric} {D : W.Connection}
  {J : TensorFrame E W T} {k : T.Metric} {B : T.Connection} {a : Action T}
  (H : Twist C h D J k B a) {s : Sec E} {t : Sec W}
include H

lemma twicePure (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : W.SectionOn U t)
    (hY : VectorFieldOn M U Y) (v : Tangent M x) :
    covD B (bundleNabla B Y (pureSection J s t)) x v =
    J x (covD C.D (bundleNabla C.D Y s) x v ⊗ₜ[ℂ] t x +
      bundleNabla C.D Y s x ⊗ₜ[ℂ] covD D t x v) +
    J x (covD C.D s x v ⊗ₜ[ℂ] bundleNabla D Y t x +
      s x ⊗ₜ[ℂ] covD D (bundleNabla D Y t) x v) := by
  have h0 := H.2.2.2 U ho s t hs ht
  have h1 := H.2.2.2 U ho (bundleNabla C.D Y s) t (C.D.smooth U ho s Y hs hY) ht
  have h2 := H.2.2.2 U ho s (bundleNabla D Y t) hs (D.smooth U ho t Y ht hY)
  have he := B.locality U ho (bundleNabla B Y (pureSection J s t)) _
    (B.smooth U ho _ _ h0.1 hY) (C0501.secAdd h1.1 h2.1)
    (by intro y hy; rw [bundleNabla,h0.2 y hy,map_add]; rfl) x hx
  refine (LinearMap.congr_fun he v).trans ?_
  exact (C0501.covAdd B ho h1.1 h2.1 hx v).trans (congrArg₂ (· + ·) (h1.2 x hx v) (h2.2 x hx v))

lemma pureCurv (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : W.SectionOn U t)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    bundleCurvature B X Y (pureSection J s t) x =
    J x (bundleCurvature C.D X Y s x ⊗ₜ[ℂ] t x) +
    J x (s x ⊗ₜ[ℂ] bundleCurvature D X Y t x) := by
  change covD B (bundleNabla B Y _) x (X x) -
    covD B (bundleNabla B X _) x (Y x) - covD B _ x (bracket X Y x) = _
  rw [twicePure H ho hx hs ht hY,twicePure H ho hx hs ht hX,(H.2.2.2 U ho s t hs ht).2 x hx]
  simp only [bundleCurvature,bundleNabla,TensorProduct.sub_tmul,TensorProduct.tmul_sub,
    map_add,map_sub]
  abel
end Product

open private scalarMulOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
lemma scalarSmooth (g : RiemannianMetric M) :
    ScalarOn M U (fun x => (scalar g x : ℂ) / 4) := by
  obtain ⟨T,ht,_⟩ := Transport.canonical_representative g
  have hs : ScalarOn M univ (scalar g) := by
    rw [← Transport.scalar_eq g _ _ (Transport.pairing_eq g) (Transport.isLeviCivita g) T ht]
    exact Transport.global_smooth ⟨_, P202.Geometry.RicciScalarBianchi.scalar_smooth _ T⟩
  simp only [div_eq_mul_inv]
  exact scalarMulOn (Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hs.mono (subset_univ U)))
    contMDiffOn_const

theorem formula : Specs.IndexGeometry.GEO12.C0503.formula := by
  intro M g o E W T P f C hf _hm ha hd
  have spin := fun {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U) {s : Sec E}
      (hs : E.SectionOn U s) => untwisted C P f ha hd hf ho hx hs
  refine ⟨fun U ho s hs x hx => spin ho hx hs, ?_⟩
  intro h D J k B a H d
  obtain ⟨V,hV,hQ⟩ := square (C0501.productModule H)
  let r := fun x => (scalar g x : ℂ)/4
  refine ⟨fun x => V x - r x • (LinearMap.id : Module.End ℂ (T.fiber x)), ?_, ?_, ?_⟩
  · intro x u v
    have hl (z w t : T.fiber x) : k.h x (z-w) t = k.h x z t - k.h x w t :=
      map_sub (left (C0501.productModule H) x t) z w
    have hr (z w t : T.fiber x) : k.h x t (z-w) = k.h x t z - k.h x t w := by
      rw [k.hermitian x (z-w),hl,star_sub,← k.hermitian,← k.hermitian]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hl,hr,k.linear]
    rw [show k.h x (V x u) v = k.h x u (V x v) from hV x u v,
      k.hermitian x (r x • v),k.linear,star_mul,← k.hermitian,mul_comm]
    simp [r]
  · intro U ho t ht x hx b hb u
    let S := U ∩ E.patch x ∩ (extChartAt M.model x).source
    have hS : IsOpen S := (ho.inter (E.opened x)).inter (isOpen_extChartAt_source x)
    have hp : x ∈ S := ⟨⟨hx,E.covers x⟩,mem_extChartAt_source x⟩
    let s := frozen (E := E) x u
    have hs : E.SectionOn S s := restrictSec (frozenSmooth x u) (fun _ hy => hy.1.2)
    have ht' : W.SectionOn S t := restrictSec ht (fun _ hy => hy.1.1)
    have he (v) : VectorFieldOn M S (extend x v) := (extend_smooth x v).mono inter_subset_right
    have hq := ((hQ S hS _ (H.2.2.2 S hS s t hs ht').1).2.2 x hp).2 b hb |>.2
    have hc : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
        C.c x (b i) (C.c x (b j) (bundleCurvature C.D (extend x (b i)) (extend x (b j)) s x))) =
        r x • s x := by
      exact add_left_cancel ((squareFrame C hS hs hp b hb).symm.trans (spin hS hp hs))
    change V x (J x (s x ⊗ₜ[ℂ] t x)) = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      a x (b i) (a x (b j) (bundleCurvature B (extend x (b i)) (extend x (b j))
        (pureSection J s t) x)) at hq
    have hh (i j) := pureCurv H hS hp hs ht' (he (b i)) (he (b j))
    simp only [hh,map_add,Finset.sum_add_distrib] at hq
    have hspin := congrArg (fun z => J x (z ⊗ₜ[ℂ] t x)) hc
    simp only [TensorProduct.sum_tmul,map_sum,← TensorProduct.smul_tmul',map_smul] at hspin
    simp only [H.2.2.1] at hq ⊢
    rw [hspin] at hq
    simp only [s,frozenAt] at hq
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hq,add_sub_cancel_left]
  · intro U ho s hs
    obtain ⟨_,hv,he⟩ := hQ U ho s hs
    refine ⟨subSmooth hv (C0501.secSmul (scalarSmooth g) hs),?_⟩
    intro x hx
    change d (d s) x = roughLaplacian g B s x + r x • s x + (V x (s x) - r x • s x)
    rw [show d (d s) x = roughLaplacian g B s x + V x (s x) from (he x hx).1]
    abel

end IndexGeometry.GEO12.C0503
