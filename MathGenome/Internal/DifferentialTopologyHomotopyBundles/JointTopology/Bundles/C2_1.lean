import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Thom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import Mathlib.Topology.Subpath
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs.LocalOrientation P202Specs.RelativeSingularChains
  P202Specs.SingularChains P202Specs.CohomologyPairs
open scoped TensorProduct ChangeOfRings Topology
namespace JointTopology.BundleOrientation
open BOrientationSpec LinearSignSpec LocalSystems ThomSpec BundleOrientationSpec
universe u v w

abbrev orientationSystem : orientationSystemType.{u} := BundleOrientationSpec.orientationSystem
theorem construction : existsType.{u} :=
  ⟨BOrientation.assembly, BOrientation.transition, BOrientation.fiber⟩

variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
def canonical : Orientation V :=
  ⟨BOrientation.system V, BOrientation.identify V, by
    intro i x y p hx hy hp a d ha hd
    change BOrientation.move V (.mk p) (BOrientation.identify V x a) = BOrientation.identify V y d
    rw [BOrientation.identify_eq V i x hx a ha, BOrientation.identify_eq V i y hy d hd]
    exact BOrientation.move_chart V i p hp⟩

section Algebra
variable {R : Type v} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

def basisOf {a : M} (h : IsGenerator R a) : R ≃ₗ[R] M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M a) h

lemma basis_one {a : M} (h : IsGenerator R a) : basisOf h 1 = a :=
  LinearMap.toSpanSingleton_apply_one R M a

lemma generates (e : R ≃ₗ[R] M) : IsGenerator R (e 1) := by
  have h : (fun r : R => r • e 1) = e := by
    funext r
    rw [← map_smul, smul_eq_mul, mul_one]
  unfold IsGenerator
  rw [h]
  exact e.bijective

lemma send_gen {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    {a : M} (h : IsGenerator R a) : IsGenerator R (e a) := by
  simpa only [LinearEquiv.trans_apply, basis_one] using generates ((basisOf h).trans e)

lemma either_sign {A : Type*} [AddCommGroup A] [Module ℤ A] {a b : A}
    (ha : IsGenerator ℤ a) (hb : IsGenerator ℤ b) : b = a ∨ b = -a := by
  let e := (basisOf hb).trans (basisOf ha).symm
  have h : e 1 * e.symm 1 = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have he : basisOf ha (e 1) = b := by simp [e,basis_one]
  rw [← he]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h|h <;> simp [h,basis_one]

variable (L : System.{v,v,u} R X)
def trivialize (e : ∀ x, R ≃ₗ[R] L.obj x)
    (he : ∀ x y (p : x ⟶ y), L.map p (e x 1) = e y 1) : constLine R X ≅ L :=
  NatIso.ofComponents (fun x => (e x).toModuleIso) (by
    intro x y p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change R at r
    change e y r = L.map p (e x r)
    have h := congrArg (fun a : L.obj y => (r : R) • a) (he x y p)
    simpa only [← map_smul, smul_eq_mul, mul_one] using h.symm)

lemma pair_line (g : ∀ x, L.obj x) (hg : ∀ x, IsGenerator R (g x))
    (hp : ∀ x y (p : x ⟶ y), L.map p (g x) = g y ∨ L.map p (g x) = -g y) :
    ∃ e : tensor (X := TopCat.of X) L L ≅ constLine R X,
      ∀ x (a : L.obj x), a = g x ∨ a = -g x → e.hom.app x (a ⊗ₜ[R] a) = (1 : R) := by
  let b := fun x => ((TensorProduct.lid R R).symm.trans
    (TensorProduct.congr (basisOf (hg x)) (basisOf (hg x))))
  have h : ∀ x, b x 1 = g x ⊗ₜ[R] g x := by
    intro x
    simp [b, basis_one]
  let T := tensor (X := TopCat.of X) L L
  have hp' : ∀ x y (p : x ⟶ y), T.map p (b x 1) = b y 1 := by
    intro x y p
    rw [h,h]
    change TensorProduct.map (L.map p).hom (L.map p).hom _ = _
    rw [TensorProduct.map_tmul]
    rcases hp x y p with hh|hh <;> simp [hh,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  refine ⟨(trivialize T b hp').symm, ?_⟩
  intro x a ha
  change (b x).symm (a ⊗ₜ[R] a) = 1
  apply (b x).symm_apply_eq.mpr
  rw [h]
  rcases ha with rfl|rfl <;> simp [TensorProduct.neg_tmul,TensorProduct.tmul_neg]

end Algebra

def chosen (x : X) : H V x :=
  BOrientation.gen V (frame V (BOrientation.center V x) x (BOrientation.mem V x))

lemma chosen_gen (x : X) : IsGenerator ℤ (chosen V x) :=
  ((BOrientation.fiber V x).1 (frame V (BOrientation.center V x) x
    (BOrientation.mem V x))).choose_spec.1.2

def g (x : FundamentalGroupoid X) : O.system.obj x := O.fiber x.as (chosen V x.as)
lemma g_gen (x : FundamentalGroupoid X) : IsGenerator ℤ (g V O x) :=
  send_gen (O.fiber x.as) (chosen_gen V x.as)

lemma g_sign (x y : FundamentalGroupoid X) (p : x ⟶ y) :
    O.system.map p (g V O x) = g V O y ∨ O.system.map p (g V O x) = -g V O y :=
  either_sign (g_gen V O y) (send_gen (asIso (O.system.map p)).toLinearEquiv (g_gen V O x))

theorem square : squareType.{u} := by
  intro X _ V O
  obtain ⟨e,he⟩ := pair_line O.system (g V O) (g_gen V O) (g_sign V O)
  exact ⟨e, fun x a ha => he ⟨x⟩ _ (either_sign (g_gen V O ⟨x⟩) (send_gen (O.fiber x) ha))⟩

open TensorProduct.AlgebraTensorModule
variable (R : Type v) [CommRing R]

def extendBasis {S : Type} [CommRing S] (f : S →+* R) {M : ModuleCat.{0} S} (e : S ≃ₗ[S] M) :
    R ≃ₗ[R] (ModuleCat.extendScalars f).obj M :=
  letI := f.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid S R R).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (M := R) (P := R) (LinearEquiv.refl R R) e)

lemma image_gen (x : X) (a : H V x) (ha : IsGenerator ℤ a) :
    IsGenerator R (image V O R x a) := by
  let e := extendBasis R (Int.castRingHom R) (M := O.system.obj ⟨x⟩) ((basisOf ha).trans (O.fiber x))
  have h : e 1 = image V O R x a := by
    change (1 : R) ⊗ₜ[ℤ,Int.castRingHom R] (O.fiber x (basisOf ha 1)) = _
    rw [basis_one]
    rfl
  rw [← h]
  exact generates e

def includeFiber (M : ModuleCat.{0} ℤ) :
    M →+ (ModuleCat.extendScalars (Int.castRingHom R)).obj M :=
    (TensorProduct.mk ℤ ((ModuleCat.restrictScalars (Int.castRingHom R)).obj
      (ModuleCat.of R R)) M (1 : R)).toAddMonoidHom

def gR (x : FundamentalGroupoid X) : (line V O R).obj x :=
  includeFiber R _ (g V O x)

lemma gR_sign (x y : FundamentalGroupoid X) (p : x ⟶ y) :
    (line V O R).map p (gR V O R x) = gR V O R y ∨
    (line V O R).map p (gR V O R x) = -gR V O R y := by
  change includeFiber R _ (O.system.map p (g V O x)) = _ ∨
    includeFiber R _ (O.system.map p (g V O x)) = _
  rcases g_sign V O x y p with h|h
  · left
    rw [h]
    rfl
  · right
    rw [h,map_neg]
    rfl

lemma image_sign (x : X) (a : H V x) (ha : IsGenerator ℤ a) :
    image V O R x a = gR V O R ⟨x⟩ ∨ image V O R x a = -gR V O R ⟨x⟩ := by
  change includeFiber R _ (O.fiber x a) = _ ∨ includeFiber R _ (O.fiber x a) = _
  rcases either_sign (g_gen V O ⟨x⟩) (send_gen (O.fiber x) ha) with h|h
  · left
    rw [h]
    rfl
  · right
    rw [h,map_neg]
    rfl

lemma genR (x : FundamentalGroupoid X) : IsGenerator R (gR V O R x) :=
  image_gen V O R x.as _ (chosen_gen V x.as)

theorem scalar : scalarType.{u,v} := by
  intro X _ V O R _
  obtain ⟨e,he⟩ := pair_line (line V O R) (gR V O R) (genR V O R) (gR_sign V O R)
  exact ⟨image_gen V O R, e, fun x a ha => he ⟨x⟩ _ (image_sign V O R x a ha)⟩

theorem modTwo : modTwoType.{u} := by
  intro X _ V O
  let F := ZMod 2
  let b := fun x => basisOf (genR V O F x)
  have neg : ∀ x, -gR V O F x = gR V O F x := by
    intro x
    have h := congrArg (b x) (show (-1 : ZMod 2) = 1 by decide)
    simpa only [b,map_neg,basis_one] using h
  have hp : ∀ x y (p : x ⟶ y), (line V O F).map p (b x 1) = b y 1 := by
    intro x y p
    simp only [b,basis_one]
    exact (gR_sign V O F x y p).elim id fun h => h.trans (neg y)
  refine ⟨(trivialize _ b hp).symm, ?_⟩
  intro x a ha
  apply (b ⟨x⟩).symm_apply_eq.mpr
  rw [show b ⟨x⟩ 1 = _ from basis_one (genR V O F ⟨x⟩)]
  exact (image_sign V O F x a ha).elim id fun h => h.trans (neg _)

open FundamentalGroupoid in
lemma on_paths (P : ∀ x y : FundamentalGroupoid X, (x ⟶ y) → Prop)
    (hid : ∀ x, P x x (𝟙 x))
    (hcomp : ∀ x y z p q, P x y p → P y z q → P x z (p ≫ q))
    (hl : ∀ a : X, ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∀ x y : X, ∀ p : Path x y, (∀ t, p t ∈ U) → P ⟨x⟩ ⟨y⟩ (fromPath (.mk p))) :
    ∀ x y p, P x y p := by
  choose U ho ha hp using hl
  rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
  obtain ⟨t,h0,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a => p ⁻¹' U a) (fun a => (ho a).preimage p.continuous)
    (fun s _ => Set.mem_iUnion.mpr ⟨p s,ha _⟩)
  have H : ∀ n, P _ _ (fromPath (.mk (p.subpath 0 (t n)))) := by
    intro n
    induction n with
    | zero =>
      rw [h0, Path.subpath_self]
      exact hid _
    | succ n ih =>
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t n) (t (n+1))]
      refine hcomp _ _ _ _ (fromPath (.mk (p.subpath (t n) (t (n+1)))) ) ih ?_
      obtain ⟨a,hu⟩ := hs n
      apply hp a
      intro s
      have h := Set.mem_range_self (f := ⇑(p.subpath (t n) (t (n+1)))) s
      rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ n))] at h
      exact Set.image_subset_iff.mpr hu h
  have h := H N
  rw [hN N le_rfl, Path.subpath_zero_one] at h
  have hc : ∀ a b (ha : a = x) (hb : b = y),
      P _ _ (fromPath (.mk (p.cast ha hb))) → P _ _ (fromPath (.mk p)) := by
    rintro _ _ rfl rfl h'
    exact h'
  exact hc _ _ p.source p.target h

lemma neg_gen {S : Type*} [CommRing S] {A : Type*} [AddCommGroup A] [Module S A]
    {a : A} (ha : IsGenerator S a) : IsGenerator S (-a) := by
  simpa using send_gen (LinearEquiv.neg S (M := A)) ha

lemma ext_gen {S : Type*} [CommRing S] {A B : Type*} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] {a : A} (ha : IsGenerator S a) {f g : A →ₗ[S] B}
    (h : f a = g a) : f = g := by
  ext x
  obtain ⟨r,rfl⟩ := ha.2 x
  rw [map_smul,map_smul,h]

theorem orientation : orientationType.{u} := by
  intro X _ V O a ha
  have hg : ∀ x, IsGenerator ℤ (a x) := by
    intro x
    obtain ⟨i,U,_,hx,h,s,hb⟩ := ha x
    obtain ⟨b,hb,he⟩ := hb x hx
    rw [he]

    have heq : b = BOrientation.gen V (frame V i x (h hx)) :=
      (DLinearSign.oriented_eq ℤ _ _ hb).trans
        (DLinearSign.oriented_eq ℤ _ _ (BOrientation.oriented V _)).symm
    rw [heq]
    have hh := ((BOrientation.fiber V x).1 (frame V i x (h hx))).choose_spec.1.2
    rcases Int.isUnit_eq_one_or s.isUnit with he|he
    · simpa [he,BOrientation.gen] using hh
    · simpa [he,BOrientation.gen] using neg_gen hh
  let b := fun x : FundamentalGroupoid X => (basisOf (hg x.as)).trans (O.fiber x.as)
  have hb : ∀ x, b x 1 = O.fiber x.as (a x.as) := by simp [b,basis_one]
  refine ⟨hg,trivialize O.system b ?_, fun x => hb ⟨x⟩⟩
  apply on_paths
  · intro x
    simp
  · intro x y z p q h k
    rw [O.system.map_comp,ModuleCat.comp_apply,h,k]
  intro t
  obtain ⟨i,U,ho,ht,h,s,hs⟩ := ha t
  refine ⟨U,ho,ht,?_⟩
  intro x y p hp
  have hx : x ∈ U := p.source ▸ hp 0
  have hy : y ∈ U := p.target ▸ hp 1
  obtain ⟨c,hc,ec⟩ := hs x hx
  obtain ⟨d,hd,ed⟩ := hs y hy
  rw [hb,hb]
  dsimp only
  rw [ec,ed,map_zsmul,map_zsmul,map_zsmul,O.chart i p (h hx) (h hy) (fun u => h (hp u)) c d hc hd]


section Lift
open P202Specs.SingularChains
variable {A : TopCat.{0}} {B : TopCat.{u}} (e : A ≃ₜ B)
def simplex (n : ℕ) : Simplex A n ≃ Simplex B n :=
  (simplexEquiv A n).trans
    ((Homeomorph.continuousMapCongr (Homeomorph.refl _) e).trans (simplexEquiv B n).symm)

abbrev Cn := P202Specs.SingularChains.Chains
def raiseC (n : ℕ) : Cn ℤ A n ≃ₗ[ℤ] Cn ℤ B n :=
  Finsupp.mapDomain.linearEquiv ℤ ℤ (simplex e n)

lemma single (n : ℕ) (s : Simplex A n) (r : ℤ) :
    raiseC e n (Finsupp.single s r) = Finsupp.single (simplex e n s) r := by
  simp [raiseC,Finsupp.mapDomain.linearEquiv]

lemma face_eq {n : ℕ} (i : Fin (n+2)) (s : Simplex A (n+1)) :
    simplex e n (face i s) = face i (simplex e (n+1) s) := by
  apply (simplexEquiv B n).injective
  rw [P202.SingularChains.simplexEquiv_face]
  simp only [simplex,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [P202.SingularChains.simplexEquiv_face]
  ext
  rfl

lemma bd_eq (n : ℕ) (a : Cn ℤ A (n+1)) :
    raiseC e n (P202Specs.SingularChains.boundary ℤ ℤ A n a) =
    P202Specs.SingularChains.boundary ℤ ℤ B n (raiseC e (n+1) a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s r =>
    simp only [single, P202.SingularChains.boundary_single,map_sum,map_zsmul,face_eq]

variable {P : Pair.{0}} {Q : Pair.{u}} (f : P.space ≃ₜ Q.space)
  (g : P.sub ≃ₜ Q.sub) (h : ∀ z : P.sub, f z.val = (g z).val)
include h in
lemma inclusion_eq (n : ℕ) (a : Cn ℤ P.sub n) :
    raiseC f n ((chainMap ℤ ℤ P.inclusion).f n a) =
      (chainMap ℤ ℤ Q.inclusion).f n (raiseC g n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s r =>
    rw [single,P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single,single]
    congr 1
    apply (simplexEquiv Q.space n).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [simplex,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [P202.SingularChains.simplexEquiv_postcomp]
    ext x
    exact h _

def raiseQ (h : ∀ z : P.sub, f z.val = (g z).val) (n : ℕ) :
    chainQuotient ℤ ℤ P n ≃ₗ[ℤ] chainQuotient ℤ ℤ Q n :=
  Submodule.Quotient.equiv _ _ (raiseC f n) (by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,(inclusion_eq f g h n a).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := (raiseC g n).surjective a
      exact ⟨_,⟨b,rfl⟩,inclusion_eq f g h n b⟩)

def raiseD (h : ∀ z : P.sub, f z.val = (g z).val) (n : ℕ) :
    (ordinary ℤ ℤ P).X n ≃ₗ[ℤ] (ordinary ℤ ℤ Q).X n :=
  (coords P n).trans ((raiseQ f g h n).trans (coords Q n).symm)

def project (T : Pair.{w}) {n : ℕ} (a : Cn ℤ T.space n) : (ordinary ℤ ℤ T).X n :=
  (projection (ordinaryFunctor ℤ ℤ) T).f _ ((ordinaryNonnegativeIso ℤ ℤ T.space n).inv a)

lemma coords_project (T : Pair.{w}) (n : ℕ) (a : Cn ℤ T.space n) :
    coords T n (project T a) = Submodule.Quotient.mk a := by
  have hh := congrArg (fun m : (ordinaryComplex ℤ ℤ T.space).X (n : ℤ) ⟶ _ =>
    m ((ordinaryNonnegativeIso ℤ ℤ T.space n).inv a))
    (P202.RelativeSingularChains.ordinary_degree ℤ ℤ T n)
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply] at hh
  exact (congrArg (chainQuotientEquiv ℤ ℤ T n) hh).trans
    (P202.CohomologyPairs.chainQuotientEquiv_projection ℤ T n a)

lemma project_bd (T : Pair.{w}) (n : ℕ) (a : Cn ℤ T.space (n+1)) :
    (ordinary ℤ ℤ T).d (n+1 : ℕ) n (project T a) =
      project T (P202Specs.SingularChains.boundary ℤ ℤ T.space n a) := by
  have hh : (ordinaryNonnegativeIso ℤ ℤ T.space (n+1)).inv ≫
      (projection (ordinaryFunctor ℤ ℤ) T).f (n+1 : ℕ) ≫
      (ordinary ℤ ℤ T).d (n+1 : ℕ) n =
      (complex ℤ ℤ T.space).d (n+1) n ≫ (ordinaryNonnegativeIso ℤ ℤ T.space n).inv ≫
      (projection (ordinaryFunctor ℤ ℤ) T).f n := by
    rw [(projection (ordinaryFunctor ℤ ℤ) T).comm,← P202.SingularChains.ordinary_boundary]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) a

include h in
lemma raise_project (n : ℕ) (a : Cn ℤ P.space n) :
    raiseD f g h n (project P a) = project Q (raiseC f n a) := by
  apply (coords Q n).injective
  simp only [raiseD, LinearEquiv.trans_apply,coords_project,LinearEquiv.apply_symm_apply]
  rfl

include h in
lemma raise_bd (n : ℕ) (a : (ordinary ℤ ℤ P).X n.succ) :
    raiseD f g h n ((ordinary ℤ ℤ P).d (n+1 : ℕ) n a) =
    (ordinary ℤ ℤ Q).d (n+1 : ℕ) n (raiseD f g h (n+1) a) := by
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (coords P (n+1) a)
  have ha := (coords P (n+1)).injective ((coords_project P _ b).trans hb)
  subst a
  rw [project_bd,raise_project,raise_project,project_bd,bd_eq]

lemma compare_cycles {S : Type} [CommRing S]
    (C : ChainComplex (ModuleCat.{0} S) ℤ) (D : ChainComplex (ModuleCat.{u} S) ℤ) (n : ℤ)
    (e : C.X n ≃ₗ[S] D.X n)
    (hg : ∀ a, (C.sc n).g a = 0 ↔ (D.sc n).g (e a) = 0)
    (hl : ∃ l : C.X ((ComplexShape.down ℤ).prev n) ≃ₗ[S] D.X ((ComplexShape.down ℤ).prev n),
      ∀ b, e (C.d ((ComplexShape.down ℤ).prev n) n b) = D.d ((ComplexShape.down ℤ).prev n) n (l b)) :
    ∃ E : C.homology n ≃ₗ[S] D.homology n, ∀ z : (C.sc n).g.hom.ker,
      ∃ w : (D.sc n).g.hom.ker, w.val = e z.val ∧ E (cycleValue C n z) = cycleValue D n w := by
  obtain ⟨l,hf⟩ := hl
  let k := e.ofSubmodules (C.sc n).g.hom.ker (D.sc n).g.hom.ker (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hg x).mp hx
    · obtain ⟨x,rfl⟩ := e.surjective y
      exact fun hx => ⟨x,(hg x).mpr hx,rfl⟩)
  have hk : ∀ b, k ((C.sc n).moduleCatToCycles b) = (D.sc n).moduleCatToCycles (l b) :=
    fun b => Subtype.ext (hf b)
  let q := Submodule.Quotient.equiv (C.sc n).moduleCatToCycles.range
    (D.sc n).moduleCatToCycles.range k (by
      ext y
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩
        exact ⟨_,(hk b).symm⟩
      · rintro ⟨d,rfl⟩
        obtain ⟨b,rfl⟩ := l.surjective d
        exact ⟨_,⟨b,rfl⟩,hk b⟩)
  refine ⟨(C.sc n).moduleCatHomologyIso.toLinearEquiv.trans
    (q.trans (D.sc n).moduleCatHomologyIso.toLinearEquiv.symm), fun z => ⟨k z,rfl,?_⟩⟩
  simp only [cycleValue,LinearEquiv.trans_apply]
  exact congrArg (fun x => (D.sc n).moduleCatHomologyIso.toLinearEquiv.symm (q x))
    ((C.sc n).moduleCatHomologyIso.toLinearEquiv.apply_symm_apply (Submodule.Quotient.mk z))

include h in
lemma compare_degree (n : ℕ) :
    ∃ E : relativeHomology ℤ ℤ P n ≃ₗ[ℤ] relativeHomology ℤ ℤ Q n,
    ∀ z : ((ordinary ℤ ℤ P).sc (n : ℤ)).g.hom.ker,
      ∃ w : ((ordinary ℤ ℤ Q).sc (n : ℤ)).g.hom.ker,
        w.val = raiseD f g h n z.val ∧
        E (cycleValue (ordinary ℤ ℤ P) n z) = cycleValue (ordinary ℤ ℤ Q) n w := by
  refine compare_cycles (ordinary ℤ ℤ P) (ordinary ℤ ℤ Q) n (raiseD f g h n) ?_ ?_
  · intro a
    change (ordinary ℤ ℤ P).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) a = 0 ↔
      (ordinary ℤ ℤ Q).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) (raiseD f g h n a) = 0
    rw [show (ComplexShape.down ℤ).next (n : ℤ) = n - 1 from (ComplexShape.down ℤ).next_eq' (by simp)]
    cases n with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (0-1) (by decide)).1
      have := ModuleCat.subsingleton_of_isZero (P202.RelativeSingularChains.ordinary_negative ℤ ℤ Q (0-1) (by decide)).1
      exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    | succ n =>
      rw [show ((n+1 : ℕ) : ℤ)-1 = n by omega, ← raise_bd f g h n, map_eq_zero_iff _ (raiseD f g h n).injective]
  · rw [show (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) from (ComplexShape.down ℤ).prev_eq' (by simp)]
    exact ⟨raiseD f g h (n+1),raise_bd f g h n⟩

end Lift

def raiseSub (x : X) : (localPair (V.E x) 0).sub ≃ₜ (fiberPair V x).sub where
  toFun z := ⟨ULift.up z.val,z.property⟩
  invFun z := ⟨z.val.down,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _

theorem bridge : bridgeType.{u} := by
  intro X _ V x
  let f : (localPair (V.E x) 0).space ≃ₜ (fiberPair V x).space := Homeomorph.ulift.symm
  have H := compare_degree (P := localPair (V.E x) 0) (Q := fiberPair V x) f
    (raiseSub V x) (fun _ => rfl)
  constructor
  · obtain ⟨e,he⟩ := H V.rank
    refine ⟨e,?_⟩
    intro z a ha
    obtain ⟨w,hw,heq⟩ := he z
    refine ⟨w,?_,heq⟩
    rw [hw]
    simp only [raiseD,LinearEquiv.trans_apply,ha,LinearEquiv.apply_symm_apply]
    rfl
  · intro j hj
    obtain ⟨e,_⟩ := H j
    have := ModuleCat.subsingleton_of_isZero ((BOrientation.fiber V x).2 j (by omega))
    exact ModuleCat.isZero_iff_subsingleton.mpr (e.symm.injective.subsingleton)


open P202Specs.UniversalCoefficientsCohomology in
theorem identity : identityType.{u,v} := by
  intro X _ V x M _ _ f
  let P := fiberPair V x
  let C := ordinary ℤ ℤ P
  let k := previousDegree V.rank
  have hz : Limits.IsZero (C.homology k) := by
    unfold k
    cases he : V.rank with
    | zero => exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (-1) (by decide)).2
    | succ n => exact (bridge V x).2 n (by omega)
  have := ModuleCat.subsingleton_of_isZero hz
  have : Subsingleton (actualExt ℤ M C k) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology k) M Module.Projective.of_free
      (AlgebraicExt.resolutionFamily ℤ (C.homology k)).val
      (AlgebraicExt.resolutionFamily ℤ (C.homology k)).property 0
  obtain ⟨α, _, _, hexact, hsurj, _⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees ℤ M).2 P V.rank
  have hi : Function.Injective (evaluation ℤ M C V.rank) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨a,rfl⟩ := (hexact c).mp hc
    rw [show a = 0 from Subsingleton.elim _ _]
    exact α.toAddMonoidHom.map_zero
  obtain ⟨c,hc⟩ := hsurj f
  exact ⟨c,hc,fun d hd => hi (hd.trans hc.symm)⟩

def asLinear {A B : Type*} [AddCommGroup A] [AddCommGroup B] [hA : Module ℤ A] [hB : Module ℤ B]
    (f : A →+ B) : A →ₗ[ℤ] B where
  __ := f
  map_smul' n a := by
    exact (congrArg f (int_smul_eq_zsmul hA n a)).trans
      ((map_zsmul f n a).trans (int_smul_eq_zsmul hB n (f a)).symm)

theorem generator : generatorType.{u,v} := by
  intro X _ V O R _ x e
  let f : orientationFiber V x →ₗ[ℤ] (line V O R).obj ⟨x⟩ :=
    (asLinear (includeFiber R (O.system.obj ⟨x⟩))).comp (e.symm.trans (O.fiber x)).toLinearMap
  obtain ⟨c,hc,hu⟩ := identity V x _ f
  refine ⟨c,fun z => DFunLike.congr_fun hc z,?_⟩
  intro a ha d hd
  apply hu
  apply ext_gen (send_gen e ha)
  rw [hd]
  change image V O R x a = image V O R x (e.symm (e a))
  rw [e.symm_apply_apply]

variable {Y : Type u} [TopologicalSpace Y] (f : C(Y,X))

def pullChart (i : Chart V) : Chart (V.pullback f) :=
  have := i.property
  ⟨i.val.pullback f, Bundle.Trivialization.pullback_linear ℝ i.val f⟩

lemma pullFrame (i : Chart V) (y : Y) (hy : f y ∈ i.val.baseSet) :
    frame (V.pullback f) (pullChart V f i) y hy = frame V i (f y) hy := by
  have h : (frame (V.pullback f) (pullChart V f i) y hy).symm =
      (frame V i (f y) hy).symm := by
    apply ContinuousLinearEquiv.ext
    funext z
    rfl
  exact congrArg ContinuousLinearEquiv.symm h

lemma pullOriented (i : Chart V) (y : Y) (hy : f y ∈ i.val.baseSet) :
    Oriented ℤ (frame (V.pullback f) (pullChart V f i) y hy) 1
      (BOrientation.gen V (frame V i (f y) hy)) := by
  rw [pullFrame V f i y hy]
  exact BOrientation.oriented V (frame V i (f y) hy)

set_option maxHeartbeats 350000 in
theorem base : baseType.{u} := by
  intro X Y _ _ V O f D
  let L := pullback (TopCat.ofHom f) O.system
  let e := fun y : FundamentalGroupoid Y => (D.fiber y.as).symm.trans (O.fiber (f y.as))
  have he : ∀ y a, e ⟨y⟩ (D.fiber y a) = O.fiber (f y) a := by
    intro y a
    exact congrArg (O.fiber (f y)) ((D.fiber y).symm_apply_apply a)
  refine ⟨NatIso.ofComponents (F := D.system) (G := L) (fun y => (e y).toModuleIso) ?_, he⟩
  apply on_paths
  · intro y
    simp
  · intro x y z p q h k
    rw [D.system.map_comp, L.map_comp, Category.assoc,k,← Category.assoc,h,Category.assoc]
  intro t
  let i := BOrientation.center V (f t)
  let j := pullChart V f i
  refine ⟨f ⁻¹' i.val.baseSet,i.val.open_baseSet.preimage f.continuous,BOrientation.mem V _,?_⟩
  intro x y p hp
  have hx : f x ∈ i.val.baseSet := by simpa using (show f (p 0) ∈ i.val.baseSet from hp 0)
  have hy : f y ∈ i.val.baseSet := by simpa using (show f (p 1) ∈ i.val.baseSet from hp 1)
  let a := BOrientation.gen V (frame V i (f x) hx)
  let d := BOrientation.gen V (frame V i (f y) hy)
  have hD := D.chart j p hx hy hp a d (pullOriented V f i x hx) (pullOriented V f i y hy)
  have hO := O.chart i (p.map f.continuous) hx hy hp a d
    (BOrientation.oriented V (frame V i (f x) hx)) (BOrientation.oriented V (frame V i (f y) hy))
  have hg := send_gen (D.fiber x)
    (((BOrientation.fiber V (f x)).1 (frame V i (f x) hx)).choose_spec.1.2)
  apply ModuleCat.hom_ext
  apply ext_gen hg
  change e ⟨y⟩ (D.system.map (FundamentalGroupoid.fromPath (.mk p)) (D.fiber x a)) =
    O.system.map (FundamentalGroupoid.fromPath (.mk (p.map f.continuous))) (e ⟨x⟩ (D.fiber x a))
  rw [hD,he,he,hO]

/-- The actual integral system obtained by lifting paths in the sign covering. -/
abbrev integralSystem := orientationSystem V (canonical V)

/-- The identification required by Thom.twisted, using the change of
universe on relative singular simplices. -/
def thomIdent (x : X) : orientationFiber V x ≃ₗ[ℤ] O.system.obj ⟨x⟩ :=
  (bridge V x).1.choose.symm.trans (O.fiber x)

theorem fiberIdentity (x : X) :
    ∃! c : relativeCohomology ℤ (orientationFiber V x) (fiberPair V x) V.rank,
      JointTopology.Chains.relativePairing_value ℤ (orientationFiber V x)
        (fiberPair V x) V.rank c = LinearMap.id :=
  identity V x _ LinearMap.id

/-- Restriction value in precisely the scalar convention of Thom.twisted. -/
theorem thomFiberClass (x : X) :
    ∃ c : relativeCohomology ℤ ((line V O R).obj ⟨x⟩) (fiberPair V x) V.rank,
      ∀ z, JointTopology.Chains.relativePairing_value ℤ ((line V O R).obj ⟨x⟩)
        (fiberPair V x) V.rank c z =
        (1 : R) ⊗ₜ[ℤ,Int.castRingHom R] (thomIdent V O x z) := by
  obtain ⟨c,hc,_⟩ := generator V O R x (bridge V x).1.choose
  exact ⟨c,hc⟩

end JointTopology.BundleOrientation
