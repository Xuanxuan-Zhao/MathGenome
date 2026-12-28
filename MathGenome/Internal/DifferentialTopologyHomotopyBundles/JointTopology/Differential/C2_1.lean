import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import Mathlib.LinearAlgebra.Pi

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.UniversalCoefficientsCohomology
open P202.LocalOrientation P202.CompactOrientation
namespace JointTopology.FiniteSupport
universe u v
variable (R : Type u) [CommRing R] {M : Type v} [TopologicalSpace M]

lemma singleton_apply (x : M) (j : ℕ) (a : SupportedGroup R M {x} j) :
    restrictPoint R (Set.mem_singleton x) j a = a := by
  change (relativeHomologyFunctor R R (j : ℤ)).map (𝟙 (localPair M x)) a = a
  erw [CategoryTheory.Functor.map_id]
  rfl

lemma finite_bijective [T2Space M] (j : ℕ) (P : Set M) (hp : P.Finite) :
    Function.Bijective (localRestrictions R P j) := by
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    have := ModuleCat.subsingleton_of_isZero (emptySupport_isZero R (M := M) j)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, funext fun x => x.property.elim⟩⟩
  | @insert x P hx hp ih =>
    rw [← Set.singleton_union]
    have he : ({x} : Set M) ∩ P = ∅ := Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_singleton_left.mpr hx)
    have hz (k : ℕ) : Limits.IsZero (SupportedGroup R M ({x} ∩ P) k) := by
      rw [he]
      exact emptySupport_isZero R k
    obtain ⟨inj,glue⟩ := supportGluing R {x} P isCompact_singleton hp.isCompact
    have l (a : SupportedGroup R M ({x} ∪ P) j) :
        localRestrictions R ({x} ∪ P) j a ⟨x,Or.inl rfl⟩ =
          supportLinear R (Set.subset_union_left (s := ({x} : Set M)) (t := P)) j a := by
      exact (restrictPoint_supportLinear R Set.subset_union_left (Set.mem_singleton x) j a).symm.trans
        (singleton_apply R x j _)
    constructor
    · intro a b h
      apply inj j (hz (j+1)) a b
      · rw [← l,← l,h]
      apply ih.1
      funext y
      change restrictPoint R y.property j _ = restrictPoint R y.property j _
      rw [restrictPoint_supportLinear,restrictPoint_supportLinear]
      exact congrFun h ⟨y.val,Or.inr y.property⟩
    intro f
    obtain ⟨b,hb⟩ := ih.2 (fun y => f ⟨y.val,Or.inr y.property⟩)
    have := ModuleCat.subsingleton_of_isZero (hz j)
    obtain ⟨a,ha,hb'⟩ := glue j (f ⟨x,Or.inl rfl⟩) b (Subsingleton.elim _ _)
    refine ⟨a,?_⟩
    funext t
    obtain ⟨y,hy⟩ := t
    rcases hy with hy|hy
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact (l a).trans ha
    · have h := congrFun hb ⟨y,hy⟩
      rw [← hb'] at h
      change restrictPoint R hy j _ = _ at h
      rw [restrictPoint_supportLinear] at h
      exact h

variable [IsDomain R] [IsPrincipalIdealRing R]

lemma eval_bijective (n : ℕ) (A : P202Specs.LocalOrientation.Manifold n M)
    (P : Set M) (hp : P.Finite) :
    Function.Bijective (evaluation R R (P202Specs.RelativeSingularChains.ordinary R R
      (supportedPair M P)) (n : ℤ)) := by
  let C := P202Specs.RelativeSingularChains.ordinary R R (supportedPair M P)
  let k := previousDegree n
  have h : Subsingleton (C.homology k) := by
    unfold k C
    cases n with
    | zero =>
      exact ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative R R (supportedPair M P) (-1) (by omega)).2
    | succ j =>
      let := A.hausdorff
      have (x : P) : Subsingleton (LocalGroup R M x.val j) :=
        ModuleCat.subsingleton_of_isZero ((JointTopology.Orientation.«local» R (j+1) M A
          x.val j).2 (by omega))
      exact (finite_bijective R j P hp).1.subsingleton
  have : Module.Free R (C.homology k) := Module.Free.of_subsingleton R _
  have : Subsingleton (actualExt R R C k) :=
    P103.Ch11.VanishingAndFlatness.ext_projective R (C.homology k) R Module.Projective.of_free
      (AlgebraicExt.resolutionFamily R (C.homology k)).val
      (AlgebraicExt.resolutionFamily R (C.homology k)).property 0
  obtain ⟨α, _, _, hexact, hsurj, _⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees R R).2 (supportedPair M P) n
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, hsurj⟩
  intro a ha
  obtain ⟨z, rfl⟩ := (hexact a).mp ha
  rw [show z = 0 from Subsingleton.elim _ _, map_zero]

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma generator_dual {V : Type*} [AddCommGroup V] [Module R V]
    (g : V) (hg : IsGenerator R g) :
    Function.Bijective (fun f : V →ₗ[R] R => f g) := by
  constructor
  · intro a b h
    change a g = b g at h
    ext z
    obtain ⟨r,rfl⟩ := hg.2 z
    rw [map_smul,map_smul,h]
  · intro r
    let e := LinearEquiv.ofBijective (LinearMap.id (R := R) (M := R) |>.smulRight g) hg
    have he : e 1 = g := one_smul R g
    refine ⟨r • e.symm.toLinearMap,?_⟩
    change r • e.symm g = r
    rw [← he,e.symm_apply_apply,smul_eq_mul,mul_one]

theorem restriction : restrictionType.{u,v} := by
  classical
  intro R _ _ _ n M _ A P _
  let := A.hausdorff
  have hp := Set.toFinite P
  have hb := finite_bijective R n P hp
  refine ⟨hb,?_,?_⟩
  · let e := LinearEquiv.ofBijective (localRestrictions R P n) hb
    let E := LinearEquiv.ofBijective _ (eval_bijective R n A P hp)
    let L : ((x : P) → LocalGroup R M x.val n →ₗ[R] R) ≃ₗ[R]
        (((x : P) → LocalGroup R M x.val n) →ₗ[R] R) :=
      LinearMap.lsum R (fun x : P => LocalGroup R M x.val n) R
    let D := (E.trans (e.arrowCongr (LinearEquiv.refl R R))).trans L.symm
    refine ⟨D,?_,?_⟩
    · intro a z
      have h : L (D a) (e z) = E a z := by
        unfold D
        rw [LinearEquiv.trans_apply,L.apply_symm_apply,LinearEquiv.trans_apply,
          LinearEquiv.arrowCongr_apply,e.symm_apply_apply]
        rfl
      rw [← show E a z = evaluation R R _ _ a z from rfl,← h]
      unfold L
      rw [LinearMap.lsum_apply,LinearMap.sum_apply]
      rfl
    · intro g hg
      have h (x : P) := generator_dual R (g x) (hg x)
      constructor
      · intro a b he
        apply D.injective
        funext x
        exact (h x).1 (congrFun he x)
      · intro f
        choose b hb using fun x => (h x).2 (f x)
        obtain ⟨a,rfl⟩ := D.surjective b
        exact ⟨a,funext hb⟩
  · intro o hM
    obtain ⟨z,hz,hu⟩ := (JointTopology.Orientation.ordinary R n M A o hM).2
    exact ⟨z,⟨hz,hasLocalValues_restrict R (Set.subset_univ P) hz⟩, fun y hy => hu y hy.1⟩

end JointTopology.FiniteSupport
