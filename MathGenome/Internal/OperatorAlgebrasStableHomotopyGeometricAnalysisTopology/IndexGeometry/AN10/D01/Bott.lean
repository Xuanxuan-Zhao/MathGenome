import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.BottInjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.BottOnto
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Split
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Clutching

noncomputable section
namespace IndexGeometry.AN10.D01.Bott
open StableData.Spec Suspension.Spec StableOperations Groups Basics ProjectionNormal
open Algebra GrothendieckAddGroup BottMap
universe u
set_option maxHeartbeats 1500000

lemma unitalInjective (C : Type u) [CStarAlgebra C] :
    Function.Injective (beta C) := by
  let e := (kernelEquiv C).symm
  have hi : Function.Injective ((beta C).comp e.toAddMonoidHom) := by
    apply BottInjective.injective projectionMonoid unitaryGroup C
    intro n x hx
    refine ⟨_,loopRel (ampP (Star.Spec.inclusion C) hx),?_,intrinsic hx⟩
    change extension C (gvMap (Star.Spec.inclusion C) (of (v hx))) = _
    rw [gv_of,onGen]
  intro x y h
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  exact congrArg e (@hi a b h)

-- A copy of the scalars in the universe of A for the split exactness lemmas.
abbrev Scalars := C(PUnit.{u+1}, ℂ)
variable (A : Type u) [NonUnitalCStarAlgebra A]

def quotientMap : U A →⋆ₙₐ[ℂ] Scalars.{u} where
  toFun x := ContinuousMap.const _ x.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def scalarSection : Scalars.{u} →⋆ₙₐ[ℂ] U A :=
  ((StarAlgHom.ofId ℂ (U A)).comp
    (ContinuousMap.evalStarAlgHom ℂ ℂ PUnit.unit)).toNonUnitalStarAlgHom

lemma rightInv : Function.RightInverse (scalarSection A) (quotientMap A) := by
  intro f
  apply ContinuousMap.ext
  rintro ⟨⟩
  rfl

lemma augExact : IsExtension (Star.Spec.inclusion A) (quotientMap A) := by
  refine ⟨fun _ _ h => congrArg (fun z : U A => z.snd) h, ?_, (rightInv A).surjective⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨a,rfl⟩
    rfl
  · intro h
    exact ⟨x.snd,Unitization.ext (congrArg (fun f : Scalars.{u} => f PUnit.unit)
      (show quotientMap A x = 0 from h)).symm rfl⟩

lemma suspRightInv :
    Function.RightInverse (mapSA (scalarSection A)) (mapSA (quotientMap A)) := by
  intro f
  exact Subtype.ext (ContinuousMap.ext fun t => rightInv A (f.val t))

lemma suspExact : IsExtension (mapSA (Star.Spec.inclusion A)) (mapSA (quotientMap A)) := by
  refine ⟨?_,?_,(suspRightInv A).surjective⟩
  · intro f g h
    exact Subtype.ext (ContinuousMap.ext fun t => (augExact A).1
      (congrArg (fun v : SA (U A) => v.val t) h))
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨f,rfl⟩
      exact Subtype.ext (ContinuousMap.ext fun _ => rfl)
    · intro h
      let y : SA A := ⟨⟨fun t => (x.val t).snd,
        Unitization.continuous_snd.comp x.val.continuous⟩,
        fun t ht => by change (x.val t).snd = 0; rw [x.property t ht]; rfl⟩
      refine ⟨y,Subtype.ext (ContinuousMap.ext fun t => ?_)⟩
      change Star.Spec.inclusion A (x.val t).snd = x.val t
      exact Unitization.ext (congrArg (fun f : SA Scalars.{u} => f.val t PUnit.unit)
        (show mapSA (quotientMap A) x = 0 from h)).symm rfl

theorem betaBijective : Function.Bijective (beta A) := by
  have h₀ := Split.zeroSplit (augExact A) (rightInv A)
  have h₁ := Split.oneSplit (suspExact A) (suspRightInv A)
  let i := Star.Spec.inclusion A
  constructor
  · intro x y h
    apply h₀.1
    apply unitalInjective (U A)
    exact (natural i x).trans ((congrArg (kOne (mapSA i)) h).trans (natural i y).symm)
  · intro y
    obtain ⟨x,hx⟩ := BottOnto.beta_surjective (U A) (kOne (mapSA i) y)
    have e : kZero (quotientMap A) x = 0 := by
      apply unitalInjective Scalars.{u}
      rw [natural, hx, map_zero]
      exact (h₁.2.1 _).mpr ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := (h₀.2.1 x).mp e
    refine ⟨a,h₁.1 ?_⟩
    exact (natural i a).symm.trans ((congrArg (beta (U A)) ha).trans hx)

def bottIso : K0 A ≃+ K1 (SA A) :=
  AddEquiv.ofBijective (beta A) (betaBijective A)

def doubleZero : K0 (SA (SA A)) ≃+ K0 A :=
  (Clutching.suspensionIso (SA A)).trans (bottIso A).symm

def doubleOne : K1 (SA (SA A)) ≃+ K1 A :=
  (bottIso (SA A)).symm.trans (Clutching.suspensionIso A)

variable {A} {D : Type u} [NonUnitalCStarAlgebra D]

lemma inverseNatural (f : A →⋆ₙₐ[ℂ] D) (a : K1 (SA A)) :
    (bottIso D).symm (kOne (mapSA f) a) = kZero f ((bottIso A).symm a) := by
  apply (bottIso D).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (kOne (mapSA f)) ((bottIso A).apply_symm_apply a).symm).trans
    (natural f _).symm

lemma zeroNatural (f : A →⋆ₙₐ[ℂ] D) (a : K0 (SA (SA A))) :
    doubleZero D (kZero (mapSA (mapSA f)) a) = kZero f (doubleZero A a) :=
  (congrArg (bottIso D).symm (ClutchMap.natural (mapSA f) a)).trans
    (inverseNatural f _)

lemma oneNatural (f : A →⋆ₙₐ[ℂ] D) (a : K1 (SA (SA A))) :
    doubleOne D (kOne (mapSA (mapSA f)) a) = kOne f (doubleOne A a) :=
  (congrArg (Clutching.suspensionIso D) (inverseNatural (mapSA f) a)).trans
    (ClutchMap.natural f _)

theorem periodicity : Spec.periodicity.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,bottIso,
    doubleZero,doubleOne,?_,?_,?_,?_⟩
  · intro A D _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    change gvMap (unitMap f) z.val = _
    rw [e,map_sub]
    exact congrArg₂ (· - ·) (gv_of (unitMap f) hx) (gv_of (unitMap f) hy)
  · intro A D _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro A _ a n x hx hP h
    exact ⟨_,loopRel hx,formula a hx h,fun t => (valueEq _ t).trans (atLoop hx t)⟩
  · intro A D _ _ f
    exact ⟨natural f,zeroNatural f,oneNatural f⟩

end IndexGeometry.AN10.D01.Bott
