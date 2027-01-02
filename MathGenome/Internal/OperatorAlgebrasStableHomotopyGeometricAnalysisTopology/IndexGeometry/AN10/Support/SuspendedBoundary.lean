import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SuspendedBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.IndexBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FunctionLift

noncomputable section
namespace IndexGeometry.AN10.SuspendedBoundary
open StableData.Spec StableOperations ProjectionNormal D01 D01.Groups D01.Basics
open Suspension.Spec Algebra GrothendieckAddGroup IndexMap
open Bott (bottIso)
open Clutching (suspensionIso)
universe u v w
set_option maxHeartbeats 3000000

theorem suspension : Spec.suspension.{u,v,w} := by
  intro I A D _ _ _ i π h
  refine ⟨?_,?_,?_⟩
  · intro f g e
    exact Subtype.ext (ContinuousMap.ext fun t =>
      h.1 (congrArg (fun x : SA A => x.val t) e))
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      have m : i (y.val t) ∈ Set.range i := ⟨_,rfl⟩
      rw [h.2.1] at m
      exact m
    · intro e
      have mem (t : unitInterval) : x.val t ∈ Set.range i := by
        rw [h.2.1]
        exact congrArg (fun z : SA D => z.val t) (show mapSA π x = 0 from e)
      let y := fun t => (imageEquiv h).symm ⟨x.val t, mem t⟩
      have eq (t) : i (y t) = x.val t :=
        congrArg Subtype.val ((imageEquiv h).apply_symm_apply ⟨x.val t,mem t⟩)
      have cy : Continuous y := (imageEquiv h).symm.continuous.comp
        (x.val.continuous.subtype_mk mem)
      exact ⟨⟨⟨y,cy⟩,fun t ht => h.1 ((eq t).trans
        ((x.property t ht).trans (map_zero i).symm))⟩,Subtype.ext (ContinuousMap.ext eq)⟩
  · intro f
    obtain ⟨g,c,e,z,_⟩ := FunctionLift.lifts A D π h.2.2 unitInterval f.val f.val.continuous
    exact ⟨⟨⟨g,c⟩,fun t ht => z t (f.property t ht)⟩,Subtype.ext (ContinuousMap.ext e)⟩

variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D}

def delta (h : IsExtension i π) : K0 D →+ K1 I :=
  (suspensionIso I).toAddMonoidHom.comp
    ((index (suspension h)).comp (bottIso D).toAddMonoidHom)

lemma mapComp (f : I →⋆ₙₐ[ℂ] A) (g : A →⋆ₙₐ[ℂ] D) :
    mapSA (g.comp f) = (mapSA g).comp (mapSA f) := rfl

lemma natural {I' A' D' : Type u} [NonUnitalCStarAlgebra I'] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra D'] {j : I' →⋆ₙₐ[ℂ] A'} {ρ : A' →⋆ₙₐ[ℂ] D'}
    (h : IsExtension i π) (k : IsExtension j ρ)
    (a : I →⋆ₙₐ[ℂ] I') (b : A →⋆ₙₐ[ℂ] A') (c : D →⋆ₙₐ[ℂ] D')
    (s : b.comp i = j.comp a) (t : c.comp π = ρ.comp b) (z : K0 D) :
    kOne a (delta h z) = delta k (kZero c z) := by
  have e := IndexMap.natural (suspension h) (suspension k) (mapSA a) (mapSA b)
    (mapSA c) (by rw [← mapComp,← mapComp,s]) (by rw [← mapComp,← mapComp,t])
    (BottMap.beta D z)
  change kOne a (ClutchMap.sigma I (index (suspension h) (BottMap.beta D z))) =
    ClutchMap.sigma I' (index (suspension k) (BottMap.beta D' (kZero c z)))
  rw [← ClutchMap.natural,e,BottMap.natural]

lemma betaNatural (f : A →⋆ₙₐ[ℂ] D) (x : K0 A) :
    bottIso D (kZero f x) = kOne (mapSA f) (bottIso A x) := BottMap.natural f x

lemma sigmaNatural (f : I →⋆ₙₐ[ℂ] A) (x : K0 (SA I)) :
    suspensionIso A (kZero (mapSA f) x) = kOne f (suspensionIso I x) :=
  ClutchMap.natural f x

lemma exactQuotient (h : IsExtension i π) (z : K0 D) :
    delta h z = 0 ↔ ∃ x, kZero π x = z := by
  change suspensionIso I (index (suspension h) (bottIso D z)) = 0 ↔ _
  rw [map_eq_zero_iff _ (suspensionIso I).injective,IndexKernel.kernelIff]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨x,rfl⟩ := (bottIso A).surjective y
    exact ⟨x,(bottIso D).injective ((betaNatural π x).trans e)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(betaNatural π x).symm⟩

lemma exactIdeal (h : IsExtension i π) (z : K1 I) :
    kOne i z = 0 ↔ ∃ x, delta h x = z := by
  obtain ⟨y,rfl⟩ := (suspensionIso I).surjective z
  rw [← sigmaNatural,map_eq_zero_iff _ (suspensionIso A).injective,IndexRange.exactIndex (suspension h)]
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨x,rfl⟩ := (bottIso D).surjective b
    exact ⟨x,congrArg (suspensionIso I) e⟩
  · rintro ⟨x,e⟩
    exact ⟨bottIso D x,(suspensionIso I).injective e⟩

theorem boundary : Spec.boundary.{u} := by
  refine ⟨suspension,projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,
    @index,?_,bottIso,suspensionIso,?_,?_,@delta,?_,?_⟩
  · intro A E _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    change gvMap (unitMap f) z.val = _
    rw [e,map_sub]
    exact congrArg₂ (· - ·) (gv_of (unitMap f) hx) (gv_of (unitMap f) hy)
  · intro A E _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro I A D _ _ _ i π h n x hx
    obtain ⟨l⟩ := liftExists h hx
    refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
    intro w hw e
    let k : IndexMap.Lift π x := ⟨w,hw,e⟩
    rw [q_eq,q_eq]
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,IndexMap.formula h hx k⟩
  · intro A _ a n x hx hP e
    exact ⟨_,BottMap.loopRel hx,BottMap.formula a hx e,
      fun t => (BottMap.valueEq _ t).trans (BottMap.atLoop hx t)⟩
  · intro A _ n x hx
    exact ⟨ClutchMap.existsFrame hx,fun z hP e w hw =>
      ⟨ClutchMap.endRel hx hw,ClutchMap.formula hx z hP e hw⟩⟩
  · intro I A D I' A' D' _ _ _ _ _ _ i π j ρ h k a b c s t z
    exact natural h k a b c s t z
  · intro I A D _ _ _ i π h
    exact ⟨fun _ => rfl,exactQuotient h,exactIdeal h⟩

end IndexGeometry.AN10.SuspendedBoundary
