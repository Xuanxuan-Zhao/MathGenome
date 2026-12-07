import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GraphCycleOnClopenBlocks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

universe u

namespace SchemeFoundations.GraphCycleOnClopenBlocks

open ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing (ComponentPresentation)
open Specs.SchemeFoundations.GraphCycleOnClopenBlocks

open private closedCyclePoint properPush_closed from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
open private closedCycle_apply_at closedCycle_apply_of_not_mem
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
open private pointDim_closedImmersion eq_of_generic_specializes mem_genericPoints_of_specializes
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

theorem productBlockIsOpen : productBlockIsOpenType.{u} := by
  intro k _ X Y p q ι κ EX EY i v
  let : IsOpenImmersion (EX.inclusion i) := EX.isOpen i
  let : IsOpenImmersion (EY.inclusion v) := EY.isOpen v
  infer_instance

theorem productBlockIsClosed : productBlockIsClosedType.{u} := by
  intro k _ X Y p q ι κ EX EY i v
  let : IsClosedImmersion (EX.inclusion i) := EX.isClosed i
  let : IsClosedImmersion (EY.inclusion v) := EY.isClosed v
  rw [pullback_map_eq_pullbackFstFstIso_inv]
  infer_instance

private theorem productBlockRange {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ) (i : ι) (v : κ) :
    Set.range (pullback.map _ _ p q (EX.inclusion i) (EY.inclusion v) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)) =
      pullback.fst p q ⁻¹' Set.range (EX.inclusion i) ∩
        pullback.snd p q ⁻¹' Set.range (EY.inclusion v) :=
  Scheme.Pullback.range_map _ _ p q (EX.inclusion i) (EY.inclusion v) (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)

theorem productBlocksDisjoint : productBlocksDisjointType.{u} := by
  intro k _ X Y p q ι κ EX EY a b hab
  rw [productBlockRange, productBlockRange, Set.disjoint_left]
  intro z ha hb
  apply hab
  apply Prod.ext
  · by_contra h
    exact Set.disjoint_left.mp (EX.disjoint h) ha.1 hb.1
  · by_contra h
    exact Set.disjoint_left.mp (EY.disjoint h) ha.2 hb.2

theorem productBlocksCover : productBlocksCoverType.{u} := by
  intro k _ X Y p q ι κ EX EY
  apply Set.eq_univ_of_forall
  intro z
  have hx : pullback.fst p q z ∈ ⋃ i, Set.range (EX.inclusion i) := by
    rw [EX.cover]
    exact Set.mem_univ _
  have hy : pullback.snd p q z ∈ ⋃ v, Set.range (EY.inclusion v) := by
    rw [EY.cover]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨(i, v), ?_⟩
  rw [productBlockRange]
  exact ⟨hi, hv⟩

private theorem genericPoints_openImmersion_iff {A X : Scheme.{u}} (f : A ⟶ X)
    [IsOpenImmersion f] (z : A) :
    f z ∈ genericPoints X ↔ z ∈ genericPoints A := by
  have he := f.isOpenEmbedding.isEmbedding
  constructor
  · intro hz
    exact mem_genericPoints_of_specializes fun w hw ↦
      he.injective (eq_of_generic_specializes hz (hw.map f.continuous))
  · intro hz
    apply mem_genericPoints_of_specializes
    intro w hw
    obtain ⟨v, rfl⟩ :=
      hw.mem_open f.isOpenEmbedding.isOpen_range (Set.mem_range_self z)
    exact congrArg f (eq_of_generic_specializes hz (he.isInducing.specializes_iff.mp hw))

private theorem stalkLength_openImmersion {A X : Scheme.{u}} (f : A ⟶ X)
    [IsOpenImmersion f] (z : A) :
    Module.length (X.presheaf.stalk (f z)) (X.presheaf.stalk (f z)) =
      Module.length (A.presheaf.stalk z) (A.presheaf.stalk z) := by
  let R := X.presheaf.stalk (f z)
  let S := A.presheaf.stalk z
  let : Algebra R S := (f.stalkMap z).hom.toAlgebra
  have h : Function.Bijective (algebraMap R S) :=
    ConcreteCategory.bijective_of_isIso (f.stalkMap z)
  let e : R ≃ₗ[R] S := LinearEquiv.ofBijective (Algebra.linearMap R S) h
  exact e.length_eq.trans (Module.length_eq_of_surjective h.2)

/-- Composition with a closed immersion extends the generic-length cycle by zero
in each degree. The pointwise formula uses the same source stalk on both sides. -/
private theorem properPush_closedCycle {A B W : Scheme.{u}} [IsNoetherian B]
    [IsNoetherian W] (r : ℤ) (a : A ⟶ B) [IsClosedImmersion a]
    (b : B ⟶ W) [IsClosedImmersion b] :
    properPush b r (closedCycle r a) = closedCycle r (a ≫ b) := by
  classical
  rw [properPush_closed]
  ext y
  by_cases hy : y.1 ∈ Set.range b
  · obtain ⟨w, hw⟩ := hy
    have hd : HasDimension (pointDim w) r := by
      have hdim : pointDim (b w) = pointDim w := pointDim_closedImmersion b w
      rw [← hdim, hw]
      exact y.2
    let x : CyclePoint B r := ⟨w, hd⟩
    have he : closedCyclePoint b r x = y := Subtype.ext hw
    rw [← he, Finsupp.embDomain_apply_self]
    by_cases hx : w ∈ Set.range a
    · obtain ⟨z, hz⟩ := hx
      have hza : a z = x.1 := hz
      have hzb : (a ≫ b) z = (closedCyclePoint b r x).1 := congrArg b hz
      rw [closedCycle_apply_at r a x z hza, closedCycle_apply_at r (a ≫ b) _ z hzb]
    · rw [closedCycle_apply_of_not_mem r a x hx, closedCycle_apply_of_not_mem]
      rintro ⟨z, hz⟩
      exact hx ⟨z, b.isClosedEmbedding.injective hz⟩
  · rw [Finsupp.embDomain_of_notMem_range, closedCycle_apply_of_not_mem]
    · rintro ⟨z, hz⟩
      exact hy ⟨a z, hz⟩
    · rintro ⟨x, hx⟩
      exact hy ⟨x.1, congrArg Subtype.val hx⟩

theorem closedCycleDecomposition : closedCycleDecompositionType.{u} := by
  classical
  intro k _ X W p ι κ _ _ E j _ block _ b _ _ _ t jPart _ hpart r
  let : ∀ i, IsClosedImmersion (E.inclusion i) := E.isClosed
  let : ∀ i, IsOpenImmersion (E.inclusion i) := E.isOpen
  simp_rw [properPush_closedCycle, hpart]
  ext y
  rw [Finsupp.finsetSum_apply]
  by_cases hy : y.1 ∈ Set.range j
  · obtain ⟨z, hz⟩ := hy
    have hcover : z ∈ ⋃ i, Set.range (E.inclusion i) := by
      rw [E.cover]
      exact Set.mem_univ _
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.mp hcover
    rw [Finset.sum_eq_single i]
    · have hw' : (E.inclusion i ≫ j) w = y.1 := (congrArg j hw).trans hz
      rw [closedCycle_apply_at r j y z hz,
        closedCycle_apply_at r (E.inclusion i ≫ j) y w hw', ← hw,
        genericPoints_openImmersion_iff (E.inclusion i), stalkLength_openImmersion]
    · intro l _ hli
      apply closedCycle_apply_of_not_mem
      rintro ⟨v, hv⟩
      have he : E.inclusion l v = z := j.isClosedEmbedding.injective (hv.trans hz.symm)
      exact Set.disjoint_left.mp (E.disjoint hli) ⟨v, he⟩ ⟨w, hw⟩
    · simp
  · rw [closedCycle_apply_of_not_mem r j y hy]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply closedCycle_apply_of_not_mem
    rintro ⟨w, hw⟩
    exact hy ⟨E.inclusion i w, hw⟩

end SchemeFoundations.GraphCycleOnClopenBlocks
