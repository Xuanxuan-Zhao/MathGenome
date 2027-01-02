import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_6
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.PointCompact
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Transfer

universe u v
namespace PC2D1.TOP01

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]

theorem ascoli_iff (F : Set C(X, Y)) (hX : IsKSpace X) :
    IsCompact (compactOpenClosure F) ↔
      (∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F))) ∧
      EqOnCompacts (J '' F) := by
  constructor
  · intro hc
    let : T2Space X := hX.1
    obtain ⟨_, hv, he⟩ := compactNecessity hc
    have hs : F ⊆ compactOpenClosure F := subset_closure
    refine ⟨fun x => ?_, fun K hK => (he K hK).mono (Set.image_mono hs)⟩
    exact (hv x).of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono hs) (hv x).isClosed)
  · rintro ⟨hv, he⟩
    obtain ⟨e, _⟩ := (closure_transfer F hX he).2.2.1
    let : CompactSpace (productClosure F) :=
      isCompact_iff_compactSpace.mp (isCompact_productClosure F hv)
    exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

theorem ascoli_closures (F : Set C(X, Y)) (hX : IsKSpace X)
    (hv : ∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F)))
    (he : EqOnCompacts (J '' F)) :
    J '' compactOpenClosure F = productClosure F ∧
    J '' pointwiseClosure F = productClosure F ∧
    (IsCompact F ↔ IsClosed (J '' F)) ∧
    (IsCompact F ↔ @IsClosed _ (pointwiseTopology X Y) F) := by
  let : T2Space X := hX.1
  obtain ⟨_, hk, _, hp⟩ := closure_transfer F hX he
  have hinj : Function.Injective (J : C(X, Y) → X → Y) :=
    fun _ _ h => DFunLike.coe_injective h
  have hfull : IsCompact F ↔ IsClosed (J '' F) := by
    refine ⟨fun hc => (compactNecessity hc).1, fun hclosed => ?_⟩
    have h : compactOpenClosure F = F :=
      (Set.image_injective.mpr hinj) (hk.trans hclosed.closure_eq)
    exact h ▸ (ascoli_iff F hX).mpr ⟨hv, he⟩
  refine ⟨hk, hp, hfull, hfull.trans ?_⟩
  let : TopologicalSpace C(X, Y) := pointwiseTopology X Y
  rw [← closure_eq_iff_isClosed, ← closure_eq_iff_isClosed]
  change productClosure F = J '' F ↔ pointwiseClosure F = F
  rw [← hp, (Set.image_injective.mpr hinj).eq_iff]

end PC2D1.TOP01
