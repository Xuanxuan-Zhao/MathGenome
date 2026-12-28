import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAtlasCompatibility
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps

namespace JointTopology.Marking
open SmoothManifolds
universe u
variable {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]

theorem maximalExtension_eq_iff {A B : Set (ModelChart n a X)}
    (hA : IsContDiffAtlas (⊤ : ℕ∞) A) (hB : IsContDiffAtlas (⊤ : ℕ∞) B) :
    maximalExtension (⊤ : ℕ∞) A = maximalExtension (⊤ : ℕ∞) B ↔
      ∀ c ∈ A, ∀ d ∈ B, ContDiffCompatible (⊤ : ℕ∞) c d := by
  constructor
  · intro h c hc
    have hc' := subset_maximalExtension hA hc
    rw [h] at hc'
    exact hc'
  · intro h
    have hu : IsContDiffAtlas (⊤ : ℕ∞) (A ∪ B) := by
      constructor
      · intro x
        obtain ⟨c, hc, hx⟩ := hA.1 x
        exact ⟨c, Or.inl hc, hx⟩
      · rintro c (hc | hc) d (hd | hd)
        · exact hA.2 c hc d hd
        · exact h c hc d hd
        · exact contDiffCompatible_symm (h d hd c hc)
        · exact hB.2 c hc d hd
    obtain ⟨C, ⟨hC, hsub⟩, _⟩ := exists_unique_maximalExtension hu
    have eA := (exists_unique_maximalExtension hA).unique
      ⟨maximalExtension_isMaximal hA, subset_maximalExtension hA⟩
      (show IsMaximalContDiffAtlas (⊤ : ℕ∞) C ∧ A ⊆ C from
        ⟨hC, Set.subset_union_left.trans hsub⟩)
    exact eA.trans ((exists_unique_maximalExtension hB).unique
      ⟨hC, Set.subset_union_right.trans hsub⟩
      ⟨maximalExtension_isMaximal hB, subset_maximalExtension hB⟩)

theorem markedIsomorphic_iff (A B : Manifold n a X) :
    MarkedIsomorphic A B ↔ A.smoothStructure = B.smoothStructure := by
  let S := A.smoothStructure
  let T := B.smoothStructure
  change (ManifoldContDiff (⊤ : ℕ∞) S.val T.val id ∧
    ManifoldContDiff (⊤ : ℕ∞) T.val S.val id) ↔ S = T
  constructor
  · rintro ⟨hf, hg⟩
    have h := (maximalExtension_eq_iff S.property.1 T.property.1).mpr (by
      intro c hc d hd
      exact contDiffCompatible_of_germs
        (fun x => (hf x).2 c hc d hd) (fun x => (hg x).2 d hd c hc))
    have fixed (U : SmoothStructure n a X) :
        maximalExtension (⊤ : ℕ∞) U.val = U.val :=
      U.property.2 _ (maximalExtension_isContDiffAtlas U.property.1)
        (subset_maximalExtension U.property.1)
    exact Subtype.ext ((fixed S).symm.trans (h.trans (fixed T)))
  · intro h
    rw [h]
    exact ⟨manifoldContDiff_id _ _ T.property.1, manifoldContDiff_id _ _ T.property.1⟩

end JointTopology.Marking
