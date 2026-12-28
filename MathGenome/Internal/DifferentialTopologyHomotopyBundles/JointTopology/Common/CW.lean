import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW

open P202.Cellular Set
universe u v

namespace JointTopology

/-- CW pairs in the sense used for cellular cochains with local coefficients. -/
def IsCWPair (X : Type u) [TopologicalSpace X] [CWStructure X] (A : Set X) : Prop :=
  ∃ L : Subcomplex X, L.carrier = A

def subcomplexInclusion (X : Type u) [TopologicalSpace X] [CWStructure X]
    (L : Subcomplex X) : C(L, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Relative cell attachments, including those over non-CW bases. -/
def IsRelativeCW (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  Nonempty (RelativeCWAttachment X A)

/-- Only the dimensions of cells added to A are bounded below. -/
def AttachesCellsAtLeast (X : Type u) [TopologicalSpace X] (A : Set X) (d : ℕ) : Prop :=
  ∃ R : RelativeCWAttachment X A, ∀ n < d, IsEmpty (R.layer n).Index

theorem RelativeCWAttachment.continuous_iff {X : Type u} [TopologicalSpace X]
    {A : Set X} (R : RelativeCWAttachment X A) {Y : Type v} [TopologicalSpace Y]
    (f : X → Y) :
    Continuous f ↔ Continuous (fun x : A => f x.val) ∧
      ∀ n (i : (R.layer n).Index), Continuous (fun x => f ((R.layer n).disk i x).val) := by
  constructor
  · intro h
    exact ⟨h.comp continuous_subtype_val, fun n i =>
      h.comp (continuous_subtype_val.comp ((R.layer n).disk i).continuous)⟩
  rintro ⟨hA, hd⟩
  have hs : ∀ n, Continuous (fun x : R.stage n => f x.val) := by
    intro n
    induction n with
    | zero => rw [R.initial]; exact hA
    | succ n ih =>
      apply (R.layer n).quotient_map.continuous_iff.mpr
      exact continuous_sum_dom.mpr ⟨ih, continuous_sigma_iff.mpr (hd n)⟩
  apply continuous_iff_isClosed.mpr
  intro F hF
  exact (R.final_topology _).mpr fun n => hF.preimage (hs n)

end JointTopology
