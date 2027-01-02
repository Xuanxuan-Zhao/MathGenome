import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BadColors
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ApproxFixed
import Mathlib.Algebra.Module.ULift

namespace PC2D1.FND06.D02_08
open PermutationSpace ApproxFixed Set
universe u v
variable {L : Type u} {a : L → ℕ} {M : Str a} {A B : Finset ℕ}

private theorem ultra (h : Homogeneous M) : BadColors.Ultra M := by
  intro D e
  exact h D ⟨⟨fun x => ⟨e.val x, mem_univ _⟩,
    fun _ _ he => e.property.1 (congrArg Subtype.val he)⟩, e.property.2⟩

private def toEmb (e : BadColors.Into M A B) : Emb M A B where
  map := ⟨fun x => ⟨e.val.val x, e.property x⟩,
    fun _ _ he => e.val.property.1 (congrArg Subtype.val he)⟩
  rel := e.val.property.2

private def toInto (e : Emb M A B) : BadColors.Into M A B :=
  ⟨⟨fun x => (e.map x).val, fun _ _ he => e.map.injective (Subtype.ext he), e.rel⟩,
    fun x => (e.map x).property⟩

private theorem ramseyOfPairwise
    (h : ∀ D E r, 0 < r → BadColors.Ramsey M D E r) : Ramsey M := by
  classical
  intro D E r hr
  obtain ⟨H,hH⟩ := h D E r hr
  refine ⟨H, fun c => ?_⟩
  obtain ⟨b,hb⟩ := hH (fun e => c (toEmb e))
  refine ⟨toEmb b, ?_⟩
  by_cases he : Nonempty (Emb M D E)
  · obtain ⟨e⟩ := he
    exact ⟨c ((toEmb b).comp e), fun f => hb (toInto f) (toInto e)⟩
  · exact ⟨⟨0,hr⟩, fun f => (he ⟨f⟩).elim⟩

/-- A finite subcover of points witnessing failure of fixedness would
exclude all approximate solutions for a single diagonal neighborhood. -/
private theorem fixed (hom : Homogeneous M) (ram : Ramsey M)
    (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    [MulAction (Aut M) K] [ContinuousSMul (Aut M) K] :
    ∃ x : K, ∀ g : Aut M, g • x = x := by
  classical
  by_contra hn
  have moves (x : K) : ∃ g : Aut M, g • x ≠ x :=
    not_forall.mp (not_exists.mp hn x)
  choose g hg using moves
  have separate (x : K) :
      ∃ C : Set (K × K), (x, g x • x) ∈ interior C ∧ IsClosed C ∧ C ⊆ (diagonal K)ᶜ := by
    have h : (x, g x • x) ∈ (diagonal K)ᶜ := Ne.symm (hg x)
    obtain ⟨C,hC,hcl,hs⟩ := exists_mem_nhds_isClosed_subset
      (isClosed_diagonal.isOpen_compl.mem_nhds h)
    exact ⟨C, mem_interior_iff_mem_nhds.mpr hC, hcl, hs⟩
  choose C hc hcl hs using separate
  let U (x : K) := (fun y : K => (y, g x • y)) ⁻¹' interior (C x)
  have ho (x : K) : IsOpen (U x) :=
    isOpen_interior.preimage (continuous_id.prodMk (continuous_const.smul continuous_id))
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hc x⟩)
  let W := ⋂ x ∈ T, (C x)ᶜ
  have hw : IsOpen W := isOpen_biInter_finset fun x _ => (hcl x).isOpen_compl
  have hd (y : K) : (y,y) ∈ W :=
    mem_iInter₂.mpr fun x _ h => hs x h rfl
  obtain ⟨z⟩ := ‹Nonempty K›
  obtain ⟨y,_,hy⟩ := approxFixed M hom ram z (insert 1 (T.image g))
    (Finset.mem_insert_self ..) W hw hd
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hT (mem_univ y))
  exact mem_iInter₂.mp (hy (g x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hx)))
    x hx (interior_subset hyx)

theorem embeddingsAndFixedPoints (M : Str a) (hom : Homogeneous M) :
    (∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
      [MulAction (Aut M) K] [ContinuousSMul (Aut M) K],
      ∃ x : K, ∀ g : Aut M, g • x = x) ↔ Ramsey M := by
  classical
  refine ⟨fun ea => ramseyOfPairwise ?_, fun ram => fixed hom ram⟩
  intro D E r hr
  by_contra hn
  obtain ⟨_,_,hne,hc,ht,act,cont,_,hno⟩ :=
    BadColors.badColors M (ultra hom) D E r hr hn
  let X := ↥(BadColors.bad M D E r)
  letI : Nonempty X := hne.to_subtype
  letI : ContinuousSMul (Aut M) (ULift.{v} X) :=
    ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  obtain ⟨x,hx⟩ := ea (ULift.{v} X)
  exact hno ⟨x.down, fun g => congrArg ULift.down (hx g)⟩

end PC2D1.FND06.D02_08
