import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanWhitehead
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanFibers
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RightBoundary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanPullbacks
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import Mathlib.CategoryTheory.LiftingProperties.Limits

open CategoryTheory Limits SSet MonoidalCategory
open scoped Simplicial
open Specs.JointFoundations.FND08.KanSequence
namespace JointFoundations.FND08
universe u

namespace Whitehead
variable {X Y D F : SSet.{u}}

lemma retractContract (i : F ⟶ D) (r : D ⟶ F) (e : i ≫ r = 𝟙 F)
    (x : D _⦋0⦌) (H : D ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ H = 𝟙 D)
    (h₁ : ι₁ ≫ H = SSet.const x) :
    ∃ v : F _⦋0⦌, SimpliciallyHomotopic (𝟙 F) (SSet.const v) := by
  refine ⟨r.app _ x, .rel _ _ ⟨KanProof.makeHom (i ▷ Δ[1] ≫ H ≫ r) ?_ ?_⟩⟩
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀ H, h₀, Category.id_comp, e]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁ H, h₁, SSet.const_comp, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
lemma simplexFiber (p : X ⟶ Y) {n : ℕ} (b : Δ[n] ⟶ Y)
    (o : (Δ[n] : SSet.{u}) _⦋0⦌) (v : X _⦋0⦌) (hv : p.app _ v = b.app _ o)
    (hc : ∃ (x : (fiber p v).toSSet _⦋0⦌) (H : (fiber p v).toSSet ⊗ Δ[1] ⟶ (fiber p v).toSSet),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = SSet.const x) :
    let F := pullback (pullback.snd p b) (SSet.const o : Δ[0] ⟶ Δ[n])
    ∃ z : F _⦋0⦌, SimpliciallyHomotopic (𝟙 F) (SSet.const z) := by
  intro F
  let y : Δ[0] ⟶ Δ[n] := SSet.const o
  let q := pullback.snd p b
  let a : F ⟶ pullback p b := pullback.fst q y
  let t := stdSimplex.isTerminalObj₀.from (fiber p v).toSSet
  have hy : y ≫ b = SSet.const (base p v) := by
    unfold y base
    rw [SSet.const_comp, hv]
  have h : (a ≫ pullback.fst p b) ≫ p = SSet.const (base p v) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show a ≫ pullback.snd p b = pullback.snd q y ≫ y from pullback.condition,
      Category.assoc, hy, SSet.comp_const]
  let i := KSeq.into p v _ h
  let s := pullback.lift (fiber p v).ι (t ≫ y)
    (by rw [KSeq.incq, Category.assoc, hy, SSet.comp_const] : (fiber p v).ι ≫ p = (t ≫ y) ≫ b)
  have hs : s ≫ q = t ≫ y := pullback.lift_snd _ _ _
  let r : (fiber p v).toSSet ⟶ F := pullback.lift s t hs
  obtain ⟨x,H,h₀,h₁⟩ := hc
  refine retractContract i r ?_ x H h₀ h₁
  have ht : i ≫ t = pullback.snd q y := stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · rw [Category.assoc, show r ≫ pullback.fst q y = s from pullback.lift_fst _ _ _,
      Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, show s ≫ pullback.fst p b = (fiber p v).ι from pullback.lift_fst _ _ _]
      rfl
    · rw [Category.assoc, hs, ← Category.assoc, ht]
      exact pullback.condition.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Whitehead

theorem kanWeakBoundary : Specs.JointFoundations.FND08.kanWeakBoundary.{u} := by
  intro X Y p hX hY hp hw n
  obtain ⟨surj,hc⟩ := kanFibers p hX hY hp hw
  constructor
  intro a b sq
  let q := pullback.snd p b
  have hq : IsKanFibration q := by
    intro m k
    have := hp m k
    exact (IsPullback.of_hasPullback p b).hasLiftingProperty _
  obtain ⟨v,hv⟩ := surj (b.app _ (RightBoundary.origin n))
  have hf := Whitehead.simplexFiber p b (RightBoundary.origin n) v hv (hc v).2.2
  let u := pullback.lift a (BoundaryInclusion n) sq.w
  obtain ⟨z,hz,he⟩ := rightBoundary n q (fun m k _ => hq m k) hf u
    (pullback.lift_snd _ _ _)
  refine ⟨⟨⟨z ≫ pullback.fst p b, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hz]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he, Category.id_comp]

open Specs.JointFoundations.FND08.HornStages in
theorem kanWhitehead : Specs.JointFoundations.FND08.kanWhitehead.{u} := by
  intro X Y f hX hY hw
  -- The horn tower gives an alternative to the mapping path factorization.
  obtain ⟨_,⟨p,e,_,hp⟩,hZ,_,hi,_⟩ := hornStages f hY
  have H := kanTestDetect (i f) hi
  have w := (weakTwoOfThree (i f) p).2.1 (homotopyEquivalenceWeak _ H) (by rw [e]; exact hw)
  obtain ⟨s,hs,G,h₀,h₁,_⟩ := sectionHomotopy p (kanWeakBoundary p hZ hY hp w)
  have E : SimplicialHomotopyEquivalence p :=
    ⟨s, .rel _ _ ⟨KanProof.makeHom G h₀ h₁⟩, by rw [hs]; exact .refl _⟩
  simpa only [e] using TestProof.compose H E

theorem kanPullbackWeak : Specs.JointFoundations.FND08.kanPullbackWeak.{u} := by
  intro P A V W P' A' V' W' hA hV hW hA' hV' hW' l r f q l' r' f' q'
    pb pb' hq hq' a v w p e₁ e₂ e₃ e₄ ha hv hw
  have h := kanPullbackEquivalence pb pb' hq hq' a v w p e₁ e₂ e₃ e₄
    (kanWhitehead a hA hA' ha) (kanWhitehead v hV hV' hv) (kanWhitehead w hW hW' hw)
  exact ⟨h, homotopyEquivalenceWeak p h⟩

end JointFoundations.FND08
