import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPanelStages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPanelChoices

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day SSet Transitions

namespace PanelStages
open PanelChoices

section
open CategoryTheory.Limits SSet.relativeCellComplexOfMono
variable {B Y K : SSet.{v}} {n : ℕ}

/-- Glue the new cells along their entire boundaries.  The relative skeletal
pushout for the empty subcomplex has exactly one cell per nondegenerate simplex. -/
lemma glueSkeleton (s : (B.skeleton n).toSSet ⟶ Y)
    (g : B.nonDegenerate n → (Δ[n] ⟶ Y))
    (h : ∀ c, ∂Δ[n].ι ≫ g c = boundaryMap c ≫ s) :
    ∃ z : (B.skeleton (n+1)).toSSet ⟶ Y,
      Subcomplex.homOfLE (B.skeleton.monotone (Nat.le_succ n)) ≫ z = s ∧
      ∀ c, attach c ≫ z = g c := by
  let i := (⊥ : B.Subcomplex).ι
  have e (m : ℕ) : skeletonOfMono i m = B.skeleton m := by
    simp [skeletonOfMono, i]
  let a := Subcomplex.homOfLE (e n).le
  let q := Subcomplex.homOfLE (e (n+1)).ge
  let cell (c : Cell i n) : B.nonDegenerate n := ⟨c.simplex, c.nonDegenerate⟩
  let G : sigmaStdSimplex i n ⟶ Y := Sigma.desc fun c => g (cell c)
  have hg (c : Cell i n) : c.ιSigmaStdSimplex ≫ G = g (cell c) := by
    exact Sigma.ι_comp_desc _ _
  have sq : t i n ≫ a ≫ s = l i n ≫ G := by
    apply Sigma.hom_ext
    intro c
    have ht : c.ιSigmaBoundary ≫ t i n ≫ a = boundaryMap (cell c) := by
      rw [t, Cell.ιSigmaBoundary, Sigma.ι_comp_desc_assoc]
      rfl
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    rw [c.ι_l_assoc, hg, h, ← Category.assoc (t i n), ← Category.assoc, ht]
  let po := isPushout i n
  let w := po.desc _ _ sq
  have old : r i n ≫ w = a ≫ s := po.inl_desc _ _ _
  have added : b i n ≫ w = G := po.inr_desc _ _ _
  refine ⟨q ≫ w, ?_, fun c => ?_⟩
  · exact congrArg (Subcomplex.homOfLE (e n).ge ≫ ·) old
  · let j : Cell i n := ⟨c.val, c.property, by simp [i]⟩
    have hj : j.ιSigmaStdSimplex ≫ b i n = attach c ≫ q := by
      rw [b, Cell.ιSigmaStdSimplex, Sigma.ι_comp_desc]
      rfl
    rw [← Category.assoc, ← hj, Category.assoc, added]
    exact hg j

/-- Adjunction leaves the cell index and all the restriction equations
unchanged when a parameter is put on the left. -/
lemma gluePrisms (s : K ⊗ (B.skeleton n).toSSet ⟶ Y)
    (g : B.nonDegenerate n → (K ⊗ Δ[n] ⟶ Y))
    (h : ∀ c, (K ◁ ∂Δ[n].ι) ≫ g c = (K ◁ boundaryMap c) ≫ s) :
    ∃ z : K ⊗ (B.skeleton (n+1)).toSSet ⟶ Y,
      (K ◁ Subcomplex.homOfLE (B.skeleton.monotone (Nat.le_succ n))) ≫ z = s ∧
      ∀ c, (K ◁ attach c) ≫ z = g c := by
  have ht (c) : ∂Δ[n].ι ≫ curry (g c) = boundaryMap c ≫ curry s := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, h]
  obtain ⟨w, hw, hw'⟩ := glueSkeleton (curry s) (fun c => curry (g c)) ht
  exact ⟨uncurry w, by rw [← uncurry_natural_left, hw, uncurry_curry],
    fun c => by rw [← uncurry_natural_left, hw', uncurry_curry]⟩

end

abbrev Stage (d : ℕ) := Δ[2] ⊗ (layer.{v} d).toSSet ⟶ Categories.{v}

/-- Keep the horn equation with the invariant on each stage. The invariant
can retain the choices on common faces needed by subsequent attachments. -/
def Good (k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v})
    (I : ∀ d, Stage.{v} d → Prop) (d : ℕ) (s : Stage.{v} d) : Prop :=
  (Λ[2,0].ι ▷ (layer d).toSSet) ≫ s = ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ k ∧
    I d s

variable {G E : SymmetricMonoidal.{v}} {p : value G.val 1 ⟶ value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {I : ∀ d, Stage.{v} d → Prop}

lemma start (initial : ∃ s, I 0 s)
    (horn : ∀ s, I 0 s → (Λ[2,0].ι ▷ (layer 0).toSSet) ≫ s =
      ((Λ[2,0] : SSet) ◁ (layer 0).ι) ≫ k) :
    Nonempty {s : Stage 0 // Good k I 0 s} := by
  obtain ⟨s, hs⟩ := initial
  exact ⟨s, horn s hs, hs⟩

lemma realized (test : ∀ s, I 0 s → Monoidal.Realizes (SSet.yonedaEquiv (unary ≫ s))
    (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1))))
    {s : Stage 0} (h : Good k I 0 s) :
    Monoidal.Realizes (SSet.yonedaEquiv (unary ≫ s))
      (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1))) :=
  test s h.2

/-- Recursion takes place on the subtype, so each successor is chosen for
the actual preceding map and carries the invariant for the next step. -/
theorem stages (init : Nonempty {s : Stage 0 // Good k I 0 s})
    (test : ∀ s, I 0 s → Monoidal.Realizes (SSet.yonedaEquiv (unary ≫ s))
      (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1))))
    (advance : ∀ d (s : {s : Stage d // Good k I d s}),
      ∃ z : {z : Stage (d+1) // Good k I (d+1) z}, (Δ[2] ◁ step d) ≫ z.val = s.val) :
    ∃ q : ∀ d, Stage.{v} d,
      (∀ d, (Λ[2,0].ι ▷ (layer d).toSSet) ≫ q d = ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ k) ∧
      (∀ d, (Δ[2] ◁ step d) ≫ q (d+1) = q d) ∧
      Monoidal.Realizes (SSet.yonedaEquiv (unary ≫ q 0))
        (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1))) := by
  let y : ∀ d, {s : Stage d // Good k I d s} :=
    Nat.rec (Classical.choice init) (fun d s => (advance d s).choose)
  exact ⟨fun d => (y d).val, fun d => (y d).property.1,
    fun d => (advance d (y d)).choose_spec, realized test (y 0).property⟩

end PanelStages

/-- Assemble the simultaneous choices over all arities into a compatible
sequence of triangle prisms. -/
theorem panelStages : Expected.panelStages.{u,v} := by
  intro X inst small F e he y rep ff dense G q j f hq hj nat colim cg free ops
    E pres ce x p models k side₂ side₁
  obtain ⟨I, initial, horn, test, extend⟩ :=
    panelChoices.{u,v} X small F e he y rep ff dense G q j f hq hj nat colim cg free ops
      E pres ce x p models k side₂ side₁
  refine PanelStages.stages (G := G) (E := E) (p := p) (k := k) (I := I)
    (PanelStages.start initial (horn 0)) test ?_
  intro d s
  -- The invariant holds for every gluing of these particular cells.
  obtain ⟨g, boundary, _, closed⟩ := extend d s.val s.property.2
  obtain ⟨z, old, cells⟩ := PanelStages.gluePrisms s.val g boundary
  have hz := closed z old cells
  exact ⟨⟨z, horn (d+1) z hz, hz⟩, old⟩

end GeoVolumeTwo.MotDay.Restriction
