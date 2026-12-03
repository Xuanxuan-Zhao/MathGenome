import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SimplicialReplacementSkeleta

noncomputable section

open CategoryTheory Convexity Opposite Set
open scoped Simplicial unitInterval

universe u v w

namespace KTheoryFoundations.ReplacementCollarsSpec

open ReplacementSkeletaSpec

variable {J : Type v} [Category.{w} J]

/-- The smallest weight of a point of a standard simplex. -/
def leastWeight {k : SimplexCategory} (t : Barycentric k) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty t.weights

/-- The width at the attachment from degree `n` to degree `n+1`. -/
def collarWidth (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 2))

def collarCoordinates (n : ℕ) : Set (Barycentric ⦋n+1⦌) :=
  {t | leastWeight t < collarWidth n}

def interiorCoordinates (n : ℕ) : Set (Barycentric ⦋n+1⦌) :=
  {t | Positive t}

abbrev RestrictedPieces (F : J ⥤ TopCat.{max u v w}) (n : ℕ)
    (D : Set (Barycentric ⦋n+1⦌)) :=
  Σ c : (nerve J).nonDegenerate (n+1), F.obj c.val.left × D

def oldStage {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) (n : ℕ) :
    Set (stage.{u,v,w} π (n+1)) :=
  {z | π z.val ∈ nerveSkeleton J n}

def collarInterior {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) (n : ℕ) :
    Set (stage.{u,v,w} π (n+1)) :=
  {z | ∃ (c : (nerve J).nonDegenerate (n+1)) (x : F.obj c.val.left)
      (t : ↥(collarCoordinates n ∩ interiorCoordinates n)),
    z.val = chart.{u,v,w} F c.val (x,t.val)}

structure PairedCharts {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G}
    (hπ : RespectsProjection.{u,v,w} α πF πG) (n : ℕ)
    (W : Set (stage.{u,v,w} πG (n+1))) (D : Set (Barycentric ⦋n+1⦌)) where
  source : RestrictedPieces.{u,v,w} F n D ≃ₜ (stageMap α hπ (n+1)) ⁻¹' W
  target : RestrictedPieces.{u,v,w} G n D ≃ₜ W
  source_chart : ∀ c x t, (source ⟨c,(x,t)⟩).val.val = chart.{u,v,w} F c.val (x,t.val)
  target_chart : ∀ c x t, (target ⟨c,(x,t)⟩).val.val = chart.{u,v,w} G c.val (x,t.val)
  commutes : ∀ c x t, stageMap α hπ (n+1) (source ⟨c,(x,t)⟩).val =
    (target ⟨c,(α.app c.val.left x,t)⟩).val

/-- Retraction and deformation of an open collar onto the actual old stage. -/
structure CollarRetraction (F : J ⥤ TopCat.{max u v w})
    (π : Projection.{u,v,w} F) (n : ℕ) (W : Set (stage.{u,v,w} π (n+1)))
    (radial : C(collarCoordinates n, Boundary ⦋n+1⦌)) where
  retract : C(W, stage.{u,v,w} π n)
  sectionMap : C(stage.{u,v,w} π n, W)
  section_val : ∀ z, (sectionMap z).val.val = z.val
  retract_section : ∀ z, retract (sectionMap z) = z
  retract_chart : ∀ (z : W) (c : (nerve J).nonDegenerate (n+1))
    (x : F.obj c.val.left) (t : collarCoordinates n),
    z.val.val = chart.{u,v,w} F c.val (x,t.val) →
    (retract z).val = chart.{u,v,w} F c.val (x,(radial t).val)
  deform : C(I × W, W)
  deform_zero : ∀ z, deform (0,z) = z
  deform_one : ∀ z, deform (1,z) = sectionMap (retract z)
  deform_old : ∀ s z, deform (s,sectionMap z) = sectionMap z

/-- The paired open covers and deformation retractions for the actual skeletal
attachments of a strict transformation of simplicial replacements. -/
def skeletalCollars : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G},
    ForgetsCoordinates.{u,v,w} πF → ForgetsCoordinates.{u,v,w} πG →
    ∀ (hπ : RespectsProjection.{u,v,w} α πF πG) (n : ℕ),
    let p := stageMap α hπ (n+1)
    ∃ (U V : Set (stage.{u,v,w} πG (n+1)))
      (radial : C(collarCoordinates n, Boundary ⦋n+1⦌))
      (_interior : PairedCharts.{u,v,w} α hπ n V (interiorCoordinates n))
      (_overlap : PairedCharts.{u,v,w} α hπ n (U ∩ V)
        (collarCoordinates n ∩ interiorCoordinates n))
      (rF : CollarRetraction.{u,v,w} F πF n (p ⁻¹' U) radial)
      (rG : CollarRetraction.{u,v,w} G πG n U radial),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      V = (oldStage.{u,v,w} πG n)ᶜ ∧
      U = oldStage.{u,v,w} πG n ∪ collarInterior.{u,v,w} πG n ∧
      (∀ t i, (radial t).val.weights i =
        (t.val.weights i - leastWeight t.val) / (1 - ((n : ℝ) + 2) * leastWeight t.val)) ∧
      (∀ (t : collarCoordinates n), ¬ Positive t.val → (radial t).val = t.val) ∧
      ∀ z : p ⁻¹' U, stageMap α hπ n (rF.retract z) = rG.retract ⟨p z.val,z.property⟩

end KTheoryFoundations.ReplacementCollarsSpec
