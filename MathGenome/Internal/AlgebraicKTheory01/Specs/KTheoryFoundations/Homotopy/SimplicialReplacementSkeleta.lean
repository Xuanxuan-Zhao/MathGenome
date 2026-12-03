import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.ReplacementSkeletaSpec

open HomotopyColimitSpec TopologyModelSpec

variable {J : Type v} [Category.{w} J]

abbrev Total (F : J ⥤ TopCat.{max u v w}) := homotopyColimit.{u,v,w}.obj F

abbrev NerveSpace (J : Type v) [Category.{w} J] := realization.obj (nerve J)

abbrev Barycentric (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

def Positive {n : SimplexCategory} (t : Barycentric n) : Prop :=
  ∀ i, 0 < t.weights i

abbrev Boundary (n : SimplexCategory) := {t : Barycentric n // ¬ Positive t}

def nerveChart {n : SimplexCategory} (c : (nerve J).obj (op n))
    (t : Barycentric n) : NerveSpace J :=
  simplexMap c (ULift.up t)

def chart (F : J ⥤ TopCat.{max u v w}) {n : SimplexCategory}
    (c : (nerve J).obj (op n)) : C(F.obj c.left × Barycentric n, Total.{u,v,w} F) :=
  (realizationInclusion (simplicialReplacement.{u,v,w} F) n).hom.comp
    ⟨fun z ↦ (⟨c, z.1⟩, ULift.up z.2),
      ((continuous_sigmaMk (σ := fun d : (nerve J).obj (op n) ↦ F.obj d.left)
        (i := c)).comp continuous_fst).prodMk
        (continuous_uliftUp.comp continuous_snd)⟩

abbrev Projection (F : J ⥤ TopCat.{max u v w}) := C(Total.{u,v,w} F, NerveSpace J)

def ForgetsCoordinates {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) : Prop :=
  ∀ (n : SimplexCategory) (c : (nerve J).obj (op n)) (x : F.obj c.left) (t : Barycentric n),
    π (chart.{u,v,w} F c (x,t)) = nerveChart c t

/-- A projection of the actual topological coend onto the nerve realization. -/
def projectionExists : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w}),
    ∃ π : Projection.{u,v,w} F, ForgetsCoordinates.{u,v,w} π

/-- Degree n includes the cells of dimension at most n. -/
def nerveSkeleton (J : Type v) [Category.{w} J] (n : ℕ) : Set (NerveSpace J) :=
  Set.range (realization.map ((nerve J).skeleton (n + 1)).ι)

/-- The inverse image with its induced topology. -/
def stage {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) (n : ℕ) :
    TopCat.{max u v w} :=
  TopCat.of {z : Total.{u,v,w} F // π z ∈ nerveSkeleton J n}

def stageInclusion {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) (n : ℕ) :
    stage.{u,v,w} π n ⟶ Total.{u,v,w} F :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def IncreasesDegree {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) : Prop :=
  ∀ n, (stageInclusion.{u,v,w} π n).hom '' Set.univ ⊆
    Set.range (stageInclusion.{u,v,w} π (n + 1))

def RespectsProjection {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    (πF : Projection.{u,v,w} F) (πG : Projection.{u,v,w} G) : Prop :=
  ∀ z, πG (homotopyColimit.{u,v,w}.map α z) = πF z

def stageMap {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G}
    (h : RespectsProjection.{u,v,w} α πF πG) (n : ℕ) :
    stage.{u,v,w} πF n ⟶ stage.{u,v,w} πG n :=
  TopCat.ofHom ⟨fun z ↦ ⟨homotopyColimit.{u,v,w}.map α z.val, h z.val ▸ z.property⟩,
    ((homotopyColimit.{u,v,w}.map α).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def projectionNaturality : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G},
    ForgetsCoordinates.{u,v,w} πF → ForgetsCoordinates.{u,v,w} πG →
    RespectsProjection.{u,v,w} α πF πG

abbrev Pieces (F : J ⥤ TopCat.{max u v w}) (n : ℕ) :=
  Σ c : (nerve J).nonDegenerate n, F.obj c.val.left × Barycentric ⦋n⦌

abbrev Boundaries (F : J ⥤ TopCat.{max u v w}) (n : ℕ) :=
  Σ c : (nerve J).nonDegenerate n, F.obj c.val.left × Boundary ⦋n⦌

def boundaryInclusion (F : J ⥤ TopCat.{max u v w}) (n : ℕ) :
    TopCat.of (Boundaries.{u,v,w} F n) ⟶ TopCat.of (Pieces.{u,v,w} F n) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1, (z.2.1, z.2.2.val)⟩, continuous_sigma fun _ ↦
    continuous_sigmaMk.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

def stageZero : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F}, ForgetsCoordinates.{u,v,w} π →
    ∃ e : (Σ j : J, F.obj j) ≃ₜ stage.{u,v,w} π 0,
      ∀ j x, (e ⟨j,x⟩).val = homotopyColimitInclusion.{u,v,w} F j x

/-- The square has top edge the coproduct of boundary inclusions and bottom
edge the actual inclusion of subspaces. The attaching map on each face
transports by the arrow from the old initial vertex to the retained one. -/
def skeletalPushout : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F}, ForgetsCoordinates.{u,v,w} π →
    ∀ n : ℕ,
    ∃ (attach : TopCat.of (Boundaries.{u,v,w} F (n + 1)) ⟶ stage.{u,v,w} π n)
      (addCells : TopCat.of (Pieces.{u,v,w} F (n + 1)) ⟶ stage.{u,v,w} π (n + 1))
      (ι : stage.{u,v,w} π n ⟶ stage.{u,v,w} π (n + 1)),
      (∀ z, (ι z).val = z.val) ∧
      (∀ c x t, (addCells ⟨c,(x,t)⟩).val = chart.{u,v,w} F c.val (x,t)) ∧
      (∀ (c : (nerve J).nonDegenerate (n + 1)) (x : F.obj c.val.left)
        {m : SimplexCategory} (a : m ⟶ ⦋n + 1⦌) (s : Barycentric m)
        (h : ¬ Positive (s.map a)),
        (attach ⟨c,(x,⟨s.map a,h⟩)⟩).val =
          chart.{u,v,w} F ((nerve J).map a.op c.val)
            (F.map (initialArrow a.op c.val) x, s)) ∧
      IsPushout (boundaryInclusion.{u,v,w} F (n + 1)) attach addCells ι

def piecesMap {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G) (n : ℕ) :
    TopCat.of (Pieces.{u,v,w} F n) ⟶ TopCat.of (Pieces.{u,v,w} G n) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1,(α.app z.1.val.left z.2.1,z.2.2)⟩,
    continuous_sigma fun c ↦ continuous_sigmaMk.comp
      (((α.app c.val.left).hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩

def boundariesMap {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G) (n : ℕ) :
    TopCat.of (Boundaries.{u,v,w} F n) ⟶ TopCat.of (Boundaries.{u,v,w} G n) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1,(α.app z.1.val.left z.2.1,z.2.2)⟩,
    continuous_sigma fun c ↦ continuous_sigmaMk.comp
      (((α.app c.val.left).hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The pushout maps with the given chart formulas commute with every strict
diagram transformation. The horizontal maps on the attached products
act on the stage coordinates. -/
def skeletalNaturality : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G}
    (h : RespectsProjection.{u,v,w} α πF πG) (n : ℕ)
    (attachF : TopCat.of (Boundaries.{u,v,w} F (n+1)) ⟶ stage.{u,v,w} πF n)
    (attachG : TopCat.of (Boundaries.{u,v,w} G (n+1)) ⟶ stage.{u,v,w} πG n)
    (addF : TopCat.of (Pieces.{u,v,w} F (n+1)) ⟶ stage.{u,v,w} πF (n+1))
    (addG : TopCat.of (Pieces.{u,v,w} G (n+1)) ⟶ stage.{u,v,w} πG (n+1))
    (inF : stage.{u,v,w} πF n ⟶ stage.{u,v,w} πF (n+1))
    (inG : stage.{u,v,w} πG n ⟶ stage.{u,v,w} πG (n+1)),
    (∀ z, (attachF z).val = chart.{u,v,w} F z.1.val (z.2.1,z.2.2.val)) →
    (∀ z, (attachG z).val = chart.{u,v,w} G z.1.val (z.2.1,z.2.2.val)) →
    (∀ z, (addF z).val = chart.{u,v,w} F z.1.val z.2) →
    (∀ z, (addG z).val = chart.{u,v,w} G z.1.val z.2) →
    (∀ z, (inF z).val = z.val) → (∀ z, (inG z).val = z.val) →
    boundaryInclusion.{u,v,w} F (n+1) ≫ piecesMap.{u,v,w} α (n+1) =
        boundariesMap.{u,v,w} α (n+1) ≫ boundaryInclusion.{u,v,w} G (n+1) ∧
    attachF ≫ stageMap α h n = boundariesMap.{u,v,w} α (n+1) ≫ attachG ∧
    addF ≫ stageMap α h (n+1) = piecesMap.{u,v,w} α (n+1) ≫ addG ∧
    inF ≫ stageMap α h (n+1) = stageMap α h n ≫ inG

abbrev StrictFiber {A B : TopCat} (f : A ⟶ B) (y : B) := {x : A // f x = y}

/-- A fixed interior label gives a copy of the corresponding stage space,
with precisely the subspace topology, over the nerve point. -/
def interiorChartFiber : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F}, ForgetsCoordinates.{u,v,w} π →
    ∀ (n : ℕ) (c : (nerve J).nonDegenerate n) (t : Barycentric ⦋n⦌),
      Positive t →
      ∃ e : F.obj c.val.left ≃ₜ {z : Total.{u,v,w} F // π z = nerveChart c.val t},
        ∀ x, (e x).val = chart.{u,v,w} F c.val (x,t)

def strictFiberCharts : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G},
    ForgetsCoordinates.{u,v,w} πF → ForgetsCoordinates.{u,v,w} πG →
    ∀ (h : RespectsProjection.{u,v,w} α πF πG) (k n : ℕ)
      (c : (nerve J).nonDegenerate n) (t : Barycentric ⦋n⦌), Positive t →
    ∀ (y : G.obj c.val.left) (z : stage.{u,v,w} πG k),
      z.val = chart.{u,v,w} G c.val (y,t) →
      ∃ e : StrictFiber (α.app c.val.left) y ≃ₜ StrictFiber (stageMap α h k) z,
        ∀ x, (e x).val.val = chart.{u,v,w} F c.val (x.val,t)

/-- The degree-zero comparison uses exactly the original coend stage inclusion. -/
def strictFiberZero : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    (j : J) (y : G.obj j),
    ∃ e : StrictFiber (α.app j) y ≃ₜ
        StrictFiber (homotopyColimit.{u,v,w}.map α) (homotopyColimitInclusion.{u,v,w} G j y),
      ∀ x, (e x).val = homotopyColimitInclusion.{u,v,w} F j x.val

/-- Restrict to the positive support face, then collapse its degeneracies.
This specifies the transported coordinate for both diagrams and hence on
strict fibers. The first arrow is unchanged by collapsing degeneracies. -/
def normalizedChartTransport : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w})
    {m n : SimplexCategory} (a : m ⟶ n) [Mono a]
    {k : ℕ} (b : m ⟶ ⦋k⦌) [Epi b]
    (c : (nerve J).obj (op n)) (d : (nerve J).nonDegenerate k)
    (s : Barycentric m), Positive s →
    ∀ _h : (nerve J).map a.op c = (nerve J).map b.op d.val,
    ∃ e : ((nerve J).map a.op c).left = d.val.left,
      (∀ x : F.obj c.left,
        chart.{u,v,w} F c (x,s.map a) =
          chart.{u,v,w} F d.val (cast (congrArg (fun j ↦ (F.obj j : Type _)) e)
            (F.map (initialArrow a.op c) x), s.map b)) ∧ Positive (s.map b)

def boundaryProductMap {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    (j : J) (n : SimplexCategory) :
    TopCat.of (F.obj j × Boundary n) ⟶ TopCat.of (G.obj j × Boundary n) :=
  TopCat.ofHom ((α.app j).hom.prodMap (ContinuousMap.id (Boundary n)))

/-- Strict fibers in a boundary product carry the attaching map into the
lower-stage strict fiber. In a normalized chart this is the stage map
along the first retained arrow, with only a change of type for collapsed
degeneracies. -/
def boundaryStrictFiberTransport : Prop :=
  ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G},
    ForgetsCoordinates.{u,v,w} πF → ForgetsCoordinates.{u,v,w} πG →
    ∀ (hπ : RespectsProjection.{u,v,w} α πF πG)
      (n : ℕ) (c : (nerve J).nonDegenerate (n+1)) {m : SimplexCategory}
      (a : m ⟶ ⦋n+1⦌) [Mono a] (s : Barycentric m), Positive s →
    ∀ (hb : ¬ Positive (s.map a))
      {k : ℕ} (b : m ⟶ ⦋k⦌) [Epi b]
      (d : (nerve J).nonDegenerate k),
      (nerve J).map a.op c.val = (nerve J).map b.op d.val →
    ∀ y : G.obj c.val.left,
    let f := boundaryProductMap.{u,v,w} α c.val.left ⦋n+1⦌
    let p := (y, (⟨s.map a,hb⟩ : Boundary ⦋n+1⦌))
    ∃ (e : ((nerve J).map a.op c.val).left = d.val.left)
      (z : stage.{u,v,w} πG n),
      z.val = chart.{u,v,w} G c.val (y,s.map a) ∧
      let y' := cast (congrArg (fun j ↦ (G.obj j : Type _)) e)
        (G.map (initialArrow a.op c.val) y)
      ∃ (homeo : StrictFiber (α.app d.val.left) y' ≃ₜ StrictFiber (stageMap α hπ n) z)
        (transport : C(StrictFiber f p, StrictFiber (α.app d.val.left) y')),
        (∀ x, (homeo x).val.val = chart.{u,v,w} F d.val (x.val,s.map b)) ∧
        (∀ x, (transport x).val = cast (congrArg (fun j ↦ (F.obj j : Type _)) e)
          (F.map (initialArrow a.op c.val) x.val.1)) ∧
        (∀ x, (homeo (transport x)).val.val =
          chart.{u,v,w} F c.val (x.val.1,x.val.2.val))

def compactSupport : Prop :=
  ∀ {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max u v w})
    (π : Projection.{u,v,w} F) (K : Set (Total.{u,v,w} F)), IsCompact K →
    ∃ n, K ⊆ Set.range (stageInclusion.{u,v,w} π n)

end KTheoryFoundations.ReplacementSkeletaSpec
