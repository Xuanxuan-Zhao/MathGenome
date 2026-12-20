import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TwistingSmoothCoherence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace Geo0702.Spin.TwistingSmoothCoherence

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.TwistingSmoothCoherence Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind manifoldContDiff_id differential_product)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open Set Function Topology
open private smooth_to_open smooth_pair smooth_comp smooth_of_restrictions
  lieGroup_topological from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u

section Coordinates

variable {G Y Q : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [TopologicalSpace Q] {B : PrincipalBundle G Y Q}
  (c : PrincipalChart B.proj B.action)

private def chartPoint (x : c.baseSet) (g : G) : Q := (c.trivialization.symm (x, g)).val

private theorem chartPoint_proj (x : c.baseSet) (g : G) : B.proj (chartPoint c x g) = x.val := by
  simpa only [chartPoint, Homeomorph.apply_symm_apply] using
    (c.over_base (c.trivialization.symm (x, g))).symm

private def chartCoord (q : Q) (hq : B.proj q ∈ c.baseSet) : G :=
  (c.trivialization ⟨q, hq⟩).2

private theorem chartCoord_congr {q q' : Q} (e : q = q')
    (hq : B.proj q ∈ c.baseSet) (hq' : B.proj q' ∈ c.baseSet) :
    chartCoord c q hq = chartCoord c q' hq' := by
  subst q'
  rfl

private theorem chartCoord_point (x : c.baseSet) (g : G) :
    chartCoord c (chartPoint c x g) (by rw [chartPoint_proj]; exact x.property) = g := by
  change (c.trivialization (c.trivialization.symm (x, g))).2 = g
  rw [Homeomorph.apply_symm_apply]

private theorem chartPoint_coord (q : Q) (hq : B.proj q ∈ c.baseSet) :
    chartPoint c ⟨B.proj q, hq⟩ (chartCoord c q hq) = q := by
  have eq : (⟨B.proj q, hq⟩, chartCoord c q hq) = c.trivialization ⟨q, hq⟩ :=
    Prod.ext (Subtype.ext (c.over_base ⟨q, hq⟩).symm) rfl
  simp only [chartPoint, eq, Homeomorph.symm_apply_apply]

private theorem chartCoord_act (q : Q) (hq : B.proj q ∈ c.baseSet) (g : G) :
    chartCoord c (B.action.act q g) (by rwa [B.proj_act]) = chartCoord c q hq * g :=
  c.equivariant ⟨q, hq⟩ g _

private theorem chartPoint_act (x : c.baseSet) (g h : G) :
    B.action.act (chartPoint c x g) h = chartPoint c x (g * h) := by
  have hin : B.proj (chartPoint c x g) ∈ c.baseSet := by rw [chartPoint_proj]; exact x.property
  have eq := chartPoint_coord c (B.action.act (chartPoint c x g) h) (by rwa [B.proj_act])
  rw [chartCoord_act c _ hin, chartCoord_point] at eq
  have xb : (⟨B.proj (B.action.act (chartPoint c x g) h), by rwa [B.proj_act]⟩ : c.baseSet) = x :=
    Subtype.ext ((B.proj_act _ _).trans (chartPoint_proj c x g))
  rw [xb] at eq
  exact eq.symm

end Coordinates

private theorem action_free {J M X : Type u} [Group J] [TopologicalSpace J]
    [TopologicalSpace M] [TopologicalSpace X] (B : PrincipalBundle J M X) (x : X) :
    Injective (B.action.act x) := by
  intro g h eq
  obtain ⟨c, _, hx⟩ := B.covers (B.proj x)
  have hg := chartCoord_act c x hx g
  have hh := chartCoord_act c x hx h
  exact mul_left_cancel (hg.symm.trans ((chartCoord_congr c eq _ _).trans hh))


private theorem relativeChartCoord_act {J M X : Type u} [Group J] [TopologicalSpace J]
    [TopologicalSpace M] [TopologicalSpace X] {B : PrincipalBundle J M X}
    (c : PrincipalChart B.proj B.action) {p q : X} (hp : B.proj p = B.proj q)
    (hq : B.proj q ∈ c.baseSet) :
    B.action.act p ((chartCoord c p (hp ▸ hq))⁻¹ * chartCoord c q hq) = q := by
  let a : c.baseSet := ⟨B.proj p, hp ▸ hq⟩
  let b : c.baseSet := ⟨B.proj q, hq⟩
  have hab : a = b := Subtype.ext hp
  calc
    _ = B.action.act (chartPoint c a (chartCoord c p (hp ▸ hq)))
        ((chartCoord c p (hp ▸ hq))⁻¹ * chartCoord c q hq) :=
      congrArg (fun z => B.action.act z _) (chartPoint_coord c p _).symm
    _ = chartPoint c b (chartCoord c q hq) := by
      rw [chartPoint_act, mul_inv_cancel_left]
      exact congrArg (fun z => chartPoint c z _) hab
    _ = q := chartPoint_coord c q hq


section Division

variable {J M X W : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace W]
  (B : PrincipalBundle J M X)

private theorem exists_division (z : FibrePairs B.proj B.proj) :
    ∃ g, B.action.act z.val.1 g = z.val.2 := by
  obtain ⟨c, _, hc⟩ := B.covers (B.proj z.val.2)
  exact ⟨_, relativeChartCoord_act c z.property hc⟩

private def divide (z : FibrePairs B.proj B.proj) : J := (exists_division B z).choose

private theorem act_divide (z : FibrePairs B.proj B.proj) :
    B.action.act z.val.1 (divide B z) = z.val.2 := (exists_division B z).choose_spec

private theorem continuous_divide : Continuous (divide B) := by
  let := B.group_topology
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨c, _, hc⟩ := B.covers (B.proj z.val.2)
  let U : Set (FibrePairs B.proj B.proj) := (fun w => B.proj w.val.2) ⁻¹' c.baseSet
  have hU : IsOpen U := c.isOpen_baseSet.preimage
    (B.continuous_proj.comp (continuous_snd.comp continuous_subtype_val))
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hc)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h₁ : Continuous (fun w : U => chartCoord c w.val.val.1
      (w.val.property ▸ w.property)) :=
    continuous_snd.comp (c.trivialization.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have h₂ : Continuous (fun w : U => chartCoord c w.val.val.2 w.property) :=
    continuous_snd.comp (c.trivialization.continuous.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  convert h₁.inv.mul h₂ using 1
  funext w
  exact action_free B w.val.val.1
    ((act_divide B w.val).trans (relativeChartCoord_act c w.val.property w.property).symm)

private theorem continuous_chartPoint (c : PrincipalChart B.proj B.action) :
    Continuous (fun z : c.baseSet × J => chartPoint c z.1 z.2) :=
  continuous_subtype_val.comp c.trivialization.symm.continuous


end Division

section SmoothCoordinates

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id differential_product)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open private smooth_to_open smooth_pair smooth_comp smooth_of_restrictions
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {J M X W : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace W]
  {n d m : ℕ} {a b : ModelKind}
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean J}
  {H : LieGroupStructure L} {T : SmoothManifold m b W}
  (B : SmoothPrincipalBundle S L H X)
  (c : PrincipalChart B.proj B.action) (hc : c ∈ B.charts)

include hc in
private theorem smooth_chartPoint (x : W → c.baseSet) (g : W → J)
    (hx : IsSmoothMap T (openManifold S c.baseSet c.isOpen_baseSet) x)
    (hg : IsSmoothMap T L g) :
    IsSmoothMap T B.totalManifold (fun w => chartPoint c (x w) (g w)) := by
  obtain ⟨Z, _, hz⟩ := B.smooth_charts c hc
  have hi : IsSmoothMap (openManifold B.totalManifold (B.proj ⁻¹' c.baseSet)
      (c.isOpen_baseSet.preimage B.continuous_proj)) B.totalManifold Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  exact smooth_comp (f := fun w => (x w, g w)) (g := fun z => (c.trivialization.symm z).val)
    (smooth_pair Z x g hx hg)
    (smooth_comp (f := fun z => c.trivialization.symm z) (g := Subtype.val) hz hi)

include hc in
private theorem smooth_chartCoord (f : W → X) (hf : IsSmoothMap T B.totalManifold f)
    (hm : ∀ w, B.proj (f w) ∈ c.baseSet) :
    IsSmoothMap T L (fun w => chartCoord c (f w) (hm w)) := by
  obtain ⟨Z, hz, _⟩ := B.smooth_charts c hc
  have hR := differential_product (openManifold S c.baseSet c.isOpen_baseSet) L
    Z.coordinates Z.manifold Z.atlas_eq
  have hopen := smooth_to_open (c.isOpen_baseSet.preimage B.continuous_proj) f hf hm
  exact smooth_comp (f := fun w => (⟨f w, hm w⟩ : B.proj ⁻¹' c.baseSet))
    (g := fun z => (c.trivialization z).2) hopen
    (smooth_comp (f := fun z => c.trivialization z) (g := Prod.snd) hz hR.2.1)

include H in
private theorem smooth_mul (f g : W → J) (hf : IsSmoothMap T L f) (hg : IsSmoothMap T L g) :
    IsSmoothMap T L (fun w => f w * g w) :=
  smooth_comp (smooth_pair
    (⟨H.productCoordinates, H.productManifold, H.productAtlas⟩ :
      PrincipalProduct (c := .euclidean) L L) f g hf hg) H.multiplication_smooth

private theorem smooth_act (f : W → X) (g : W → J)
    (hf : IsSmoothMap T B.totalManifold f) (hg : IsSmoothMap T L g) :
    IsSmoothMap T B.totalManifold (fun w => B.action.act (f w) (g w)) :=
  smooth_comp (smooth_pair B.actionProduct f g hf hg) B.smooth_action

private theorem smooth_divide_along (f g : W → X)
    (hf : IsSmoothMap T B.totalManifold f) (hg : IsSmoothMap T B.totalManifold g)
    (he : ∀ w, B.proj (f w) = B.proj (g w)) :
    IsSmoothMap T L (fun w => divide B.toPrincipalBundle ⟨(f w, g w), he w⟩) := by
  let V (i : B.charts) := (B.proj ∘ g) ⁻¹' i.val.baseSet
  have hV (i : B.charts) : IsOpen (V i) :=
    i.val.isOpen_baseSet.preimage (continuous_iff_continuousAt.mpr fun p =>
      (smooth_comp hg B.smooth_proj p).1)
  have hcover (w : W) : ∃ i, w ∈ V i := by
    obtain ⟨c, hc, hw⟩ := B.covers (B.proj (g w))
    exact ⟨⟨c, hc⟩, hw⟩
  apply smooth_of_restrictions V hV hcover
  intro i
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold T (V i) (hV i)).choose_spec.2.2
  let x (w : V i) := chartCoord i.val (f w.val) (by rw [he]; exact w.property)
  let y (w : V i) := chartCoord i.val (g w.val) w.property
  have hx : IsSmoothMap (openManifold T (V i) (hV i)) L x :=
    smooth_chartCoord B i.val i.property _ (smooth_comp hi hf) _
  have hy : IsSmoothMap (openManifold T (V i) (hV i)) L y :=
    smooth_chartCoord B i.val i.property _ (smooth_comp hi hg) _
  have hs := smooth_mul (H := H) (fun w => (x w)⁻¹) y (smooth_comp hx H.inversion_smooth) hy
  have eq : (fun w : V i => divide B.toPrincipalBundle ⟨(f w.val, g w.val), he w.val⟩) =
      (fun w => (x w)⁻¹ * y w) := by
    funext w
    exact action_free B.toPrincipalBundle (f w.val)
      ((act_divide B.toPrincipalBundle ⟨(f w.val, g w.val), he w.val⟩).trans
        (relativeChartCoord_act i.val (he w.val) w.property).symm)
  rw [eq]
  exact hs

end SmoothCoordinates

section SmoothLocalSections

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open private smooth_to_open smooth_comp smooth_of_restrictions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G H Y Q R E : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}

private theorem smooth_equivariant_of_sections
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LH HH R)
    (κ : G →* H) (hκ : IsSmoothMap LG LH κ) (f : Q → R)
    (he : ∀ q g, f (B.action.act q g) = D.action.act (f q) (κ g))
    (hsec : ∀ y, ∃ (U : Set Y) (hU : IsOpen U) (s : U → Q), y ∈ U ∧
      (∀ z, B.proj (s z) = z.val) ∧
      IsSmoothMap (openManifold S U hU) B.totalManifold s ∧
      IsSmoothMap (openManifold S U hU) D.totalManifold (f ∘ s)) :
    IsSmoothMap B.totalManifold D.totalManifold f := by
  let U (y : Y) := (hsec y).choose
  let hU (y : Y) := (hsec y).choose_spec.choose
  let s (y : Y) := (hsec y).choose_spec.choose_spec.choose
  have hs (y : Y) := (hsec y).choose_spec.choose_spec.choose_spec
  let V (y : Y) := B.proj ⁻¹' U y
  let hV (y : Y) := (hU y).preimage B.continuous_proj
  apply smooth_of_restrictions V hV (fun q => ⟨B.proj q, (hs (B.proj q)).1⟩)
  intro y
  let x (z : V y) : U y := ⟨B.proj z.val, z.property⟩
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold B.totalManifold (V y) (hV y)).choose_spec.2.2
  have hx := smooth_to_open (hU y) (fun z : V y => B.proj z.val)
    (smooth_comp hi B.smooth_proj) (fun z => z.property)
  let div (z : V y) : G := divide B.toPrincipalBundle ⟨(s y (x z), z.val), (hs y).2.1 (x z)⟩
  have hd := smooth_divide_along B (fun z : V y => s y (x z)) Subtype.val
    (smooth_comp hx (hs y).2.2.1) hi (fun z => (hs y).2.1 (x z))
  have hs' := smooth_comp hx (hs y).2.2.2
  have hfun := smooth_act D (fun z : V y => f (s y (x z))) (fun z => κ (div z)) hs'
    (smooth_comp hd hκ)
  have eq : (fun z : V y => f z.val) =
      (fun z => D.action.act (f (s y (x z))) (κ (div z))) := by
    funext z
    rw [← he]
    exact congrArg f (act_divide B.toPrincipalBundle ⟨(s y (x z), z.val), (hs y).2.1 (x z)⟩).symm
  rw [eq]
  exact hfun


end SmoothLocalSections

section SectionCharts

open Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open private inducedCocycle induced_transition transportBundle from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {J M X I : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace M]
  [TopologicalSpace X] {n d : ℕ} {a : ModelKind}
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean J} {H : LieGroupStructure L}

private def sectionChart (B : PrincipalBundle J M X) (U : Set M) (hU : IsOpen U)
    (s : U → X) (hs : ∀ x, B.proj (s x) = x.val) (hcs : Continuous s) :
    PrincipalChart B.proj B.action where
  baseSet := U
  isOpen_baseSet := hU
  trivialization := {
    toFun := fun z => (⟨B.proj z.val, z.property⟩,
      divide B ⟨(s ⟨B.proj z.val, z.property⟩, z.val), hs _⟩)
    invFun := fun w => ⟨B.action.act (s w.1) w.2, by
      change B.proj (B.action.act (s w.1) w.2) ∈ U
      rw [B.proj_act, hs]
      exact w.1.property⟩
    left_inv := fun z => Subtype.ext (act_divide B ⟨(s ⟨B.proj z.val, z.property⟩, z.val), hs _⟩)
    right_inv := by
      intro w
      have hh : B.proj (B.action.act (s w.1) w.2) = w.1.val :=
        (B.proj_act _ _).trans (hs _)
      have hmem : B.proj (B.action.act (s w.1) w.2) ∈ U := hh ▸ w.1.property
      have h : (⟨B.proj (B.action.act (s w.1) w.2), hmem⟩ : U) = w.1 := Subtype.ext hh
      refine Prod.ext h ?_
      let z : FibrePairs B.proj B.proj :=
        ⟨(s ⟨B.proj (B.action.act (s w.1) w.2), hmem⟩,
          B.action.act (s w.1) w.2), hs _⟩
      change divide B z = w.2
      exact action_free B (s w.1)
        (by
          have eq := act_divide B z
          change B.action.act (s ⟨B.proj (B.action.act (s w.1) w.2), _⟩) (divide B z) = _ at eq
          exact (congrArg (fun x => B.action.act (s x) (divide B z)) h).symm.trans eq)
    continuous_toFun := by
      let x (z : B.proj ⁻¹' U) : U := ⟨B.proj z.val, z.property⟩
      have hx : Continuous x := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
      exact hx.prodMk ((continuous_divide B).comp
        (((hcs.comp hx).prodMk continuous_subtype_val).subtype_mk (fun z => hs (x z))))
    continuous_invFun := (B.continuous_action.comp ((hcs.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk (fun w => by
        change B.proj (B.action.act (s w.1) w.2) ∈ U
        rw [B.proj_act, hs]
        exact w.1.property) }
  over_base _ := rfl
  equivariant := by
    intro z g hz
    let x : U := ⟨B.proj z.val, z.property⟩
    let x' : U := ⟨B.proj (B.action.act z.val g), hz⟩
    let w : FibrePairs B.proj B.proj := ⟨(s x, z.val), hs _⟩
    let w' : FibrePairs B.proj B.proj := ⟨(s x', B.action.act z.val g), hs _⟩
    have hx : x' = x := Subtype.ext (B.proj_act _ _)
    change divide B w' = divide B w * g
    apply action_free B (s x')
    calc
      _ = B.action.act z.val g := act_divide B w'
      _ = B.action.act (B.action.act (s x) (divide B w)) g :=
        congrArg (fun p => B.action.act p g) (act_divide B w).symm
      _ = _ := by rw [B.action.act_mul, hx]

private theorem chartPoint_sectionChart (B : PrincipalBundle J M X) {U : Set M} (hU : IsOpen U)
    (s : U → X) (hs : ∀ x, B.proj (s x) = x.val) (hcs : Continuous s) (x : U) :
    chartPoint (sectionChart B U hU s hs hcs) x 1 = s x :=
  B.action.act_one _

private theorem smoothBundleFromSections (B : PrincipalBundle J M X) (V : Cover I M)
    (s : (i : I) → V.U i → X) (hs : ∀ i x, B.proj (s i x) = x.val)
    (hcs : ∀ i, Continuous (s i))
    (ht : ∀ i j, IsSmoothMap (openManifold S (V.U i ∩ V.U j)
      ((V.isOpen_U i).inter (V.isOpen_U j))) L (fun x =>
        divide B ⟨(s i ⟨x.val, x.property.1⟩, s j ⟨x.val, x.property.2⟩),
          (hs i ⟨x.val, x.property.1⟩).trans (hs j ⟨x.val, x.property.2⟩).symm⟩)) :
    ∃ D : SmoothPrincipalBundle S L H X,
      (∀ x, D.proj x = B.proj x) ∧ (∀ x g, D.action.act x g = B.action.act x g) ∧
      ∀ i, IsSmoothMap (openManifold S (V.U i) (V.isOpen_U i)) D.totalManifold (s i) := by
  let chart i := sectionChart B (V.U i) (V.isOpen_U i) (s i) (hs i) (hcs i)
  let hchart (i : I) : (chart i).baseSet = V.U i := rfl
  let B' := withCharts B V chart hchart
  let A := prescribedCharts B V chart hchart
  let C := inducedCocycle A
  have hC : A.Realizes C := fun i j x hi hj v => induced_transition A i j x hi hj v
  have hCS : C.IsSmooth S L := by
    intro i j
    convert ht i j using 1
    funext x
    unfold C inducedCocycle
    change divide B ⟨(s i ⟨B.proj (B.action.act (s j ⟨x.val, x.property.2⟩) 1), _⟩,
      B.action.act (s j ⟨x.val, x.property.2⟩) 1), _⟩ = _
    have hpoint := B.action.act_one (s j ⟨x.val, x.property.2⟩)
    have hx : (⟨B.proj (B.action.act (s j ⟨x.val, x.property.2⟩) 1), by
        rw [B.proj_act, hs]; exact x.property.1⟩ : V.U i) =
        ⟨x.val, x.property.1⟩ := Subtype.ext ((B.proj_act _ _).trans (hs j _))
    exact congrArg (divide B) (Subtype.ext (Prod.ext (congrArg (s i) hx) hpoint))
  obtain ⟨W, tW, E, F, hE⟩ := Geo0702.PrincipalGluing.smoothGluing H C hCS
  have hF : ∃ f : PrincipalIso E.toPrincipalBundle B', ∀ i x v, f.toHomeomorph (F.point i x v) =
      A.point i x ((fun _ _ => 1) i x * v) := by
    apply (Geo0702.PrincipalGluing.changeOfSections F A C C hE hC (fun _ _ => 1)).1
    exact ⟨fun _ => continuous_const, fun _ _ _ _ _ => by rw [one_mul, mul_one]⟩
  obtain ⟨f, hf⟩ := hF
  have hf' (i : I) (x : V.U i) (v : J) : f.toHomeomorph (F.point i x v) = A.point i x v := by
    simpa using hf i x v
  let D := transportBundle E F A rfl f hf'
  refine ⟨D, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro i
  have hm : A.chart i ∈ D.charts := A.mem_charts i
  have hp := smooth_chartPoint D (A.chart i) hm id (fun _ => (1 : J))
    (manifoldContDiff_id _ _ (openManifold S (V.U i) (V.isOpen_U i)).smoothStructure.property.1)
    (constant_smooth _ 1)
  have eq : (fun x : V.U i => chartPoint (A.chart i) x 1) = s i :=
    funext (chartPoint_sectionChart B (V.isOpen_U i) (s i) (hs i) (hcs i))
  rw [← eq]
  exact hp


end SectionCharts

section SmoothContractConstruction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Spin.Twisting (Central)

variable {G K Y Q E : Type u} [Group G] [CommGroup K] [TopologicalSpace G] [TopologicalSpace K]
  [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  {n d k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LK : SmoothManifold k .euclidean K}
  {GG : LieGroupStructure LG} {KK : LieGroupStructure LK}
  (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) (ι : K →* G)
  (A : PrincipalBundle G Y (ContractTotal ι B D)) (hA : IsContract ι B D A)

private theorem contract_divide (x y : FibrePairs B.proj D.proj)
    (hp : B.proj x.val.1 = B.proj y.val.1) :
    divide A ⟨(contractMk ι B D x, contractMk ι B D y),
      (hA.1 x).trans (hp.trans (hA.1 y).symm)⟩ =
      divide B ⟨(x.val.1, y.val.1), hp⟩ *
        ι (divide D ⟨(x.val.2, y.val.2), x.property.symm.trans (hp.trans y.property)⟩) := by
  let p : FibrePairs B.proj B.proj := ⟨(x.val.1, y.val.1), hp⟩
  let q : FibrePairs D.proj D.proj := ⟨(x.val.2, y.val.2), x.property.symm.trans (hp.trans y.property)⟩
  let r : FibrePairs A.proj A.proj := ⟨(contractMk ι B D x, contractMk ι B D y),
    (hA.1 x).trans (hp.trans (hA.1 y).symm)⟩
  change divide A r = divide B p * ι (divide D q)
  apply action_free A (contractMk ι B D x)
  rw [show A.action.act (contractMk ι B D x) (divide A r) = contractMk ι B D y from act_divide A r, hA.2]
  symm
  apply Quotient.sound
  refine ⟨(divide D q)⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change B.action.act (B.action.act x.val.1 (divide B p * ι (divide D q)))
      (ι (divide D q)⁻¹) = y.val.1
    rw [B.action.act_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    exact act_divide B p
  · change D.action.act x.val.2 ((divide D q)⁻¹)⁻¹ = y.val.2
    rw [inv_inv]
    exact act_divide D q


end SmoothContractConstruction

section ContractClassLaws

open Specs.Geo0702.Core.PrincipalGluing
open private inducedCocycle induced_transition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G K Y Q E F I : Type u} [Group G] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q]
  [TopologicalSpace E] [TopologicalSpace F]

private structure LocalFrames {J X : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    (B : PrincipalBundle J Y X) (V : Cover I Y) where
  section_at : (i : I) → V.U i → X
  over_base : ∀ i x, B.proj (section_at i x) = x.val
  continuous_section : ∀ i, Continuous (section_at i)

private def LocalFrames.transition {J X : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    {B : PrincipalBundle J Y X} {V : Cover I Y} (s : LocalFrames B V)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) : J :=
  divide B ⟨(s.section_at i ⟨x.val, x.property.1⟩, s.section_at j ⟨x.val, x.property.2⟩),
    (s.over_base i ⟨x.val, x.property.1⟩).trans (s.over_base j ⟨x.val, x.property.2⟩).symm⟩

private def LocalFrames.contract (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) (ι : K →* G)
    (A : PrincipalBundle G Y (ContractTotal ι B D)) (hA : IsContract ι B D A)
    {V : Cover I Y} (s : LocalFrames B V) (t : LocalFrames D V) : LocalFrames A V where
  section_at i x := contractMk ι B D
    ⟨(s.section_at i x, t.section_at i x), (s.over_base i x).trans (t.over_base i x).symm⟩
  over_base i x := (hA.1 _).trans (s.over_base i x)
  continuous_section i := continuous_quotient_mk'.comp
    (((s.continuous_section i).prodMk (t.continuous_section i)).subtype_mk _)

private theorem LocalFrames.contract_transition
    (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) (ι : K →* G)
    (A : PrincipalBundle G Y (ContractTotal ι B D)) (hA : IsContract ι B D A)
    {V : Cover I Y} (s : LocalFrames B V) (t : LocalFrames D V)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (LocalFrames.contract B D ι A hA s t).transition i j x =
      s.transition i j x * ι (t.transition i j x) :=
  contract_divide B D ι A hA _ _
    ((s.over_base i ⟨x.val, x.property.1⟩).trans (s.over_base j ⟨x.val, x.property.2⟩).symm)

private theorem LocalFrames.existsIso {W : Type u} [TopologicalSpace W]
    {B : PrincipalBundle G Y Q} {D : PrincipalBundle G Y W} {V : Cover I Y}
    (s : LocalFrames B V) (t : LocalFrames D V)
    (eq : ∀ i j x, s.transition i j x = t.transition i j x) :
    ∃ φ : PrincipalIso B D, ∀ i x, φ.toHomeomorph (s.section_at i x) = t.section_at i x := by
  let chart₁ i := sectionChart B (V.U i) (V.isOpen_U i) (s.section_at i) (s.over_base i) (s.continuous_section i)
  let chart₂ i := sectionChart D (V.U i) (V.isOpen_U i) (t.section_at i) (t.over_base i) (t.continuous_section i)
  let A := prescribedCharts B V chart₁ (fun _ => rfl)
  let F := prescribedCharts D V chart₂ (fun _ => rfl)
  let C := inducedCocycle A
  let E := inducedCocycle F
  have hC : A.Realizes C := fun i j x hi hj v => induced_transition A i j x hi hj v
  have hE : F.Realizes E := fun i j x hi hj v => induced_transition F i j x hi hj v
  have section_transition {X : Type u} [TopologicalSpace X] {B : PrincipalBundle G Y X}
      (s : LocalFrames B V) (i j : I) (x : ↥(V.U i ∩ V.U j)) :
      (inducedCocycle (prescribedCharts B V
        (fun i => sectionChart B (V.U i) (V.isOpen_U i) (s.section_at i) (s.over_base i) (s.continuous_section i))
        (fun _ => rfl))).g i j x = s.transition i j x := by
    change divide B ⟨(s.section_at i ⟨B.proj (B.action.act (s.section_at j ⟨x.val, x.property.2⟩) 1), _⟩,
      B.action.act (s.section_at j ⟨x.val, x.property.2⟩) 1), _⟩ = _
    have hpoint := B.action.act_one (s.section_at j ⟨x.val, x.property.2⟩)
    have hx : (⟨B.proj (B.action.act (s.section_at j ⟨x.val, x.property.2⟩) 1), by
        rw [B.proj_act, s.over_base]; exact x.property.1⟩ : V.U i) =
        ⟨x.val, x.property.1⟩ := Subtype.ext ((B.proj_act _ _).trans (s.over_base j _))
    exact congrArg (divide B) (Subtype.ext (Prod.ext (congrArg (s.section_at i) hx) hpoint))
  have hcompat : Compatible C E (fun _ _ => 1) := by
    intro i j x hi hj
    rw [one_mul, mul_one]
    exact (section_transition s i j ⟨x, hi, hj⟩).trans
      ((eq i j ⟨x, hi, hj⟩).trans (section_transition t i j ⟨x, hi, hj⟩).symm)
  obtain ⟨φ, hφ⟩ := (Geo0702.PrincipalGluing.changeOfSections A F C E hC hE
    (fun _ _ => 1)).1 ⟨fun _ => continuous_const, hcompat⟩
  refine ⟨⟨φ.toHomeomorph, φ.over_base, φ.equivariant⟩, ?_⟩
  intro i x
  have es : A.point i x 1 = s.section_at i x := B.action.act_one _
  have et : F.point i x 1 = t.section_at i x := D.action.act_one _
  have h := hφ i x 1
  rwa [one_mul, es, et] at h


private def LocalFrames.ofCharts {J X : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    (B : PrincipalBundle J Y X) {V : Cover I Y} (chart : I → PrincipalChart B.proj B.action)
    (h : ∀ i, V.U i ⊆ (chart i).baseSet) : LocalFrames B V where
  section_at i x := chartPoint (chart i) ⟨x.val, h i x.property⟩ 1
  over_base i x := chartPoint_proj _ _ _
  continuous_section i := (continuous_chartPoint B (chart i)).comp
    ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)


private def LocalFrames.map {J X W : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    [TopologicalSpace W] {B : PrincipalBundle J Y X} {D : PrincipalBundle J Y W}
    {V : Cover I Y} (s : LocalFrames B V) (φ : PrincipalIso B D) : LocalFrames D V where
  section_at i := φ.toHomeomorph ∘ s.section_at i
  over_base i x := (φ.over_base _).trans (s.over_base i x)
  continuous_section i := φ.toHomeomorph.continuous.comp (s.continuous_section i)

private theorem LocalFrames.map_transition {J X W : Type u} [Group J] [TopologicalSpace J]
    [TopologicalSpace X] [TopologicalSpace W] {B : PrincipalBundle J Y X} {D : PrincipalBundle J Y W}
    {V : Cover I Y} (s : LocalFrames B V) (φ : PrincipalIso B D) (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (s.map φ).transition i j x = s.transition i j x := by
  let u := s.section_at i ⟨x.val, x.property.1⟩
  let v := s.section_at j ⟨x.val, x.property.2⟩
  let p : FibrePairs B.proj B.proj :=
    ⟨(u, v), (s.over_base i ⟨x.val, x.property.1⟩).trans (s.over_base j ⟨x.val, x.property.2⟩).symm⟩
  let q : FibrePairs D.proj D.proj :=
    ⟨(φ.toHomeomorph u, φ.toHomeomorph v), (φ.over_base u).trans (p.property.trans (φ.over_base v).symm)⟩
  change divide D q = divide B p
  apply action_free D (φ.toHomeomorph u)
  exact (act_divide D q).trans ((φ.equivariant u (divide B p)).symm.trans
    (congrArg φ.toHomeomorph (act_divide B p))).symm


private def trivialKernelAction : RightAction K (Y × K) where
  act p k := (p.1, p.2 * k)
  act_one p := Prod.ext rfl (mul_one _)
  act_mul p k l := Prod.ext rfl (mul_assoc _ _ _)

private def trivialKernelChart : PrincipalChart (Prod.fst : Y × K → Y) (trivialKernelAction) where
  baseSet := univ
  isOpen_baseSet := isOpen_univ
  trivialization := (Homeomorph.Set.univ (Y × K)).trans
    ((Homeomorph.Set.univ Y).symm.prodCongr (Homeomorph.refl K))
  over_base _ := rfl
  equivariant _ _ _ := rfl

private def trivialKernelBundle (h : IsTopologicalGroup K) : PrincipalBundle K Y (Y × K) :=
  letI := h
  { group_topology := h
    proj := Prod.fst
    continuous_proj := continuous_fst
    action := trivialKernelAction
    continuous_action := (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd)
    proj_act _ _ := rfl
    charts := {trivialKernelChart (K := K) (Y := Y)}
    covers _ := ⟨trivialKernelChart (K := K) (Y := Y), rfl, mem_univ _⟩ }


private def dualAction (D : PrincipalBundle K Y E) : RightAction K E where
  act p k := D.action.act p k⁻¹
  act_one p := by rw [inv_one, D.action.act_one]
  act_mul p k l := by rw [D.action.act_mul, mul_inv_rev, mul_comm k⁻¹ l⁻¹]

private def dualChart (D : PrincipalBundle K Y E) (c : PrincipalChart D.proj D.action) :
    PrincipalChart D.proj (dualAction D) :=
  letI := D.group_topology
  { baseSet := c.baseSet
    isOpen_baseSet := c.isOpen_baseSet
    trivialization := c.trivialization.trans ((Homeomorph.refl _).prodCongr (Homeomorph.inv K))
    over_base p := c.over_base p
    equivariant := by
      intro p k h
      change ((c.trivialization ⟨D.action.act p.val k⁻¹, h⟩).2)⁻¹ =
        ((c.trivialization p).2)⁻¹ * k
      rw [c.equivariant p k⁻¹ h, mul_inv_rev, inv_inv, mul_comm] }

private def dualKernelBundle (D : PrincipalBundle K Y E) : PrincipalBundle K Y E :=
  letI := D.group_topology
  { group_topology := D.group_topology
    proj := D.proj
    continuous_proj := D.continuous_proj
    action := dualAction D
    continuous_action := D.continuous_action.comp (continuous_fst.prodMk continuous_snd.inv)
    proj_act p k := D.proj_act p k⁻¹
    charts := (dualChart D) '' D.charts
    covers := fun x => by
      obtain ⟨c, hc, hx⟩ := D.covers x
      exact ⟨dualChart D c, ⟨c, hc, rfl⟩, hx⟩ }


end ContractClassLaws

section TopologicalTorsor

open Specs.Geo0702.Core.PrincipalGluing (Cover)
open Specs.Geo0702.Spin.Twisting (BundleObject bundleClass liftClass)

variable {G H K Y P Q R E : Type u} [Group G] [Group H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P} (ι : K →* G) (h : CentralKernel ι κ)

private def principalIso_markedOfFrames {I : Type u} {V : Cover I Y}
    {L : MarkedLift κ P₀ Q} {L' : MarkedLift κ P₀ R} (s : LocalFrames L.bundle V)
    (e : PrincipalIso L.bundle L'.bundle)
    (hm : ∀ i x, L'.mark (e.toHomeomorph (s.section_at i x)) = L.mark (s.section_at i x)) :
    MarkedIso L L' where
  toPrincipalIso := e
  preserves_mark q := by
    obtain ⟨i, hi⟩ := V.covers (L.bundle.proj q)
    let x : V.U i := ⟨L.bundle.proj q, hi⟩
    let p : FibrePairs L.bundle.proj L.bundle.proj := ⟨(s.section_at i x, q), s.over_base i x⟩
    have heq : L.bundle.action.act (s.section_at i x) (divide L.bundle p) = q := act_divide L.bundle p
    rw [← heq, e.equivariant, L'.equivariant, hm, L.equivariant]


end TopologicalTorsor

section SmoothFrames

variable {Y G K Q R E F I : Type u}
  [TopologicalSpace Y] [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K]
  [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E] [TopologicalSpace F]
  {n d k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LK : SmoothManifold k .euclidean K}
  {GG : LieGroupStructure LG} {KK : LieGroupStructure LK} {V : Cover I Y}

private structure SmoothFrames {J X : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    {j : ℕ} {LJ : SmoothManifold j .euclidean J} {JJ : LieGroupStructure LJ}
    (B : SmoothPrincipalBundle S LJ JJ X) (V : Cover I Y)
    extends LocalFrames B.toPrincipalBundle V where
  smooth_section : ∀ i, IsSmoothMap (openManifold S (V.U i) (V.isOpen_U i))
    B.totalManifold (section_at i)

private def SmoothFrames.ofCharts (B : SmoothPrincipalBundle S LG GG Q) (V : Cover I Y)
    (c : I → B.charts) (h : ∀ i, V.U i ⊆ (c i).val.baseSet) : SmoothFrames B V where
  toLocalFrames := LocalFrames.ofCharts B.toPrincipalBundle (fun i => (c i).val) h
  smooth_section i := by
    have hi := (SmoothManifolds.exists_openSubset_smoothManifold S (V.U i) (V.isOpen_U i)).choose_spec.2.2
    exact smooth_chartPoint B (c i).val (c i).property _ _
      (smooth_to_open (c i).val.isOpen_baseSet Subtype.val hi (fun x => h i x.property))
      (constant_smooth _ 1)

private def chartCover (B : SmoothPrincipalBundle S LG GG Q) : Cover B.charts Y where
  U i := i.val.baseSet
  isOpen_U i := i.val.isOpen_baseSet
  covers y := by
    obtain ⟨c, hc, hy⟩ := B.covers y
    exact ⟨⟨c, hc⟩, hy⟩

private def intersectCover {J : Type u} (V : Cover I Y) (W : Cover J Y) : Cover (I × J) Y where
  U i := V.U i.1 ∩ W.U i.2
  isOpen_U i := (V.isOpen_U i.1).inter (W.isOpen_U i.2)
  covers y := by
    obtain ⟨i, hi⟩ := V.covers y
    obtain ⟨j, hj⟩ := W.covers y
    exact ⟨(i, j), hi, hj⟩

private def SmoothFrames.contract (ι : K →* G)
    {B : SmoothPrincipalBundle S LG GG Q} {D : SmoothPrincipalBundle S LK KK E}
    {A : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B D)}
    (hA : IsSmoothContract ι B D A) (s : SmoothFrames B V) (t : SmoothFrames D V) :
    SmoothFrames A V where
  toLocalFrames := LocalFrames.contract _ _ ι _ hA.1 s.toLocalFrames t.toLocalFrames
  smooth_section i := hA.2 _ _ _ _ (s.over_base i) (t.over_base i)
    (s.smooth_section i) (t.smooth_section i)

private def SmoothFrames.map {B : SmoothPrincipalBundle S LG GG Q}
    {D : SmoothPrincipalBundle S LG GG R}
    (s : SmoothFrames B V) (e : SmoothPrincipalIso B D) : SmoothFrames D V where
  toLocalFrames := s.toLocalFrames.map e.toPrincipalIso
  smooth_section i := smooth_comp (f := s.section_at i) (g := e.toHomeomorph)
    (s.smooth_section i) e.smooth_toFun

private theorem SmoothFrames.existsIso {B : SmoothPrincipalBundle S LG GG Q}
    {D : SmoothPrincipalBundle S LG GG R} (s : SmoothFrames B V) (t : SmoothFrames D V)
    (eq : ∀ i j x, s.toLocalFrames.transition i j x = t.toLocalFrames.transition i j x) :
    ∃ e : SmoothPrincipalIso B D, ∀ i x, e.toHomeomorph (s.section_at i x) = t.section_at i x := by
  obtain ⟨e, he⟩ := s.toLocalFrames.existsIso t.toLocalFrames eq
  have hid := manifoldContDiff_id _ _ LG.smoothStructure.property.1
  refine ⟨⟨e, ?_, ?_⟩, he⟩
  · apply smooth_equivariant_of_sections B D (MonoidHom.id G) hid e.toHomeomorph e.equivariant
    intro y
    obtain ⟨i, hi⟩ := V.covers y
    refine ⟨V.U i, V.isOpen_U i, s.section_at i, hi, s.over_base i, s.smooth_section i, ?_⟩
    have h : (e.toHomeomorph ∘ s.section_at i) = t.section_at i := funext (he i)
    rw [h]
    exact t.smooth_section i
  · apply smooth_equivariant_of_sections D B (MonoidHom.id G) hid e.toHomeomorph.symm
    · intro q g
      apply e.toHomeomorph.injective
      rw [e.toHomeomorph.apply_symm_apply, e.equivariant, e.toHomeomorph.apply_symm_apply]
      rfl
    intro y
    obtain ⟨i, hi⟩ := V.covers y
    refine ⟨V.U i, V.isOpen_U i, t.section_at i, hi, t.over_base i, t.smooth_section i, ?_⟩
    have h : (e.toHomeomorph.symm ∘ t.section_at i) = s.section_at i := by
      funext x
      exact (e.toHomeomorph.symm_apply_eq.mpr (he i x).symm)
    rw [h]
    exact s.smooth_section i

private def SmoothFrames.unit {T : SmoothPrincipalBundle S LK KK (Y × K)}
    (hT : IsSmoothUnit T) (V : Cover I Y) : SmoothFrames T V where
  section_at _ x := (x.val, 1)
  over_base _ _ := hT.1 _
  continuous_section _ := continuous_subtype_val.prodMk continuous_const
  smooth_section i := smooth_comp
    (SmoothManifolds.exists_openSubset_smoothManifold S (V.U i) (V.isOpen_U i)).choose_spec.2.2 hT.2.2

private theorem SmoothFrames.unit_transition {T : SmoothPrincipalBundle S LK KK (Y × K)}
    (hT : IsSmoothUnit T) (V : Cover I Y) (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (SmoothFrames.unit hT V).toLocalFrames.transition i j x = 1 := by
  apply action_free T.toPrincipalBundle (x.val, 1)
  let p : FibrePairs T.proj T.proj := ⟨((x.val, 1), (x.val, 1)), rfl⟩
  exact (act_divide T.toPrincipalBundle p).trans (T.action.act_one _).symm

private def SmoothFrames.dual {D D' : SmoothPrincipalBundle S LK KK E}
    (s : SmoothFrames D V) (hD : IsSmoothDual D D') : SmoothFrames D' V where
  section_at := s.section_at
  over_base i x := (hD.1 _).trans (s.over_base i x)
  continuous_section := s.continuous_section
  smooth_section i := hD.2.2.symm ▸ s.smooth_section i

private theorem SmoothFrames.dual_transition {D D' : SmoothPrincipalBundle S LK KK E}
    (s : SmoothFrames D V) (hD : IsSmoothDual D D') (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (s.dual hD).toLocalFrames.transition i j x = (s.toLocalFrames.transition i j x)⁻¹ := by
  apply action_free D'.toPrincipalBundle (s.section_at i ⟨x.val, x.property.1⟩)
  let p := s.section_at i ⟨x.val, x.property.1⟩
  let q := s.section_at j ⟨x.val, x.property.2⟩
  let w : FibrePairs D.proj D.proj := ⟨(p, q), (s.over_base i ⟨x.val, x.property.1⟩).trans
    (s.over_base j ⟨x.val, x.property.2⟩).symm⟩
  let w' : FibrePairs D'.proj D'.proj := ⟨(p, q), (hD.1 p).trans (w.property.trans (hD.1 q).symm)⟩
  change D'.action.act p (divide D'.toPrincipalBundle w') =
    D'.action.act p (divide D.toPrincipalBundle w)⁻¹
  rw [act_divide D'.toPrincipalBundle w', hD.2.1, inv_inv, act_divide D.toPrincipalBundle w]

end SmoothFrames

section UnitAndDual

variable {Y K E F : Type u} [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K]
  [TopologicalSpace E] [TopologicalSpace F] {n k : ℕ} {a : ModelKind}
  {S : SmoothManifold n a Y} {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}

theorem smoothUnit : smoothUnitStatement.{u} := by
  intro Y K _ _ _ n k a S LK KK
  let B := trivialKernelBundle (Y := Y) (lieGroup_topological KK)
  let V : Cover PUnit.{u+1} Y := ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => ⟨PUnit.unit, trivial⟩⟩
  let s (i : PUnit.{u+1}) (x : V.U i) : Y × K := (x.val, 1)
  have hs (i : PUnit.{u+1}) (x : V.U i) : B.proj (s i x) = x.val := rfl
  have ht : ∀ i j, IsSmoothMap (openManifold S (V.U i ∩ V.U j)
      ((V.isOpen_U i).inter (V.isOpen_U j))) LK
      (fun x => divide B ⟨(s i ⟨x.val, x.property.1⟩, s j ⟨x.val, x.property.2⟩),
        (hs i ⟨x.val, x.property.1⟩).trans (hs j ⟨x.val, x.property.2⟩).symm⟩) := by
    intro i j
    convert constant_smooth _ (1 : K) using 1
    funext x
    apply action_free B (x.val, 1)
    let p : FibrePairs B.proj B.proj := ⟨((x.val, 1), (x.val, 1)), rfl⟩
    exact (act_divide B p).trans (B.action.act_one _).symm
  obtain ⟨T, hp, ha, hsec⟩ := smoothBundleFromSections (S := S) (H := KK) B V s hs
    (fun _ => continuous_subtype_val.prodMk continuous_const) ht
  refine ⟨T, hp, ha, ?_⟩
  have hid := manifoldContDiff_id _ _ S.smoothStructure.property.1
  exact smooth_comp (smooth_to_open (V.isOpen_U PUnit.unit) id hid (fun _ => trivial))
    (hsec PUnit.unit)

private def dualSmoothBundle (D : SmoothPrincipalBundle S LK KK E) :
    SmoothPrincipalBundle S LK KK E where
  toPrincipalBundle := dualKernelBundle D.toPrincipalBundle
  totalManifold := D.totalManifold
  smooth_proj := D.smooth_proj
  actionProduct := D.actionProduct
  smooth_action := by
    let R := D.actionProduct
    have hp := differential_product D.totalManifold LK R.coordinates R.manifold R.atlas_eq
    exact smooth_comp (smooth_pair R Prod.fst (fun z => z.2⁻¹) hp.1
      (smooth_comp hp.2.1 KK.inversion_smooth)) D.smooth_action
  smooth_charts := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    obtain ⟨Z, hz, hz'⟩ := D.smooth_charts c₀ hc₀
    have hp := differential_product (openManifold S c₀.baseSet c₀.isOpen_baseSet) LK
      Z.coordinates Z.manifold Z.atlas_eq
    have hi : IsSmoothMap Z.manifold Z.manifold (fun z => (z.1, z.2⁻¹)) :=
      smooth_pair Z Prod.fst (fun z => z.2⁻¹) hp.1 (smooth_comp hp.2.1 KK.inversion_smooth)
    exact ⟨Z, smooth_comp (f := c₀.trivialization) (g := fun z => (z.1, z.2⁻¹)) hz hi,
      smooth_comp (f := fun z : c₀.baseSet × K => (z.1, z.2⁻¹)) (g := c₀.trivialization.symm) hi hz'⟩

theorem smoothDual : smoothDualStatement.{u} := by
  intro Y K E _ _ _ _ n k a S LK KK D
  exact ⟨dualSmoothBundle D, fun _ => rfl, fun _ _ => rfl, rfl⟩

theorem smoothDualCongr : smoothDualCongrStatement.{u} := by
  intro Y K E F _ _ _ _ _ n k a S LK KK D Fₛ D' F' e hD hF
  refine ⟨⟨⟨e.toHomeomorph, fun x => ?_, fun x g => ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · rw [hF.1, e.over_base, hD.1]
  · rw [hD.2.1, hF.2.1, e.equivariant]
  · change IsSmoothMap D'.totalManifold F'.totalManifold e.toHomeomorph
    rw [hD.2.2, hF.2.2]
    exact e.smooth_toFun
  · change IsSmoothMap F'.totalManifold D'.totalManifold e.toHomeomorph.symm
    rw [hD.2.2, hF.2.2]
    exact e.smooth_invFun

/-- The trivial smooth kernel bundle on the product total space. -/
noncomputable def smoothUnitBundle (S : SmoothManifold n a Y) (KK : LieGroupStructure LK) :
    SmoothPrincipalBundle S LK KK (Y × K) :=
  (smoothUnit S KK).choose

theorem smoothUnitBundle_spec (S : SmoothManifold n a Y) (KK : LieGroupStructure LK) :
    IsSmoothUnit (smoothUnitBundle S KK) :=
  (smoothUnit S KK).choose_spec

/-- The dual on the same smooth total space, with each right translation inverted. -/
def smoothDualBundle (D : SmoothPrincipalBundle S LK KK E) : SmoothPrincipalBundle S LK KK E :=
  dualSmoothBundle D

theorem smoothDualBundle_spec (D : SmoothPrincipalBundle S LK KK E) :
    IsSmoothDual D (smoothDualBundle D) :=
  ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩

end UnitAndDual

section Comparisons

variable {Y G H K P Q R E F I : Type u}
  [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] [TopologicalSpace E] [TopologicalSpace F]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  {V : Cover I Y}

private theorem SmoothFrames.contract_transition (ι : K →* G)
    {B : SmoothPrincipalBundle S LG GG Q} {D : SmoothPrincipalBundle S LK KK E}
    {A : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B D)}
    (hA : IsSmoothContract ι B D A) (s : SmoothFrames B V) (t : SmoothFrames D V)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (SmoothFrames.contract ι hA s t).toLocalFrames.transition i j x =
      s.toLocalFrames.transition i j x * ι (t.toLocalFrames.transition i j x) :=
  LocalFrames.contract_transition _ _ ι _ hA.1 _ _ i j x

private theorem SmoothFrames.map_transition {B : SmoothPrincipalBundle S LG GG Q}
    {D : SmoothPrincipalBundle S LG GG R} (s : SmoothFrames B V) (e : SmoothPrincipalIso B D)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    (s.map e).toLocalFrames.transition i j x = s.toLocalFrames.transition i j x :=
  LocalFrames.map_transition _ _ _ _ _

private theorem SmoothFrames.existsMarkedIso
    {B : SmoothMarkedLift κ Pₛ LG GG Q} {D : SmoothMarkedLift κ Pₛ LG GG R}
    (s : SmoothFrames B.bundle V) (t : SmoothFrames D.bundle V)
    (eq : ∀ i j x, s.toLocalFrames.transition i j x = t.toLocalFrames.transition i j x)
    (hm : ∀ i x, D.mark (t.section_at i x) = B.mark (s.section_at i x)) :
    Nonempty (SmoothMarkedIso B D) := by
  obtain ⟨e, he⟩ := s.existsIso t eq
  refine ⟨⟨principalIso_markedOfFrames s.toLocalFrames e.toPrincipalIso ?_,
    e.smooth_toFun, e.smooth_invFun⟩⟩
  intro i x
  change D.mark (e.toHomeomorph (s.section_at i x)) = B.mark (s.section_at i x)
  rw [he, hm]

private theorem mark_contract (ι : K →* G)
    {B : SmoothMarkedLift κ Pₛ LG GG Q} {D : SmoothPrincipalBundle S LK KK E}
    {A : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle D)}
    (hA : IsSmoothTwist ι D B A) (s : SmoothFrames B.bundle V) (t : SmoothFrames D V)
    (i : I) (x : V.U i) :
    A.mark ((SmoothFrames.contract ι hA.1 s t).section_at i x) =
      B.mark (s.section_at i x) :=
  hA.2 _

private def SmoothMarkedIso.principal {B : SmoothMarkedLift κ Pₛ LG GG Q}
    {D : SmoothMarkedLift κ Pₛ LG GG R} (e : SmoothMarkedIso B D) :
    SmoothPrincipalIso B.bundle D.bundle :=
  ⟨e.toPrincipalIso, e.smooth_toFun, e.smooth_invFun⟩

end Comparisons

theorem smoothContractCongr : smoothContractCongrStatement.{u} := by
  intro Y G K Q R E _ _ _ _ _ _ _ _ n k d a S LK KK LG GG E' _ ι B D B' D' A A' e f hA hA'
  let V := intersectCover (chartCover B) (chartCover D)
  let s := SmoothFrames.ofCharts B V Prod.fst (fun _ _ h => h.1)
  let t := SmoothFrames.ofCharts D V Prod.snd (fun _ _ h => h.2)
  obtain ⟨g, _⟩ := (SmoothFrames.contract ι hA s t).existsIso
    (SmoothFrames.contract ι hA' (s.map e) (t.map f)) (by
      intro i j x
      simp only [SmoothFrames.contract_transition, SmoothFrames.map_transition])
  exact ⟨g⟩

theorem smoothTwistCongr : smoothTwistCongrStatement.{u} := by
  intro Y G H K P Q R E _ _ _ _ _ _ _ _ _ _ _ n k d r a S LK KK LG GG LH HH Pₛ κ E' _
    ι B D B' D' A A' e f hA hA'
  let V := intersectCover (chartCover B.bundle) (chartCover D)
  let s := SmoothFrames.ofCharts B.bundle V Prod.fst (fun _ _ h => h.1)
  let t := SmoothFrames.ofCharts D V Prod.snd (fun _ _ h => h.2)
  apply (SmoothFrames.contract ι hA.1 s t).existsMarkedIso
    (SmoothFrames.contract ι hA'.1 (s.map (SmoothMarkedIso.principal e)) (t.map f))
  · intro i j x
    simp only [SmoothFrames.contract_transition, SmoothFrames.map_transition]
  · intro i x
    rw [mark_contract ι hA', mark_contract ι hA]
    exact e.preserves_mark (s.section_at i x)

theorem smoothContractCompare : smoothContractCompareStatement.{u} := by
  intro Y G K Q E _ _ _ _ _ _ _ n k d a S LK KK LG GG ι B D A A' hA hA'
  let V := intersectCover (chartCover B) (chartCover D)
  let s := SmoothFrames.ofCharts B V Prod.fst (fun _ _ h => h.1)
  let t := SmoothFrames.ofCharts D V Prod.snd (fun _ _ h => h.2)
  let l := SmoothFrames.contract ι hA s t
  let r := SmoothFrames.contract ι hA' s t
  obtain ⟨e, he⟩ := l.existsIso r (by intro i j x; simp only [l, r, SmoothFrames.contract_transition])
  have ha (p : SmoothContractTotal ι B D) (g : G) :
      A'.action.act p g = A.action.act p g := by
    induction p using Quotient.inductionOn with
    | _ z => exact (hA'.1.2 z g).trans (hA.1.2 z g).symm
  refine ⟨e, fun p => ?_⟩
  obtain ⟨i, hi⟩ := V.covers (A.proj p)
  let x : V.U i := ⟨A.proj p, hi⟩
  let w : FibrePairs A.proj A.proj := ⟨(l.section_at i x, p), l.over_base i x⟩
  have hp := act_divide A.toPrincipalBundle w
  change A.action.act (l.section_at i x) (divide A.toPrincipalBundle w) = p at hp
  have hr : r.section_at i x = l.section_at i x := rfl
  rw [← hp, e.equivariant, he, hr, ha]

theorem smoothTwistCompare : smoothTwistCompareStatement.{u} := by
  intro Y G H K P Q E _ _ _ _ _ _ _ _ _ _ n k d r a S LK KK LG GG LH HH Pₛ κ
    ι B D A A' hA hA'
  obtain ⟨e, he⟩ := smoothContractCompare ι B.bundle D A.bundle A'.bundle hA.1 hA'.1
  refine ⟨⟨⟨e.toPrincipalIso, fun p => ?_⟩, e.smooth_toFun, e.smooth_invFun⟩, he⟩
  change A'.mark (e.toHomeomorph p) = A.mark p
  rw [he]
  induction p using Quotient.inductionOn with
  | _ z => exact (hA'.2 z).trans (hA.2 z).symm

theorem smoothContractAssoc : smoothContractAssocStatement.{u} := by
  intro Y G K Q E F _ _ _ _ _ _ _ _ n k d a S LK KK LG GG ι B D Fₛ A C L Rₛ hA hC hL hR
  let V := intersectCover (intersectCover (chartCover B) (chartCover D)) (chartCover Fₛ)
  let s := SmoothFrames.ofCharts B V (fun i => i.1.1) (fun _ _ h => h.1.1)
  let t := SmoothFrames.ofCharts D V (fun i => i.1.2) (fun _ _ h => h.1.2)
  let u := SmoothFrames.ofCharts Fₛ V Prod.snd (fun _ _ h => h.2)
  obtain ⟨e, _⟩ := (SmoothFrames.contract ι hL (SmoothFrames.contract ι hA s t) u).existsIso
    (SmoothFrames.contract ι hR s (SmoothFrames.contract (MonoidHom.id K) hC t u)) (by
      intro i j x
      simp only [SmoothFrames.contract_transition, MonoidHom.id_apply, map_mul, mul_assoc])
  exact ⟨e⟩

theorem smoothTwistAssoc : smoothTwistAssocStatement.{u} := by
  intro Y G H K P Q E F _ _ _ _ _ _ _ _ _ _ _ n k d r a S LK KK LG GG LH HH Pₛ κ
    ι B D Fₛ A C L Rₛ hA hC hL hR
  let V := intersectCover (intersectCover (chartCover B.bundle) (chartCover D)) (chartCover Fₛ)
  let s := SmoothFrames.ofCharts B.bundle V (fun i => i.1.1) (fun _ _ h => h.1.1)
  let t := SmoothFrames.ofCharts D V (fun i => i.1.2) (fun _ _ h => h.1.2)
  let u := SmoothFrames.ofCharts Fₛ V Prod.snd (fun _ _ h => h.2)
  apply (SmoothFrames.contract ι hL.1 (SmoothFrames.contract ι hA.1 s t) u).existsMarkedIso
    (SmoothFrames.contract ι hR.1 s (SmoothFrames.contract (MonoidHom.id K) hC t u))
  · intro i j x
    simp only [SmoothFrames.contract_transition, MonoidHom.id_apply, map_mul, mul_assoc]
  · intro i x
    rw [mark_contract ι hR, mark_contract ι hL, mark_contract ι hA]

theorem smoothContractComm : smoothContractCommStatement.{u} := by
  intro Y K E F _ _ _ _ _ n k a S LK KK D Fₛ A A' hA hA'
  let V := intersectCover (chartCover D) (chartCover Fₛ)
  let s := SmoothFrames.ofCharts D V Prod.fst (fun _ _ h => h.1)
  let t := SmoothFrames.ofCharts Fₛ V Prod.snd (fun _ _ h => h.2)
  obtain ⟨e, _⟩ := (SmoothFrames.contract (MonoidHom.id K) hA s t).existsIso
    (SmoothFrames.contract (MonoidHom.id K) hA' t s) (by
      intro i j x
      rw [SmoothFrames.contract_transition, SmoothFrames.contract_transition]
      exact mul_comm _ _)
  exact ⟨e⟩

theorem smoothContractUnit : smoothContractUnitStatement.{u} := by
  intro Y G K Q _ _ _ _ _ _ n k d a S LK KK LG GG ι B T A hT hA
  let V := chartCover B
  let s := SmoothFrames.ofCharts B V id (fun _ _ h => h)
  obtain ⟨e, _⟩ := (SmoothFrames.contract ι hA s (SmoothFrames.unit hT V)).existsIso s (by
    intro i j x
    rw [SmoothFrames.contract_transition, SmoothFrames.unit_transition, map_one, mul_one])
  exact ⟨e⟩

theorem smoothTwistUnit : smoothTwistUnitStatement.{u} := by
  intro Y G H K P Q _ _ _ _ _ _ _ _ _ n k d r a S LK KK LG GG LH HH Pₛ κ
    ι B T A hT hA
  let V := chartCover B.bundle
  let s := SmoothFrames.ofCharts B.bundle V id (fun _ _ h => h)
  apply (SmoothFrames.contract ι hA.1 s (SmoothFrames.unit hT V)).existsMarkedIso s
  · intro i j x
    rw [SmoothFrames.contract_transition, SmoothFrames.unit_transition, map_one, mul_one]
  · intro i x
    rw [mark_contract ι hA]

theorem smoothContractDual : smoothContractDualStatement.{u} := by
  intro Y K E _ _ _ _ n k a S LK KK D D' T A hD hT hA
  let V := chartCover D
  let s := SmoothFrames.ofCharts D V id (fun _ _ h => h)
  obtain ⟨e, _⟩ := (SmoothFrames.contract (MonoidHom.id K) hA (s.dual hD) s).existsIso
    (SmoothFrames.unit hT V) (by
      intro i j x
      rw [SmoothFrames.contract_transition, SmoothFrames.dual_transition,
        SmoothFrames.unit_transition, MonoidHom.id_apply, inv_mul_cancel])
  exact ⟨e⟩

end Geo0702.Spin.TwistingSmoothCoherence
