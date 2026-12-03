import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SimplicialReplacementSkeleta
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

/-! The skeletal filtration of the Bousfield–Kan coend over the nerve. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity Set Topology
set_option backward.isDefEq.respectTransparency false

open scoped Simplicial

universe u v w r

namespace KTheoryFoundations.ReplacementSkeleta

open ReplacementSkeletaSpec
open HomotopyColimitSpec (homotopyColimit homotopyColimitInclusion simplicialReplacement
  realizationInclusion realizationIntegrand realizeSimplicialSpace initialArrow
  replacementMap realizationInclusion_naturality)
open TopologyModelSpec (realization simplexMap)
open private everyCoendRealizationPoint from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private InteriorRepresentative InteriorRepresentative.simplex InteriorRepresentative.dim
  InteriorRepresentative.point InteriorRepresentative.positive InteriorRepresentative.mk realizationChart ReducesTo reduceSimplex_reducesTo reducesTo_chart
  interiorRealizationEquiv exists_support_face positive_map_of_epi reducesTo_dim_lt_of_boundary
  realizationNormalForm realizationNormalForm_chart reduceSimplex_interior
  range_realization_subcomplex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {J : Type v} [Category.{w} J]

set_option backward.isDefEq.respectTransparency false in
theorem chart_operator (F : J ⥤ TopCat.{max u v w}) {m n : SimplexCategory}
    (a : m ⟶ n) (c : (nerve J).obj (op n)) (x : F.obj c.left) (s : Barycentric m) :
    chart.{u,v,w} F ((nerve J).map a.op c) (F.map (initialArrow a.op c) x, s) =
      chart.{u,v,w} F c (x, s.map a) := by
  let R := realizationIntegrand (simplicialReplacement.{u,v,w} F)
  exact ConcreteCategory.congr_hom (coend.condition R a) (⟨c,x⟩, ULift.up s)

theorem chart_naturality {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {n : SimplexCategory} (c : (nerve J).obj (op n)) (x : F.obj c.left)
    (s : Barycentric n) :
    homotopyColimit.{u,v,w}.map α (chart.{u,v,w} F c (x,s)) =
      chart.{u,v,w} G c (α.app c.left x,s) :=
  ConcreteCategory.congr_hom (realizationInclusion_naturality (replacementMap.{u,v,w} α) n)
    (⟨c,x⟩, ULift.up s)

theorem exists_chart (F : J ⥤ TopCat.{max u v w}) (z : Total.{u,v,w} F) :
    ∃ (n : SimplexCategory) (c : (nerve J).obj (op n)) (x : F.obj c.left)
      (s : Barycentric n), chart.{u,v,w} F c (x,s) = z := by
  obtain ⟨n, ⟨⟨c,x⟩, ⟨s⟩⟩, h⟩ := everyCoendRealizationPoint
    (simplicialReplacement.{u,v,w} F) z
  exact ⟨n,c,x,s,h⟩

private def chartDescComponents (F : J ⥤ TopCat.{max u v w}) (Z : TopCat.{max u v w})
    (g : ∀ (n : SimplexCategory) (c : (nerve J).obj (op n)), C(F.obj c.left × Barycentric n,Z))
    (n : SimplexCategory) :
    ((realizationIntegrand (simplicialReplacement.{u,v,w} F)).obj (op n)).obj n ⟶ Z :=
  TopCat.ofHom ⟨fun z ↦ g n z.1.1 (z.1.2, z.2.down), by
    change Continuous (fun z : (Σ c : (nerve J).obj (op n), F.obj c.left) ×
      SimplexCategory.toTop.{max u v w}.obj n ↦ g n z.1.1 (z.1.2,z.2.down))
    let e : ((Σ c : (nerve J).obj (op n), F.obj c.left) ×
      SimplexCategory.toTop.{max u v w}.obj n) ≃ₜ
      (Σ c : (nerve J).obj (op n), F.obj c.left ×
        SimplexCategory.toTop.{max u v w}.obj n) := Homeomorph.sigmaProdDistrib
    let f : (Σ c : (nerve J).obj (op n), F.obj c.left ×
        SimplexCategory.toTop.{max u v w}.obj n) → Z :=
      fun z ↦ g n z.1 (z.2.1,z.2.2.down)
    have hf : Continuous f := continuous_sigma fun c ↦ (g n c).continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
    exact hf.comp e.continuous⟩

set_option backward.isDefEq.respectTransparency false in
private def chartDesc (F : J ⥤ TopCat.{max u v w}) (Z : TopCat.{max u v w})
    (g : ∀ (n : SimplexCategory) (c : (nerve J).obj (op n)), C(F.obj c.left × Barycentric n,Z))
    (hg : ∀ {m n : SimplexCategory} (a : m ⟶ n) (c : (nerve J).obj (op n))
      (x : F.obj c.left) (s : Barycentric m),
      g m ((nerve J).map a.op c) (F.map (initialArrow a.op c) x, s) =
        g n c (x, s.map a)) : Total.{u,v,w} F ⟶ Z :=
  coend.desc (chartDescComponents.{u,v,w} F Z g) (by
    intro m n a
    ext ⟨⟨c,x⟩, ⟨s⟩⟩ : 1
    exact hg a c x s)

private theorem chartDesc_chart (F : J ⥤ TopCat.{max u v w}) (Z : TopCat.{max u v w})
    (g : ∀ (n : SimplexCategory) (c : (nerve J).obj (op n)), C(F.obj c.left × Barycentric n,Z))
    (hg) {n : SimplexCategory} (c : (nerve J).obj (op n)) (x : F.obj c.left)
    (s : Barycentric n) : chartDesc.{u,v,w} F Z g hg (chart.{u,v,w} F c (x,s)) =
      g n c (x,s) :=
  ConcreteCategory.congr_hom (coend.ι_desc (chartDescComponents.{u,v,w} F Z g) _ n)
    (⟨c,x⟩, ULift.up s)

private theorem nerveChart_operator {m n : SimplexCategory} (a : m ⟶ n)
    (c : (nerve J).obj (op n)) (s : Barycentric m) :
    nerveChart ((nerve J).map a.op c) s = nerveChart c (s.map a) :=
  (ConcreteCategory.congr_hom (KTheoryFoundations.Topology.simplexOperators a c)
    (ULift.up s)).symm

private def nerveProjectionLift (F : J ⥤ TopCat.{max u v w}) :
    Total.{u,v,w} F ⟶ TopCat.of (ULift.{u} (NerveSpace J)) :=
  chartDesc.{u,v,w} F _ (fun _ c ↦
    ⟨fun z ↦ ULift.up (nerveChart c z.2),
      continuous_uliftUp.comp ((simplexMap c).hom.continuous.comp
        (continuous_uliftUp.comp continuous_snd))⟩)
    (fun a c _ s ↦ congrArg ULift.up (nerveChart_operator a c s))

/-- Forget the stage coordinate in every chart of the actual coend. -/
def nerveProjection (F : J ⥤ TopCat.{max u v w}) : Projection.{u,v,w} F :=
  (⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} (NerveSpace J), NerveSpace J)).comp
    (nerveProjectionLift.{u,v,w} F).hom

theorem nerveProjection_forgets (F : J ⥤ TopCat.{max u v w}) :
    ForgetsCoordinates.{u,v,w} (nerveProjection.{u,v,w} F) := by
  intro n c x s
  change (nerveProjectionLift.{u,v,w} F (chart.{u,v,w} F c (x,s))).down = nerveChart c s
  unfold nerveProjectionLift
  rw [chartDesc_chart]
  rfl

/-- The formulas on the charts determine the projection. -/
theorem nerveProjection_unique (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π) :
    π = nerveProjection.{u,v,w} F := by
  ext z
  obtain ⟨n,c,x,t,rfl⟩ := exists_chart.{u,v,w} F z
  exact (hπ n c x t).trans ((nerveProjection_forgets.{u,v,w} F) n c x t).symm

theorem projectionExists : ReplacementSkeletaSpec.projectionExists.{u,v,w} := by
  intro J _ F
  exact ⟨nerveProjection.{u,v,w} F, nerveProjection_forgets.{u,v,w} F⟩

theorem projectionNaturality : ReplacementSkeletaSpec.projectionNaturality.{u,v,w} := by
  intro J _ F G α πF πG hF hG z
  obtain ⟨n,c,x,s,rfl⟩ := exists_chart.{u,v,w} F z
  rw [chart_naturality, hG, hF]

private theorem epi_first {m n : SimplexCategory} (b : m ⟶ n) [Epi b] :
    b.toOrderHom 0 = 0 := by
  obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi b) 0
  exact le_antisymm (hi ▸ b.toOrderHom.monotone (Fin.zero_le i)) (Fin.zero_le _)

private theorem epi_left {m n : SimplexCategory} (b : m ⟶ n) [Epi b]
    (c : (nerve J).obj (op n)) : ((nerve J).map b.op c).left = c.left := by
  change c.obj (b.toOrderHom 0) = c.obj 0
  rw [epi_first b]

private theorem epi_initialArrow {m n : SimplexCategory} (b : m ⟶ n) [Epi b]
    (c : (nerve J).obj (op n)) : initialArrow b.op c = eqToHom (epi_left b c).symm := by
  have aux (i : Fin (n.len + 1)) (hi : i = 0) :
      c.map (homOfLE (Fin.zero_le i)) = eqToHom (congrArg c.obj hi.symm) := by
    subst i
    simp
  exact aux _ (epi_first b)

private theorem transportEpi {m n : SimplexCategory} (b : m ⟶ n) [Epi b]
    (c : (nerve J).obj (op n)) (F : J ⥤ TopCat.{max u v w}) (x : F.obj c.left) :
    F.map (initialArrow b.op c) x =
      cast (congrArg (fun j ↦ (F.obj j : Type _)) (epi_left b c).symm) x := by
  rw [epi_initialArrow]
  have aux {j j' : J} (e : j = j') (y : F.obj j) :
      F.map (eqToHom e) y = cast (congrArg (fun j ↦ (F.obj j : Type _)) e) y := by
    subst j'
    simp
  exact aux _ x

private def transportedCoordinate {m n : SimplexCategory} (a : m ⟶ n)
    {k : ℕ} (b : m ⟶ ⦋k⦌) [Epi b]
    (c : (nerve J).obj (op n)) (d : (nerve J).obj (op ⦋k⦌))
    (h : (nerve J).map a.op c = (nerve J).map b.op d)
    (F : J ⥤ TopCat.{max u v w}) (x : F.obj c.left) : F.obj d.left :=
  cast (congrArg (fun j ↦ (F.obj j : Type _))
    ((congrArg ComposableArrows.left h).trans (epi_left b d)))
    (F.map (initialArrow a.op c) x)

private theorem chart_normalize {m n : SimplexCategory} (a : m ⟶ n)
    {k : ℕ} (b : m ⟶ ⦋k⦌) [Epi b]
    (c : (nerve J).obj (op n)) (d : (nerve J).obj (op ⦋k⦌))
    (h : (nerve J).map a.op c = (nerve J).map b.op d)
    (F : J ⥤ TopCat.{max u v w}) (x : F.obj c.left) (s : Barycentric m) :
    chart.{u,v,w} F c (x,s.map a) =
      chart.{u,v,w} F d (transportedCoordinate.{u,v,w} a b c d h F x,s.map b) := by
  rw [← chart_operator F a c x s, ← chart_operator F b d _ s]
  unfold transportedCoordinate
  rw [transportEpi.{u,v,w} b d F]
  have aux {c' c'' : (nerve J).obj (op m)} (h' : c' = c'')
      (e : c''.left = d.left) (y : F.obj c'.left) :
      chart.{u,v,w} F c' (y,s) = chart.{u,v,w} F c''
        (cast (congrArg (fun j ↦ (F.obj j : Type _)) e.symm)
          (cast (congrArg (fun j ↦ (F.obj j : Type _))
            ((congrArg ComposableArrows.left h').trans e)) y),s) := by
    subst c''
    congr 2
    simp
  exact aux h (epi_left b d) _

theorem normalizedChartTransport : ReplacementSkeletaSpec.normalizedChartTransport.{u,v,w} := by
  intro J _ F m n a _ k b _ c d s hs h
  exact ⟨(congrArg ComposableArrows.left h).trans (epi_left b d.val),
    (fun x ↦ chart_normalize.{u,v,w} a b c d.val h F x s), positive_map_of_epi b hs⟩

private theorem isClosed_iff_charts (F : J ⥤ TopCat.{max u v w})
    (B : Set (Total.{u,v,w} F)) :
    IsClosed B ↔ ∀ (n : SimplexCategory) (c : (nerve J).obj (op n)),
      IsClosed (chart.{u,v,w} F c ⁻¹' B) := by
  refine ⟨fun h _ c ↦ h.preimage (chart.{u,v,w} F c).continuous, ?_⟩
  intro h
  let R := realizationIntegrand (simplicialReplacement.{u,v,w} F)
  let M := multispanIndexCoend R
  let C := Multicoequalizer.multicofork M
  have hc : IsColimit C := colimit.isColimit _
  have hright (n : SimplexCategory) :
      IsClosed (realizationInclusion (simplicialReplacement.{u,v,w} F) n ⁻¹' B) := by
    let e : ((Σ c : (nerve J).obj (op n), F.obj c.left) ×
      SimplexCategory.toTop.{max u v w}.obj n) ≃ₜ
      (Σ c : (nerve J).obj (op n), F.obj c.left ×
        SimplexCategory.toTop.{max u v w}.obj n) := Homeomorph.sigmaProdDistrib
    let D : Set (Σ c : (nerve J).obj (op n), F.obj c.left ×
        SimplexCategory.toTop.{max u v w}.obj n) :=
      (fun z ↦ realizationInclusion (simplicialReplacement.{u,v,w} F) n
        (⟨z.1,z.2.1⟩,z.2.2)) ⁻¹' B
    have hD : IsClosed D := isClosed_sigma_iff.mpr fun c ↦ (h n c).preimage
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
    exact hD.preimage e.continuous
  refine (TopCat.isClosed_iff_of_isColimit C hc B).mpr ?_
  intro j
  cases j with
  | right n => exact hright n
  | left a =>
    rw [← C.w (WalkingMultispan.Hom.fst a)]
    exact (hright a.left).preimage (M.fst a).hom.continuous

private theorem simplexFaceEmbedding {m n : SimplexCategory} (a : m ⟶ n) [Mono a] :
    IsClosedEmbedding (StdSimplex.map (R := ℝ) a) :=
  by
    letI := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).t2Space
    apply (StdSimplex.continuous_map ℝ a).isClosedEmbedding
    intro x y h
    have hw := Finsupp.mapDomain_injective (SimplexCategory.mono_iff_injective.mp
      (inferInstance : Mono a)) (congrArg StdSimplex.weights h)
    ext i
    exact DFunLike.congr_fun hw i

private abbrev FaceIndex (n : SimplexCategory) :=
  Σ k : Fin (n.len + 1), {a : ⦋k.val⦌ ⟶ n // Mono a}

/-- A stage has the final topology for the nondegenerate charts of its degrees.
The closed-set test is in the actual total space. The finite union
on any chart runs over faces whose strings belong to the skeleton. -/
private theorem isClosed_of_skeletal_charts (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π) (k : ℕ)
    {B : Set (Total.{u,v,w} F)} (hB : B ⊆ π ⁻¹' nerveSkeleton J k)
    (hclosed : ∀ (d : ℕ), d ≤ k → ∀ (c : (nerve J).nonDegenerate d),
      IsClosed (chart.{u,v,w} F c.val ⁻¹' B)) : IsClosed B := by
  apply (isClosed_iff_charts.{u,v,w} F B).mpr
  intro n c
  classical
  let A := (nerve J).skeleton (k + 1)
  let idx := {a : FaceIndex n // (nerve J).map a.2.val.op c ∈ A.obj (op ⦋a.1.val⦌)}
  let ins (a : idx) (z : F.obj c.left × Barycentric ⦋a.val.1.val⦌) :
      F.obj c.left × Barycentric n := (z.1, z.2.map a.val.2.val)
  let restriction (a : idx) (z : F.obj c.left × Barycentric ⦋a.val.1.val⦌) :=
    chart.{u,v,w} F ((nerve J).map a.val.2.val.op c)
      (F.map (initialArrow a.val.2.val.op c) z.1,z.2)
  have hrestr (a : idx) : IsClosed (restriction a ⁻¹' B) := by
    let face := (nerve J).map a.val.2.val.op c
    obtain ⟨d,b,hb,e,he⟩ := (nerve J).exists_nonDegenerate face
    have hemem : e.val ∈ A.obj (op ⦋d⦌) := by
      have hm := a.property
      change face ∈ A.obj _ at hm
      rw [he] at hm
      letI := isSplitEpi_of_epi b
      have hpull := A.map (section_ b).op hm
      change (nerve J).map (section_ b).op ((nerve J).map b.op e.val) ∈ A.obj _ at hpull
      rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id] at hpull
      exact hpull
    have hd : d ≤ k := Nat.lt_succ_iff.mp
      ((SSet.mem_skeleton_obj_iff_of_nonDegenerate _ e (k+1)).mp hemem)
    have hcoord : Continuous (transportedCoordinate.{u,v,w} a.val.2.val b c e.val he F) := by
      unfold transportedCoordinate
      have hcast {j j' : J} (eq : j = j') :
          Continuous (cast (congrArg (fun j ↦ (F.obj j : Type _)) eq)) := by
        subst j'
        exact continuous_id
      exact (hcast ((congrArg ComposableArrows.left he).trans (epi_left b e.val))).comp (F.map (initialArrow a.val.2.val.op c)).hom.continuous
    have heq : restriction a = fun z ↦
        chart.{u,v,w} F e.val (transportedCoordinate.{u,v,w} a.val.2.val b c e.val he F z.1,
          z.2.map b) := by
      funext z
      exact (chart_operator.{u,v,w} F a.val.2.val c z.1 z.2).trans
        (chart_normalize.{u,v,w} a.val.2.val b c e.val he F z.1 z.2)
    rw [heq]
    exact (hclosed d hd e).preimage ((hcoord.comp continuous_fst).prodMk
      ((StdSimplex.continuous_map ℝ b).comp continuous_snd))
  have eq : chart.{u,v,w} F c ⁻¹' B = ⋃ a : idx, ins a '' (restriction a ⁻¹' B) := by
    ext ⟨x,t⟩
    constructor
    · intro ht
      have hstage := hB ht
      change π (chart.{u,v,w} F c (x,t)) ∈ nerveSkeleton J k at hstage
      rw [hπ] at hstage
      let q := realizationNormalForm (nerve J) (nerveChart c t)
      have hq : (InteriorRepresentative.simplex q).val ∈ A.obj _ := (range_realization_subcomplex A _).mp hstage
      obtain ⟨⟨m⟩,a,ha,b,hb,s,hs,hat,hab,hbs⟩ :
          ReducesTo c t q := by
        change ReducesTo c t (realizationNormalForm _ (realizationChart c t))
        rw [realizationNormalForm_chart]
        exact reduceSimplex_reducesTo c t
      have hm : m < n.len + 1 := Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono a)
      have hface : (nerve J).map a.op c ∈ A.obj _ := by rw [hab]; exact A.map b.op hq
      let i : idx := ⟨⟨⟨m,hm⟩,⟨a,ha⟩⟩,hface⟩
      refine mem_iUnion.mpr ⟨i, (x,s), ?_, Prod.ext rfl hat⟩
      change chart.{u,v,w} F ((nerve J).map a.op c)
        (F.map (initialArrow a.op c) x,s) ∈ B
      rw [chart_operator, hat]
      exact ht
    · intro ht
      obtain ⟨a,z,hz,hzt⟩ := mem_iUnion.mp ht
      have hh : chart.{u,v,w} F c (ins a z) = restriction a z :=
        (chart_operator.{u,v,w} F a.val.2.val c z.1 z.2).symm
      change chart.{u,v,w} F c (x,t) ∈ B
      rw [← hzt, hh]
      exact hz
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro a
  letI : Mono a.val.2.val := a.val.2.property
  exact (IsClosedEmbedding.id.prodMap (simplexFaceEmbedding a.val.2.val)).isClosedMap _ (hrestr a)

private theorem normalForm_interior {X : SSet.{r}} {n : ℕ} (c : X.nonDegenerate n)
    (t : Barycentric ⦋n⦌) (ht : Positive t) :
    realizationNormalForm X (realizationChart c.val t) = InteriorRepresentative.mk n c t ht := by
  rw [realizationNormalForm_chart]
  exact reduceSimplex_interior (InteriorRepresentative.mk n c t ht)

private theorem nerve_interior_injective {m n : ℕ}
    {c : (nerve J).nonDegenerate m} {d : (nerve J).nonDegenerate n}
    {s : Barycentric ⦋m⦌} {t : Barycentric ⦋n⦌} (hs : Positive s) (ht : Positive t)
    (h : nerveChart c.val s = nerveChart d.val t) :
    InteriorRepresentative.mk m c s hs = InteriorRepresentative.mk n d t ht :=
  (interiorRealizationEquiv (nerve J)).injective h

private theorem nerve_mem_skeleton_iff (k : ℕ) (z : NerveSpace J) :
    z ∈ nerveSkeleton J k ↔ InteriorRepresentative.dim (realizationNormalForm _ z) ≤ k := by
  rw [nerveSkeleton, range_realization_subcomplex,
    SSet.mem_skeleton_obj_iff_of_nonDegenerate, Nat.lt_succ_iff]

private theorem nerve_interior_mem_skeleton_iff (k : ℕ) {n : ℕ}
    (c : (nerve J).nonDegenerate n) (t : Barycentric ⦋n⦌) (ht : Positive t) :
    nerveChart c.val t ∈ nerveSkeleton J k ↔ n ≤ k := by
  rw [nerve_mem_skeleton_iff]
  change InteriorRepresentative.dim
    (realizationNormalForm _ (realizationChart c.val t)) ≤ k ↔ _
  rw [normalForm_interior c t ht]

private theorem nerve_chart_mem_skeleton (k : ℕ) {n : SimplexCategory} (c : (nerve J).obj (op n))
    (s : Barycentric n) (h : n.len ≤ k) : nerveChart c s ∈ nerveSkeleton J k := by
  rw [nerve_mem_skeleton_iff]
  have hr : ReducesTo c s (realizationNormalForm _ (realizationChart c s)) := by
    rw [realizationNormalForm_chart]
    exact reduceSimplex_reducesTo c s
  obtain ⟨m,a,ha,b,hb,s',hs',hat,hab,hbs⟩ := hr
  exact (SimplexCategory.len_le_of_epi b).trans ((SimplexCategory.len_le_of_mono a).trans h)

private theorem nerve_boundary_mem_skeleton (n : ℕ) (c : (nerve J).obj (op ⦋n+1⦌))
    (s : Barycentric ⦋n+1⦌) (hs : ¬ Positive s) : nerveChart c s ∈ nerveSkeleton J n := by
  rw [nerve_mem_skeleton_iff, ← Nat.lt_succ_iff]
  change InteriorRepresentative.dim (realizationNormalForm _ (realizationChart c s)) < _
  rw [realizationNormalForm_chart]
  exact reducesTo_dim_lt_of_boundary (reduceSimplex_reducesTo c s) hs

/-- Every total-space point has a chart with a nondegenerate label and positive weights. -/
theorem exists_interior_chart (F : J ⥤ TopCat.{max u v w}) (z : Total.{u,v,w} F) :
    ∃ (n : ℕ) (c : (nerve J).nonDegenerate n) (x : F.obj c.val.left)
      (t : Barycentric ⦋n⦌), Positive t ∧ chart.{u,v,w} F c.val (x,t) = z := by
  obtain ⟨n,c,x,s,rfl⟩ := exists_chart.{u,v,w} F z
  obtain ⟨⟨m⟩,a,ha,t,ht,rfl⟩ := exists_support_face s
  obtain ⟨k,b,hb,d,hd⟩ := (nerve J).exists_nonDegenerate ((nerve J).map a.op c)
  exact ⟨k,d,transportedCoordinate.{u,v,w} a b c d.val hd F x,t.map b,
    positive_map_of_epi b ht, (chart_normalize.{u,v,w} a b c d.val hd F x t).symm⟩

private abbrev UnderlyingReplacement (F : J ⥤ TopCat.{max u v w}) : SSet.{max u v w} :=
  simplicialReplacement.{u,v,w} F ⋙ forget TopCat

private def underlyingRealization (F : J ⥤ TopCat.{max u v w}) : TopCat.{max u v w} :=
  @TopCat.of (realization.obj (UnderlyingReplacement.{u,v,w} F)) ⊤

private instance (F : J ⥤ TopCat.{max u v w}) :
    IndiscreteTopology (underlyingRealization.{u,v,w} F) := ⟨rfl⟩

/-- Use the discrete labels to detect equality in a normalized chart. Only
the set map to their realization is used, so no continuity of discretization
of a stage space is required. -/
private def underlyingRealizationMap (F : J ⥤ TopCat.{max u v w}) :
    Total.{u,v,w} F ⟶ underlyingRealization.{u,v,w} F :=
  chartDesc.{u,v,w} F _ (fun _ c ↦
    ⟨fun z ↦ realizationChart (X := UnderlyingReplacement.{u,v,w} F) ⟨c,z.1⟩ z.2,
      continuous_of_indiscreteTopology⟩)
    (fun a c x t ↦ (ConcreteCategory.congr_hom
      (KTheoryFoundations.Topology.simplexOperators a
        (X := UnderlyingReplacement.{u,v,w} F) ⟨c,x⟩) (ULift.up t)).symm)

private theorem underlyingRealizationMap_chart (F : J ⥤ TopCat.{max u v w}) (n : SimplexCategory)
    (c : (nerve J).obj (op n)) (x : F.obj c.left) (s : Barycentric n) :
    underlyingRealizationMap.{u,v,w} F (chart.{u,v,w} F c (x,s)) =
      realizationChart (X := UnderlyingReplacement.{u,v,w} F) ⟨c,x⟩ s := by
  unfold underlyingRealizationMap
  exact chartDesc_chart.{u,v,w} F _ _ _ c x s

private def liftNondegenerate (F : J ⥤ TopCat.{max u v w}) {n : ℕ}
    (c : (nerve J).nonDegenerate n) (x : F.obj c.val.left) :
    (UnderlyingReplacement.{u,v,w} F).nonDegenerate n :=
  ⟨⟨c.val,x⟩, by
    intro h
    obtain ⟨m,hm,a,⟨d,y⟩,ha⟩ := h
    exact c.property ⟨m,hm,a,d,congrArg Sigma.fst ha⟩⟩

private theorem chart_fixed_injective (F : J ⥤ TopCat.{max u v w}) {n : ℕ}
    (c : (nerve J).nonDegenerate n) (t : Barycentric ⦋n⦌) (ht : Positive t) :
    Function.Injective (fun x ↦ chart.{u,v,w} F c.val (x,t)) := by
  intro x y h
  have he := congrArg (underlyingRealizationMap.{u,v,w} F : Total.{u,v,w} F → _) h
  rw [underlyingRealizationMap_chart, underlyingRealizationMap_chart] at he
  have hrep : InteriorRepresentative.mk n (liftNondegenerate.{u,v,w} F c x) t ht =
      InteriorRepresentative.mk n (liftNondegenerate.{u,v,w} F c y) t ht :=
    (interiorRealizationEquiv (UnderlyingReplacement.{u,v,w} F)).injective he
  have hlabel : liftNondegenerate.{u,v,w} F c x = liftNondegenerate.{u,v,w} F c y := by
    cases hrep
    rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hlabel)).2

private theorem chart_matches_interior {k n : ℕ} (hkn : k ≤ n)
    (d : (nerve J).nonDegenerate k) (c : (nerve J).nonDegenerate n)
    (s : Barycentric ⦋k⦌) (t : Barycentric ⦋n⦌) (ht : Positive t)
    (h : nerveChart d.val s = nerveChart c.val t) :
    ∃ hs : Positive s, InteriorRepresentative.mk k d s hs =
      InteriorRepresentative.mk n c t ht := by
  have hs : Positive s := by
    by_contra hn
    have hr : ReducesTo d.val s (realizationNormalForm _ (realizationChart d.val s)) := by
      rw [realizationNormalForm_chart]
      exact reduceSimplex_reducesTo d.val s
    have hd := reducesTo_dim_lt_of_boundary hr hn
    change realizationChart d.val s = realizationChart c.val t at h
    rw [h, normalForm_interior c t ht] at hd
    exact (Nat.not_lt_of_ge hkn) hd
  exact ⟨hs, nerve_interior_injective hs ht h⟩

private theorem nerve_compact_support (K : Set (NerveSpace J)) (hK : IsCompact K) :
    ∃ n, K ⊆ nerveSkeleton J n := by
  let X := nerve J
  letI : P202.Cellular.CWStructure (realization.obj X) :=
    KTheoryFoundations.Topology.realizationCWStructure X
  obtain ⟨A,hfin,hA⟩ := P202.Topology.compactContainedInFiniteSubcomplex K hK
  obtain ⟨n,hn⟩ := (hfin.image Sigma.fst).bddAbove
  refine ⟨n, hA.trans ?_⟩
  rw [nerveSkeleton, KTheoryFoundations.Topology.realizationSkeletonRange]
  intro z hz
  obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp hz
  have hm : m ≤ n := hn ⟨⟨m,c.val⟩,c.property,rfl⟩
  exact mem_iUnion₂.mpr ⟨m, Nat.lt_succ_of_le hm, mem_iUnion.mpr ⟨c.val,hc⟩⟩

theorem compactSupport : ReplacementSkeletaSpec.compactSupport.{u,v,w} := by
  intro J _ F π K hK
  obtain ⟨n,hn⟩ := nerve_compact_support (π '' K) (hK.image π.continuous)
  exact ⟨n, fun z hz ↦ ⟨⟨z,hn ⟨z,hz,rfl⟩⟩,rfl⟩⟩

private theorem chart_same_degree {n : ℕ}
    (d c : (nerve J).nonDegenerate n) (s t : Barycentric ⦋n⦌) (ht : Positive t)
    (h : nerveChart d.val s = nerveChart c.val t) : d = c ∧ s = t := by
  obtain ⟨hs,e⟩ := chart_matches_interior (le_refl n) d c s t ht h
  exact ⟨eq_of_heq ((InteriorRepresentative.mk.inj e).2.1),
    eq_of_heq ((InteriorRepresentative.mk.inj e).2.2)⟩

private theorem chart_fixed_embedding (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π)
    {n : ℕ} (c : (nerve J).nonDegenerate n) (t : Barycentric ⦋n⦌) (ht : Positive t) :
    IsClosedEmbedding (fun x ↦ chart.{u,v,w} F c.val (x,t)) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((chart.{u,v,w} F c.val).continuous.comp (continuous_id.prodMk continuous_const))
    (chart_fixed_injective.{u,v,w} F c t ht)
  intro S hS
  apply isClosed_of_skeletal_charts.{u,v,w} F hπ n
  · rintro _ ⟨y,hy,rfl⟩
    change π (chart.{u,v,w} F c.val (y,t)) ∈ nerveSkeleton J n
    rw [hπ]
    exact (nerve_interior_mem_skeleton_iff n c t ht).mpr le_rfl
  · intro k hk d
    classical
    by_cases hkd : k = n
    · subst k
      by_cases hdc : d = c
      · subst d
        have hpre : chart.{u,v,w} F c.val ⁻¹' ((fun x ↦ chart.{u,v,w} F c.val (x,t)) '' S)
            = S ×ˢ ({t} : Set (Barycentric ⦋n⦌)) := by
          ext ⟨x,s⟩
          constructor
          · rintro ⟨y,hy,he⟩
            have hcoord := congrArg π he
            change π (chart.{u,v,w} F c.val (y,t)) = π (chart.{u,v,w} F c.val (x,s)) at hcoord
            rw [hπ,hπ] at hcoord
            obtain ⟨_,hst⟩ := chart_same_degree c c s t ht hcoord.symm
            subst s
            exact ⟨(chart_fixed_injective.{u,v,w} F c t ht he) ▸ hy,rfl⟩
          · rintro ⟨hx,hs⟩
            change s = t at hs
            subst s
            exact ⟨x,hx,rfl⟩
        change IsClosed (chart.{u,v,w} F c.val ⁻¹'
          ((fun x ↦ chart.{u,v,w} F c.val (x,t)) '' S))
        rw [hpre]
        letI := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
        exact hS.prod isClosed_singleton
      · convert isClosed_empty using 1
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,s⟩ ⟨y,hy,he⟩
        have hcoord := congrArg π he
        change π (chart.{u,v,w} F c.val (y,t)) = π (chart.{u,v,w} F d.val (x,s)) at hcoord
        rw [hπ,hπ] at hcoord
        exact hdc (chart_same_degree d c s t ht hcoord.symm).1
    · convert isClosed_empty using 1
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,s⟩ ⟨y,hy,he⟩
      have hcoord := congrArg π he
      change π (chart.{u,v,w} F c.val (y,t)) = π (chart.{u,v,w} F d.val (x,s)) at hcoord
      rw [hπ,hπ] at hcoord
      obtain ⟨_,hrep⟩ := chart_matches_interior hk d c s t ht hcoord.symm
      exact hkd (congrArg InteriorRepresentative.dim hrep)

private def homeomorphOfEmbeddingIntoSubtype {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {S : Set Z} (f : X → S)
    (hf : IsEmbedding (Subtype.val ∘ f)) (hs : Function.Surjective f) : X ≃ₜ S :=
  ((IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp hf).toHomeomorphOfSurjective hs

theorem interiorChartFiber : ReplacementSkeletaSpec.interiorChartFiber.{u,v,w} := by
  intro J _ F π hπ n c t ht
  let f (x : F.obj c.val.left) : {z : Total.{u,v,w} F // π z = nerveChart c.val t} :=
    ⟨chart.{u,v,w} F c.val (x,t), hπ _ c.val x t⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨k,d,x,s,hs,e⟩ := exists_interior_chart.{u,v,w} F z.val
    have h : nerveChart d.val s = nerveChart c.val t := (hπ _ d.val x s).symm.trans
      ((congrArg π e).trans z.property)
    have he := nerve_interior_injective hs ht h
    cases he
    exact ⟨x, Subtype.ext e⟩
  exact ⟨homeomorphOfEmbeddingIntoSubtype f
    (chart_fixed_embedding.{u,v,w} F hπ c t ht).isEmbedding hf, fun _ ↦ rfl⟩

private def zeroPoint : Barycentric ⦋0⦌ := default

private theorem positive_zero (t : Barycentric ⦋0⦌) : Positive t := by
  have ht : StdSimplex.single (R := ℝ) (0 : Fin 1) = t := Subsingleton.elim _ _
  rw [← ht]
  intro i
  fin_cases i
  simp

private def vertexLabel (j : J) : (nerve J).nonDegenerate 0 :=
  ⟨ComposableArrows.mk₀ j, by simp⟩

private theorem chart_zero (F : J ⥤ TopCat.{max u v w}) (j : J) (x : F.obj j) :
    chart.{u,v,w} F (vertexLabel j).val (x,zeroPoint) = homotopyColimitInclusion.{u,v,w} F j x :=
  rfl

theorem strictFiberZero : ReplacementSkeletaSpec.strictFiberZero.{u,v,w} := by
  intro J _ F G α j y
  let πF := nerveProjection.{u,v,w} F
  let πG := nerveProjection.{u,v,w} G
  have hF := nerveProjection_forgets.{u,v,w} F
  have hG := nerveProjection_forgets.{u,v,w} G
  have hn := projectionNaturality.{u,v,w} α hF hG
  let c := vertexLabel j
  let t := zeroPoint
  have ht := positive_zero t
  let f (x : StrictFiber (α.app j) y) :
      StrictFiber (homotopyColimit.{u,v,w}.map α) (homotopyColimitInclusion.{u,v,w} G j y) :=
    ⟨homotopyColimitInclusion.{u,v,w} F j x.val, by
      rw [← chart_zero.{u,v,w} F j, chart_naturality, ← chart_zero.{u,v,w} G j]
      exact congrArg (fun y : G.obj j ↦ chart.{u,v,w} G c.val (y,t)) x.property⟩
  have hsurj : Function.Surjective f := by
    intro z
    have hz : πF z.val = nerveChart c.val t := by
      rw [← hn, z.property, ← chart_zero, hG]
    obtain ⟨e,he⟩ := interiorChartFiber.{u,v,w} F hF 0 c t ht
    obtain ⟨x,hx⟩ := e.surjective ⟨z.val,hz⟩
    have hx' : chart.{u,v,w} F c.val (x,t) = z.val :=
      (he x).symm.trans (congrArg Subtype.val hx)
    have hxy : α.app j x = y := by
      apply chart_fixed_injective.{u,v,w} G c t ht
      change chart.{u,v,w} G c.val (α.app c.val.left x,t) = chart.{u,v,w} G c.val (y,t)
      rw [← chart_naturality, hx', z.property]
      rfl
    exact ⟨⟨x,hxy⟩, Subtype.ext hx'⟩
  exact ⟨homeomorphOfEmbeddingIntoSubtype f
    ((chart_fixed_embedding.{u,v,w} F hF c t ht).isEmbedding.comp IsEmbedding.subtypeVal) hsurj,
    fun _ ↦ rfl⟩

theorem strictFiberCharts : ReplacementSkeletaSpec.strictFiberCharts.{u,v,w} := by
  intro J _ F G α πF πG hF hG h k n c t ht y z hz
  let f (x : StrictFiber (α.app c.val.left) y) : StrictFiber (stageMap α h k) z :=
    ⟨⟨chart.{u,v,w} F c.val (x.val,t), by
      have hmem := z.property
      change πG z.val ∈ nerveSkeleton J k at hmem
      rw [hz,hG] at hmem
      exact (hF _ _ _ _).symm ▸ hmem⟩, by
      apply Subtype.ext
      change homotopyColimit.{u,v,w}.map α (chart.{u,v,w} F c.val (x.val,t)) = z.val
      rw [chart_naturality, x.property, hz]⟩
  have hf : Function.Surjective f := by
    intro w
    have hw : πF w.val.val = nerveChart c.val t := by
      rw [← h]
      have hw := congrArg Subtype.val w.property
      change homotopyColimit.{u,v,w}.map α w.val.val = z.val at hw
      rw [hw, hz, hG]
    obtain ⟨e,he⟩ := interiorChartFiber.{u,v,w} F hF n c t ht
    obtain ⟨x,hx⟩ := e.surjective ⟨w.val.val,hw⟩
    have hx' : chart.{u,v,w} F c.val (x,t) = w.val.val :=
      (he x).symm.trans (congrArg Subtype.val hx)
    have hxy : α.app c.val.left x = y := by
      apply chart_fixed_injective.{u,v,w} G c t ht
      change chart.{u,v,w} G c.val (α.app c.val.left x,t) = chart.{u,v,w} G c.val (y,t)
      rw [← chart_naturality, hx', ← hz]
      exact congrArg Subtype.val w.property
    exact ⟨⟨x,hxy⟩, Subtype.ext (Subtype.ext hx')⟩
  have he : IsEmbedding (Subtype.val ∘ f) := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact (chart_fixed_embedding.{u,v,w} F hF c t ht).isEmbedding.comp IsEmbedding.subtypeVal
  exact ⟨homeomorphOfEmbeddingIntoSubtype f he hf, fun _ ↦ rfl⟩

private theorem nerveSkeleton_mono (k l : ℕ) (h : k ≤ l) :
    nerveSkeleton J k ⊆ nerveSkeleton J l := by
  intro z hz
  rw [nerve_mem_skeleton_iff] at hz ⊢
  exact hz.trans h

private theorem nerveSkeleton_closed (k : ℕ) : IsClosed (nerveSkeleton J k) :=
  (KTheoryFoundations.Topology.realizationSubcomplexClosedEmbedding ((nerve J).skeleton (k+1))).isClosed_range

private theorem stage_val_closedEmbedding {F : J ⥤ TopCat.{max u v w}}
    (π : Projection.{u,v,w} F) (k : ℕ) :
    IsClosedEmbedding (fun z : stage.{u,v,w} π k ↦ z.val) :=
  ((nerveSkeleton_closed (J := J) k).preimage π.continuous).isClosedEmbedding_subtypeVal

/-- A chart lying in a specified skeletal subspace. -/
def stageChart (F : J ⥤ TopCat.{max u v w}) {π : Projection.{u,v,w} F}
    (hπ : ForgetsCoordinates.{u,v,w} π) (k : ℕ) {n : SimplexCategory}
    (c : (nerve J).obj (op n)) (hn : n.len ≤ k) :
    C(F.obj c.left × Barycentric n, stage.{u,v,w} π k) :=
  ⟨fun z ↦ ⟨chart.{u,v,w} F c z,
    (hπ n c z.1 z.2).symm ▸ nerve_chart_mem_skeleton k c z.2 hn⟩,
    (chart.{u,v,w} F c).continuous.subtype_mk _⟩

private theorem stage_continuous_iff (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π) (k : ℕ)
    {Z : Type r} [TopologicalSpace Z] (f : stage.{u,v,w} π k → Z) :
    Continuous f ↔ ∀ (d : ℕ) (hd : d ≤ k) (c : (nerve J).nonDegenerate d),
      Continuous (f ∘ stageChart.{u,v,w} F hπ k c.val hd) := by
  refine ⟨fun hf _ hd c ↦ hf.comp (stageChart.{u,v,w} F hπ k c.val hd).continuous, ?_⟩
  intro hf
  apply continuous_iff_isClosed.mpr
  intro S hS
  let B : Set (Total.{u,v,w} F) := Subtype.val '' (f ⁻¹' S)
  have hclosed : IsClosed B := by
    apply isClosed_of_skeletal_charts.{u,v,w} F hπ k
    · rintro _ ⟨z,hz,rfl⟩
      exact z.property
    · intro d hd c
      have he : chart.{u,v,w} F c.val ⁻¹' B =
          (f ∘ stageChart.{u,v,w} F hπ k c.val hd) ⁻¹' S := by
        ext z
        constructor
        · rintro ⟨y,hy,he⟩
          have hy' : y = stageChart.{u,v,w} F hπ k c.val hd z := Subtype.ext he
          change f (stageChart.{u,v,w} F hπ k c.val hd z) ∈ S
          exact hy' ▸ hy
        · intro hz
          exact ⟨stageChart.{u,v,w} F hπ k c.val hd z,hz,rfl⟩
      rw [he]
      exact hS.preimage (hf d hd c)
  have hpre : (Subtype.val : stage.{u,v,w} π k → Total.{u,v,w} F) ⁻¹' B = f ⁻¹' S :=
    preimage_image_eq _ Subtype.val_injective
  rw [← hpre]
  exact hclosed.preimage continuous_subtype_val

theorem stageZero : ReplacementSkeletaSpec.stageZero.{u,v,w} := by
  intro J _ F π hπ
  let f (p : Σ j : J, F.obj j) :=
    stageChart.{u,v,w} F hπ 0 (vertexLabel p.1).val le_rfl (p.2,zeroPoint)
  have hf : Continuous f := continuous_sigma fun j ↦
    (stageChart.{u,v,w} F hπ 0 (vertexLabel j).val le_rfl).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨n,c,x,t,ht,hz⟩ := exists_interior_chart.{u,v,w} F z.val
    have hn : n ≤ 0 := (nerve_interior_mem_skeleton_iff 0 c t ht).mp (by
      have h := z.property
      change π z.val ∈ nerveSkeleton J 0 at h
      rwa [← hz, hπ] at h)
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    obtain ⟨j,hj⟩ := (nerveEquiv (C := J)).symm.surjective c.val
    have hc : vertexLabel j = c := Subtype.ext hj
    subst c
    obtain rfl : t = zeroPoint := Subsingleton.elim _ _
    exact ⟨⟨_,x⟩, Subtype.ext hz⟩
  have hinj : Function.Injective f := by
    rintro ⟨j,x⟩ ⟨j',x'⟩ he
    have hval := congrArg Subtype.val he
    have hn := congrArg π hval
    change π (chart.{u,v,w} F (vertexLabel j).val (x,zeroPoint)) =
      π (chart.{u,v,w} F (vertexLabel j').val (x',zeroPoint)) at hn
    rw [hπ,hπ] at hn
    have hc := (chart_same_degree _ _ _ _ (positive_zero zeroPoint) hn).1
    obtain rfl : j = j' := congrArg (fun c : (nerve J).nonDegenerate 0 ↦ c.val.left) hc
    exact congrArg (Sigma.mk j) (chart_fixed_injective.{u,v,w} F _ _ (positive_zero zeroPoint) hval)
  let e := Equiv.ofBijective f ⟨hinj,hsurj⟩
  have he : Continuous e.symm := by
    apply (stage_continuous_iff.{u,v,w} F hπ 0 _).mpr
    intro d hd c
    obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
    obtain ⟨j,hj⟩ := (nerveEquiv (C := J)).symm.surjective c.val
    have hc : vertexLabel j = c := Subtype.ext hj
    subst c
    have eq : (⇑e.symm ∘ stageChart.{u,v,w} F hπ 0 (vertexLabel j).val hd) =
        fun p ↦ (⟨j,p.1⟩ : Σ j : J, F.obj j) := by
      funext ⟨x,t⟩
      rw [show t = zeroPoint from Subsingleton.elim _ _]
      exact e.symm_apply_apply ⟨_,x⟩
    rw [eq]
    exact continuous_sigmaMk.comp continuous_fst
  exact ⟨⟨e,hf,he⟩, fun _ _ ↦ rfl⟩

/-- The inclusion of a skeletal subspace into the next. -/
def nextStage {F : J ⥤ TopCat.{max u v w}} (π : Projection.{u,v,w} F) (n : ℕ) :
    stage.{u,v,w} π n ⟶ stage.{u,v,w} π (n + 1) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.val, nerveSkeleton_mono n (n+1) (Nat.le_succ _) z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem nextStage_injective {F : J ⥤ TopCat.{max u v w}}
    (π : Projection.{u,v,w} F) (n : ℕ) :
    Function.Injective (nextStage.{u,v,w} π n) := by
  intro x y h
  have hval := congrArg (fun z : stage.{u,v,w} π (n+1) ↦ z.val) h
  apply (stage_val_closedEmbedding.{u,v,w} π n).injective
  exact hval

/-- The coproduct of the degree-specific simplex charts. -/
def newCells (F : J ⥤ TopCat.{max u v w}) {π : Projection.{u,v,w} F}
    (hπ : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    TopCat.of (Pieces.{u,v,w} F (n+1)) ⟶ stage.{u,v,w} π (n+1) :=
  TopCat.ofHom ⟨fun z ↦ stageChart.{u,v,w} F hπ (n+1) z.1.val le_rfl z.2,
    continuous_sigma fun c ↦ (stageChart.{u,v,w} F hπ (n+1) c.val le_rfl).continuous⟩

/-- The boundary charts with codomain restricted to the preceding skeleton. -/
def attachingMap (F : J ⥤ TopCat.{max u v w}) {π : Projection.{u,v,w} F}
    (hπ : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    TopCat.of (Boundaries.{u,v,w} F (n+1)) ⟶ stage.{u,v,w} π n :=
  TopCat.ofHom ⟨fun z ↦ ⟨chart.{u,v,w} F z.1.val (z.2.1,z.2.2.val),
    (hπ _ _ _ _).symm ▸ nerve_boundary_mem_skeleton n z.1.val z.2.2.val z.2.2.property⟩,
    continuous_sigma fun c ↦ ((chart.{u,v,w} F c.val).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

private theorem attachmentPushoutTypes {A B C D : Type r}
    (t : A → B) (l : A → C) (r : B → D) (b : C → D)
    (comm : ∀ x, r (t x) = b (l x))
    (hr : Function.Injective r) (hl : Function.Injective l)
    (hcover : ∀ z, z ∈ range r ∪ range b)
    (hpull : ∀ x y, r x = b y → ∃ a, t a = x ∧ l a = y)
    (hnew : ∀ x y, x ∉ range l → y ∉ range l → b x = b y → x = y) :
    IsPushout (TypeCat.ofHom t) (TypeCat.ofHom l) (TypeCat.ofHom r) (TypeCat.ofHom b) := by
  letI : Mono (TypeCat.ofHom r) := (CategoryTheory.mono_iff_injective _).mpr hr
  apply Types.isPushout_of_isPullback_of_mono'
  · exact (Types.isPullback_iff _ _ _ _).mpr
      ⟨ConcreteCategory.hom_ext _ _ comm, fun _ _ h ↦ hl h.2, hpull⟩
  · exact Set.eq_univ_of_forall hcover
  · exact hnew

set_option maxHeartbeats 500000 in
private theorem skeletalSquare_types (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    IsPushout ((forget TopCat).map (attachingMap.{u,v,w} F hπ n))
      ((forget TopCat).map (boundaryInclusion.{u,v,w} F (n+1)))
      ((forget TopCat).map (nextStage.{u,v,w} π n))
      ((forget TopCat).map (newCells.{u,v,w} F hπ n)) := by
  let l (z : Boundaries.{u,v,w} F (n+1)) : Pieces.{u,v,w} F (n+1) :=
    ⟨z.1,(z.2.1,z.2.2.val)⟩
  let t (z : Boundaries.{u,v,w} F (n+1)) : stage.{u,v,w} π n :=
    attachingMap.{u,v,w} F hπ n z
  let b (z : Pieces.{u,v,w} F (n+1)) : stage.{u,v,w} π (n+1) :=
    newCells.{u,v,w} F hπ n z
  let r (z : stage.{u,v,w} π n) : stage.{u,v,w} π (n+1) :=
    nextStage.{u,v,w} π n z
  change IsPushout (TypeCat.ofHom t) (TypeCat.ofHom l) (TypeCat.ofHom r) (TypeCat.ofHom b)
  apply attachmentPushoutTypes t l r b
  · intro z
    rfl
  · exact nextStage_injective.{u,v,w} π n
  · rintro ⟨c,x,s⟩ ⟨d,y,t⟩ h
    change (⟨c,(x,s.val)⟩ : Pieces.{u,v,w} F (n+1)) = ⟨d,(y,t.val)⟩ at h
    obtain rfl : c = d := congrArg Sigma.fst h
    obtain hp := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk c) (Prod.ext
      (congrArg (fun z : F.obj c.val.left × Barycentric ⦋n+1⦌ ↦ z.1) hp)
      (Subtype.ext (congrArg Prod.snd hp)))
  · intro z
    obtain ⟨d,c,x,s,hs,hz⟩ := exists_interior_chart.{u,v,w} F z.val
    have hp := z.property
    change π z.val ∈ nerveSkeleton J (n+1) at hp
    rw [← hz,hπ] at hp
    have hd := (nerve_interior_mem_skeleton_iff (n+1) c s hs).mp hp
    rcases Nat.lt_or_eq_of_le hd with hlt | rfl
    · have hp' : π z.val ∈ nerveSkeleton J n := by
        rw [← hz,hπ]
        exact (nerve_interior_mem_skeleton_iff n c s hs).mpr (Nat.lt_succ_iff.mp hlt)
      exact Or.inl ⟨⟨z.val,hp'⟩, Subtype.ext rfl⟩
    · exact Or.inr ⟨⟨c,(x,s)⟩, Subtype.ext hz⟩
  · intro z p h
    have hv := congrArg Subtype.val h
    have hb : ¬ Positive p.2.2 := by
      intro hp
      have hz := z.property
      change π z.val ∈ nerveSkeleton J n at hz
      change z.val = chart.{u,v,w} F p.1.val p.2 at hv
      rw [hv,hπ] at hz
      exact Nat.not_succ_le_self n ((nerve_interior_mem_skeleton_iff n _ _ hp).mp hz)
    exact ⟨⟨p.1,(p.2.1,⟨p.2.2,hb⟩)⟩,Subtype.ext hv.symm,rfl⟩
  · rintro ⟨c,x,s⟩ ⟨d,y,t⟩ hs ht he
    have hs' : Positive s := by
      by_contra h
      exact hs ⟨⟨c,(x,⟨s,h⟩)⟩,rfl⟩
    have ht' : Positive t := by
      by_contra h
      exact ht ⟨⟨d,(y,⟨t,h⟩)⟩,rfl⟩
    have hv := congrArg Subtype.val he
    change chart.{u,v,w} F c.val (x,s) = chart.{u,v,w} F d.val (y,t) at hv
    have hp := congrArg π hv
    rw [hπ,hπ] at hp
    obtain ⟨hc,hts⟩ := chart_same_degree c d s t ht' hp
    subst d
    subst t
    have hxy := chart_fixed_injective.{u,v,w} F c s hs' hv
    exact congrArg (fun w ↦ (⟨c,(w,s)⟩ : Pieces.{u,v,w} F (n+1))) hxy

/-- The canonical attachment square in topological spaces. -/
theorem skeletalSquare_top (F : J ⥤ TopCat.{max u v w})
    {π : Projection.{u,v,w} F} (hπ : ForgetsCoordinates.{u,v,w} π) (n : ℕ) :
    IsPushout (boundaryInclusion.{u,v,w} F (n+1)) (attachingMap.{u,v,w} F hπ n)
      (newCells.{u,v,w} F hπ n) (nextStage.{u,v,w} π n) := by
  let t := boundaryInclusion.{u,v,w} F (n+1)
  let l := attachingMap.{u,v,w} F hπ n
  let r := newCells.{u,v,w} F hπ n
  let b := nextStage.{u,v,w} π n
  change IsPushout t l r b
  let U := forget TopCat
  have H := (skeletalSquare_types.{u,v,w} F hπ n).flip
  have w : t ≫ r = l ≫ b := by ext z : 1; rfl
  have condition (s : PushoutCocone t l) :
      U.map t ≫ U.map s.inl = U.map l ≫ U.map s.inr := by
    rw [← U.map_comp, ← U.map_comp, s.condition]
  let d (s : PushoutCocone t l) := H.desc (U.map s.inl) (U.map s.inr) (condition s)
  have dr (s : PushoutCocone t l) (z : Pieces.{u,v,w} F (n+1)) : d s (r z) = s.inl z :=
    ConcreteCategory.congr_hom (H.inl_desc (U.map s.inl) (U.map s.inr) (condition s)) z
  have db (s : PushoutCocone t l) (z : stage.{u,v,w} π n) : d s (b z) = s.inr z :=
    ConcreteCategory.congr_hom (H.inr_desc (U.map s.inl) (U.map s.inr) (condition s)) z
  have dc (s : PushoutCocone t l) : Continuous (fun z : stage.{u,v,w} π (n+1) ↦ d s z) := by
    apply (stage_continuous_iff.{u,v,w} F hπ (n+1) _).mpr
    intro k hk c
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have eq : ((fun z : stage.{u,v,w} π (n+1) ↦ d s z) ∘
          stageChart.{u,v,w} F hπ (n+1) c.val hk) =
          (s.inr ∘ stageChart.{u,v,w} F hπ n c.val hk') :=
        funext fun z ↦ db s (stageChart.{u,v,w} F hπ n c.val hk' z)
      rw [eq]
      exact s.inr.hom.continuous.comp (stageChart.{u,v,w} F hπ n c.val hk').continuous
    · have eq : ((fun z : stage.{u,v,w} π (n+1) ↦ d s z) ∘
          stageChart.{u,v,w} F hπ (n+1) c.val hk) = (s.inl ∘ Sigma.mk c) :=
        funext fun z ↦ dr s ⟨c,z⟩
      rw [eq]
      exact s.inl.hom.continuous.comp continuous_sigmaMk
  refine IsPushout.of_isColimit' (w := ⟨w⟩) (PushoutCocone.IsColimit.mk w
    (fun s ↦ TopCat.ofHom ⟨fun z ↦ d s z,dc s⟩) ?_ ?_ ?_)
  · intro s
    ext z : 1
    exact dr s z
  · intro s
    ext z : 1
    exact db s z
  · intro s g hg₁ hg₂
    apply U.map_injective
    apply H.hom_ext
    · exact (congrArg (fun h ↦ U.map h) hg₁).trans
        (H.inl_desc (U.map s.inl) (U.map s.inr) (condition s)).symm
    · exact (congrArg (fun h ↦ U.map h) hg₂).trans
        (H.inr_desc (U.map s.inl) (U.map s.inr) (condition s)).symm

theorem skeletalPushout : ReplacementSkeletaSpec.skeletalPushout.{u,v,w} := by
  intro J _ F π hπ n
  exact ⟨attachingMap.{u,v,w} F hπ n,newCells.{u,v,w} F hπ n,nextStage.{u,v,w} π n,
    fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun c x _ a s _ ↦ (chart_operator.{u,v,w} F a c.val x s).symm,
    skeletalSquare_top.{u,v,w} F hπ n⟩

theorem skeletalNaturality : ReplacementSkeletaSpec.skeletalNaturality.{u,v,w} := by
  intro J _ F G α πF πG h n attachF attachG addF addG inF inG hAF hAG hCF hCG hiF hiG
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext x : 1
    apply Subtype.ext
    change homotopyColimit.{u,v,w}.map α (attachF x).val =
      (attachG (boundariesMap.{u,v,w} α (n+1) x)).val
    rw [hAF, hAG, chart_naturality]
    rfl
  · ext x : 1
    apply Subtype.ext
    change homotopyColimit.{u,v,w}.map α (addF x).val =
      (addG (piecesMap.{u,v,w} α (n+1) x)).val
    rw [hCF, hCG, chart_naturality]
    rfl
  · ext x : 1
    apply Subtype.ext
    change homotopyColimit.{u,v,w}.map α (inF x).val = (inG (stageMap α h n x)).val
    rw [hiF, hiG]
    rfl

private theorem stage_cast_continuous (F : J ⥤ TopCat.{max u v w}) {i j : J} (e : i = j) :
    Continuous (cast (congrArg (fun j ↦ (F.obj j : Type _)) e)) := by
  subst j
  exact continuous_id

private theorem stage_cast_natural {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)
    {i j : J} (e : i = j) (x : F.obj i) :
    α.app j (cast (congrArg (fun j ↦ (F.obj j : Type _)) e) x) =
      cast (congrArg (fun j ↦ (G.obj j : Type _)) e) (α.app i x) := by
  subst j
  rfl

theorem boundaryStrictFiberTransport : ReplacementSkeletaSpec.boundaryStrictFiberTransport.{u,v,w} := by
  intro J _ F G α πF πG hF hG hπ n c m a _ s hs hb k b _ d hd y
  let e : ((nerve J).map a.op c.val).left = d.val.left :=
    (congrArg ComposableArrows.left hd).trans (epi_left b d.val)
  let xF (x : F.obj c.val.left) : F.obj d.val.left :=
    cast (congrArg (fun j ↦ (F.obj j : Type _)) e) (F.map (initialArrow a.op c.val) x)
  let y' : G.obj d.val.left :=
    cast (congrArg (fun j ↦ (G.obj j : Type _)) e) (G.map (initialArrow a.op c.val) y)
  let z : stage.{u,v,w} πG n := attachingMap.{u,v,w} G hG n ⟨c,(y,⟨s.map a,hb⟩)⟩
  have hz : z.val = chart.{u,v,w} G d.val (y',s.map b) :=
    chart_normalize.{u,v,w} a b c.val d.val hd G y s
  obtain ⟨homeo,hh⟩ := strictFiberCharts.{u,v,w} α hF hG hπ n k d (s.map b)
    (positive_map_of_epi b hs) y' z hz
  let P := StrictFiber (boundaryProductMap.{u,v,w} α c.val.left ⦋n+1⦌)
    (y, (⟨s.map a,hb⟩ : Boundary ⦋n+1⦌))
  have hfib (x : P) : α.app c.val.left x.val.1 = y :=
    congrArg Prod.fst x.property
  have hcoord (x : P) : x.val.2.val = s.map a :=
    congrArg Subtype.val (congrArg Prod.snd x.property)
  have hx (x : P) : α.app d.val.left (xF x.val.1) = y' := by
    unfold xF y'
    rw [stage_cast_natural.{u,v,w} α e]
    apply congrArg (cast (congrArg (fun j ↦ (G.obj j : Type _)) e))
    exact (ConcreteCategory.congr_hom (α.naturality (initialArrow a.op c.val)) x.val.1).trans
      (congrArg (fun x ↦ G.map (initialArrow a.op c.val) x) (hfib x))
  let transport : C(P, StrictFiber (α.app d.val.left) y') :=
    ⟨fun x ↦ ⟨xF x.val.1,hx x⟩, ((stage_cast_continuous.{u,v,w} F e).comp
      ((F.map (initialArrow a.op c.val)).hom.continuous.comp
        (continuous_fst.comp continuous_subtype_val))).subtype_mk _⟩
  refine ⟨e,z,rfl,homeo,transport,hh,fun _ ↦ rfl,?_⟩
  intro x
  rw [hh, hcoord x]
  exact (chart_normalize.{u,v,w} a b c.val d.val hd F x.val.1 s).symm

end KTheoryFoundations.ReplacementSkeleta
