import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal

noncomputable section
namespace Geo0702

abbrev MarkedLift := @Specs.Geo0702.Spin.Lifts.MarkedLift
abbrev extensionAction := @Specs.Geo0702.Spin.Lifts.extensionAction
abbrev extensionRepresentation := @Specs.Geo0702.Spin.Lifts.extensionRepresentation
abbrev extensionMap := @Specs.Geo0702.Spin.Lifts.extensionMap
abbrev MarkedIso := @Specs.Geo0702.Spin.Lifts.MarkedIso
abbrev pullbackLift := @Specs.Geo0702.Spin.Lifts.pullbackLift
abbrev changeMarking := @Specs.Geo0702.Spin.Lifts.changeMarking
abbrev JointMarkedLift := @Specs.Geo0702.Spin.Lifts.JointMarkedLift
abbrev SmoothMarkedLift := @Specs.Geo0702.Spin.Lifts.SmoothMarkedLift
abbrev SmoothMarkedLift.toMarkedLift := @Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift
abbrev SmoothJointMarkedLift := @Specs.Geo0702.Spin.Lifts.SmoothJointMarkedLift
abbrev SmoothMarkedIso := @Specs.Geo0702.Spin.Lifts.SmoothMarkedIso
abbrev smoothChangeMarking := @Specs.Geo0702.Spin.Lifts.smoothChangeMarking
abbrev SmoothMarkedPullback := @Specs.Geo0702.Spin.Lifts.SmoothMarkedPullback
abbrev SmoothMarkedPullback.lift := @Specs.Geo0702.Spin.Lifts.SmoothMarkedPullback.lift
abbrev LiftObject := @Specs.Geo0702.Spin.Lifts.LiftObject
abbrev MarkedIsoClass := @Specs.Geo0702.Spin.Lifts.MarkedIsoClass
abbrev SmoothLiftObject := @Specs.Geo0702.Spin.Lifts.SmoothLiftObject
abbrev SmoothMarkedIsoClass := @Specs.Geo0702.Spin.Lifts.SmoothMarkedIsoClass

open Set

section Extension

universe u

variable {G H Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]

private theorem chart_action_eq {A : PrincipalBundle G Y Q}
    (c : PrincipalChart A.proj A.action) (q q' : A.proj ⁻¹' c.baseSet)
    (h : A.proj q.val = A.proj q'.val) (g : G)
    (hg : (c.trivialization q).2 * g = (c.trivialization q').2) :
    A.action.act q.val g = q'.val := by
  have hm : A.proj (A.action.act q.val g) ∈ c.baseSet := by
    rw [A.proj_act]
    exact q.property
  apply congrArg Subtype.val
    (c.trivialization.injective (a₁ := ⟨A.action.act q.val g, hm⟩) (a₂ := q') ?_)
  apply Prod.ext
  · exact Subtype.ext ((c.over_base _).trans
      ((A.proj_act _ _).trans (h.trans (c.over_base q').symm)))
  · exact (c.equivariant q g hm).trans hg

private theorem exists_act_eq {A : PrincipalBundle G Y Q} (q q' : Q)
    (h : A.proj q = A.proj q') : ∃ g, A.action.act q g = q' := by
  obtain ⟨c, _, hq⟩ := A.covers (A.proj q)
  let a : A.proj ⁻¹' c.baseSet := ⟨q, hq⟩
  let b : A.proj ⁻¹' c.baseSet := ⟨q', by change A.proj q' ∈ c.baseSet; rw [← h]; exact hq⟩
  exact ⟨(c.trivialization a).2⁻¹ * (c.trivialization b).2,
    chart_action_eq c a b h _ (by group)⟩

private theorem act_injective (A : PrincipalBundle G Y Q) (q : Q) :
    Function.Injective (A.action.act q) := by
  obtain ⟨c, _, hq⟩ := A.covers (A.proj q)
  intro g k hgk
  have hmem (x : G) : A.proj (A.action.act q x) ∈ c.baseSet := by rwa [A.proj_act]
  have he := congrArg (fun p : A.proj ⁻¹' c.baseSet => (c.trivialization p).2)
    (Subtype.ext hgk : (⟨A.action.act q g, hmem g⟩ : A.proj ⁻¹' c.baseSet) = ⟨_, hmem k⟩)
  exact mul_left_cancel ((c.equivariant ⟨q, hq⟩ g (hmem g)).symm.trans
    (he.trans (c.equivariant ⟨q, hq⟩ k (hmem k))))

variable {κ : G →* H} {P₀ : PrincipalBundle H Y P} (L : MarkedLift κ P₀ Q)

private theorem extensionMap_injective : Function.Injective (extensionMap L) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b (h : P₀.action.act (L.mark a.1) a.2 = P₀.action.act (L.mark b.1) b.2)
  have hb : L.bundle.proj a.1 = L.bundle.proj b.1 := by
    simpa only [P₀.proj_act, L.over_base] using congrArg P₀.proj h
  obtain ⟨g, hg⟩ := exists_act_eq a.1 b.1 hb
  have hv : a.2 = κ g * b.2 := by
    apply act_injective P₀ (L.mark a.1)
    rwa [← P₀.action.act_mul, ← L.equivariant, hg]
  apply Quotient.sound
  refine ⟨g, hg.symm, ?_⟩
  change b.2 = κ g⁻¹ * a.2
  rw [hv, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem extensionMap_surjective : Function.Surjective (extensionMap L) := by
  intro p
  obtain ⟨c, _, hp⟩ := L.bundle.covers (P₀.proj p)
  let q := c.section ⟨P₀.proj p, hp⟩
  obtain ⟨h, hh⟩ := exists_act_eq (L.mark q) p ((L.over_base q).trans (c.section_proj _))
  exact ⟨associatedMk L.bundle (extensionAction κ) q h, hh⟩

private theorem continuous_extensionMap : Continuous (extensionMap L) :=
  (P₀.continuous_action.comp
    ((L.continuous_mark.comp continuous_fst).prodMk continuous_snd)).quotient_lift _

/-- Extending the group of a marked lift gives the marked target via
`[q,h] ↦ j(q)h`. -/
theorem extensionHomeomorph : Specs.Geo0702.Spin.Lifts.extensionHomeomorphType := by
  intro G H Y P Q _ _ _ _ _ _ _ κ P₀ L
  let e := Equiv.ofBijective (extensionMap L)
    ⟨extensionMap_injective L, extensionMap_surjective L⟩
  have he : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    obtain ⟨c, _, hc⟩ := L.bundle.covers (P₀.proj p)
    obtain ⟨d, _, hd⟩ := P₀.covers (P₀.proj p)
    let U := P₀.proj ⁻¹' (c.baseSet ∩ d.baseSet)
    have hU : IsOpen U := (c.isOpen_baseSet.inter d.isOpen_baseSet).preimage P₀.continuous_proj
    have hp : p ∈ U := ⟨hc, hd⟩
    let s (v : U) : Q := c.section ⟨P₀.proj v.val, v.property.1⟩
    have hs : Continuous s :=
      continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
        (((P₀.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const))
    let a (v : U) : P₀.proj ⁻¹' d.baseSet := ⟨L.mark (s v), by
      change P₀.proj (L.mark (s v)) ∈ d.baseSet
      rw [L.over_base, c.section_proj]
      exact v.property.2⟩
    let b (v : U) : P₀.proj ⁻¹' d.baseSet := ⟨v.val, v.property.2⟩
    have ha : Continuous a := (L.continuous_mark.comp hs).subtype_mk _
    have hb : Continuous b := continuous_subtype_val.subtype_mk _
    let k (v : U) := (d.trivialization (a v)).2⁻¹ * (d.trivialization (b v)).2
    let φ (v : U) := associatedMk L.bundle (extensionAction κ) (s v) (k v)
    let := P₀.group_topology
    have hk : Continuous k :=
      ((continuous_snd.comp (d.trivialization.continuous.comp ha)).inv).mul
        (continuous_snd.comp (d.trivialization.continuous.comp hb))
    have hφ : Continuous φ := continuous_quotient_mk'.comp (hs.prodMk hk)
    have hφe (v : U) : φ v = e.symm v.val := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact chart_action_eq d (a v) (b v)
        ((L.over_base _).trans (c.section_proj _)) (k v) (by dsimp [k]; group)
    exact (continuousOn_iff_continuous_domRestrict.mpr (hφ.congr hφe) p hp).continuousAt
      (hU.mem_nhds hp)
  let E : AssociatedTotal L.bundle (extensionAction κ) ≃ₜ P :=
    ⟨e, continuous_extensionMap L, he⟩
  refine ⟨E, fun _ _ => rfl, ?_, ?_⟩
  · intro z
    refine Quotient.inductionOn z ?_
    intro v
    exact (P₀.proj_act _ _).trans (L.over_base v.1)
  · exact fun q h k => (P₀.action.act_mul (L.mark q) h k).symm

end Extension

section SmoothPullback

open _root_.SmoothManifolds (ModelKind manifoldContDiff_comp exists_openSubset_smoothManifold
  openSubsetAtlas_isContDiffAtlas manifoldContDiffAt_iff_oneChart
  localCoordinateExtension_open_subtype_iff differential_pair differential_product subset_maximalExtension
  transportAtlas_isContDiffAtlas maximalExtension_isMaximal manifoldContDiff_maximalExtension_iff transportAtlas_maps)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData
open scoped Topology

private theorem smoothComp
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m l : ℕ} {a b c : ModelKind}
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y} {V : SmoothManifold l c Z}
    {f : X → Y} {g : Y → Z}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T V g) :
    IsSmoothMap S V (g ∘ f) :=
  manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hf hg

private theorem open_incl_smooth
    {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ModelKind}
    (S : SmoothManifold n a X) (U : Set X) (hU : IsOpen U) :
    IsSmoothMap (openManifold S U hU) S Subtype.val :=
  (exists_openSubset_smoothManifold S U hU).choose_spec.2.2

private theorem smooth_into_open
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {a b : ModelKind} {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    {V : Set Y} (hV : IsOpen V) (f : X → V)
    (hf : IsSmoothMap S T (fun x => (f x).val)) :
    IsSmoothMap S (openManifold T V hV) f := by
  let T' := openManifold T V hV
  intro x
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d, hd, hxd⟩ := T.smoothStructure.property.1.1 (f x).val
  let d' := d.subtypeRestr (s := ⟨V, hV⟩) ⟨f x⟩
  have hd' : d' ∈ T'.smoothStructure.val := by
    change d' ∈ (exists_openSubset_smoothManifold T V hV).choose.smoothStructure.val
    rw [(exists_openSubset_smoothManifold T V hV).choose_spec.2.1]
    exact subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1 _ _) ⟨_, d, hd, rfl⟩
  exact (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T'.smoothStructure.property.1 f x).mpr
    ⟨tendsto_subtype_rng.mpr (hf x).1, e, he, d', hd', hxe,
      by simpa [d'] using hxd, (hf x).2 e he d hd hxe hxd⟩

private theorem smooth_on_open
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {a b : ModelKind} {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    {U : Set X} (hU : IsOpen U) (f : X → Y)
    (hf : IsSmoothMap (openManifold S U hU) T (fun x => f x.val)) :
    ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f U := by
  let S' := openManifold S U hU
  intro x hx
  let z : U := ⟨x, hx⟩
  refine ⟨hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp (hf z).1, ?_⟩
  intro e he d hd hxe hxd
  let e' := e.subtypeRestr (s := ⟨U, hU⟩) ⟨z⟩
  have he' : e' ∈ S'.smoothStructure.val := by
    change e' ∈ (exists_openSubset_smoothManifold S U hU).choose.smoothStructure.val
    rw [(exists_openSubset_smoothManifold S U hU).choose_spec.2.1]
    exact subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ _) ⟨_, e, he, rfl⟩
  exact (localCoordinateExtension_open_subtype_iff hU
    (fun y => (e y).val) (fun y => (d (f y)).val) z).mp
    ((hf z).2 e' he' d hd (by simpa [e', z] using hxe) hxd)

variable {G H Y P Q N : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace N]
  {n d r m : ℕ} {a b : ModelKind} {S : SmoothManifold n a Y} {T : SmoothManifold m b N}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}

/-- The canonical map of fibre products is smooth for the smooth pullback bundles. -/
theorem smoothPullbackMark_smooth (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (f : N → Y) (hf : Continuous f)
    (p : SmoothPrincipalPullback Pₛ T f hf) (q : SmoothPrincipalPullback L.bundle T f hf) :
    IsSmoothMap q.bundle.totalManifold p.bundle.totalManifold
      (pullbackLift (SmoothMarkedLift.toMarkedLift L) f hf).mark := by
  let F := (pullbackLift (SmoothMarkedLift.toMarkedLift L) f hf).mark
  let B := L.bundle.toPrincipalBundle
  let A := Pₛ.toPrincipalBundle
  have hbase : IsSmoothMap q.bundle.totalManifold T (fun z => z.val.1) := by
    have he : q.bundle.toPrincipalBundle.proj = fun z => z.val.1 :=
      congrArg Specs.Geo0702.Core.Principal.PrincipalBundle.proj q.underlying
    simpa only [he] using q.bundle.smooth_proj
  have hmark : IsSmoothMap q.bundle.totalManifold Pₛ.totalManifold
      (fun z => L.mark z.val.2) :=
    smoothComp q.smooth_totalMap L.smooth_mark
  intro z
  obtain ⟨c, hc, hz⟩ := A.covers (f z.val.1)
  let c' := pullbackChart A f hf c
  have hpc : c' ∈ (pullback A f hf).charts := ⟨c, hc, rfl⟩
  have hcharts := p.bundle.smooth_charts
  rw [p.underlying] at hcharts
  obtain ⟨pProd, _, hpcInv⟩ := hcharts c' hpc
  obtain ⟨oProd, ho, _⟩ := Pₛ.smooth_charts c hc
  let U : Set (PullbackTotal B f) := {w | f w.val.1 ∈ c.baseSet}
  have hU : IsOpen U := c.isOpen_baseSet.preimage
    (hf.comp (continuous_fst.comp continuous_subtype_val))
  have hzU : z ∈ U := hz
  let X := openManifold q.bundle.totalManifold U hU
  let x (w : U) : c'.baseSet := ⟨w.val.val.1, w.property⟩
  let j (w : U) : A.proj ⁻¹' c.baseSet := ⟨L.mark w.val.val.2, by
    change A.proj (L.mark w.val.val.2) ∈ c.baseSet
    rw [L.over_base, ← w.val.property]
    exact w.property⟩
  have hxb : IsSmoothMap X T (fun w : U => w.val.val.1) :=
    smoothComp (g := fun w : PullbackTotal B f => w.val.1)
      (open_incl_smooth q.bundle.totalManifold U hU) hbase
  have hjb : IsSmoothMap X Pₛ.totalManifold (fun w : U => L.mark w.val.val.2) :=
    smoothComp (g := fun w : PullbackTotal B f => L.mark w.val.2)
      (open_incl_smooth q.bundle.totalManifold U hU) hmark
  have hx := smooth_into_open c'.isOpen_baseSet x hxb
  have hj := smooth_into_open (c.isOpen_baseSet.preimage A.continuous_proj) j hjb
  have hcoord := smoothComp (smoothComp hj ho)
    (differential_product _ _ oProd.coordinates oProd.manifold oProd.atlas_eq).2.1
  let coord (w : U) := (x w, (c.trivialization (j w)).2)
  have hcoordPair : IsSmoothMap X pProd.manifold coord :=
    (differential_pair _ _ X pProd.coordinates pProd.manifold pProd.atlas_eq _ _ hx hcoord).1
  have hloc := smoothComp (smoothComp hcoordPair hpcInv)
    (open_incl_smooth p.bundle.totalManifold _ _)
  have hF : IsSmoothMap X p.bundle.totalManifold (fun w => F w.val) := by
    convert hloc using 1
    funext w
    have hw : F w.val ∈ (pullback A f hf).proj ⁻¹' c'.baseSet := w.property
    exact congrArg Subtype.val (c'.trivialization.symm_apply_apply ⟨F w.val, hw⟩).symm
  exact smooth_on_open hU F hF z hzU

def smoothPullbackLift (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (f : N → Y) (hf : Continuous f)
    (p : SmoothPrincipalPullback Pₛ T f hf) (q : SmoothPrincipalPullback L.bundle T f hf) :
    SmoothMarkedLift κ p.bundle LG GG (PullbackTotal L.bundle.toPrincipalBundle f) :=
  SmoothMarkedPullback.lift
    ({ q := q, smooth_mark := smoothPullbackMark_smooth L f hf p q } :
      SmoothMarkedPullback L f hf p)

private def transportSmoothManifold
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {a : ModelKind} (S : SmoothManifold n a X) (e : X ≃ₜ Y) :
    SmoothManifold n a Y where
  topologicalManifold :=
    { hausdorff := by
        let := S.topologicalManifold.hausdorff
        exact e.symm.isEmbedding.t2Space
      secondCountable := by
        let := S.topologicalManifold.secondCountable
        exact e.symm.secondCountableTopology
      atlas := transportAtlas e S.smoothStructure.val
      covers := (transportAtlas_isContDiffAtlas _ _ e S.smoothStructure.property.1).1 }
  smoothStructure := ⟨_, maximalExtension_isMaximal
    (transportAtlas_isContDiffAtlas _ _ e S.smoothStructure.property.1)⟩

/-- The marking identifies the smooth balanced quotient with the target bundle. -/
theorem smoothExtension (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (Z : PrincipalProduct (c := productKind (n + d) (productKind n a d .euclidean) r .euclidean)
      L.bundle.totalManifold LH) : Specs.Geo0702.Spin.Lifts.smoothExtensionProp L Z := by
  let B := L.bundle.toPrincipalBundle
  let A := Pₛ.toPrincipalBundle
  let X := AssociatedTotal B (extensionAction κ)
  let mk (z : Q × H) : X := associatedMk B (extensionAction κ) z.1 z.2
  obtain ⟨e, he, heBase, heAct⟩ := extensionHomeomorph (SmoothMarkedLift.toMarkedLift L)
  have hEq (z : X) : e z = extensionMap (SmoothMarkedLift.toMarkedLift L) z :=
    Quotient.inductionOn z (fun x => he x.1 x.2)
  let T := transportSmoothManifold Pₛ.totalManifold e.symm
  let C := Pₛ.totalManifold.smoothStructure.val
  let C' := transportAtlas e.symm C
  have hC := Pₛ.totalManifold.smoothStructure.property.1
  have hC' := transportAtlas_isContDiffAtlas (⊤ : ℕ∞) C e.symm hC
  have hmax : maximalExtension (⊤ : ℕ∞) C = C :=
    Pₛ.totalManifold.smoothStructure.property.2 _
      (maximalExtension_isMaximal hC).1 (subset_maximalExtension hC)
  obtain ⟨heInv, heSmooth⟩ := transportAtlas_maps (⊤ : ℕ∞) C e.symm hC
  have heInv' : IsSmoothMap Pₛ.totalManifold T e.symm := by
    change ManifoldSmooth C (maximalExtension (⊤ : ℕ∞) C') e.symm
    rw [← hmax]
    exact (manifoldContDiff_maximalExtension_iff _ C C' hC hC' _).mpr heInv
  have heSmooth' : IsSmoothMap T Pₛ.totalManifold e := by
    change ManifoldSmooth (maximalExtension (⊤ : ℕ∞) C') C e
    rw [← hmax]
    exact (manifoldContDiff_maximalExtension_iff _ C' C hC' hC _).mpr heSmooth
  obtain ⟨hfst, hsnd, _⟩ := differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq
  have hmarked : IsSmoothMap Z.manifold Pₛ.totalManifold (fun w : Q × H => L.mark w.1) :=
    smoothComp hfst L.smooth_mark
  have hpair := (differential_pair _ _ Z.manifold Pₛ.actionProduct.coordinates
    Pₛ.actionProduct.manifold Pₛ.actionProduct.atlas_eq _ _ hmarked hsnd).1
  have hact : IsSmoothMap Z.manifold Pₛ.totalManifold
      (fun w : Q × H => A.action.act (L.mark w.1) w.2) :=
    smoothComp hpair Pₛ.smooth_action
  have hmk : IsSmoothMap Z.manifold T mk := by
    have hm : mk = e.symm ∘ (fun w : Q × H => A.action.act (L.mark w.1) w.2) := by
      funext z
      exact e.injective ((he z.1 z.2).trans (e.apply_symm_apply _).symm)
    rw [hm]
    exact smoothComp hact heInv'
  refine ⟨T, e, hEq, heBase, heAct, heSmooth', heInv', hmk, ?_⟩
  intro z
  obtain ⟨c, hc, hzC⟩ := B.covers (A.proj (e z))
  obtain ⟨t, ht, hzT⟩ := A.covers (A.proj (e z))
  let U : Set X := (A.proj ∘ e) ⁻¹' (c.baseSet ∩ t.baseSet)
  have hU : IsOpen U := (c.isOpen_baseSet.inter t.isOpen_baseSet).preimage
    (A.continuous_proj.comp e.continuous)
  let V := openManifold T U hU
  have heU : IsSmoothMap V Pₛ.totalManifold (fun w : U => e w.val) :=
    smoothComp (open_incl_smooth T U hU) heSmooth'
  have hxU : IsSmoothMap V S (fun w : U => A.proj (e w.val)) :=
    smoothComp heU Pₛ.smooth_proj
  let x (w : U) : c.baseSet := ⟨A.proj (e w.val), w.property.1⟩
  have hx := smooth_into_open c.isOpen_baseSet x hxU
  obtain ⟨cProd, _, hcInv⟩ := L.bundle.smooth_charts c hc
  have hone : IsSmoothMap V LG (fun _ : U => (1 : G)) :=
    _root_.SmoothManifolds.LieBrackets.constant_smooth V 1
  have hcoord := (differential_pair _ _ V cProd.coordinates cProd.manifold cProd.atlas_eq
    _ _ hx hone).1
  let s (w : U) := c.section (x w)
  have hs : IsSmoothMap V L.bundle.totalManifold s :=
    smoothComp (smoothComp hcoord hcInv)
      (open_incl_smooth L.bundle.totalManifold _ _)
  obtain ⟨tProd, htFwd, _⟩ := Pₛ.smooth_charts t ht
  let p₁ (w : U) : A.proj ⁻¹' t.baseSet :=
    ⟨L.mark (s w), by
      change A.proj (L.mark (s w)) ∈ t.baseSet
      rw [L.over_base, c.section_proj]
      exact w.property.2⟩
  let p₂ (w : U) : A.proj ⁻¹' t.baseSet := ⟨e w.val, w.property.2⟩
  have hp₁ := smooth_into_open (t.isOpen_baseSet.preimage A.continuous_proj) p₁
    (smoothComp (g := L.mark) hs L.smooth_mark)
  have hp₂ := smooth_into_open (t.isOpen_baseSet.preimage A.continuous_proj) p₂ heU
  have htSnd := (differential_product _ _ tProd.coordinates tProd.manifold tProd.atlas_eq).2.1
  have hk₁ := smoothComp (smoothComp (smoothComp hp₁ htFwd) htSnd) HH.inversion_smooth
  have hk₂ := smoothComp (smoothComp hp₂ htFwd) htSnd
  let k (w : U) := (t.trivialization (p₁ w)).2⁻¹ * (t.trivialization (p₂ w)).2
  have hk : IsSmoothMap V LH k :=
    smoothComp ((differential_pair LH LH V HH.productCoordinates HH.productManifold
      HH.productAtlas _ _ hk₁ hk₂).1) HH.multiplication_smooth
  refine ⟨U, hU, ⟨hzC, hzT⟩, fun w => (s w, k w),
    (differential_pair _ _ V Z.coordinates Z.manifold Z.atlas_eq _ _ hs hk).1, ?_⟩
  intro w
  apply e.injective
  rw [show e (mk (s w, k w)) = A.action.act (L.mark (s w)) (k w) from he (s w) (k w)]
  exact chart_action_eq t (p₁ w) (p₂ w)
    ((L.over_base _).trans (c.section_proj _)) (k w) (by dsimp [k]; group)

end SmoothPullback

section Classes

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData

variable {G H Y P Q R W : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace W] {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  {L : MarkedLift κ P₀ Q} {L' : MarkedLift κ P₀ R} {L'' : MarkedLift κ P₀ W}

def MarkedIso.refl (L : MarkedLift κ P₀ Q) : MarkedIso L L where
  toHomeomorph := Homeomorph.refl Q
  over_base _ := rfl
  equivariant _ _ := rfl
  preserves_mark _ := rfl

def MarkedIso.symm (e : MarkedIso L L') : MarkedIso L' L where
  toHomeomorph := e.toHomeomorph.symm
  over_base p := by rw [← e.over_base, e.toHomeomorph.apply_symm_apply]
  equivariant p g := e.toHomeomorph.injective (by
    rw [Homeomorph.apply_symm_apply, e.equivariant, Homeomorph.apply_symm_apply])
  preserves_mark p := by rw [← e.preserves_mark, Homeomorph.apply_symm_apply]

def MarkedIso.trans (e : MarkedIso L L') (f : MarkedIso L' L'') : MarkedIso L L'' where
  toHomeomorph := e.toHomeomorph.trans f.toHomeomorph
  over_base q := (f.over_base _).trans (e.over_base q)
  equivariant q g := (congrArg f.toHomeomorph (e.equivariant q g)).trans (f.equivariant _ _)
  preserves_mark q := (f.preserves_mark _).trans (e.preserves_mark q)

def MarkedIso.pullback {N : Type u} [TopologicalSpace N] (e : MarkedIso L L')
    (f : N → Y) (hf : Continuous f) :
    MarkedIso (pullbackLift L f hf) (pullbackLift L' f hf) where
  toHomeomorph := ((Homeomorph.refl N).prodCongr e.toHomeomorph).subtype (by
    intro z
    change (f z.1 = L.bundle.proj z.2) ↔
      (f z.1 = L'.bundle.proj (e.toHomeomorph z.2))
    rw [e.over_base])
  over_base _ := rfl
  equivariant q g := Subtype.ext (Prod.ext rfl (e.equivariant q.val.2 g))
  preserves_mark q := Subtype.ext (Prod.ext rfl (e.preserves_mark q.val.2))

def MarkedIso.changeMarking {P' : PrincipalBundle H Y W}
    (e : MarkedIso L L') (j : PrincipalIso P₀ P') :
    MarkedIso (changeMarking L j) (changeMarking L' j) where
  toPrincipalIso := e.toPrincipalIso
  preserves_mark q := congrArg j.toHomeomorph (e.preserves_mark q)

abbrev LiftObject.Isomorphic (A B : LiftObject κ P₀) : Prop :=
  letI := A.topology
  letI := B.topology
  Nonempty (MarkedIso A.lift B.lift)

def LiftObject.isoClass (A : LiftObject κ P₀) : MarkedIsoClass κ P₀ :=
  Quot.mk LiftObject.Isomorphic A

theorem LiftObject.isoClass_eq_iff (A B : LiftObject κ P₀) :
    A.isoClass = B.isoClass ↔ A.Isomorphic B := by
  have h : Equivalence (LiftObject.Isomorphic (κ := κ) (P₀ := P₀)) :=
    by
      constructor
      · intro X
        let := X.topology
        exact ⟨MarkedIso.refl X.lift⟩
      · intro X Y ⟨e⟩
        let := X.topology
        let := Y.topology
        exact ⟨MarkedIso.symm e⟩
      · intro X Y Z ⟨e⟩ ⟨f⟩
        let := X.topology
        let := Y.topology
        let := Z.topology
        exact ⟨MarkedIso.trans e f⟩
  exact ⟨fun he => h.eqvGen_iff.mp (Quot.eqvGen_exact he), Quot.sound⟩

def MarkedIsoClass.pullback {N : Type u} [TopologicalSpace N] (f : N → Y) (hf : Continuous f) :
    MarkedIsoClass κ P₀ → MarkedIsoClass κ (Geo0702.pullback P₀ f hf) := by
  let onObjects (A : LiftObject κ P₀) : LiftObject κ (Geo0702.pullback P₀ f hf) :=
    letI := A.topology
    ⟨PullbackTotal A.lift.bundle f, inferInstance, pullbackLift A.lift f hf⟩
  refine Quot.map onObjects ?_
  intro A B ⟨e⟩
  let := A.topology
  let := B.topology
  exact ⟨MarkedIso.pullback e f hf⟩

def MarkedIsoClass.changeMarking {P' : PrincipalBundle H Y W} (j : PrincipalIso P₀ P') :
    MarkedIsoClass κ P₀ → MarkedIsoClass κ P' := by
  let onObjects (A : LiftObject κ P₀) : LiftObject κ P' :=
    letI := A.topology
    ⟨A.Total, A.topology, Geo0702.changeMarking A.lift j⟩
  refine Quot.map onObjects ?_
  intro A B ⟨e⟩
  let := A.topology
  let := B.topology
  exact ⟨MarkedIso.changeMarking e j⟩

variable {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P}
  {D : SmoothMarkedLift κ Pₛ LG GG Q} {D' : SmoothMarkedLift κ Pₛ LG GG R}
  {D'' : SmoothMarkedLift κ Pₛ LG GG W}

def SmoothMarkedIso.refl (D : SmoothMarkedLift κ Pₛ LG GG Q) : SmoothMarkedIso D D where
  toMarkedIso := MarkedIso.refl _
  smooth_toFun := manifoldContDiff_id _ _ D.bundle.totalManifold.smoothStructure.property.1
  smooth_invFun := manifoldContDiff_id _ _ D.bundle.totalManifold.smoothStructure.property.1

def SmoothMarkedIso.symm (e : SmoothMarkedIso D D') : SmoothMarkedIso D' D where
  toMarkedIso := MarkedIso.symm e.toMarkedIso
  smooth_toFun := e.smooth_invFun
  smooth_invFun := e.smooth_toFun

def SmoothMarkedIso.trans (e : SmoothMarkedIso D D') (f : SmoothMarkedIso D' D'') :
    SmoothMarkedIso D D'' where
  toMarkedIso := MarkedIso.trans e.toMarkedIso f.toMarkedIso
  smooth_toFun := smoothComp (g := f.toHomeomorph) (f := e.toHomeomorph)
    e.smooth_toFun f.smooth_toFun
  smooth_invFun := smoothComp (g := e.toHomeomorph.symm) (f := f.toHomeomorph.symm)
    f.smooth_invFun e.smooth_invFun

abbrev SmoothLiftObject.Isomorphic (A B : SmoothLiftObject κ Pₛ LG GG) : Prop :=
  letI := A.topology
  letI := B.topology
  Nonempty (SmoothMarkedIso A.lift B.lift)

def SmoothLiftObject.isoClass (A : SmoothLiftObject κ Pₛ LG GG) : SmoothMarkedIsoClass κ Pₛ LG GG :=
  Quot.mk SmoothLiftObject.Isomorphic A

theorem SmoothLiftObject.isoClass_eq_iff (A B : SmoothLiftObject κ Pₛ LG GG) :
    A.isoClass = B.isoClass ↔ A.Isomorphic B := by
  have h : Equivalence (SmoothLiftObject.Isomorphic (κ := κ) (Pₛ := Pₛ) (LG := LG) (GG := GG)) :=
    by
      constructor
      · intro X
        let := X.topology
        exact ⟨SmoothMarkedIso.refl X.lift⟩
      · intro X Y ⟨e⟩
        let := X.topology
        let := Y.topology
        exact ⟨SmoothMarkedIso.symm e⟩
      · intro X Y Z ⟨e⟩ ⟨f⟩
        let := X.topology
        let := Y.topology
        let := Z.topology
        exact ⟨SmoothMarkedIso.trans e f⟩
  exact ⟨fun he => h.eqvGen_iff.mp (Quot.eqvGen_exact he), Quot.sound⟩

end Classes
end Geo0702
