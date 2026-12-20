import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Twisting
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothTorsor
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace Geo0702.Spin.Twisting

open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.Twisting (FibrePairs orbitSetoid kernel_maps_one)
open Set Function Topology

abbrev CentralKernel := @Specs.Geo0702.Spin.Twisting.CentralKernel
abbrev LocallySplit := @Specs.Geo0702.Spin.Twisting.LocallySplit
abbrev contractAction := @Specs.Geo0702.Spin.Twisting.contractAction
abbrev ContractTotal := @Specs.Geo0702.Spin.Twisting.ContractTotal
abbrev contractMk := @Specs.Geo0702.Spin.Twisting.contractMk
abbrev DifferenceTotal := @Specs.Geo0702.Spin.Twisting.DifferenceTotal
abbrev differenceMk := @Specs.Geo0702.Spin.Twisting.differenceMk
abbrev IsContract := @Specs.Geo0702.Spin.Twisting.IsContract
abbrev IsTwist := @Specs.Geo0702.Spin.Twisting.IsTwist
abbrev IsDifference := @Specs.Geo0702.Spin.Twisting.IsDifference
abbrev BundleClass := @Specs.Geo0702.Spin.Twisting.BundleClass
abbrev SmoothCentralKernel := @Specs.Geo0702.Spin.Twisting.SmoothCentralKernel
abbrev SmoothLocallySplit := @Specs.Geo0702.Spin.Twisting.SmoothLocallySplit
abbrev IsSmoothContract := @Specs.Geo0702.Spin.Twisting.IsSmoothContract
abbrev IsSmoothDifference := @Specs.Geo0702.Spin.Twisting.IsSmoothDifference
abbrev IsSmoothTwist := @Specs.Geo0702.Spin.Twisting.IsSmoothTwist
abbrev SmoothBundleClass := @Specs.Geo0702.Spin.Twisting.SmoothBundleClass

-- Reuse the bundle-coordinate and frame comparison lemmas from smooth coherence.
open private chartPoint chartPoint_proj chartCoord chartCoord_congr chartCoord_point
  chartPoint_coord chartCoord_act chartPoint_act action_free relativeChartCoord_act
  divide act_divide continuous_divide continuous_chartPoint smooth_chartPoint smooth_chartCoord
  smooth_mul smooth_act smooth_divide_along smooth_equivariant_of_sections
  smoothBundleFromSections contract_divide from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence

open private LocalFrames LocalFrames.mk LocalFrames.section_at LocalFrames.over_base
  LocalFrames.continuous_section LocalFrames.transition LocalFrames.contract LocalFrames.contract_transition
  LocalFrames.existsIso LocalFrames.ofCharts LocalFrames.map LocalFrames.map_transition
  trivialKernelBundle dualKernelBundle principalIso_markedOfFrames
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence

universe u

section Quotient

variable {J X Z V : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
  [TopologicalSpace Z] [TopologicalSpace V]

private abbrev orbitMk (A : RightAction J X) (x : X) : Quotient (orbitSetoid A) :=
  Quotient.mk _ x

private theorem orbitMk_open_of_translations (A : RightAction J X)
    (hA : ∀ g, Continuous (fun z : X => A.act z g)) :
    IsOpenQuotientMap (orbitMk A) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have eq : orbitMk A ⁻¹' (orbitMk A '' U) = ⋃ g : J, (fun y => A.act y g) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨g, hg⟩ := Quotient.exact h
      refine mem_iUnion.mpr ⟨g⁻¹, ?_⟩
      change A.act x g⁻¹ ∈ U
      rw [← hg, A.act_mul, mul_inv_cancel, A.act_one]
      exact hy
    · intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      have he : orbitMk A x = orbitMk A (A.act x g) := Quotient.sound ⟨g, rfl⟩
      exact ⟨_, hg, he.symm⟩
  change IsOpen (orbitMk A ⁻¹' (orbitMk A '' U))
  rw [eq]
  exact isOpen_iUnion fun g => hU.preimage (hA g)

private theorem orbitMk_open (A : RightAction J X)
    (hA : Continuous (fun z : X × J => A.act z.1 z.2)) :
    IsOpenQuotientMap (orbitMk A) :=
  orbitMk_open_of_translations A fun _ => hA.comp (continuous_id.prodMk continuous_const)

private theorem restrict_openQuotient {f : X → Z} (hf : IsOpenQuotientMap f) (U : Set Z) :
    IsOpenQuotientMap (fun x : f ⁻¹' U => (⟨f x.val, x.property⟩ : U)) := by
  refine ⟨?_, (hf.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := hf.surjective z.val
    exact ⟨⟨x, by change f x ∈ U; rw [hx]; exact z.property⟩, Subtype.ext hx⟩
  · intro O hO
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO
    have eq : (fun x : f ⁻¹' U => (⟨f x.val, x.property⟩ : U)) ''
          (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' f '' W := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨⟨x, by change f x ∈ U; rw [he]; exact z.property⟩, hx, Subtype.ext he⟩
    rw [eq]
    exact (hf.isOpenMap _ hW).preimage continuous_subtype_val

private theorem continuous_orbitLift (A : RightAction J X) (f : Quotient (orbitSetoid A) → V)
    (hf : Continuous (f ∘ orbitMk A)) : Continuous f :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hf

/-- Descend continuous coordinates on a saturated open set using the open
quotient map. -/
private def quotientChart {M G : Type u} [TopologicalSpace M] [Group G] [TopologicalSpace G]
    (A : RightAction J X) (π : Quotient (orbitSetoid A) → M)
    (right : RightAction G (Quotient (orbitSetoid A)))
    (hq : IsOpenQuotientMap (orbitMk A)) (U : Set M) (hU : IsOpen U)
    (coord : (orbitMk A ⁻¹' (π ⁻¹' U)) → U × G)
    (point : U × G → (orbitMk A ⁻¹' (π ⁻¹' U)))
    (hc : Continuous coord) (hp : Continuous point)
    (hcoord : ∀ z, coord (point z) = z)
    (hpoint : ∀ z, orbitMk A (point (coord z)).val = orbitMk A z.val)
    (hinv : ∀ z w, orbitMk A z.val = orbitMk A w.val → coord z = coord w)
    (hbase : ∀ z, (coord z).1.val = π (orbitMk A z.val))
    (hact : ∀ z w g, orbitMk A w.val = right.act (orbitMk A z.val) g →
      (coord w).2 = (coord z).2 * g) : PrincipalChart π right := by
  let mk : (orbitMk A ⁻¹' (π ⁻¹' U)) → (π ⁻¹' U) :=
    fun z => ⟨orbitMk A z.val, z.property⟩
  have hmk : IsOpenQuotientMap mk := restrict_openQuotient hq _
  let repr : (π ⁻¹' U) → (orbitMk A ⁻¹' (π ⁻¹' U)) :=
    fun z => (hmk.surjective z).choose
  have hrepr (z : π ⁻¹' U) : mk (repr z) = z := (hmk.surjective z).choose_spec
  have hrep' (z : π ⁻¹' U) : orbitMk A (repr z).val = z.val :=
    congrArg Subtype.val (hrepr z)
  have coord_mk (z : orbitMk A ⁻¹' (π ⁻¹' U)) : coord (repr (mk z)) = coord z :=
    hinv _ _ (hrep' (mk z))
  refine {
    baseSet := U
    isOpen_baseSet := hU
    trivialization := {
      toFun := fun z => coord (repr z)
      invFun := mk ∘ point
      left_inv := fun z => Subtype.ext ((hpoint (repr z)).trans (hrep' z))
      right_inv := fun z => (coord_mk (point z)).trans (hcoord z)
      continuous_toFun := hmk.continuous_comp_iff.mp (by
        have eq : (fun z => coord (repr z)) ∘ mk = coord := funext coord_mk
        rwa [eq])
      continuous_invFun := hmk.continuous.comp hp }
    over_base := fun z => (hbase (repr z)).trans (congrArg π (hrep' z))
    equivariant := fun z g hz => hact (repr z) (repr ⟨right.act z.val g, hz⟩) g
      ((hrep' _).trans (congrArg (fun z => right.act z g) (hrep' z).symm)) }

end Quotient

section Contract

variable {G K Y Q E : Type u} [Group G] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  (ι : K →* G) (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)

private theorem continuous_contractAction (hι : Continuous ι) :
    Continuous (fun z : FibrePairs B.proj D.proj × K => (contractAction ι B D).act z.1 z.2) := by
  letI := D.group_topology
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs B.proj D.proj × K => z.1.val))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs B.proj D.proj × K => z.1.val))
  exact ((B.continuous_action.comp (h₁.prodMk (hι.comp continuous_snd))).prodMk
    (D.continuous_action.comp (h₂.prodMk continuous_snd.inv))).subtype_mk _

private def contractProj : ContractTotal ι B D → Y :=
  Quotient.lift (fun z => B.proj z.val.1) (by
    rintro z _ ⟨k, rfl⟩
    exact (B.proj_act _ _).symm)

private theorem continuous_contractProj : Continuous (contractProj ι B D) :=
  continuous_orbitLift _ _ (B.continuous_proj.comp
    (continuous_fst.comp continuous_subtype_val))

private def contractRight (hc : Specs.Geo0702.Spin.Twisting.Central ι) :
    RightAction G (ContractTotal ι B D) where
  act q g := Quotient.lift (fun z : FibrePairs B.proj D.proj =>
    contractMk ι B D ⟨(B.action.act z.val.1 g, z.val.2), (B.proj_act _ _).trans z.property⟩)
    (by
      rintro z _ ⟨k, rfl⟩
      apply Quotient.sound
      refine ⟨k, Subtype.ext (Prod.ext ?_ rfl)⟩
      change B.action.act (B.action.act z.val.1 g) (ι k) =
        B.action.act (B.action.act z.val.1 (ι k)) g
      rw [B.action.act_mul, B.action.act_mul, hc]) q
  act_one := by
    intro q
    induction q using Quotient.inductionOn with
    | _ z =>
      exact congrArg (contractMk ι B D) (Subtype.ext (Prod.ext (B.action.act_one _) rfl))
  act_mul := by
    intro q g h
    induction q using Quotient.inductionOn with
    | _ z =>
      exact congrArg (contractMk ι B D) (Subtype.ext (Prod.ext (B.action.act_mul _ _ _) rfl))

private theorem continuous_contractRight (hc : Specs.Geo0702.Spin.Twisting.Central ι)
    (hι : Continuous ι) :
    Continuous (fun z : ContractTotal ι B D × G => (contractRight ι B D hc).act z.1 z.2) := by
  apply ((orbitMk_open _ (continuous_contractAction ι B D hι)).prodMap
    IsOpenQuotientMap.id).continuous_comp_iff.mp
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs B.proj D.proj × G => z.1.val))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs B.proj D.proj × G => z.1.val))
  exact continuous_quotient_mk'.comp
    (((B.continuous_action.comp (h₁.prodMk continuous_snd)).prodMk h₂).subtype_mk _)

private theorem contractProj_act (hc : Specs.Geo0702.Spin.Twisting.Central ι)
    (q : ContractTotal ι B D) (g : G) :
    contractProj ι B D ((contractRight ι B D hc).act q g) = contractProj ι B D q := by
  induction q using Quotient.inductionOn with
  | _ z => exact B.proj_act _ _

end Contract

section ContractCharts

variable {G K Y Q E : Type u} [Group G] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  (ι : K →* G) (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)
  (hc : Specs.Geo0702.Spin.Twisting.Central ι) (hι : Continuous ι)
  (c : PrincipalChart B.proj B.action) (d : PrincipalChart D.proj D.action)

private def contractChart :
    PrincipalChart (contractProj ι B D) (contractRight ι B D hc) := by
  let U := c.baseSet ∩ d.baseSet
  let Up := orbitMk (contractAction ι B D) ⁻¹' (contractProj ι B D ⁻¹' U)
  let x (z : Up) : U := ⟨B.proj z.val.val.1, z.property⟩
  let coord₁ (z : Up) : G := chartCoord c z.val.val.1 (x z).property.1
  let coord₂ (z : Up) : K := chartCoord d z.val.val.2 (z.val.property ▸ (x z).property.2)
  let pt₁ (z : U × G) := chartPoint c ⟨z.1.val, z.1.property.1⟩ z.2
  let pt₂ (z : U × G) := chartPoint d ⟨z.1.val, z.1.property.2⟩ 1
  have hpt₁ (z : U × G) : B.proj (pt₁ z) = z.1.val := chartPoint_proj _ _ _
  have hpt₂ (z : U × G) : D.proj (pt₂ z) = z.1.val := chartPoint_proj _ _ _
  let point (z : U × G) : Up :=
    ⟨⟨(pt₁ z, pt₂ z), (hpt₁ z).trans (hpt₂ z).symm⟩, by
      change B.proj (pt₁ z) ∈ U
      rw [hpt₁]
      exact z.1.property⟩
  let coord (z : Up) : U × G := (x z, coord₁ z * ι (coord₂ z))
  letI := B.group_topology
  have h₁ : Continuous (fun z : Up => z.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have h₂ : Continuous (fun z : Up => z.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcoord₁ : Continuous coord₁ :=
    continuous_snd.comp (c.trivialization.continuous.comp (h₁.subtype_mk _))
  have hcoord₂ : Continuous coord₂ :=
    continuous_snd.comp (d.trivialization.continuous.comp (h₂.subtype_mk _))
  have ht₁ : Continuous pt₁ := continuous_subtype_val.comp
    (c.trivialization.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
  have ht₂ : Continuous pt₂ := continuous_subtype_val.comp
    (d.trivialization.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_const))
  refine quotientChart (contractAction ι B D) (contractProj ι B D) (contractRight ι B D hc)
    (orbitMk_open _ (continuous_contractAction ι B D hι)) U
    (c.isOpen_baseSet.inter d.isOpen_baseSet) coord point
    (((B.continuous_proj.comp h₁).subtype_mk _).prodMk (hcoord₁.mul (hι.comp hcoord₂)))
    (((ht₁.prodMk ht₂).subtype_mk _).subtype_mk _)
    ?_ ?_ ?_ (fun _ => rfl) ?_
  · intro z
    apply Prod.ext (Subtype.ext (hpt₁ z))
    change coord₁ (point z) * ι (coord₂ (point z)) = z.2
    rw [show coord₁ (point z) = z.2 from chartCoord_point c _ _,
      show coord₂ (point z) = 1 from chartCoord_point d _ _, map_one, mul_one]
  · intro z
    symm
    apply Quotient.sound
    refine ⟨coord₂ z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change B.action.act z.val.val.1 (ι (coord₂ z)) =
        chartPoint c ⟨(x z).val, (x z).property.1⟩ (coord₁ z * ι (coord₂ z))
      exact (congrArg (fun q => B.action.act q (ι (coord₂ z)))
        (chartPoint_coord c z.val.val.1 (x z).property.1).symm).trans
        (chartPoint_act c _ _ _)
    · change D.action.act z.val.val.2 (coord₂ z)⁻¹ =
        chartPoint d ⟨(x z).val, (x z).property.2⟩ 1
      have eq : (⟨(x z).val, (x z).property.2⟩ : d.baseSet) =
          ⟨D.proj z.val.val.2, z.val.property ▸ (x z).property.2⟩ :=
        Subtype.ext z.val.property
      rw [eq, ← mul_inv_cancel (coord₂ z), ← chartPoint_act]
      exact congrArg (fun p => D.action.act p (coord₂ z)⁻¹)
        (chartPoint_coord d z.val.val.2 _).symm
  · intro z w h
    obtain ⟨k, hk⟩ := Quotient.exact h
    have e₁ := congrArg (fun p : FibrePairs B.proj D.proj => p.val.1) hk
    have e₂ := congrArg (fun p : FibrePairs B.proj D.proj => p.val.2) hk
    change B.action.act z.val.val.1 (ι k) = w.val.val.1 at e₁
    change D.action.act z.val.val.2 k⁻¹ = w.val.val.2 at e₂
    have hw₁ : coord₁ w = coord₁ z * ι k := by
      unfold coord₁
      exact (chartCoord_congr c e₁ _ _).symm.trans (chartCoord_act c _ _ _)
    have hw₂ : coord₂ w = coord₂ z * k⁻¹ := by
      unfold coord₂
      exact (chartCoord_congr d e₂ _ _).symm.trans (chartCoord_act d _ _ _)
    apply Prod.ext (Subtype.ext (congrArg (contractProj ι B D) h))
    change coord₁ z * ι (coord₂ z) = coord₁ w * ι (coord₂ w)
    rw [hw₁, hw₂, map_mul, mul_assoc, ← mul_assoc (ι k), hc k (ι (coord₂ z)),
      mul_assoc (ι (coord₂ z)), ← map_mul, mul_inv_cancel, map_one, mul_one]
  · intro z w g hw
    let zg : Up := ⟨⟨(B.action.act z.val.val.1 g, z.val.val.2),
      (B.proj_act _ _).trans z.val.property⟩, by
      change B.proj (B.action.act z.val.val.1 g) ∈ U
      rw [B.proj_act]
      exact (x z).property⟩
    have eq : orbitMk (contractAction ι B D) zg.val = orbitMk (contractAction ι B D) w.val :=
      hw.symm
    obtain ⟨k, hk⟩ := Quotient.exact eq
    have e₁ := congrArg (fun p : FibrePairs B.proj D.proj => p.val.1) hk
    have e₂ := congrArg (fun p : FibrePairs B.proj D.proj => p.val.2) hk
    change B.action.act (B.action.act z.val.val.1 g) (ι k) = w.val.val.1 at e₁
    change D.action.act z.val.val.2 k⁻¹ = w.val.val.2 at e₂
    have hw₁ : coord₁ w = (coord₁ z * g) * ι k := by
      unfold coord₁
      have hi₁ : B.proj (B.action.act z.val.val.1 g) ∈ c.baseSet := by
        rw [B.proj_act]
        exact (x z).property.1
      exact (chartCoord_congr c e₁ (by rwa [B.proj_act]) _).symm.trans
        ((chartCoord_act c _ hi₁ _).trans
          (congrArg (fun w => w * ι k) (chartCoord_act c _ (x z).property.1 g)))
    have hw₂ : coord₂ w = coord₂ z * k⁻¹ := by
      unfold coord₂
      exact (chartCoord_congr d e₂ _ _).symm.trans (chartCoord_act d _ _ _)
    change coord₁ w * ι (coord₂ w) = coord₁ z * ι (coord₂ z) * g
    rw [hw₁, hw₂, map_mul, mul_assoc (coord₁ z * g), ← mul_assoc (ι k),
      hc k (ι (coord₂ z)), mul_assoc (ι (coord₂ z)), ← map_mul, mul_inv_cancel, map_one,
      mul_one, mul_assoc, ← hc (coord₂ z), ← mul_assoc]

end ContractCharts

theorem contractBundle : Specs.Geo0702.Spin.Twisting.contractBundleType := by
  intro G K Y Q E _ _ _ _ _ _ _ ι hc hι B D
  refine ⟨{
    group_topology := B.group_topology
    proj := contractProj ι B D
    continuous_proj := continuous_contractProj ι B D
    action := contractRight ι B D hc
    continuous_action := continuous_contractRight ι B D hc hι
    proj_act := contractProj_act ι B D hc
    charts := {e | ∃ c d, e = contractChart ι B D hc hι c d}
    covers := ?_ }, ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  intro x
  obtain ⟨c, _, hx⟩ := B.covers x
  obtain ⟨d, _, hy⟩ := D.covers x
  exact ⟨contractChart ι B D hc hι c d, ⟨c, d, rfl⟩, ⟨hx, hy⟩⟩

theorem twistBundle : Specs.Geo0702.Spin.Twisting.twistBundleType := by
  intro G H K Y P Q E _ _ _ _ _ _ _ _ _ _ κ P₀ ι h L D
  obtain ⟨A, hA⟩ := contractBundle ι h.central h.embedded.continuous L.bundle D
  let mark : ContractTotal ι L.bundle D → P :=
    Quotient.lift (fun z => L.mark z.val.1) (by
      rintro z _ ⟨k, rfl⟩
      change L.mark z.val.1 = L.mark (L.bundle.action.act z.val.1 (ι k))
      rw [L.equivariant, kernel_maps_one ι h, P₀.action.act_one])
  refine ⟨{
    bundle := A
    continuous_hom := L.continuous_hom
    mark := mark
    continuous_mark := continuous_orbitLift _ _
      (L.continuous_mark.comp (continuous_fst.comp continuous_subtype_val))
    over_base := ?_
    equivariant := ?_ }, hA, fun _ => rfl⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ z => exact (L.over_base _).trans (hA.1 z).symm
  · intro q g
    induction q using Quotient.inductionOn with
    | _ z =>
      change mark (A.action.act (contractMk ι L.bundle D z) g) = _
      rw [hA.2]
      exact L.equivariant _ _

section Difference

open Specs.Geo0702.Spin.Twisting (diagAction)
variable {G H K Y P Q R : Type u} [Group G] [Group H] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)

private theorem continuous_diagAction :
    Continuous (fun z : FibrePairs L.mark L'.mark × G => (diagAction L L').act z.1 z.2) := by
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs L.mark L'.mark × G => z.1.val))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs L.mark L'.mark × G => z.1.val))
  exact ((L.bundle.continuous_action.comp (h₁.prodMk continuous_snd)).prodMk
    (L'.bundle.continuous_action.comp (h₂.prodMk continuous_snd))).subtype_mk _

private def differenceProj : DifferenceTotal L L' → Y :=
  Quotient.lift (fun z => L.bundle.proj z.val.1) (by
    rintro z _ ⟨g, rfl⟩
    exact (L.bundle.proj_act _ _).symm)

private theorem continuous_differenceProj : Continuous (differenceProj L L') :=
  continuous_orbitLift _ _ (L.bundle.continuous_proj.comp
    (continuous_fst.comp continuous_subtype_val))

private def differencePair (z : FibrePairs L.mark L'.mark) (k : K) :
    FibrePairs L.mark L'.mark :=
  ⟨(z.val.1, L'.bundle.action.act z.val.2 (ι k)), by
    change L.mark z.val.1 = L'.mark (L'.bundle.action.act z.val.2 (ι k))
    rw [L'.equivariant, kernel_maps_one ι h, P₀.action.act_one, z.property]⟩

private def differenceRight : RightAction K (DifferenceTotal L L') where
  act q k := Quotient.lift (fun z => differenceMk L L' (differencePair ι h L L' z k))
    (by
      rintro z _ ⟨g, rfl⟩
      apply Quotient.sound
      refine ⟨g, Subtype.ext (Prod.ext rfl ?_)⟩
      change L'.bundle.action.act (L'.bundle.action.act z.val.2 (ι k)) g =
        L'.bundle.action.act (L'.bundle.action.act z.val.2 g) (ι k)
      rw [L'.bundle.action.act_mul, L'.bundle.action.act_mul, h.central]) q
  act_one := by
    intro q
    induction q using Quotient.inductionOn with
    | _ z =>
      change differenceMk L L' (differencePair ι h L L' z 1) = differenceMk L L' z
      refine congrArg (differenceMk L L') (Subtype.ext (Prod.ext rfl ?_))
      change L'.bundle.action.act z.val.2 (ι 1) = z.val.2
      rw [map_one, L'.bundle.action.act_one]
  act_mul := by
    intro q k l
    induction q using Quotient.inductionOn with
    | _ z =>
      change differenceMk L L' (differencePair ι h L L' (differencePair ι h L L' z k) l) =
        differenceMk L L' (differencePair ι h L L' z (k * l))
      refine congrArg (differenceMk L L') (Subtype.ext (Prod.ext rfl ?_))
      change L'.bundle.action.act (L'.bundle.action.act z.val.2 (ι k)) (ι l) =
        L'.bundle.action.act z.val.2 (ι (k * l))
      rw [map_mul, L'.bundle.action.act_mul]

private theorem continuous_differenceRight :
    Continuous (fun z : DifferenceTotal L L' × K => (differenceRight ι h L L').act z.1 z.2) := by
  apply ((orbitMk_open _ (continuous_diagAction L L')).prodMap
    IsOpenQuotientMap.id).continuous_comp_iff.mp
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs L.mark L'.mark × K => z.1.val))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : FibrePairs L.mark L'.mark × K => z.1.val))
  exact continuous_quotient_mk'.comp
    ((h₁.prodMk (L'.bundle.continuous_action.comp
      (h₂.prodMk (h.embedded.continuous.comp continuous_snd)))).subtype_mk _)

private theorem differenceProj_act (z : DifferenceTotal L L') (k : K) :
    differenceProj L L' ((differenceRight ι h L L').act z k) = differenceProj L L' z := by
  induction z using Quotient.inductionOn with
  | _ z => rfl

private theorem fibre_base (z : FibrePairs L.mark L'.mark) :
    L.bundle.proj z.val.1 = L'.bundle.proj z.val.2 :=
  (L.over_base _).symm.trans ((congrArg P₀.proj z.property).trans (L'.over_base _))

private structure BasedSections where
  U : Set Y
  open_U : IsOpen U
  c : PrincipalChart L.bundle.proj L.bundle.action
  d : PrincipalChart L'.bundle.proj L'.bundle.action
  left_mem : U ⊆ c.baseSet
  right_mem : U ⊆ d.baseSet
  s : U → Q
  t : U → R
  continuous_s : Continuous s
  continuous_t : Continuous t
  base_s : ∀ x, L.bundle.proj (s x) = x.val
  base_t : ∀ x, L'.bundle.proj (t x) = x.val
  common_mark : ∀ x, L.mark (s x) = L'.mark (t x)

private def differenceChart (S : BasedSections L L') :
    PrincipalChart (differenceProj L L') (differenceRight ι h L L') := by
  let mk := orbitMk (diagAction L L')
  let Up := mk ⁻¹' (differenceProj L L' ⁻¹' S.U)
  let x (z : Up) : S.U := ⟨L.bundle.proj z.val.val.1, z.property⟩
  let a₀ (z : Up) := chartCoord S.c (S.s (x z)) (by rw [S.base_s]; exact S.left_mem (x z).property)
  let b₀ (z : Up) := chartCoord S.d (S.t (x z)) (by rw [S.base_t]; exact S.right_mem (x z).property)
  let a (z : Up) := (a₀ z)⁻¹ * chartCoord S.c z.val.val.1 (S.left_mem (x z).property)
  let b (z : Up) := (b₀ z)⁻¹ * chartCoord S.d z.val.val.2
    (fibre_base L L' z.val ▸ S.right_mem (x z).property)
  have leftEq (z : Up) : L.bundle.action.act (S.s (x z)) (a z) = z.val.val.1 :=
    relativeChartCoord_act S.c (S.base_s (x z)) _
  have rightEq (z : Up) : L'.bundle.action.act (S.t (x z)) (b z) = z.val.val.2 :=
    relativeChartCoord_act S.d ((S.base_t (x z)).trans (fibre_base L L' z.val)) _
  have hk (z : Up) : κ (b z * (a z)⁻¹) = 1 := by
    have eq : P₀.action.act (L'.mark (S.t (x z))) (κ (a z)) =
        P₀.action.act (L'.mark (S.t (x z))) (κ (b z)) := by
      rw [← S.common_mark (x z), ← L.equivariant, leftEq, z.val.property,
        S.common_mark (x z), ← L'.equivariant, rightEq]
    rw [map_mul, map_inv, action_free P₀ _ eq, mul_inv_cancel]
  let k (z : Up) : K := ((h.exactness _).mp (hk z)).choose
  have hk' (z : Up) : ι (k z) = b z * (a z)⁻¹ := ((h.exactness _).mp (hk z)).choose_spec
  let coord (z : Up) : S.U × K := (x z, k z)
  let point (v : S.U × K) : Up :=
    ⟨differencePair ι h L L' ⟨(S.s v.1, S.t v.1), S.common_mark v.1⟩ v.2, by
      change L.bundle.proj (S.s v.1) ∈ S.U
      rw [S.base_s]
      exact v.1.property⟩
  letI := L.bundle.group_topology
  have hfst : Continuous (fun z : Up => z.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hsnd : Continuous (fun z : Up => z.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hx : Continuous x := (L.bundle.continuous_proj.comp hfst).subtype_mk _
  have ha₀ : Continuous a₀ := continuous_snd.comp
    (S.c.trivialization.continuous.comp ((S.continuous_s.comp hx).subtype_mk _))
  have hb₀ : Continuous b₀ := continuous_snd.comp
    (S.d.trivialization.continuous.comp ((S.continuous_t.comp hx).subtype_mk _))
  have ha : Continuous a := ha₀.inv.mul (continuous_snd.comp
    (S.c.trivialization.continuous.comp (hfst.subtype_mk _)))
  have hb : Continuous b := hb₀.inv.mul (continuous_snd.comp
    (S.d.trivialization.continuous.comp (hsnd.subtype_mk _)))
  have hcont : Continuous k := h.embedded.isInducing.continuous_iff.mpr (by
    change Continuous (fun z => ι (k z))
    simp only [hk']
    exact hb.mul ha.inv)
  have hpt : Continuous point := by
    exact (((S.continuous_s.comp continuous_fst).prodMk
      (L'.bundle.continuous_action.comp
        ((S.continuous_t.comp continuous_fst).prodMk
          (h.embedded.continuous.comp continuous_snd)))).subtype_mk _).subtype_mk _
  have relative (z w : Up) (g l : G) (hxw : x w = x z)
      (e₁ : L.bundle.action.act z.val.val.1 g = w.val.val.1)
      (e₂ : L'.bundle.action.act z.val.val.2 l = w.val.val.2) :
      a w = a z * g ∧ b w = b z * l := by
    constructor
    · apply action_free L.bundle (S.s (x w))
      rw [leftEq, ← L.bundle.action.act_mul, hxw, leftEq, e₁]
    · apply action_free L'.bundle (S.t (x w))
      rw [rightEq, ← L'.bundle.action.act_mul, hxw, rightEq, e₂]
  refine quotientChart (diagAction L L') (differenceProj L L') (differenceRight ι h L L')
    (orbitMk_open _ (continuous_diagAction L L')) S.U S.open_U coord point
    (hx.prodMk hcont) hpt ?_ ?_ ?_ (fun _ => rfl) ?_
  · intro v
    have hxv : x (point v) = v.1 := Subtype.ext (S.base_s _)
    apply Prod.ext hxv
    change k (point v) = v.2
    apply h.embedded.injective
    have hs : L.bundle.action.act (S.s (x (point v))) (a (point v)) = S.s v.1 :=
      leftEq (point v)
    have ht : L'.bundle.action.act (S.t (x (point v))) (b (point v)) =
        L'.bundle.action.act (S.t v.1) (ι v.2) := rightEq (point v)
    rw [hxv] at hs ht
    have ha₁ : a (point v) = 1 := action_free L.bundle (S.s v.1)
      (hs.trans (L.bundle.action.act_one _).symm)
    have hb₁ : b (point v) = ι v.2 := action_free L'.bundle (S.t v.1) ht
    rw [hk', ha₁, hb₁, inv_one, mul_one]
  · intro z
    symm
    apply Quotient.sound
    refine ⟨(a z)⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change L.bundle.action.act z.val.val.1 (a z)⁻¹ = S.s (x z)
      rw [← leftEq z, L.bundle.action.act_mul, mul_inv_cancel, L.bundle.action.act_one]
    · change L'.bundle.action.act z.val.val.2 (a z)⁻¹ =
        L'.bundle.action.act (S.t (x z)) (ι (k z))
      rw [← rightEq z, L'.bundle.action.act_mul, hk']
  · intro z w eq
    have hbase : x z = x w := Subtype.ext (congrArg (differenceProj L L') eq)
    apply Prod.ext hbase
    change k z = k w
    obtain ⟨g, hg⟩ := Quotient.exact eq
    have hr := relative z w g g hbase.symm
      (congrArg (fun p : FibrePairs L.mark L'.mark => p.val.1) hg)
      (congrArg (fun p : FibrePairs L.mark L'.mark => p.val.2) hg)
    apply h.embedded.injective
    simp [hk', hr.1, hr.2, mul_inv_rev, mul_assoc]
  · intro z w l eq
    let zl : Up := ⟨differencePair ι h L L' z.val l, z.property⟩
    have eq' : mk zl.val = mk w.val := eq.symm
    have hbase : x w = x z := Subtype.ext (congrArg (differenceProj L L') eq)
    obtain ⟨g, hg⟩ := Quotient.exact eq'
    have e₂ : L'.bundle.action.act z.val.val.2 (ι l * g) = w.val.val.2 :=
      (L'.bundle.action.act_mul _ _ _).symm.trans
        (congrArg (fun p : FibrePairs L.mark L'.mark => p.val.2) hg)
    have hr := relative z w g (ι l * g) hbase
      (congrArg (fun p : FibrePairs L.mark L'.mark => p.val.1) hg) e₂
    change k w = k z * l
    apply h.embedded.injective
    rw [map_mul, hk', hk', hr.1, hr.2, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [h.central]

private theorem exists_commonSections (split : LocallySplit κ) (y : Y) :
    ∃ S : BasedSections L L', y ∈ S.U := by
  obtain ⟨c, _, hc⟩ := L.bundle.covers y
  obtain ⟨d, _, hd⟩ := L'.bundle.covers y
  obtain ⟨e, _, he⟩ := P₀.covers y
  let W := (c.baseSet ∩ d.baseSet) ∩ e.baseSet
  have hW := (c.isOpen_baseSet.inter d.isOpen_baseSet).inter e.isOpen_baseSet
  let s (w : W) := chartPoint c ⟨w.val, w.property.1.1⟩ 1
  let t (w : W) := chartPoint d ⟨w.val, w.property.1.2⟩ 1
  have hsb (w : W) : L.bundle.proj (s w) = w.val := chartPoint_proj _ _ _
  have htb (w : W) : L'.bundle.proj (t w) = w.val := chartPoint_proj _ _ _
  have hs : Continuous s := continuous_subtype_val.comp
    (c.trivialization.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  have ht : Continuous t := continuous_subtype_val.comp
    (d.trivialization.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  have hs' (w : W) : P₀.proj (L.mark (s w)) = w.val := (L.over_base _).trans (hsb w)
  have ht' (w : W) : P₀.proj (L'.mark (t w)) = w.val := (L'.over_base _).trans (htb w)
  let p (w : W) : H := chartCoord e (L.mark (s w)) (by rw [hs']; exact w.property.2)
  let q (w : W) : H := chartCoord e (L'.mark (t w)) (by rw [ht']; exact w.property.2)
  let ratio (w : W) := (q w)⁻¹ * p w
  letI := P₀.group_topology
  have hp : Continuous p := continuous_snd.comp
    (e.trivialization.continuous.comp ((L.continuous_mark.comp hs).subtype_mk _))
  have hq : Continuous q := continuous_snd.comp
    (e.trivialization.continuous.comp ((L'.continuous_mark.comp ht).subtype_mk _))
  have hr : Continuous ratio := hq.inv.mul hp
  obtain ⟨V, hV, hyV, lift, hlift, hlift'⟩ := split (ratio ⟨y, ⟨⟨hc, hd⟩, he⟩⟩)
  let U : Set Y := Subtype.val '' (ratio ⁻¹' V)
  let intoW (x : U) : W := ⟨x.val, by
    obtain ⟨w, _, hw⟩ := x.property
    exact hw ▸ w.property⟩
  have hrV (x : U) : ratio (intoW x) ∈ V := by
    obtain ⟨w, hw, hwe⟩ := x.property
    have e : intoW x = w := Subtype.ext hwe.symm
    rwa [e]
  let v (x : U) : V := ⟨ratio (intoW x), hrV x⟩
  have hw : Continuous intoW := continuous_subtype_val.subtype_mk _
  have hv : Continuous v := (hr.comp hw).subtype_mk _
  refine ⟨{
    U := U
    open_U := hW.isOpenMap_subtype_val _ (hV.preimage hr)
    c := c
    d := d
    left_mem := fun x hx => (intoW ⟨x, hx⟩).property.1.1
    right_mem := fun x hx => (intoW ⟨x, hx⟩).property.1.2
    s := s ∘ intoW
    t := fun x => L'.bundle.action.act (t (intoW x)) (lift (v x))
    continuous_s := hs.comp hw
    continuous_t := L'.bundle.continuous_action.comp ((ht.comp hw).prodMk (hlift.comp hv))
    base_s := fun x => hsb (intoW x)
    base_t := fun x => (L'.bundle.proj_act _ _).trans (htb (intoW x))
    common_mark := ?_ }, ⟨_, hyV, rfl⟩⟩
  intro x
  change L.mark (s (intoW x)) = L'.mark (L'.bundle.action.act (t (intoW x)) (lift (v x)))
  rw [L'.equivariant, hlift']
  exact (relativeChartCoord_act e ((ht' _).trans (hs' _).symm) _).symm

end Difference

theorem differenceBundle : Specs.Geo0702.Spin.Twisting.differenceBundleType := by
  intro G H K Y P Q R _ _ _ _ _ _ _ _ _ _ κ P₀ ι h split L L'
  classical
  letI := L.bundle.group_topology
  letI : IsTopologicalGroup K := h.embedded.isInducing.isTopologicalGroup ι
  refine ⟨{
    group_topology := inferInstance
    proj := differenceProj L L'
    continuous_proj := continuous_differenceProj L L'
    action := differenceRight ι h L L'
    continuous_action := continuous_differenceRight ι h L L'
    proj_act := differenceProj_act ι h L L'
    charts := range (differenceChart ι h L L')
    covers := ?_ }, ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  intro y
  obtain ⟨S, hy⟩ := exists_commonSections L L' split y
  exact ⟨differenceChart ι h L L' S, mem_range_self S, hy⟩


theorem twistChangeMarking : Specs.Geo0702.Spin.Twisting.twistChangeMarkingType := by
  intro G H K Y P Q E F _ _ _ _ _ _ _ _ _ _ _ κ P₀ ι L D P' e A A' hA hA'
  have he (z : ContractTotal ι L.bundle D) :
      A.bundle.proj z = A'.bundle.proj z ∧
      (changeMarking A e).mark z = A'.mark z ∧
      ∀ g, A.bundle.action.act z g = A'.bundle.action.act z g := by
    induction z using Quotient.inductionOn with
    | _ z =>
      exact ⟨(hA.1.1 z).trans (hA'.1.1 z).symm,
        (congrArg e.toHomeomorph (hA.2 z)).trans (hA'.2 z).symm,
        fun g => (hA.1.2 z g).trans (hA'.1.2 z g).symm⟩
  exact ⟨{
    toHomeomorph := Homeomorph.refl _
    over_base := fun z => (he z).1
    equivariant := fun z g => (he z).2.2 g |>.symm
    preserves_mark := fun z => (he z).2.1 }⟩

private def orbitCongr {J X W : Type u} [Group J] [TopologicalSpace X] [TopologicalSpace W]
    (A : RightAction J X) (B : RightAction J W) (e : X ≃ₜ W)
    (he : ∀ x g, e (A.act x g) = B.act (e x) g) :
    Quotient (orbitSetoid A) ≃ₜ Quotient (orbitSetoid B) where
  toFun := Quotient.map e (by
    rintro x _ ⟨g, rfl⟩
    exact ⟨g, (he x g).symm⟩)
  invFun := Quotient.map e.symm (by
    rintro w _ ⟨g, rfl⟩
    refine ⟨g, e.injective ?_⟩
    rw [he, e.apply_symm_apply, e.apply_symm_apply])
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (orbitMk A) (e.symm_apply_apply x)
  right_inv := by
    intro w
    induction w using Quotient.inductionOn with
    | _ w => exact congrArg (orbitMk B) (e.apply_symm_apply w)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp e.continuous)
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp e.symm.continuous)

private def differenceReMarkIso
    {G H K Y P Q R F : Type u} [Group G] [Group H] [CommGroup K] [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace F]
    {κ : G →* H} {P₀ : PrincipalBundle H Y P} (ι : K →* G) (h : CentralKernel ι κ)
    (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R) {P' : PrincipalBundle H Y F}
    (e : PrincipalIso P₀ P') (C : PrincipalBundle K Y (DifferenceTotal L L'))
    (C' : PrincipalBundle K Y (DifferenceTotal (changeMarking L e) (changeMarking L' e)))
    (hC : IsDifference ι L L' h C) (hC' : IsDifference ι (changeMarking L e) (changeMarking L' e) h C') :
    PrincipalIso C' C := by
  let toPairs : FibrePairs (changeMarking L e).mark (changeMarking L' e).mark ≃ₜ
      FibrePairs L.mark L'.mark :=
    Homeomorph.setCongr (by
      ext z
      change e.toHomeomorph (L.mark z.1) = e.toHomeomorph (L'.mark z.2) ↔ L.mark z.1 = L'.mark z.2
      exact e.toHomeomorph.injective.eq_iff)
  let iso := orbitCongr
    (Specs.Geo0702.Spin.Twisting.diagAction (changeMarking L e) (changeMarking L' e))
    (Specs.Geo0702.Spin.Twisting.diagAction L L') toPairs
    (fun _ _ => Subtype.ext rfl)
  refine { toHomeomorph := iso, over_base := ?_, equivariant := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hC.1 (toPairs z)).trans (hC'.1 z).symm
  · intro z k
    induction z using Quotient.inductionOn with
    | _ z =>
      change iso (C'.action.act (differenceMk (changeMarking L e) (changeMarking L' e) z) k) =
        C.action.act (differenceMk L L' (toPairs z)) k
      rw [hC.2, hC'.2]
      rfl


theorem differenceChangeMarking : Specs.Geo0702.Spin.Twisting.differenceChangeMarkingType := by
  intro G H K Y P Q R F _ _ _ _ _ _ _ _ _ _ _ κ P₀ ι h L L' P' e C C' hC hC'
  exact ⟨differenceReMarkIso ι h L L' e C C' hC hC'⟩

private def orbitHomeomorphOfMap {J X W : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    [TopologicalSpace W] (A : RightAction J X) (f : X → W)
    (hf : IsOpenQuotientMap f) (he : ∀ x y, f x = f y ↔ ∃ g, A.act x g = y) :
    Quotient (orbitSetoid A) ≃ₜ W := by
  let toFun : Quotient (orbitSetoid A) → W := Quotient.lift f (fun x y h => (he x y).2 h)
  have hb : Bijective toFun := by
    constructor
    · intro q w
      induction q using Quotient.inductionOn with
      | _ x =>
        induction w using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((he x y).1 h)
    · intro w
      obtain ⟨x, hx⟩ := hf.surjective w
      exact ⟨orbitMk A x, hx⟩
  let e := Equiv.ofBijective toFun hb
  refine ⟨e, continuous_orbitLift A _ hf.continuous, ?_⟩
  apply hf.continuous_comp_iff.mp
  have eq : e.symm ∘ f = orbitMk A := by
    funext x
    exact e.symm_apply_apply (orbitMk A x)
  change Continuous (e.symm ∘ f)
  rw [eq]
  exact continuous_quotient_mk'

private def pullOrbitMk {J X N Y : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    [TopologicalSpace N] (A : RightAction J X) (π : Quotient (orbitSetoid A) → Y) (f : N → Y) :
    FibrePairs f (π ∘ orbitMk A) → FibrePairs f π :=
  fun z => ⟨(z.val.1, orbitMk A z.val.2), z.property⟩

private theorem pullOrbitMk_open {J X N Y : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace X]
    [TopologicalSpace N] (A : RightAction J X) (π : Quotient (orbitSetoid A) → Y) (f : N → Y)
    (hq : IsOpenQuotientMap (orbitMk A)) : IsOpenQuotientMap (pullOrbitMk A π f) :=
  restrict_openQuotient (IsOpenQuotientMap.id.prodMap hq) {z : N × Quotient (orbitSetoid A) |
    f z.1 = π z.2}

section Pullback

open Specs.Geo0702.Spin.Twisting (diagAction)
variable {G H K Y P Q R E N : Type u} [Group G] [Group H] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E] [TopologicalSpace N]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (D : PrincipalBundle K Y E) (ι : K →* G) (f : N → Y) (hf : Continuous f)

private def contractPullbackPairs :
    FibrePairs (pullbackLift L f hf).bundle.proj (pullback D f hf).proj ≃ₜ
      FibrePairs f (contractProj ι L.bundle D ∘ orbitMk (contractAction ι L.bundle D)) where
  toFun z := ⟨(z.val.1.val.1, ⟨(z.val.1.val.2, z.val.2.val.2),
    z.val.1.property.symm.trans (congrArg f z.property |>.trans z.val.2.property)⟩),
    z.val.1.property⟩
  invFun z := ⟨(⟨(z.val.1, z.val.2.val.1), z.property⟩,
    ⟨(z.val.1, z.val.2.val.2), z.property.trans z.val.2.property⟩), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl)))
  right_inv _ := rfl
  continuous_toFun := by
    let q := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val :
      Continuous (fun z : FibrePairs (pullbackLift L f hf).bundle.proj (pullback D f hf).proj => z.val.1))
    let r := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val :
      Continuous (fun z : FibrePairs (pullbackLift L f hf).bundle.proj (pullback D f hf).proj => z.val.2))
    exact ((continuous_fst.comp q).prodMk
      (((continuous_snd.comp q).prodMk (continuous_snd.comp r)).subtype_mk _)).subtype_mk _
  continuous_invFun := by
    have h := continuous_subtype_val (p := fun z : N × FibrePairs L.bundle.proj D.proj =>
      f z.1 = (contractProj ι L.bundle D ∘ orbitMk (contractAction ι L.bundle D)) z.2)
    have hz := continuous_fst.comp h
    have hp := continuous_subtype_val.comp (continuous_snd.comp h)
    exact (((hz.prodMk (continuous_fst.comp hp)).subtype_mk _).prodMk
      ((hz.prodMk (continuous_snd.comp hp)).subtype_mk _)).subtype_mk _

private def differencePullbackPairs :
    FibrePairs (pullbackLift L f hf).mark (pullbackLift L' f hf).mark ≃ₜ
      FibrePairs f (differenceProj L L' ∘ orbitMk (diagAction L L')) where
  toFun z := ⟨(z.val.1.val.1, ⟨(z.val.1.val.2, z.val.2.val.2),
    congrArg (fun w : PullbackTotal P₀ f => w.val.2) z.property⟩), z.val.1.property⟩
  invFun z := ⟨(⟨(z.val.1, z.val.2.val.1), z.property⟩,
    ⟨(z.val.1, z.val.2.val.2), z.property.trans (fibre_base L L' z.val.2)⟩),
    Subtype.ext (Prod.ext rfl z.val.2.property)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext (congrArg (fun w : PullbackTotal P₀ f => w.val.1) z.property) rfl)))
  right_inv _ := rfl
  continuous_toFun := by
    let q := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val :
      Continuous (fun z : FibrePairs (pullbackLift L f hf).mark (pullbackLift L' f hf).mark => z.val.1))
    let r := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val :
      Continuous (fun z : FibrePairs (pullbackLift L f hf).mark (pullbackLift L' f hf).mark => z.val.2))
    exact ((continuous_fst.comp q).prodMk
      (((continuous_snd.comp q).prodMk (continuous_snd.comp r)).subtype_mk _)).subtype_mk _
  continuous_invFun := by
    have h := continuous_subtype_val
      (p := fun z : N × FibrePairs L.mark L'.mark => f z.1 = (differenceProj L L' ∘ orbitMk (diagAction L L')) z.2)
    have hz := continuous_fst.comp h
    have hp := continuous_subtype_val.comp (continuous_snd.comp h)
    exact (((hz.prodMk (continuous_fst.comp hp)).subtype_mk _).prodMk
      ((hz.prodMk (continuous_snd.comp hp)).subtype_mk _)).subtype_mk _

end Pullback


private def pullOrbitHomeomorph {J X W N Y : Type u} [Group J] [TopologicalSpace J]
    [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace N]
    (A : RightAction J X) (B : RightAction J W) (π : Quotient (orbitSetoid A) → Y) (f : N → Y)
    (hq : IsOpenQuotientMap (orbitMk A))
    (e : W ≃ₜ FibrePairs f (π ∘ orbitMk A))
    (he : ∀ w g, (e (B.act w g)).val = ((e w).val.1, A.act (e w).val.2 g)) :
    Quotient (orbitSetoid B) ≃ₜ FibrePairs f π := by
  let q := pullOrbitMk A π f
  refine orbitHomeomorphOfMap B (q ∘ e)
    ((pullOrbitMk_open A π f hq).comp ⟨e.surjective, e.continuous, e.isOpenMap⟩) ?_
  intro x y
  constructor
  · intro h
    have hn := congrArg (fun z : FibrePairs f π => z.val.1) h
    have hx := congrArg (fun z : FibrePairs f π => z.val.2) h
    obtain ⟨g, hg⟩ := Quotient.exact (show orbitMk A (e x).val.2 = orbitMk A (e y).val.2 from hx)
    exact ⟨g, e.injective (Subtype.ext ((he x g).trans (Prod.ext hn hg)))⟩
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    change ((e x).val.1, orbitMk A (e x).val.2) =
      ((e (B.act x g)).val.1, orbitMk A (e (B.act x g)).val.2)
    rw [he]
    exact Prod.ext rfl (Quotient.sound ⟨g, rfl⟩)

private def twistPullbackIso
    {G H K Y P Q E N : Type u} [Group G] [Group H] [CommGroup K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace N]
    {κ : G →* H} {P₀ : PrincipalBundle H Y P}
    (ι : K →* G) (L : MarkedLift κ P₀ Q)
    (D : PrincipalBundle K Y E) (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D))
    (hA : IsTwist ι D L A) (f : N → Y) (hf : Continuous f)
    (A' : MarkedLift κ (pullback P₀ f hf)
      (ContractTotal ι (pullbackLift L f hf).bundle (pullback D f hf)))
    (hA' : IsTwist ι (pullback D f hf) (pullbackLift L f hf) A') :
    MarkedIso A' (pullbackLift A f hf) := by
  have hp : ∀ z, contractProj ι L.bundle D z = A.bundle.proj z := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hA.1.1 z).symm
  let e := pullOrbitHomeomorph
    (contractAction ι L.bundle D) (contractAction ι (pullbackLift L f hf).bundle (pullback D f hf))
    (contractProj ι L.bundle D) f
    (orbitMk_open_of_translations _ (fun k =>
      (((L.bundle.continuous_action.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)).prodMk
      (D.continuous_action.comp
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))).subtype_mk
        (fun z => ((contractAction ι L.bundle D).act z k).property))))
    (contractPullbackPairs L D ι f hf) (fun _ _ => rfl)
  let e' : ContractTotal ι (pullbackLift L f hf).bundle (pullback D f hf) ≃ₜ
      PullbackTotal A.bundle f :=
    e.trans (Homeomorph.setCongr (by
      ext z; change (f z.1 = contractProj ι L.bundle D z.2) ↔ f z.1 = A.bundle.proj z.2
      rw [hp]))
  refine { toHomeomorph := e', over_base := ?_, equivariant := ?_, preserves_mark := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hA'.1.1 z).symm
  · intro z g
    induction z using Quotient.inductionOn with
    | _ z =>
      change e' (A'.bundle.action.act (contractMk ι _ _ z) g) =
        (pullbackLift A f hf).bundle.action.act (e' (contractMk ι _ _ z)) g
      rw [hA'.1.2]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (hA.1.2 (contractPullbackPairs L D ι f hf z).val.2 g).symm
  · intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      change (pullbackLift A f hf).mark (e' (contractMk ι _ _ z)) = A'.mark (contractMk ι _ _ z)
      rw [hA'.2]
      exact Subtype.ext (Prod.ext rfl (hA.2 (contractPullbackPairs L D ι f hf z).val.2))

theorem twistPullback : Specs.Geo0702.Spin.Twisting.twistPullbackType := by
  intro G H K Y P Q E N _ _ _ _ _ _ _ _ _ _ _ κ P₀ ι h L D A hA f hf A' hA'
  exact ⟨twistPullbackIso ι L D A hA f hf A' hA'⟩

private def differencePullbackIso
    {G H K Y P Q R N : Type u} [Group G] [Group H] [CommGroup K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace N]
    {κ : G →* H} {P₀ : PrincipalBundle H Y P}
    (ι : K →* G) (h : CentralKernel ι κ) (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
    (C : PrincipalBundle K Y (DifferenceTotal L L')) (hC : IsDifference ι L L' h C)
    (f : N → Y) (hf : Continuous f)
    (C' : PrincipalBundle K N (DifferenceTotal (pullbackLift L f hf) (pullbackLift L' f hf)))
    (hC' : IsDifference ι (pullbackLift L f hf) (pullbackLift L' f hf) h C') :
    PrincipalIso C' (pullback C f hf) := by
  have hp : ∀ z, differenceProj L L' z = C.proj z := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hC.1 z).symm
  let e := pullOrbitHomeomorph
    (Specs.Geo0702.Spin.Twisting.diagAction L L')
    (Specs.Geo0702.Spin.Twisting.diagAction (pullbackLift L f hf) (pullbackLift L' f hf))
    (differenceProj L L') f
    (orbitMk_open _ (continuous_diagAction L L'))
    (differencePullbackPairs L L' f hf) (fun _ _ => rfl)
  let e' : DifferenceTotal (pullbackLift L f hf) (pullbackLift L' f hf) ≃ₜ PullbackTotal C f :=
    e.trans (Homeomorph.setCongr (by
      ext z; change (f z.1 = differenceProj L L' z.2) ↔ f z.1 = C.proj z.2
      rw [hp]))
  refine { toHomeomorph := e', over_base := ?_, equivariant := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hC'.1 z).symm
  · intro z k
    induction z using Quotient.inductionOn with
    | _ z =>
      change e' (C'.action.act (differenceMk _ _ z) k) =
        (pullback C f hf).action.act (e' (differenceMk _ _ z)) k
      rw [hC'.2]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (hC.2 (differencePullbackPairs L L' f hf z).val.2 k).symm


theorem differencePullback : Specs.Geo0702.Spin.Twisting.differencePullbackType := by
  intro G H K Y P Q R N _ _ _ _ _ _ _ _ _ _ _ κ P₀ ι h L L' C hC f hf C' hC'
  exact ⟨differencePullbackIso ι h L L' C hC f hf C' hC'⟩

section Division

variable {J M X W : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace W]
  (B : PrincipalBundle J M X)

private def equivariantIso (D : PrincipalBundle J M W) (f : X → W) (hf : Continuous f)
    (base : ∀ x, D.proj (f x) = B.proj x)
    (act : ∀ x g, f (B.action.act x g) = D.action.act (f x) g) : PrincipalIso B D := by
  have hb : Bijective f := by
    constructor
    · intro x y eq
      let z : FibrePairs B.proj B.proj := ⟨(x, y),
        (base x).symm.trans ((congrArg D.proj eq).trans (base y))⟩
      have hy : B.action.act x (divide B z) = y := act_divide B z
      have hg : divide B z = 1 := action_free D (f x) (by rw [← act, hy, eq, D.action.act_one])
      rwa [hg, B.action.act_one] at hy
    · intro y
      obtain ⟨c, _, hc⟩ := B.covers (D.proj y)
      let x := chartPoint c ⟨D.proj y, hc⟩ 1
      let z : FibrePairs D.proj D.proj := ⟨(f x, y), (base _).trans (chartPoint_proj _ _ _)⟩
      exact ⟨B.action.act x (divide D z), (act _ _).trans (act_divide D z)⟩
  let e := Equiv.ofBijective f hb
  refine ⟨⟨e, hf, ?_⟩, base, act⟩
  change Continuous e.symm
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c, _, hc⟩ := B.covers (D.proj y)
  let U := D.proj ⁻¹' c.baseSet
  let x (w : U) := chartPoint c ⟨D.proj w.val, w.property⟩ 1
  let z (w : U) : FibrePairs D.proj D.proj := ⟨(f (x w), w.val),
    (base _).trans (chartPoint_proj _ _ _)⟩
  have hx : Continuous x := (continuous_chartPoint B c).comp
    (((D.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  have hz : Continuous z := ((hf.comp hx).prodMk continuous_subtype_val).subtype_mk _
  apply ContinuousOn.continuousAt _ ((c.isOpen_baseSet.preimage D.continuous_proj).mem_nhds hc)
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert B.continuous_action.comp (hx.prodMk ((continuous_divide D).comp hz)) using 1
  funext w
  apply e.injective
  change e (e.symm w.val) = f (B.action.act (x w) (divide D (z w)))
  rw [e.apply_symm_apply, act]
  exact (act_divide D (z w)).symm

end Division


section Inverse

open Specs.Geo0702.Spin.Twisting (diagAction topologicalInverseProp)
variable {G H K Y P Q R E : Type u} [Group G] [Group H] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (D : PrincipalBundle K Y E) (ι : K →* G)
  (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)) (hA : IsTwist ι D L A)

private theorem exists_lift_point (y : Y) : ∃ q, L.bundle.proj q = y := by
  obtain ⟨c, _, hc⟩ := L.bundle.covers y
  exact ⟨chartPoint c ⟨y, hc⟩ 1, chartPoint_proj _ _ _⟩

private def twistGraphPair (φ : MarkedIso A L') (z : FibrePairs L.bundle.proj D.proj) :
    FibrePairs L.mark L'.mark :=
  ⟨(z.val.1, φ.toHomeomorph (contractMk ι L.bundle D z)),
    (hA.2 z).symm.trans (φ.preserves_mark _).symm⟩

private def twistGraph (φ : MarkedIso A L') (e : E) : DifferenceTotal L L' :=
  let q := (exists_lift_point L (D.proj e)).choose
  differenceMk L L' (twistGraphPair L L' D ι A hA φ
    ⟨(q, e), (exists_lift_point L (D.proj e)).choose_spec⟩)

private theorem twistGraph_eq (φ : MarkedIso A L') (z : FibrePairs L.bundle.proj D.proj) :
    twistGraph L L' D ι A hA φ z.val.2 =
      differenceMk L L' (twistGraphPair L L' D ι A hA φ z) := by
  let e := z.val.2
  let q := (exists_lift_point L (D.proj e)).choose
  let z₀ : FibrePairs L.bundle.proj D.proj :=
    ⟨(q, e), (exists_lift_point L (D.proj e)).choose_spec⟩
  let p : FibrePairs L.bundle.proj L.bundle.proj := ⟨(q, z.val.1),
    z₀.property.trans z.property.symm⟩
  let g := divide L.bundle p
  have hg : L.bundle.action.act q g = z.val.1 := act_divide L.bundle p
  have hr : A.bundle.action.act (contractMk ι L.bundle D z₀) g = contractMk ι L.bundle D z :=
    (hA.1.2 z₀ g).trans (congrArg (contractMk ι L.bundle D) (Subtype.ext (Prod.ext hg rfl)))
  change differenceMk L L' (twistGraphPair L L' D ι A hA φ z₀) = _
  apply Quotient.sound
  refine ⟨g, Subtype.ext (Prod.ext hg ?_)⟩
  change L'.bundle.action.act (φ.toHomeomorph (contractMk ι L.bundle D z₀)) g =
    φ.toHomeomorph (contractMk ι L.bundle D z)
  exact (φ.equivariant _ _).symm.trans (congrArg φ.toHomeomorph hr)

private theorem continuous_twistGraph (φ : MarkedIso A L') :
    Continuous (twistGraph L L' D ι A hA φ) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  obtain ⟨c, _, hc⟩ := L.bundle.covers (D.proj e)
  let U := D.proj ⁻¹' c.baseSet
  let z (w : U) : FibrePairs L.bundle.proj D.proj :=
    ⟨(chartPoint c ⟨D.proj w.val, w.property⟩ 1, w.val), chartPoint_proj _ _ _⟩
  have hz : Continuous z := (((continuous_chartPoint L.bundle c).comp
    (((D.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)).prodMk
      continuous_subtype_val).subtype_mk _
  have hq : Continuous (fun w : U => (z w).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp hz)
  have hφ : Continuous (fun w : U => φ.toHomeomorph (contractMk ι L.bundle D (z w))) :=
    φ.toHomeomorph.continuous.comp (continuous_quotient_mk'.comp hz)
  apply ContinuousOn.continuousAt _ ((c.isOpen_baseSet.preimage D.continuous_proj).mem_nhds hc)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hp : Continuous (fun w : U => twistGraphPair L L' D ι A hA φ (z w)) :=
    (hq.prodMk hφ).subtype_mk (fun w => (twistGraphPair L L' D ι A hA φ (z w)).property)
  convert continuous_quotient_mk'.comp hp using 1
  exact funext (fun w => twistGraph_eq L L' D ι A hA φ (z w))

variable (h : CentralKernel ι κ)
  (C : PrincipalBundle K Y (DifferenceTotal L L')) (hC : IsDifference ι L L' h C)

private def isoOfTwist (φ : MarkedIso A L') : PrincipalIso D C := by
  apply equivariantIso D C (twistGraph L L' D ι A hA φ) (continuous_twistGraph L L' D ι A hA φ)
  · intro e
    obtain ⟨q, hq⟩ := exists_lift_point L (D.proj e)
    let z : FibrePairs L.bundle.proj D.proj := ⟨(q, e), hq⟩
    exact (congrArg C.proj (twistGraph_eq L L' D ι A hA φ z)).trans
      ((hC.1 (twistGraphPair L L' D ι A hA φ z)).trans hq)
  · intro e k
    obtain ⟨q, hq⟩ := exists_lift_point L (D.proj e)
    let z : FibrePairs L.bundle.proj D.proj := ⟨(q, e), hq⟩
    let z' : FibrePairs L.bundle.proj D.proj :=
      ⟨(q, D.action.act e k), hq.trans (D.proj_act _ _).symm⟩
    change twistGraph L L' D ι A hA φ z'.val.2 =
      C.action.act (twistGraph L L' D ι A hA φ z.val.2) k
    rw [twistGraph_eq L L' D ι A hA φ z', twistGraph_eq L L' D ι A hA φ z, hC.2]
    have eq : contractMk ι L.bundle D z' =
        A.bundle.action.act (contractMk ι L.bundle D z) (ι k) := by
      rw [hA.1.2]
      apply Quotient.sound
      refine ⟨k, Subtype.ext (Prod.ext rfl ?_)⟩
      change D.action.act (D.action.act e k) k⁻¹ = e
      rw [D.action.act_mul, mul_inv_cancel, D.action.act_one]
    refine congrArg (differenceMk L L') (Subtype.ext (Prod.ext rfl ?_))
    change φ.toHomeomorph (contractMk ι L.bundle D z') =
      L'.bundle.action.act (φ.toHomeomorph (contractMk ι L.bundle D z)) (ι k)
    rw [eq, φ.equivariant]

include hC in
private theorem exists_differenceRep (z : FibrePairs L.bundle.proj C.proj) :
    ∃ p : FibrePairs L.mark L'.mark, p.val.1 = z.val.1 ∧ differenceMk L L' p = z.val.2 := by
  obtain ⟨p, hp⟩ := (Quotient.mk_surjective (s := orbitSetoid (diagAction L L'))) z.val.2
  have eq : L.bundle.proj p.val.1 = L.bundle.proj z.val.1 :=
    (hC.1 p).symm.trans ((congrArg C.proj hp).trans z.property.symm)
  let g := divide L.bundle ⟨(p.val.1, z.val.1), eq⟩
  refine ⟨(diagAction L L').act p g, act_divide L.bundle ⟨(p.val.1, z.val.1), eq⟩, ?_⟩
  exact (Quotient.sound (s := orbitSetoid (diagAction L L')) ⟨g, rfl⟩).symm.trans hp

private def differenceEval (z : FibrePairs L.bundle.proj C.proj) : R :=
  (exists_differenceRep L L' ι h C hC z).choose.val.2

private theorem differenceEval_eq (z : FibrePairs L.bundle.proj C.proj)
    (p : FibrePairs L.mark L'.mark) (hp : p.val.1 = z.val.1) (hc : differenceMk L L' p = z.val.2) :
    differenceEval L L' ι h C hC z = p.val.2 := by
  let w := (exists_differenceRep L L' ι h C hC z).choose
  have hw := (exists_differenceRep L L' ι h C hC z).choose_spec
  obtain ⟨g, hg⟩ := Quotient.exact (hw.2.trans hc.symm)
  have he : L.bundle.action.act w.val.1 g = p.val.1 :=
    congrArg (fun p : FibrePairs L.mark L'.mark => p.val.1) hg
  have hg' : g = 1 := action_free L.bundle w.val.1
    (he.trans (hp.trans (hw.1.symm.trans (L.bundle.action.act_one _).symm)))
  have eq : L'.bundle.action.act w.val.2 g = p.val.2 :=
    congrArg (fun p : FibrePairs L.mark L'.mark => p.val.2) hg
  rwa [hg', L'.bundle.action.act_one] at eq

private theorem continuous_differenceEval : Continuous (differenceEval L L' ι h C hC) := by
  let U : Set (Q × DifferenceTotal L L') := {z | L.bundle.proj z.1 = C.proj z.2}
  let proj := Prod.map (id : Q → Q) (orbitMk (diagAction L L'))
  have hq : IsOpenQuotientMap proj :=
    IsOpenQuotientMap.id.prodMap (orbitMk_open _ (continuous_diagAction L L'))
  apply (restrict_openQuotient hq U).continuous_comp_iff.mp
  let z := fun w : proj ⁻¹' U => w.val.1
  let p := fun w : proj ⁻¹' U => w.val.2
  let t (w : proj ⁻¹' U) : FibrePairs L.bundle.proj L.bundle.proj :=
    ⟨((p w).val.1, z w), (hC.1 (p w)).symm.trans w.property.symm⟩
  have hz : Continuous z := continuous_fst.comp continuous_subtype_val
  have hp : Continuous p := continuous_snd.comp continuous_subtype_val
  have ht : Continuous t := (((continuous_fst.comp continuous_subtype_val).comp hp).prodMk hz).subtype_mk _
  have he : Continuous (fun w => L'.bundle.action.act (p w).val.2 (divide L.bundle (t w))) :=
    L'.bundle.continuous_action.comp (((continuous_snd.comp continuous_subtype_val).comp hp).prodMk
      ((continuous_divide L.bundle).comp ht))
  convert he using 1
  funext w
  let g := divide L.bundle (t w)
  let p' := (diagAction L L').act (p w) g
  exact differenceEval_eq L L' ι h C hC _ p' (act_divide L.bundle (t w))
    (Quotient.sound (s := orbitSetoid (diagAction L L')) ⟨g, rfl⟩).symm

private def evaluationPair (ψ : PrincipalIso D C) (z : FibrePairs L.bundle.proj D.proj) :
    FibrePairs L.bundle.proj C.proj :=
  ⟨(z.val.1, ψ.toHomeomorph z.val.2), z.property.trans (ψ.over_base _).symm⟩

private def twistEval (ψ : PrincipalIso D C) : ContractTotal ι L.bundle D → R :=
  Quotient.lift (fun z => differenceEval L L' ι h C hC (evaluationPair L L' D C ψ z)) (by
    rintro z _ ⟨k, rfl⟩
    let t := evaluationPair L L' D C ψ z
    let p := (exists_differenceRep L L' ι h C hC t).choose
    have hp := (exists_differenceRep L L' ι h C hC t).choose_spec
    let p₁ := differencePair ι h L L' p k⁻¹
    let p₂ := (diagAction L L').act p₁ (ι k)
    have he : differenceMk L L' p₂ = ψ.toHomeomorph (D.action.act z.val.2 k⁻¹) := calc
      _ = differenceMk L L' p₁ := (Quotient.sound (s := orbitSetoid (diagAction L L')) ⟨_, rfl⟩).symm
      _ = C.action.act (differenceMk L L' p) k⁻¹ := (hC.2 p _).symm
      _ = _ := by rw [hp.2]; exact (ψ.equivariant _ _).symm
    refine (differenceEval_eq L L' ι h C hC t p hp.1 hp.2).trans
      (?_ : p.val.2 = differenceEval L L' ι h C hC
        (evaluationPair L L' D C ψ ((contractAction ι L.bundle D).act z k)))
    rw [differenceEval_eq L L' ι h C hC
      (evaluationPair L L' D C ψ ((contractAction ι L.bundle D).act z k))
      p₂ (congrArg (fun q => L.bundle.action.act q (ι k)) hp.1) he]
    change p.val.2 = L'.bundle.action.act (L'.bundle.action.act p.val.2 (ι k⁻¹)) (ι k)
    rw [L'.bundle.action.act_mul, ← map_mul, inv_mul_cancel, map_one, L'.bundle.action.act_one])

private def twistIsoOfDifference (ψ : PrincipalIso D C) : MarkedIso A L' := by
  have hc : Continuous (twistEval L L' D ι h C hC ψ) :=
    continuous_orbitLift _ _ ((continuous_differenceEval L L' ι h C hC).comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        (ψ.toHomeomorph.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
  have hm (z : ContractTotal ι L.bundle D) : L'.mark (twistEval L L' D ι h C hC ψ z) = A.mark z := by
    induction z using Quotient.inductionOn with
    | _ z =>
      let t := evaluationPair L L' D C ψ z
      let p := (exists_differenceRep L L' ι h C hC t).choose
      have hp := (exists_differenceRep L L' ι h C hC t).choose_spec
      exact p.property.symm.trans ((congrArg L.mark hp.1).trans (hA.2 z).symm)
  refine ⟨equivariantIso A.bundle L'.bundle _ hc
    (fun z => (L'.over_base _).symm.trans ((congrArg P₀.proj (hm z)).trans (A.over_base z))) ?_, hm⟩
  intro z g
  induction z using Quotient.inductionOn with
  | _ z =>
    change twistEval L L' D ι h C hC ψ (A.bundle.action.act (contractMk ι L.bundle D z) g) = _
    rw [hA.1.2]
    let t := evaluationPair L L' D C ψ z
    let p := (exists_differenceRep L L' ι h C hC t).choose
    have hp := (exists_differenceRep L L' ι h C hC t).choose_spec
    let p' := (diagAction L L').act p g
    exact differenceEval_eq L L' ι h C hC _ p'
      (congrArg (fun q => L.bundle.action.act q g) hp.1)
      ((Quotient.sound (s := orbitSetoid (diagAction L L')) ⟨g, rfl⟩).symm.trans hp.2)

end Inverse

theorem twistDifference : Specs.Geo0702.Spin.Twisting.twistDifferenceType := by
  intro G H K Y P Q R E _ _ _ _ _ _ _ _ _ _ _ κ P₀ ι h L L' D A C hA hC
  exact ⟨fun ⟨φ⟩ => ⟨isoOfTwist L L' D ι A hA h C hC φ⟩,
    fun ⟨ψ⟩ => ⟨twistIsoOfDifference L L' D ι A hA h C hC ψ⟩⟩


section ClassBijection

open Specs.Geo0702.Spin.Twisting (BundleObject bundleClass liftClass)

variable {K Y E F : Type u} [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace F]

private def principalIsoSymm {B : PrincipalBundle K Y E} {D : PrincipalBundle K Y F}
    (e : PrincipalIso B D) : PrincipalIso D B where
  toHomeomorph := e.toHomeomorph.symm
  over_base p := by rw [← e.over_base, e.toHomeomorph.apply_symm_apply]
  equivariant p k := e.toHomeomorph.injective (by
    rw [e.toHomeomorph.apply_symm_apply, e.equivariant, e.toHomeomorph.apply_symm_apply])

private def principalIsoTrans {W : Type u} [TopologicalSpace W]
    {A : PrincipalBundle K Y E} {B : PrincipalBundle K Y F} {C : PrincipalBundle K Y W}
    (e : PrincipalIso A B) (f : PrincipalIso B C) : PrincipalIso A C where
  toHomeomorph := e.toHomeomorph.trans f.toHomeomorph
  over_base p := (f.over_base _).trans (e.over_base p)
  equivariant p k := (congrArg f.toHomeomorph (e.equivariant p k)).trans (f.equivariant _ _)

private abbrev kernelBundlesIso (A B : BundleObject K Y) : Prop :=
  letI := A.topology
  letI := B.topology
  Nonempty (PrincipalIso A.bundle B.bundle)

theorem bundleClass_eq_iff (B : PrincipalBundle K Y E) (D : PrincipalBundle K Y F) :
    bundleClass B = bundleClass D ↔ Nonempty (PrincipalIso B D) := by
  have eqv : Equivalence (kernelBundlesIso (K := K) (Y := Y)) := by
    constructor
    · intro A
      letI := A.topology
      exact ⟨⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩⟩
    · intro A B ⟨e⟩
      letI := A.topology
      letI := B.topology
      exact ⟨principalIsoSymm e⟩
    · intro A B C ⟨e⟩ ⟨f⟩
      letI := A.topology
      letI := B.topology
      letI := C.topology
      exact ⟨principalIsoTrans e f⟩
  change Quot.mk kernelBundlesIso ⟨E, inferInstance, B⟩ =
    Quot.mk kernelBundlesIso ⟨F, inferInstance, D⟩ ↔ Nonempty (PrincipalIso B D)
  exact ⟨fun he => eqv.eqvGen_iff.mp (Quot.eqvGen_exact he), fun h => Quot.sound h⟩

variable {G H P Q R : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (ι : K →* G) (h : CentralKernel ι κ)

private def chosenDifference (split : LocallySplit κ) :
    PrincipalBundle K Y (DifferenceTotal L L') :=
  (differenceBundle ι h split L L').choose

private theorem chosenDifference_spec (split : LocallySplit κ) :
    IsDifference ι L L' h (chosenDifference L L' ι h split) :=
  (differenceBundle ι h split L L').choose_spec

/-- For a fixed marked lift, the correspondence with kernel-bundle classes
is bijective. -/
noncomputable def differenceClassEquiv (split : LocallySplit κ) :
    MarkedIsoClass κ P₀ ≃ BundleClass K Y := by
  let diff : LiftObject κ P₀ → BundleClass K Y := fun A =>
    letI := A.topology
    bundleClass (chosenDifference L A.lift ι h split)
  have compare (A B : LiftObject κ P₀) : diff A = diff B ↔ A.Isomorphic B := by
    letI := A.topology
    letI := B.topology
    let D := chosenDifference L A.lift ι h split
    let C := chosenDifference L B.lift ι h split
    have hD := chosenDifference_spec L A.lift ι h split
    have hC := chosenDifference_spec L B.lift ι h split
    obtain ⟨T, hT⟩ := twistBundle ι h L D
    obtain ⟨t⟩ := (twistDifference ι h L A.lift D T D hT hD).2
      ⟨⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩⟩
    change bundleClass D = bundleClass C ↔ Nonempty (MarkedIso A.lift B.lift)
    rw [bundleClass_eq_iff, ← twistDifference ι h L B.lift D T C hT hC]
    exact ⟨fun ⟨e⟩ => ⟨MarkedIso.trans (MarkedIso.symm t) e⟩, fun ⟨e⟩ => ⟨MarkedIso.trans t e⟩⟩
  let fn : MarkedIsoClass κ P₀ → BundleClass K Y :=
    Quot.lift diff (fun A B hi => (compare A B).2 hi)
  apply Equiv.ofBijective fn
  constructor
  · intro A B
    induction A using Quot.ind with
    | _ A =>
      induction B using Quot.ind with
      | _ B => exact fun he => Quot.sound ((compare A B).1 he)
  · intro b
    induction b using Quot.ind with
    | _ D =>
      letI := D.topology
      obtain ⟨A, hA⟩ := twistBundle ι h L D.bundle
      refine ⟨liftClass A, ?_⟩
      let C := chosenDifference L A ι h split
      change bundleClass C = bundleClass D.bundle
      have hC := chosenDifference_spec L A ι h split
      exact ((bundleClass_eq_iff D.bundle C).2
        ((twistDifference ι h L A D.bundle A C hA hC).1 ⟨MarkedIso.refl A⟩)).symm

end ClassBijection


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

private theorem smooth_sections_pair
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LH HH R) (y : Y) :
    ∃ (U : Set Y) (hU : IsOpen U) (s : U → Q) (t : U → R), y ∈ U ∧
      (∀ x, B.proj (s x) = x.val) ∧ (∀ x, D.proj (t x) = x.val) ∧
      IsSmoothMap (openManifold S U hU) B.totalManifold s ∧
      IsSmoothMap (openManifold S U hU) D.totalManifold t := by
  obtain ⟨c, hc, hy⟩ := B.covers y
  obtain ⟨d, hd, hy'⟩ := D.covers y
  let U := c.baseSet ∩ d.baseSet
  have hU := c.isOpen_baseSet.inter d.isOpen_baseSet
  let s (x : U) := chartPoint c ⟨x.val, x.property.1⟩ 1
  let t (x : U) := chartPoint d ⟨x.val, x.property.2⟩ 1
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  have hs := smooth_to_open c.isOpen_baseSet Subtype.val hi (fun x : U => x.property.1)
  have ht := smooth_to_open d.isOpen_baseSet Subtype.val hi (fun x : U => x.property.2)
  exact ⟨U, hU, s, t, ⟨hy, hy'⟩, fun _ => chartPoint_proj _ _ _, fun _ => chartPoint_proj _ _ _,
    smooth_chartPoint B c hc _ _ hs (constant_smooth _ 1),
    smooth_chartPoint D d hd _ _ ht (constant_smooth _ 1)⟩

end SmoothLocalSections

theorem smoothTwistChangeMarking : Specs.Geo0702.Spin.Twisting.smoothTwistChangeMarkingType := by
  intro G H K Y P Q E F _ _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ
    ι L D P' j A A' hA hA'
  have hchanged : IsSmoothTwist ι D (smoothChangeMarking L j) (smoothChangeMarking A j) :=
    ⟨hA.1, fun z => congrArg j.toHomeomorph (hA.2 z)⟩
  obtain ⟨e, _⟩ := Geo0702.Spin.TwistingSmoothCoherence.smoothTwistCompare ι
    (smoothChangeMarking L j) D A' (smoothChangeMarking A j) hA' hchanged
  exact ⟨e⟩

section SmoothDifference

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open private smooth_to_open smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G H K Y P Q R F : Type u} [Group G] [Group H] [CommGroup K] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace F]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H} {LK : SmoothManifold k .euclidean K}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} {KK : LieGroupStructure LK}
  {κ : G →* H} {Pₛ : SmoothPrincipalBundle S LH HH P}
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)

private theorem smooth_commonSections (split : SmoothLocallySplit κ LG LH) (y : Y) :
    ∃ (U : Set Y) (hU : IsOpen U) (s : U → Q) (t : U → R), y ∈ U ∧
      (∀ x, L.bundle.proj (s x) = x.val) ∧ (∀ x, L'.bundle.proj (t x) = x.val) ∧
      (∀ x, L.mark (s x) = L'.mark (t x)) ∧
      IsSmoothMap (openManifold S U hU) L.bundle.totalManifold s ∧
      IsSmoothMap (openManifold S U hU) L'.bundle.totalManifold t := by
  obtain ⟨W, hW, s, t, hy, hs, ht, hss, hts⟩ := smooth_sections_pair L.bundle L'.bundle y
  have hp (w : W) : Pₛ.proj (L'.mark (t w)) = Pₛ.proj (L.mark (s w)) :=
    ((L'.over_base _).trans (ht w)).trans ((L.over_base _).trans (hs w)).symm
  let ratio (w : W) := divide Pₛ.toPrincipalBundle ⟨(L'.mark (t w), L.mark (s w)), hp w⟩
  have hr : IsSmoothMap (openManifold S W hW) LH ratio := smooth_divide_along Pₛ _ _
    (smooth_comp hts L'.smooth_mark) (smooth_comp hss L.smooth_mark) hp
  obtain ⟨V, hV, hyV, lift, hlift, hlift'⟩ := split (ratio ⟨y, hy⟩)
  let U : Set Y := Subtype.val '' (ratio ⁻¹' V)
  have hU := hW.isOpenMap_subtype_val _ (hV.preimage (continuous_iff_continuousAt.mpr fun w => (hr w).1))
  let intoW (x : U) : W := ⟨x.val, by
    obtain ⟨w, _, hw⟩ := x.property
    exact hw ▸ w.property⟩
  have hrV (x : U) : ratio (intoW x) ∈ V := by
    obtain ⟨w, hw, hwe⟩ := x.property
    have e : intoW x = w := Subtype.ext hwe.symm
    rwa [e]
  let v (x : U) : V := ⟨ratio (intoW x), hrV x⟩
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  have hw : IsSmoothMap (openManifold S U hU) (openManifold S W hW) intoW :=
    smooth_to_open hW Subtype.val hi (fun x : U => (intoW x).property)
  have hv : IsSmoothMap (openManifold S U hU) (openManifold LH V hV) v :=
    smooth_to_open hV _ (smooth_comp hw hr) hrV
  refine ⟨U, hU, s ∘ intoW, fun x => L'.bundle.action.act (t (intoW x)) (lift (v x)),
    ⟨_, hyV, rfl⟩, fun x => hs (intoW x),
    fun x => (L'.bundle.proj_act _ _).trans (ht (intoW x)), ?_,
    smooth_comp (f := intoW) (g := s) hw hss, smooth_act L'.bundle _ _ (smooth_comp hw hts) (smooth_comp hv hlift)⟩
  intro x
  change L.mark (s (intoW x)) = L'.mark (L'.bundle.action.act (t (intoW x)) (lift (v x)))
  rw [L'.equivariant, hlift']
  exact (act_divide Pₛ.toPrincipalBundle
    ⟨(L'.mark (t (intoW x)), L.mark (s (intoW x))), hp (intoW x)⟩).symm

end SmoothDifference


theorem smoothDifferenceChangeMarking : Specs.Geo0702.Spin.Twisting.smoothDifferenceChangeMarkingType := by
  intro G H K Y P Q R F _ _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ
    ι h split L L' P' j C C' hC hC'
  let e := differenceReMarkIso ι h.toCentralKernel L.toMarkedLift L'.toMarkedLift
    j.toPrincipalIso C.toPrincipalBundle C'.toPrincipalBundle hC.1 hC'.1
  let e' := principalIsoSymm e
  refine ⟨{ toPrincipalIso := e, smooth_toFun := ?_, smooth_invFun := ?_ }⟩
  · apply smooth_equivariant_of_sections C' C (MonoidHom.id K)
      (_root_.SmoothManifolds.manifoldContDiff_id _ _ LK.smoothStructure.property.1)
      e.toHomeomorph e.equivariant
    intro y
    obtain ⟨U, hU, q, r, hy, hq, hr, hm, hqs, hrs⟩ := smooth_commonSections L L' split y
    let z (x : U) : FibrePairs (smoothChangeMarking L j).mark (smoothChangeMarking L' j).mark :=
      ⟨(q x, r x), congrArg j.toHomeomorph (hm x)⟩
    let s (x : U) := differenceMk (smoothChangeMarking L j).toMarkedLift
      (smoothChangeMarking L' j).toMarkedLift (z x)
    refine ⟨U, hU, s, hy, fun x => (hC'.1.1 (z x)).trans (hq x),
      hC'.2 U hU q r hq hr (fun x => (z x).property) hqs hrs, ?_⟩
    exact hC.2 U hU q r hq hr hm hqs hrs
  · apply smooth_equivariant_of_sections C C' (MonoidHom.id K)
      (_root_.SmoothManifolds.manifoldContDiff_id _ _ LK.smoothStructure.property.1)
      e'.toHomeomorph e'.equivariant
    intro y
    obtain ⟨U, hU, q, r, hy, hq, hr, hm, hqs, hrs⟩ := smooth_commonSections L L' split y
    let z (x : U) : FibrePairs L.mark L'.mark := ⟨(q x, r x), hm x⟩
    let s (x : U) := differenceMk L.toMarkedLift L'.toMarkedLift (z x)
    refine ⟨U, hU, s, hy, fun x => (hC.1.1 (z x)).trans (hq x), hC.2 U hU q r hq hr hm hqs hrs, ?_⟩
    exact hC'.2 U hU q r hq hr (fun x => congrArg j.toHomeomorph (hm x)) hqs hrs


section SmoothInverse

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G Y Q R : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace R]
  {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}

private theorem smooth_inverse_of_principalIso
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LG GG R)
    (e : PrincipalIso B.toPrincipalBundle D.toPrincipalBundle)
    (he : IsSmoothMap B.totalManifold D.totalManifold e.toHomeomorph) :
    IsSmoothMap D.totalManifold B.totalManifold e.toHomeomorph.symm := by
  let e' : PrincipalIso D.toPrincipalBundle B.toPrincipalBundle :=
    equivariantIso D.toPrincipalBundle B.toPrincipalBundle e.toHomeomorph.symm
      e.toHomeomorph.symm.continuous
      (fun p => by rw [← e.over_base, e.toHomeomorph.apply_symm_apply])
      (fun p g => e.toHomeomorph.injective (by
        rw [e.toHomeomorph.apply_symm_apply, e.equivariant, e.toHomeomorph.apply_symm_apply]))
  apply smooth_equivariant_of_sections D B (MonoidHom.id G)
    (manifoldContDiff_id _ _ LG.smoothStructure.property.1) e'.toHomeomorph e'.equivariant
  intro y
  obtain ⟨U, hU, s, t, hy, hs, ht, hss, hts⟩ := smooth_sections_pair B D y
  have hp (x : U) : D.proj (e.toHomeomorph (s x)) = D.proj (t x) :=
    (e.over_base _).trans ((hs x).trans (ht x).symm)
  let u (x : U) := divide D.toPrincipalBundle ⟨(e.toHomeomorph (s x), t x), hp x⟩
  have hdiv := smooth_divide_along D (fun x => e.toHomeomorph (s x)) t
    (smooth_comp (g := e.toHomeomorph) hss he) hts hp
  refine ⟨U, hU, t, hy, ht, hts, ?_⟩
  have eq : (e'.toHomeomorph ∘ t) = fun x => B.action.act (s x) (u x) := by
    funext x
    apply e.toHomeomorph.injective
    change e.toHomeomorph (e.toHomeomorph.symm (t x)) = _
    rw [e.toHomeomorph.apply_symm_apply, e.equivariant]
    exact (act_divide D.toPrincipalBundle ⟨(e.toHomeomorph (s x), t x), hp x⟩).symm
  rw [eq]
  exact smooth_act B s u hss hdiv

end SmoothInverse

open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

theorem smoothTwistDifference : Specs.Geo0702.Spin.Twisting.smoothTwistDifferenceType := by
  intro G H K Y P Q R E _ _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ
    ι h split L L' D A C hA hC
  let l := L.toMarkedLift
  let l' := L'.toMarkedLift
  let d := D.toPrincipalBundle
  let a₀ := A.toMarkedLift
  let c := C.toPrincipalBundle
  have ha : IsTwist ι d l a₀ := ⟨hA.1.1, hA.2⟩
  have hc : IsDifference ι l l' h.toCentralKernel c := hC.1
  constructor
  · rintro ⟨φ⟩
    let ψ := isoOfTwist l l' d ι a₀ ha h.toCentralKernel c hc φ.toMarkedIso
    have hψ : _root_.SmoothManifolds.MapData.IsSmoothMap D.totalManifold C.totalManifold ψ.toHomeomorph := by
      apply smooth_equivariant_of_sections D C (MonoidHom.id K)
        (_root_.SmoothManifolds.manifoldContDiff_id _ _ LK.smoothStructure.property.1)
        ψ.toHomeomorph ψ.equivariant
      intro y
      obtain ⟨U, hU, q, e, hy, hq, he, hqs, hes⟩ := smooth_sections_pair L.bundle D y
      let pair (x : U) : FibrePairs l.bundle.proj d.proj := ⟨(q x, e x), (hq x).trans (he x).symm⟩
      let s (x : U) := contractMk ι l.bundle d (pair x)
      let t (x : U) := φ.toHomeomorph (s x)
      have ht (x : U) : L'.bundle.proj (t x) = x.val :=
        (φ.over_base (s x)).trans ((ha.1.1 (pair x)).trans (hq x))
      have hm (x : U) : L.mark (q x) = L'.mark (t x) :=
        (ha.2 (pair x)).symm.trans (φ.preserves_mark (s x)).symm
      have hs := hA.1.2 U hU q e hq he hqs hes
      have hts := smooth_comp (f := s) (g := φ.toHomeomorph) hs φ.smooth_toFun
      refine ⟨U, hU, e, hy, he, hes, ?_⟩
      have eq : ψ.toHomeomorph ∘ e = fun x =>
          differenceMk l l' ⟨(q x, t x), hm x⟩ := by
        funext x
        exact twistGraph_eq l l' d ι a₀ ha φ.toMarkedIso (pair x)
      rw [eq]
      exact hC.2 U hU q t hq ht hm hqs hts
    exact ⟨⟨ψ, hψ, smooth_inverse_of_principalIso D C ψ hψ⟩⟩
  · rintro ⟨ψ⟩
    let φ := twistIsoOfDifference l l' d ι a₀ ha h.toCentralKernel c hc ψ.toPrincipalIso
    have hφ : _root_.SmoothManifolds.MapData.IsSmoothMap A.bundle.totalManifold L'.bundle.totalManifold
        φ.toHomeomorph := by
      apply smooth_equivariant_of_sections A.bundle L'.bundle (MonoidHom.id G)
        (_root_.SmoothManifolds.manifoldContDiff_id _ _ LG.smoothStructure.property.1)
        φ.toHomeomorph φ.equivariant
      intro y
      -- Use a common marked pair of local sections and restrict a kernel chart to its domain.
      obtain ⟨W, hW, q, r, hy, hq, hr, hm, hqs, hrs⟩ := smooth_commonSections L L' split y
      obtain ⟨kchart, hchart, hk⟩ := D.covers y
      let U := W ∩ kchart.baseSet
      have hU := hW.inter kchart.isOpen_baseSet
      let intoW (x : U) : W := ⟨x.val, x.property.1⟩
      let intoK (x : U) : kchart.baseSet := ⟨x.val, x.property.2⟩
      have hi := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
      have hw := smooth_to_open hW Subtype.val hi (fun x : U => x.property.1)
      have hk' := smooth_to_open kchart.isOpen_baseSet Subtype.val hi (fun x : U => x.property.2)
      let qu := q ∘ intoW
      let ru := r ∘ intoW
      let eu (x : U) := chartPoint kchart (intoK x) 1
      have hqu : ∀ x : U, L.bundle.proj (qu x) = x.val := fun x => hq (intoW x)
      have hru : ∀ x : U, L'.bundle.proj (ru x) = x.val := fun x => hr (intoW x)
      have heu : ∀ x : U, D.proj (eu x) = x.val := fun x => chartPoint_proj _ _ _
      have hqus := smooth_comp (f := intoW) (g := q) hw hqs
      have hrus := smooth_comp (f := intoW) (g := r) hw hrs
      have heus := smooth_chartPoint D kchart hchart intoK (fun _ => 1) hk'
        (_root_.SmoothManifolds.LieBrackets.constant_smooth _ 1)
      let p (x : U) : FibrePairs l.mark l'.mark := ⟨(qu x, ru x), hm (intoW x)⟩
      let c₀ (x : U) := differenceMk l l' (p x)
      let c₁ (x : U) := ψ.toHomeomorph (eu x)
      have hp (x : U) : C.proj (c₀ x) = C.proj (c₁ x) :=
        ((hc.1 (p x)).trans (hqu x)).trans ((ψ.over_base _).trans (heu x)).symm
      have hc₀ := hC.2 U hU qu ru hqu hru (fun x => (p x).property) hqus hrus
      have hc₁ := smooth_comp (f := eu) (g := ψ.toHomeomorph) heus ψ.smooth_toFun
      let u (x : U) := divide c ⟨(c₀ x, c₁ x), hp x⟩
      have hu := smooth_divide_along C c₀ c₁ hc₀ hc₁ hp
      let z (x : U) : FibrePairs l.bundle.proj d.proj := ⟨(qu x, eu x), (hqu x).trans (heu x).symm⟩
      let s (x : U) := contractMk ι l.bundle d (z x)
      refine ⟨U, hU, s, ⟨hy, hk⟩, fun x => (ha.1.1 (z x)).trans (hqu x),
        hA.1.2 U hU qu eu hqu heu hqus heus, ?_⟩
      have eq : φ.toHomeomorph ∘ s = fun x => L'.bundle.action.act (ru x) (ι (u x)) := by
        funext x
        let p' := differencePair ι h.toCentralKernel l l' (p x) (u x)
        change differenceEval l l' ι h.toCentralKernel c hc
            (evaluationPair l l' d c ψ.toPrincipalIso (z x)) = p'.val.2
        exact differenceEval_eq l l' ι h.toCentralKernel c hc _ p' rfl
          ((hc.2 (p x) (u x)).symm.trans (act_divide c ⟨(c₀ x, c₁ x), hp x⟩))
      erw [eq]
      exact smooth_act L'.bundle ru (fun x => ι (u x)) hrus
        (smooth_comp (f := u) (g := ι) hu h.smooth_inclusion)
    exact ⟨⟨φ, hφ, smooth_inverse_of_principalIso A.bundle L'.bundle φ.toPrincipalIso hφ⟩⟩


section SectionCharts

open Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open private smooth_of_restrictions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {J M X : Type u} [Group J] [TopologicalSpace J] [TopologicalSpace M]
  [TopologicalSpace X] {n d : ℕ} {a : ModelKind}
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean J} {H : LieGroupStructure L}

/-- A family of admissible local sections whose pairwise changes of frame are
smooth after smooth reparametrization. -/
private structure SmoothSections (B : PrincipalBundle J M X) (S : SmoothManifold n a M)
    (L : SmoothManifold d .euclidean J) where
  section_ok : (U : Set M) → IsOpen U → (U → X) → Prop
  over_base : ∀ {U hU s}, section_ok U hU s → ∀ x, B.proj (s x) = x.val
  continuous_section : ∀ {U hU s}, section_ok U hU s → Continuous s
  cover : ∀ y, ∃ U hU s, y ∈ U ∧ section_ok U hU s
  change_smooth :
    ∀ {U V hU hV s t}, (hs : section_ok U hU s) → (ht : section_ok V hV t) →
    ∀ {W : Type u} [TopologicalSpace W] {m : ℕ} {b : ModelKind} {T : SmoothManifold m b W}
      (f : W → U) (g : W → V) (he : ∀ x, (f x).val = (g x).val),
    IsSmoothMap T (openManifold S U hU) f → IsSmoothMap T (openManifold S V hV) g →
    IsSmoothMap T L (fun x => divide B ⟨(s (f x), t (g x)),
      (over_base hs _).trans ((he x).trans (over_base ht _).symm)⟩)

private theorem SmoothSections.exists_bundle
    {B : PrincipalBundle J M X} (F : SmoothSections B S L) :
    ∃ D : SmoothPrincipalBundle S L H X,
      (∀ x, D.proj x = B.proj x) ∧ (∀ x g, D.action.act x g = B.action.act x g) ∧
      ∀ {U hU s}, F.section_ok U hU s → IsSmoothMap (openManifold S U hU) D.totalManifold s := by
  let V : Cover M M := {
    U := fun y => (F.cover y).choose
    isOpen_U := fun y => (F.cover y).choose_spec.choose
    covers := fun y => ⟨y, (F.cover y).choose_spec.choose_spec.choose_spec.1⟩ }
  let s (i : M) := (F.cover i).choose_spec.choose_spec.choose
  have hs (i : M) : F.section_ok (V.U i) (V.isOpen_U i) (s i) :=
    (F.cover i).choose_spec.choose_spec.choose_spec.2
  have hbase (i : M) := F.over_base (hs i)
  have ht (i j : M) :
      IsSmoothMap (openManifold S (V.U i ∩ V.U j) ((V.isOpen_U i).inter (V.isOpen_U j))) L
        (fun x => divide B ⟨(s i ⟨x.val, x.property.1⟩, s j ⟨x.val, x.property.2⟩),
          (hbase i ⟨x.val, x.property.1⟩).trans (hbase j ⟨x.val, x.property.2⟩).symm⟩) := by
    have hi := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S (V.U i ∩ V.U j)
      ((V.isOpen_U i).inter (V.isOpen_U j))).choose_spec.2.2
    exact F.change_smooth (hs i) (hs j) (fun x : ↥(V.U i ∩ V.U j) => ⟨x.val, x.property.1⟩)
      (fun x : ↥(V.U i ∩ V.U j) => ⟨x.val, x.property.2⟩) (fun _ => rfl)
      (smooth_to_open (V.isOpen_U i) Subtype.val hi (fun x => x.property.1))
      (smooth_to_open (V.isOpen_U j) Subtype.val hi (fun x => x.property.2))
  obtain ⟨D, hDp, hDa, hDs⟩ :=
    smoothBundleFromSections (H := H) B V s hbase (fun i => F.continuous_section (hs i)) ht
  refine ⟨D, hDp, hDa, ?_⟩
  intro U hU t ht
  let O (i : M) := (Subtype.val : U → M) ⁻¹' V.U i
  have hO (i : M) : IsOpen (O i) := (V.isOpen_U i).preimage continuous_subtype_val
  apply smooth_of_restrictions O hO (fun x => V.covers x.val)
  intro i
  have hi := (_root_.SmoothManifolds.exists_openSubset_smoothManifold
    (openManifold S U hU) (O i) (hO i)).choose_spec.2.2
  have hj := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  let x (w : O i) : V.U i := ⟨w.val.val, w.property⟩
  have hx : IsSmoothMap (openManifold (openManifold S U hU) (O i) (hO i))
      (openManifold S (V.U i) (V.isOpen_U i)) x :=
    smooth_to_open (V.isOpen_U i) (fun w : O i => w.val.val)
      (smooth_comp (f := Subtype.val) (g := Subtype.val) hi hj) (fun w => w.property)
  let div (w : O i) :=
    divide B ⟨(s i (x w), t w.val), (hbase i (x w)).trans (F.over_base ht w.val).symm⟩
  have hd := F.change_smooth (hs i) ht x Subtype.val (fun _ => rfl) hx hi
  have hsi := smooth_comp (f := x) (g := s i) hx (hDs i)
  have he (w : O i) : D.action.act (s i (x w)) (div w) = t w.val :=
    (hDa _ _).trans (act_divide B
      ⟨(s i (x w), t w.val), (hbase i (x w)).trans (F.over_base ht w.val).symm⟩)
  rw [show (fun w : O i => t w.val) = (fun w => D.action.act (s i (x w)) (div w)) from funext (fun w => (he w).symm)]
  exact smooth_act D (fun w => s i (x w)) div hsi hd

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

private def contractSmoothSections (Bₛ : SmoothPrincipalBundle S LG GG Q)
    (Dₛ : SmoothPrincipalBundle S LK KK E) (ι : K →* G) (hι : IsSmoothMap LK LG ι)
    (C : PrincipalBundle G Y (ContractTotal ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle))
    (hC : IsContract ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle C) : SmoothSections C S LG where
  section_ok U hU s :=
    ∃ (q : U → Q) (e : U → E) (hq : ∀ x, Bₛ.proj (q x) = x.val) (he : ∀ x, Dₛ.proj (e x) = x.val),
      IsSmoothMap (openManifold S U hU) Bₛ.totalManifold q ∧
      IsSmoothMap (openManifold S U hU) Dₛ.totalManifold e ∧
      ∀ x, s x = contractMk ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle
        ⟨(q x, e x), (hq x).trans (he x).symm⟩
  over_base := by
    rintro U hU s ⟨q, e, hq, he, hsq, hse, eq⟩ x
    rw [eq]
    exact (hC.1 _).trans (hq x)
  continuous_section := by
    rintro U hU s ⟨q, e, hq, he, hsq, hse, eq⟩
    rw [funext eq]
    have hq' := continuous_iff_continuousAt.mpr fun x => (hsq x).1
    have he' := continuous_iff_continuousAt.mpr fun x => (hse x).1
    exact continuous_quotient_mk'.comp ((hq'.prodMk he').subtype_mk _)
  cover := by
    intro y
    obtain ⟨U, hU, q, e, hy, hq, he, hqs, hes⟩ := smooth_sections_pair Bₛ Dₛ y
    exact ⟨U, hU, _, hy, q, e, hq, he, hqs, hes, fun _ => rfl⟩
  change_smooth := by
    rintro U V hU hV s t ⟨q, e, hq, he, hsq, hse, eq⟩
      ⟨q', e', hq', he', hsq', hse', eq'⟩ W _ m b T f g hb hf hg
    have hB (x : W) : Bₛ.proj (q (f x)) = Bₛ.proj (q' (g x)) :=
      (hq _).trans ((hb x).trans (hq' _).symm)
    have hD (x : W) : Dₛ.proj (e (f x)) = Dₛ.proj (e' (g x)) :=
      (he _).trans ((hb x).trans (he' _).symm)
    let a (x : W) := divide Bₛ.toPrincipalBundle ⟨(q (f x), q' (g x)), hB x⟩
    let b (x : W) := divide Dₛ.toPrincipalBundle ⟨(e (f x), e' (g x)), hD x⟩
    have ha := smooth_divide_along Bₛ (fun x => q (f x)) (fun x => q' (g x))
      (smooth_comp (g := q) hf hsq) (smooth_comp (g := q') hg hsq') hB
    have hb' := smooth_divide_along Dₛ (fun x => e (f x)) (fun x => e' (g x))
      (smooth_comp (g := e) hf hse) (smooth_comp (g := e') hg hse') hD
    have eqdiv (x : W) (h : C.proj (s (f x)) = C.proj (t (g x))) :
        divide C ⟨(s (f x), t (g x)), h⟩ = a x * ι (b x) := by
      let p : FibrePairs Bₛ.proj Dₛ.proj := ⟨(q (f x), e (f x)), (hq _).trans (he _).symm⟩
      let q₀ : FibrePairs Bₛ.proj Dₛ.proj := ⟨(q' (g x), e' (g x)), (hq' _).trans (he' _).symm⟩
      have eQ : (⟨(s (f x), t (g x)), h⟩ : FibrePairs C.proj C.proj) =
          ⟨(contractMk ι _ _ p, contractMk ι _ _ q₀), (hC.1 p).trans ((hB x).trans (hC.1 q₀).symm)⟩ :=
        Subtype.ext (Prod.ext (eq _) (eq' _))
      exact (congrArg (divide C) eQ).trans (contract_divide _ _ ι C hC p q₀ (hB x))
    have hs := smooth_mul (H := GG) a (fun x => ι (b x)) ha (smooth_comp (f := b) (g := ι) hb' hι)
    convert hs using 1
    exact funext (fun x => eqdiv x _)

end SmoothContractConstruction

theorem smoothContractBundle : Specs.Geo0702.Spin.Twisting.smoothContractBundleType := by
  intro G K Y Q E _ _ _ _ _ _ _ n d k a S LG LK GG KK ι hc hι B D
  have hcont := continuous_iff_continuousAt.mpr (fun x => (hι x).1)
  obtain ⟨C, hC⟩ := contractBundle ι hc hcont B.toPrincipalBundle D.toPrincipalBundle
  let F := contractSmoothSections B D ι hι C hC
  obtain ⟨A, hp, ha, hs⟩ := SmoothSections.exists_bundle (H := GG) F
  refine ⟨A, ⟨fun z => (hp _).trans (hC.1 z), fun z g => (ha _ _).trans (hC.2 z g)⟩, ?_⟩
  intro U hU q e hq he hqs hes
  exact hs (show F.section_ok U hU _ from ⟨q, e, hq, he, hqs, hes, fun _ => rfl⟩)

theorem smoothTwistBundle : Specs.Geo0702.Spin.Twisting.smoothTwistBundleType := by
  intro G H K Y P Q E _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ ι h L D
  obtain ⟨A, hA⟩ := smoothContractBundle ι h.central h.smooth_inclusion L.bundle D
  let mark : ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle → P :=
    Quotient.lift (fun z => L.mark z.val.1) (by
      rintro z _ ⟨k, rfl⟩
      change L.mark z.val.1 = L.mark (L.bundle.action.act z.val.1 (ι k))
      rw [L.equivariant, kernel_maps_one ι h.toCentralKernel, Pₛ.action.act_one])
  have he z g : mark (A.action.act z g) = Pₛ.action.act (mark z) (κ g) := by
    induction z using Quotient.inductionOn with
    | _ z =>
      change mark (A.action.act (contractMk ι _ _ z) g) = _
      rw [hA.1.2]
      exact L.equivariant _ _
  refine ⟨{
    bundle := A
    smooth_hom := L.smooth_hom
    mark := mark
    continuous_mark := continuous_orbitLift _ _
      (L.continuous_mark.comp (continuous_fst.comp continuous_subtype_val))
    smooth_mark := ?_
    over_base := ?_
    equivariant := he }, hA, fun _ => rfl⟩
  · apply smooth_equivariant_of_sections A Pₛ κ L.smooth_hom mark he
    intro y
    obtain ⟨U, hU, q, e, hy, hq, he, hqs, hes⟩ := smooth_sections_pair L.bundle D y
    let s (x : U) := contractMk ι L.bundle.toPrincipalBundle D.toPrincipalBundle
      ⟨(q x, e x), (hq x).trans (he x).symm⟩
    exact ⟨U, hU, s, hy, fun x => (hA.1.1 _).trans (hq x),
      hA.2 U hU q e hq he hqs hes, smooth_comp (g := L.mark) hqs L.smooth_mark⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (L.over_base _).trans (hA.1.1 z).symm


section SmoothDifferenceConstruction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Spin.Twisting (diagAction)

variable {G H K Y P Q R : Type u} [Group G] [Group H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (ι : K →* G) (h : CentralKernel ι κ)
  (C : PrincipalBundle K Y (DifferenceTotal L L')) (hC : IsDifference ι L L' h C)

private theorem difference_divide (x y : FibrePairs L.mark L'.mark)
    (hp : L.bundle.proj x.val.1 = L.bundle.proj y.val.1) :
    ι (divide C ⟨(differenceMk L L' x, differenceMk L L' y),
      (hC.1 x).trans (hp.trans (hC.1 y).symm)⟩) =
      divide L'.bundle ⟨(x.val.2, y.val.2), (fibre_base L L' x).symm.trans
        (hp.trans (fibre_base L L' y))⟩ * (divide L.bundle ⟨(x.val.1, y.val.1), hp⟩)⁻¹ := by
  let p : FibrePairs L.bundle.proj L.bundle.proj := ⟨(x.val.1, y.val.1), hp⟩
  let q : FibrePairs L'.bundle.proj L'.bundle.proj := ⟨(x.val.2, y.val.2),
    (fibre_base L L' x).symm.trans (hp.trans (fibre_base L L' y))⟩
  let r : FibrePairs C.proj C.proj := ⟨(differenceMk L L' x, differenceMk L L' y),
    (hC.1 x).trans (hp.trans (hC.1 y).symm)⟩
  let k := divide C r
  have he : differenceMk L L' (differencePair ι h L L' x k) = differenceMk L L' y :=
    (hC.2 x k).symm.trans (act_divide C r)
  obtain ⟨g, hg⟩ := Quotient.exact he
  have eq₁ : L.bundle.action.act x.val.1 g = y.val.1 :=
    congrArg (fun z : FibrePairs L.mark L'.mark => z.val.1) hg
  have eq₂ : L'.bundle.action.act (L'.bundle.action.act x.val.2 (ι k)) g = y.val.2 :=
    congrArg (fun z : FibrePairs L.mark L'.mark => z.val.2) hg
  have h₁ : g = divide L.bundle p := action_free L.bundle x.val.1
    (eq₁.trans (act_divide L.bundle p).symm)
  have h₂ : ι k * g = divide L'.bundle q := action_free L'.bundle x.val.2
    (((L'.bundle.action.act_mul _ _ _).symm.trans eq₂).trans (act_divide L'.bundle q).symm)
  change ι k = divide L'.bundle q * (divide L.bundle p)⁻¹
  rw [← h₂, ← h₁, mul_inv_cancel_right]

end SmoothDifferenceConstruction

section SmoothDifferenceAtlas

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

variable {G H K Y P Q R : Type u} [Group G] [Group H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} (ι : K →* G)

variable {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P}

private def differenceSmoothSections
    (Lₛ : SmoothMarkedLift κ Pₛ LG GG Q) (L'ₛ : SmoothMarkedLift κ Pₛ LG GG R)
    (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)
    (C : PrincipalBundle K Y (DifferenceTotal (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift Lₛ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L'ₛ)))
    (hC : IsDifference ι (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift Lₛ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L'ₛ) h.toCentralKernel C) :
    SmoothSections C S LK where
  section_ok U hU s :=
    ∃ (q : U → Q) (r : U → R) (_hq : ∀ x, Lₛ.bundle.proj (q x) = x.val)
      (_hr : ∀ x, L'ₛ.bundle.proj (r x) = x.val) (hm : ∀ x, Lₛ.mark (q x) = L'ₛ.mark (r x)),
      IsSmoothMap (openManifold S U hU) Lₛ.bundle.totalManifold q ∧
      IsSmoothMap (openManifold S U hU) L'ₛ.bundle.totalManifold r ∧
      ∀ x, s x = differenceMk (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift Lₛ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L'ₛ) ⟨(q x, r x), hm x⟩
  over_base := by
    rintro U hU s ⟨q, r, hq, hr, hm, hqs, hrs, eq⟩ x
    rw [eq]
    exact (hC.1 _).trans (hq x)
  continuous_section := by
    rintro U hU s ⟨q, r, hq, hr, hm, hqs, hrs, eq⟩
    rw [funext eq]
    have hq' := continuous_iff_continuousAt.mpr fun x => (hqs x).1
    have hr' := continuous_iff_continuousAt.mpr fun x => (hrs x).1
    exact continuous_quotient_mk'.comp ((hq'.prodMk hr').subtype_mk _)
  cover := by
    intro y
    obtain ⟨U, hU, q, r, hy, hq, hr, hm, hqs, hrs⟩ := smooth_commonSections Lₛ L'ₛ split y
    exact ⟨U, hU, _, hy, q, r, hq, hr, hm, hqs, hrs, fun _ => rfl⟩
  change_smooth := by
    rintro U V hU hV s t ⟨q, r, hq, hr, hm, hqs, hrs, eq⟩
      ⟨q', r', hq', hr', hm', hqs', hrs', eq'⟩ W _ m b T f g hb hf hg
    have hB (x : W) : Lₛ.bundle.proj (q (f x)) = Lₛ.bundle.proj (q' (g x)) :=
      (hq _).trans ((hb x).trans (hq' _).symm)
    have hD (x : W) : L'ₛ.bundle.proj (r (f x)) = L'ₛ.bundle.proj (r' (g x)) :=
      (hr _).trans ((hb x).trans (hr' _).symm)
    let a (x : W) := divide Lₛ.bundle.toPrincipalBundle ⟨(q (f x), q' (g x)), hB x⟩
    let b (x : W) := divide L'ₛ.bundle.toPrincipalBundle ⟨(r (f x), r' (g x)), hD x⟩
    have ha := smooth_divide_along Lₛ.bundle (fun x => q (f x)) (fun x => q' (g x))
      (smooth_comp (g := q) hf hqs) (smooth_comp (g := q') hg hqs') hB
    have hb' := smooth_divide_along L'ₛ.bundle (fun x => r (f x)) (fun x => r' (g x))
      (smooth_comp (g := r) hf hrs) (smooth_comp (g := r') hg hrs') hD
    have eqdiv (x : W) (hh : C.proj (s (f x)) = C.proj (t (g x))) :
        ι (divide C ⟨(s (f x), t (g x)), hh⟩) = b x * (a x)⁻¹ := by
      let p : FibrePairs Lₛ.mark L'ₛ.mark := ⟨(q (f x), r (f x)), hm (f x)⟩
      let q₀ : FibrePairs Lₛ.mark L'ₛ.mark := ⟨(q' (g x), r' (g x)), hm' (g x)⟩
      have eQ : (⟨(s (f x), t (g x)), hh⟩ : FibrePairs C.proj C.proj) =
          ⟨(differenceMk _ _ p, differenceMk _ _ q₀), (hC.1 p).trans ((hB x).trans (hC.1 q₀).symm)⟩ :=
        Subtype.ext (Prod.ext (eq _) (eq' _))
      exact (congrArg (fun z => ι (divide C z)) eQ).trans
        (difference_divide (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift Lₛ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L'ₛ) ι h.toCentralKernel C hC p q₀ (hB x))
    have hs := smooth_mul (H := GG) b (fun x => (a x)⁻¹)
      hb' (smooth_comp (f := a) (g := fun z => z⁻¹) ha GG.inversion_smooth)
    apply h.smooth_factor
    convert hs using 1
    exact funext (fun x => eqdiv x _)

end SmoothDifferenceAtlas

theorem smoothDifferenceBundle : Specs.Geo0702.Spin.Twisting.smoothDifferenceBundleType := by
  intro G H K Y P Q R _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ
    ι h split L L'
  have hsplit : LocallySplit κ := by
    intro x
    obtain ⟨U, hU, hx, s, hs, he⟩ := split x
    exact ⟨U, hU, hx, s, continuous_iff_continuousAt.mpr (fun a => (hs a).1), he⟩
  obtain ⟨C, hC⟩ := differenceBundle ι h.toCentralKernel hsplit L.toMarkedLift L'.toMarkedLift
  let F := differenceSmoothSections ι L L' h split C hC
  obtain ⟨A, hp, ha, hs⟩ := SmoothSections.exists_bundle (H := KK) F
  refine ⟨A, ⟨fun z => (hp _).trans (hC.1 z), fun z k => (ha _ _).trans (hC.2 z k)⟩, ?_⟩
  intro U hU q r hq hr hm hqs hrs
  exact hs (show F.section_ok U hU _ from ⟨q, r, hq, hr, hm, hqs, hrs, fun _ => rfl⟩)


section SmoothPullbackMap

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open private smooth_of_restrictions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G Y Q N W : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [TopologicalSpace Q] [TopologicalSpace N] [TopologicalSpace W]
  {n d m j : ℕ} {a b c : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
  {Nₛ : SmoothManifold m b N} {T : SmoothManifold j c W}
  (B : SmoothPrincipalBundle S LG GG Q) {f : N → Y} {hf : Continuous f}

private def liftedChart (A : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f))
    (hA : A = pullback B.toPrincipalBundle f hf)
    (e : PrincipalChart B.proj B.action) : PrincipalChart A.proj A.action :=
  hA.symm ▸ pullbackChart B.toPrincipalBundle f hf e

private theorem liftedChart_mem (A : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f))
    (hA : A = pullback B.toPrincipalBundle f hf)
    (e : PrincipalChart B.proj B.action) (he : e ∈ B.charts) :
    liftedChart B A hA e ∈ A.charts := by
  subst A
  exact ⟨e, he, rfl⟩

private theorem liftedChart_baseSet (A : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f))
    (hA : A = pullback B.toPrincipalBundle f hf) (e : PrincipalChart B.proj B.action) :
    (liftedChart B A hA e).baseSet = f ⁻¹' e.baseSet := by
  subst A
  rfl

private theorem liftedChart_point (A : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f))
    (hA : A = pullback B.toPrincipalBundle f hf) (e : PrincipalChart B.proj B.action)
    (x : N) (q : Q) (he : B.proj q ∈ e.baseSet) (h : f x = B.proj q) :
    chartPoint (liftedChart B A hA e) ⟨x, by rw [liftedChart_baseSet]; change f x ∈ e.baseSet; rwa [h]⟩
      (chartCoord e q he) = ⟨(x, q), h⟩ := by
  subst A
  apply Subtype.ext
  change (x, (e.trivialization.symm (⟨f x, h ▸ he⟩, chartCoord e q he)).val) = (x, q)
  have hx : (⟨f x, h ▸ he⟩ : e.baseSet) = ⟨B.proj q, he⟩ := Subtype.ext h
  exact congrArg (Prod.mk x) (by
    rw [hx]
    exact chartPoint_coord e q he)

private theorem smooth_into_pullback (p : SmoothPrincipalPullback B Nₛ f hf)
    (g : W → N) (q : W → Q) (hg : IsSmoothMap T Nₛ g) (hq : IsSmoothMap T B.totalManifold q)
    (he : ∀ x, f (g x) = B.proj (q x)) :
    IsSmoothMap T p.bundle.totalManifold (fun x => ⟨(g x, q x), he x⟩) := by
  let U (e : B.charts) := (B.proj ∘ q) ⁻¹' e.val.baseSet
  have hU (e : B.charts) : IsOpen (U e) := e.val.isOpen_baseSet.preimage
    (continuous_iff_continuousAt.mpr fun x => (smooth_comp (g := B.proj) hq B.smooth_proj x).1)
  have hcover (x : W) : ∃ e, x ∈ U e := by
    obtain ⟨e, he', hx⟩ := B.covers (B.proj (q x))
    exact ⟨⟨e, he'⟩, hx⟩
  apply smooth_of_restrictions U hU hcover
  intro e
  let c := liftedChart B p.bundle.toPrincipalBundle p.underlying e.val
  have hc : c ∈ p.bundle.charts := liftedChart_mem B _ _ _ e.property
  let g' (x : U e) : c.baseSet := ⟨g x.val, by
    rw [liftedChart_baseSet]
    change f (g x.val) ∈ e.val.baseSet
    rw [he]
    exact x.property⟩
  let q' (x : U e) := chartCoord e.val (q x.val) x.property
  have hi := (_root_.SmoothManifolds.exists_openSubset_smoothManifold T (U e) (hU e)).choose_spec.2.2
  have hg' := smooth_to_open c.isOpen_baseSet (fun x : U e => g x.val)
    (smooth_comp (g := g) hi hg) (fun x => (g' x).property)
  have hq' := smooth_chartCoord B e.val e.property (fun x : U e => q x.val)
    (smooth_comp (g := q) hi hq) (fun x => x.property)
  have eq (x : U e) : chartPoint c (g' x) (q' x) = ⟨(g x.val, q x.val), he x.val⟩ :=
    liftedChart_point B _ _ _ _ _ x.property (he x.val)
  rw [← funext eq]
  exact smooth_chartPoint p.bundle c hc g' q' hg' hq'

end SmoothPullbackMap


section PullbackComparison

variable {G H K Y P Q R E N : Type u} [Group G] [Group H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  [TopologicalSpace N] {κ : G →* H} {P₀ : PrincipalBundle H Y P}

private theorem markedLift_eq {L L' : MarkedLift κ P₀ Q} (hb : L.bundle = L'.bundle)
    (hm : L.mark = L'.mark) : L = L' := by
  cases L
  cases L'
  cases hb
  cases hm
  rfl

variable (ι : K →* G) (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (D : PrincipalBundle K Y E) (f : N → Y) (hf : Continuous f)
  {P' : PrincipalBundle H N (PullbackTotal P₀ f)} (hp : P' = pullback P₀ f hf)
  (q : MarkedLift κ P' (PullbackTotal L.bundle f))
  (hq : q.bundle = pullback L.bundle f hf) (hqm : q.mark = (pullbackLift L f hf).mark)

include hp hq hqm in
private theorem pullTwist_compare
    (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)) (ha : IsTwist ι D L A)
    (t : MarkedLift κ P' (PullbackTotal A.bundle f))
    (ht : t.bundle = pullback A.bundle f hf) (htm : t.mark = (pullbackLift A f hf).mark)
    (d' : PrincipalBundle K N (PullbackTotal D f)) (hd : d' = pullback D f hf)
    (A' : MarkedLift κ P' (ContractTotal ι q.bundle d')) (ha' : IsTwist ι d' q A') :
    ∃ e : MarkedIso A' t, ∀ z : FibrePairs q.bundle.proj d'.proj,
      (e.toHomeomorph (contractMk ι q.bundle d' z)).val.1 = z.val.1.val.1 ∧
      ∀ hbase : L.bundle.proj z.val.1.val.2 = D.proj z.val.2.val.2,
        (e.toHomeomorph (contractMk ι q.bundle d' z)).val.2 =
          contractMk ι L.bundle D ⟨(z.val.1.val.2, z.val.2.val.2), hbase⟩ := by
  subst P'
  have eq := markedLift_eq (L := q) (L' := pullbackLift L f hf) hq hqm
  subst q
  have eq := markedLift_eq (L := t) (L' := pullbackLift A f hf) ht htm
  subst t
  subst d'
  exact ⟨twistPullbackIso ι L D A ha f hf A' ha', fun _ => ⟨rfl, fun _ => rfl⟩⟩

include hp hq hqm in
private theorem pullDifference_compare (h : CentralKernel ι κ)
    (q' : MarkedLift κ P' (PullbackTotal L'.bundle f))
    (hq' : q'.bundle = pullback L'.bundle f hf) (hqm' : q'.mark = (pullbackLift L' f hf).mark)
    (C : PrincipalBundle K Y (DifferenceTotal L L')) (hc : IsDifference ι L L' h C)
    (c : PrincipalBundle K N (PullbackTotal C f)) (hc' : c = pullback C f hf)
    (C' : PrincipalBundle K N (DifferenceTotal q q')) (hC' : IsDifference ι q q' h C') :
    ∃ e : PrincipalIso C' c, ∀ z : FibrePairs q.mark q'.mark,
      (e.toHomeomorph (differenceMk q q' z)).val.1 = z.val.1.val.1 ∧
      ∀ hm : L.mark z.val.1.val.2 = L'.mark z.val.2.val.2,
        (e.toHomeomorph (differenceMk q q' z)).val.2 =
          differenceMk L L' ⟨(z.val.1.val.2, z.val.2.val.2), hm⟩ := by
  subst P'
  have eq := markedLift_eq (L := q) (L' := pullbackLift L f hf) hq hqm
  subst q
  have eq := markedLift_eq (L := q') (L' := pullbackLift L' f hf) hq' hqm'
  subst q'
  subst c
  exact ⟨differencePullbackIso ι h L L' C hc f hf C' hC', fun _ => ⟨rfl, fun _ => rfl⟩⟩

end PullbackComparison

section PullbackSection

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

variable {G Y Q N : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [TopologicalSpace Q] [TopologicalSpace N]
  {n d m : ℕ} {a b : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG} {T : SmoothManifold m b N}
  (B : SmoothPrincipalBundle S LG GG Q) {f : N → Y} {hf : Continuous f}

private def pullLocalSection {U : Set Y} (s : U → Q)
    (hs : ∀ x, B.proj (s x) = x.val) (x : f ⁻¹' U) : PullbackTotal B.toPrincipalBundle f :=
  ⟨(x.val, s ⟨f x.val, x.property⟩), (hs ⟨f x.val, x.property⟩).symm⟩

private theorem smooth_pullLocalSection (p : SmoothPrincipalPullback B T f hf)
    {U : Set Y} (hU : IsOpen U) (s : U → Q) (hs : ∀ x, B.proj (s x) = x.val)
    (hss : IsSmoothMap (openManifold S U hU) B.totalManifold s) :
    IsSmoothMap (openManifold T (f ⁻¹' U) (hU.preimage hf)) p.bundle.totalManifold
      (pullLocalSection B (f := f) s hs) := by
  have hi := (_root_.SmoothManifolds.exists_openSubset_smoothManifold T (f ⁻¹' U)
    (hU.preimage hf)).choose_spec.2.2
  have hmap : IsSmoothMap (openManifold T (f ⁻¹' U) (hU.preimage hf)) (openManifold S U hU)
      (fun x : f ⁻¹' U => ⟨f x.val, x.property⟩) :=
    smooth_to_open hU (fun x : f ⁻¹' U => f x.val)
      (smooth_comp (g := f) hi p.smooth_baseMap) (fun x => x.property)
  exact smooth_into_pullback B p Subtype.val (fun x => s ⟨f x.val, x.property⟩)
    hi (smooth_comp (g := s) hmap hss) (fun x => (hs ⟨f x.val, x.property⟩).symm)

private theorem pullLocalSection_base (p : SmoothPrincipalPullback B T f hf)
    {U : Set Y} (s : U → Q) (hs : ∀ x, B.proj (s x) = x.val) (x : f ⁻¹' U) :
    p.bundle.proj (pullLocalSection B s hs x) = x.val :=
  congrArg (fun b : PrincipalBundle G N (PullbackTotal B.toPrincipalBundle f) =>
    b.proj (pullLocalSection B s hs x)) p.underlying

end PullbackSection


theorem smoothTwistPullback : Specs.Geo0702.Spin.Twisting.smoothTwistPullbackType := by
  intro G H K Y P Q E N _ _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ m b T
    ι L D A hA f hf p q d' t A' hA'
  have ha : IsTwist ι D.toPrincipalBundle L.toMarkedLift A.toMarkedLift := ⟨hA.1.1, hA.2⟩
  have ha' : IsTwist ι d'.bundle.toPrincipalBundle q.lift.toMarkedLift A'.toMarkedLift :=
    ⟨hA'.1.1, hA'.2⟩
  obtain ⟨e, he⟩ := pullTwist_compare ι L.toMarkedLift D.toPrincipalBundle f hf p.underlying
    q.lift.toMarkedLift q.q.underlying rfl A.toMarkedLift ha t.lift.toMarkedLift t.q.underlying rfl
    d'.bundle.toPrincipalBundle d'.underlying A'.toMarkedLift ha'
  have hes : _root_.SmoothManifolds.MapData.IsSmoothMap A'.bundle.totalManifold
      t.lift.bundle.totalManifold e.toHomeomorph := by
    apply smooth_equivariant_of_sections A'.bundle t.lift.bundle (MonoidHom.id G)
      (_root_.SmoothManifolds.manifoldContDiff_id _ _ LG.smoothStructure.property.1)
      e.toHomeomorph e.equivariant
    intro y
    obtain ⟨U, hU, q₀, d₀, hy, hq₀, hd₀, hqs, hds⟩ := smooth_sections_pair L.bundle D (f y)
    let V := f ⁻¹' U
    let hV := hU.preimage hf
    let qa := pullLocalSection L.bundle (f := f) q₀ hq₀
    let da := pullLocalSection D (f := f) d₀ hd₀
    have hqa := pullLocalSection_base L.bundle q.q q₀ hq₀
    have hda := pullLocalSection_base D d' d₀ hd₀
    let point (x : V) : FibrePairs q.lift.bundle.proj d'.bundle.proj :=
      ⟨(qa x, da x), (hqa x).trans (hda x).symm⟩
    let s (x : V) := contractMk ι q.lift.bundle.toPrincipalBundle d'.bundle.toPrincipalBundle (point x)
    let s₀ (x : U) := contractMk ι L.bundle.toPrincipalBundle D.toPrincipalBundle
      ⟨(q₀ x, d₀ x), (hq₀ x).trans (hd₀ x).symm⟩
    have hs₀ (x : U) : A.bundle.proj (s₀ x) = x.val := (hA.1.1.1 _).trans (hq₀ x)
    refine ⟨V, hV, s, hy, fun x => (hA'.1.1.1 _).trans (hqa x), ?_, ?_⟩
    · exact hA'.1.2 V hV qa da hqa hda
        (smooth_pullLocalSection L.bundle q.q hU q₀ hq₀ hqs)
        (smooth_pullLocalSection D d' hU d₀ hd₀ hds)
    · have eq : e.toHomeomorph ∘ s = pullLocalSection A.bundle (f := f) s₀ hs₀ := by
        funext x
        apply Subtype.ext
        exact Prod.ext (he (point x)).1 ((he (point x)).2 ((hq₀ _).trans (hd₀ _).symm))
      erw [eq]
      exact smooth_pullLocalSection A.bundle t.q hU s₀ hs₀ (hA.1.2 U hU q₀ d₀ hq₀ hd₀ hqs hds)
  exact ⟨⟨e, hes, smooth_inverse_of_principalIso A'.bundle t.lift.bundle e.toPrincipalIso hes⟩⟩

theorem smoothDifferencePullback : Specs.Geo0702.Spin.Twisting.smoothDifferencePullbackType := by
  intro G H K Y P Q R N _ _ _ _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ m b T
    ι h split L L' C hC f hf p q q' c C' hC'
  obtain ⟨e, he⟩ := pullDifference_compare ι L.toMarkedLift L'.toMarkedLift f hf p.underlying
    q.lift.toMarkedLift q.q.underlying rfl h.toCentralKernel q'.lift.toMarkedLift q'.q.underlying rfl
    C.toPrincipalBundle hC.1 c.bundle.toPrincipalBundle c.underlying C'.toPrincipalBundle hC'.1
  have hes : _root_.SmoothManifolds.MapData.IsSmoothMap C'.totalManifold c.bundle.totalManifold e.toHomeomorph := by
    apply smooth_equivariant_of_sections C' c.bundle (MonoidHom.id K)
      (_root_.SmoothManifolds.manifoldContDiff_id _ _ LK.smoothStructure.property.1)
      e.toHomeomorph e.equivariant
    intro y
    obtain ⟨U, hU, q₀, r₀, hy, hq₀, hr₀, hm₀, hqs, hrs⟩ := smooth_commonSections L L' split (f y)
    let V := f ⁻¹' U
    let hV := hU.preimage hf
    let qa := pullLocalSection L.bundle (f := f) q₀ hq₀
    let ra := pullLocalSection L'.bundle (f := f) r₀ hr₀
    have hqa := pullLocalSection_base L.bundle q.q q₀ hq₀
    have hra := pullLocalSection_base L'.bundle q'.q r₀ hr₀
    have hma (x : V) : q.lift.mark (qa x) = q'.lift.mark (ra x) :=
      Subtype.ext (Prod.ext rfl (hm₀ ⟨f x.val, x.property⟩))
    let point (x : V) : FibrePairs q.lift.mark q'.lift.mark := ⟨(qa x, ra x), hma x⟩
    let s (x : V) := differenceMk q.lift.toMarkedLift q'.lift.toMarkedLift (point x)
    let s₀ (x : U) := differenceMk L.toMarkedLift L'.toMarkedLift ⟨(q₀ x, r₀ x), hm₀ x⟩
    have hs₀ (x : U) : C.proj (s₀ x) = x.val := (hC.1.1 _).trans (hq₀ x)
    refine ⟨V, hV, s, hy, fun x => (hC'.1.1 _).trans (hqa x), ?_, ?_⟩
    · exact hC'.2 V hV qa ra hqa hra hma
        (smooth_pullLocalSection L.bundle q.q hU q₀ hq₀ hqs)
        (smooth_pullLocalSection L'.bundle q'.q hU r₀ hr₀ hrs)
    · have eq : e.toHomeomorph ∘ s = pullLocalSection C (f := f) s₀ hs₀ := by
        funext x
        apply Subtype.ext
        exact Prod.ext (he (point x)).1 ((he (point x)).2 (hm₀ ⟨f x.val, x.property⟩))
      erw [eq]
      exact smooth_pullLocalSection C c hU s₀ hs₀ (hC.2 U hU q₀ r₀ hq₀ hr₀ hm₀ hqs hrs)
  exact ⟨⟨e, hes, smooth_inverse_of_principalIso C' c.bundle e hes⟩⟩


section SmoothClassBijection

open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Spin.Twisting (SmoothBundleObject smoothBundleClass smoothLiftClass)

variable {K Y E F : Type u} [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace F]
  {n k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}

open private Geo0702.Spin.TwistingSmoothTorsor.bundleClass_eq_iff principalRefl
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothTorsor

theorem smoothBundleClass_eq_iff (B : SmoothPrincipalBundle S LK KK E) (D : SmoothPrincipalBundle S LK KK F) :
    smoothBundleClass B = smoothBundleClass D ↔ Nonempty (SmoothPrincipalIso B D) :=
  Geo0702.Spin.TwistingSmoothTorsor.bundleClass_eq_iff B D

variable {G H P Q R : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {d r : ℕ} {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {κ : G →* H} {Pₛ : SmoothPrincipalBundle S LH HH P}
  (L : Specs.Geo0702.Spin.Lifts.SmoothMarkedLift κ Pₛ LG GG Q)
  (L' : Specs.Geo0702.Spin.Lifts.SmoothMarkedLift κ Pₛ LG GG R)
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)

private def chosenSmoothDifference :
    SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift) :=
  (smoothDifferenceBundle ι h split L L').choose

private theorem chosenSmoothDifference_spec :
    IsSmoothDifference ι L L' h.toCentralKernel (chosenSmoothDifference (KK := KK) L L' ι h split) :=
  (smoothDifferenceBundle ι h split L L').choose_spec

/-- The difference with a fixed smooth marked lift is a bijection onto
smooth kernel-bundle classes. -/
def smoothDifferenceClassEquiv : SmoothMarkedIsoClass κ Pₛ LG GG ≃ SmoothBundleClass S LK KK := by
  let diff : SmoothLiftObject κ Pₛ LG GG → SmoothBundleClass S LK KK := fun A =>
    letI := A.topology
    smoothBundleClass (chosenSmoothDifference (KK := KK) L A.lift ι h split)
  have compare (A B : SmoothLiftObject κ Pₛ LG GG) : diff A = diff B ↔ A.Isomorphic B := by
    letI := A.topology
    letI := B.topology
    let D := chosenSmoothDifference (KK := KK) L A.lift ι h split
    let C := chosenSmoothDifference (KK := KK) L B.lift ι h split
    have hD := chosenSmoothDifference_spec (KK := KK) L A.lift ι h split
    have hC := chosenSmoothDifference_spec (KK := KK) L B.lift ι h split
    obtain ⟨T, hT⟩ := smoothTwistBundle ι h L D
    obtain ⟨t⟩ := (smoothTwistDifference ι h split L A.lift D T D hT hD).2 ⟨principalRefl D⟩
    change smoothBundleClass D = smoothBundleClass C ↔ Nonempty (SmoothMarkedIso A.lift B.lift)
    rw [smoothBundleClass_eq_iff, ← smoothTwistDifference ι h split L B.lift D T C hT hC]
    exact ⟨fun ⟨e⟩ => ⟨SmoothMarkedIso.trans (SmoothMarkedIso.symm t) e⟩,
      fun ⟨e⟩ => ⟨SmoothMarkedIso.trans t e⟩⟩
  let fn : SmoothMarkedIsoClass κ Pₛ LG GG → SmoothBundleClass S LK KK :=
    Quot.lift diff (fun A B hi => (compare A B).2 hi)
  apply Equiv.ofBijective fn
  constructor
  · intro A B
    induction A using Quot.ind with
    | _ A =>
      induction B using Quot.ind with
      | _ B => exact fun he => Quot.sound ((compare A B).1 he)
  · intro b
    induction b using Quot.ind with
    | _ D =>
      letI := D.topology
      obtain ⟨A, hA⟩ := smoothTwistBundle ι h L D.bundle
      refine ⟨smoothLiftClass A, ?_⟩
      let C := chosenSmoothDifference (KK := KK) L A ι h split
      change smoothBundleClass C = smoothBundleClass D.bundle
      have hC := chosenSmoothDifference_spec (KK := KK) L A ι h split
      exact ((smoothBundleClass_eq_iff D.bundle C).2
        ((smoothTwistDifference ι h split L A D.bundle A C hA hC).1 ⟨SmoothMarkedIso.refl A⟩)).symm

end SmoothClassBijection


section ContractClassLaws

open Specs.Geo0702.Core.PrincipalGluing

variable {G K Y Q E F I : Type u} [Group G] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q]
  [TopologicalSpace E] [TopologicalSpace F]

private def tripleCover (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) (F : PrincipalBundle K Y F) :
    Cover (B.charts × D.charts × F.charts) Y where
  U i := i.1.val.baseSet ∩ i.2.1.val.baseSet ∩ i.2.2.val.baseSet
  isOpen_U i := (i.1.val.isOpen_baseSet.inter i.2.1.val.isOpen_baseSet).inter i.2.2.val.isOpen_baseSet
  covers x := by
    obtain ⟨b, hb, hxb⟩ := B.covers x
    obtain ⟨d, hd, hxd⟩ := D.covers x
    obtain ⟨e, he, hxe⟩ := F.covers x
    exact ⟨(⟨b, hb⟩, ⟨d, hd⟩, ⟨e, he⟩), ⟨⟨hxb, hxd⟩, hxe⟩⟩

private def tripleFrames₁ (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)
    (F : PrincipalBundle K Y F) : LocalFrames B (tripleCover B D F) :=
  LocalFrames.ofCharts B (fun i => i.1.val) (fun _ _ h => h.1.1)

private def tripleFrames₂ (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)
    (F : PrincipalBundle K Y F) : LocalFrames D (tripleCover B D F) :=
  LocalFrames.ofCharts D (fun i => i.2.1.val) (fun _ _ h => h.1.2)

private def tripleFrames₃ (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)
    (F : PrincipalBundle K Y F) : LocalFrames F (tripleCover B D F) :=
  LocalFrames.ofCharts F (fun i => i.2.2.val) (fun _ _ h => h.2)

/-- The two iterated contracted products have identical local changes of
frame, by multiplicativity of the kernel inclusion. -/
private theorem contractAssocWithFrames
    (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) (F : PrincipalBundle K Y F) (ι : K →* G)
    (A : PrincipalBundle G Y (ContractTotal ι B D)) (hA : IsContract ι B D A)
    (C : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) D F)) (hC : IsContract (MonoidHom.id K) D F C)
    (left : PrincipalBundle G Y (ContractTotal ι A F)) (hl : IsContract ι A F left)
    (right : PrincipalBundle G Y (ContractTotal ι B C)) (hr : IsContract ι B C right)
    {V : Cover I Y} (s : LocalFrames B V) (t : LocalFrames D V) (u : LocalFrames F V) :
    ∃ φ : PrincipalIso left right, ∀ i x,
      φ.toHomeomorph (LocalFrames.section_at (LocalFrames.contract A F ι left hl (LocalFrames.contract B D ι A hA s t) u) i x) =
        LocalFrames.section_at (LocalFrames.contract B C ι right hr s (LocalFrames.contract D F (MonoidHom.id K) C hC t u)) i x := by
  apply LocalFrames.existsIso
  intro i j x
  simp only [LocalFrames.contract_transition, MonoidHom.id_apply, map_mul, mul_assoc]


private theorem contractCongrWithFrames
    {Q' E' : Type u} [TopologicalSpace Q'] [TopologicalSpace E']
    {B : PrincipalBundle G Y Q} {D : PrincipalBundle K Y E}
    {B' : PrincipalBundle G Y Q'} {D' : PrincipalBundle K Y E'}
    (ι : K →* G) (φ : PrincipalIso B B') (ψ : PrincipalIso D D')
    (A : PrincipalBundle G Y (ContractTotal ι B D)) (hA : IsContract ι B D A)
    (A' : PrincipalBundle G Y (ContractTotal ι B' D')) (hA' : IsContract ι B' D' A')
    {V : Cover I Y} (s : LocalFrames B V) (t : LocalFrames D V) :
    ∃ e : PrincipalIso A A', ∀ i x,
      e.toHomeomorph (LocalFrames.section_at (LocalFrames.contract B D ι A hA s t) i x) =
        LocalFrames.section_at (LocalFrames.contract B' D' ι A' hA' (LocalFrames.map s φ) (LocalFrames.map t ψ)) i x := by
  apply LocalFrames.existsIso
  intro i j x
  simp only [LocalFrames.contract_transition, LocalFrames.map_transition]

private theorem contractCommWithFrames
    (B : PrincipalBundle K Y E) (D : PrincipalBundle K Y F)
    (A : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) B D))
    (A' : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) D B))
    (hA : IsContract (MonoidHom.id K) B D A) (hA' : IsContract (MonoidHom.id K) D B A')
    {V : Cover I Y} (s : LocalFrames B V) (t : LocalFrames D V) :
    ∃ e : PrincipalIso A A', ∀ i x,
      e.toHomeomorph (LocalFrames.section_at (LocalFrames.contract B D (MonoidHom.id K) A hA s t) i x) =
        LocalFrames.section_at (LocalFrames.contract D B (MonoidHom.id K) A' hA' t s) i x := by
  apply LocalFrames.existsIso
  intro i j x
  simp only [LocalFrames.contract_transition, MonoidHom.id_apply, mul_comm]

private def LocalFrames.unit (h : IsTopologicalGroup K) (V : Cover I Y) :
    LocalFrames (trivialKernelBundle h) V :=
  LocalFrames.mk (fun _ x => (x.val, 1)) (fun _ _ => rfl)
    (fun _ => continuous_subtype_val.prodMk continuous_const)

private theorem LocalFrames.unit_transition (h : IsTopologicalGroup K) (V : Cover I Y)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) : LocalFrames.transition (LocalFrames.unit h V) i j x = 1 := by
  apply action_free (trivialKernelBundle h) (x.val, 1)
  let p : FibrePairs (trivialKernelBundle h).proj (trivialKernelBundle h).proj :=
    ⟨((x.val, 1), (x.val, 1)), rfl⟩
  exact (act_divide (trivialKernelBundle h) p).trans ((trivialKernelBundle h).action.act_one _).symm

private def LocalFrames.dual {D : PrincipalBundle K Y E} {V : Cover I Y}
    (s : LocalFrames D V) : LocalFrames (dualKernelBundle D) V :=
  LocalFrames.mk (LocalFrames.section_at s) (LocalFrames.over_base s) (LocalFrames.continuous_section s)

private theorem LocalFrames.dual_transition {D : PrincipalBundle K Y E} {V : Cover I Y}
    (s : LocalFrames D V) (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    LocalFrames.transition (LocalFrames.dual s) i j x = (LocalFrames.transition s i j x)⁻¹ := by
  let p : FibrePairs D.proj D.proj :=
    ⟨(LocalFrames.section_at s i ⟨x.val, x.property.1⟩, LocalFrames.section_at s j ⟨x.val, x.property.2⟩),
      (LocalFrames.over_base s i ⟨x.val, x.property.1⟩).trans (LocalFrames.over_base s j ⟨x.val, x.property.2⟩).symm⟩
  change divide (dualKernelBundle D) p = (divide D p)⁻¹
  apply action_free (dualKernelBundle D) p.val.1
  refine (act_divide (dualKernelBundle D) p).trans ?_
  symm
  change D.action.act (LocalFrames.section_at s i ⟨x.val, x.property.1⟩) ((LocalFrames.transition s i j x)⁻¹)⁻¹ =
    LocalFrames.section_at s j ⟨x.val, x.property.2⟩
  rw [inv_inv]
  exact act_divide D p

private theorem contractUnitWithFrames
    (B : PrincipalBundle G Y Q) (h : IsTopologicalGroup K) (ι : K →* G)
    (A : PrincipalBundle G Y (ContractTotal ι B (trivialKernelBundle h)))
    (hA : IsContract ι B (trivialKernelBundle h) A) {V : Cover I Y} (s : LocalFrames B V) :
    ∃ e : PrincipalIso A B, ∀ i x,
      e.toHomeomorph (LocalFrames.section_at (LocalFrames.contract B (trivialKernelBundle h) ι A hA s (LocalFrames.unit h V)) i x) =
        LocalFrames.section_at s i x := by
  apply LocalFrames.existsIso
  intro i j x
  rw [LocalFrames.contract_transition, LocalFrames.unit_transition, map_one, mul_one]

private theorem contractDualWithFrames
    (D : PrincipalBundle K Y E) (h : IsTopologicalGroup K)
    (A : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) (dualKernelBundle D) D))
    (hA : IsContract (MonoidHom.id K) (dualKernelBundle D) D A)
    {V : Cover I Y} (s : LocalFrames D V) :
    ∃ e : PrincipalIso A (trivialKernelBundle h), ∀ i x,
      e.toHomeomorph (LocalFrames.section_at (LocalFrames.contract (dualKernelBundle D) D (MonoidHom.id K) A hA (LocalFrames.dual s) s) i x) =
        LocalFrames.section_at (LocalFrames.unit h V) i x := by
  apply LocalFrames.existsIso
  intro i j x
  rw [LocalFrames.contract_transition, LocalFrames.dual_transition,
    LocalFrames.unit_transition, MonoidHom.id_apply, inv_mul_cancel]

end ContractClassLaws


private def quotientBinary {A B X : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B → X) (hf₁ : ∀ a a' b, r a a' → f a b = f a' b)
    (hf₂ : ∀ a b b', s b b' → f a b = f a b') : Quot r → Quot s → X := by
  refine Quot.lift (fun a => Quot.lift (f a) (hf₂ a)) ?_
  intro a a' he
  funext b
  induction b using Quot.ind with
  | _ b => exact hf₁ a a' b he

section KernelClassGroup

open Specs.Geo0702.Spin.Twisting (Central BundleObject bundleClass)

variable {K Y E F X : Type u} [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]

private def kernelTensorBundle (B : PrincipalBundle K Y E) (D : PrincipalBundle K Y F) :
    PrincipalBundle K Y (ContractTotal (MonoidHom.id K) B D) :=
  (contractBundle (MonoidHom.id K) mul_comm continuous_id B D).choose

private theorem kernelTensorBundle_spec (B : PrincipalBundle K Y E) (D : PrincipalBundle K Y F) :
    IsContract (MonoidHom.id K) B D (kernelTensorBundle B D) :=
  (contractBundle (MonoidHom.id K) mul_comm continuous_id B D).choose_spec

private def kernelTensor : BundleClass K Y → BundleClass K Y → BundleClass K Y := by
  refine quotientBinary (r := kernelBundlesIso) (s := kernelBundlesIso)
    (fun (B D : BundleObject K Y) =>
      letI : TopologicalSpace B.Total := B.topology
      letI : TopologicalSpace D.Total := D.topology
      bundleClass (kernelTensorBundle B.bundle D.bundle)) ?_ ?_
  · rintro B B' D ⟨e⟩
    letI := B.topology
    letI := B'.topology
    letI := D.topology
    let s := tripleFrames₁ B.bundle D.bundle D.bundle
    let t := tripleFrames₂ B.bundle D.bundle D.bundle
    let f : PrincipalIso D.bundle D.bundle := ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨p, _⟩ := contractCongrWithFrames (MonoidHom.id K) e f
      (kernelTensorBundle B.bundle D.bundle) (kernelTensorBundle_spec B.bundle D.bundle)
      (kernelTensorBundle B'.bundle D.bundle) (kernelTensorBundle_spec B'.bundle D.bundle) s t
    exact (bundleClass_eq_iff _ _).2 ⟨p⟩
  · rintro B D D' ⟨e⟩
    letI := B.topology
    letI := D.topology
    letI := D'.topology
    let s := tripleFrames₁ B.bundle D.bundle D.bundle
    let t := tripleFrames₂ B.bundle D.bundle D.bundle
    let f : PrincipalIso B.bundle B.bundle := ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨p, _⟩ := contractCongrWithFrames (MonoidHom.id K) f e
      (kernelTensorBundle B.bundle D.bundle) (kernelTensorBundle_spec B.bundle D.bundle)
      (kernelTensorBundle B.bundle D'.bundle) (kernelTensorBundle_spec B.bundle D'.bundle) s t
    exact (bundleClass_eq_iff _ _).2 ⟨p⟩

private theorem kernelTensor_eq (B : PrincipalBundle K Y E) (D : PrincipalBundle K Y F)
    (A : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) B D)) (hA : IsContract (MonoidHom.id K) B D A) :
    kernelTensor (bundleClass B) (bundleClass D) = bundleClass A := by
  let C := kernelTensorBundle B D
  have hC := kernelTensorBundle_spec B D
  change bundleClass C = bundleClass A
  apply (bundleClass_eq_iff C A).2
  refine ⟨⟨Homeomorph.refl _, ?_, ?_⟩⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hA.1 z).trans (hC.1 z).symm
  · intro z k
    induction z using Quotient.inductionOn with
    | _ z => exact (hC.2 z k).trans (hA.2 z k).symm

private theorem kernelTensor_assoc (x y z : BundleClass K Y) :
    kernelTensor (kernelTensor x y) z = kernelTensor x (kernelTensor y z) := by
  induction x using Quot.ind with
  | _ B =>
    induction y using Quot.ind with
    | _ D =>
      induction z using Quot.ind with
      | _ F =>
        letI := B.topology
        letI := D.topology
        letI := F.topology
        let BD := kernelTensorBundle B.bundle D.bundle
        let DF := kernelTensorBundle D.bundle F.bundle
        let left := kernelTensorBundle BD F.bundle
        let right := kernelTensorBundle B.bundle DF
        change bundleClass left = bundleClass right
        obtain ⟨e, _⟩ := contractAssocWithFrames B.bundle D.bundle F.bundle (MonoidHom.id K)
          BD (kernelTensorBundle_spec _ _) DF (kernelTensorBundle_spec _ _)
          left (kernelTensorBundle_spec _ _) right (kernelTensorBundle_spec _ _)
          (tripleFrames₁ B.bundle D.bundle F.bundle)
          (tripleFrames₂ B.bundle D.bundle F.bundle)
          (tripleFrames₃ B.bundle D.bundle F.bundle)
        exact (bundleClass_eq_iff left right).2 ⟨e⟩

private theorem kernelTensor_comm (x y : BundleClass K Y) : kernelTensor x y = kernelTensor y x := by
  induction x using Quot.ind with
  | _ B =>
    induction y using Quot.ind with
    | _ D =>
      letI := B.topology
      letI := D.topology
      let BD := kernelTensorBundle B.bundle D.bundle
      let DB := kernelTensorBundle D.bundle B.bundle
      change bundleClass BD = bundleClass DB
      obtain ⟨e, _⟩ := contractCommWithFrames B.bundle D.bundle BD DB
        (kernelTensorBundle_spec _ _) (kernelTensorBundle_spec _ _)
        (tripleFrames₁ B.bundle D.bundle D.bundle) (tripleFrames₂ B.bundle D.bundle D.bundle)
      exact (bundleClass_eq_iff BD DB).2 ⟨e⟩

private def kernelDual : BundleClass K Y → BundleClass K Y :=
  Quot.lift (fun B =>
    letI := B.topology
    bundleClass (dualKernelBundle B.bundle)) (by
      rintro B D ⟨e⟩
      letI := B.topology
      letI := D.topology
      apply (bundleClass_eq_iff (dualKernelBundle B.bundle) (dualKernelBundle D.bundle)).2
      exact ⟨⟨e.toHomeomorph, e.over_base, fun x k => e.equivariant x k⁻¹⟩⟩)

@[instance_reducible] private def kernelBundleGroup (h : IsTopologicalGroup K) : CommGroup (BundleClass K Y) := by
  let unit := trivialKernelBundle (Y := Y) h
  letI : Mul (BundleClass K Y) := ⟨kernelTensor⟩
  letI : One (BundleClass K Y) := ⟨bundleClass unit⟩
  letI : Inv (BundleClass K Y) := ⟨kernelDual⟩
  have oneLaw (x : BundleClass K Y) : 1 * x = x := by
    change kernelTensor (bundleClass unit) x = x
    rw [kernelTensor_comm]
    induction x using Quot.ind with
    | _ B =>
      letI := B.topology
      let A := kernelTensorBundle B.bundle unit
      change bundleClass A = bundleClass B.bundle
      obtain ⟨e, _⟩ := contractUnitWithFrames B.bundle h (MonoidHom.id K) A
        (kernelTensorBundle_spec _ _) (tripleFrames₁ B.bundle unit unit)
      exact (bundleClass_eq_iff A B.bundle).2 ⟨e⟩
  have invLaw (x : BundleClass K Y) : x⁻¹ * x = 1 := by
    induction x using Quot.ind with
    | _ B =>
      letI := B.topology
      let A := kernelTensorBundle (dualKernelBundle B.bundle) B.bundle
      change bundleClass A = bundleClass unit
      obtain ⟨e, _⟩ := contractDualWithFrames B.bundle h A (kernelTensorBundle_spec _ _)
        (tripleFrames₁ B.bundle unit unit)
      exact (bundleClass_eq_iff A unit).2 ⟨e⟩
  exact { Group.ofLeftAxioms kernelTensor_assoc oneLaw invLaw with mul_comm := kernelTensor_comm }

end KernelClassGroup


section TopologicalTorsor

open Specs.Geo0702.Core.PrincipalGluing (Cover)
open Specs.Geo0702.Spin.Twisting (BundleObject bundleClass liftClass)

variable {G H K Y P Q R E : Type u} [Group G] [Group H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P} (ι : K →* G) (h : CentralKernel ι κ)

private theorem liftClass_eq_iff (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R) :
    liftClass L = liftClass L' ↔ Nonempty (MarkedIso L L') :=
  LiftObject.isoClass_eq_iff ⟨Q, inferInstance, L⟩ ⟨R, inferInstance, L'⟩

private theorem mark_contractFrame {I : Type u} {V : Cover I Y}
    (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E)
    (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)) (hA : IsTwist ι D L A)
    (s : LocalFrames L.bundle V) (t : LocalFrames D V) (i : I) (x : V.U i) :
    A.mark (LocalFrames.section_at (LocalFrames.contract _ _ ι A.bundle hA.1 s t) i x) =
      L.mark (LocalFrames.section_at s i x) :=
  hA.2 ⟨(LocalFrames.section_at s i x, LocalFrames.section_at t i x), (LocalFrames.over_base s i x).trans (LocalFrames.over_base t i x).symm⟩

private def chosenTwist (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E) :
    MarkedLift κ P₀ (ContractTotal ι L.bundle D) :=
  (twistBundle ι h L D).choose

private theorem chosenTwist_spec (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E) :
    IsTwist ι D L (chosenTwist ι h L D) :=
  (twistBundle ι h L D).choose_spec

private def classTwist : BundleClass K Y → MarkedIsoClass κ P₀ → MarkedIsoClass κ P₀ := by
  refine quotientBinary (r := kernelBundlesIso) (s := LiftObject.Isomorphic)
    (fun (D : BundleObject K Y) (L : LiftObject κ P₀) =>
      letI : TopologicalSpace D.Total := D.topology
      letI : TopologicalSpace L.Total := L.topology
      liftClass (chosenTwist ι h L.lift D.bundle)) ?_ ?_
  · rintro D D' L ⟨ψ⟩
    letI := D.topology
    letI := D'.topology
    letI := L.topology
    let s := tripleFrames₁ L.lift.bundle D.bundle D.bundle
    let t := tripleFrames₂ L.lift.bundle D.bundle D.bundle
    let A := chosenTwist ι h L.lift D.bundle
    let A' := chosenTwist ι h L.lift D'.bundle
    have ha := chosenTwist_spec ι h L.lift D.bundle
    have ha' := chosenTwist_spec ι h L.lift D'.bundle
    let φ := MarkedIso.refl L.lift
    obtain ⟨e, he⟩ := contractCongrWithFrames ι φ.toPrincipalIso ψ A.bundle ha.1 A'.bundle ha'.1 s t
    apply (liftClass_eq_iff A A').2
    exact ⟨principalIso_markedOfFrames (LocalFrames.contract _ _ ι A.bundle ha.1 s t) e
      (fun i x => (congrArg A'.mark (he i x)).trans
        ((mark_contractFrame ι L.lift D'.bundle A' ha' (LocalFrames.map s φ.toPrincipalIso) (LocalFrames.map t ψ) i x).trans
          (mark_contractFrame ι L.lift D.bundle A ha s t i x).symm))⟩
  · rintro D L L' ⟨φ⟩
    letI := D.topology
    letI := L.topology
    letI := L'.topology
    let s := tripleFrames₁ L.lift.bundle D.bundle D.bundle
    let t := tripleFrames₂ L.lift.bundle D.bundle D.bundle
    let A := chosenTwist ι h L.lift D.bundle
    let A' := chosenTwist ι h L'.lift D.bundle
    have ha := chosenTwist_spec ι h L.lift D.bundle
    have ha' := chosenTwist_spec ι h L'.lift D.bundle
    let ψ : PrincipalIso D.bundle D.bundle := ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨e, he⟩ := contractCongrWithFrames ι φ.toPrincipalIso ψ A.bundle ha.1 A'.bundle ha'.1 s t
    apply (liftClass_eq_iff A A').2
    exact ⟨principalIso_markedOfFrames (LocalFrames.contract _ _ ι A.bundle ha.1 s t) e
      (fun i x => (congrArg A'.mark (he i x)).trans
        ((mark_contractFrame ι L'.lift D.bundle A' ha' (LocalFrames.map s φ.toPrincipalIso) (LocalFrames.map t ψ) i x).trans
          ((φ.preserves_mark _).trans (mark_contractFrame ι L.lift D.bundle A ha s t i x).symm)))⟩

private theorem classTwist_eq (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E)
    (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)) (hA : IsTwist ι D L A) :
    classTwist ι h (bundleClass D) (liftClass L) = liftClass A := by
  let C := chosenTwist ι h L D
  have hc := chosenTwist_spec ι h L D
  change liftClass C = liftClass A
  apply (liftClass_eq_iff C A).2
  refine ⟨{ toHomeomorph := Homeomorph.refl _, over_base := ?_, equivariant := ?_, preserves_mark := ?_ }⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hA.1.1 z).trans (hc.1.1 z).symm
  · intro z k
    induction z using Quotient.inductionOn with
    | _ z => exact (hc.1.2 z k).trans (hA.1.2 z k).symm
  · intro z
    induction z using Quotient.inductionOn with
    | _ z => exact (hA.2 z).trans (hc.2 z).symm

private theorem classTwist_assoc (x y : BundleClass K Y) (z : MarkedIsoClass κ P₀) :
    classTwist ι h (kernelTensor x y) z = classTwist ι h x (classTwist ι h y z) := by
  rw [kernelTensor_comm]
  induction x using Quot.ind with
  | _ D =>
    induction y using Quot.ind with
    | _ F =>
      induction z using Quot.ind with
      | _ L =>
        letI := D.topology
        letI := F.topology
        letI := L.topology
        let A := chosenTwist ι h L.lift F.bundle
        let C := kernelTensorBundle F.bundle D.bundle
        let left := chosenTwist ι h A D.bundle
        let right := chosenTwist ι h L.lift C
        let s := tripleFrames₁ L.lift.bundle F.bundle D.bundle
        let t := tripleFrames₂ L.lift.bundle F.bundle D.bundle
        let u := tripleFrames₃ L.lift.bundle F.bundle D.bundle
        have ha := chosenTwist_spec ι h L.lift F.bundle
        have hl := chosenTwist_spec ι h A D.bundle
        have hr := chosenTwist_spec ι h L.lift C
        change liftClass right = liftClass left
        obtain ⟨e, he⟩ := contractAssocWithFrames L.lift.bundle F.bundle D.bundle ι
          A.bundle ha.1 C (kernelTensorBundle_spec _ _) left.bundle hl.1 right.bundle hr.1 s t u
        have m : MarkedIso left right :=
          principalIso_markedOfFrames
            (LocalFrames.contract _ _ ι left.bundle hl.1 (LocalFrames.contract _ _ ι A.bundle ha.1 s t) u) e
            (fun i x => (congrArg right.mark (he i x)).trans
              ((mark_contractFrame ι L.lift C right hr s
                (LocalFrames.contract _ _ (MonoidHom.id K) C (kernelTensorBundle_spec _ _) t u) i x).trans
                ((mark_contractFrame ι L.lift F.bundle A ha s t i x).symm.trans
                  (mark_contractFrame ι A D.bundle left hl (LocalFrames.contract _ _ ι A.bundle ha.1 s t) u i x).symm)))
        exact (liftClass_eq_iff left right).2 ⟨m⟩ |>.symm

private theorem classTwist_unit (hK : IsTopologicalGroup K) (z : MarkedIsoClass κ P₀) :
    classTwist ι h (bundleClass (trivialKernelBundle hK)) z = z := by
  induction z using Quot.ind with
  | _ L =>
    letI := L.topology
    let D := trivialKernelBundle (Y := Y) hK
    let A := chosenTwist ι h L.lift D
    let s := tripleFrames₁ L.lift.bundle D D
    have ha := chosenTwist_spec ι h L.lift D
    change liftClass A = liftClass L.lift
    obtain ⟨e, he⟩ := contractUnitWithFrames L.lift.bundle hK ι A.bundle ha.1 s
    apply (liftClass_eq_iff A L.lift).2
    exact ⟨principalIso_markedOfFrames
      (LocalFrames.contract _ _ ι A.bundle ha.1 s (LocalFrames.unit hK _)) e
      (fun i x => (congrArg L.lift.mark (he i x)).trans
        (mark_contractFrame ι L.lift D A ha s (LocalFrames.unit hK _) i x).symm)⟩

private theorem classTwist_difference (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
    (C : PrincipalBundle K Y (DifferenceTotal L L')) (hc : IsDifference ι L L' h C)
    (x : BundleClass K Y) : classTwist ι h x (liftClass L) = liftClass L' ↔ x = bundleClass C := by
  induction x using Quot.ind with
  | _ D =>
    letI := D.topology
    let A := chosenTwist ι h L D.bundle
    change liftClass A = liftClass L' ↔ bundleClass D.bundle = bundleClass C
    rw [liftClass_eq_iff, bundleClass_eq_iff]
    exact twistDifference ι h L L' D.bundle A C (chosenTwist_spec ι h L D.bundle) hc

end TopologicalTorsor

theorem twistingTorsor : Specs.Geo0702.Spin.Twisting.twistingTorsorType := by
  intro G H K Y P _ _ _ _ _ _ _ _ κ P₀ ι h split
  letI := h.group_topology
  let hK : IsTopologicalGroup K := h.embedded.isInducing.isTopologicalGroup ι
  let g := kernelBundleGroup (Y := Y) hK
  let act : @MulAction (BundleClass K Y) (MarkedIsoClass κ P₀) g.toMonoid := {
    smul := classTwist ι h
    one_smul := classTwist_unit ι h hK
    mul_smul := classTwist_assoc ι h }
  refine ⟨g, act, ?_, ?_, ?_, ?_⟩
  · intro E F _ _ D₁ D₂ D₃ hD
    exact (kernelTensor_eq D₁ D₂ D₃ hD).symm
  · intro Q E _ _ L D A hA
    exact (classTwist_eq ι h L D A hA).symm
  · intro Q R _ _ L L' C hc
    exact classTwist_difference ι h L L' C hc
  · intro a b
    induction a using Quot.ind with
    | _ L =>
      induction b using Quot.ind with
      | _ L' =>
        letI := L.topology
        letI := L'.topology
        obtain ⟨C, hc⟩ := differenceBundle ι h split L.lift L'.lift
        have he := classTwist_difference ι h L.lift L'.lift C hc
        exact ⟨_, (he _).2 rfl, fun x hx => (he x).1 hx⟩

/-- Smooth kernel-bundle classes act on marked lifts by twisting, and the
difference bundle gives the unique class taking one lift to another. -/
theorem smoothTwistingTorsor : Specs.Geo0702.Spin.Twisting.smoothTwistingTorsorType :=
  Geo0702.Spin.TwistingSmoothTorsor.smoothTorsorOfConstructions
    smoothContractBundle smoothTwistBundle smoothDifferenceBundle smoothTwistDifference

end Geo0702.Spin.Twisting
