import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReconstruct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Reconstruction
open SmoothManifolds FormData FlatLocal Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.PrincipalGluing P202Specs.Topology
open Geo0701.Specs.UniversalDeck JointTopology.Homotopy.HCover
open Geo0702.PrincipalGluing
open private point_transition point_act coords point_coord
  smooth_pair smooth_comp smooth_coords from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open scoped Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
universe u
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
  [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
  {H : LieStructure L} {b : M} (s : Sheets b) (ρ : Pi1 M b →* G)

namespace Sheets

def lift (i : Total b) (x : s.cover.U i) := (s.e i).symm x.val

theorem proj (i : Total b) (x : s.cover.U i) : projection b (s.lift i x) = x.val := by
  rw [s.eqn i]
  exact (s.e i).right_inv x.property

theorem cont (i : Total b) : Continuous (s.lift i) :=
  continuousOn_iff_continuous_domRestrict.mp (s.e i).continuousOn_symm

def center (q : Total b) : s.cover.U q :=
  ⟨projection b q, by rw [s.eqn q]; exact (s.e q).map_source (s.mem q)⟩

theorem centered (q : Total b) : s.lift q (s.center q) = q := by
  change (s.e q).symm (projection b q) = q
  rw [s.eqn q]
  exact (s.e q).left_inv (s.mem q)

abbrev overlap (i j : Total b) := ↥(s.cover.U i ∩ s.cover.U j)

theorem uniqueLoop (i j : Total b) (x : s.overlap i j) :
    ∃! γ : Pi1 M b, prepend γ (s.lift j ⟨x.val,x.property.2⟩) =
      s.lift i ⟨x.val,x.property.1⟩ :=
  simplyTransitive _ _ ((s.proj j _).trans (s.proj i ⟨x.val,x.property.1⟩).symm)

/-- The deck transformation taking the j-sheet to the i-sheet over x. -/
def loop (i j : Total b) (x : s.overlap i j) := (s.uniqueLoop i j x).choose

theorem moves (i j : Total b) (x : s.overlap i j) :
    prepend (s.loop i j x) (s.lift j ⟨x.val,x.property.2⟩) = s.lift i ⟨x.val,x.property.1⟩ :=
  (s.uniqueLoop i j x).choose_spec.1

theorem loop_eq (i j : Total b) (x : s.overlap i j) (γ : Pi1 M b)
    (h : prepend γ (s.lift j ⟨x.val,x.property.2⟩) = s.lift i ⟨x.val,x.property.1⟩) :
    s.loop i j x = γ := ((s.uniqueLoop i j x).choose_spec.2 γ h).symm

theorem lc (i j : Total b) : IsLocallyConstant (s.loop i j) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let f : s.overlap i j → Total b := fun y =>
    prepend (s.loop i j x) (s.lift j ⟨y.val,y.property.2⟩)
  have hf : Continuous f := (continuous_prepend _).comp
    ((s.cont j).comp (continuous_subtype_val.subtype_mk _))
  have hx : f x ∈ (s.e i).source := by
    unfold f
    rw [s.moves i j x]
    exact (s.e i).map_target x.property.1
  filter_upwards [hf.continuousAt.preimage_mem_nhds ((s.e i).open_source.mem_nhds hx)] with y hy
  apply s.loop_eq
  change f y = _
  apply (s.e i).injOn hy ((s.e i).map_target y.property.1)
  rw [← s.eqn i]
  refine Eq.trans ?_ (s.proj i ⟨y.val,y.property.1⟩).symm
  exact s.proj j ⟨y.val,y.property.2⟩

def cocycle : Cocycle s.cover G where
  g i j x := ρ (s.loop i j x)
  one i x hi := by
    rw [s.loop_eq i i _ 1 (prepend_one _), map_one]
  mul i j k x hi hj hk := by
    rw [← map_mul]
    apply congrArg ρ
    symm
    apply s.loop_eq
    rw [prepend_mul, s.moves, s.moves]
  continuous_g i j := ((s.lc i j).comp ρ).continuous

theorem smooth (S : Manifold n .euclidean M) (L : Manifold d .euclidean G) :
    (s.cocycle ρ).IsSmooth S L := by
  intro i j x
  have h : IsLocallyConstant ((s.cocycle ρ).g i j) := (s.lc i j).comp ρ
  exact manifoldContDiffAt_congr (LieBrackets.constant_smooth
    (openManifold S _ ((s.cover.isOpen_U i).inter (s.cover.isOpen_U j)))
    ((s.cocycle ρ).g i j x) x) (Filter.EventuallyEq.symm
      ((IsLocallyConstant.iff_eventually_eq _).mp h x))
end Sheets

variable {B : SmoothPrincipalBundle S L H P} (A : Charts s.cover B.toPrincipalBundle)
  (hA : A.Realizes (s.cocycle ρ))

/-- Use the chart centered on the given lift. The sheet formula below proves that this agrees with every chart containing that lift. -/
def quotientPoint (z : Total b × G) : P := A.point z.1 (s.center z.1) z.2

theorem projPoint (q : Total b) (g : G) :
    B.proj (quotientPoint s A (q,g)) = projection b q := A.proj_point _ _ _

theorem act (q : Total b) (g h : G) :
    B.action.act (quotientPoint s A (q,g)) h = quotientPoint s A (q,g*h) :=
  point_act A q (s.center q) g h

include hA in
theorem invariant (γ : Pi1 M b) (q : Total b) (g : G) :
    quotientPoint s A (q,g) = quotientPoint s A (prepend γ q,ρ γ * g) := by
  let r := prepend γ q
  let x : s.overlap r q := ⟨projection b q,(s.center r).property,(s.center q).property⟩
  have e : s.loop r q x = γ := by
    apply s.loop_eq
    change prepend γ (s.lift q (s.center q)) = s.lift r (s.center r)
    rw [s.centered,s.centered]
  have h := point_transition A _ hA r q x.val x.property.1 x.property.2 g
  change A.point q (s.center q) g = A.point r (s.center r) (ρ (s.loop r q x) * g) at h
  rw [e] at h
  exact h

theorem injectivePoint (i : Total b) (x : s.cover.U i) : Function.Injective (A.point i x) := by
  intro g h e
  have k := congrArg (fun p : P => p) e
  have a : ((coords A i).symm (x,g)) = ((coords A i).symm (x,h)) := Subtype.ext k
  exact congrArg Prod.snd ((coords A i).symm.injective a)

include hA in
theorem orbits (q : Total b) (g : G) (r : Total b) (h : G) :
    quotientPoint s A (q,g) = quotientPoint s A (r,h) ↔
      ∃ γ : Pi1 M b, prepend γ q = r ∧ ρ γ * g = h := by
  constructor
  · intro he
    obtain ⟨γ,rfl,_⟩ := simplyTransitive q r
      ((projPoint s A q g).symm.trans ((congrArg B.proj he).trans (projPoint s A r h)))
    exact ⟨γ,rfl,injectivePoint s A _ (s.center (prepend γ q))
      ((invariant s ρ A hA γ q g).symm.trans he)⟩
  · rintro ⟨γ,rfl,rfl⟩
    exact invariant s ρ A hA γ q g

include hA in
theorem onSheet (i : Total b) (x : s.cover.U i) (g : G) :
    quotientPoint s A (s.lift i x,g) = A.point i x g := by
  let q := s.lift i x
  have e : projection b q = x.val := s.proj i x
  let y : s.overlap i q := ⟨projection b q, e.symm ▸ x.property, (s.center q).property⟩
  have eq : (⟨y.val,y.property.1⟩ : s.cover.U i) = x := Subtype.ext e
  have l : s.loop i q y = 1 := by
    apply s.loop_eq
    change prepend 1 (s.lift q (s.center q)) = _
    rw [prepend_one,s.centered,eq]
  have h := point_transition A _ hA i q y.val y.property.1 y.property.2 g
  change quotientPoint s A (s.lift i x,g) =
    A.point i ⟨y.val,y.property.1⟩ (ρ (s.loop i q y) * g) at h
  rw [eq,l,map_one,one_mul] at h
  exact h

include hA in
/-- In sheet coordinates both the domain parametrization and the principal chart are open embeddings, giving equality of neighborhood filters. -/
theorem quotientMap : Topology.IsQuotientMap (quotientPoint s A) := by
  have nh (z : Total b × G) :
      Filter.map (quotientPoint s A) (𝓝 z) = 𝓝 (quotientPoint s A z) := by
    obtain ⟨i,g⟩ := z
    let f : s.cover.U i × G → Total b × G := Prod.map (s.lift i) id
    let a : s.cover.U i × G → P := fun y => A.point i y.1 y.2
    have hf : Topology.IsOpenEmbedding f :=
      (s.e i).symm.isOpenEmbedding_restrict.prodMap (Homeomorph.refl G).isOpenEmbedding
    have ha : Topology.IsOpenEmbedding a :=
      ((s.cover.isOpen_U i).preimage B.continuous_proj).isOpenEmbedding_subtypeVal.comp
        (coords A i).symm.isOpenEmbedding
    have eq : quotientPoint s A ∘ f = a := funext fun y => onSheet s ρ A hA i y.1 y.2
    have e : f (s.center i,g) = (i,g) := Prod.ext (s.centered i) rfl
    have h := hf.map_nhds_eq (s.center i,g)
    rw [e] at h
    rw [← h,Filter.map_map,eq,ha.map_nhds_eq,← eq,Function.comp_apply,e]
  apply (IsOpenMap.of_nhds_le fun z => (nh z).ge).isQuotientMap
    (continuous_iff_continuousAt.mpr fun z => (nh z).le)
  intro p
  obtain ⟨i,hi⟩ := s.cover.covers (B.proj p)
  exact ⟨(s.lift i ⟨B.proj p,hi⟩,A.coord i p hi),
    (onSheet s ρ A hA i _ _).trans (point_coord A i p hi)⟩

def horizontalCover : ConnectionCharts.Cover B (Total b) where
  U := s.cover.U
  op := s.cover.isOpen_U
  covers := s.cover.covers
  s i := {
    toFun := fun x => A.point i x 1
    projects := fun x => A.proj_point i x 1
    smooth := by
      obtain ⟨R,_,hr⟩ := smooth_coords B A i
      let W := openManifold S (s.cover.U i) (s.cover.isOpen_U i)
      have pair := smooth_pair R id (fun _ => (1 : G))
        (manifoldContDiff_id _ _ W.smoothStructure.property.1)
        (LieBrackets.constant_smooth W 1)
      have incl : IsSmooth (openManifold B.totalManifold (B.proj ⁻¹' s.cover.U i)
          ((s.cover.isOpen_U i).preimage B.continuous_proj)) B.totalManifold Subtype.val :=
        (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
      exact smooth_comp (g := fun z : s.cover.U i × G => ((coords A i).symm z).val)
        pair (smooth_comp (f := (coords A i).symm) (g := Subtype.val) hr incl)
  }

include hA in
theorem transitions (i j : Total b) :
    ConstantTransition ((horizontalCover s A).s i) ((horizontalCover s A).s j) := by
  refine ⟨(s.cocycle ρ).g i j,(s.lc i j).comp ρ,?_⟩
  intro x
  change A.point j ⟨x.val,x.property.2⟩ 1 =
    B.action.act (A.point i ⟨x.val,x.property.1⟩ 1) _
  rw [point_act,one_mul,point_transition A _ hA i j x.val x.property.1 x.property.2,mul_one]
  rfl

theorem result : resultType.{u} := by
  intro n d M G _ _ _ _ S L H b ρ
  obtain ⟨_,onto,_,T,hT,_⟩ := Geo0702.Holonomy.UniversalCover.smoothCover S b
  choose e mem eqn using hT.1.isLocalHomeomorph
  let s : Sheets b := ⟨e,mem,eqn,onto⟩
  obtain ⟨P,t,B,A,hA⟩ := smoothGluing H (s.cocycle ρ) (s.smooth ρ S L)
  let := t
  let C := horizontalCover s A
  have hc := transitions s ρ A hA
  obtain ⟨ω,⟨hf,hz⟩,_⟩ := (FlatLocal.result.{u,u} B).2 C hc
  let q := (distinguished b).val
  refine ⟨T,s,P,t,B,A,quotientPoint s A,quotientPoint s A (q,1),ω,C,hT,
    quotientMap s ρ A hA,orbits s ρ A hA,projPoint s A,act s A,onSheet s ρ A hA,
    fun _ => rfl,fun i x => (onSheet s ρ A hA i x 1).symm,hc,hf,hz,rfl,
    projPoint s A q 1,?_⟩
  intro γ
  rw [act,one_mul]
  exact ((orbits s ρ A hA q (ρ γ)⁻¹ _ 1).mpr ⟨γ,rfl,mul_inv_cancel _⟩).symm

end JointTopology.Bundles.Reconstruction
