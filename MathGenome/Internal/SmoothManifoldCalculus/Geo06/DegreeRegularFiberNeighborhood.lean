import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DegreeRegularFiberNeighborhood
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

namespace Geo06.DegreeRegularFiberNeighborhood

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)

universe u v

variable {n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

private theorem mem_mixedInterior_of_boundaryless (S : SmoothManifold n a M)
    (hS : intrinsicBoundary S = ∅) (p : M) :
    p ∈ mixedManifoldInteriorValue
      ((fun c => (⟨a, c⟩ : MixedModelChartValue n M)) '' S.smoothStructure.val) := by
  have hp : p ∈ manifoldInterior S := by
    rw [← Geo06.IntrinsicBoundary.compl_intrinsicBoundary S, hS]
    simp only [compl_empty, mem_univ]
  obtain ⟨c, hc, hpc, hi⟩ := hp
  exact ⟨⟨a, c⟩, ⟨c, hc, rfl⟩, hpc, hi⟩

private theorem localInverse
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    {f : M → N} (hf : IsSmoothMap S T f) {p : M} (hp : IsSubmersionAt S T f p) :
    ∃ e : OpenPartialHomeomorph M N,
      p ∈ e.source ∧ EqOn e f e.source ∧
      ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val e.symm e.target := by
  have hA := S.smoothStructure.property.1
  have hB := T.smoothStructure.property.1
  obtain ⟨_, P, Q, L, hL, hsur⟩ := hp
  let := P.group
  let := P.module
  let := Q.group
  let := Q.module
  let c := (hA.1 p).choose
  let d := (hB.1 (f p)).choose
  let C := P.coordinates c (hA.1 p).choose_spec.1 (hA.1 p).choose_spec.2
  let D := Q.coordinates d (hB.1 (f p)).choose_spec.1 (hB.1 (f p)).choose_spec.2
  have := C.symm.finiteDimensional
  have := D.symm.finiteDimensional
  have hdim := C.finrank_eq.trans D.finrank_eq.symm
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur
  have heq : coordinateDifferential hA.1 hB.1 f p P Q = L := by
    apply LinearMap.ext
    intro z
    apply D.injective
    change D (D.symm (chartDerivative c d f p (C z))) = D (L z)
    rw [D.apply_symm_apply]
    exact (hL c d (hA.1 p).choose_spec.1 (hB.1 (f p)).choose_spec.1
      (hA.1 p).choose_spec.2 (hB.1 (f p)).choose_spec.2 z).symm
  have hbij : Function.Bijective (coordinateDifferential hA.1 hB.1 f p P Q) := by
    rw [heq]
    exact ⟨hinj, hsur⟩
  obtain ⟨e, hpe, _, _, _, hEq, _, hInv⟩ :=
    Geo06.InteriorInverseFunction.interior_inverse (⊤ : ℕ∞) le_top hA hB f hf p
      (mem_mixedInterior_of_boundaryless S hS p)
      (mem_mixedInterior_of_boundaryless T hT (f p)) P Q hbij
  exact ⟨e, hpe, hEq, hInv⟩

private theorem smoothRestriction {A : Set (ModelChart n a M)} {B : Set (ModelChart n b N)}
    {s : Set M} {t : Set N} (hs : IsOpen s) (ht : IsOpen t)
    {g : M → N} (hg : ManifoldSmoothOn A B g s) (hm : MapsTo g s t) :
    ManifoldSmooth (openSubsetAtlas A s hs) (openSubsetAtlas B t ht)
      (fun z : s => (⟨g z.val, hm z.property⟩ : t)) := by
  have hsource := (Geo06.ManifoldMaps.manifoldContDiff_restrict_open
    (⊤ : ℕ∞) A B g s hs).mp hg
  have hcont : Continuous (fun z : s => g z.val) :=
    continuous_iff_continuousAt.mpr fun z => (hsource z).1
  intro z
  refine ⟨(hcont.subtype_mk (fun z => hm z.property)).continuousAt, ?_⟩
  intro c hc d hd hzc hzd
  obtain ⟨hne, d', hd', rfl⟩ := hd
  have hzd' : g z.val ∈ d'.source := by
    simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hzd
  exact (hsource z).2 c hc d' hd' hzc hzd'

private theorem sheetDiffeomorph {A : Set (ModelChart n a M)} {B : Set (ModelChart n b N)}
    {f : M → N} {e : OpenPartialHomeomorph M N} {W : Set M} {V : Set N}
    (hU : IsOpen (W ∩ f ⁻¹' V)) (hV : IsOpen V) (hWe : W ⊆ e.source)
    (heq : EqOn e f e.source) (hf : ManifoldSmooth A B f)
    (hinv : ManifoldSmoothOn B A e.symm e.target) (hVW : V ⊆ f '' W) :
    ∃ d : Diffeomorph (openSubsetAtlas A (W ∩ f ⁻¹' V) hU) (openSubsetAtlas B V hV),
      ∀ z : (W ∩ f ⁻¹' V : Set M), (d.toEquiv z).val = f z.val := by
  let U := W ∩ f ⁻¹' V
  have hVs : V ⊆ e.target := by
    rintro q hq
    obtain ⟨p, hp, rfl⟩ := hVW hq
    rw [← heq (hWe hp)]
    exact e.map_source (hWe hp)
  have hBack : MapsTo e.symm V U := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := hVW hq
    have hep := hWe hp
    have hq' : q = e p := hpq.symm.trans (heq hep).symm
    rw [hq', e.left_inv hep]
    refine ⟨hp, ?_⟩
    change f p ∈ V
    rwa [hpq]
  have hForw : MapsTo f U V := fun _ hz => hz.2
  let d : U ≃ V :=
    { toFun := fun z => ⟨f z.val, hForw z.property⟩
      invFun := fun q => ⟨e.symm q.val, hBack q.property⟩
      left_inv := fun z => Subtype.ext (by
        have hz := hWe z.property.1
        change e.symm (f z.val) = z.val
        rw [← heq hz, e.left_inv hz])
      right_inv := fun q => Subtype.ext (by
        have hq := hVs q.property
        change f (e.symm q.val) = q.val
        rw [← heq (e.map_target hq), e.right_inv hq]) }
  exact ⟨⟨d, smoothRestriction hU hV (fun z _ => hf z) hForw,
    smoothRestriction hV hU (fun q hq => hinv q (hVs hq)) hBack⟩, fun _ => rfl⟩

theorem regularFiberNeighborhood :
    Specs.Geo06.DegreeRegularFiberNeighborhood.regularFiberNeighborhoodType.{u,v} := by
  classical
  intro n a b M N _ _ S T f hS hT hf hproper y hy
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  let fiber := f ⁻¹' {y}
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).1
  have hclosed : IsClosedMap f :=
    (isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun {K} hK => hproper K hK⟩).isClosedMap
  choose e he hEq hInv using fun x : fiber => localInverse S T hS hT hf (hy x x.property)
  have hdiscrete : IsDiscrete fiber := isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
    intro p hp
    let x : fiber := ⟨p, hp⟩
    refine ⟨(e x).source, (e x).open_source, subset_antisymm ?_ ?_⟩
    · intro q hq
      apply mem_singleton_iff.mpr
      apply (e x).injOn hq.1 (he x)
      exact (hEq x hq.1).trans ((mem_singleton_iff.mp hq.2).trans
        ((mem_singleton_iff.mp hp).symm.trans (hEq x (he x)).symm))
    · exact singleton_subset_iff.mpr ⟨he x, hp⟩)
  have hfinite : fiber.Finite := (hproper _ isCompact_singleton).finite hdiscrete
  let : Finite fiber := hfinite
  obtain ⟨O, hO, hsep⟩ := hfinite.t2_separation
  let W (x : fiber) := O x ∩ (e x).source
  have hW (x : fiber) : IsOpen (W x) := (hO x).2.inter (e x).open_source
  have hxW (x : fiber) : x.val ∈ W x := ⟨(hO x).1, he x⟩
  have himage (x : fiber) : IsOpen (f '' W x) := by
    rw [← ((hEq x).mono (show W x ⊆ (e x).source from inter_subset_right)).image_eq]
    exact (e x).isOpen_image_of_subset_source (hW x) inter_subset_right
  let C := (⋃ x, W x)ᶜ
  have hC : IsClosed (f '' C) := hclosed _ (isOpen_iUnion hW).isClosed_compl
  let V := (f '' C)ᶜ ∩ ⋂ x, f '' W x
  have hV : IsOpen V := hC.isOpen_compl.inter (isOpen_iInter_of_finite himage)
  have hyV : y ∈ V := by
    refine ⟨?_, mem_iInter.mpr fun x => ⟨x, hxW x, x.property⟩⟩
    rintro ⟨p, hp, hp'⟩
    exact hp (mem_iUnion_of_mem ⟨p, hp'⟩ (hxW ⟨p, hp'⟩))
  let U (x : fiber) := W x ∩ f ⁻¹' V
  have hU (x : fiber) : IsOpen (U x) := (hW x).inter (hV.preimage hcont)
  refine ⟨hfinite, V, hV, hyV, U, hU, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨hxW x, ?_⟩
    change f x.val ∈ V
    rw [mem_singleton_iff.mp x.property]
    exact hyV
  · intro x x' hne
    exact (hsep x.property x'.property (fun h => hne (Subtype.ext h))).mono
      (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  · apply subset_antisymm
    · intro p hp
      have hpW : p ∈ ⋃ x, W x := by
        by_contra h
        exact hp.1 ⟨p, h, rfl⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hpW
      exact mem_iUnion_of_mem x ⟨hx, hp⟩
    · exact iUnion_subset fun _ => inter_subset_right
  · intro x
    exact sheetDiffeomorph (hU x) hV inter_subset_right (hEq x) hf (hInv x)
      (inter_subset_right.trans (iInter_subset _ x))

end Geo06.DegreeRegularFiberNeighborhood
