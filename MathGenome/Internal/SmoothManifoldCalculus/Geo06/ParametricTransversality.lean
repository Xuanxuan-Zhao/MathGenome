import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ParametricTransversality
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularitySard
import Batteries.Tactic.OpenPrivate

namespace Geo06.ParametricTransversality

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.ProductData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue IsImmersionAtValue)
open Specs.Geo06.ManifoldChartNullSets (NullInChartsValue NullInChartValue)
open Geo06.FiniteRegularityTangent
  (coordinateDifferential_comp coordinateDifferential_id fiberModel_exists)
open Geo06.RegularLevelSubmanifolds (finite_boundary_atlas atlasBoundary_eq_intrinsicBoundary)
open Geo06.ManifoldMapClasses (full_tangent_invariants)
open Set MeasureTheory
open scoped ContDiff

universe u v
set_option linter.style.haveILetI false

open private fiber_dimension constant_coordinateDifferential boundary_lift_regular
  boundary_differential_injective atlasBoundary_zero from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

theorem family_product_exists : family_product_existsType.{u} := by
  intro m a b l M P _ _ S A hA
  obtain ⟨E, hAE, hEA, C, Q, hchart, hmax, hnormal, hboundary, hprod⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,u,u} S A hA
  exact ⟨_, Q, ⟨hprod, Or.inl ⟨hA, rfl, E, hAE, hEA, C, hchart, hmax, hnormal⟩⟩, hboundary⟩

private theorem family_faces {m a : ℕ} {b l q : ModelKind} {M P : Type u}
    [TopologicalSpace M] [TopologicalSpace P]
    {S : SmoothManifold m b M} {A : SmoothManifold a l P}
    {Q : SmoothManifold (m + a) q (M × P)} (hQ : IsFamilyProduct S A Q) :
    atlasBoundary Q.smoothStructure.val =
      atlasBoundary S.smoothStructure.val ×ˢ (univ : Set P) := by
  rw [atlasBoundary_eq_intrinsicBoundary Q, atlasBoundary_eq_intrinsicBoundary S]
  exact hQ.2

open private smoothFromAtlas smoothFromAtlas_map from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage

theorem family_boundary_product : family_boundary_productType.{u} := by
  intro m a b l q M P _ _ S A Q hA hQ
  dsimp only
  let AM := S.smoothStructure.val
  let AQ := Q.smoothStructure.val
  let B := atlasBoundary AM
  let BQ := atlasBoundary AQ
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := Q.topologicalManifold.hausdorff
  letI := Q.topologicalManifold.secondCountable
  have hM := S.smoothStructure.property.1
  have hQ₀ := Q.smoothStructure.property.1
  obtain ⟨hBM, hiM⟩ := finite_boundary_atlas ⊤ (by simp) AM hM
  obtain ⟨hBQ, hiQ⟩ := finite_boundary_atlas ⊤ (by simp) AQ hQ₀
  let R := smoothFromAtlas hBM
  let V := smoothFromAtlas hBQ
  obtain ⟨q', U, hU⟩ := family_product_exists R A hA
  have hfaces := family_faces hQ
  let e : B × P ≃ BQ :=
    { toFun := fun z => ⟨(z.1.val, z.2), (Set.ext_iff.mp hfaces _).mpr ⟨z.1.property, mem_univ _⟩⟩
      invFun := fun z => (⟨z.val.1, ((Set.ext_iff.mp hfaces z.val).mp z.property).1⟩, z.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hi : IsSmoothMap R S Subtype.val := smoothFromAtlas_map hBM S _ hiM
  have hfirst : IsSmoothMap U S (fun z => z.1.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ R.smoothStructure.property.1.1 _ _
      hU.1.1.1 hi
  have hinto : IsSmoothMap U Q (fun z => (z.1.val, z.2)) :=
    (hQ.1.1.2.2 U _).mpr ⟨hfirst, hU.1.1.2.1⟩
  have hforward : ManifoldContDiff ⊤ U.smoothStructure.val (boundaryAtlas AQ) e :=
    boundary_lift_regular (by simp) hQ₀ hinto _
  have hfirst' : ManifoldContDiff ⊤ (boundaryAtlas AQ) (boundaryAtlas AM)
      (Prod.fst ∘ e.symm) :=
    boundary_lift_regular (by simp) hM
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hQ₀.1 Subtype.val Prod.fst hiQ hQ.1.1.1) _
  have hfirstV : IsSmoothMap V R (Prod.fst ∘ e.symm) :=
    (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ _ _ hBQ hBM _).mpr hfirst'
  have hsecond' : ManifoldContDiff ⊤ (boundaryAtlas AQ) A.smoothStructure.val
      (Prod.snd ∘ e.symm) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hQ₀.1 Subtype.val Prod.snd hiQ hQ.1.1.2.1
  have hsecondV : IsSmoothMap V A (Prod.snd ∘ e.symm) :=
    smoothFromAtlas_map hBQ A _ hsecond'
  have hinv : IsSmoothMap V U e.symm := (hU.1.1.2.2 V _).mpr ⟨hfirstV, hsecondV⟩
  have hback : ManifoldContDiff ⊤ (boundaryAtlas AQ) U.smoothStructure.val e.symm :=
    fun x => ⟨(hinv x).1, fun c hc => (hinv x).2 c (SmoothManifolds.subset_maximalExtension hBQ hc)⟩
  exact ⟨R, q', U, rfl, hU, ⟨e, hforward, hback⟩, fun _ => rfl⟩

private theorem lowerAtlas {n : ℕ} {b : ModelKind} {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart n b X)} {r t : ℕ∞}
    (hrt : t ≤ r) (hA : IsContDiffAtlas r A) : IsContDiffAtlas t A := by
  refine ⟨hA.1, fun e he c hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := hA.2 e he c hc
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, G, hG, heq⟩ := h₁ x hx
    exact ⟨U, hU, hxU, G, hG.of_le (by exact_mod_cast hrt), heq⟩
  · intro x hx
    obtain ⟨U, hU, hxU, G, hG, heq⟩ := h₂ x hx
    exact ⟨U, hU, hxU, G, hG.of_le (by exact_mod_cast hrt), heq⟩

private theorem lowerMap {m n : ℕ} {b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (ModelChart m b X)} {B : Set (ModelChart n c Y)}
    {f : X → Y} {r t : ℕ∞} (hrt : t ≤ r)
    (hf : ManifoldContDiff r A B f) : ManifoldContDiff t A B f := by
  exact SmoothManifolds.manifoldContDiff_of_le r t A B f hrt hf

private theorem chartNull_empty {a : ℕ} {b : ModelKind} {P : Type u} [TopologicalSpace P]
    (A : Set (ModelChart a b P)) : NullInChartsValue A ∅ := by
  intro d hd
  simp [NullInChartValue]

private theorem chartNull_union {a : ℕ} {b : ModelKind} {P : Type u} [TopologicalSpace P]
    {A : Set (ModelChart a b P)} {s t : Set P}
    (hs : NullInChartsValue A s) (ht : NullInChartsValue A t) :
    NullInChartsValue A (s ∪ t) := by
  intro d hd
  change volume ((fun p => (d p).val) '' ((s ∪ t) ∩ d.source)) = 0
  rw [Set.union_inter_distrib_right, Set.image_union]
  exact measure_union_null (hs d hd) (ht d hd)

private theorem submersion_zero_target {d : ℕ} {b c : ModelKind} {X : Type u} {P : Type v}
    [TopologicalSpace X] [TopologicalSpace P]
    {D : Set (ModelChart d b X)} {A : Set (ModelChart 0 c P)}
    (hD : IsContDiffAtlas 1 D) (hA : IsContDiffAtlas 1 A)
    {π : X → P} (hπ : ManifoldContDiff 1 D A π) (x : X) :
    IsSubmersionAtValue D A π x := by
  obtain ⟨U⟩ := fiberModel_exists 1 le_rfl D hD x
  obtain ⟨V⟩ := fiberModel_exists 1 le_rfl A hA (π x)
  letI := U.group; letI := U.module; letI := V.group; letI := V.module
  obtain ⟨hfin, hdim⟩ := fiber_dimension hA.1 (π x) V
  letI := hfin
  apply (full_tangent_invariants hD hA π x (hπ x) U V).2.2.mpr
  intro z
  exact ⟨0, (map_zero _).trans ((finrank_zero_iff_forall_zero.mp hdim z).symm)⟩

private theorem projection_critical_null {d a : ℕ} {b c : ModelKind} {X : Type u} {P : Type v}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    {D : Set (ModelChart d b X)} {A : Set (ModelChart a c P)}
    {r : ℕ∞} (hr : 1 ≤ r) (hD : IsContDiffAtlas r D) (hA : IsContDiffAtlas r A)
    {π : X → P} (hπ : ManifoldContDiff r D A π)
    (hsard : ((d - a + 1 : ℕ) : ℕ∞) ≤ r ∨ a = 0) :
    NullInChartsValue A (π '' {x | ¬ IsSubmersionAtValue D A π x}) := by
  obtain h | rfl := hsard
  · -- The finite threshold also applies to every smooth projection.
    exact Geo06.FiniteRegularitySard.manifold_sard (r := d - a + 1) le_rfl
      (lowerAtlas h hD) (lowerAtlas h hA) (lowerMap h hπ)
  · have hempty : {x | ¬ IsSubmersionAtValue D A π x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx =>
        hx (submersion_zero_target (lowerAtlas hr hD) (lowerAtlas hr hA) (lowerMap hr hπ) x)
    rw [hempty, image_empty]
    exact chartNull_empty A

/-- If the tangent of the level projects onto parameter directions, every
vector can be corrected by a level tangent to have zero parameter derivative. -/
private theorem slice_range_sup {U V Y P : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup P] [Module ℝ P]
    (E : U →ₗ[ℝ] V) (B : V →ₗ[ℝ] P) (L : V →ₗ[ℝ] Y) (I : Submodule ℝ Y)
    (hE : LinearMap.range E = LinearMap.ker B)
    (ht : LinearMap.range L ⊔ I = ⊤)
    (hlift : ∀ v, ∃ w, L w ∈ I ∧ B w = B v) :
    LinearMap.range (L.comp E) ⊔ I = ⊤ := by
  apply top_unique
  intro y _
  have hy : y ∈ LinearMap.range L ⊔ I := ht ▸ Submodule.mem_top
  obtain ⟨_, ⟨v, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨w, hw, heq⟩ := hlift v
  have hmem : v - w ∈ LinearMap.range E := by
    rw [hE, LinearMap.mem_ker, map_sub, heq, sub_self]
  obtain ⟨x, hx⟩ := hmem
  refine Submodule.mem_sup.mpr ⟨L (E x), ⟨x, rfl⟩, L w + i, I.add_mem hw hi, ?_⟩
  rw [hx, map_sub]
  abel

section Slice

variable {m a d n k : ℕ} {b c q l e : ModelKind}
  {M P X N : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace N]
  {s : Set N} {M₀ : Set (ModelChart m b M)} {A : Set (ModelChart a c P)}
  {D : Set (ModelChart d q X)} {T : Set (ModelChart n l N)} {C : Set (ModelChart k e s)}

private theorem submersion_of_section (hD : IsContDiffAtlas 1 D) (hA : IsContDiffAtlas 1 A)
    {π : X → P} {σ : P → X}
    (hπ : ManifoldContDiff 1 D A π) (hσ : ManifoldContDiff 1 A D σ)
    (hsec : π ∘ σ = id) (p : P) : IsSubmersionAtValue D A π (σ p) := by
  obtain ⟨V⟩ := fiberModel_exists 1 le_rfl D hD (σ p)
  obtain ⟨J⟩ := fiberModel_exists 1 le_rfl A hA (π (σ p))
  obtain ⟨J₀⟩ := fiberModel_exists 1 le_rfl A hA p
  letI := V.group; letI := V.module; letI := J.group; letI := J.module
  letI := J₀.group; letI := J₀.module
  have hid : IsSubmersionAtValue A A (π ∘ σ) p := by
    rw [hsec]
    have h := (SmoothManifolds.manifoldContDiff_id 1 A hA) p
    apply (full_tangent_invariants hA hA id p h J₀ J₀).2.2.mpr
    change Function.Surjective (coordinateDifferential hA.1 hA.1 id p J₀ J₀)
    rw [coordinateDifferential_id hA p J₀]
    exact fun v => ⟨v, rfl⟩
  have h : Function.Surjective (coordinateDifferential hA.1 hA.1 (π ∘ σ) p J₀ J) :=
    (full_tangent_invariants hA hA (π ∘ σ) p hid.1 J₀ J).2.2.mp hid
  rw [coordinateDifferential_comp hA hD hA σ π p (hσ p) (hπ (σ p)) J₀ V J] at h
  exact (full_tangent_invariants hD hA π (σ p) (hπ (σ p)) V J).2.2.mpr
    (fun v => by
      obtain ⟨z, hz⟩ := h v
      exact ⟨coordinateDifferential hA.1 hD.1 σ p J₀ V z, hz⟩)

private theorem transverse_along_slice
    (hM : IsContDiffAtlas 1 M₀) (hA : IsContDiffAtlas 1 A)
    (hD : IsContDiffAtlas 1 D) (hT : IsContDiffAtlas 1 T) (hC : IsAtlas C)
    {j : M → X} {π : X → P} {ρ : X → M} {f : X → N}
    (hj : ManifoldContDiff 1 M₀ D j) (hπ : ManifoldContDiff 1 D A π)
    (hρ : ManifoldContDiff 1 D M₀ ρ) (hf : ManifoldContDiff 1 D T f)
    (hret : ρ ∘ j = id) (p : P) (hconst : π ∘ j = fun _ => p)
    (hd : d = m + a) (x : M) (hx : f (j x) ∈ s)
    (hsurj : IsSubmersionAtValue D A π (j x))
    (ht : TransverseAt hD.1 hT.1 hC f (j x) hx)
    (hlift : ∀ (V : FiberModel D (j x)) (G : FiberModel T (f (j x)))
      (H : FiberModel C ⟨f (j x), hx⟩) (J : FiberModel A (π (j x))),
      letI := V.group; letI := V.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module; letI := J.group; letI := J.module
      let L := coordinateDifferential hD.1 hT.1 f (j x) V G
      let I := LinearMap.range (coordinateDifferential hC hT.1 Subtype.val ⟨f (j x), hx⟩ H G)
      let B := coordinateDifferential hD.1 hA.1 π (j x) V J
      ∀ v, ∃ w, L w ∈ I ∧ B w = B v) :
    TransverseAt hM.1 hT.1 hC (f ∘ j) x hx := by
  intro U G H
  obtain ⟨V⟩ := fiberModel_exists 1 le_rfl D hD (j x)
  obtain ⟨J⟩ := fiberModel_exists 1 le_rfl A hA (π (j x))
  obtain ⟨R⟩ := fiberModel_exists 1 le_rfl M₀ hM (ρ (j x))
  letI := U.group; letI := U.module; letI := V.group; letI := V.module
  letI : AddCommGroup (CoordinateTangent T (f (j x))) := G.group
  letI : Module ℝ (CoordinateTangent T (f (j x))) := G.module
  letI := H.group; letI := H.module
  letI := J.group; letI := J.module; letI := R.group; letI := R.module
  let E := coordinateDifferential hM.1 hD.1 j x U V
  let B := coordinateDifferential hD.1 hA.1 π (j x) V J
  let L := coordinateDifferential hD.1 hT.1 f (j x) V G
  have hret_inj : IsImmersionAtValue M₀ M₀ (ρ ∘ j) x := by
    rw [hret]
    have hid := (SmoothManifolds.manifoldContDiff_id 1 M₀ hM) x
    apply (full_tangent_invariants hM hM id x hid U U).2.1.mpr
    change Function.Injective (coordinateDifferential hM.1 hM.1 id x U U)
    rw [coordinateDifferential_id hM x U]
    exact fun _ _ h => h
  have hEinj : Function.Injective E := by
    have h : Function.Injective (coordinateDifferential hM.1 hM.1 (ρ ∘ j) x U R) :=
      (full_tangent_invariants hM hM (ρ ∘ j) x hret_inj.1 U R).2.1.mp hret_inj
    rw [coordinateDifferential_comp hM hD hM j ρ x (hj x) (hρ (j x)) U V R] at h
    exact fun y z hyz => h (congrArg (coordinateDifferential hD.1 hM.1 ρ (j x) V R) hyz)
  have hc : ∀ y, (π ∘ j) y = (π ∘ j) x := fun y =>
    (congrFun hconst y).trans (congrFun hconst x).symm
  have hBE : B.comp E = 0 :=
    (coordinateDifferential_comp hM hD hA j π x (hj x) (hπ (j x)) U V J).symm.trans
      (constant_coordinateDifferential hM.1 hA.1 (π ∘ j) x hc U J)
  have hBsurj : Function.Surjective B :=
    (full_tangent_invariants hD hA π (j x) (hπ (j x)) V J).2.2.mp hsurj
  obtain ⟨finV, dimV⟩ := fiber_dimension hD.1 (j x) V
  obtain ⟨finJ, dimJ⟩ := fiber_dimension hA.1 (π (j x)) J
  obtain ⟨finU, dimU⟩ := fiber_dimension hM.1 x U
  letI := finV
  letI := finJ
  letI := finU
  have hdim := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hBsurj, finrank_top, dimJ, dimV] at hdim
  have hE : LinearMap.range E = LinearMap.ker B :=
    Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.mpr hBE)
      ((LinearMap.finrank_range_of_inj hEinj).trans (dimU.trans (by omega)))
  rw [coordinateDifferential_comp hM hD hT j f x (hj x) (hf (j x)) U V G]
  exact slice_range_sup E B L _ hE (ht V G H) (hlift V G H J)

end Slice

private theorem projection_lifts
    {d a n k e : ℕ} {b c l t j : ModelKind} {X P N W : Type u}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace N] [TopologicalSpace W]
    {s : Set N} {D : Set (ModelChart d b X)} {A : Set (ModelChart a c P)}
    {T : Set (ModelChart n l N)} {C : Set (ModelChart k t s)} {R : Set (ModelChart e j W)}
    (hD : IsContDiffAtlas 1 D) (hA : IsContDiffAtlas 1 A) (hT : IsAtlas T)
    (hC : IsAtlas C) (hR : IsContDiffAtlas 1 R)
    {π : X → P} {i : W → X} {f : X → N}
    (hπ : ManifoldContDiff 1 D A π) (hi : ManifoldContDiff 1 R D i)
    (w : W) (hw : f (i w) ∈ s) (hreg : IsSubmersionAtValue R A (π ∘ i) w)
    (V : FiberModel D (i w)) (G : FiberModel T (f (i w)))
    (H : FiberModel C ⟨f (i w), hw⟩) (J : FiberModel A (π (i w))) :
    letI := V.group; letI := V.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module; letI := J.group; letI := J.module
    let L := coordinateDifferential hD.1 hT f (i w) V G
    let I := LinearMap.range (coordinateDifferential hC hT Subtype.val ⟨f (i w), hw⟩ H G)
    let B := coordinateDifferential hD.1 hA.1 π (i w) V J
    (∀ K : FiberModel R w, letI := K.group; letI := K.module
      LinearMap.range (coordinateDifferential hR.1 hD.1 i w K V) = I.comap L) →
      ∀ v, ∃ z, L z ∈ I ∧ B z = B v := by
  letI := V.group; letI := V.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module; letI := J.group; letI := J.module
  dsimp only
  intro htan v
  obtain ⟨K⟩ := fiberModel_exists 1 le_rfl R hR w
  letI := K.group; letI := K.module
  let E := coordinateDifferential hR.1 hD.1 i w K V
  let B := coordinateDifferential hD.1 hA.1 π (i w) V J
  have hcomp := coordinateDifferential_comp hR hD hA i π w (hi w) (hπ (i w)) K V J
  have hsub : Function.Surjective (coordinateDifferential hR.1 hA.1 (π ∘ i) w K J) :=
    (full_tangent_invariants hR hA (π ∘ i) w hreg.1 K J).2.2.mp hreg
  rw [hcomp] at hsub
  obtain ⟨z, hz⟩ := hsub (B v)
  refine ⟨E z, ?_, hz⟩
  have hmem : E z ∈ LinearMap.range E := LinearMap.mem_range_self E z
  rw [htan K] at hmem
  exact hmem

/-- Pull the boundary tangent formula from the ambient tangent back through the
injective differential of the ambient boundary inclusion. -/
private theorem boundary_range {U V W Y : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]
    (E : V →ₗ[ℝ] W) (J : U →ₗ[ℝ] V) (L : W →ₗ[ℝ] Y) (I : Submodule ℝ Y)
    (hE : Function.Injective E)
    (hJ : LinearMap.range (E.comp J) = I.comap L ⊓ LinearMap.range E) :
    LinearMap.range J = I.comap (L.comp E) := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    have h : E (J z) ∈ LinearMap.range (E.comp J) :=
      LinearMap.mem_range_self (E.comp J) z
    rw [hJ] at h
    exact h.1
  · intro hv
    have h : E v ∈ LinearMap.range (E.comp J) := by
      rw [hJ]
      exact ⟨hv, LinearMap.mem_range_self E v⟩
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hE hz⟩

private theorem transverse_of_zero_codimension
    {m n k : ℕ} {b c d : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m b M)} {T : Set (ModelChart n c N)} {C : Set (ModelChart k d s)}
    (hA : IsAtlas A) (hT : IsContDiffAtlas 1 T) (hC : IsContDiffAtlas 1 C)
    (hi : Specs.Geo06.ManifoldMapClasses.IsContDiffEmbeddedInclusionValue C T 1)
    (hcodim : n - k = 0) {f : M → N} (x : M) (hx : f x ∈ s) :
    TransverseAt hA hT.1 hC.1 f x hx := by
  intro U G J
  letI := U.group; letI := U.module; letI := G.group; letI := G.module
  letI := J.group; letI := J.module
  let I := coordinateDifferential hC.1 hT.1 Subtype.val ⟨f x, hx⟩ J G
  obtain ⟨finJ, dimJ⟩ := fiber_dimension hC.1 ⟨f x, hx⟩ J
  obtain ⟨finG, dimG⟩ := fiber_dimension hT.1 (f x) G
  letI := finJ
  letI := finG
  have hinj := (full_tangent_invariants hC hT Subtype.val ⟨f x, hx⟩
    (hi.2 ⟨f x, hx⟩) J G).2.1.mp (hi.1.1 ⟨f x, hx⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dimJ, dimG] at hle
  have htop : LinearMap.range I = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans
      (dimJ.trans ((show k = n by omega).trans dimG.symm)))
  change _ ⊔ LinearMap.range I = ⊤
  rw [htop, sup_top_eq]

set_option maxHeartbeats 1000000 in
theorem parametric_transversality : parametric_transversalityType.{u} := by
  intro m a n k b l c d q M P N _ _ _ S A T Q s C F r hr hAb hTb hQprod
    hC hCb hi hf hMb hQb ht htb
  dsimp only
  intro hrange
  classical
  let AM := S.smoothStructure.val
  let AP := A.smoothStructure.val
  let AT := T.smoothStructure.val
  let AQ := Q.smoothStructure.val
  let f : M × P → N := fun z => F (z.2, z.1)
  have hMs := S.smoothStructure.property.1
  have hAs := A.smoothStructure.property.1
  have hTs := T.smoothStructure.property.1
  have hQs := Q.smoothStructure.property.1
  have hT₁ := lowerAtlas (show (1 : ℕ∞) ≤ ⊤ by simp) hTs
  have hC₁ := lowerAtlas hr hC
  by_cases hc : n - k = 0
  · refine ⟨∅, chartNull_empty AP, fun _ => rfl, fun p _ => ⟨?_, ?_⟩⟩
    · intro x hx
      exact transverse_of_zero_codimension hMs.1 hT₁ hC₁ ⟨hi.1, lowerMap hr hi.2⟩ hc x hx
    · intro x hx
      exact transverse_of_zero_codimension hMb.1 hT₁ hC₁ ⟨hi.1, lowerMap hr hi.2⟩ hc x hx
  by_cases he : ∀ z, F z ∉ s
  · refine ⟨∅, chartNull_empty AP, fun _ => rfl, fun p _ => ⟨?_, ?_⟩⟩
    · exact fun x hx => (he (p, x) hx).elim
    · exact fun x hx => (he (p, x.val) hx).elim
  have hsard : ((m - (n - k) + 1 : ℕ) : ℕ∞) ≤ r ∨ a = 0 := by
    rcases hrange with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hc h).elim
    · exact (he h).elim
  letI : T2Space P := A.topologicalManifold.hausdorff
  letI : SecondCountableTopology P := A.topologicalManifold.secondCountable
  letI : T2Space (M × P) := Q.topologicalManifold.hausdorff
  letI : SecondCountableTopology (M × P) := Q.topologicalManifold.secondCountable
  letI : T2Space N := T.topologicalManifold.hausdorff
  letI : SecondCountableTopology N := T.topologicalManifold.secondCountable
  have hAr := lowerAtlas (show r ≤ ⊤ by exact le_top) hAs
  have hTr := lowerAtlas (show r ≤ ⊤ by exact le_top) hTs
  have hQr := lowerAtlas (show r ≤ ⊤ by exact le_top) hQs
  have hQbr := lowerAtlas (show r ≤ ⊤ by exact le_top) hQb
  have hfr := lowerMap (show r ≤ ⊤ by exact le_top) hf
  have hTb' : atlasBoundary AT = ∅ := (atlasBoundary_eq_intrinsicBoundary T).trans hTb
  obtain ⟨W, hW, hiW, _, _, hface, hWb, hWbi, htan, hbtan⟩ :=
    Geo06.TransverseInverseImage.transverse_preimage r hr s f AQ AT C hQr hTr hC
      hTb' hCb hi hfr hQbr ht htb
  let i : (f ⁻¹' s) → M × P := Subtype.val
  let ib : atlasBoundary W → atlasBoundary AQ :=
    fun z => ⟨z.val.val, (Set.ext_iff.mp hface z.val).mp z.property⟩
  have hiWb : ManifoldContDiff r (boundaryAtlas W) AQ (fun z => z.val.val) :=
    SmoothManifolds.manifoldContDiff_comp r _ _ _ hW.1 Subtype.val i hWbi hiW.2
  have hib := boundary_lift_regular hr hQr hiWb (fun z => (Set.ext_iff.mp hface z.val).mp z.property)
  have hprod := hQprod.1.1
  have hPrM : ManifoldContDiff ⊤ AQ AM (Prod.fst : M × P → M) := hprod.1
  have hPrP : ManifoldContDiff ⊤ AQ AP (Prod.snd : M × P → P) := hprod.2.1
  have hQbi := (finite_boundary_atlas ⊤ (by simp) AQ hQs).2
  have hPrPb : ManifoldContDiff ⊤ (boundaryAtlas AQ) AP (fun z => z.val.2) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hQs.1 _ _ hQbi hPrP
  let π : (f ⁻¹' s) → P := Prod.snd ∘ i
  let πb : atlasBoundary W → P := fun z => z.val.val.2
  have hπ : ManifoldContDiff r W AP π :=
    SmoothManifolds.manifoldContDiff_comp r _ _ _ hQr.1 i Prod.snd hiW.2
      (lowerMap le_top hPrP)
  have hπb : ManifoldContDiff r (boundaryAtlas W) AP πb :=
    SmoothManifolds.manifoldContDiff_comp r _ _ _ hQbr.1 ib (fun z => z.val.2) hib
      (lowerMap le_top hPrPb)
  let bad₁ := π '' {z | ¬ IsSubmersionAtValue W AP π z}
  let bad₂ := πb '' {z | ¬ IsSubmersionAtValue (boundaryAtlas W) AP πb z}
  have hsard₁ : (((m + a - (n - k)) - a + 1 : ℕ) : ℕ∞) ≤ r ∨ a = 0 :=
    hsard.imp_left fun h => le_trans (by exact_mod_cast (show
      m + a - (n - k) - a + 1 ≤ m - (n - k) + 1 by omega)) h
  have hsard₂ : (((m + a - (n - k) - 1) - a + 1 : ℕ) : ℕ∞) ≤ r ∨ a = 0 :=
    hsard.imp_left fun h => le_trans (by exact_mod_cast (show
      m + a - (n - k) - 1 - a + 1 ≤ m - (n - k) + 1 by omega)) h
  have hnull₁ : NullInChartsValue AP bad₁ := projection_critical_null hr hW hAr hπ hsard₁
  have hnull₂ : NullInChartsValue AP bad₂ := projection_critical_null hr hWb hAr hπb hsard₂
  have hnull := chartNull_union hnull₁ hnull₂
  refine ⟨bad₁ ∪ bad₂, hnull, ?_, ?_⟩
  · intro h
    have hz : a = 0 := h.resolve_right (not_or_intro hc he)
    subst a
    exact (Geo06.ManifoldChartNullSets.nullInCharts_zero_iff hAs.1 _).mp hnull
  intro p hp
  have hM₁ := lowerAtlas (show (1 : ℕ∞) ≤ ⊤ by simp) hMs
  have hA₁ := lowerAtlas hr hAr
  have hQ₁ := lowerAtlas hr hQr
  have hQb₁ := lowerAtlas hr hQbr
  have hW₁ := lowerAtlas hr hW
  have hWb₁ := lowerAtlas hr hWb
  have hMb₁ := lowerAtlas (show (1 : ℕ∞) ≤ ⊤ by simp) hMb
  have hPrP₁ := lowerMap (show (1 : ℕ∞) ≤ ⊤ by simp) hPrP
  have hPrPb₁ := lowerMap (show (1 : ℕ∞) ≤ ⊤ by simp) hPrPb
  have hf₁ := lowerMap hr hfr
  have hQbi₁ := lowerMap (show (1 : ℕ∞) ≤ ⊤ by simp) hQbi
  have hfb₁ : ManifoldContDiff 1 (boundaryAtlas AQ) AT (fun z => f z.val) :=
    SmoothManifolds.manifoldContDiff_comp 1 _ _ _ hQs.1 Subtype.val f hQbi₁ hf₁
  have hj (p : P) : ManifoldContDiff ⊤ AM AQ (fun x => (x, p)) :=
    (hprod.2.2 S _).mpr ⟨SmoothManifolds.manifoldContDiff_id ⊤ _ hMs, smoothConstant S A p⟩
  have hσ (x : M) : ManifoldContDiff ⊤ AP AQ (fun y => (x, y)) :=
    (hprod.2.2 A _).mpr ⟨smoothConstant A S x, SmoothManifolds.manifoldContDiff_id ⊤ _ hAs⟩
  have hqface : atlasBoundary AQ = atlasBoundary AM ×ˢ (univ : Set P) :=
    family_faces hQprod
  let jb : P → atlasBoundary AM → atlasBoundary AQ :=
    fun y x => ⟨(x.val, y), hqface.symm ▸ ⟨x.property, mem_univ _⟩⟩
  let ρb : atlasBoundary AQ → atlasBoundary AM :=
    fun z => ⟨z.val.1, ((Set.ext_iff.mp hqface z.val).mp z.property).1⟩
  have hρb : ManifoldContDiff ⊤ (boundaryAtlas AQ) (boundaryAtlas AM) ρb :=
    boundary_lift_regular (by simp) hMs
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hQs.1 Subtype.val Prod.fst hQbi hPrM) _
  have hMbi := (finite_boundary_atlas ⊤ (by simp) AM hMs).2
  have hjb (p : P) : ManifoldContDiff ⊤ (boundaryAtlas AM) (boundaryAtlas AQ) (jb p) :=
    boundary_lift_regular (by simp) hQs
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hMs.1 Subtype.val _ hMbi (hj p)) _
  have hσb (x : atlasBoundary AM) :
      ManifoldContDiff ⊤ AP (boundaryAtlas AQ) (fun y => jb y x) :=
    boundary_lift_regular (by simp) hQs (hσ x.val) _
  constructor
  · intro x hx
    let z : f ⁻¹' s := ⟨(x, p), hx⟩
    have hreg : IsSubmersionAtValue W AP π z := by
      by_contra hh
      exact hp (Or.inl (mem_image_of_mem π (show z ∈ {z | ¬ IsSubmersionAtValue W AP π z} from hh)))
    have hsur := submersion_of_section hQ₁ hA₁ hPrP₁ (lowerMap (by simp) (hσ x)) rfl p
    refine transverse_along_slice hM₁ hA₁ hQ₁ hT₁ hC.1
      (j := fun y => (y, p)) (π := Prod.snd) (ρ := Prod.fst) (f := f)
      (lowerMap (by simp) (hj p))
      hPrP₁ (lowerMap (by simp) hPrM) hf₁ rfl p rfl rfl x hx hsur (ht (x,p) hx) ?_
    intro V G H J
    exact projection_lifts hQ₁ hA₁ hTr.1 hC.1 hW₁
      (π := Prod.snd) (i := i) (f := f) hPrP₁ (lowerMap hr hiW.2) z hx hreg
      V G H J (fun K => (htan z V G H K).2)
  · intro x hx
    let z : f ⁻¹' s := ⟨(x.val, p), hx⟩
    let zb : atlasBoundary W := ⟨z, (Set.ext_iff.mp hface z).mpr (jb p x).property⟩
    have hreg : IsSubmersionAtValue (boundaryAtlas W) AP πb zb := by
      by_contra hh
      exact hp (Or.inr (mem_image_of_mem πb
        (show zb ∈ {z | ¬ IsSubmersionAtValue (boundaryAtlas W) AP πb z} from hh)))
    have hm : 0 < m := by
      by_contra hh
      have hz : m = 0 := by omega
      subst m
      exact (Set.ext_iff.mp (atlasBoundary_zero AM) x.val).mp x.property
    have hdim : m + a - 1 = m - 1 + a := by omega
    have hsur := submersion_of_section hQb₁ hA₁ hPrPb₁
      (lowerMap (by simp) (hσb x)) rfl p
    refine transverse_along_slice hMb₁ hA₁ hQb₁ hT₁ hC.1
      (j := jb p) (π := fun y => y.val.2) (ρ := ρb) (f := fun y => f y.val)
      (lowerMap (by simp) (hjb p))
      hPrPb₁ (lowerMap (by simp) hρb) hfb₁ rfl p rfl hdim x hx hsur (htb (jb p x) hx) ?_
    intro V G H J
    refine projection_lifts hQb₁ hA₁ hTr.1 hC.1 hWb₁
      (π := fun y => y.val.2) (i := ib) (f := fun y => f y.val) hPrPb₁ (lowerMap hr hib)
      zb hx hreg V G H J ?_
    intro K
    obtain ⟨U⟩ := fiberModel_exists 1 le_rfl AQ hQ₁ ((Subtype.val ∘ ib) zb)
    letI := U.group; letI := U.module
    letI : AddCommGroup (CoordinateTangent AQ (ib zb).val) := U.group
    letI : Module ℝ (CoordinateTangent AQ (ib zb).val) := U.module
    letI : AddCommGroup (CoordinateTangent (boundaryAtlas AQ) (ib zb)) := V.group
    letI : Module ℝ (CoordinateTangent (boundaryAtlas AQ) (ib zb)) := V.module
    letI := K.group; letI := K.module
    letI : AddCommGroup (CoordinateTangent AT (f (ib zb).val)) := G.group
    letI : Module ℝ (CoordinateTangent AT (f (ib zb).val)) := G.module
    letI : AddCommGroup (CoordinateTangent AT ((f ∘ Subtype.val) (ib zb))) := G.group
    letI : Module ℝ (CoordinateTangent AT ((f ∘ Subtype.val) (ib zb))) := G.module
    letI := H.group; letI := H.module
    have hchain₁ := coordinateDifferential_comp hWb₁ hQb₁ hQ₁ ib Subtype.val zb
      (lowerMap hr hib zb) (hQbi₁ (ib zb)) K V U
    have hchain₂ := coordinateDifferential_comp hQb₁ hQ₁ hT₁ Subtype.val f (ib zb)
      (hQbi₁ (ib zb)) (hf₁ (ib zb).val) V U G
    have hE := boundary_differential_injective hr hQr hQbr (ib zb) V U
    let I := LinearMap.range (coordinateDifferential hC.1 hT₁.1 Subtype.val ⟨f (ib zb).val, hx⟩ H G)
    let E := coordinateDifferential hQb₁.1 hQ₁.1 Subtype.val (ib zb) V U
    let L := coordinateDifferential hQ₁.1 hT₁.1 f (ib zb).val U G
    let D := coordinateDifferential hWb₁.1 hQb₁.1 ib zb K V
    have htan' : LinearMap.range
        (coordinateDifferential hWb₁.1 hQ₁.1 (Subtype.val ∘ ib) zb K U) =
        I.comap L ⊓ LinearMap.range E := (hbtan zb U G H V K).2
    rw [hchain₁] at htan'
    change LinearMap.range D =
      I.comap (coordinateDifferential hQb₁.1 hT₁.1 (f ∘ Subtype.val) (ib zb) V G)
    rw [hchain₂]
    exact boundary_range E D L I hE htan'

end Geo06.ParametricTransversality
