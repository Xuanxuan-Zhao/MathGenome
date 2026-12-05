import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryVelocityCones
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.FaceOrientations

/-! Outward-first orientations on intrinsic ordinary boundaries. -/

set_option autoImplicit false

noncomputable section

namespace Geo06.OutwardFirstOrientation

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.TangentData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
open Specs.Geo06.OutwardFirstOrientation Set Filter Topology
open scoped ContDiff SmoothManifolds.BoundaryConeData

universe u v

abbrev IsOutward : IsOutwardType.{u} := @IsOutwardValue.{u}
abbrev normalWedge : normalWedgeType.{u, v} := @normalWedgeValue.{u, v}
abbrev IsInducedOrientation : IsInducedOrientationType.{u} :=
  @IsInducedOrientationValue.{u}

theorem normal_rays : normal_raysType.{u} :=
  SmoothManifolds.BoundaryOrientations.normal_rays

theorem outward_independent : outward_independentType.{u} :=
  SmoothManifolds.BoundaryOrientations.outward_independent

private theorem naturalBoundary {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold (n + 1) a M) :
    let A := Specs.Geo06.IntrinsicBoundary.faceRestrictionAtlasValue
      (intrinsicBoundary S) S.smoothStructure.val
    ∃ B : SmoothManifold n .euclidean (intrinsicBoundary S),
      B.topologicalManifold.atlas = A ∧
        B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧ IsNaturalBoundary S B := by
  obtain ⟨B, hA, hmax, _, hi, hf⟩ := Geo06.IntrinsicBoundary.exists_boundary_smoothManifold S
  refine ⟨B, hA, hmax, hi, ?_⟩
  intro c hc hp
  obtain ⟨b, hb, hface⟩ := hf c hc hp
  refine ⟨b, ?_, hface⟩
  let C := B.smoothStructure.val
  have hC := B.smoothStructure.property.1
  have heq : maximalExtension (⊤ : ℕ∞) C = C :=
    B.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hC)
      (SmoothManifolds.subset_maximalExtension hC)
  have hb' : b ∈ maximalExtension (⊤ : ℕ∞) C := by
    intro d hd
    have hd' : d ∈ maximalExtension (⊤ : ℕ∞)
        (Specs.Geo06.IntrinsicBoundary.faceRestrictionAtlasValue
          (intrinsicBoundary S) S.smoothStructure.val) := by
      rw [← hmax]
      exact hd
    exact SmoothManifolds.contDiffCompatible_symm (hd' b hb)
  simpa only [heq] using hb'

theorem boundary_orientation : boundary_orientationType.{u} := by
  intro n a M _ S o
  exact ⟨naturalBoundary S, (SmoothManifolds.BoundaryOrientations.boundary_orientation S o).2⟩

theorem mixed_boundary_orientation : mixed_boundary_orientationType.{u} := by
  intro n M _ _ _ A hA
  obtain ⟨T, S, hT, hTs, hS, hp, hcharts, hfaces⟩ :=
    Geo06.BoundaryVelocityCones.mixed_atlas_boundary_model A hA
  obtain ⟨B, _, hB, hnat⟩ := naturalBoundary S
  exact ⟨T, S, hT, hTs, hS, hp, hcharts, B, hnat, hB.trans hfaces.symm,
    fun o => (boundary_orientation S o).2 B hnat⟩

theorem boundary_chart_sign : boundary_chart_signType.{u} :=
  SmoothManifolds.BoundaryOrientations.boundary_chart_sign

theorem interval_sign : interval_signType :=
  SmoothManifolds.BoundaryOrientations.interval_sign

private theorem orientedProduct
    {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (o : Orientation S) (q : Orientation T)
    (h : intrinsicBoundary S = ∅ ∨ intrinsicBoundary T = ∅) :
    ∃ k, ∃ P : SmoothManifold (m + n) k (M × N),
      IsSmoothProduct S T P ∧ ∃ r : Orientation P, IsProductOrientation o q r := by
  obtain ⟨k, P, hfst, hsnd, hpair, hdiff, r, hr, _⟩ :=
    Geo06.ProductOrientations.ordinary_product S T o q h
  exact ⟨k, P, ⟨hfst, hsnd, hpair, hdiff⟩, r, hr⟩

private theorem leftBoundary
    {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N))
    (hP : IsSmoothProduct S T P) (hT : intrinsicBoundary T = ∅) :
    intrinsicBoundary P = intrinsicBoundary S ×ˢ (univ : Set N) := by
  obtain ⟨_, _, _, _, Q, _, _, _, hboundary, hQ⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,u,u} S T hT
  have hPQ : IsSmoothMap P Q id :=
    (hQ.2.2 P id).mpr ⟨hP.1, hP.2.1⟩
  have hQP : IsSmoothMap Q P id := hP.2.2.1 Q Prod.fst Prod.snd hQ.1 hQ.2.1
  let e : Diffeomorph P.smoothStructure.val Q.smoothStructure.val :=
    ⟨Equiv.refl _, hPQ, hQP⟩
  ext p
  have h := SmoothManifolds.diffeomorph_boundary_iff P Q e p
  change p ∈ intrinsicBoundary Q ↔ p ∈ intrinsicBoundary P at h
  rw [hboundary] at h
  exact h.symm

private theorem rightBoundary
    {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N))
    (hP : IsSmoothProduct S T P) (hS : intrinsicBoundary S = ∅) :
    intrinsicBoundary P = (univ : Set M) ×ˢ intrinsicBoundary T := by
  obtain ⟨_, _, _, _, Q, _, _, _, hboundary, hQ⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,u,u} T S hS
  have hPQ : IsSmoothMap P Q Prod.swap :=
    (hQ.2.2 P Prod.swap).mpr ⟨hP.2.1, hP.1⟩
  have hQP : IsSmoothMap Q P Prod.swap := hP.2.2.1 Q Prod.snd Prod.fst hQ.2.1 hQ.1
  let e : Diffeomorph P.smoothStructure.val Q.smoothStructure.val :=
    ⟨Equiv.prodComm M N, hPQ, hQP⟩
  ext p
  have h := SmoothManifolds.diffeomorph_boundary_iff P Q e p
  change p.swap ∈ intrinsicBoundary Q ↔ p ∈ intrinsicBoundary P at h
  rw [hboundary] at h
  simpa using h.symm

private theorem smoothIntoBoundary
    {d n : ℕ} {a b : ModelKind} {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
    (Q : SmoothManifold d a X) (S : SmoothManifold (n + 1) b M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)) (hB : IsNaturalBoundary S B)
    (f : X → intrinsicBoundary S) (hf : IsSmoothMap Q S (Subtype.val ∘ f)) :
    IsSmoothMap Q B f := by
  intro p
  have hQ := Q.smoothStructure.property.1
  obtain ⟨c, hc, hpc⟩ := hQ.1 p
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 (f p).val
  obtain ⟨d, hd, hface⟩ := hB.2 e he ⟨⟨f p, hpe⟩⟩
  have hpd : f p ∈ d.source := hface.1.symm ▸ hpe
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _ hQ
    B.smoothStructure.property.1 f p).mpr
  refine ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hf p).1,
    c, hc, d, hd, hpc, hpd, ?_⟩
  obtain ⟨U, hU, hpU, G, hG, heq⟩ := (hf p).2 c hc e he hpc hpe
  have hproj : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Euclidean (n + 1) => (Fin.init z : Euclidean n)) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.castSucc)
  refine ⟨U, hU, hpU, (fun z => Fin.init (G z)),
    hproj.contDiffOn.comp hG (mapsTo_univ _ _), ?_⟩
  filter_upwards [heq, (hf p).1 (e.open_source.mem_nhds hpe)] with x hx hxe
  have hxd : f x ∈ d.source := hface.1.symm ▸ hxe
  exact (congrArg Fin.init hx).trans (funext (hface.2.2 (f x) hxd)).symm

private theorem smoothComp
    {l m n : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (Q : SmoothManifold l a X) (R : SmoothManifold m b Y) (P : SmoothManifold n c Z)
    (f : X → Y) (g : Y → Z) (hf : IsSmoothMap Q R f) (hg : IsSmoothMap R P g) :
    IsSmoothMap Q P (g ∘ f) :=
  SmoothManifolds.manifoldContDiff_comp _ _ _ _ R.smoothStructure.property.1.1 f g hf hg

private theorem leftBoundaryIdentification
    {m n : ℕ} {a b k j : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold (m + 1) a M) (T : SmoothManifold n b N)
    (B : SmoothManifold m .euclidean (intrinsicBoundary S))
    (P : SmoothManifold ((m + 1) + n) k (M × N))
    (F : SmoothManifold (m + n) j (intrinsicBoundary S × N))
    (hB : IsNaturalBoundary S B) (hP : IsSmoothProduct S T P) (hF : IsSmoothProduct B T F)
    (hb : intrinsicBoundary P = intrinsicBoundary S ×ˢ (univ : Set N)) :
    IsSmoothBoundaryIdentification P F (fun p => (p.1.val, p.2)) := by
  refine ⟨IsEmbedding.subtypeVal.prodMap IsEmbedding.id, ?_, ?_⟩
  · rw [hb]
    ext p
    constructor
    · rintro ⟨⟨q, y⟩, rfl⟩
      exact ⟨q.property, mem_univ y⟩
    · intro hp
      exact ⟨(⟨p.1, hp.1⟩, p.2), rfl⟩
  intro d c X _ Q f
  let ι : intrinsicBoundary S × N → M × N := fun p => (p.1.val, p.2)
  have hι : IsSmoothMap F P ι :=
    SmoothManifolds.BoundaryOrientations.smooth_product_map_left B S T F P
      hF hP Subtype.val hB.1
  constructor
  · exact fun hf => smoothComp Q F P f ι hf hι
  · intro hf
    exact hF.2.2.1 Q (Prod.fst ∘ f) (Prod.snd ∘ f)
      (smoothIntoBoundary Q S B hB (Prod.fst ∘ f)
        (smoothComp Q P S (ι ∘ f) Prod.fst hf hP.1))
      (smoothComp Q P T (ι ∘ f) Prod.snd hf hP.2.1)

private theorem rightBoundaryIdentification
    {m n : ℕ} {a b k j : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold (n + 1) b N)
    (B : SmoothManifold n .euclidean (intrinsicBoundary T))
    (P : SmoothManifold (m + (n + 1)) k (M × N))
    (F : SmoothManifold (m + n) j (M × intrinsicBoundary T))
    (hB : IsNaturalBoundary T B) (hP : IsSmoothProduct S T P) (hF : IsSmoothProduct S B F)
    (hb : intrinsicBoundary P = (univ : Set M) ×ˢ intrinsicBoundary T) :
    IsSmoothBoundaryIdentification P F (fun p => (p.1, p.2.val)) := by
  refine ⟨IsEmbedding.id.prodMap IsEmbedding.subtypeVal, ?_, ?_⟩
  · rw [hb]
    ext p
    constructor
    · rintro ⟨⟨x, q⟩, rfl⟩
      exact ⟨mem_univ x, q.property⟩
    · intro hp
      exact ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩
  intro d c X _ Q f
  let ι : M × intrinsicBoundary T → M × N := fun p => (p.1, p.2.val)
  have hι : IsSmoothMap F P ι :=
    SmoothManifolds.BoundaryOrientations.smooth_product_map_right S B T F P
      hF hP Subtype.val hB.1
  constructor
  · exact fun hf => smoothComp Q F P f ι hf hι
  · intro hf
    exact hF.2.2.1 Q (Prod.fst ∘ f) (Prod.snd ∘ f)
      (smoothComp Q P S (ι ∘ f) Prod.fst hf hP.1)
      (smoothIntoBoundary Q T B hB (Prod.snd ∘ f)
        (smoothComp Q P T (ι ∘ f) Prod.snd hf hP.2.1))

/-- A surjective map of normal coordinates taking the source closed half-space
to the target closed half-space preserves strict outwardness. -/
private theorem negative_iff_of_halfSpace {V : Type u} [AddCommGroup V] [Module ℝ V]
    (A C : V →ₗ[ℝ] ℝ) (hA : ∃ w, A w = 1) (hC : ∃ w, C w = 1)
    (hnonneg : ∀ v, 0 ≤ A v → 0 ≤ C v) (v : V) :
    C v < 0 ↔ A v < 0 := by
  obtain ⟨w, hw⟩ := hA
  have hzero (z : V) (hz : A z = 0) : C z = 0 := by
    have h1 := hnonneg z (by rw [hz])
    have h2 := hnonneg (-z) (by simp [hz])
    rw [map_neg] at h2
    linarith
  have hscale (z : V) : C z = A z * C w := by
    have h := hzero (z - A z • w) (by simp [hw])
    simpa [map_sub, map_smul, sub_eq_zero] using h
  have hn : 0 ≤ C w := hnonneg w (by rw [hw]; exact zero_le_one)
  have hp : 0 < C w := by
    by_contra! hh
    have he : C w = 0 := le_antisymm hh hn
    obtain ⟨z, hz⟩ := hC
    have hz0 := hscale z
    rw [he, mul_zero, hz] at hz0
    exact one_ne_zero hz0
  rw [hscale]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (mul_nonneg h' hn)) h
  · exact fun h => mul_neg_of_neg_of_pos h hp

private theorem compatibleWithSelf {d : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {P : SmoothManifold d a M} {p : M} {c : ModelChart d a M}
    (hc : c ∈ P.smoothStructure.val) (hp : p ∈ c.source) :
    Specs.Geo06.TangentDerivations.CompatibleChartAt P p c := by
  have h : Specs.Geo06.TangentDerivations.ChartChangeExtension p c c id :=
    ⟨⟨univ, isOpen_univ, mem_univ _, contDiff_id.contDiffOn⟩, EventuallyEq.rfl⟩
  exact ⟨hp, c, hc, hp, ⟨id, h⟩, ⟨id, h⟩⟩

private theorem outwardProjection
    {d n : ℕ} {k b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold d k X) (T : SmoothManifold (n + 1) b Y)
    (f : X → Y) (hf : IsSmoothMap P T f)
    (p : intrinsicBoundary P) (hq : f p.val ∈ intrinsicBoundary T)
    (D : TangentSpace P p.val →ₗ[ℝ] TangentSpace T (f p.val))
    (hD : IsDifferential P T f p.val D) (hSurj : Function.Surjective D)
    (v : TangentSpace P p.val) :
    OutwardVelocity P p.val v ↔ IsOutward T ⟨f p.val, hq⟩ (D v) := by
  cases d with
  | zero =>
    rcases p with ⟨p, hp⟩
    simp only [Geo06.IntrinsicBoundary.intrinsicBoundary_zero P, mem_empty_iff_false] at hp
  | succ l =>
    cases k with
    | euclidean =>
      rcases p with ⟨p, hp⟩
      simp only [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean P, mem_empty_iff_false] at hp
    | halfSpace =>
      cases b with
      | euclidean =>
        rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean T] at hq
        exact False.elim hq
      | halfSpace =>
        let q : intrinsicBoundary T := ⟨f p.val, hq⟩
        obtain ⟨c, hc, hpc⟩ := P.smoothStructure.property.1.1 p.val
        obtain ⟨e, he, hqe⟩ := T.smoothStructure.property.1.1 q.val
        obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists P
        obtain ⟨H⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists T
        let E := K.equiv c hc p.val hpc
        let J := H.equiv e he q.val hqe
        have hE := K.isCoordinates c hc p.val hpc
        have hJ := H.isCoordinates e he q.val hqe
        have hcone (z : TangentSpace P p.val) :
            (∃ w, CurveRepresentsDerivation P p.val .forward w z) ↔
              0 ≤ E z (Fin.last l) :=
          Geo06.BoundaryVelocityCones.boundary_curve_cones P p c
            (compatibleWithSelf hc hpc) E hE .forward z
        have hcone' (z : TangentSpace T q.val) :
            (∃ w, CurveRepresentsDerivation T q.val .forward w z) ↔
              0 ≤ J z (Fin.last n) :=
          Geo06.BoundaryVelocityCones.boundary_curve_cones T q e
            (compatibleWithSelf he hqe) J hJ .forward z
        have hnonneg (z : TangentSpace P p.val) (hz : 0 ≤ E z (Fin.last l)) :
            0 ≤ J (D z) (Fin.last n) := by
          obtain ⟨w, hw⟩ := (hcone z).mpr hz
          exact (hcone' (D z)).mp
            ⟨f ∘ w, SmoothManifolds.differential_curve P T f hf p.val D hD .forward w z hw⟩
        let A := (LinearMap.proj (R := ℝ) (Fin.last l)).comp E.toLinearMap
        let C := (LinearMap.proj (R := ℝ) (Fin.last n)).comp (J.toLinearMap.comp D)
        have hA : ∃ w, A w = 1 := ⟨E.symm (fun _ => 1), by simp [A]⟩
        have hC : ∃ w, C w = 1 := by
          obtain ⟨w, hw⟩ := hSurj (J.symm (fun _ => 1))
          exact ⟨w, by simp [C, hw]⟩
        have hneg := negative_iff_of_halfSpace A C hA hC hnonneg v
        have ho := SmoothManifolds.BoundaryOrientations.outward_iff_coordinate
          T q e he hqe J hJ (D v)
        unfold OutwardVelocity
        rw [hcone, not_le]
        exact hneg.symm.trans ho.symm

theorem product_left_boundary : product_left_boundaryType.{u} := by
  intro m n a b M N _ _ S T B hB hT o q s hs
  obtain ⟨k, P, hP, oP, hoP⟩ := orientedProduct S T o q (Or.inr hT)
  obtain ⟨j, F, hF, oF, hoF⟩ := orientedProduct B T s q (Or.inr hT)
  have hb := leftBoundary S T P hP hT
  refine ⟨k, P, j, F, hP, hF, hb, leftBoundaryIdentification S T B P F hB hP hF hb,
    oP, oF, hoP, hoF, ?_⟩
  have hout := SmoothManifolds.BoundaryOrientations.product_left_face_orientation S T B P F
    hB hP hF o q s oP oF hs hoP hoF
  intro p L hL v hv η
  obtain ⟨E, hE⟩ := hP.2.2.2 (p.1.val, p.2)
  have hp : (p.1.val, p.2) ∈ intrinsicBoundary P := by
    rw [hb]
    exact ⟨p.1.property, mem_univ _⟩
  have hsurj : Function.Surjective ((LinearMap.fst ℝ _ _).comp E.toLinearMap) := by
    intro w
    exact ⟨E.symm (w, 0), by simp⟩
  have he := outwardProjection P S Prod.fst hP.1 ⟨(p.1.val, p.2), hp⟩
    p.1.property _ hE.1 hsurj v
  exact hout p L hL v ⟨E, hE, he.mp hv⟩ η

theorem product_right_boundary : product_right_boundaryType.{u} := by
  intro m n a b M N _ _ S T B hB hS o q s hs
  obtain ⟨k, P, hP, oP, hoP⟩ := orientedProduct S T o q (Or.inl hS)
  obtain ⟨j, F, hF, oF, hoF⟩ := orientedProduct S B o s (Or.inl hS)
  let tF : Orientation F := if Even m then oF else SmoothManifolds.OrientationResults.opposite oF
  have htF (p) : tF.val p = if Even m then oF.val p else -oF.val p := by
    by_cases hm : Even m <;> simp [tF, hm]
  have hb := rightBoundary S T P hP hS
  refine ⟨k, P, j, F, hP, hF, hb, rightBoundaryIdentification S T B P F hB hP hF hb,
    oP, oF, tF, hoP, hoF, htF, ?_⟩
  rw [show tF.val = (fun p => if Even m then oF.val p else -oF.val p) from funext htF]
  have hout := SmoothManifolds.BoundaryOrientations.product_right_face_orientation S T B P F
    hB hP hF o q s oP oF hs hoP hoF
  intro p L hL v hv η
  obtain ⟨E, hE⟩ := hP.2.2.2 (p.1, p.2.val)
  have hp : (p.1, p.2.val) ∈ intrinsicBoundary P := by
    rw [hb]
    exact ⟨mem_univ _, p.2.property⟩
  have hsurj : Function.Surjective ((LinearMap.snd ℝ _ _).comp E.toLinearMap) := by
    intro w
    exact ⟨E.symm (0, w), by simp⟩
  have he := outwardProjection P T Prod.snd hP.2.1 ⟨(p.1, p.2.val), hp⟩
    p.2.property _ hE.2 hsurj v
  exact hout p L hL v ⟨E, hE, he.mp hv⟩ η

theorem product_left_open_face : product_left_open_faceType.{u} := by
  intro m n a b M N _ _ S T B hB o q s hs
  obtain ⟨R, hR, hboundary, _, r, hr, _⟩ :=
    SmoothManifolds.BoundaryOrientations.interior_orientation T q
  exact ⟨R, hR, hboundary, r, hr, product_left_boundary S R B hB hboundary o r s hs⟩

theorem product_right_open_face : product_right_open_faceType.{u} := by
  intro m n a b M N _ _ S T B hB o q s hs
  obtain ⟨R, hR, hboundary, _, r, hr, _⟩ :=
    SmoothManifolds.BoundaryOrientations.interior_orientation S o
  exact ⟨R, hR, hboundary, r, hr, product_right_boundary R T B hB hboundary r q s hs⟩

open SmoothManifolds.CornerOrientationData in
theorem ordinary_corner_face : ordinary_corner_faceType.{u} := by
  intro n M _ S B hB o q ho c hc b hb hf p hpc hpb E J hE hJ
  dsimp only
  let A := E.trans (lastToFirst n)
  let r := Module.Ray.map (determinantMap (n + 1) A) (o.val p.val)
  let s := Module.Ray.map (determinantMap n J) (q.val p)
  have rule (w : Euclidean (n + 1)) (hw : w 0 < 0) (η : ⋀[ℝ]^n (Euclidean n)) :
      IsPositive s η ↔ IsPositive r (normalWedge (faceInsertion 0) w η) := by
    obtain ⟨L, hL, _⟩ := SmoothManifolds.differential_exists B S Subtype.val hB.1 p
    let v := A.symm w
    have hwv : A v = w := A.apply_symm_apply w
    have hv : IsOutward S p v := by
      apply (SmoothManifolds.BoundaryOrientations.outward_iff_coordinate S p c hc hpc E hE v).mpr
      change A v 0 < 0
      rw [hwv]
      exact hw
    have hcoord (z : TangentSpace B p) : E (L z) = Fin.snoc (J z) 0 := by
      rw [SmoothManifolds.chartCoordinates_eq B p b hb hpb J hJ]
      exact SmoothManifolds.boundary_inclusion_coordinates S B p c hc hpc b hb hf L hL E hE z
    have hface : (A.toLinearMap.comp L).comp J.symm.toLinearMap =
        SmoothManifolds.CornerOrientationData.faceInsertion (0 : Fin (n + 1)) := by
      apply LinearMap.ext
      intro x
      change lastToFirst n (E (L (J.symm x))) = (0 : Fin (n + 1)).insertNth 0 x
      rw [hcoord, J.apply_symm_apply]
      simp [lastToFirst, Fin.insertNth_zero']
    have hwedge :
        determinantMap (n + 1) A (normalWedge L v (determinantMap n J.symm η)) =
          normalWedge (SmoothManifolds.CornerOrientationData.faceInsertion 0) w η := by
      rw [SmoothManifolds.BoundaryOrientations.normalWedge_map, hwv,
        SmoothManifolds.BoundaryOrientations.normalWedge_source_equiv, hface]
    have hs := SmoothManifolds.BoundaryOrientations.positive_map_iff (determinantMap n J)
      (q.val p) (determinantMap n J.symm η)
    rw [SmoothManifolds.OrientationProducts.determinantMap_apply_symm_apply] at hs
    have hr := SmoothManifolds.BoundaryOrientations.positive_map_iff (determinantMap (n + 1) A)
      (o.val p.val) (normalWedge L v (determinantMap n J.symm η))
    rw [hwedge] at hr
    exact hs.trans ((ho p L hL v hv _).trans hr.symm)

  refine ⟨rule, ?_⟩
  intro ε hε hr
  obtain ⟨t, ⟨hpos, hlocal⟩, _⟩ :=
    SmoothManifolds.CornerFaceOrientations.local_face_ray (0 : Fin (n + 1)) ε hε r hr
  let w : Euclidean (n + 1) := fun _ => -1
  have hw : w 0 < 0 := neg_lt_zero.mpr zero_lt_one
  have he := SmoothManifolds.BoundaryOrientations.ray_ext_positive s t
    (fun η => (rule w hw η).trans (hlocal w hw η).symm)
  change IsPositive s _
  rwa [he]

end Geo06.OutwardFirstOrientation
