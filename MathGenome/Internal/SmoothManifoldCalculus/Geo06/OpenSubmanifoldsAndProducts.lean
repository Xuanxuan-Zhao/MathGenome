import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

namespace Geo06.OpenSubmanifoldsAndProducts

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BoundaryData SmoothManifolds.MapData SmoothManifolds.ProductData
open Specs.Geo06.OpenSubmanifoldsAndProducts
open Geo06.IntrinsicBoundary (intrinsicBoundary_iff_chart)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas IsMaximalMixedContDiffAtlas ModelTransitionContDiff
  chartToHalfSpace mixedMaximalExtension)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue mixedOpenSubsetAtlasValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Set Filter
open scoped Topology

section MixedCharts

universe u v

private theorem converted_mem_face {n : ℕ} {M : Type u} [TopologicalSpace M]
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (he : e.source = univ)
    (hface : ∀ z ∈ e.target, z.val ∉ modelFace n .halfSpace)
    (c : MixedModelChartValue n M) (p : M) :
    (p ∈ (chartToHalfSpace e c).source ∧
      ((chartToHalfSpace e c) p).val ∈ modelFace n .halfSpace) ↔
    (p ∈ c.2.source ∧ (c.2 p).val ∈ modelFace n c.1) := by
  rcases c with ⟨kind, c⟩
  cases kind with
  | halfSpace => rfl
  | euclidean =>
    have hc : (chartToHalfSpace e ⟨.euclidean, c⟩).source = c.source :=
      (Geo06.SmoothAtlases.chartToHalfSpace_euclidean e he c).1
    rw [hc]
    apply and_congr_right
    intro _
    have hp : c p ∈ e.source := by rw [he]; exact mem_univ _
    simp only [modelFace, mem_empty_iff_false, iff_false]
    exact hface (e (c p)) (e.map_source hp)

/-- Every smooth mixed chart cover presents a uniform half-space manifold on
the given topology. The maximal structure recovers the compatible mixed
charts, and its intrinsic boundary is read in the original cover. -/
theorem exists_halfSpace_presentation {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M]
    (A : Set (MixedModelChartValue n M)) (hA : IsMixedContDiffAtlas (⊤ : ℕ∞) A) :
    ∃ e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace),
      e.source = univ ∧ ModelTransitionContDiff (⊤ : ℕ∞) e ∧
      ∃ S : SmoothManifold n .halfSpace M,
        S.topologicalManifold.atlas = chartToHalfSpace e '' A ∧
        S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (chartToHalfSpace e '' A) ∧
        mixedMaximalExtension (⊤ : ℕ∞) A = chartToHalfSpace e ⁻¹' S.smoothStructure.val ∧
        intrinsicBoundary S = mixedIntrinsicBoundaryValue A ∧
        (IsMaximalMixedContDiffAtlas (⊤ : ℕ∞) A →
          S.smoothStructure.val = chartToHalfSpace e '' A) := by
  obtain ⟨e, he, hD, ht⟩ := Geo06.SmoothAtlases.exists_modelChange n
  have hface : ∀ z ∈ e.target, z.val ∉ modelFace n .halfSpace := by
    intro z hz
    cases n with
    | zero => simp [modelFace, halfSpaceFace]
    | succ n =>
      have hpos : 0 < z.val (Fin.last n) := by
        rw [ht.1] at hz
        exact hz
      exact ne_of_gt hpos
  have hB := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he (hD ⊤) A).mp hA
  let S : SmoothManifold n .halfSpace M :=
    ⟨⟨inferInstance, inferInstance, _, hB.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hB⟩⟩
  have hcharts : mixedMaximalExtension (⊤ : ℕ∞) A =
      chartToHalfSpace e ⁻¹' S.smoothStructure.val :=
    Geo06.SmoothAtlases.mixedMaximalExtension_eq_preimage he (hD ⊤) A
  refine ⟨e, he, hD ⊤, S, rfl, rfl, hcharts, ?_, ?_⟩
  swap
  · intro hmax
    have hAeq := hmax.2 _ (Geo06.SmoothAtlases.mixedMaximalExtension_isMaximal hA).1
      (fun c hc d hd => hA.2 c hc d hd)
    have he_on : Function.Surjective (chartToHalfSpace e : MixedModelChartValue n M → _) :=
      fun c => ⟨⟨.halfSpace, c⟩, rfl⟩
    rw [← hAeq, hcharts, image_preimage_eq _ he_on]
  ext p
  obtain ⟨c, hc, hp⟩ := hB.1 p
  obtain ⟨d, hd, rfl⟩ := hc
  have hd' : chartToHalfSpace e d ∈ S.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hB (mem_image_of_mem _ hd)
  have hpd : p ∈ d.2.source := by
    rcases d with ⟨kind, d⟩
    cases kind with
    | halfSpace => exact hp
    | euclidean =>
      rwa [((Geo06.SmoothAtlases.chartToHalfSpace_euclidean e he d).1)] at hp
  rw [intrinsicBoundary_iff_chart S _ hd' p hp,
    Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart (r := ⊤) le_top hA d hd p hpd]
  exact (and_iff_right hp).symm.trans
    ((converted_mem_face he hface d p).trans (and_iff_right hpd))

/-- In these presentations the smooth map test is the test in the original
mixed charts, in both the source and the target. -/
theorem isSmoothMap_iff_mixedChartTest {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue m N)}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    {d : OpenPartialHomeomorph (ModelSpace m .euclidean) (ModelSpace m .halfSpace)}
    {S : SmoothManifold n .halfSpace M} {T : SmoothManifold m .halfSpace N}
    (hA : IsMixedContDiffAtlas (⊤ : ℕ∞) A) (hB : IsMixedContDiffAtlas (⊤ : ℕ∞) B)
    (he : e.source = univ) (hd : d.source = univ)
    (heD : ModelTransitionContDiff (⊤ : ℕ∞) e) (hdD : ModelTransitionContDiff (⊤ : ℕ∞) d)
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (chartToHalfSpace e '' A))
    (hT : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (chartToHalfSpace d '' B))
    (f : M → N) :
    IsSmoothMap S T f ↔ ∀ x, mixedManifoldContDiffAtValue (⊤ : ℕ∞) A B f x := by
  change ManifoldContDiff ⊤ S.smoothStructure.val T.smoothStructure.val f ↔ _
  rw [hS, hT, Geo06.ManifoldMaps.manifoldContDiff_maximalExtension_iff _ _ _
    ((Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he heD A).mp hA)
    ((Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hd hdD B).mp hB) f]
  exact forall_congr' fun x =>
    (Geo06.ManifoldMaps.mixedManifoldContDiffAt_iff_halfSpace _ A B e d he heD hd hdD f x).symm

/-- Transporting the mixed generators to the uniform model commutes with
restricting them to an open subspace. -/
theorem chartToHalfSpace_image_mixedOpenSubsetAtlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (A : Set (MixedModelChartValue n M)) (s : Set M) (hs : IsOpen s) :
    chartToHalfSpace e '' mixedOpenSubsetAtlasValue A s hs =
      openSubsetAtlas (chartToHalfSpace e '' A) s hs := by
  have hrestrict (c : MixedModelChartValue n M) (hne : Nonempty s) :
      chartToHalfSpace e ⟨c.1, c.2.subtypeRestr (s := ⟨s, hs⟩) hne⟩ =
        (chartToHalfSpace e c).subtypeRestr (s := ⟨s, hs⟩) hne := by
    rcases c with ⟨kind, c⟩
    cases kind with
    | halfSpace => rfl
    | euclidean =>
      change (c.subtypeRestr (s := ⟨s, hs⟩) hne).trans e =
        (c.trans e).subtypeRestr (s := ⟨s, hs⟩) hne
      simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_assoc]
  ext c
  constructor
  · rintro ⟨_, ⟨hne, d, hd, rfl⟩, rfl⟩
    exact ⟨hne, chartToHalfSpace e d, mem_image_of_mem _ hd, hrestrict d hne⟩
  · rintro ⟨hne, _, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨⟨d.1, d.2.subtypeRestr (s := ⟨s, hs⟩) hne⟩, ⟨hne, d, hd, rfl⟩, hrestrict d hne⟩

end MixedCharts

theorem exists_openSubset_smoothManifold.{u} :
    exists_openSubset_smoothManifoldType.{u} := by
  intro n a M _ S s hs
  obtain ⟨R, hRatlas, hRmax, hinc⟩ :=
    SmoothManifolds.exists_openSubset_smoothManifold S s hs
  refine ⟨R, hRatlas, hRmax, hinc, ?_⟩
  ext p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩
  have hd : d ∈ R.smoothStructure.val := by
    rw [hRmax]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 s hs)
      ⟨⟨p⟩, c, hc, rfl⟩
  have hp' : p ∈ d.source := by simpa [d] using hp
  exact (intrinsicBoundary_iff_chart R d hd p hp').trans (intrinsicBoundary_iff_chart S c hc p.val hp).symm

theorem exists_boundaryless_euclidean_smoothManifold.{u} :
    exists_boundaryless_euclidean_smoothManifoldType.{u} :=
  @SmoothManifolds.exists_boundaryless_euclidean_smoothManifold

section
universe u v w
variable {n m d : ℕ} {a b k c : ModelKind} {M : Type u} {N : Type v} {X : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]

private theorem smoothMap_comp
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {Q : SmoothManifold d c X}
    {f : M → N} {g : N → X} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T Q g) :
    IsSmoothMap S Q (g ∘ f) :=
  Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hf hg

private theorem productMapProperty
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : ProductCoordinates n a m b k) (P : SmoothManifold (n + m) k (M × N))
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas C S.smoothStructure.val T.smoothStructure.val)) :
    ProductMapProperty.{u,v,w} S T P := by
  have hS := S.smoothStructure.property.1
  have hT := T.smoothStructure.property.1
  have hP' := P.smoothStructure.property.1
  have hA := SmoothManifolds.productAtlas_isContDiffAtlas C (⊤ : ℕ∞) _ _ hS hT
  have product_mem (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
      (f : ModelChart m b N) (hf : f ∈ T.smoothStructure.val) :
      productChart C e f ∈ P.smoothStructure.val := by
    rw [hP]
    exact SmoothManifolds.subset_maximalExtension hA ⟨e, he, f, hf, rfl⟩
  have hfst : IsSmoothMap P S Prod.fst := by
    intro p
    obtain ⟨e, he, hp₁⟩ := hS.1 p.1
    obtain ⟨f, hf, hp₂⟩ := hT.1 p.2
    apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart
      _ _ _ hP' hS Prod.fst p).mpr
    refine ⟨continuous_fst.continuousAt, productChart C e f, product_mem e he f hf, e, he,
      ?_, hp₁, ?_⟩
    · rw [SmoothManifolds.productChart_source]
      exact ⟨hp₁, hp₂⟩
    · refine ⟨univ, isOpen_univ, mem_univ _, fun z => (C.linearEquiv.symm z).1,
        C.linearEquiv.symm.contDiff.fst.contDiffOn, Eventually.of_forall fun q => ?_⟩
      simp [SmoothManifolds.productChart_val]
  have hsnd : IsSmoothMap P T Prod.snd := by
    intro p
    obtain ⟨e, he, hp₁⟩ := hS.1 p.1
    obtain ⟨f, hf, hp₂⟩ := hT.1 p.2
    apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart
      _ _ _ hP' hT Prod.snd p).mpr
    refine ⟨continuous_snd.continuousAt, productChart C e f, product_mem e he f hf, f, hf,
      ?_, hp₂, ?_⟩
    · rw [SmoothManifolds.productChart_source]
      exact ⟨hp₁, hp₂⟩
    · refine ⟨univ, isOpen_univ, mem_univ _, fun z => (C.linearEquiv.symm z).2,
        C.linearEquiv.symm.contDiff.snd.contDiffOn, Eventually.of_forall fun q => ?_⟩
      simp [SmoothManifolds.productChart_val]
  refine ⟨hfst, hsnd, ?_⟩
  intro l j Y _ Q g
  constructor
  · intro hg
    exact ⟨smoothMap_comp hg hfst, smoothMap_comp hg hsnd⟩
  · rintro ⟨h₁, h₂⟩ p
    have hQ := Q.smoothStructure.property.1
    obtain ⟨e, he, hp⟩ := hQ.1 p
    obtain ⟨f₁, hf₁, hp₁⟩ := hS.1 (g p).1
    obtain ⟨f₂, hf₂, hp₂⟩ := hT.1 (g p).2
    obtain ⟨U, hU, hpu, F, hF, heF⟩ := (h₁ p).2 e he f₁ hf₁ hp hp₁
    obtain ⟨V, hV, hpv, G, hG, heG⟩ := (h₂ p).2 e he f₂ hf₂ hp hp₂
    have hg : ContinuousAt g p := (h₁ p).1.prodMk (h₂ p).1
    apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart
      _ _ _ hQ hP' g p).mpr
    refine ⟨hg, e, he, productChart C f₁ f₂, product_mem f₁ hf₁ f₂ hf₂, hp, ?_, ?_⟩
    · rw [SmoothManifolds.productChart_source]
      exact ⟨hp₁, hp₂⟩
    · refine ⟨U ∩ V, hU.inter hV, ⟨hpu, hpv⟩, fun z => C.linearEquiv (F z, G z), ?_, ?_⟩
      · exact C.linearEquiv.contDiff.comp_contDiffOn
          ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right))
      · filter_upwards [heF, heG] with q hq₁ hq₂
        change F (e q).val = (f₁ (g q).1).val at hq₁
        change G (e q).val = (f₂ (g q).2).val at hq₂
        rw [SmoothManifolds.productChart_val, hq₁, hq₂]

private theorem productMapProperty_changeFactors
    {a' b' : ModelKind} {l : ℕ}
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {E : SmoothManifold n a' M} {F : SmoothManifold m b' N}
    {P : SmoothManifold l k (M × N)}
    (hSE : IsSmoothMap S E id) (hES : IsSmoothMap E S id)
    (hTF : IsSmoothMap T F id) (hFT : IsSmoothMap F T id)
    (h : ProductMapProperty.{u,v,w} E F P) :
    ProductMapProperty.{u,v,w} S T P := by
  refine ⟨smoothMap_comp (g := id) h.1 hES, smoothMap_comp (g := id) h.2.1 hFT, ?_⟩
  intro l j Y _ Q g
  constructor
  · intro hg
    obtain ⟨h₁, h₂⟩ := (h.2.2 Q g).mp hg
    exact ⟨smoothMap_comp (g := id) h₁ hES, smoothMap_comp (g := id) h₂ hFT⟩
  · rintro ⟨h₁, h₂⟩
    exact (h.2.2 Q g).mpr ⟨smoothMap_comp (g := id) h₁ hSE, smoothMap_comp (g := id) h₂ hTF⟩

private theorem exists_firstNormalCoordinates (n m : ℕ) (a : ModelKind) :
    ∃ C : ProductCoordinates n a m .euclidean (productKind n a m .euclidean),
      PreservesFirstNormal C := by
  cases a with
  | euclidean =>
    obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates n m
    simpa [productKind] using
      (show ∃ C : ProductCoordinates n .euclidean m .euclidean .euclidean,
        PreservesFirstNormal C from ⟨C, fun h => ModelKind.noConfusion h⟩)
  | halfSpace =>
    cases n with
    | zero =>
      obtain ⟨C⟩ := SmoothManifolds.exists_zeroHalfSpace_productCoordinates.1 m
      simpa [productKind] using
        (show ∃ C : ProductCoordinates 0 .halfSpace m .euclidean .euclidean,
          PreservesFirstNormal C from ⟨C, fun _ hn => (Nat.not_lt_zero _ hn).elim⟩)
    | succ n =>
      obtain ⟨C, hC⟩ := SmoothManifolds.exists_leftHalfSpace_productCoordinates n m
      have hnormal : PreservesFirstNormal C := by
        intro _ _ z
        have i : (⟨n + 1 + m - 1, by omega⟩ : Fin (n + 1 + m)) =
            (Fin.last (n + m)).cast (Nat.add_right_comm n m 1) := by
          apply Fin.ext
          simp
        rw [i, hC]
        congr 1
      simpa [productKind] using
        (show ∃ C : ProductCoordinates (n + 1) .halfSpace m .euclidean .halfSpace,
          PreservesFirstNormal C from ⟨C, hnormal⟩)

private theorem mem_halfSpaceFace_iff {n : ℕ} (hn : 0 < n) (z : Euclidean n) :
    z ∈ halfSpaceFace n ↔ z ⟨n - 1, by omega⟩ = 0 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n => rfl

private theorem product_face {n m : ℕ} {a k : ModelKind}
    (C : ProductCoordinates n a m .euclidean k)
    (hk : k = productKind n a m .euclidean) (hC : PreservesFirstNormal C)
    (z : Euclidean n × Euclidean m) :
    C.linearEquiv z ∈ modelFace (n + m) k ↔ z.1 ∈ modelFace n a := by
  cases a with
  | euclidean =>
    simp [productKind] at hk
    subst k
    simp [modelFace]
  | halfSpace =>
    cases n with
    | zero =>
      simp [productKind] at hk
      subst k
      simp [modelFace, halfSpaceFace]
    | succ n =>
      simp [productKind] at hk
      subst k
      change C.linearEquiv z ∈ halfSpaceFace (n + 1 + m) ↔ z.1 ∈ halfSpaceFace (n + 1)
      rw [mem_halfSpaceFace_iff (by omega : 0 < n + 1 + m),
        mem_halfSpaceFace_iff (Nat.succ_pos n), hC rfl (Nat.succ_pos n) z]

private theorem product_boundary
    (S : SmoothManifold n a M) (E : SmoothManifold m .euclidean N)
    (C : ProductCoordinates n a m .euclidean (productKind n a m .euclidean))
    (hC : PreservesFirstNormal C)
    (P : SmoothManifold (n + m) (productKind n a m .euclidean) (M × N))
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas C S.smoothStructure.val E.smoothStructure.val)) :
    intrinsicBoundary P = intrinsicBoundary S ×ˢ (univ : Set N) := by
  ext p
  have hS := S.smoothStructure.property.1
  have hE := E.smoothStructure.property.1
  obtain ⟨e, he, hp₁⟩ := hS.1 p.1
  obtain ⟨f, hf, hp₂⟩ := hE.1 p.2
  have hmem : productChart C e f ∈ P.smoothStructure.val := by
    rw [hP]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.productAtlas_isContDiffAtlas C _ _ _ hS hE) ⟨e, he, f, hf, rfl⟩
  have hp : p ∈ (productChart C e f).source := by
    rw [SmoothManifolds.productChart_source]
    exact ⟨hp₁, hp₂⟩
  rw [intrinsicBoundary_iff_chart P _ hmem p hp, SmoothManifolds.productChart_val, product_face C rfl hC]
  simpa only [mem_prod, mem_univ, and_true] using (intrinsicBoundary_iff_chart S e he p.1 hp₁).symm

end

theorem exists_product_rightBoundaryless.{u,v,w} :
    exists_product_rightBoundarylessType.{u,v,w} := by
  intro n m a b M N _ _ S T hT
  obtain ⟨E, hTE, hET⟩ := SmoothManifolds.exists_boundaryless_euclidean_smoothManifold T hT
  obtain ⟨C, hC⟩ := exists_firstNormalCoordinates n m a
  obtain ⟨P, hPatlas, hPmax⟩ := SmoothManifolds.exists_product_smoothManifold S E C
  have hSS : IsSmoothMap S S id :=
    Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1
  exact ⟨E, hTE, hET, C, P, hPatlas, hPmax, hC,
    product_boundary S E C hC P hPmax,
    productMapProperty_changeFactors hSS hSS hTE hET (productMapProperty S E C P hPmax)⟩

theorem exists_product_boundaryless.{u,v,w} :
    exists_product_boundarylessType.{u,v,w} := by
  intro n m a b M N _ _ S T hS hT
  obtain ⟨E, F, hSE, hES, hTF, hFT, C, P, hPatlas, hPmax, hPboundary⟩ :=
    SmoothManifolds.exists_product_boundaryless S T hS hT
  exact ⟨E, F, hSE, hES, hTF, hFT, C, P, hPatlas, hPmax, hPboundary,
    productMapProperty_changeFactors hSE hES hTF hFT (productMapProperty E F C P hPmax)⟩

end Geo06.OpenSubmanifoldsAndProducts
