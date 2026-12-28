import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameMatrixModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BClassical
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.IsometryMatrices
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.FrameMatrixModels
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames
open GeoEleven.GenomeAtlas Specs.GeoEleven.MatrixModels Specs.GeoEleven.IsometryMatrices
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL Topology
open private SmoothManifolds.QuotientBundles.transportManifold from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

private theorem baseTest {t : ℕ} {Z V : Type} [TopologicalSpace Z]
    [ChartedSpace (Euclidean t) Z] [IsManifold 𝓘(ℝ, Euclidean t) ∞ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Manifold t .euclidean Z}
    (h : Matches (ContinuousLinearEquiv.refl ℝ (Euclidean t)) T) (f : Z → V) :
    SmoothOnBase T f Set.univ ↔ ContMDiff 𝓘(ℝ, Euclidean t) 𝓘(ℝ,V) ∞ f := by
  constructor
  · intro hf p
    let c := chartAt (Euclidean t) p
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euclidean t) ∞ Z :=
      IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ c.source := mem_chart_source _ _
    rw [SmoothOnBase, h] at hf
    obtain ⟨W,hw,hp',g,hg,he⟩ := (hf p trivial).2 _ ⟨c,hc,rfl⟩ hp
    have hg' : ContDiffAt ℝ ∞ g (c p) := (hg _ hp').contDiffAt (hw.mem_nhds hp')
    exact (hg'.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc hp)).congr_of_eventuallyEq he.symm
  · intro hf p _
    refine ⟨(hf p).continuousAt, ?_⟩
    rw [h]
    rintro _ ⟨c,hc,rfl⟩ hp
    refine ⟨c.target,c.open_target,c.map_source hp,f ∘ c.symm,?_,?_⟩
    · intro z hz
      exact (contMDiffAt_iff_contDiffAt.mp ((hf _).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc hz))).contDiffWithinAt
    · filter_upwards [c.open_source.mem_nhds hp] with x hx
      exact congrArg f (c.left_inv hx)


private theorem transportLie {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G]
    (e : G ≃ₜ H) (hm : ∀ x y, e (x*y) = e x * e y) :
    ∃ c : ChartedSpace E H, letI := c
      IsManifold 𝓘(ℝ,E) ∞ H ∧ LieGroup 𝓘(ℝ,E) ∞ H ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm := by
  obtain ⟨a⟩ := coordinates E
  obtain ⟨S, hs⟩ := toGenome (M := G) a
  obtain ⟨c, hc, ht⟩ := fromGenome a (SmoothManifolds.QuotientBundles.transportManifold S e)
  let := c
  let := hc
  have hh := SmoothManifolds.transportAtlas_maps (⊤ : ℕ∞) S.smoothStructure.val e
    S.smoothStructure.property.1
  have h := (smoothMaps hs ht e).1.mpr hh.1
  have k := (smoothMaps ht hs e.symm).1.mpr hh.2
  let m : G ≃* H := { e.toEquiv with map_mul' := hm }
  refine ⟨c,hc,{ contMDiff_mul := ?_, contMDiff_inv := ?_ },h,k⟩
  · have eq : (fun p : H × H => p.1 * p.2) =
        e ∘ (fun p : H × H => e.symm p.1 * e.symm p.2) := by
      funext p
      simp [hm]
    rw [eq]
    exact h.comp ((k.comp contMDiff_fst).mul (k.comp contMDiff_snd))
  · have eq : (fun x : H => x⁻¹) = e ∘ (fun x : H => (e.symm x)⁻¹) := by
      funext x
      change x⁻¹ = m ((e.symm x)⁻¹)
      rw [map_inv, show m (e.symm x) = x from e.apply_symm_apply x]
    rw [eq]
    exact h.comp k.inv

private theorem columns {K Z F : Type} [RCLike K] [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Z]
    [IsManifold 𝓘(ℝ,F) ∞ Z] {n : ℕ} (A : Z → Mat[n,K]) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,Mat[n,K]) ∞ A ↔
    ∀ v, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,Std K n) ∞ (fun z => (A z).mulVec v) := by
  constructor
  · intro h v
    let l : Mat[n,K] →ₗ[ℝ] Std K n :=
      { toFun := fun M => M.mulVec v
        map_add' := fun M N => Matrix.add_mulVec M N v
        map_smul' := fun r M => Matrix.smul_mulVec r M v }
    exact l.toContinuousLinearMap.contMDiff.comp h
  · intro h
    let l : (Fin n → Std K n) →ₗ[ℝ] Mat[n,K] :=
      { toFun := fun B => Matrix.of fun i j => B j i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hc : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,Fin n → Std K n) ∞
        (fun z j => (A z).mulVec (Pi.single j 1)) :=
      contMDiff_pi_module_iff.mpr fun j => h _
    have he : A = l.toContinuousLinearMap ∘ (fun z j => (A z).mulVec (Pi.single j 1)) := by
      funext z
      ext i j
      change A z i j = ((A z).mulVec (Pi.single j 1)) i
      simp
    rw [he]
    exact l.toContinuousLinearMap.contMDiff.comp hc

private theorem ofMatrix {K E G H : Type} [RCLike K] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G]
    (e : G ≃ₜ H) (hm : ∀ x y, e (x*y) = e x * e y)
    (ρ : H →* GeneralLinear K n) (i : G → Mat[n,K])
    (ha : ∀ x v, ρ (e x) v = (i x).mulVec v)
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Mat[n,K]) ∞ i)
    (lift : ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] [T2Space Z]
      [SecondCountableTopology Z] [ChartedSpace (Euclidean t) Z]
      [IsManifold 𝓘(ℝ,Euclidean t) ∞ Z] (g : Z → G),
      ContMDiff 𝓘(ℝ,Euclidean t) 𝓘(ℝ,Mat[n,K]) ∞ (i ∘ g) →
      ContMDiff 𝓘(ℝ,Euclidean t) 𝓘(ℝ,E) ∞ g) : admits ρ := by
  obtain ⟨c,hc,hl,h,k⟩ := transportLie (E := E) e hm
  let := c
  let := hc
  let := hl
  let := e.symm.isEmbedding.t2Space
  let := e.symm.secondCountableTopology
  obtain ⟨a⟩ := coordinates E
  obtain ⟨L,l,hL,_⟩ := GeoEleven.GenomeGroup.toGenome (G := H) a
  refine ⟨_,L,⟨l⟩,?_⟩
  intro t Z _ T f
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  obtain ⟨d,hd,ht⟩ := fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean t)) T
  let := d
  let := hd
  have eq (v : Std K n) : (fun z => ρ (f z) v) =
      fun z => ((i ∘ (e.symm ∘ f)) z).mulVec v := by
    funext z
    simp only [Function.comp_apply, ← ha, e.apply_symm_apply]
  simp only [IsSmooth, ← (smoothMaps ht hL f).1, eq, baseTest ht]
  rw [← columns]
  refine ⟨fun hf => hi.comp (k.comp hf), fun hf => ?_⟩
  have hf' := h.comp (lift (t := t) (e.symm ∘ f) hf)
  simpa [Function.comp_def] using hf'

theorem result : statement := by
  intro K _ n
  obtain ⟨m,hm,ha,hs⟩ := BClassical.frames n K
  let e := IsHomeomorph.homeomorph m hm
  let : T2Space Mat[n,K]ˣ := (Units.isOpenEmbedding_val (R := Mat[n,K])).isEmbedding.t2Space
  let : SecondCountableTopology Mat[n,K]ˣ :=
    (Units.isOpenEmbedding_val (R := Mat[n,K])).isEmbedding.secondCountableTopology
  constructor
  · refine ofMatrix (E := Mat[n,K]) (G := Mat[n,K]ˣ) e (map_mul m) _ Units.val ha
      Units.contMDiff_val ?_
    intro t Z _ _ _ _ _ g hg
    exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hg
  · let : StarModule ℝ Mat[n,K] := realStarModule K _
    let U := unitarySubgroup Mat[n,K]ˣ
    let b : U ≃ₜ isometryGroup K n :=
      e.subtype (p := fun x => x ∈ U) (q := fun y => y ∈ isometryGroup K n) hs
    obtain ⟨c,hslice,hman,hemb,hl,_⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n K
    let := c
    let := hman
    let := hl
    let : T2Space U := hemb.2.t2Space
    let : SecondCountableTopology U := hemb.2.secondCountableTopology
    refine ofMatrix (E := IsometryModel Mat[n,K]) (G := U) b
      (fun x y => Subtype.ext (map_mul m x.val y.val)) _
      (fun x => x.val.val) (fun x => ha x.val) hemb.1.1 ?_
    intro t Z _ _ _ _ _ g hg z
    apply GeoEleven.embeddedSliceFactor hslice g z
    have h : ContMDiff 𝓘(ℝ,Euclidean t) 𝓘(ℝ,Mat[n,K]) ∞ (Subtype.val ∘ g) :=
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hg
    exact h z

end JointTopology.Bundles.FrameMatrixModels
