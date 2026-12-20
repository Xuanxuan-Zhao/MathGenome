import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CWEquiv
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Carriers
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Subdivision
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Spin.CWEquiv

open Set Filter Topology Convexity P202.Cellular P202.Topology
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ConvexNormalData
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.PartitionData
open Nerve (OpenCover nerve)
open Subdivision (closedStar IsFirst)
open Carriers (Carrier Carried)
open scoped Topology

open private Nerve.coordinates Nerve.coordinates_embedding from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Nerve
open private Subdivision.image_support from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Subdivision

universe u v

variable {M : Type u} [TopologicalSpace M] {ι : Type v}

private theorem point_mem_of_weight_ne_zero {U : ι → Set M} {ρ : ι → M → ℝ}
    (hsub : IsSubordinate U ρ) {x : M} {i : ι} (hi : ρ i x ≠ 0) : x ∈ U i :=
  hsub i (subset_closure hi)

/-- The smooth partition defines a continuous map into the weak realization. -/
private theorem partitionMap {n : ℕ} [T2Space M] [SecondCountableTopology M]
    (S : SmoothManifold n .euclidean M) (U : OpenCover M ι) (ρ : ι → M → ℝ)
    (hρ : IsSmoothPartition S.smoothStructure.val ρ) (hsub : IsSubordinate U.sets ρ) :
    ∃ f : C(M, (nerve U.sets).Realization), ∀ x i, (f x).1.weights i = ρ i x := by
  classical
  let K := nerve U.sets
  have hfinite (x : M) : (Function.support (fun i => ρ i x)).Finite :=
    (hρ.2.2.1.point_finite x).subset fun i hi =>
      show x ∈ sectionSupport (ρ i) from subset_closure hi
  let w (x : M) : ι →₀ ℝ := Finsupp.ofSupportFinite _ (hfinite x)
  have hw (x : M) (i : ι) : w x i = ρ i x := rfl
  have htotal (x : M) : (w x).sum (fun _ a => a) = 1 := by
    rw [← hρ.2.2.2 x, finsum_eq_sum_of_support_subset _ (s := (w x).support)]
    · rfl
    · intro i hi
      exact Finsupp.mem_support_iff.mpr (by rw [hw]; exact hi)
  let p (x : M) : StdSimplex ℝ ι :=
    ⟨w x, fun i => hρ.2.1 i x, htotal x⟩
  let f (x : M) : K.Realization :=
    ⟨p x, (p x).support_weights_nonempty, x, fun i hi =>
      point_mem_of_weight_ne_zero hsub (Finsupp.mem_support_iff.mp hi)⟩
  have hK := Nerve.coordinates_embedding K (Nerve.locallyFiniteNerve U)
  refine ⟨⟨f, hK.isInducing.continuous_iff.mpr (continuous_pi fun i => ?_)⟩, hw⟩
  change Continuous (ρ i)
  exact continuous_iff_continuousAt.mpr fun x =>
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ x).mp (hρ.1 i x)).1

/-- A contraction of an intersection follows by fixing the first endpoint
of its common minimizing segment. -/
private theorem intersectionContractible {n : ℕ}
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {D : Connection (tangentBundle S)} {V : Set M} {σ : M → M → ℝ → M}
    (hσ : Specs.Geo0702.Core.GoodCover.IsIntersectionConnector S g D V σ)
    (hV : V.Nonempty) : ContractibleSpace V := by
  obtain ⟨q, hq⟩ := hV
  let H (a : unitInterval × V) : V :=
    ⟨σ q a.2 a.1, ((hσ.1 q hq a.2 a.2.2).2.2.2.2 a.1 a.1.2).1⟩
  have hc : Continuous H := by
    apply Continuous.subtype_mk
    exact (hσ.2 q hq).2.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun a => ⟨a.1.2, a.2.2⟩)
  apply (contractible_iff_id_nullhomotopic V).mpr
  refine ⟨⟨q, hq⟩, ⟨(show (ContinuousMap.const V ⟨q, hq⟩).Homotopy
    (ContinuousMap.id V) from ⟨⟨H, hc⟩, ?_, ?_⟩).symm⟩⟩
  · intro x
    exact Subtype.ext (hσ.1 q hq x x.2).1
  · intro x
    exact Subtype.ext (hσ.1 q hq x x.2).2.1

/-- Glue the segment homotopies from common convex neighborhoods of the
two endpoints. Uniqueness identifies their formulas on overlaps. -/
private theorem segmentHomotopy {n : ℕ}
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {D : Connection (tangentBundle S)} {U : ι → Set M}
    {σ : ι → M → M → ℝ → M} (hopen : ∀ i, IsOpen (U i))
    (hσ : ∀ i, Specs.Geo0702.Core.GoodCover.IsIntersectionConnector S g D (U i) (σ i))
    (hagree : ∀ i j, ∀ q ∈ U i ∩ U j, ∀ z ∈ U i ∩ U j,
      EqOn (σ i q z) (σ j q z) (Icc 0 1))
    (a b : C(M, M)) (hcover : ∀ x, ∃ i, a x ∈ U i ∧ b x ∈ U i) :
    a.Homotopic b := by
  classical
  choose index hindex using hcover
  let H (w : unitInterval × M) := σ (index w.2) (a w.2) (b w.2) w.1
  let V (i : ι) : Set (unitInterval × M) := (a ∘ Prod.snd) ⁻¹' U i ∩ (b ∘ Prod.snd) ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) :=
    ((hopen i).preimage (a.continuous.comp continuous_snd)).inter
      ((hopen i).preimage (b.continuous.comp continuous_snd))
  have hlocal (i : ι) : ContinuousOn H (V i) := by
    have heq : EqOn H (fun w : unitInterval × M => σ i (a w.2) (b w.2) w.1) (V i) := by
      intro w hw
      exact hagree _ i _ ⟨(hindex w.2).1, hw.1⟩ _ ⟨(hindex w.2).2, hw.2⟩ w.1.2
    apply ContinuousOn.congr _ heq
    intro w hw
    have hjoint := ((hσ i).1 (a w.2) hw.1 (b w.2) hw.2).2.2.2.2 w.1 w.1.2
    have hins : Continuous (fun z : unitInterval × M => ((z.1 : ℝ), a z.2, b z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((a.continuous.comp continuous_snd).prodMk (b.continuous.comp continuous_snd))
    exact (hjoint.2.1.comp (f := fun z : unitInterval × M => ((z.1 : ℝ), a z.2, b z.2))
      hins.continuousAt).continuousWithinAt
  have hc : Continuous H := continuous_of_cover_nhds
    (fun w => ⟨index w.2, (hV _).mem_nhds (hindex w.2)⟩) hlocal
  exact ⟨⟨⟨H, hc⟩,
    fun x => ((hσ _).1 (a x) (hindex x).1 (b x) (hindex x).2).1,
    fun x => ((hσ _).1 (a x) (hindex x).1 (b x) (hindex x).2).2.1⟩⟩

private theorem modelHomotopies {n : ℕ} [T2Space M] [SecondCountableTopology M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {D : Connection (tangentBundle S)} (U : OpenCover M ι)
    (σ : ι → M → M → ℝ → M)
    (hconnect : ∀ (s : Finset ι) (i : ι), i ∈ s →
      Specs.Geo0702.Core.GoodCover.IsIntersectionConnector S g D
        (⋂ j ∈ s, U.sets j) (σ i))
    (hagree : ∀ i j, ∀ q ∈ U.sets i ∩ U.sets j, ∀ z ∈ U.sets i ∩ U.sets j,
      EqOn (σ i q z) (σ j q z) (Icc 0 1))
    (f : C(M, (nerve U.sets).Realization))
    (hf : ∀ x i, (f x).1.weights i ≠ 0 → x ∈ U.sets i) :
    ∃ k : C((nerve U.sets).Realization, M),
      (k.comp f).Homotopic (ContinuousMap.id M) ∧
      (f.comp k).Homotopic (ContinuousMap.id (nerve U.sets).Realization) := by
  classical
  let K := nerve U.sets
  let L := K.barycentricSubdivision
  obtain ⟨e, he⟩ := Subdivision.subdivisionHomeomorphism U
  choose first hfirst using fun s : L.Simplex => (Subdivision.chainEndpoints U s).1
  have hfirst_rev {s t : L.Simplex} (hst : s.1 ⊆ t.1) : (first t).1 ⊆ (first s).1 :=
    (hfirst t).2 _ (hst (hfirst s).1)
  let C : Carrier L M :=
    { sets := fun s => ⋂ j ∈ (first s).1, U.sets j
      contractible := fun s => by
        obtain ⟨i, hi⟩ := K.nonempty _ (first s).2
        obtain ⟨x, hx⟩ := (first s).2.2
        exact intersectionContractible (hconnect _ _ hi) ⟨x, mem_iInter₂.mpr hx⟩
      mono := fun hst _ hx => mem_iInter₂.mpr
        (fun j hj => mem_iInter₂.mp hx j (hfirst_rev hst hj)) }
  have vertexChoice (s : L.Simplex) : C.sets s := by
    let hx := (first s).2.2
    exact ⟨Classical.choose hx, mem_iInter₂.mpr (Classical.choose_spec hx)⟩
  obtain ⟨k₀, hk₀, _⟩ := Carriers.carriedMap U C (fun s _ => vertexChoice s)
  let forward : C(L.Realization, K.Realization) := ⟨e, e.continuous⟩
  let back : C(K.Realization, L.Realization) := ⟨e.symm, e.symm.continuous⟩
  let k := k₀.comp back
  have hk : ∀ x, ∃ i, k (f x) ∈ U.sets i ∧ x ∈ U.sets i := by
    intro x
    let y := e.symm (f x)
    let s : L.Simplex := ⟨y.1.weights.support, y.2⟩
    have hy : y ∈ range (L.simplexChart s) := (simplicialChart_range L s y).2 Subset.rfl
    obtain ⟨t, ht⟩ := (Subdivision.chainEndpoints U s).2
    have hsupport : (f x).1.weights.support = t.1 := by
      have hey : K.subdivisionMap y = f x := by rw [← he]; exact e.apply_symm_apply (f x)
      rw [← hey]
      exact Subdivision.image_support y ht.1 ht.2
    obtain ⟨i, hi⟩ := K.nonempty _ (first s).2
    have hit : i ∈ t.1 := ht.2 _ (hfirst s).1 hi
    refine ⟨i, mem_iInter₂.mp (hk₀ s hy) i hi, hf x i (Finsupp.mem_support_iff.mp ?_)⟩
    rwa [hsupport]
  have hleft : (k.comp f).Homotopic (ContinuousMap.id M) :=
    segmentHomotopy U.isOpen (fun i => by simpa using hconnect {i} i (Finset.mem_singleton_self i))
      hagree _ _ hk
  let B : Carrier L K.Realization :=
    { sets := fun s => closedStar K (first s)
      contractible := fun s => by
        obtain ⟨_, b, H, _, h0, h1, _⟩ := Subdivision.closedStarContraction U (first s)
        exact (contractible_iff_id_nullhomotopic _).mpr ⟨b, ⟨⟨H, h0, h1⟩⟩⟩
      mono := fun {s t} hst => Subdivision.faceStarInclusion U t s
        (first t) (first s) (hfirst t) (hfirst s) hst }
  have hecarried : Carried B forward := by
    intro s y hy
    change e y ∈ closedStar K (first s)
    rw [show e y = K.subdivisionMap y from congrFun he y]
    exact Subdivision.closedChainCarrier U s s (first s) (hfirst s) Subset.rfl
      ⟨y, hy, rfl⟩
  have hfk : Carried B (f.comp k₀) := by
    intro s y hy
    let z := k₀ y
    have hz : z ∈ C.sets s := hk₀ s hy
    let A := (first s).1 ∪ (f z).1.weights.support
    have hA : A ∈ K.simplices := by
      refine ⟨(K.nonempty _ (first s).2).mono Finset.subset_union_left, z, ?_⟩
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact mem_iInter₂.mp hz i h
      · exact hf z i (Finsupp.mem_support_iff.mp h)
    apply mem_iUnion.mpr
    refine ⟨⟨A, hA⟩, mem_iUnion.mpr ⟨Finset.subset_union_left, ?_⟩⟩
    exact (simplicialChart_range K ⟨A, hA⟩ (f z)).2 Finset.subset_union_right
  obtain ⟨H, _⟩ := Carriers.carriedHomotopy U B (f.comp k₀) forward hfk hecarried
  have H' := H.compContinuousMap back
  refine ⟨k, hleft, ⟨H'.cast ?_ ?_⟩⟩
  · ext x
    rfl
  · ext x
    exact e.apply_symm_apply x

/-- Every boundaryless smooth Riemannian manifold is homotopy equivalent
to the locally finite nerve of its relatively compact convex good cover. -/
theorem existsNerveModel : Expected.existsNerveModel.{u} := by
  intro n M _ S g
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  obtain ⟨D, ι, p, U, σ, ρ, hD, hcount, hcov, hfinite, hconv, hcompact, _, _,
      hagree, hconnect, hρ, hsub⟩ :=
    Geo0702.exists_goodCover S g (fun _ : Unit => (univ : Set M))
      (fun _ => isOpen_univ) (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(), mem_univ x⟩)
  let V : OpenCover M ι :=
    ⟨U, fun i => (hconv i).1, fun i => ⟨p i, (hconv i).2.1⟩, hcompact, hfinite, hcov⟩
  obtain ⟨f, hf⟩ := partitionMap S V ρ hρ hsub
  obtain ⟨k, hleft, hright⟩ := modelHomotopies V σ hconnect hagree f
    (fun x i hi => point_mem_of_weight_ne_zero hsub (by simpa only [hf] using hi))
  obtain ⟨cw, _, _⟩ := Nerve.nerveCW V
  obtain ⟨hopen, hlf, hcover, hinter⟩ := Nerve.vertexStarCover V
  exact ⟨ι, V, D, p, ρ, hD, hconv, hρ, hsub, hcount, Nerve.locallyFiniteNerve V,
    ⟨cw⟩, hopen, hlf, hcover, hinter, f, k, hf, hleft, hright⟩

end Geo0702.Spin.CWEquiv
