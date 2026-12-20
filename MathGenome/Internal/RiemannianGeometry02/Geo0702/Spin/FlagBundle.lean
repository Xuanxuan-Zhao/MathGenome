import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.FlagBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFormula
import Mathlib.Topology.Metrizable.Urysohn
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.RealProjectiveSpace
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0702.Spin.FlagBundle

open Bundle CategoryTheory Set Topology TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open P202Specs.CupProduct P202Specs.CohomologyPairs P202Specs.SmallChainHomology
open Specs.Geo0702.Spin.FlagBundle Specs.Geo0702.Spin.Projectivization
open Specs.Geo0702.Core.GoodCover
open Geo0702.CoverComplex.Spec (AbsolutePair intersection)
open Geo0702.Augmentation.Spec (GoodCover)
open scoped unitInterval DirectSum

open private generator_ne_zero fiberDim continuous_antipodal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization

universe u v

theorem exists_formulaGoodCover : ExistsFormulaGoodCover.{u} := by
  classical
  intro n M _ S g
  obtain ⟨C, ι, p, U, segment, ρ, _, hcount, hcover, _, hconv, _, _, _, _, hinter, _, _⟩ :=
    Geo0702.exists_goodCover S g (fun _ : Unit => (univ : Set M))
      (fun _ => isOpen_univ) (iUnion_eq_univ_iff.mpr (fun _ => ⟨(), mem_univ _⟩))
  let : Countable ι := hcount
  obtain ⟨e⟩ := nonempty_embedding_nat ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  let V : OpenCover (TopCat.of M) ι :=
    ⟨U, fun i => (hconv i).1, iUnion_eq_univ_iff.mp hcover⟩
  refine ⟨ι, inferInstance, V, ?_⟩
  intro k t hnonempty
  let s : Finset ι := Finset.univ.image t
  have hs : t 0 ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let W := intersection (P := AbsolutePair (TopCat.of M)) V t
  have hW : W = ⋂ j ∈ s, U j := by
    ext x
    change (x ∈ ⋂ j, U (t j)) ↔ _
    simp only [mem_iInter, s, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h j ⟨l, hl⟩ => hl ▸ h l, fun h l => h (t l) ⟨l, rfl⟩⟩
  have hconn : IsIntersectionConnector S g C W (segment (t 0)) :=
    by rw [hW]; exact hinter s (t 0) hs
  obtain ⟨q, hq⟩ := hnonempty
  change ContractibleSpace W
  apply (contractible_iff_id_nullhomotopic W).mpr
  let q₀ : W := ⟨q, hq⟩
  refine ⟨q₀, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  let φ (a : I × W) : W :=
    ⟨segment (t 0) q a.2.val a.1.val, ((hconn.1 q hq a.2 a.2.property).2.2.2.2
      a.1 a.1.property).1⟩
  refine
    { toFun := φ
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · apply Continuous.subtype_mk
    apply continuousOn_univ.mp
    exact (hconn.2 q hq).2.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun a _ => ⟨a.1.property, a.2.property⟩)
  · intro x
    exact Subtype.ext (hconn.1 q hq x x.property).1
  · intro x
    exact Subtype.ext (hconn.1 q hq x x.property).2.1

private theorem stage_projection_injective {m : ℕ} (A : Stage.{u,v} (m+1))
    (B : MetricBundle m A.Index A.Fiber) :
    Function.Injective
      (hPullback (ZMod 2) (Specs.Geo0702.Spin.ProjectiveFormula.projection B) 2) := by
  let := A.manifold.topologicalManifold.hausdorff
  let := A.manifold.topologicalManifold.secondCountable
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace A.manifold.topologicalManifold
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace A.manifold.topologicalManifold
  let : MetrizableSpace A.Base := inferInstance
  obtain ⟨ι, ord, U, hU⟩ := exists_formulaGoodCover A.manifold A.riemannian
  let := ord
  exact Geo0702.Spin.ProjectiveFormula.projectionInjective B U hU 2

theorem tower_pullback_injective : TowerPullbackInjective.{u,v} := by
  intro r A F d T f L tower
  induction tower with
  | last A =>
      intro x y h
      let H := ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) 2
      change (H.map (𝟙 (Opposite.op A.space))).hom x =
        (H.map (𝟙 (Opposite.op A.space))).hom y at h
      rw [H.map_id] at h
      exact h
  | step B P tail ih =>
      intro x y eq
      simp only [hPullback, op_comp, Functor.map_comp, ModuleCat.hom_comp] at eq
      exact stage_projection_injective _ B (ih eq)

/-- The two topological manifold conditions on the actual antipodal quotient. -/
theorem projective_separation_countability {m : ℕ} (A : Stage.{u,v} (m+1))
    (B : MetricBundle m A.Index A.Fiber) : T2Space B.Space ∧ SecondCountableTopology B.Space := by
  let : T2Space (TotalSpace (Euclidean (m+1)) A.Fiber) :=
    A.bundle.totalManifold.topologicalManifold.hausdorff
  let : SecondCountableTopology (TotalSpace (Euclidean (m+1)) A.Fiber) :=
    A.bundle.totalManifold.topologicalManifold.secondCountable
  let : T2Space B.UnitVectors := inferInstanceAs (T2Space (Subtype _))
  let : SecondCountableTopology B.UnitVectors :=
    TopologicalSpace.Subtype.secondCountableTopology {x : TotalSpace (Euclidean (m+1)) A.Fiber |
      B.metric x.proj x.2 x.2 = 1}
  have hq := Geo0702.Spin.Projectivization.openQuotient B
  refine ⟨(t2Space_iff_of_isOpenQuotientMap hq).2 ?_, hq.secondCountableTopology⟩
  have hclosed : IsClosed ({p : B.UnitVectors × B.UnitVectors | p.1 = p.2} ∪
      {p : B.UnitVectors × B.UnitVectors | p.1 = B.antipodal p.2}) :=
    (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_eq continuous_fst
        ((continuous_antipodal B).comp continuous_snd))
  convert hclosed using 1
  ext p
  exact Quotient.eq

/-- In a projective overlap, apply the smooth bundle transition to the
representative with pivot coordinate one, then divide by the new pivot. -/
theorem projectiveCoordinateChange_smooth {d m : ℕ}
    (j k : Fin (m+1)) (g : Euclidean d → Euclidean (m+1) →L[ℝ] Euclidean (m+1))
    (s : Set (Euclidean d)) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    let w := fun p : Euclidean d × Euclidean m =>
      g p.1 (SmoothManifolds.ProjectiveData.insertOne j p.2)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p a => w p (k.succAbove a) / w p k)
      {p | p.1 ∈ s ∧ w p k ≠ 0} := by
  dsimp only
  let w := fun p : Euclidean d × Euclidean m =>
    g p.1 (SmoothManifolds.ProjectiveData.insertOne j p.2)
  let U : Set (Euclidean d × Euclidean m) := {p | p.1 ∈ s ∧ w p k ≠ 0}
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Euclidean d × Euclidean m => g p.1) U :=
    hg.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euclidean d × Euclidean m =>
      SmoothManifolds.ProjectiveData.insertOne j p.2) :=
    (SmoothManifolds.Projective.contDiff_insertOne j).comp contDiff_snd
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w U := h₁.clm_apply h₂.contDiffOn
  exact contDiffOn_pi.mpr fun a =>
    ((contDiff_apply ℝ (fun _ => ℝ) (k.succAbove a)).comp_contDiffOn hw).div
      ((contDiff_apply ℝ (fun _ => ℝ) k).comp_contDiffOn hw) (fun _ hp => hp.2)

/-- Recursing over the ranks constructs an actual tower once the geometric
projectivization step is supplied. -/
theorem exists_tower (steps : HasProjectiveStep.{u,v}) :
    ∀ (m : ℕ) (A : Stage.{u,v} (m+1)),
      ∃ (F : TopCat.{u}) (f : F ⟶ A.space) (d : ℕ)
        (T : SmoothManifold d .euclidean F) (L : LineFamily A F f),
        Nonempty (Tower A F T f L) := by
  intro m
  induction m with
  | zero =>
      intro A
      exact ⟨A.space, 𝟙 A.space, A.dim, A.manifold, fun _ _ => ⊤, ⟨Tower.last A⟩⟩
  | succ m ih =>
      intro A
      obtain ⟨B, ⟨P⟩⟩ := steps A
      obtain ⟨F, f, d, T, _, ⟨tail⟩⟩ := ih (P.next A)
      exact ⟨F, _, d, T, _, ⟨Tower.step B P tail⟩⟩

/-- The actual composite of the tower projection maps is smooth. -/
theorem tower_smooth_projection
    {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) : IsSmoothMap T A.manifold f := by
  induction tower with
  | last A =>
      exact SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
        A.manifold.smoothStructure.property.1
  | step B P tail ih =>
      exact SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
        P.manifold.smoothStructure.property.1.1 _ _ ih P.smoothProjection

/-- The final base carries the Riemannian metric of the last stage. -/
def tower_metric
    {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) : P202.MetricData.RiemannianMetric T := by
  induction tower with
  | last A => exact A.riemannian
  | step B P tail ih => exact ih

/-- The lines selected by a tower are rank one, mutually orthogonal and span
the original fiber at every point of the final base. -/
theorem tower_fiber_splitting {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) :
    ∀ q, (∀ i, Module.finrank ℝ (L i q) = 1) ∧
      (∀ i j, i ≠ j → ∀ (x : L i q) (y : L j q),
        A.metric.form (f q) x.val y.val = 0) ∧
      (⨆ i, L i q) = ⊤ := by
  induction tower with
  | last A =>
      intro q
      let B := (Geo0702.Spin.Projectivization.underlyingMetricBundle A.bundle A.metric).val
      refine ⟨fun _ => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
      · exact (_root_.finrank_top _ _).trans (fiberDim B q)
      · exact top_le_iff.mp (le_iSup (fun _ : Fin 1 => ⊤) 0)
  | @step m A B P F d T f L tail ih =>
      intro q
      let := P.complementTopology
      obtain ⟨rank, orthogonal, span⟩ := ih q
      let p := f q
      let K := B.orthogonalComplement p
      let J := B.tautological p
      let jmap := K.subtype
      let lines : Fin (m+1+1) → Submodule ℝ (A.Fiber (B.projection p)) :=
        fun i => Fin.cases
          (motive := fun _ => (z : F) → Submodule ℝ (A.Fiber (B.projection (f z))))
          (fun q => B.tautological (f q))
          (fun j q => (L j q).map (B.orthogonalComplement (f q)).subtype) i q
      have hl₀ : lines 0 = J := by simp [lines, J, p]
      have hl₁ (i : Fin (m+1)) : lines i.succ = (L i q).map jmap := by simp [lines, jmap, K, p]
      change (∀ i, Module.finrank ℝ (lines i) = 1) ∧
        (∀ i j, i ≠ j → ∀ (x : lines i) (y : lines j),
          A.metric.form (B.projection p) x.val y.val = 0) ∧
        (⨆ i, lines i) = ⊤
      have hJK : ∀ x ∈ J, ∀ y ∈ K, B.metric (B.projection p) x y = 0 := by
        intro x hx y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have he := LinearMap.mem_ker.mp hy
        change B.metric (B.projection p) (B.unitGenerator p) y = 0 at he
        simp [he]
      have memK {i : Fin (m+1)} {x : A.Fiber (B.projection p)}
          (hx : x ∈ (L i q).map jmap) : x ∈ K := by
        obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
        exact y.property
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [hl₀]
          exact finrank_span_singleton (generator_ne_zero B p)
        · rw [hl₁]
          exact (K.finrank_map_subtype_eq (L i q)).trans (rank i)
      · intro i j
        refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
        · refine Fin.cases (fun h => (h rfl).elim) (fun j => ?_) j
          rw [hl₀, hl₁, ← P.metric_eq]
          intro _ x y
          exact hJK x x.property y (memK y.property)
        · refine Fin.cases ?_ (fun j => ?_) j
          · rw [hl₀, hl₁, ← P.metric_eq]
            intro _ x y
            rw [B.symmetric]
            exact hJK y y.property x (memK x.property)
          · rw [hl₁, hl₁]
            intro hij x y
            obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp x.property
            obtain ⟨y', hy', hyy'⟩ := Submodule.mem_map.mp y.property
            have h := orthogonal i j (fun eq => hij (congrArg Fin.succ eq))
              ⟨x', hx'⟩ ⟨y', hy'⟩
            change P.complementMetric.form p x' y' = 0 at h
            rw [P.complementMetric_eq] at h
            rw [← P.metric_eq, ← hxx', ← hyy']
            exact h
      · have hsup : J ⊔ K = ⊤ := (Geo0702.Spin.Projectivization.orthogonalSplitting B p).1.sup_eq_top
        rw [← hsup]
        apply le_antisymm ?_ (sup_le ?_ ?_)
        · refine iSup_le (fun i => Fin.cases (motive := fun i => lines i ≤ J ⊔ K) ?_ (fun j => ?_) i)
          · rw [hl₀]
            exact le_sup_left
          · rw [hl₁]
            exact fun _ hx => (le_sup_right : K ≤ J ⊔ K) (memK hx)
        · simpa only [hl₀] using le_iSup lines 0
        · have hK : (⨆ i, (L i q).map jmap) = K := by
            rw [← Submodule.map_iSup, span, Submodule.map_subtype_top]
          rw [← hK]
          exact iSup_le (fun i => by simpa only [hl₁] using le_iSup lines i.succ)

section BundleGeometry

open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.BundleOperationsData SmoothManifolds.ConstantRankData
open SmoothManifolds.FrameData

/-- Reindexing a smooth bundle by a countable subcover leaves its total
manifold, its fibers, and every retained chart unchanged. -/
private theorem countable_bundle_index {d r : ℕ} {X : Type u} [TopologicalSpace X]
    {T : SmoothManifold d .euclidean X} {ι : Type u} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (D : SmoothVectorBundle T r ι E) (g : SmoothFiberMetric D) :
    ∃ (J : Type v) (D' : SmoothVectorBundle T r J E) (g' : SmoothFiberMetric D'),
      D'.totalManifold = D.totalManifold ∧ g'.form = g.form := by
  classical
  let := T.topologicalManifold.secondCountable
  obtain ⟨indexSet, hI, heq⟩ := isOpen_iUnion_countable D.baseSet
    (fun i => D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet)
  let : Countable indexSet := hI.to_subtype
  obtain ⟨emb⟩ := nonempty_embedding_nat indexSet
  let J : Type v := Set.range (fun i : indexSet => (ULift.up (emb i) : ULift.{v} ℕ))
  let idx (j : J) : indexSet := Classical.choose j.property
  have idx_surjective : Function.Surjective idx := by
    intro i
    let j : J := ⟨ULift.up (emb i), ⟨i, rfl⟩⟩
    refine ⟨j, emb.injective ?_⟩
    exact ULift.up_injective (Classical.choose_spec j.property)
  let D' : SmoothVectorBundle T r J E :=
    { baseSet := fun j => D.baseSet (idx j)
      covers := by
        intro x
        have hx : x ∈ ⋃ i ∈ indexSet, D.baseSet i := by
          rw [heq]
          obtain ⟨i, hi⟩ := D.covers x
          exact mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨j, hj⟩ := idx_surjective ⟨i, hi⟩
        exact ⟨j, by rw [hj]; exact hx⟩
      trivialization := fun j => D.trivialization (idx j)
      trivialization_baseSet := fun j => D.trivialization_baseSet (idx j)
      linear := fun j => D.linear (idx j)
      coordinates := D.coordinates
      totalManifold := D.totalManifold
      chart_mem := fun j => D.chart_mem (idx j)
      projection_smooth := D.projection_smooth
      zero_smooth := D.zero_smooth
      add_smooth := fun j => D.add_smooth (idx j)
      smul_smooth := fun j => D.smul_smooth (idx j) }
  exact ⟨J, D', ⟨g.form, g.symmetric, g.positive, fun j => g.smooth (idx j)⟩, rfl, rfl⟩

/-- The metric restricts smoothly along a smooth fiberwise injective map
over the identity, in the given smooth structures. -/
private def restricted_fiberMetric {d r s : ℕ} {X : Type u} [TopologicalSpace X]
    {T : SmoothManifold d .euclidean X} {ι : Type u} {κ : Type v} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean s) F)]
    {D : SmoothVectorBundle T r ι E} {A : SmoothVectorBundle T s κ F}
    (g : SmoothFiberMetric A) (indexSet : SmoothBundleMorphism D A)
    (hinj : ∀ x, Function.Injective (indexSet.linearMap x)) : SmoothFiberMetric D := by
  refine ⟨fun p => (g.form p).compl₁₂ (indexSet.linearMap p) (indexSet.linearMap p),
    fun p x y => g.symmetric p _ _, fun p x hx => g.positive p _ (by simpa only [map_zero] using (hinj p).ne_iff.mpr hx), ?_⟩
  intro i j k p hp
  have hid := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
    T.smoothStructure.property.1 p
  have hframe (a : Fin r) :
      ManifoldSmoothAt T.smoothStructure.val A.totalManifold.smoothStructure.val
        (fun q => (⟨q, indexSet.linearMap q ((D.trivialization i).symm q (Pi.single a 1))⟩ :
          TotalSpace (Euclidean s) F)) p := by
    have hs : ManifoldSmoothAt T.smoothStructure.val D.totalManifold.smoothStructure.val
        (fun q => (⟨q, (D.trivialization i).symm q (Pi.single a 1)⟩ :
          TotalSpace (Euclidean r) E)) p := by
      apply SmoothManifolds.Frames.smoothAt_from_trivialization D T.smoothStructure.property.1
        i hp hid (VectorSmoothAt.const _ _ _) (fun _ => rfl)
      have hO : IsOpen (D.baseSet i) :=
        D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
      filter_upwards [hO.mem_nhds hp] with q hq
      exact (D.fiberCoordinates i q hq).apply_symm_apply _
    exact SmoothManifolds.manifoldContDiffAt_comp
      D.totalManifold.smoothStructure.property.1.1 hs (indexSet.smooth _)
  exact P202.Geometry.SmoothMetrics.metric_pairing_smoothAt T A g id
    (fun q => indexSet.linearMap q ((D.trivialization i).symm q (Pi.single j 1)))
    (fun q => indexSet.linearMap q ((D.trivialization i).symm q (Pi.single k 1)))
    p hid (hframe j) (hframe k)

private theorem directSum_continuous_snd {d r s : ℕ} {X : Type u} [TopologicalSpace X]
    {T : SmoothManifold d .euclidean X} {ι κ : Type u} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] [TopologicalSpace (TotalSpace (Euclidean s) F)]
    {D : SmoothVectorBundle T r ι E} {A : SmoothVectorBundle T s κ F}
    (S : DirectSumBundle D A) :
    let := S.space.topology
    Continuous (fun q : TotalSpace (Euclidean (r+s)) (fun x => E x × F x) =>
      (⟨q.proj, q.2.2⟩ : TotalSpace (Euclidean s) F)) := by
  let := S.space.topology
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, hi⟩ := D.covers q.proj
  obtain ⟨j, hj⟩ := A.covers q.proj
  let es := S.space.bundle.trivialization (i,j)
  let er := A.trivialization j
  have hq : q ∈ es.source := es.mem_source.mpr
    ((S.space.bundle.trivialization_baseSet (i,j)).symm ▸ (S.baseSet (i,j)).symm ▸ ⟨hi,hj⟩)
  let H (z : TotalSpace (Euclidean (r+s)) (fun x => E x × F x)) :
      X × Euclidean s := ((es z).1, fun k => (es z).2 (Fin.natAdd r k))
  have hH : ContinuousAt H q := (es.continuousAt hq).fst.prodMk
    (continuousAt_pi.mpr fun _ => (continuous_apply _).continuousAt.comp
      (es.continuousAt hq).snd)
  have hqe : H q ∈ er.target :=
    er.mem_target.mpr (by
      change (es.toOpenPartialHomeomorph q).1 ∈ (A.trivialization j).baseSet
      rw [es.proj_toFun q hq, A.trivialization_baseSet]
      exact hj)
  refine ((er.toOpenPartialHomeomorph.continuousAt_symm hqe).comp hH).congr ?_
  filter_upwards [es.open_source.mem_nhds hq] with z hz
  have hz' := S.space.bundle.trivialization_baseSet (i,j) ▸ es.mem_source.mp hz
  have hright : z.proj ∈ A.baseSet j := (S.baseSet (i,j) ▸ hz').2
  let zr : TotalSpace (Euclidean s) F := ⟨z.proj, z.2.2⟩
  have hzR : zr ∈ er.source := er.mem_source.mpr (A.trivialization_baseSet j ▸ hright)
  have he : H z = er zr := Prod.ext ((es.proj_toFun z hz).trans (er.proj_toFun zr hzR).symm)
    (funext (S.coordinates_right (i,j) z.proj hz' z.2))
  change er.toOpenPartialHomeomorph.symm (H z) = zr
  rw [he]
  exact er.toOpenPartialHomeomorph.left_inv hzR

/-- The induced smooth orthogonal complement, with the restricted fiber
metric and inclusion-induced total-space topology. -/
private theorem exists_orthogonal_bundle
    {d r k : ℕ} {X : Type u} [TopologicalSpace X] {T : SmoothManifold d .euclidean X}
    {ι : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (D : SmoothVectorBundle T r ι E) (g : SmoothFiberMetric D)
    (K : (x : X) → Submodule ℝ (E x)) (hK : IsSmoothSubbundle D k K) :
    let L := SmoothManifolds.MetricSplittingData.orthogonal D g K
    ∃ (tL : TopologicalSpace (TotalSpace (Euclidean (r-k)) fun q => ↥(L q)))
      (κ : Type v)
      (Q : @SmoothVectorBundle d .euclidean X _ T (r-k) κ (fun q => ↥(L q)) _ _ tL)
      (h : SmoothFiberMetric Q),
      IsSmoothMap Q.totalManifold D.totalManifold (fun q => ⟨q.proj, q.snd.val⟩) ∧
      (∀ q, h.form q = (g.form q).compl₁₂ (L q).subtype (L q).subtype) ∧
      tL = .induced (fun q => (⟨q.proj, q.snd.val⟩ : TotalSpace (Euclidean r) E)) inferInstance := by
  let L := SmoothManifolds.MetricSplittingData.orthogonal D g K
  obtain ⟨S⟩ := SmoothManifolds.MetricSplittings.orthogonal_splitting_of_metric D g K hK
  let := S.left.topology
  let := S.right.topology
  let := S.sum.space.topology
  let inc (q : TotalSpace (Euclidean (r-k)) fun q => ↥(L q)) :
      TotalSpace (Euclidean r) E := ⟨q.proj, q.2.val⟩
  let retraction (q : TotalSpace (Euclidean r) E) :
      TotalSpace (Euclidean (r-k)) (fun q => ↥(L q)) :=
    ⟨q.proj, ((S.iso.equiv q.proj).symm q.2).2⟩
  have hleft : Function.LeftInverse retraction inc := by
    intro q
    have heq : S.iso.equiv q.proj (0, q.2) = q.2.val := by
      rw [S.canonical]
      exact zero_add _
    have heq' := congrArg (S.iso.equiv q.proj).symm heq
    rw [LinearEquiv.symm_apply_apply] at heq'
    exact congrArg (fun z : K q.proj × L q.proj =>
      (⟨q.proj, z.2⟩ : TotalSpace (Euclidean (r-k)) fun p => ↥(L p))) heq'.symm
  have hinc : Continuous inc := continuous_iff_continuousAt.mpr fun q => (S.right_inclusion q).1
  have hret : Continuous retraction :=
    (directSum_continuous_snd S.sum).comp
      (continuous_iff_continuousAt.mpr fun q => (S.iso.inverse_smooth q).1)
  let gL := restricted_fiberMetric g
    (⟨fun q => (L q).subtype, S.right_inclusion⟩ : SmoothBundleMorphism S.right.bundle D)
    (fun _ => Subtype.val_injective)
  obtain ⟨κ, Q, g', hQ, hg'⟩ := countable_bundle_index S.right.bundle gL
  refine ⟨S.right.topology, κ, Q, g', ?_, ?_, (hleft.isEmbedding hret hinc).isInducing.eq_induced⟩
  · rw [hQ]
    exact S.right_inclusion
  · intro q
    rw [hg']
    rfl

/-- A smooth fiberwise injective linear map over a smooth base map sends a
pulled-back smooth subbundle to a smooth subbundle of the target pullback. -/
private theorem subbundle_pullback_image
    {d e n r s k : ℕ} {X Y M : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    {R : SmoothManifold d .euclidean X} {T : SmoothManifold e .euclidean Y}
    {S : SmoothManifold n .euclidean M} {ι κ : Type v}
    {E : Y → Type u} {F : M → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean s) F)]
    (D : SmoothVectorBundle T r ι E) (A : SmoothVectorBundle S s κ F)
    (p : Y → M) (f : X → Y) (hf : IsSmoothMap R T f)
    (C : PullbackBundle A R (p ∘ f))
    (L : ∀ y, E y →ₗ[ℝ] F (p y))
    (hL : IsSmoothMap D.totalManifold A.totalManifold
      (fun q => (⟨p q.proj, L q.proj q.2⟩ : TotalSpace (Euclidean s) F)))
    (hinj : ∀ y, Function.Injective (L y))
    (K : (y : Y) → Submodule ℝ (E y)) (hK : IsSmoothSubbundle D k K) :
    let := C.space.topology
    IsSmoothSubbundle C.space.bundle k (fun x => (K (f x)).map (L (f x))) := by
  let := C.space.topology
  obtain ⟨V, hV⟩ := (SmoothManifolds.MetricSplittings.subbundleCover D K hK).exists_induced_bundle
  let := V.topology
  let Q := P202.PullbackData.bundle V.bundle R f hf
  let := Q.space.topology
  let J (x : X) : K (f x) →ₗ[ℝ] F (p (f x)) := (L (f x)).comp (K (f x)).subtype
  have hJ : IsSmoothMap Q.space.bundle.totalManifold A.totalManifold
      (fun q => (⟨p (f q.proj), J q.proj q.2⟩ : TotalSpace (Euclidean s) F)) := by
    intro q
    exact SmoothManifolds.manifoldContDiffAt_comp D.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp V.bundle.totalManifold.smoothStructure.property.1.1
        (Q.canonical_smooth q) (hV _)) (hL _)
  let mor : SmoothBundleMorphism Q.space.bundle C.space.bundle :=
    ⟨J, SmoothManifolds.BundleOperations.pullback_smooth_lift A C
      Q.space.bundle.totalManifold TotalSpace.proj (fun q => J q.proj q.2)
      Q.space.bundle.projection_smooth hJ⟩
  have rank (q : X) : Module.finrank ℝ (LinearMap.range (mor.linearMap q)) = k := by
    change Module.finrank ℝ (LinearMap.range (J q)) = k
    rw [LinearMap.finrank_range_of_inj (f := J q)
      ((hinj (f q)).comp (K (f q)).injective_subtype)]
    exact SmoothManifolds.ConstantRankBundles.finrank_fiber Q.space.bundle q
  have hr (q : X) : LinearMap.range (mor.linearMap q) = (K (f q)).map (L (f q)) := by
    change LinearMap.range ((L (f q)).comp (K (f q)).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  simpa only [hr] using
    (SmoothManifolds.ConstantRankBundles.kernel_image_subbundles Q.space.bundle C.space.bundle mor k rank).2.1

open SmoothManifolds.QuotientBundles.Transport in
/-- The finite fiberwise product of the induced line bundles has the
direct-sum smooth structure. Summation into the original bundle is smooth. -/
private theorem exists_smooth_line_sum {d s : ℕ} {Y : Type u} [TopologicalSpace Y]
    {T : SmoothManifold d .euclidean Y} {ι : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean s) E)]
    (D : SmoothVectorBundle T s ι E) :
    ∀ (r : ℕ) (L : Fin (r+1) → (y : Y) → Submodule ℝ (E y)),
      (∀ i, IsSmoothSubbundle D 1 (L i)) →
      ∃ (κ : Type u) (Q : BundleSpace T (r+1) κ (fun y => ∀ i, L i y)),
        let := Q.topology
        IsSmoothMap Q.bundle.totalManifold D.totalManifold
          (fun q => (⟨q.proj, ∑ i, (q.2 i).val⟩ : TotalSpace (Euclidean s) E)) := by
  intro r
  induction r with
  | zero =>
      intro L hL
      obtain ⟨V, hV⟩ := (SmoothManifolds.MetricSplittings.subbundleCover D (L 0) (hL 0)).exists_induced_bundle
      let := V.topology
      let e (y : Y) : (∀ i, L i y) ≃ₗ[ℝ] L 0 y := LinearEquiv.piUnique ℝ (fun i : Fin 1 => L i y)
      let Q : BundleSpace T 1 Y (fun y => ∀ i, L i y) := ⟨topology e, bundle V.bundle e⟩
      refine ⟨Y, Q, ?_⟩
      let := Q.topology
      dsimp only
      intro q
      have hs := SmoothManifolds.manifoldContDiffAt_comp
        V.bundle.totalManifold.smoothStructure.property.1.1
        ((manifold_maps V.bundle e).1 q) (hV _)
      change ManifoldSmoothAt Q.bundle.totalManifold.smoothStructure.val D.totalManifold.smoothStructure.val
        (fun z => (⟨z.proj, (z.2 0).val⟩ : TotalSpace (Euclidean s) E)) q at hs
      have heq : (fun z : TotalSpace (Euclidean 1) (fun y => ∀ i, L i y) =>
          (⟨z.proj, (z.2 0).val⟩ : TotalSpace (Euclidean s) E)) =
          (fun z => ⟨z.proj, ∑ i, (z.2 i).val⟩) := by
        funext z
        congr 1
        exact (Fin.sum_univ_one (fun i => (z.2 i).val)).symm
      rwa [heq] at hs
  | succ r ih =>
      intro L hL
      obtain ⟨V, hV⟩ := (SmoothManifolds.MetricSplittings.subbundleCover D (L 0) (hL 0)).exists_induced_bundle
      let := V.topology
      obtain ⟨κ, U, hU⟩ := ih (fun i => L i.succ) (fun i => hL i.succ)
      let := U.topology
      obtain ⟨W⟩ := SmoothManifolds.BundleOperations.exists_directSum V.bundle U.bundle
      let := W.space.topology
      let inc : SmoothBundleMorphism V.bundle D := ⟨fun y => (L 0 y).subtype, hV⟩
      let tail : SmoothBundleMorphism U.bundle D :=
        ⟨fun y => ∑ i : Fin (r+1), (L i.succ y).subtype.comp (LinearMap.proj i), by
          simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Submodule.subtype_apply] using hU⟩
      let e (y : Y) : (∀ i, L i y) ≃ₗ[ℝ] L 0 y × (∀ i : Fin (r+1), L i.succ y) :=
        (Fin.consLinearEquiv ℝ (fun i => ↥(L i y))).symm
      have out : ∃ Q : BundleSpace T (1+(r+1)) (Y × κ) (fun y => ∀ i, L i y),
          let := Q.topology
          IsSmoothMap Q.bundle.totalManifold D.totalManifold
            (fun q => (⟨q.proj, ∑ i, (q.2 i).val⟩ : TotalSpace (Euclidean s) E)) := by
        let Q : BundleSpace T (1+(r+1)) (Y × κ) (fun y => ∀ i, L i y) :=
          ⟨topology e, bundle W.space.bundle e⟩
        refine ⟨Q, ?_⟩
        let := Q.topology
        dsimp only
        intro q
        have hsum := SmoothManifolds.manifoldContDiffAt_comp
          W.space.bundle.totalManifold.smoothStructure.property.1.1
          ((manifold_maps W.space.bundle e).1 q)
          (SmoothManifolds.MetricSplittings.coprod_smooth V.bundle D U.bundle inc tail W _)
        change ManifoldSmoothAt Q.bundle.totalManifold.smoothStructure.val D.totalManifold.smoothStructure.val
          (fun z => (⟨z.proj, (z.2 0).val + tail.linearMap z.proj (fun j => z.2 j.succ)⟩ :
            TotalSpace (Euclidean s) E)) q at hsum
        have heq : (fun z : TotalSpace (Euclidean (1+(r+1))) (fun y => ∀ i, L i y) =>
            (⟨z.proj, (z.2 0).val + tail.linearMap z.proj (fun j => z.2 j.succ)⟩ :
              TotalSpace (Euclidean s) E)) =
            (fun z => ⟨z.proj, ∑ i, (z.2 i).val⟩) := by
          funext z
          congr 1
          rw [Fin.sum_univ_succ]
          simp only [tail, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Submodule.subtype_apply]
        rwa [heq] at hsum
      rw [Nat.add_comm 1 (r+1)] at out
      obtain ⟨Q, hQ⟩ := out
      exact ⟨Y × κ, Q, hQ⟩

end BundleGeometry

section AffineCharts

open SmoothManifolds.ProductData SmoothManifolds.ProjectiveData
open P202.Cohomology.RealProjectiveRing
open SmoothManifolds.Projective (projection_mem_locus)
open private chartLinear chartLinear_apply chartLinear_symm standardSphere_nonzero
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization

variable {m : ℕ} {A : Stage.{u,v} (m+1)} (B : MetricBundle m A.Index A.Fiber)

private def projectiveLocalProduct (i : A.Index) :
    (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space) ≃ₜ
      (B.chart i).baseSet × RealProjectiveSpace m :=
  (Geo0702.Spin.Projectivization.projectiveChart B i).val.trans
    ((Homeomorph.refl _).prodCongr (smoothProjectiveHomeomorph m))

private theorem projectiveLocalProduct_fst (i : A.Index)
    (q : (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space)) :
    ((projectiveLocalProduct B i q).1 : A.Base) = B.projection q.val :=
  (Geo0702.Spin.Projectivization.projectiveChart B i).property.1 q

private def representative (q : B.Space) : B.UnitVectors :=
  ⟨⟨B.projection q, B.unitGenerator q⟩,
    Geo0702.Spin.Projectivization.unitGenerator_unit B q⟩

private theorem quotient_representative (q : B.Space) : B.quotient (representative B q) = q := by
  have hv : representative B q = q.out := by
    apply Subtype.ext
    exact TotalSpace.mk_cast (congrArg B.projection (Quotient.out_eq q)) _
  rw [hv]
  exact Quotient.out_eq q

private theorem projectiveLocalProduct_coordinates (i : A.Index) (j : Fin (m+1))
    (q : (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space)) :
    let w := ((B.chart i) (representative B q.val).val).2
    let z := (projectiveLocalProduct B i q).2
    (z ∈ projectiveLocus j ↔ w j ≠ 0) ∧
      projectiveRatios j z = fun k => w (j.succAbove k) / w j := by
  dsimp only
  let pc := Geo0702.Spin.Projectivization.projectiveChart B i
  let w := ((B.chart i) (representative B q.val).val).2
  obtain ⟨s, hs, hspan⟩ := pc.property.2 (representative B q.val) q.property
  have hq : (⟨B.quotient (representative B q.val), q.property⟩ :
      (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space)) = q :=
    Subtype.ext (quotient_representative B q.val)
  rw [hq] at hs
  change (smoothProjectiveHomeomorph m (pc.val q).2 ∈ projectiveLocus j ↔ w j ≠ 0) ∧
    projectiveRatios j (smoothProjectiveHomeomorph m (pc.val q).2) =
      fun k => w (j.succAbove k) / w j
  rw [hs, smoothProjectiveHomeomorph_quotient]
  let z := smoothSphereHomeomorph m s
  have hz : z.val ∈ ℝ ∙ w := by
    change WithLp.ofLp s.val ∈ ℝ ∙ w
    rw [← hspan]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
  have ha₀ : a ≠ 0 := by
    intro h
    have he : s.val = 0 := by
      apply (WithLp.equiv 2 _).injective
      change z.val = 0
      simpa [h] using ha.symm
    exact standardSphere_nonzero s he
  have he (k : Fin (m+1)) : z.val k = a * w k :=
    congrFun ha.symm k
  constructor
  · exact (projection_mem_locus j z).trans (by rw [he]; simp [ha₀])
  · funext k
    change z.val (j.succAbove k) / z.val j = _
    rw [he, he, mul_div_mul_left _ _ ha₀]

private theorem exists_affineChart
    (C : ProductCoordinates A.dim .euclidean m .euclidean .euclidean)
    (i : A.Index) (c : ModelChart A.dim .euclidean A.Base) (j : Fin (m+1)) :
    ∃ e : ModelChart (A.dim+m) .euclidean B.Space,
      (∀ q, q ∈ e.source ↔ B.projection q ∈ (B.chart i).baseSet ∩ c.source ∧
        ((B.chart i) (representative B q).val).2 j ≠ 0) ∧
      ∀ q ∈ e.source,
        let w := ((B.chart i) (representative B q).val).2
        C.linearEquiv.symm (e q).val =
          ((c (B.projection q)).val, fun k => w (j.succAbove k) / w j) := by
  classical
  let z₀ : ModelSpace (A.dim+m) .euclidean := ⟨0, mem_univ _⟩
  let : Nonempty (ModelSpace (A.dim+m) .euclidean) := ⟨z₀⟩
  by_cases hn : Nonempty (B.chart i).baseSet
  · let base : ModelChart A.dim .euclidean (B.chart i).baseSet :=
      c.subtypeRestr (s := ⟨(B.chart i).baseSet, (B.chart i).open_baseSet⟩) hn
    obtain ⟨fiber, hdom, _, hratio, _⟩ := SmoothManifolds.Projective.projectiveCharts m j
    let h := projectiveLocalProduct B i
    let e := h.toOpenPartialHomeomorph.trans (productChart C base fiber)
    let V := B.projection ⁻¹' (B.chart i).baseSet
    have hV : IsOpen V :=
      (B.chart i).open_baseSet.preimage (Geo0702.Spin.Projectivization.continuous_projection B)
    let e' := e.lift_openEmbedding hV.isOpenEmbedding_subtypeVal
    have source (q : V) :
        q ∈ e.source ↔ B.projection q.val ∈ c.source ∧
          ((B.chart i) (representative B q.val).val).2 j ≠ 0 := by
      simp only [e, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        univ_inter, Homeomorph.toOpenPartialHomeomorph_apply,
        mem_preimage, SmoothManifolds.productChart_source, mem_prod,
        base, OpenPartialHomeomorph.subtypeRestr_source, hdom]
      rw [show ((h q).1 : A.Base) = B.projection q.val from projectiveLocalProduct_fst B i q]
      exact and_congr_right (fun _ => (projectiveLocalProduct_coordinates B i j q).1)
    refine ⟨e', ?_, ?_⟩
    · intro q
      change q ∈ Subtype.val '' e.source ↔ _
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hc, hj⟩ := (source x).mp hx
        exact ⟨⟨x.property, hc⟩, hj⟩
      · rintro ⟨⟨hbase, hc⟩, hj⟩
        exact ⟨⟨q, hbase⟩, (source ⟨q, hbase⟩).mpr ⟨hc, hj⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hr : (h q).2 ∈ fiber.source :=
        hdom ▸ (projectiveLocalProduct_coordinates B i j q).1.mpr ((source q).mp hq).2
      rw [e.lift_openEmbedding_apply]
      change C.linearEquiv.symm ((productChart C base fiber) (h q)).val = _
      rw [SmoothManifolds.productChart_val, ContinuousLinearEquiv.symm_apply_apply]
      congr 1
      · change (c (h q).1.val).val = _
        rw [projectiveLocalProduct_fst]
      · rw [hratio _ hr, (projectiveLocalProduct_coordinates B i j q).2]
  · let y : A.Base := c.symm ⟨0, mem_univ _⟩
    obtain ⟨i₀, hy⟩ := B.covers y
    let q₀ : B.Space := ((projectiveLocalProduct B i₀).symm
      (⟨y, hy⟩, projectiveInverse j 0)).val
    let e : ModelChart (A.dim+m) .euclidean B.Space :=
      { toFun := fun _ => z₀
        invFun := fun _ => q₀
        source := ∅
        target := ∅
        map_source' := fun _ h => h.elim
        map_target' := fun _ h => h.elim
        left_inv' := fun _ h => h.elim
        right_inv' := fun _ h => h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        continuousOn_toFun := continuous_const.continuousOn
        continuousOn_invFun := continuous_const.continuousOn }
    refine ⟨e, fun q => ?_, fun _ h => h.elim⟩
    exact ⟨fun h => h.elim, fun h => (hn ⟨⟨B.projection q, h.1.1⟩⟩).elim⟩

private theorem insertOne_div {j : Fin (m+1)} {x : Euclidean (m+1)} (hj : x j ≠ 0) :
    insertOne j (fun a => x (j.succAbove a) / x j) = (x j)⁻¹ • x := by
  funext k
  refine Fin.succAboveCases j ?_ (fun a => ?_) k
  · simp [insertOne, hj]
  · simp [insertOne, div_eq_mul_inv, mul_comm]

private theorem affine_bundle_transition (hchart : B.chart = A.bundle.trivialization)
    {i i' : A.Index} {q : B.Space}
    (hi : B.projection q ∈ (B.chart i).baseSet) (hi' : B.projection q ∈ (B.chart i').baseSet)
    {j : Fin (m+1)} (hj : ((B.chart i) (representative B q).val).2 j ≠ 0) :
    let x := ((B.chart i) (representative B q).val).2
    let x' := ((B.chart i') (representative B q).val).2
    SmoothManifolds.QuotientBundles.bundleTransitionOperator A.bundle i i' (B.projection q)
      (insertOne j (fun a => x (j.succAbove a) / x j)) = (x j)⁻¹ • x' := by
  dsimp only
  rw [insertOne_div hj, map_smul]
  congr 1
  have hm (a : A.Index) (ha : B.projection q ∈ (B.chart a).baseSet) :
      B.projection q ∈ A.bundle.baseSet a := by
    simpa only [hchart, A.bundle.trivialization_baseSet] using ha
  rw [SmoothManifolds.QuotientBundles.bundleTransitionOperator_apply _ _ _ _
      (hm i hi) (hm i' hi')]
  simp only [hchart, representative,
    ← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply _ i _ (hm i hi),
    ← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply _ i' _ (hm i' hi'),
    LinearEquiv.symm_apply_apply]

/-- Coordinate transitions on the actual total space come from the smooth
base change and the projective action of the original bundle transitions. -/
private theorem affineCharts_smoothAt (hchart : B.chart = A.bundle.trivialization)
    (C : ProductCoordinates A.dim .euclidean m .euclidean .euclidean)
    {i i' : A.Index} {c c' : ModelChart A.dim .euclidean A.Base} {j j' : Fin (m+1)}
    (hc : c ∈ A.manifold.smoothStructure.val) (hc' : c' ∈ A.manifold.smoothStructure.val)
    {e e' : ModelChart (A.dim+m) .euclidean B.Space}
    (hsource : ∀ q, q ∈ e.source → B.projection q ∈ (B.chart i).baseSet ∩ c.source ∧
      ((B.chart i) (representative B q).val).2 j ≠ 0)
    (hsource' : ∀ q, q ∈ e'.source → B.projection q ∈ (B.chart i').baseSet ∩ c'.source ∧
      ((B.chart i') (representative B q).val).2 j' ≠ 0)
    (hval : ∀ q ∈ e.source, let x := ((B.chart i) (representative B q).val).2
      C.linearEquiv.symm (e q).val =
        ((c (B.projection q)).val, fun a => x (j.succAbove a) / x j))
    (hval' : ∀ q ∈ e'.source, let x := ((B.chart i') (representative B q).val).2
      C.linearEquiv.symm (e' q).val =
        ((c' (B.projection q)).val, fun a => x (j'.succAbove a) / x j'))
    (q : B.Space) (hq : q ∈ e.source) (hq' : q ∈ e'.source) :
    ChartContDiffAt (⊤ : ℕ∞) e e' id q := by
  let p := B.projection q
  obtain ⟨⟨hi, hpc⟩, hj⟩ := hsource q hq
  obtain ⟨⟨hi', hpc'⟩, hj'⟩ := hsource' q hq'
  have hm (a : A.Index) (ha : p ∈ (B.chart a).baseSet) : p ∈ A.bundle.baseSet a := by
    simpa only [hchart, A.bundle.trivialization_baseSet] using ha
  obtain ⟨U, hU, hpU, base, hbase, hbeq⟩ :=
    SmoothManifolds.chartContDiffAt_of_compatible
      (A.manifold.smoothStructure.property.1.2 c hc c' hc') hpc hpc'
  obtain ⟨V, hV, hpV, g, hg, hgeq⟩ :=
    (SmoothManifolds.QuotientBundles.bundleTransitionOperator_smooth A.bundle i i'
      p (hm i hi) (hm i' hi')).2 c hc hpc
  let w := fun z : Euclidean A.dim × Euclidean m => g z.1 (insertOne j z.2)
  let W : Set (Euclidean A.dim × Euclidean m) :=
    {z | z.1 ∈ U ∩ V ∧ w z j' ≠ 0}
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Prod.fst ⁻¹' V) :=
    (hg.comp contDiff_fst.contDiffOn (fun _ h => h)).clm_apply
      ((SmoothManifolds.Projective.contDiff_insertOne j).comp contDiff_snd).contDiffOn
  have hwopen : IsOpen W := by
    have hd := ((contDiff_apply ℝ (fun _ => ℝ) j').comp_contDiffOn hw).continuousOn
    exact (hd.mono (fun _ hz => hz.2)).isOpen_inter_preimage
      ((hU.inter hV).preimage continuous_fst) (isOpen_ne_fun continuous_id continuous_const)
  have hW : C.linearEquiv.symm (e q).val ∈ W := by
    rw [hval q hq]
    refine ⟨⟨hpU, hpV⟩, ?_⟩
    dsimp [w]
    rw [show g (c p).val =
      SmoothManifolds.QuotientBundles.bundleTransitionOperator A.bundle i i' p
        from hgeq.eq_of_nhds]
    rw [affine_bundle_transition B hchart hi hi' hj]
    exact mul_ne_zero (inv_ne_zero hj) hj'
  let f : Euclidean A.dim × Euclidean m → Euclidean A.dim × Euclidean m := fun z =>
    (base z.1, fun a => w z (j'.succAbove a) / w z j')
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f W :=
    (hbase.comp contDiff_fst.contDiffOn (fun _ hz => hz.1.1)).prodMk
      ((projectiveCoordinateChange_smooth j j' g V hg).mono (fun _ hz => ⟨hz.1.2, hz.2⟩))
  refine ⟨C.linearEquiv.symm ⁻¹' W, hwopen.preimage C.linearEquiv.symm.continuous,
    hW, fun z => C.linearEquiv (f (C.linearEquiv.symm z)), ?_, ?_⟩
  · exact C.linearEquiv.contDiff.comp_contDiffOn
      (hf.comp C.linearEquiv.symm.contDiff.contDiffOn (fun _ h => h))
  · have hproj := Geo0702.Spin.Projectivization.continuous_projection B
    filter_upwards [e.open_source.mem_nhds hq, e'.open_source.mem_nhds hq',
      hproj.continuousAt.preimage_mem_nhds hbeq,
      hproj.continuousAt.preimage_mem_nhds hgeq] with z hz hz' hbas hmat
    obtain ⟨⟨hi, _⟩, hj⟩ := hsource z hz
    obtain ⟨⟨hi', _⟩, _⟩ := hsource' z hz'
    apply C.linearEquiv.symm.injective
    simp only [id_eq]
    rw [ContinuousLinearEquiv.symm_apply_apply, hval z hz, hval' z hz']
    change (_, fun a => _ / _) = (_, _)
    congr 1
    funext a
    change g (c (B.projection z)).val =
      SmoothManifolds.QuotientBundles.bundleTransitionOperator A.bundle i i' (B.projection z) at hmat
    dsimp [f, w]
    rw [hmat, affine_bundle_transition B hchart hi hi' hj]
    exact mul_div_mul_left _ _ (inv_ne_zero hj)

theorem exists_projectiveManifold (hchart : B.chart = A.bundle.trivialization) :
    ∃ T : SmoothManifold (A.dim + m) .euclidean B.Space,
      HasProjectiveAtlas A B T ∧ IsSmoothMap T A.manifold B.projection := by
  classical
  obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates A.dim m
  choose charts hsource hvalue using exists_affineChart B C
  let atlas : Set (ModelChart (A.dim + m) .euclidean B.Space) :=
    {e | ∃ i c j, c ∈ A.manifold.smoothStructure.val ∧ e = charts i c j}
  have hcover (q : B.Space) :
      ∃ i c j, c ∈ A.manifold.smoothStructure.val ∧ q ∈ (charts i c j).source := by
    obtain ⟨i, hi⟩ := B.covers (B.projection q)
    obtain ⟨c, hc, hq⟩ := A.manifold.smoothStructure.property.1.1 (B.projection q)
    have hw : ((B.chart i) (representative B q).val).2 ≠ 0 := by
      rw [← chartLinear_apply B i _ hi]
      exact (chartLinear B i _ hi).map_ne_zero_iff.mpr (generator_ne_zero B q)
    obtain ⟨j, hj⟩ : ∃ j, ((B.chart i) (representative B q).val).2 j ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    exact ⟨i, c, j, hc, (hsource i c j q).mpr ⟨⟨hi, hq⟩, hj⟩⟩
  have hatlas : IsContDiffAtlas (⊤ : ℕ∞) atlas := by
    refine ⟨fun q => ?_, ?_⟩
    · obtain ⟨i, c, j, hc, hq⟩ := hcover q
      exact ⟨charts i c j, ⟨i, c, j, hc, rfl⟩, hq⟩
    · rintro e ⟨i, c, j, hc, rfl⟩ e' ⟨i', c', j', hc', rfl⟩
      apply SmoothManifolds.contDiffCompatible_of_germs
      · exact affineCharts_smoothAt B hchart C hc hc'
          (fun q => (hsource i c j q).mp) (fun q => (hsource i' c' j' q).mp)
          (hvalue i c j) (hvalue i' c' j')
      · exact affineCharts_smoothAt B hchart C hc' hc
          (fun q => (hsource i' c' j' q).mp) (fun q => (hsource i c j q).mp)
          (hvalue i' c' j') (hvalue i c j)
  obtain ⟨hh, hs⟩ := projective_separation_countability A B
  let T : SmoothManifold (A.dim + m) .euclidean B.Space :=
    ⟨⟨hh, hs, atlas, hatlas.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hatlas⟩⟩
  have hmem (i : A.Index) (c : ModelChart A.dim .euclidean A.Base) (j : Fin (m+1))
      (hc : c ∈ A.manifold.smoothStructure.val) : charts i c j ∈ T.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hatlas ⟨i, c, j, hc, rfl⟩
  refine ⟨T, ⟨charts, C.linearEquiv.symm, fun i c j hc =>
    ⟨hmem i c j hc, hsource i c j, hvalue i c j⟩⟩, ?_⟩
  intro q
  obtain ⟨i, c, j, hc, hq⟩ := hcover q
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    T.smoothStructure.property.1 A.manifold.smoothStructure.property.1 B.projection q).mpr
  refine ⟨(Geo0702.Spin.Projectivization.continuous_projection B).continuousAt,
    charts i c j, hmem i c j hc, c, hc, hq, ((hsource i c j q).mp hq).1.2, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, fun z => (C.linearEquiv.symm z).1,
    (contDiff_fst.comp C.linearEquiv.symm.contDiff).contDiffOn, ?_⟩
  filter_upwards [(charts i c j).open_source.mem_nhds hq] with z hz
  exact congrArg Prod.fst (hvalue i c j z hz)

theorem exists_riemannianProjectiveManifold (hchart : B.chart = A.bundle.trivialization) :
    ∃ T : SmoothManifold (A.dim + m) .euclidean B.Space,
      ∃ _ : P202.MetricData.RiemannianMetric T,
        HasProjectiveAtlas A B T ∧ IsSmoothMap T A.manifold B.projection ∧
        HasGoodCover (TopCat.of B.Space) := by
  obtain ⟨T, hAtlas, hProjection⟩ := exists_projectiveManifold B hchart
  obtain ⟨g⟩ := Geo0702.exists_riemannianMetric T
  exact ⟨T, g, hAtlas, hProjection, exists_formulaGoodCover T g⟩

/-- In each affine projective chart, the vector in bundle coordinates with
pivot one is smooth and spans the actual tautological line. -/
theorem affineRepresentative_smooth
    (T : SmoothManifold (A.dim + m) .euclidean B.Space) (hAtlas : HasProjectiveAtlas A B T)
    (q : B.Space) :
    ∃ (i : A.Index) (e : ModelChart (A.dim+m) .euclidean B.Space)
      (s : Euclidean (A.dim+m) → Euclidean (m+1)),
      e ∈ T.smoothStructure.val ∧ q ∈ e.source ∧ ContDiff ℝ (⊤ : ℕ∞) s ∧
      ∀ z ∈ e.source, ∃ hi : B.projection z ∈ (B.chart i).baseSet,
        ℝ ∙ (chartLinear B i (B.projection z) hi).symm (s (e z).val) =
          B.tautological z := by
  obtain ⟨charts, C, hCharts⟩ := hAtlas
  obtain ⟨i, hi⟩ := B.covers (B.projection q)
  obtain ⟨c, hc, hq⟩ := A.manifold.smoothStructure.property.1.1 (B.projection q)
  have hw : ((B.chart i) (representative B q).val).2 ≠ 0 := by
    rw [← chartLinear_apply B i _ hi]
    exact (chartLinear B i _ hi).map_ne_zero_iff.mpr (generator_ne_zero B q)
  obtain ⟨j, hj⟩ : ∃ j, ((B.chart i) (representative B q).val).2 j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨hmem, hsource, hval⟩ := hCharts i c j hc
  refine ⟨i, charts i c j, fun y => insertOne j (C y).2,
    hmem, (hsource q).mpr ⟨⟨hi, hq⟩, hj⟩, ?_, ?_⟩
  · exact (SmoothManifolds.Projective.contDiff_insertOne j).comp (contDiff_snd.comp C.contDiff)
  · intro z hz
    obtain ⟨⟨hbi, _⟩, hj⟩ := (hsource z).mp hz
    refine ⟨hbi, ?_⟩
    dsimp only
    rw [hval z hz, insertOne_div hj, map_smul, ← chartLinear_apply B i _ hbi,
      LinearEquiv.symm_apply_apply]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hj)) _

private theorem pullback_triv_symm
    {d : ℕ} {X : Type u} [TopologicalSpace X] {T : SmoothManifold d .euclidean X}
    {f : X → A.Base}
    (P : SmoothManifolds.BundleOperationsData.PullbackBundle A.bundle T f)
    (i : A.Index) (q : X) (hq : f q ∈ A.bundle.baseSet i) (v : Euclidean (m+1)) :
    let := P.space.topology
    (P.space.bundle.trivialization i).symm q v = (A.bundle.trivialization i).symm (f q) v := by
  let := P.space.topology
  have hq' : q ∈ P.space.bundle.baseSet i := (P.baseSet i).symm ▸ hq
  apply (P.space.bundle.fiberCoordinates i q hq').injective
  rw [← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply _ _ _ hq',
    LinearEquiv.apply_symm_apply]
  rw [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply, P.coordinates i q hq,
    ← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply _ _ _ hq,
    ← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply _ _ _ hq,
    LinearEquiv.apply_symm_apply]

private theorem pullback_topology_eq
    {d : ℕ} {X : Type u} [TopologicalSpace X] {T : SmoothManifold d .euclidean X}
    {f : X → A.Base}
    (P : SmoothManifolds.BundleOperationsData.PullbackBundle A.bundle T f) :
    P.space.topology = .induced
      (fun q : TotalSpace (Euclidean (m+1)) (fun z => A.Fiber (f z)) =>
        (q.proj, (⟨f q.proj, q.2⟩ : TotalSpace (Euclidean (m+1)) A.Fiber))) inferInstance := by
  let Y := TotalSpace (Euclidean (m+1)) (fun z => A.Fiber (f z))
  let Z := TotalSpace (Euclidean (m+1)) A.Fiber
  let D (q : Y) : X × Z := (q.proj, ⟨f q.proj, q.2⟩)
  let t := TopologicalSpace.induced D inferInstance
  let := P.space.topology
  have hproj : @Continuous Y X P.space.topology _ TotalSpace.proj :=
    continuous_iff_continuousAt.mpr fun q => (P.space.bundle.projection_smooth q).1
  have hcan : @Continuous Y Z P.space.topology _ (fun q => (D q).2) :=
    continuous_iff_continuousAt.mpr fun q => (P.canonical_smooth q).1
  refine le_antisymm (hproj.prodMk hcan).le_induced
    ((@continuous_id_iff_le Y t P.space.topology).mp ?_)
  have hD : @Continuous Y (X × Z) t _ D := continuous_induced_dom
  apply (@continuous_iff_continuousAt Y Y t P.space.topology id).mpr
  intro q
  obtain ⟨i, hi⟩ := A.bundle.covers (f q.proj)
  let e := P.space.bundle.trivialization i
  let e' := A.bundle.trivialization i
  have hq' : (D q).2 ∈ e'.source :=
    e'.mem_source.mpr ((A.bundle.trivialization_baseSet i).symm ▸ hi)
  let H (z : Y) : X × Euclidean (m+1) := ((D z).1, (e' (D z).2).2)
  have hAt := @Continuous.continuousAt Y (X × Z) t _ D q hD
  have hfst := @ContinuousAt.fst Y X Z t _ _ D q hAt
  have hsnd := @ContinuousAt.snd Y X Z t _ _ D q hAt
  have hcomp := @ContinuousAt.comp Y Z (A.Base × Euclidean (m+1)) t _ _
    (fun z => (D z).2) q e' (e'.continuousAt hq') hsnd
  have hH : @ContinuousAt Y (X × Euclidean (m+1)) t _ H q :=
    @ContinuousAt.prodMk Y X (Euclidean (m+1)) t _ _ _ _ q hfst
      (@ContinuousAt.snd Y A.Base (Euclidean (m+1)) t _ _ _ q hcomp)
  have hqe : H q ∈ e.target := e.mem_target.mpr
    ((P.space.bundle.trivialization_baseSet i).symm ▸
      ((P.baseSet i).symm ▸ (show q.proj ∈ f ⁻¹' A.bundle.baseSet i from hi)))
  have ha : @ContinuousAt Y Y t P.space.topology (e.toOpenPartialHomeomorph.symm ∘ H) q :=
    @ContinuousAt.comp Y (X × Euclidean (m+1)) Y t _ P.space.topology H q _
      (e.toOpenPartialHomeomorph.continuousAt_symm hqe) hH
  refine @ContinuousAt.congr Y Y t P.space.topology _ q id ha ?_
  have hm := @ContinuousAt.preimage_mem_nhds Y Z t _ _ q _ hsnd
    (e'.open_source.mem_nhds hq')
  filter_upwards [hm] with z hz
  have hz' : f z.proj ∈ A.bundle.baseSet i :=
    A.bundle.trivialization_baseSet i ▸ e'.mem_source.mp hz
  have hze : z ∈ e.source := e.mem_source.mpr
    ((P.space.bundle.trivialization_baseSet i).symm ▸
      ((P.baseSet i).symm ▸ (show z.proj ∈ f ⁻¹' A.bundle.baseSet i from hz')))
  have heq : H z = e z := Prod.ext (e.proj_toFun z hze).symm (P.coordinates i z.proj hz' z.2).symm
  change e.toOpenPartialHomeomorph.symm (H z) = z
  rw [heq]
  exact e.toOpenPartialHomeomorph.left_inv hze

/-- The metric whose value at a point is the original form in the unchanged
fiber of the canonical pullback bundle. -/
def pullback_fiberMetric
    {d : ℕ} {X : Type u} [TopologicalSpace X] {T : SmoothManifold d .euclidean X}
    {f : X → A.Base} (hf : IsSmoothMap T A.manifold f)
    (P : SmoothManifolds.BundleOperationsData.PullbackBundle A.bundle T f) :
    letI := P.space.topology
    SmoothManifolds.BundleMetricData.SmoothFiberMetric P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun q => A.metric.form (f q), fun q => A.metric.symmetric (f q),
    fun q => A.metric.positive (f q), ?_⟩
  intro i j k q hq
  have hq' : f q ∈ A.bundle.baseSet i := by simpa only [P.baseSet, mem_preimage] using hq
  have h := (show SmoothManifolds.FrameData.VectorSmoothAt A.manifold.smoothStructure.val
    (fun p => A.metric.form p ((A.bundle.trivialization i).symm p (Pi.single j 1))
      ((A.bundle.trivialization i).symm p (Pi.single k 1))) (f q) from
      A.metric.smooth i j k (f q) hq').comp A.manifold.smoothStructure.property.1.1 (hf q)
  refine h.congr ?_
  have hV : IsOpen (A.bundle.baseSet i) :=
    A.bundle.trivialization_baseSet i ▸ (A.bundle.trivialization i).open_baseSet
  filter_upwards [(hf q).1.preimage_mem_nhds (hV.mem_nhds hq')] with z hz
  rw [pullback_triv_symm P i z hz, pullback_triv_symm P i z hz]

private def tautologicalProjector (q : B.Space) :
    A.Fiber (B.projection q) →ₗ[ℝ] A.Fiber (B.projection q) :=
  (LinearMap.toSpanSingleton ℝ _ (B.unitGenerator q)).comp
    (B.metric (B.projection q) (B.unitGenerator q))

private theorem tautologicalProjector_range (q : B.Space) :
    LinearMap.range (tautologicalProjector B q) = B.tautological q := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · intro hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨a • B.unitGenerator q, ?_⟩
    change B.metric (B.projection q) (B.unitGenerator q) (a • B.unitGenerator q) •
      B.unitGenerator q = _
    simp [Geo0702.Spin.Projectivization.unitGenerator_unit B q]

private theorem tautologicalProjector_ker (q : B.Space) :
    LinearMap.ker (tautologicalProjector B q) = B.orthogonalComplement q := by
  ext x
  change B.metric (B.projection q) (B.unitGenerator q) x • B.unitGenerator q = 0 ↔
    B.metric (B.projection q) (B.unitGenerator q) x = 0
  exact smul_eq_zero.trans (or_iff_left (generator_ne_zero B q))

private theorem tautologicalProjector_apply_of_span (q : B.Space)
    (w : A.Fiber (B.projection q)) (hw : w ≠ 0) (hspan : ℝ ∙ w = B.tautological q)
    (x : A.Fiber (B.projection q)) :
    tautologicalProjector B q x =
      (B.metric (B.projection q) w x / B.metric (B.projection q) w w) • w := by
  have hmem : w ∈ B.tautological q := hspan ▸ Submodule.mem_span_singleton_self w
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have ha : a ≠ 0 := by
    intro hz
    exact hw (by simp [hz])
  change B.metric (B.projection q) (B.unitGenerator q) x • B.unitGenerator q = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul,
    Geo0702.Spin.Projectivization.unitGenerator_unit B q, mul_one]
  congr 1
  field_simp

/-- Smoothness of the projector follows locally by using a pivot-one spanning
vector. Its pointwise definition with a unit generator is independent of sign. -/
theorem tautologicalProjector_smooth
    (hchart : B.chart = A.bundle.trivialization) (hmetric : B.metric = A.metric.form)
    (T : SmoothManifold (A.dim + m) .euclidean B.Space) (hAtlas : HasProjectiveAtlas A B T)
    (hπ : IsSmoothMap T A.manifold B.projection) :
    let P := P202.PullbackData.bundle A.bundle T B.projection hπ
    let := P.space.topology
    IsSmoothMap P.space.bundle.totalManifold P.space.bundle.totalManifold
      (fun z => ⟨z.proj, tautologicalProjector B z.proj z.2⟩) := by
  let P := P202.PullbackData.bundle A.bundle T B.projection hπ
  let := P.space.topology
  let D := P.space.bundle
  let g := pullback_fiberMetric hπ P
  apply SmoothManifolds.MetricSplittings.smooth_of_columns D D
  intro q
  obtain ⟨i, e, s, he, hq, hs, hspan⟩ := affineRepresentative_smooth B T hAtlas q
  have hbi (z : B.Space) (hz : z ∈ e.source) : B.projection z ∈ A.bundle.baseSet i := by
    obtain ⟨hi, _⟩ := hspan z hz
    simpa only [hchart, A.bundle.trivialization_baseSet] using hi
  have hi := fun z hz => (P.baseSet i).symm ▸
    (show z ∈ B.projection ⁻¹' A.bundle.baseSet i from hbi z hz)
  let sv (z : B.Space) := s (e z).val
  let w (z : B.Space) := (D.trivialization i).symm z (sv z)
  have hwSpan (z : B.Space) (hz : z ∈ e.source) : ℝ ∙ w z = B.tautological z := by
    obtain ⟨hb, hL⟩ := hspan z hz
    have h := chartLinear_symm B i (B.projection z) hb (sv z)
    change ℝ ∙ (P.space.bundle.trivialization i).symm z (sv z) = _
    rw [pullback_triv_symm P i z (hbi z hz)]
    change ℝ ∙ (chartLinear B i (B.projection z) hb).symm (sv z) = _ at hL
    rw [h, hchart] at hL
    exact hL
  have hwNe (z : B.Space) (hz : z ∈ e.source) : w z ≠ 0 := by
    intro h
    have hh := hwSpan z hz
    rw [h, Submodule.span_zero_singleton] at hh
    have hm := Submodule.mem_span_singleton_self (R := ℝ) (B.unitGenerator z)
    change B.unitGenerator z ∈ B.tautological z at hm
    rw [← hh, Submodule.mem_bot] at hm
    exact generator_ne_zero B z hm
  have hsvec : SmoothManifolds.FrameData.VectorSmoothAt T.smoothStructure.val sv q :=
    SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart T sv q e he hq univ
      isOpen_univ (mem_univ _) s hs.contDiffOn Filter.EventuallyEq.rfl
  have hid := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
    T.smoothStructure.property.1 q
  have trivializationVector_smooth (v : B.Space → Euclidean (m+1))
      (hv : SmoothManifolds.FrameData.VectorSmoothAt T.smoothStructure.val v q) :
      ManifoldSmoothAt T.smoothStructure.val D.totalManifold.smoothStructure.val
        (fun z => (⟨z, (D.trivialization i).symm z (v z)⟩ :
          TotalSpace (Euclidean (m+1)) (fun z => A.Fiber (B.projection z)))) q := by
    apply SmoothManifolds.Frames.smoothAt_from_trivialization D
      T.smoothStructure.property.1 i (hi q hq) hid hv (fun _ => rfl)
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    exact (D.fiberCoordinates i z (hi z hz)).apply_symm_apply (v z)
  have hws := trivializationVector_smooth sv hsvec
  refine ⟨i, i, hi q hq, hi q hq, fun l => ?_⟩
  let v (z : B.Space) := (D.trivialization i).symm z (Pi.single l 1)
  have hvs := trivializationVector_smooth (fun _ => Pi.single l 1)
    (SmoothManifolds.FrameData.VectorSmoothAt.const _ _ q)
  have hn := P202.Geometry.SmoothMetrics.metric_pairing_smoothAt T D g id w v q hid hws hvs
  have hd := P202.Geometry.SmoothMetrics.metric_pairing_smoothAt T D g id w w q hid hws hws
  have hnz : g.form q (w q) (w q) ≠ 0 := ne_of_gt (g.positive q (w q) (hwNe q hq))
  have hratio := (hn.prod hd).postcompOn
    (isOpen_ne_fun continuous_snd continuous_const)
    (show ((g.form q (w q) (v q), g.form q (w q) (w q)) : ℝ × ℝ).2 ≠ 0 from hnz)
    (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn (fun _ h => h))
  apply ((hratio.prod hsvec).postcomp (contDiff_fst.smul contDiff_snd)).congr
  filter_upwards [e.open_source.mem_nhds hq] with z hz
  rw [tautologicalProjector_apply_of_span B z (w z) (hwNe z hz) (hwSpan z hz) (v z)]
  rw [← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply D i z (hi z hz),
    map_smul]
  change _ = _ • D.fiberCoordinates i z (hi z hz) ((D.trivialization i).symm z (sv z))
  rw [← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply _ _ _ (hi z hz),
    LinearEquiv.apply_symm_apply]
  change (A.metric.form (B.projection z) (w z) (v z) /
    A.metric.form (B.projection z) (w z) (w z)) • sv z = _
  rw [hmetric]

/-- The two summands are smooth subbundles of the canonical pullback. -/
theorem projective_subbundles
    (hchart : B.chart = A.bundle.trivialization) (hmetric : B.metric = A.metric.form)
    (T : SmoothManifold (A.dim + m) .euclidean B.Space) (hAtlas : HasProjectiveAtlas A B T)
    (hπ : IsSmoothMap T A.manifold B.projection) :
    let P := P202.PullbackData.bundle A.bundle T B.projection hπ
    letI := P.space.topology
    SmoothManifolds.ConstantRankData.IsSmoothSubbundle P.space.bundle 1 B.tautological ∧
    SmoothManifolds.ConstantRankData.IsSmoothSubbundle P.space.bundle m B.orthogonalComplement := by
  let P := P202.PullbackData.bundle A.bundle T B.projection hπ
  let := P.space.topology
  let D := P.space.bundle
  let pr : SmoothManifolds.ConstantRankData.SmoothBundleMorphism D D :=
    ⟨tautologicalProjector B, tautologicalProjector_smooth B hchart hmetric T hAtlas hπ⟩
  have hr (q : B.Space) : Module.finrank ℝ (LinearMap.range (pr.linearMap q)) = 1 := by
    change Module.finrank ℝ (LinearMap.range (tautologicalProjector B q)) = 1
    rw [tautologicalProjector_range]
    exact finrank_span_singleton (generator_ne_zero B q)
  obtain ⟨hk, hl, _⟩ := SmoothManifolds.ConstantRankBundles.kernel_image_subbundles D D pr 1 hr
  constructor
  · simpa only [pr, tautologicalProjector_range] using hl
  · simpa only [pr, tautologicalProjector_ker, Nat.add_sub_cancel] using hk

theorem exists_projectiveStep : HasProjectiveStep.{u,v} := by
  intro m A
  let B₀ := Geo0702.Spin.Projectivization.underlyingMetricBundle A.bundle A.metric
  let B := B₀.val
  have hchart := B₀.property.1
  have hmetric := B₀.property.2
  obtain ⟨T, tmetric, hAtlas, hπ, hCover⟩ := exists_riemannianProjectiveManifold B hchart
  let P := P202.PullbackData.bundle A.bundle T B.projection hπ
  let := P.space.topology
  let D := P.space.bundle
  let g := pullback_fiberMetric hπ P
  obtain ⟨hLine, hComp⟩ := projective_subbundles B hchart hmetric T hAtlas hπ
  have hOrth : SmoothManifolds.MetricSplittingData.orthogonal D g B.tautological =
      B.orthogonalComplement := by
    funext q
    ext x
    change (∀ y ∈ B.tautological q, g.form q y x = 0) ↔
      B.metric (B.projection q) (B.unitGenerator q) x = 0
    have hg : g.form q = B.metric (B.projection q) := (congrFun hmetric (B.projection q)).symm
    rw [hg]
    refine ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h y hy => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [h]
  have hdata := exists_orthogonal_bundle D g B.tautological hLine
  dsimp only at hdata
  rw [show m + 1 - 1 = m by omega, hOrth] at hdata
  obtain ⟨top, κ, Q, gQ, hIn, hgQ, htop⟩ := hdata
  refine ⟨B, ⟨{
    chart_eq := hchart
    metric_eq := hmetric
    manifold := T
    atlas := hAtlas
    smoothProjection := hπ
    lineSmooth := hLine
    complementSmooth := hComp
    complementTopology := top
    complementIndex := κ
    complement := Q
    complementInclusion_smooth := hIn
    complementMetric := gQ
    complementMetric_eq := ?_
    complementTopology_eq := ?_
    riemannian := tmetric
    goodCover := hCover }⟩⟩
  · funext q
    rw [hgQ]
    change (A.metric.form (B.projection q)).compl₁₂ _ _ = _
    rw [← hmetric]
    rfl
  · rw [htop, pullback_topology_eq P, induced_compose]
    rfl

end AffineCharts

open SmoothManifolds.ConstantRankData

/-- Pullback and inclusion preserve smoothness of all lines selected by the tower. -/
theorem tower_smooth_lines
    {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) :
    let C := P202.PullbackData.bundle A.bundle T f (tower_smooth_projection tower)
    let := C.space.topology
    ∀ i, IsSmoothSubbundle C.space.bundle 1 (L i) := by
  induction tower with
  | last A =>
      let C := P202.PullbackData.bundle A.bundle A.manifold (𝟙 A.space : A.space ⟶ A.space)
        (tower_smooth_projection (Tower.last A))
      let := C.space.topology
      dsimp only
      intro i
      exact SmoothManifolds.ConstantRankBundles.top_isSmoothSubbundle C.space.bundle
  | @step m A B P F d T f L tail ih =>
      let C := P202.PullbackData.bundle A.bundle T (f ≫ Specs.Geo0702.Spin.ProjectiveFormula.projection B)
        (tower_smooth_projection (Tower.step B P tail))
      let := C.space.topology
      let N := P202.PullbackData.bundle A.bundle P.manifold B.projection P.smoothProjection
      let := N.space.topology
      let := P.complementTopology
      let V := P202.PullbackData.bundle P.complement T f (tower_smooth_projection tail)
      let := V.space.topology
      dsimp only
      intro i
      refine Fin.cases (motive := fun a => IsSmoothSubbundle C.space.bundle 1
        (Fin.cases (motive := fun _ => (q : F) → Submodule ℝ (A.Fiber (B.projection (f q))))
          (fun q => B.tautological (f q))
          (fun j q => (L j q).map (B.orthogonalComplement (f q)).subtype) a)) ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]
        have h := subbundle_pullback_image N.space.bundle A.bundle B.projection f
          (tower_smooth_projection tail) C (fun _ => LinearMap.id)
          N.canonical_smooth (fun _ x y eq => eq) B.tautological P.lineSmooth
        simp only [Submodule.map_id] at h
        exact h
      · simp only [Fin.cases_succ]
        have hin : IsSmoothMap V.space.bundle.totalManifold A.bundle.totalManifold
            (fun q => (⟨B.projection (f q.proj), q.2.val⟩ :
              TotalSpace (Euclidean (m+1+1)) A.Fiber)) := by
          intro q
          exact SmoothManifolds.manifoldContDiffAt_comp
            N.space.bundle.totalManifold.smoothStructure.property.1.1
            (SmoothManifolds.manifoldContDiffAt_comp
              P.complement.totalManifold.smoothStructure.property.1.1
              (V.canonical_smooth q) (P.complementInclusion_smooth _)) (N.canonical_smooth _)
        exact subbundle_pullback_image V.space.bundle A.bundle
          (fun q => B.projection (f q)) id
          (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1)
          C (fun q => (B.orthogonalComplement (f q)).subtype) hin
          (fun _ => Subtype.val_injective) (L j) (ih j)

/-- Summing the selected lines gives the canonical isometric linear
equivalence on each fiber. -/
theorem tower_directSum
    {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) (q : F) :
    ∃ e : (⨁ i, L i q) ≃ₗ[ℝ] A.Fiber (f q),
      e.toLinearMap = DirectSum.coeLinearMap (fun i => L i q) ∧
      ∀ x y, A.metric.form (f q) (e x) (e y) =
        ∑ i, A.metric.form (f q) (x i).val (y i).val := by
  classical
  obtain ⟨hrank, horthogonal, hspan⟩ := tower_fiber_splitting tower q
  let := SmoothManifolds.ConstantRankBundles.finite_fiber A.bundle (f q)
  let sum := DirectSum.coeLinearMap (fun i => L i q)
  have hdim : Module.finrank ℝ (⨁ i, L i q) = Module.finrank ℝ (A.Fiber (f q)) := by
    rw [Module.finrank_directSum, SmoothManifolds.ConstantRankBundles.finrank_fiber A.bundle]
    simp [hrank]
  have hsurj : Function.Surjective sum :=
    LinearMap.range_eq_top.mp (DirectSum.range_coeLinearMap.trans hspan)
  let e := LinearEquiv.ofBijective sum
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
  refine ⟨e, rfl, fun x y => ?_⟩
  have he (z : ⨁ i, L i q) : e z = ∑ i, (z i).val := by
    change sum z = _
    conv_lhs => rw [← DirectSum.sum_univ_of z]
    simp only [map_sum, sum, DirectSum.coeLinearMap_of]
  let g := A.metric.form (f q)
  change g (e x) (e y) = _
  rw [he x, he y]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Finset.sum_eq_single i
    (fun j _ hne => horthogonal j i hne (x j) (y i))
    (fun hi => (hi (Finset.mem_univ i)).elim)

open SmoothManifolds.BundleOperationsData SmoothManifolds.MetricSplittingData in
/-- The finite direct sum of the flag lines is smoothly and isometrically
identified with the canonical pullback by fiberwise summation. -/
theorem tower_smooth_directSum
    {r : ℕ} {A : Stage.{u,v} (r+1)} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f}
    (tower : Tower A F T f L) :
    let P := P202.PullbackData.bundle A.bundle T f (tower_smooth_projection tower)
    let := P.space.topology
    ∃ (κ : Type u) (Q : BundleSpace T (r+1) κ (fun q => ∀ i, L i q)),
      let := Q.topology
      ∃ iso : SmoothBundleIso Q.bundle P.space.bundle,
        (∀ q x, iso.equiv q x = ∑ i, (x i).val) ∧
        ∀ q x y, A.metric.form (f q) (iso.equiv q x) (iso.equiv q y) =
          ∑ i, A.metric.form (f q) (x i).val (y i).val := by
  classical
  let P := P202.PullbackData.bundle A.bundle T f (tower_smooth_projection tower)
  let := P.space.topology
  let D := P.space.bundle
  obtain ⟨κ, Q, hQ⟩ := exists_smooth_line_sum D r L (tower_smooth_lines tower)
  let := Q.topology
  choose e he hmetric using tower_directSum tower
  let c (q : F) := DirectSum.linearEquivFunOnFintype ℝ (Fin (r+1)) (fun i => ↥(L i q))
  let iso (q : F) := (c q).symm.trans (e q)
  have hsum (q : F) (x : ∀ i, L i q) : iso q x = ∑ i, (x i).val := by
    change (e q).toLinearMap ((c q).symm x) = _
    rw [he]
    conv_lhs => rw [← DirectSum.sum_univ_of ((c q).symm x)]
    simp only [map_sum, DirectSum.coeLinearMap_of]
    congr 1
  have hs : IsSmoothMap Q.bundle.totalManifold D.totalManifold
      (fun q => (⟨q.proj, iso q.proj q.2⟩ : TotalSpace (Euclidean (r+1)) (fun p => A.Fiber (f p)))) := by
    simpa only [hsum] using hQ
  refine ⟨κ, Q, ⟨iso, hs, SmoothManifolds.MetricSplittings.inverse_smooth Q.bundle D iso hs⟩,
    hsum, fun q x y => ?_⟩
  change A.metric.form (f q) (e q ((c q).symm x)) (e q ((c q).symm y)) = _
  rw [hmetric]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (fun a b => A.metric.form (f q) (a : L i q).val (b : L i q).val)
      (congrFun ((c q).apply_symm_apply x) i) (congrFun ((c q).apply_symm_apply y) i)

/-- The final flag bundle with its actual composite projection, smooth
orthogonal line splitting and injective degree-two pullback. -/
theorem exists_flagBundle : HasFlagBundle.{u,v} := by
  intro m A
  obtain ⟨F, f, d, T, L, ⟨tower⟩⟩ := exists_tower exists_projectiveStep (m+1) A
  let g := tower_metric tower
  exact ⟨F, f, d, T, g, tower_smooth_projection tower, L, tower,
    exists_formulaGoodCover T g, tower_pullback_injective tower,
    tower_smooth_lines tower, tower_fiber_splitting tower⟩


end Geo0702.Spin.FlagBundle
