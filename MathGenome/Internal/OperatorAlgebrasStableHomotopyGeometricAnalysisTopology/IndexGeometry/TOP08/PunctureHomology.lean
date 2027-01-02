import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import Mathlib.RingTheory.Noetherian.Orzech
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.PunctureHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation

noncomputable section
namespace IndexGeometry.TOP08.Puncture.Homology
open IndexGeometry.TOP08.Geometry Set Metric CategoryTheory P202Specs.RelativeSingularChains
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def Vanishes (P : Pair.{0}) : Prop :=
  ∀ i : ℤ, Subsingleton ((relativeHomologyFunctor ℤ ℤ i).obj P)

lemma retract {P Q : Pair.{0}} (i : P ⟶ Q) (r : Q ⟶ P) (e : i ≫ r = 𝟙 P)
    (h : Vanishes Q) : Vanishes P := by
  intro k
  let F := relativeHomologyFunctor ℤ ℤ k
  have inj : Function.Injective (F.map i) := by
    refine Function.LeftInverse.injective (g := F.map r) ?_
    intro x
    change (F.map i ≫ F.map r) x = x
    rw [← F.map_comp, e, F.map_id]
    rfl
  have : Subsingleton (F.obj Q) := h k
  exact inj.subsingleton

lemma excise (D : P202Specs.Excision.Data.{0}) (h : Vanishes D.pair) : Vanishes D.excised := by
  intro k
  have := JointTopology.Singular.ordinaryExcision ℤ D
  have : Subsingleton ((ordinary ℤ ℤ D.pair).homology k) := h k
  exact (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)
      D.inclusion) k)).1.subsingleton

variable {n : ℕ} {M : Space} (D E : Disk n M)
lemma compact : IsCompact D.body :=
  (isCompact_closedBall _ _).image_of_continuousOn (D.chart.continuousOn.mono D.contains)

lemma subset_target : D.body ⊆ D.chart.target :=
  image_subset_iff.mpr (D.contains.trans D.chart.mapsTo)

lemma isImage : D.chart.IsImage (closedBall 0 1) D.body := by
  apply OpenPartialHomeomorph.IsImage.of_image_eq
  rw [inter_eq_self_of_subset_right D.contains, inter_eq_self_of_subset_right (subset_target D)]
  rfl

lemma ball_image : D.chart '' ball 0 1 = interior D.body := by
  have h := (isImage D).interior.image_eq
  rw [interior_closedBall _ one_ne_zero,
    inter_eq_self_of_subset_right (ball_subset_closedBall.trans D.contains),
    inter_eq_self_of_subset_right (interior_subset.trans (subset_target D))] at h
  exact h

lemma sphere_image : D.chart '' sphere 0 1 = frontier D.body := by
  have h := (isImage D).frontier.image_eq
  rw [frontier_closedBall _ one_ne_zero,
    inter_eq_self_of_subset_right (sphere_subset_closedBall.trans D.contains),
    inter_eq_self_of_subset_right ((compact D).isClosed.frontier_subset.trans (subset_target D))] at h
  exact h


open NormedSpace

def center : M := D.chart 0

lemma inside : center D ∈ interior D.body := by
  rw [← ball_image]
  exact ⟨0, mem_ball_self zero_lt_one, rfl⟩

def radial (x : M) : M := D.chart (normalize (D.chart.symm x))

lemma unit {x : M} (hx : x ∈ D.body) (hne : x ≠ center D) :
    normalize (D.chart.symm x) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, norm_normalize_eq_one_iff]
  exact fun h => hne ((D.chart.right_inv (subset_target D hx)).symm.trans (congrArg D.chart h))

lemma radial_fixed {x : M} (hx : x ∈ frontier D.body) : radial D x = x := by
  rw [← sphere_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  unfold radial
  rw [D.chart.left_inv (D.contains (sphere_subset_closedBall hy)),
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hy)]

def push (x : M) := if x ∈ D.body then radial D x else x

lemma push_continuous : ContinuousOn (push D) {x | x ≠ center D} := by
  apply ContinuousOn.if
  · exact fun x hx => radial_fixed D hx.2
  · change ContinuousOn (radial D) ({x | x ≠ center D} ∩ closure D.body)
    rw [(compact D).isClosed.closure_eq]
    have c := D.chart.continuousOn_symm.mono
      (show {x | x ≠ center D} ∩ D.body ⊆ D.chart.target from inter_subset_right.trans (subset_target D))
    apply D.chart.continuousOn.comp (f := fun x => normalize (D.chart.symm x))
    · exact (c.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr
        (norm_normalize_eq_one_iff.mp (mem_sphere_zero_iff_norm.mp (unit D hx.2 hx.1)))).smul c
    · exact fun x hx => D.contains (sphere_subset_closedBall (unit D hx.2 hx.1))
  · exact continuousOn_id

lemma fixed {x : M} (hx : x ∉ interior D.body) : push D x = x := by
  unfold push
  split
  · exact radial_fixed D ⟨subset_closure ‹_›, hx⟩
  · rfl

lemma lands {x : M} (hne : x ≠ center D) (hx : x ∈ D.body) :
    push D x ∈ frontier D.body := by
  rw [push, ite_eq_left hx, ← sphere_image]
  exact ⟨_, unit D hx hne, rfl⟩

lemma outside {x : M} (hne : x ≠ center D) : push D x ∉ interior D.body := by
  by_cases h : x ∈ D.body
  · exact (lands D hne h).2
  · rw [push, ite_eq_right h]
    exact fun hx => h (interior_subset hx)

lemma preserves (hd : Disjoint D.body E.body) {x : M} (hne : x ≠ center D)
    (hx : x ∉ interior E.body) : push D x ∉ interior E.body := by
  by_cases h : x ∈ D.body
  · exact fun he => disjoint_left.mp hd
      ((compact D).isClosed.frontier_subset (lands D hne h)) (interior_subset he)
  · rwa [push, ite_eq_right h]

abbrev punctured (E : Disk n M) := {x : M // x ≠ center E}

def singlePair : Pair.{0} :=
  ⟨TopCat.of (punctured E), Subtype.val ⁻¹' D.body⟩

def removal : P202Specs.Excision.Data.{0} where
  pair := singlePair D E
  removed := {x : punctured E | x.val = center D}
  subset := by
    intro x hx
    change x.val = center D at hx
    exact show x.val ∈ D.body from hx.symm ▸ interior_subset (inside D)
  closure_subset := by
    change closure ((Subtype.val : punctured E → M) ⁻¹' {center D}) ⊆
      interior ((Subtype.val : punctured E → M) ⁻¹' D.body)
    rw [(isClosed_singleton.preimage continuous_subtype_val).closure_eq]
    apply Subset.trans _ (preimage_interior_subset_interior_preimage continuous_subtype_val)
    exact preimage_mono (singleton_subset_iff.mpr (inside D))

abbrev Twice := {x : punctured E // x.val ≠ center D}

/-- Push off the second disk, then the first. Disjointness keeps the first center avoided. -/
def project (x : Twice D E) : M := push D (push E x.val.val)

lemma avoid (hd : Disjoint D.body E.body) (x : Twice D E) :
    push E x.val.val ≠ center D := by
  by_cases h : x.val.val ∈ E.body
  · have he := (compact E).isClosed.frontier_subset (lands E x.val.property h)
    exact fun e => disjoint_left.mp hd (interior_subset (inside D)) (e ▸ he)
  · rw [push, ite_eq_right h]
    exact x.property

lemma project_continuous (hd : Disjoint D.body E.body) : Continuous (project D E) :=
  (push_continuous D).comp_continuous
    ((push_continuous E).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.val.property))
    (avoid D E hd)

lemma project_mem (hd : Disjoint D.body E.body) (x : Twice D E) :
    project D E x ∈ complement D E :=
  fun h => h.elim (outside D (avoid D E hd x))
    (preserves D E hd (avoid D E hd x) (outside E x.val.property))

lemma project_face (hd : Disjoint D.body E.body) (x : Twice D E) (hx : x.val.val ∈ D.body) :
    project D E x ∈ frontier D.body := by
  apply lands D (avoid D E hd x)
  rwa [fixed E (fun h => disjoint_left.mp hd hx (interior_subset h))]

/-- The marked pair is a retract of the pair obtained by excising the first center. -/
lemma transfer (hd : Disjoint D.body E.body) {X : Type} [TopologicalSpace X]
    {A : Set X} {j : X → M} (hj : Topology.IsEmbedding j)
    (hr : range j = complement D E) (ha : j '' A = frontier D.body)
    (h : Vanishes (singlePair D E)) : Acyclic A := by
  have out (x : X) : j x ∉ interior D.body ∪ interior E.body :=
    show j x ∈ complement D E from hr ▸ mem_range_self x
  have d (x : X) : j x ∉ interior D.body := fun hx => out x (.inl hx)
  have e (x : X) : j x ∉ interior E.body := fun hx => out x (.inr hx)
  let i : X → Twice D E := fun x =>
    ⟨⟨j x,fun eq => e x (eq.symm ▸ inside E)⟩,fun (eq : j x = center D) => d x (eq.symm ▸ inside D)⟩
  have ci : Continuous i := (hj.continuous.subtype_mk _).subtype_mk _
  have lift (x : Twice D E) : ∃ y, j y = project D E x :=
    show project D E x ∈ range j from hr.symm ▸ project_mem D E hd x
  choose r er using lift
  have cr : Continuous r := hj.isInducing.continuous_iff.mpr
    ((funext er : j ∘ r = project D E).symm ▸ project_continuous D E hd)
  let P : Pair := ⟨TopCat.of X,A⟩
  let Q := (removal D E).excised
  let I : P ⟶ Q := ⟨TopCat.ofHom ⟨i,ci⟩,fun x hx =>
    (compact D).isClosed.frontier_subset (ha ▸ mem_image_of_mem j hx)⟩
  have maps : MapsTo r Q.subspace A := by
    intro x hx
    have hx' : j (r x) ∈ j '' A := by
      rw [ha, er]
      exact project_face D E hd x hx
    obtain ⟨y,hy,eq⟩ := hx'
    exact hj.injective eq ▸ hy
  let R : Q ⟶ P := ⟨TopCat.ofHom ⟨r,cr⟩, maps⟩
  have eq : I ≫ R = 𝟙 P := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    change r (i x) = x
    apply hj.injective
    rw [er]
    change push D (push E (j x)) = j x
    rw [fixed E (e x), fixed D (d x)]
  have v := retract I R eq (excise (removal D E) h)
  exact (LiftedTest.allDegrees A).mp (fun q => v q)

def SinglePuncture : Prop :=
  ∀ n, 3 ≤ n → ∀ M : Space, IsHomotopySphere n M →
    ∀ D E : Disk n M, Disjoint D.body E.body → Vanishes (singlePair D E)

lemma both (h : SinglePuncture) : statement := by
  intro n hn M hm D E hd B C j hj
  obtain ⟨_,emb,hr,hi,ho⟩ := hj
  rw [range_comp] at hi ho
  refine ⟨transfer D E hd emb.2 hr hi (h n hn M hm D E hd),
    transfer E D hd.symm emb.2 ?_ ho (h n hn M hm E D hd.symm)⟩
  rw [hr, complement, complement, union_comm]

open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Triple
open CategoryTheory.Limits
open scoped Manifold

/-- Restrict extended coordinates to the interior of the target, allowing any model kind. -/
def fullChart (M : Space) (x : M) :
    OpenPartialHomeomorph M (Fin M.dim → ℝ) where
  toPartialEquiv := ((extChartAt M.model x).symm.restr
    (interior (extChartAt M.model x).target)).symm
  open_source := isOpen_extChartAt_preimage' x isOpen_interior
  open_target := by
    change IsOpen ((extChartAt M.model x).target ∩ interior (extChartAt M.model x).target)
    rw [inter_eq_self_of_subset_right interior_subset]
    exact isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left

lemma chart_mem (hc : ClosedSpace M) (x : M) : x ∈ (fullChart M x).source := by
  refine ⟨mem_extChartAt_source x, M.model.isInteriorPoint_iff.mp ?_⟩
  apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  exact fun h => (show x ∉ M.model.boundary M by rw [hc.2]; simp) h

def manifold (hc : ClosedSpace M) : Manifold M.dim M where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := univ
  covers := by
    intro x
    let e : (Fin M.dim → ℝ) ≃ₜ Coordinate M.dim :=
      (Homeomorph.Set.univ _).symm
    exact ⟨(fullChart M x).trans e.toOpenPartialHomeomorph, mem_univ _,
      chart_mem hc x, mem_univ _⟩

lemma oriented (hn : 3 ≤ n) (hm : IsHomotopySphere n M) (A : Manifold n M) :
    Nonempty (Orientation ℤ A) := by
  let : ChartedSpace (Fin M.dim → ℝ) M :=
    ⟨univ,fullChart M,chart_mem hm.2.1,fun _ => mem_univ _⟩
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (Fin M.dim → ℝ) M
  have : SimplyConnectedSpace M := hm.2.2.some.simplyConnectedSpace_iff.mpr
    (P202.Topology.spheresSimplyConnected n (by omega)).2
  let x : M := Classical.arbitrary _
  have hc := (P202.LocalOrientation.orientationCover n M A).1
  obtain ⟨z,hz⟩ := hc.1 x
  obtain ⟨L,⟨_,hL⟩,_⟩ := (P202.Topology.covering_to_library hc).existsUnique_continuousMap_lifts
    (ContinuousMap.id M) x z hz
  have eq (y : M) : (L y).1 = y := congrFun hL y
  let s : ∀ y, IntegralFiber A y := fun y => eq y ▸ (L y).2
  have he (y : M) : (⟨y,s y⟩ : IntegralCover A) = L y := by
    exact Sigma.ext (eq y).symm (eqRec_heq _ _)
  exact ⟨⟨_,(P202.LocalOrientation.sections n M A s).mp ((funext he).symm ▸ L.continuous)⟩⟩


lemma disk_contractible : ContractibleSpace (boundaryPair M D.body).sub := by
  let e := D.chart.homeomorphOfImageSubsetSource D.contains (show
    D.chart '' closedBall 0 1 = D.body from rfl)
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ)).contractibleSpace
    ⟨0,mem_closedBall_self zero_le_one⟩
  exact e.symm.contractibleSpace

def compareDisk (P : Pair.{0}) [ContractibleSpace P.sub] (k : ℤ) :
    relativeHomology ℤ ℤ P k ≅ reducedHomology ℤ ℤ P.space k := by
  let e := (P202.RelativeSingularChains.relative_versions_iso ℤ ℤ P).some
  have iso := P202.GoodPairQuotient.reduced_projection_isIso ℤ P
    (P202.PrismHomotopy.contractible ℤ ℤ P.sub) k
  exact ((HomologicalComplex.homologyFunctor _ _ k).mapIso e).symm ≪≫
    (asIso (HomologicalComplex.homologyMap (projection (reducedFunctor ℤ ℤ) P) k)).symm

def sphereComparison (hm : IsHomotopySphere n M) (k : ℤ) :
    relativeHomology ℤ ℤ (boundaryPair M D.body) k ≅
      reducedHomology ℤ ℤ (P202Specs.SpheresDisks.sphere n) k := by
  let e := hm.2.2.some
  let f : TopCat.of M ⟶ P202Specs.SpheresDisks.sphere n := TopCat.ofHom e.toFun
  let g : P202Specs.SpheresDisks.sphere n ⟶ TopCat.of M := TopCat.ofHom e.invFun
  have iso := (P202.PrismHomotopy.homologyIso ℤ ℤ f g e.left_inv.some e.right_inv.some k).2
  have := disk_contractible D
  exact compareDisk _ k ≪≫ asIso ((reducedHomologyFunctor ℤ ℤ k).map f)

lemma surj_of_generator {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℤ X] [Module ℤ Y]
    (f : X →ₗ[ℤ] Y) (u : X) (hg : IsGenerator ℤ (f u)) : Function.Surjective f := by
  intro y
  obtain ⟨r,hr⟩ := hg.2 y
  exact ⟨_,(f.map_smul r u).trans hr⟩

/-- The fundamental class factors through the disk pair and hits a local generator. -/
lemma generator_image (hn : 3 ≤ n) (hm : IsHomotopySphere n M)
    (A : Manifold n M) (x : M) (h : D.body ⊆ {y | y ≠ x}) :
    Function.Surjective ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (tripleProjection h)) := by
  obtain ⟨o⟩ := oriented hn hm A
  have : CompactSpace M := hm.2.1.1
  obtain ⟨a,ha,_⟩ := (P202.CompactOrientation.ordinaryFundamentalClass ℤ n M A o isCompact_univ).2
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let f : supportedPair M univ ⟶ boundaryPair M D.body :=
    ⟨𝟙 _, fun y hy => False.elim (hy (mem_univ y))⟩
  have eq : f ≫ tripleProjection h = pointMap (mem_univ x) := rfl
  let u := absoluteToSupported ℤ M n a
  have val : F.map (tripleProjection h) (F.map f u) = o.val x := by
    change (F.map f ≫ F.map (tripleProjection h)) u = _
    rw [← F.map_comp, eq]
    exact ha x (mem_univ x)
  exact surj_of_generator (F.map (tripleProjection h)).hom (F.map f u)
    (by rw [show (F.map (tripleProjection h)).hom (F.map f u) = o.val x from val]
        exact o.property.1 x)

lemma rank_one_iso {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y)
    (a : X ≃ₗ[ℤ] ℤ) (b : Y ≃ₗ[ℤ] ℤ) (hs : Function.Surjective f) : IsIso f := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have : IsNoetherian ℤ Y := isNoetherian_of_injective b.toLinearMap b.injective
  exact ⟨IsNoetherian.injective_of_surjective_of_injective
    (a.trans b.symm).toLinearMap f.hom (a.trans b.symm).injective hs,hs⟩

lemma zero_iso {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) (hx : IsZero X) (hy : IsZero Y) :
    IsIso f := ⟨⟨0, hx.eq_of_src _ _, hy.eq_of_src _ _⟩⟩

lemma localization (hn : 3 ≤ n) (hm : IsHomotopySphere n M)
    (A : Manifold n M) (x : M) (h : D.body ⊆ {y | y ≠ x}) (k : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ k).map (tripleProjection h)) := by
  by_cases hk : k < 0
  · exact zero_iso _ (P202.RelativeSingularChains.ordinary_negative ℤ ℤ
      (boundaryPair M D.body) k hk).2 (P202.RelativeSingularChains.ordinary_negative ℤ ℤ
      (localPair M x) k hk).2
  rw [← Int.toNat_of_nonneg (le_of_not_gt hk)]
  generalize k.toNat = j
  have l := P202.LocalOrientation.localHomology ℤ n M A x j
  have s := P202.SpheresDisks.sphereHomology ℤ ℤ n j
  let e := sphereComparison D hm j
  by_cases hj : j = n
  · subst j
    exact rank_one_iso _ (e.toLinearEquiv.trans (s.1 rfl).some)
      (l.1 rfl).some (generator_image D hn hm A x h)
  · exact zero_iso _ ((s.2 hj).of_iso e) (l.2 hj)

/-- Apply exactness to the triple consisting of the sphere, its puncture and the other disk. -/
theorem puncturedDisk : SinglePuncture := by
  intro n hn M hm D E hd
  have A : Manifold n M := hm.1 ▸ manifold hm.2.1
  have h : D.body ⊆ {y | y ≠ center E} := by
    intro y hy eq
    exact disjoint_left.mp hd hy (eq.symm ▸ interior_subset (inside E))
  let S := tripleSequence (ordinaryFunctor ℤ ℤ) h
  have hs : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact ℤ h)
  have hg : QuasiIso S.g := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact localization D hn hm A (center E) h k
  intro k
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.exactAt_iff_isZero_homology S.X₁ k).mp (hs.acyclic_X₁ hg k))

theorem boundaryAcyclic : statement := both puncturedDisk

end IndexGeometry.TOP08.Puncture.Homology
