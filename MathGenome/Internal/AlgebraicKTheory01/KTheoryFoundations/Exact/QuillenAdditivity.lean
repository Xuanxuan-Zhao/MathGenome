import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.AdditivityQuotientMark
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenAdditivity
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Homotopy.HSpaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology

universe u v

namespace KTheoryFoundations.QuillenAdditivity

open KTheoryFoundations.Topology
open ExtensionCategoryData

open private classifyingMap classifyingMap_id classifyingMap_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem classifyingContractible_of_adjunction {C D : Type u}
    [Category.{v} C] [Category.{v} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (hD : ContractibleSpace (classifyingSpace.obj (Cat.of D))) :
    ContractibleSpace (classifyingSpace.obj (Cat.of C)) := by
  let := hD
  obtain ⟨d, hd⟩ := id_nullhomotopic (classifyingSpace.obj (Cat.of D))
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨classifyingMap R d, ?_⟩
  have hu : (classifyingMap (𝟭 C)).Homotopic (classifyingMap (L ⋙ R)) :=
    classifyingNatTrans adj.unit
  rw [classifyingMap_id, classifyingMap_comp] at hu
  have H := (ContinuousMap.Homotopic.refl (classifyingMap R)).comp
    (hd.comp (ContinuousMap.Homotopic.refl (classifyingMap L)))
  exact hu.trans H

/-- Quillen's Theorem A applied to the two reflections of the marked comma category. -/
theorem endpointWeakEquivalence : Specs.C05.EndpointWeakEquivalence.{u} := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq
  apply QuillenA.costructuredArrowCriterion
  rintro ⟨⟨M⟩, ⟨N⟩⟩
  obtain ⟨_, ⟨h₁⟩⟩ := AdditivitySourceMark.source_reflection hT hQs hQq M N
  obtain ⟨_, ⟨h₂⟩⟩ := AdditivityQuotientMark.quotient_reflection hT hQs hQq M N
  obtain ⟨Z, _, ⟨hZ⟩⟩ := AdditivityQuotientMark.zero_extension_initial hT hQs hQq M N
  exact classifyingContractible_of_adjunction h₁ (classifyingContractible_of_adjunction h₂
    ((contractible_iff_id_nullhomotopic _).mpr ⟨classifyingVertex Z,
      classifyingInitialContraction hZ⟩))

theorem endpointClassifyingEquivalence : Specs.C05.EndpointClassifyingEquivalence.{u} := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq
  exact realizationWhitehead _ (endpointWeakEquivalence hT hQs hQq)

section CollaredCells

open P202.Cellular
open P202.Topology
open P202.Topology.HomotopyExtension
  (cylinderRetract rayScale cylinderRetract_fixed diskHomotopyExtension skeletonLT_zero mem_some_skeleton)
open P202.Topology.Collar
open Set

variable {X : Type u} [TopologicalSpace X] [CWStructure X]

private theorem cylinderRetract_outer (n : ℕ) (x : OuterDisk n) :
    (cylinderRetract n (x.1, 1)).1 = boundaryInclusion n (diskDirection n x) := by
  apply Subtype.ext
  change rayScale n (x.1, 1) • x.1.1 = ‖x.1.1‖⁻¹ • x.1.1
  congr 1
  change 2 / max (2 - (1 : ℝ)) (2 * ‖x.1.1‖) = ‖x.1.1‖⁻¹
  rw [max_eq_right (by linarith [x.2] : 2 - (1 : ℝ) ≤ 2 * ‖x.1.1‖)]
  field_simp [norm_ne_zero n x]

private abbrev SkeletonHomotopy (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ) :=
  {H : C(skeletonLT X n, C(Interval, X)) // ∀ x, H x 0 = x.1}

set_option maxHeartbeats 750000 in
private theorem collaredCellHomotopy {n : ℕ} (H : SkeletonHomotopy X n) (c : Cell X n) :
    ∃ G : C(Disk n, C(Interval, X)),
      (∀ x, G x 0 = characteristic X n c x) ∧
      (∀ z, G (boundaryInclusion n z) = H.val (attachingMap n c z)) ∧
      (∀ x : OuterDisk n, G x.val 1 = H.val (attachingMap n c (diskDirection n x)) 1) ∧
      (n = 0 → ∀ x t, G x t = characteristic X n c x) := by
  let f := characteristic X n c
  by_cases hn : n = 0
  · subst n
    have sphereEmpty (z : Sphere 0) : False := by
      have hz : ‖z.1‖ = 1 := norm_boundaryInclusion 0 z
      have hz0 : z.1 = 0 := Subsingleton.elim _ _
      simp [hz0] at hz
    exact ⟨(f.comp ContinuousMap.fst : C(Disk 0 × Interval, X)).curry,
      fun _ => rfl, fun z => (sphereEmpty z).elim, fun p => (sphereEmpty (diskDirection 0 p)).elim,
      fun _ _ _ => rfl⟩
  · let b : C(Sphere n × Interval, X) := (H.val.comp (attachingMap n c)).uncurry
    obtain ⟨K, hK₀, hKb⟩ := diskHomotopyExtension n f b
      (fun z => H.property (attachingMap n c z))
    let v : C(Disk n × Interval, Disk n × Interval) :=
      ((ContinuousMap.fst : C(Disk n × Interval, Disk n)).comp (cylinderRetract n)).prodMk
        ContinuousMap.snd
    refine ⟨(K.comp v).curry, ?_, ?_, ?_, fun h => (hn h).elim⟩
    · intro x
      have h : (cylinderRetract n (x, 0)).1 = x :=
        congrArg Prod.fst (cylinderRetract_fixed n (x, 0) (Or.inl rfl))
      change K ((cylinderRetract n (x, 0)).1, 0) = f x
      rw [h, hK₀]
    · intro z
      apply ContinuousMap.ext
      intro t
      have h : (cylinderRetract n (boundaryInclusion n z, t)).1 = boundaryInclusion n z :=
        congrArg Prod.fst (cylinderRetract_fixed n (boundaryInclusion n z, t)
          (Or.inr (norm_boundaryInclusion n z)))
      change K ((cylinderRetract n (boundaryInclusion n z, t)).1, t) = _
      rw [h, hKb]
      rfl
    · intro x
      change K ((cylinderRetract n (x.val, 1)).1, 1) = _
      rw [cylinderRetract_outer, hKb]
      rfl

private theorem extendCollaredStage {n : ℕ} (H : SkeletonHomotopy X n) :
    ∃ G : SkeletonHomotopy X (n + 1),
      (∀ x, G.val (oldSkeletonInclusion X n x) = H.val x) ∧
      (∀ (c : Cell X n) (x : OuterDisk n),
        G.val (diskToSkeleton X CWStructure.boundary_lands n c x.val) 1 =
          H.val (attachingMap n c (diskDirection n x)) 1) ∧
      (n = 0 → ∀ (c : Cell X n) (x : Disk n) t,
        G.val (diskToSkeleton X CWStructure.boundary_lands n c x) t = characteristic X n c x) := by
  choose g hg₀ hgb hgc hgz using collaredCellHomotopy H
  obtain ⟨F, ⟨hF₀, hF₁⟩, _⟩ := P202.Topology.attachmentPushout n H.val g hgb
  refine ⟨⟨F, ?_⟩, hF₀, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases p with y | ⟨c, y⟩
    · change F (oldSkeletonInclusion X n y) 0 = y.1
      rw [hF₀, H.property]
    · change F (diskToSkeleton X CWStructure.boundary_lands n c y) 0 = characteristic X n c y
      rw [hF₁, hg₀]
  · intro c x
    rw [hF₁, hgc]
  · intro h c x t
    rw [hF₁, hgz c h]

private theorem cwCollaredHomotopy :
    ∃ H : C(X × Interval, X), (∀ x, H (x, 0) = x) ∧
      (∀ (c : Cell X 0) (x : Disk 0) t, H (characteristic X 0 c x, t) = characteristic X 0 c x) ∧
      (∀ n (c : Cell X n) (x : OuterDisk n), H (characteristic X n c x.val, 1) =
        H (boundaryMap X n c (diskDirection n x), 1)) := by
  let absent (x : skeletonLT X 0) : False := by simpa [skeletonLT_zero] using x.property
  let first : SkeletonHomotopy X 0 :=
    ⟨⟨fun x => (absent x).elim, continuous_iff_continuousAt.mpr fun x => (absent x).elim⟩,
      fun x => (absent x).elim⟩
  let S : ∀ n, SkeletonHomotopy X n := Nat.rec first
    (fun _ H => (extendCollaredStage H).choose)
  have step (n : ℕ) (x : skeletonLT X n) :
      (S (n + 1)).val (oldSkeletonInclusion X n x) = (S n).val x :=
    (extendCollaredStage (S n)).choose_spec.1 x
  have compat (m n : ℕ) (hmn : m ≤ n) (x : skeletonLT X m) :
      (S n).val ⟨x.1, skeletonLT_mono hmn x.2⟩ = (S m).val x := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (step n ⟨x.1, skeletonLT_mono hmn x.2⟩).trans ih
  let k (x : X) := (mem_some_skeleton x).choose
  have hk (x : X) : x ∈ skeletonLT X (k x) := (mem_some_skeleton x).choose_spec
  let F (x : X) : C(Interval, X) := (S (k x)).val ⟨x, hk x⟩
  have hF (n : ℕ) (x : skeletonLT X n) : F x.1 = (S n).val x :=
    (compat (k x.1) (max (k x.1) n) (le_max_left _ _) ⟨x.1, hk x.1⟩).symm.trans
      (compat n (max (k x.1) n) (le_max_right _ _) x)
  have hcont : Continuous F := by
    apply (P202.Topology.continuityTest F).mpr
    intro n c
    exact ((S (n + 1)).val.continuous.comp (continuous_diskToSkeleton n c)).congr
      (fun x => (hF (n + 1) (diskToSkeleton X CWStructure.boundary_lands n c x)).symm)
  let H := (⟨F, hcont⟩ : C(X, C(Interval, X))).uncurry
  refine ⟨H, fun x => (S (k x)).property ⟨x, hk x⟩, ?_, ?_⟩
  · intro c x t
    change F (characteristic X 0 c x) t = _
    have he := hF 1 (diskToSkeleton X CWStructure.boundary_lands 0 c x)
    rw [show F (characteristic X 0 c x) = _ from he]
    exact (extendCollaredStage (S 0)).choose_spec.2.2 rfl c x t
  · intro n c x
    change F (characteristic X n c x.val) 1 = F (boundaryMap X n c (diskDirection n x)) 1
    have he := hF (n + 1) (diskToSkeleton X CWStructure.boundary_lands n c x.val)
    have hb := hF n (attachingMap n c (diskDirection n x))
    rw [show F (characteristic X n c x.val) = _ from he,
      show F (boundaryMap X n c (diskDirection n x)) = _ from hb]
    exact (extendCollaredStage (S n)).choose_spec.2.1 c x

private theorem openCell_openInSkeleton (n : ℕ) (c : Cell X n) :
    IsOpen ((Subtype.val : skeletonLT X (n + 1) → X) ⁻¹' openCell X n c) := by
  rw [← (CWStructure.attachment_quotient n).isCoinducing.isOpen_preimage]
  apply isOpen_sum_iff.mpr
  constructor
  · have he : (Sum.inl : skeletonLT X n → _) ⁻¹'
        ((attachmentProjection X CWStructure.boundary_lands n) ⁻¹'
          ((Subtype.val : skeletonLT X (n + 1) → X) ⁻¹' openCell X n c)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact openCell_not_mem_skeletonLT hx x.property
    rw [he]
    exact isOpen_empty
  · apply isOpen_sigma_iff.mpr
    intro d
    change IsOpen (characteristic X n d ⁻¹' openCell X n c)
    by_cases hd : d = c
    · subst d
      have he : characteristic X n c ⁻¹' openCell X n c = {x : Disk n | ‖x.1‖ < 1} := by
        ext x
        constructor
        · rintro ⟨y, h⟩
          obtain ⟨_, rfl⟩ := characteristic_interior_fiber y x h
          change ‖y.val‖ < 1
          simpa only [Metric.mem_ball, dist_zero_right] using y.property
        · intro hx
          change ‖x.val‖ < 1 at hx
          exact ⟨⟨x.1, by simpa only [Metric.mem_ball, dist_zero_right] using hx⟩, rfl⟩
      rw [he]
      exact isOpen_lt continuous_subtype_val.norm continuous_const
    · have he : characteristic X n d ⁻¹' openCell X n c = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨y, hy⟩
        exact hd (characteristic_interior_fiber y x hy).1.symm
      rw [he]
      exact isOpen_empty

private theorem cwExtendOpenAlongCollars (f : X → X)
    (hf : ∀ n (c : Cell X n) (x : OuterDisk n), f (characteristic X n c x.val) =
      f (boundaryMap X n c (diskDirection n x)))
    {n : ℕ} {W : Set (skeletonLT X n)} (hW : IsOpen W) {K : Set X}
    (hKW : ∀ x ∈ W, f x.val ∈ K) :
    ∃ U : Set X, IsOpen U ∧ (∀ x ∈ W, x.val ∈ U) ∧ MapsTo f U K := by
  let A : Subcomplex X := emptySubcomplex X
  have hA : A.carrier = ∅ := by simp [A, emptySubcomplex, Subcomplex.carrier]
  have hA' {m : ℕ} {V : Set (skeletonLT X m)} (x : skeletonLT X m) (hx : x.val ∈ A.carrier) :
      x ∈ V := by simp [hA] at hx
  let V : ∀ i, Set (skeletonLT X (n + i)) :=
    Nat.rec W (fun i V => neighborhoodAttachment A (n + i) V)
  have hV (i : ℕ) : IsOpen (V i) := by
    induction i with
    | zero => exact hW
    | succ i ih => exact isOpen_neighborhoodAttachment closureOpenCell A _ ih hA'
  have hVK (i : ℕ) (x : skeletonLT X (n + i)) (hx : x ∈ V i) : f x.val ∈ K := by
    induction i with
    | zero => exact hKW x hx
    | succ i ih =>
      obtain ⟨p, hp, rfl⟩ := hx
      rcases p with y | ⟨c, y⟩
      · exact ih y hp
      · change c ∈ A.cells (n + i) ∨ y ∈ diskCollar (n + i) _ at hp
        rcases hp with h | ⟨z, hz, rfl⟩
        · have : False := h
          exact this.elim
        · change f (characteristic X (n + i) c z.val) ∈ K
          rw [hf]
          exact ih (attachingMap (n + i) c (diskDirection (n + i) z)) hz
  have compat (i j : ℕ) (hij : i ≤ j) (x : skeletonLT X (n + i)) :
      (⟨x.1, skeletonLT_mono (Nat.add_le_add_left hij n) x.property⟩ :
        skeletonLT X (n + j)) ∈ V j ↔ x ∈ V i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hle ih =>
      exact (neighborhoodAttachment_restrict closureOpenCell A _ hA'
        ⟨x.1, skeletonLT_mono (Nat.add_le_add_left hle n) x.property⟩).trans ih
  let U : Set X := ⋃ i, Subtype.val '' V i
  refine ⟨U, ?_, ?_, ?_⟩
  · apply isOpen_of_skeletonLT
    intro m
    let j : skeletonLT X m → skeletonLT X (n + m) := fun x =>
      ⟨x.1, skeletonLT_mono (Nat.le_add_left m n) x.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have he : (Subtype.val : skeletonLT X m → X) ⁻¹' U = j ⁻¹' V m := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i, y, hy, hxy⟩ := mem_iUnion.mp hx
        change y.val = x.val at hxy
        let k := max i m
        have hi := (compat i k (le_max_left _ _) y).mpr hy
        apply (compat m k (le_max_right _ _) (j x)).mp
        exact (show (⟨y.1, _⟩ : skeletonLT X (n + k)) =
          ⟨(j x).1, _⟩ from Subtype.ext hxy) ▸ hi
      · intro hx
        exact mem_iUnion.mpr ⟨m, j x, hx, rfl⟩
    rw [he]
    exact (hV m).preimage hj
  · intro x hx
    exact mem_iUnion.mpr ⟨0, x, hx, rfl⟩
  · intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact hVK i y hy

/-- A CW complex has a self-map homotopic to the identity whose image is
locally contained in compact subspaces. The homotopy fixes the vertices. -/
private theorem cwLocallyCompactImage :
    ∃ f : C(X, X), ∃ H : (ContinuousMap.id X).Homotopy f,
      (∀ (c : Cell X 0) (x : Disk 0) t, H (t, characteristic X 0 c x) = characteristic X 0 c x) ∧
      ∀ x, ∃ U K : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ MapsTo f U K := by
  obtain ⟨G, hG₀, hGv, hGc⟩ := cwCollaredHomotopy (X := X)
  let f : C(X, X) :=
    ⟨fun x => G (x, 1), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨f, P202Specs.Topology.squareHomotopy _ _ G hG₀ (fun _ => rfl), hGv, ?_⟩
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n, c, hx⟩ := mem_iUnion₂.mp hx
  let W := (Subtype.val : skeletonLT X (n + 1) → X) ⁻¹' openCell X n c
  let K := range fun y : Disk n => f (characteristic X n c y)
  have hK : IsCompact K := isCompact_range (f.continuous.comp (characteristic X n c).continuous)
  have hWK (a : skeletonLT X (n + 1)) (ha : a ∈ W) : f a.1 ∈ K := by
    obtain ⟨z, hz⟩ := ha
    exact ⟨interiorInclusion n z, congrArg f hz⟩
  obtain ⟨U, hU, hWU, hUK⟩ :=
    cwExtendOpenAlongCollars f hGc (openCell_openInSkeleton n c) hWK
  obtain ⟨y, rfl⟩ := hx
  exact ⟨U, K, hU, hWU (diskToSkeleton X CWStructure.boundary_lands n c (interiorInclusion n y))
    (mem_range_self y), hK, hUK⟩

end CollaredCells

section ClassifyingProduct

open CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial
open P202Specs.Topology (PointedMap cubeMap CubeMap)

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- The nerve of the product is the product of the two nerves, degree by degree. -/
private def nerveProduct (C D : Type u) [SmallCategory C] [SmallCategory D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun a => (a ⋙ CategoryTheory.Prod.fst C D, a ⋙ CategoryTheory.Prod.snd C D)
      invFun := fun p => p.1.prod' p.2
      left_inv := fun _ => Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      right_inv := fun _ => rfl })
    (fun _ => rfl)

private theorem nerveProduct_fst :
    (nerveProduct C D).hom ≫ fst (nerve C) (nerve D) =
      nerveMap (CategoryTheory.Prod.fst C D) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem nerveProduct_snd :
    (nerveProduct C D).hom ≫ snd (nerve C) (nerve D) =
      nerveMap (CategoryTheory.Prod.snd C D) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private abbrev BC (C : Type u) [SmallCategory C] := classifyingSpace.obj (Cat.of C)

private def classifyingProduct (C D : Type u) [SmallCategory C] [SmallCategory D] :
    BC (C × D) ≃ₜ compactlyGeneratedProduct (BC C) (BC D) :=
  TopCat.homeoOfIso (realization.mapIso (nerveProduct C D) ≪≫
    (realizationProduct (nerve C) (nerve D)).choose)

private theorem classifyingProduct_apply (a : BC (C × D)) :
    classifyingProduct C D a =
      (classifyingMap (CategoryTheory.Prod.fst C D) a,
        classifyingMap (CategoryTheory.Prod.snd C D) a) := by
  change (realizationProduct _ _).choose.hom (realization.map (nerveProduct C D).hom a) = _
  rw [(realizationProduct (nerve C) (nerve D)).choose_spec]
  change (realization.map (fst (nerve C) (nerve D)) (realization.map (nerveProduct C D).hom a),
    realization.map (snd (nerve C) (nerve D)) (realization.map (nerveProduct C D).hom a)) = _
  apply Prod.ext
  · change ((realization.map (nerveProduct C D).hom) ≫
      realization.map (fst (nerve C) (nerve D))) a = _
    rw [← Functor.map_comp, nerveProduct_fst]
    rfl
  · change ((realization.map (nerveProduct C D).hom) ≫
      realization.map (snd (nerve C) (nerve D))) a = _
    rw [← Functor.map_comp, nerveProduct_snd]
    rfl

private theorem classifyingProjections_injective (c : C) (d : D) (n : ℕ) :
    Function.Injective fun a : PiSucc n (classifyingVertex (c, d)) =>
      (piSuccMap n (basedClassifyingMap (CategoryTheory.Prod.fst C D) (c, d)) a,
        piSuccMap n (basedClassifyingMap (CategoryTheory.Prod.snd C D) (c, d)) a) := by
  let x := classifyingVertex (c, d)
  let f := basedClassifyingMap (CategoryTheory.Prod.fst C D) (c, d)
  let g := basedClassifyingMap (CategoryTheory.Prod.snd C D) (c, d)
  let e := classifyingProduct C D
  have he (z : BC (C × D)) : e z = (f.map z, g.map z) := classifyingProduct_apply z
  intro a b h
  induction a using Quotient.inductionOn with | _ p =>
  induction b using Quotient.inductionOn with | _ q =>
  obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap f p) (cubeMap f q) :=
    Quotient.exact (congrArg Prod.fst h)
  obtain ⟨J⟩ : GenLoop.Homotopic (cubeMap g p) (cubeMap g q) :=
    Quotient.exact (congrArg Prod.snd h)
  let K := ULift.{u} (unitInterval × (Fin (n + 1) → unitInterval))
  have hc : Continuous[_, (compactlyGeneratedProduct (BC C) (BC D)).str]
      (fun t : K => (H t.down, J t.down)) :=
    (compactlyGeneratedProductContinuity (TopCat.of K) _ _ _).mpr
      ⟨H.continuous.comp continuous_uliftDown, J.continuous.comp continuous_uliftDown⟩
  have HJ : Continuous[_, (compactlyGeneratedProduct (BC C) (BC D)).str]
      (fun t : unitInterval × (Fin (n + 1) → unitInterval) => (H t, J t)) :=
    hc.comp continuous_uliftUp
  apply Quotient.sound
  refine ⟨{
    toFun := fun t => e.symm (H t, J t)
    continuous_toFun := e.symm.continuous.comp HJ
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply e.injective
    exact (e.apply_symm_apply _).trans (by rw [H.apply_zero, J.apply_zero, he]; rfl)
  · intro t
    apply e.injective
    exact (e.apply_symm_apply _).trans (by rw [H.apply_one, J.apply_one, he]; rfl)
  · intro s t ht
    apply e.injective
    exact (e.apply_symm_apply _).trans (by rw [H.eq_fst _ ht, J.eq_fst _ ht, he]; rfl)

open P202.Cellular (characteristic CWStructure Disk Interval)
open Set

private theorem continuous_compactProductMap {X Y K : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : K → X} {g : K → Y}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (Y := compactlyGeneratedProduct (TopCat.of X) (TopCat.of Y)) (fun a => (f a, g a)) :=
  (compactlyGeneratedProductContinuity (TopCat.of K) (TopCat.of X) (TopCat.of Y)
    (fun a => (f a, g a))).mpr ⟨hf, hg⟩

private theorem continuous_locallyCompactProductMap {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {f : C(X, X)} {g : C(Y, Y)}
    (hf : ∀ x, ∃ U K : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ MapsTo f U K)
    (hg : ∀ y, ∃ V L : Set Y, IsOpen V ∧ y ∈ V ∧ IsCompact L ∧ MapsTo g V L) :
    Continuous (Y := compactlyGeneratedProduct (TopCat.of X) (TopCat.of Y))
      (fun z : X × Y => (f z.1, g z.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U, K, hU, hx, hK, hfK⟩ := hf z.1
  obtain ⟨V, L, hV, hy, hL, hgL⟩ := hg z.2
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let F : U ×ˢ V → K × L := fun w => (⟨f w.val.1, hfK w.property.1⟩, ⟨g w.val.2, hgL w.property.2⟩)
  have hF : Continuous F :=
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((g.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have hKL : Continuous (Y := compactlyGeneratedProduct (TopCat.of X) (TopCat.of Y))
      (fun p : K × L => (p.1.val, p.2.val)) :=
    continuous_compactProductMap (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  have hOn : @ContinuousOn (X × Y) (compactlyGeneratedProduct (TopCat.of X) (TopCat.of Y))
      _ _ (fun z => (f z.1, g z.2)) (U ×ˢ V) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hKL.comp hF
  exact hOn.continuousAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)

open private realizationOpenCell_eq realizationChart_zero
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem classifyingVertex_isZeroCell (c : C) :
    letI : CWStructure (BC C) := realizationCWStructure (nerve C)
    ∃ (a : P202.Cellular.Cell (BC C) 0) (w : Disk 0),
      characteristic (BC C) 0 a w = classifyingVertex c := by
  let X := nerve C
  let : CWStructure (BC C) := realizationCWStructure X
  let v : X _⦋0⦌ := nerveEquiv.symm c
  let a : X.nonDegenerate 0 := ⟨v, by simp⟩
  have h : vertex v ∈ P202.Cellular.openCell (BC C) 0 a := by
    refine (realizationOpenCell_eq X 0 a _).mpr ⟨Convexity.StdSimplex.single 0, ?_,
      realizationChart_zero v _⟩
    intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hj]
    simp
  obtain ⟨w, hw⟩ := h
  exact ⟨a, P202.Cellular.interiorInclusion 0 w, hw⟩

private theorem classifyingLocallyCompactImage (c : C) :
    ∃ f : C(BC C, BC C), ∃ H : (ContinuousMap.id (BC C)).Homotopy f,
      (∀ t, H (t, classifyingVertex c) = classifyingVertex c) ∧
      ∀ x, ∃ U K : Set (BC C), IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ MapsTo f U K := by
  let : CWStructure (BC C) := realizationCWStructure (nerve C)
  obtain ⟨f, H, hHv, hloc⟩ := cwLocallyCompactImage (X := BC C)
  obtain ⟨a, x, hx⟩ := classifyingVertex_isZeroCell c
  exact ⟨f, H, fun t => by rw [← hx, hHv], hloc⟩

open P202Specs.Topology (squareHomotopy)

private theorem classifyingProductBased (c : C) (d : D) :
    ∃ h : BasedHomotopyEquiv (classifyingVertex (c,d)) (classifyingVertex c, classifyingVertex d),
      h.forward.map = (classifyingMap (CategoryTheory.Prod.fst C D)).prodMk
        (classifyingMap (CategoryTheory.Prod.snd C D)) := by
  let f := basedClassifyingMap (CategoryTheory.Prod.fst C D) (c,d)
  let g := basedClassifyingMap (CategoryTheory.Prod.snd C D) (c,d)
  let F : BasedMap (classifyingVertex (c,d)) (classifyingVertex c, classifyingVertex d) :=
    ⟨f.map.prodMk g.map, Prod.ext f.point g.point⟩
  let e := classifyingProduct C D
  have he (x : BC (C × D)) : e x = F.map x := classifyingProduct_apply x
  let : T2Space (BC C) := (realizationCWStructure (nerve C)).hausdorff
  let : T2Space (BC D) := (realizationCWStructure (nerve D)).hausdorff
  obtain ⟨r, Hr, hHr, hr⟩ := classifyingLocallyCompactImage c
  obtain ⟨s, Hs, hHs, hs⟩ := classifyingLocallyCompactImage d
  let G : BasedMap (classifyingVertex c, classifyingVertex d) (classifyingVertex (c,d)) :=
    ⟨⟨fun z => e.symm (r z.1, s z.2),
        e.symm.continuous.comp (continuous_locallyCompactProductMap hr hs)⟩, by
      apply e.injective
      exact (e.apply_symm_apply _).trans (Prod.ext
        ((Hr.apply_one _).symm.trans (hHr 1))
        ((Hs.apply_one _).symm.trans (hHs 1)) |>.trans
        ((he _).trans F.point).symm)⟩
  refine ⟨⟨F, G, ?_, ?_⟩, rfl⟩
  · let : CWStructure (BC (C × D)) := realizationCWStructure (nerve (C × D))
    let H (p : BC (C × D) × Interval) : compactlyGeneratedProduct (BC C) (BC D) :=
      (Hr (p.2, f.map p.1), Hs (p.2, g.map p.1))
    have hH : Continuous (Y := compactlyGeneratedProduct (BC C) (BC D))
        H := by
      apply (P202.Topology.homotopyContinuityTest H).mpr
      intro n a
      let M := ULift.{u} (Disk n × Interval)
      let χ : C(Disk n, BC (C × D)) := characteristic (BC (C × D)) n a
      have hr' : Continuous (fun p : M => Hr (p.down.2, f.map (χ p.down.1))) :=
        Hr.continuous.comp ((continuous_snd.comp continuous_uliftDown).prodMk
          (f.map.continuous.comp (χ.continuous.comp (continuous_fst.comp continuous_uliftDown))))
      have hs' : Continuous (fun p : M => Hs (p.down.2, g.map (χ p.down.1))) :=
        Hs.continuous.comp ((continuous_snd.comp continuous_uliftDown).prodMk
          (g.map.continuous.comp (χ.continuous.comp (continuous_fst.comp continuous_uliftDown))))
      exact (continuous_compactProductMap hr' hs').comp continuous_uliftUp
    let J : C(BC (C × D) × Interval, BC (C × D)) :=
      ⟨fun z => e.symm (H z), e.symm.continuous.comp hH⟩
    have hj₀ (x : BC (C × D)) : J (x, 0) = x := by
      apply e.injective
      exact (e.apply_symm_apply _).trans ((Prod.ext (Hr.apply_zero _) (Hs.apply_zero _)).trans
        (he x).symm)
    have hj₁ (x : BC (C × D)) : J (x, 1) = (G.comp F).map x :=
      congrArg e.symm (Prod.ext (Hr.apply_one _) (Hs.apply_one _))
    refine (show (ContinuousMap.id _).HomotopyRel (G.comp F).map {classifyingVertex (c,d)} from
      ⟨squareHomotopy _ _ J hj₀ hj₁, ?_⟩).symm
    intro t x hx
    obtain rfl : x = classifyingVertex (c,d) := hx
    apply e.injective
    exact (e.apply_symm_apply _).trans (Prod.ext
      ((congrArg (fun z => Hr (t,z)) f.point).trans (hHr t))
      ((congrArg (fun z => Hs (t,z)) g.point).trans (hHs t)) |>.trans
      ((he _).trans F.point).symm)
  · refine (show (ContinuousMap.id _).HomotopyRel (F.comp G).map
      {(classifyingVertex c, classifyingVertex d)} from
      ⟨(Hr.prodMap Hs).cast rfl ?_, ?_⟩).symm
    · apply ContinuousMap.ext
      intro z
      exact ((he (G.map z)).symm.trans (e.apply_symm_apply _)).symm
    · intro t z hz
      obtain rfl : z = (classifyingVertex c, classifyingVertex d) := hz
      exact Prod.ext (hHr t) (hHs t)

end ClassifyingProduct

section EndpointGroups

open QuillenKSpace P202Specs.Topology.PointedMap
open private weak_of_homotopic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private qZero pointedQFunctor_zero basedMap_ext piSuccMap_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} [HasFiniteBiproducts (Extensions A)]
  {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))

private def pointedEndpoints (hs : T.IsExactFunctor A (source A))
    (hq : T.IsExactFunctor A (quotient A)) :=
  (pointedQFunctor hs).prod' (pointedQFunctor hq)

private def basedEndpoints :
    BasedMap (zeroVertex T) (classifyingVertex (qZero A, qZero A)) :=
  let F := pointedEndpoints hs hq
  let b := basedClassifyingMap F (qZero T)
  ⟨b.map, b.point.trans (congrArg classifyingVertex
    (Prod.ext (pointedQFunctor_zero hs) (pointedQFunctor_zero hq)))⟩

include hT in
private theorem basedEndpoints_weak :
    IsWeakEquivalence (basedEndpoints hs hq).map := by
  apply weak_of_homotopic (classifyingNatTrans
    (NatTrans.prod' (pointedQIso hs).hom (pointedQIso hq).hom))
  exact endpointWeakEquivalence hT (QuillenCategory.induced_map hs)
    (QuillenCategory.induced_map hq)

include hT in
private theorem endpointGroups_injective (n : ℕ) :
    Function.Injective (fun a : KGroup T n => (groupMap hs n a, groupMap hq n a)) := by
  let f := basedEndpoints hs hq
  let g := basedClassifyingMap (CategoryTheory.Prod.fst (QuillenCategory A)
    (QuillenCategory A)) (qZero A, qZero A)
  let j := basedClassifyingMap (CategoryTheory.Prod.snd (QuillenCategory A)
    (QuillenCategory A)) (qZero A, qZero A)
  have hgf : g.comp f = bqMap hs := by
    apply basedMap_ext
    exact (classifyingMap_comp (pointedEndpoints hs hq) _).symm
  have hjf : j.comp f = bqMap hq := by
    apply basedMap_ext
    exact (classifyingMap_comp (pointedEndpoints hs hq) _).symm
  have hf : Function.Injective (piSuccMap n f) :=
    have aux {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
        {x : X} {y : Y} (b : BasedMap x y) (hb : IsWeakEquivalence b.map) :
        Function.Injective (piSuccMap n b) := by
      rcases b with ⟨b, h⟩
      subst y
      exact (hb.2 n x).1
    aux f (basedEndpoints_weak hT hs hq)
  intro a b hab
  apply hf
  apply classifyingProjections_injective (qZero A) (qZero A) n
  refine Prod.ext ?_ ?_
  · change ((piSuccMap n g).comp (piSuccMap n f)) a =
      ((piSuccMap n g).comp (piSuccMap n f)) b
    rw [← piSuccMap_comp f g, hgf]
    exact congrArg Prod.fst hab
  · change ((piSuccMap n j).comp (piSuccMap n f)) a =
      ((piSuccMap n j).comp (piSuccMap n f)) b
    rw [← piSuccMap_comp f j, hjf]
    exact congrArg Prod.snd hab

end EndpointGroups

section RealizedSection

open P202.Cellular
open P202.Topology
open P202Specs.Topology (squareHomotopy subspaceInclusion IsWeakHomotopyEquivalenceInclusion)

open private weak_of_retraction from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

/-- A realized simplicial section whose composite is homotopic to the identity
admits that homotopy relative to the image of the section. -/
private theorem realizedSection_rel {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (r : C(realization.obj Y, realization.obj X))
    (hr : r.comp (realization.map i).hom = ContinuousMap.id _)
    (H : ((realization.map i).hom.comp r).Homotopic (ContinuousMap.id _)) :
    ((realization.map i).hom.comp r).HomotopicRel (ContinuousMap.id _)
      (Set.range (realization.map i)) := by
  let := realizationCWStructure Y
  let j := (realization.map i).hom
  let U := SSet.Subcomplex.range i
  let A := realizationCWSubcomplex U
  have hf : realization.map (SSet.Subcomplex.toRange i) ≫ realization.map U.ι = realization.map i :=
    (Functor.map_comp realization _ _).symm
  have hA : A.carrier = Set.range (realization.map i) := by
    rw [realizationCWSubcomplex_carrier]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      let e := TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange i)))
      refine ⟨e.symm x, ?_⟩
      exact (congrArg (fun f => f (e.symm x)) hf.symm).trans
        (congrArg (realization.map U.ι) (e.apply_symm_apply x))
    · rintro _ ⟨x, rfl⟩
      exact ⟨realization.map (SSet.Subcomplex.toRange i) x, congrArg (fun f => f x) hf⟩
  let l : C(A, realization.obj Y) := subspaceInclusion A.carrier
  let rA : C(realization.obj Y, A) :=
    ⟨fun y => ⟨j (r y), hA.symm ▸ Set.mem_range_self (r y)⟩,
      (j.continuous.comp r.continuous).subtype_mk _⟩
  have hjr (y : realization.obj Y) (hy : y ∈ A.carrier) : j (r y) = y := by
    rw [hA] at hy
    obtain ⟨x, rfl⟩ := hy
    exact congrArg j (DFunLike.congr_fun hr x)
  have hlrA : rA.comp l = ContinuousMap.id A := by
    ext a
    exact hjr a.val a.property
  have hrA := weak_of_retraction hlrA H
  have hweak : IsWeakHomotopyEquivalenceInclusion A.carrier := by
    apply weakHomotopyEquivalence_of_comp l rA ((whiteheadCompatibility _).mp hrA)
    rw [hlrA]
    exact homeomorph_weakHomotopyEquivalence (Homeomorph.refl A)
  obtain ⟨s, G, _, hG₀, hG₁, hGA⟩ := whiteheadSubcomplexRetraction A hweak
  let G' : (ContinuousMap.id (realization.obj Y)).HomotopyRel (l.comp s) A.carrier :=
    { toHomotopy := squareHomotopy _ _ G hG₀ hG₁
      prop' := fun t y hy => hGA ⟨y, hy⟩ t }
  have h : (j.comp r).comp (l.comp s) = l.comp s := by
    ext y
    exact hjr (s y).val (s y).property
  rw [← hA]
  exact ⟨((G'.compContinuousMap (j.comp r)).cast (ContinuousMap.comp_id _) h).trans G'.symm⟩

private theorem mono_nerveMap_of_injective {C D : Type u}
    [SmallCategory C] [SmallCategory D] (F : C ⥤ D) [F.Faithful]
    (h : Function.Injective F.obj) : Mono (nerveMap F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Δ
  apply (mono_iff_injective _).mpr
  intro a b hab
  change (Fin (Δ.unop.len + 1) ⥤ C) at a b
  change a ⋙ F = b ⋙ F at hab
  have ho (x) : a.obj x = b.obj x := h (congrArg (fun J => J.obj x) hab)
  apply Functor.hext ho
  intro x y f
  have hf := Functor.congr_hom hab f
  have hf' : F.map (a.map f) = F.map (eqToHom (ho x) ≫ b.map f ≫ eqToHom (ho y).symm) := by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact hf
  exact (conj_eqToHom_iff_heq _ _ (ho x) (ho y)).mp (F.map_injective hf')

end RealizedSection

section PointedComparison

open P202Specs.Topology (PointedMap HasHomotopyInverse)
open private loopHomotopy loopMap_comp loopMap_id basedMap_ext
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

private theorem loopOfBasedEquivalence {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (e : BasedHomotopyEquiv x y) :
    HasHomotopyInverse (loopMap e.forward).map := by
  refine ⟨(loopMap e.backward).map, ?_, ?_⟩
  · exact ⟨((loopHomotopy e.left).cast (loopMap_comp e.forward e.backward) (loopMap_id x)).toHomotopy⟩
  · exact ⟨((loopHomotopy e.right).cast (loopMap_comp e.backward e.forward) (loopMap_id y)).toHomotopy⟩

private def ordinaryLoopProduct {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : Loops (x, y) ≃ₜ Loops x × Loops y where
  toFun p := ((loopMap (⟨ContinuousMap.fst, rfl⟩ : BasedMap (x, y) x)).map p,
    (loopMap (⟨ContinuousMap.snd, rfl⟩ : BasedMap (x, y) y)).map p)
  invFun p := p.1.prod p.2
  left_inv _ := Path.ext (funext fun _ => rfl)
  right_inv _ := Prod.ext (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun _ => rfl))
  continuous_toFun :=
    (loopMap (⟨ContinuousMap.fst, rfl⟩ : BasedMap (x, y) x)).map.continuous.prodMk
      (loopMap (⟨ContinuousMap.snd, rfl⟩ : BasedMap (x, y) y)).map.continuous
  continuous_invFun := Path.continuous_uncurry_iff.mp
    ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private theorem loopsOfClassifyingProduct {C D : Type u} [SmallCategory C] [SmallCategory D]
    (c : C) (d : D) :
    HasHomotopyInverse
      ((loopMap (basedClassifyingMap (CategoryTheory.Prod.fst C D) (c, d))).map.prodMk
        (loopMap (basedClassifyingMap (CategoryTheory.Prod.snd C D) (c, d))).map) := by
  obtain ⟨e, he⟩ := classifyingProductBased c d
  let p := ordinaryLoopProduct (classifyingVertex c) (classifyingVertex d)
  let P : C(Loops (classifyingVertex c, classifyingVertex d),
      Loops (classifyingVertex c) × Loops (classifyingVertex d)) := ⟨p, p.continuous⟩
  have hp : P.comp (loopMap e.forward).map =
      ((loopMap (basedClassifyingMap (CategoryTheory.Prod.fst C D) (c, d))).map.prodMk
        (loopMap (basedClassifyingMap (CategoryTheory.Prod.snd C D) (c, d))).map) := by
    apply ContinuousMap.ext
    intro a
    apply Prod.ext
    · apply Path.ext
      funext t
      exact congrArg Prod.fst (DFunLike.congr_fun he (a t))
    · apply Path.ext
      funext t
      exact congrArg Prod.snd (DFunLike.congr_fun he (a t))
  rw [← hp]
  exact P202.Topology.homotopyInverse_comp _ _ (loopOfBasedEquivalence e)
    (P202.Topology.homeomorph_hasHomotopyInverse p)

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private theorem isIso_nerveMap_of_bijective (F : C ⥤ D) [F.Full] [F.Faithful]
    (hb : Function.Bijective F.obj) : IsIso (nerveMap F) := by
  let : Mono (nerveMap F) := mono_nerveMap_of_injective F hb.1
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  refine ⟨(mono_iff_injective _).mp inferInstance, ?_⟩
  intro a
  change Fin (Δ.unop.len + 1) ⥤ D at a
  let e := Equiv.ofBijective F.obj hb
  let X (j : Fin (Δ.unop.len + 1)) := e.symm (a.obj j)
  have hX (j) : F.obj (X j) = a.obj j := e.apply_symm_apply (a.obj j)
  let G : Fin (Δ.unop.len + 1) ⥤ C :=
    { obj := X
      map := fun {i j} f => F.preimage (eqToHom (hX i) ≫ a.map f ≫ eqToHom (hX j).symm)
      map_id := by intro i; apply F.map_injective; simp
      map_comp := by intro i j k f g; apply F.map_injective; simp }
  refine ⟨G, ?_⟩
  change G ⋙ F = a
  refine CategoryTheory.Functor.ext hX ?_
  intro i j f
  exact F.map_preimage _

private theorem loopOfClassifyingIso (F : C ⥤ D) [F.Full] [F.Faithful]
    (hb : Function.Bijective F.obj) (c : C) :
    HasHomotopyInverse (loopMap (basedClassifyingMap F c)).map := by
  let : IsIso (nerveMap F) := isIso_nerveMap_of_bijective F hb
  let p := TopCat.homeoOfIso (realization.mapIso (asIso (nerveMap F)))
  let f := basedClassifyingMap F c
  let g : BasedMap (classifyingVertex (F.obj c)) (classifyingVertex c) :=
    ⟨⟨p.symm, p.symm.continuous⟩, (congrArg p.symm f.point).symm.trans (p.symm_apply_apply _)⟩
  have hg : (g.comp f).map = ContinuousMap.id _ :=
    ContinuousMap.ext (fun x => p.symm_apply_apply x)
  have hf : (f.comp g).map = ContinuousMap.id _ :=
    ContinuousMap.ext (fun x => p.apply_symm_apply x)
  have hleft : (g.comp f).BasedHomotopy (PointedMap.id _) := by
    change (g.comp f).map.HomotopyRel _ _
    rw [hg]
    exact ContinuousMap.HomotopyRel.refl _ _
  have hright : (f.comp g).BasedHomotopy (PointedMap.id _) := by
    change (f.comp g).map.HomotopyRel _ _
    rw [hf]
    exact ContinuousMap.HomotopyRel.refl _ _
  exact loopOfBasedEquivalence ⟨f, g, hleft, hright⟩

private def atVertex (F : C ⥤ D) {c : C} {d : D} (h : F.obj c = d) :
    BasedMap (classifyingVertex c) (classifyingVertex d) :=
  ⟨classifyingMap F, (basedClassifyingMap F c).point.trans (congrArg classifyingVertex h)⟩

private theorem loopsOfNatIso {F G : C ⥤ D} (α : F ≅ G) {c : C} {d : D}
    [Subsingleton (d ⟶ d)] (hF : F.obj c = d) (hG : G.obj c = d) :
    (loopMap (atVertex F hF)).map.Homotopic (loopMap (atVertex G hG)).map := by
  have ht : eqToHom hF.symm ≫ α.hom.app c ≫ eqToHom hG = 𝟙 d := Subsingleton.elim _ _
  have he := ((comp_eqToHom_heq _ _).symm.trans
    (eqToHom_comp_heq _ _).symm).trans (heq_of_eq ht)
  refine ⟨(loopHomotopy (f := atVertex F hF) (g := atVertex G hG)
    { toHomotopy := QuillenKSpace.classifyingIsoHomotopy α
      prop' := ?_ }).toHomotopy⟩
  intro t z hz
  obtain rfl : z = classifyingVertex c := hz
  exact (QuillenKSpace.classifyingIsoHomotopy_fixed α c d hF hG he t).trans
    (atVertex F hF).point.symm

open scoped Classical in
private def swapIso {a b : C} (e : a ≅ b) (c : C) : c ≅ Equiv.swap a b c := by
  by_cases h : c = a
  · subst c
    exact e ≪≫ eqToIso (Equiv.swap_apply_left _ _).symm
  by_cases h' : c = b
  · subst c
    exact e.symm ≪≫ eqToIso (Equiv.swap_apply_right _ _).symm
  exact eqToIso (Equiv.swap_apply_of_ne_of_ne h h').symm

open scoped Classical in
private def swapObjects {a b : C} (e : a ≅ b) : C ⥤ C where
  obj := Equiv.swap a b
  map {x y} f := (swapIso e x).inv ≫ f ≫ (swapIso e y).hom
  map_id x := by simp
  map_comp f g := by simp

private def swapObjectsIso {a b : C} (e : a ≅ b) : 𝟭 C ≅ swapObjects e :=
  NatIso.ofComponents (swapIso e) (by intro x y f; simp [swapObjects])

private theorem swapObjects_at {a b : C} (e : a ≅ b) : (swapObjects e).obj a = b := by
  classical
  exact Equiv.swap_apply_left a b

private theorem swapObjects_bijective {a b : C} (e : a ≅ b) :
    Function.Bijective (swapObjects e).obj := by
  classical
  exact (Equiv.swap a b).bijective

end PointedComparison

section SplitComparison

open QuillenCategory

open private exact_id exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} {P : ExactStructure (E × E)}
  (hP : ∀ S, P.IsConflation S ↔ productConflation A S)

include hP in
private theorem fst_exact : P.IsExactFunctor A (CategoryTheory.Prod.fst E E) :=
  ⟨inferInstance, fun {_} h => ((hP _).mp h).1⟩

include hP in
private theorem snd_exact : P.IsExactFunctor A (CategoryTheory.Prod.snd E E) :=
  ⟨inferInstance, fun {_} h => ((hP _).mp h).2⟩

private def pairQ :
    QuillenCategory P ⥤ QuillenCategory A × QuillenCategory A :=
  (map (fst_exact hP)).prod' (map (snd_exact hP))

include hP in
private theorem pair_epi {X Y : E × E} {p : X ⟶ Y}
    (h₁ : A.AdmissibleEpi p.1) (h₂ : A.AdmissibleEpi p.2) :
    P.AdmissibleEpi p := by
  obtain ⟨K₁, i₁, w₁, H₁⟩ := h₁
  obtain ⟨K₂, i₂, w₂, H₂⟩ := h₂
  have w : ((i₁, i₂) : (K₁, K₂) ⟶ X) ≫ p = 0 := by
    exact Prod.ext w₁ w₂
  exact ⟨(K₁, K₂), (i₁, i₂), w, (hP _).mpr ⟨H₁, H₂⟩⟩

include hP in
private theorem pair_mono {X Y : E × E} {i : X ⟶ Y}
    (h₁ : A.AdmissibleMono i.1) (h₂ : A.AdmissibleMono i.2) :
    P.AdmissibleMono i := by
  obtain ⟨Z₁, p₁, w₁, H₁⟩ := h₁
  obtain ⟨Z₂, p₂, w₂, H₂⟩ := h₂
  have w : i ≫ ((p₁, p₂) : Y ⟶ (Z₁, Z₂)) = 0 := by
    exact Prod.ext w₁ w₂
  exact ⟨(Z₁, Z₂), (p₁, p₂), w, (hP _).mpr ⟨H₁, H₂⟩⟩

private theorem pairQ_isEquivalence : (pairQ hP).IsEquivalence := by
  constructor
  · constructor
    intro X Y f g h
    obtain ⟨S, rfl⟩ := exists_span f
    obtain ⟨R, rfl⟩ := exists_span g
    have h₁ : ofSpan (mapSpan (fst_exact hP) S) = ofSpan (mapSpan (fst_exact hP) R) :=
      congrArg Prod.fst h
    have h₂ : ofSpan (mapSpan (snd_exact hP) S) = ofSpan (mapSpan (snd_exact hP) R) :=
      congrArg Prod.snd h
    obtain ⟨e₁, l₁, r₁⟩ := ofSpan_eq_iff.mp h₁
    obtain ⟨e₂, l₂, r₂⟩ := ofSpan_eq_iff.mp h₂
    exact ofSpan_eq_iff.mpr ⟨e₁.prod e₂, Prod.ext l₁ l₂, Prod.ext r₁ r₂⟩
  · constructor
    intro X Y f
    obtain ⟨S, hs⟩ := exists_span f.1
    obtain ⟨R, hr⟩ := exists_span f.2
    let V : Span P X.obj Y.obj :=
      ⟨(S.apex, R.apex), (S.l, R.l), (S.r, R.r),
        pair_epi hP S.wl R.wl, pair_mono hP S.wr R.wr⟩
    exact ⟨ofSpan V, Prod.ext hs hr⟩
  · apply Functor.essSurj_of_surj
    rintro ⟨⟨X⟩, ⟨Y⟩⟩
    exact ⟨⟨(X, Y)⟩, rfl⟩

private def productQEquivalence :
    QuillenCategory P ≌ QuillenCategory A × QuillenCategory A :=
  letI := pairQ_isEquivalence hP
  (pairQ hP).asEquivalence

variable [HasFiniteBiproducts (Extensions A)] {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))
  (he : T.IsExactFunctor P (endpoints A)) (hj : P.IsExactFunctor T (split A))

private theorem endpointQ_factorization :
    map he ⋙ pairQ hP = (map hs).prod' (map hq) := by
  have hs' := map_comp he (fst_exact hP) hs
  have hq' := map_comp he (snd_exact hP) hq
  exact (congrArg₂ Functor.prod' hs' hq').symm

private theorem splitQ_section (hJ : split A ⋙ endpoints A = 𝟭 (E × E)) :
    map hj ⋙ map he = 𝟭 (QuillenCategory P) := by
  refine (map_comp hj he (exact_comp hj he)).symm.trans ?_
  generalize exact_comp hj he = h
  revert h
  rw [hJ]
  exact map_id

include hT he in
private theorem splitClassifyingInverse (hJ : split A ⋙ endpoints A = 𝟭 (E × E)) :
    let F := classifyingMap ((map hs).prod' (map hq))
    let G := classifyingMap ((productQEquivalence hP).inverse ⋙ map hj)
    (G.comp F).Homotopic (ContinuousMap.id _) ∧
      (F.comp G).Homotopic (ContinuousMap.id _) := by
  let e := productQEquivalence hP
  let F := classifyingMap ((map hs).prod' (map hq))
  let G := classifyingMap (e.inverse ⋙ map hj)
  have hright : (F.comp G).Homotopic (ContinuousMap.id _) := by
    have fac := endpointQ_factorization hP hs hq he
    have hFG : (e.inverse ⋙ map hj) ⋙ (map hs).prod' (map hq) = e.inverse ⋙ e.functor := by
      rw [← fac, ← Functor.assoc, Functor.assoc e.inverse (map hj) (map he),
        splitQ_section he hj hJ]
      rfl
    have H := classifyingNatTrans ((eqToIso hFG).hom ≫ e.counitIso.hom)
    change (classifyingMap ((e.inverse ⋙ map hj) ⋙ (map hs).prod' (map hq))).Homotopic
      (classifyingMap (𝟭 (QuillenCategory A × QuillenCategory A))) at H
    rw [classifyingMap_id, classifyingMap_comp] at H
    exact H
  obtain ⟨R, hRF, _⟩ := endpointClassifyingEquivalence hT (induced_map hs) (induced_map hq)
  have hGR : G.Homotopic R := by
    have h₁ := hRF.symm.comp (ContinuousMap.Homotopic.refl G)
    have h₂ := (ContinuousMap.Homotopic.refl R).comp hright
    rw [ContinuousMap.id_comp] at h₁
    rw [ContinuousMap.comp_id] at h₂
    exact h₁.trans h₂
  exact ⟨(hGR.comp (ContinuousMap.Homotopic.refl F)).trans hRF, hright⟩

theorem splitClassifyingEquivalence : Specs.C05.SplitClassifyingEquivalence.{u} := by
  intro E _ _ _ A _ T P hT hP hs hq he hj
  let e := productQEquivalence hP
  refine ⟨map hs, map hq, map hj, map he, map (fst_exact hP), map (snd_exact hP),
    fst_exact hP, snd_exact hP, e, induced_map hs, induced_map hq, induced_map hj,
    induced_map (fst_exact hP), induced_map (snd_exact hP), induced_map he, rfl,
    endpointQ_factorization hP hs hq he, ?_⟩
  exact splitClassifyingInverse hP hT hs hq he hj (ExtensionCategory.split_section A)

open private loopHomotopy loopMap_comp loopMap_id basedMap_ext
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

include hP hT hs hq he in
private theorem splitLoopsAt (z : QuillenCategory P) (hJ : split A ⋙ endpoints A = 𝟭 (E × E)) :
    ∃ (f : BasedMap (classifyingVertex ((map hj).obj z)) (classifyingVertex z))
      (j : BasedMap (classifyingVertex z) (classifyingVertex ((map hj).obj z)))
      (e : BasedHomotopyEquiv (loopBasepoint (classifyingVertex ((map hj).obj z)))
        (loopBasepoint (classifyingVertex z))),
      f.map = classifyingMap (map he) ∧ j.map = classifyingMap (map hj) ∧
      e.forward = loopMap f ∧ e.backward = loopMap j := by
  let U := map hj
  let V := map he
  have hUV : U ⋙ V = 𝟭 _ := splitQ_section he hj hJ
  have hobj (c : QuillenCategory P) : V.obj (U.obj c) = c :=
    congrArg (fun F => F.obj c) hUV
  have hfaithful : U.Faithful := by
    constructor
    intro c d a b h
    have eqMaps : (U ⋙ V).map a = (U ⋙ V).map b := congrArg V.map h
    have aux {F : QuillenCategory P ⥤ QuillenCategory P} (hF : F = 𝟭 _)
        (hh : F.map a = F.map b) : a = b := by
      subst F
      exact hh
    exact aux hUV eqMaps
  have hmono := mono_nerveMap_of_injective U
    (fun {c d} h => (hobj c).symm.trans ((congrArg V.obj h).trans (hobj d)))
  let e := productQEquivalence hP
  have hu : V ⋙ e.functor = (map hs).prod' (map hq) := endpointQ_factorization hP hs hq he
  have H := (splitClassifyingInverse hP hT hs hq he hj hJ).1
  change ((classifyingMap (e.inverse ⋙ U)).comp (classifyingMap ((map hs).prod' (map hq)))).Homotopic _ at H
  rw [← hu, ← classifyingMap_comp] at H
  have H' : (classifyingMap ((V ⋙ e.functor) ⋙ (e.inverse ⋙ U))).Homotopic
      (classifyingMap (V ⋙ U)) :=
    classifyingNatTrans (Functor.whiskerLeft V
      (Functor.whiskerRight e.unitIso.inv U))
  have H'' : ((classifyingMap U).comp (classifyingMap V)).Homotopic (ContinuousMap.id _) := by
    rw [← classifyingMap_comp]
    exact H'.symm.trans H
  have hright : (classifyingMap V).comp (classifyingMap U) = ContinuousMap.id _ := by
    rw [← classifyingMap_comp, hUV, classifyingMap_id]
  let j := basedClassifyingMap U z
  let f : BasedMap (classifyingVertex (U.obj z)) (classifyingVertex z) :=
    ⟨classifyingMap V, (basedClassifyingMap V (U.obj z)).point.trans (congrArg classifyingVertex (hobj z))⟩
  have Hrel := realizedSection_rel (nerveMap U) (classifyingMap V) hright H''
  have hf : (j.comp f).map.HomotopicRel
      (P202Specs.Topology.PointedMap.id (classifyingVertex (U.obj z))).map
      {classifyingVertex (U.obj z)} := by
    refine ⟨{ toHomotopy := Hrel.some.toHomotopy, prop' := ?_ }⟩
    intro t x hx
    apply Hrel.some.eq_fst t
    obtain rfl : x = classifyingVertex (U.obj z) := hx
    exact ⟨classifyingVertex z, j.point⟩
  have hfj : f.comp j = P202Specs.Topology.PointedMap.id (classifyingVertex z) :=
    basedMap_ext hright
  refine ⟨f, j, ⟨loopMap f, loopMap j, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · exact (loopHomotopy hf.some).cast (loopMap_comp f j) (loopMap_id _)
  · have e' := (loopMap_comp j f).symm.trans
      ((congrArg (fun m => (loopMap m).map) hfj).trans (loopMap_id _))
    exact (ContinuousMap.HomotopyRel.refl _ _).cast rfl e'

theorem splitLoopEquivalence : Specs.C05.SplitLoopEquivalence.{u} := by
  intro E _ _ _ A _ T P hT hP hs hq he hj
  refine ⟨map he, map hj, induced_map he, induced_map hj, fun z => ?_⟩
  exact splitLoopsAt hP hT hs hq he hj z (ExtensionCategory.split_section A)

end SplitComparison

section CanonicalLoops

open QuillenKSpace
open private exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
open P202Specs.Topology (HasHomotopyInverse)
open private qZero pointedQFunctor_zero zeroHomSubsingleton basedMap_ext loopMap_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

private theorem atVertex_comp {C D J : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory J]
    (F : C ⥤ D) (G : D ⥤ J) {c : C} {d : D} {j : J}
    (hF : F.obj c = d) (hG : G.obj d = j) (hFG : (F ⋙ G).obj c = j) :
    (loopMap (atVertex (F ⋙ G) hFG)).map =
      (loopMap (atVertex G hG)).map.comp (loopMap (atVertex F hF)).map := by
  have h : atVertex (F ⋙ G) hFG = (atVertex G hG).comp (atVertex F hF) :=
    basedMap_ext (classifyingMap_comp F G)
  rw [h]
  exact loopMap_comp _ _

private theorem loopOfClassifyingIsoAt {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (hF : Function.Bijective F.obj) {c : C} {d : D}
    (h : F.obj c = d) : HasHomotopyInverse (loopMap (atVertex F h)).map := by
  subst d
  exact loopOfClassifyingIso F hF c

private theorem homotopic_to_leftInverse {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {g j : C(Y, X)}
    (hl : (j.comp f).Homotopic (ContinuousMap.id _))
    (hr : (f.comp g).Homotopic (ContinuousMap.id _)) : g.Homotopic j := by
  have h₁ := hl.symm.comp (ContinuousMap.Homotopic.refl g)
  rw [ContinuousMap.id_comp] at h₁
  have h₂ := (ContinuousMap.Homotopic.refl j).comp hr
  rw [ContinuousMap.comp_id] at h₂
  exact h₁.trans h₂

private theorem leftHomotopy_of_rightInverse {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {g : C(Y, X)}
    (hf : HasHomotopyInverse f) (hr : (f.comp g).Homotopic (ContinuousMap.id _)) :
    (g.comp f).Homotopic (ContinuousMap.id _) := by
  obtain ⟨j, hj, _⟩ := hf
  exact ((homotopic_to_leftInverse hj hr).comp (ContinuousMap.Homotopic.refl f)).trans hj

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} {P : ExactStructure (E × E)}
  (hP : ∀ S, P.IsConflation S ↔ productConflation A S)

private theorem pairQ_obj_bijective : Function.Bijective (pairQ hP).obj := by
  constructor
  · rintro ⟨⟨a,b⟩⟩ ⟨⟨c,d⟩⟩ h
    have h₁ : a = c := congrArg (fun p : QuillenCategory A × QuillenCategory A => p.1.obj) h
    have h₂ : b = d := congrArg (fun p : QuillenCategory A × QuillenCategory A => p.2.obj) h
    subst c d
    rfl
  · rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact ⟨⟨(a, b)⟩, rfl⟩

private theorem productLoopEquivalence :
    HasHomotopyInverse
      ((spaceMap (fst_exact hP)).map.prodMk (spaceMap (snd_exact hP)).map) := by
  let h₁ := fst_exact hP
  let h₂ := snd_exact hP
  let Q := QuillenCategory A
  let V := pairQ hP
  let z := qZero P
  let w := qZero A
  let b₁ := pointedQFunctor_zero h₁
  let b₂ := pointedQFunctor_zero h₂
  let α₁ := (pointedQIso h₁).app z ≪≫ eqToIso b₁
  let α₂ := (pointedQIso h₂).app z ≪≫ eqToIso b₂
  let α : V.obj z ≅ (w, w) := α₁.prod α₂
  let W := swapObjects α
  let V' := V ⋙ W
  have hV' : V'.obj z = (w,w) := swapObjects_at α
  let hV : V.IsEquivalence := pairQ_isEquivalence hP
  let : W.Full := Functor.Full.of_iso (swapObjectsIso α)
  let : W.Faithful := Functor.Faithful.of_iso (swapObjectsIso α)
  have hh : HasHomotopyInverse (loopMap (atVertex V' hV')).map :=
    loopOfClassifyingIsoAt V' ((swapObjects_bijective α).comp (pairQ_obj_bijective hP)) hV'
  let F := CategoryTheory.Prod.fst Q Q
  let G := CategoryTheory.Prod.snd Q Q
  let U : Q × Q := (w,w)
  let F' := atVertex F (c := U) (d := w) rfl
  let G' := atVertex G (c := U) (d := w) rfl
  let j := (loopMap F').map.prodMk (loopMap G').map
  have hj : HasHomotopyInverse j := loopsOfClassifyingProduct w w
  have hretract := P202.Topology.homotopyInverse_comp _ _ hh hj
  let β := Functor.isoWhiskerLeft V (swapObjectsIso α).symm
  let β₁ : V' ⋙ F ≅ pointedQFunctor h₁ :=
    Functor.isoWhiskerRight β F ≪≫
      Functor.prod'CompFst (QuillenCategory.map h₁) (QuillenCategory.map h₂) ≪≫ pointedQIso h₁
  let β₂ : V' ⋙ G ≅ pointedQFunctor h₂ :=
    Functor.isoWhiskerRight β G ≪≫
      Functor.prod'CompSnd (QuillenCategory.map h₁) (QuillenCategory.map h₂) ≪≫ pointedQIso h₂
  let : Subsingleton (w ⟶ w) := zeroHomSubsingleton A.isZero_zeroObject A.isZero_zeroObject
  have hV₁ : (V' ⋙ F).obj z = w := congrArg Prod.fst hV'
  have hV₂ : (V' ⋙ G).obj z = w := congrArg Prod.snd hV'
  have H₁ := loopsOfNatIso β₁ hV₁ b₁
  have H₂ := loopsOfNatIso β₂ hV₂ b₂
  rw [atVertex_comp V' F hV' (rfl : F.obj U = w) hV₁] at H₁
  rw [atVertex_comp V' G hV' (rfl : G.obj U = w) hV₂] at H₂
  exact P202.Topology.homotopyInverse_of_homotopic (H₁.prodMk H₂).symm hretract

variable [HasFiniteBiproducts (Extensions A)] {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))
  (he : T.IsExactFunctor P (endpoints A)) (hj : P.IsExactFunctor T (split A))

include hP hT hs hq hj in
private theorem endpointExactProduct_equivalence : HasHomotopyInverse (spaceMap he).map := by
  let z := qZero P
  let x := qZero T
  let U := QuillenCategory.map hj
  let V := QuillenCategory.map he
  let y := U.obj z
  have HJ : U ⋙ V = 𝟭 _ := splitQ_section he hj (ExtensionCategory.split_section A)
  have hy : V.obj y = z := congrArg (fun F => F.obj z) HJ
  let η : x ≅ y :=
    eqToIso (pointedQFunctor_zero hj).symm ≪≫ ((pointedQIso hj).app z).symm
  let S := swapObjects η
  have hS : S.obj x = y := swapObjects_at η
  let : S.Full := Functor.Full.of_iso (swapObjectsIso η)
  let : S.Faithful := Functor.Faithful.of_iso (swapObjectsIso η)
  have hs' := loopOfClassifyingIsoAt S (swapObjects_bijective η) hS
  obtain ⟨f, j, e, hf, _, hEf, _⟩ :=
    splitLoopsAt hP hT hs hq he hj z (ExtensionCategory.split_section A)
  have hv : HasHomotopyInverse (loopMap (atVertex V hy)).map := by
    have hf' : f = atVertex V hy := basedMap_ext hf
    rw [← hf', ← hEf]
    exact ⟨e.backward.map, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  have hSV : (S ⋙ V).obj x = z := (congrArg V.obj hS).trans hy
  have hcomp := P202.Topology.homotopyInverse_comp _ _ hs' hv
  rw [← atVertex_comp S V hS hy hSV] at hcomp
  let β : S ⋙ V ≅ pointedQFunctor he :=
    Functor.isoWhiskerRight (swapObjectsIso η).symm V ≪≫ pointedQIso he
  let : Subsingleton (z ⟶ z) := zeroHomSubsingleton P.isZero_zeroObject P.isZero_zeroObject
  exact P202.Topology.homotopyInverse_of_homotopic
    (loopsOfNatIso β hSV (pointedQFunctor_zero he)).symm hcomp

include hP hs hq in
private theorem endpoints_toProduct_exact : T.IsExactFunctor P (endpoints A) := by
  let := hs.additive
  let := hq.additive
  refine ⟨⟨fun {_ _ f g} => Prod.ext ((source A).map_add) ((quotient A).map_add)⟩, fun {S} h => ?_⟩
  exact (hP _).mpr ⟨hs.map_conflation h, hq.map_conflation h⟩

include hT he in
private theorem endpointComparison_inverse :
    ∃ k : C(KSpace A × KSpace A, KSpace P),
      let e := (spaceMap (fst_exact hP)).map.prodMk (spaceMap (snd_exact hP)).map
      let f := (spaceMap hs).map.prodMk (spaceMap hq).map
      let g := (spaceMap hj).map.comp k
      (k.comp e).Homotopic (ContinuousMap.id _) ∧
      (e.comp k).Homotopic (ContinuousMap.id _) ∧
      (g.comp f).Homotopic (ContinuousMap.id _) ∧
      (f.comp g).Homotopic (ContinuousMap.id _) := by
  let r := (spaceMap he).map
  let j := (spaceMap hj).map
  let h₁ := fst_exact hP
  let h₂ := snd_exact hP
  let e := (spaceMap h₁).map.prodMk (spaceMap h₂).map
  let f := (spaceMap hs).map.prodMk (spaceMap hq).map
  obtain ⟨k, hke, hek⟩ := productLoopEquivalence hP
  have hr : (r.comp j).Homotopic (ContinuousMap.id _) := by
    have H := (spaceMap_comp hj he (exact_comp hj he)).homotopic.symm
    have hid (F : E × E ⥤ E × E) (hF : F = 𝟭 (E × E)) (h : P.IsExactFunctor P F) :
        (spaceMap h).map = ContinuousMap.id _ := by
      subst F
      exact spaceMap_id h
    change (r.comp j).Homotopic (spaceMap (exact_comp hj he)).map at H
    rw [hid _ (ExtensionCategory.split_section A)] at H
    exact H
  have hj : (j.comp r).Homotopic (ContinuousMap.id _) :=
    leftHomotopy_of_rightInverse (endpointExactProduct_equivalence hP hT hs hq he hj) hr
  have H : f.Homotopic (e.comp r) :=
    (spaceMap_comp he h₁ hs).homotopic.prodMk (spaceMap_comp he h₂ hq).homotopic
  refine ⟨k, hke, hek, ?_, ?_⟩
  · have h₀ := (ContinuousMap.Homotopic.refl (j.comp k)).comp H
    have h₁ := (ContinuousMap.Homotopic.refl j).comp
      (hke.comp (ContinuousMap.Homotopic.refl r))
    rw [ContinuousMap.id_comp] at h₁
    exact h₀.trans (h₁.trans hj)
  · have h₀ := H.comp (ContinuousMap.Homotopic.refl (j.comp k))
    have h₁ := (ContinuousMap.Homotopic.refl e).comp (hr.comp (ContinuousMap.Homotopic.refl k))
    rw [ContinuousMap.id_comp] at h₁
    exact h₀.trans (h₁.trans hek)

end CanonicalLoops

section NaturalSequence

variable {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructureData E} {F₁ F₂ F₃ : D ⥤ E}
  (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃) (w : ∀ X, i.app X ≫ p.app X = 0)
  (h : ∀ X, A.IsConflation (Specs.C05.naturalRow i p w X))

private def extensionFunctor : D ⥤ Extensions A where
  obj X := ⟨Specs.C05.naturalRow i p w X, h X⟩
  map f := ObjectProperty.homMk <| ShortComplex.homMk
    (F₁.map f) (F₂.map f) (F₃.map f) (i.naturality f) (p.naturality f)
  map_id X := (forget A).map_injective (ShortComplex.hom_ext _ _
    (F₁.map_id X) (F₂.map_id X) (F₃.map_id X))
  map_comp f g := (forget A).map_injective (ShortComplex.hom_ext _ _
    (F₁.map_comp f g) (F₂.map_comp f g) (F₃.map_comp f g))

end NaturalSequence

theorem naturalExtensionFunctor : Specs.C05.NaturalExtensionFunctor.{u} := by
  intro D E _ _ _ _ _ _ B A _ T hT F₁ F₂ F₃ i p w h h₁ h₂ h₃
  let L := extensionFunctor i p w h
  let : F₁.Additive := h₁.1
  let : F₂.Additive := h₂.1
  let : F₃.Additive := h₃.1
  refine ⟨L, fun _ => rfl, rfl, rfl, rfl, ?_, ?_⟩
  · constructor
    intro X Y f g
    apply (forget A).map_injective
    exact ShortComplex.hom_ext _ _ (F₁.map_add ..) (F₂.map_add ..) (F₃.map_add ..)
  · intro S hS
    exact (hT _).mpr ⟨h₁.2 hS, h₂.2 hS, h₃.2 hS⟩

section GroupAdditivity

open QuillenKSpace

open private exact_id exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
open private qZero correctedObject zeroHomSubsingleton
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
open private classifyingMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  (A : ExactStructure E)

private abbrev zeroFunctor := (Functor.const E).obj A.zeroObject

private theorem zeroFunctor_exact : A.IsExactFunctor A (zeroFunctor A) := by
  refine ⟨⟨?_⟩, ?_⟩
  · intro X Y f g
    simp [A.isZero_zeroObject.eq_of_src (𝟙 A.zeroObject) 0]
  · intro S hS
    apply A.split_isConflation
    refine ⟨{ r := 0, s := 0, f_r := ?_, s_g := ?_, id := ?_ }⟩ <;>
      exact A.isZero_zeroObject.eq_of_src _ _

private theorem bqMap_zeroFunctor :
    (bqMap (zeroFunctor_exact A)).map = ContinuousMap.const _ (zeroVertex A) := by
  have hF : pointedQFunctor (zeroFunctor_exact A) =
      (Functor.const (QuillenCategory A)).obj (qZero A) := by
    classical
    have hObj (X : QuillenCategory A) :
        (pointedQFunctor (zeroFunctor_exact A)).obj X = qZero A := by
      change correctedObject (zeroFunctor A) A A X = qZero A
      unfold correctedObject
      by_cases h : X = qZero A
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        rfl
    refine Functor.hext hObj ?_
    intro X Y f
    let F := pointedQFunctor (zeroFunctor_exact A)
    let : Subsingleton (qZero A ⟶ qZero A) :=
      zeroHomSubsingleton A.isZero_zeroObject A.isZero_zeroObject
    have ht : eqToHom (hObj X).symm ≫ F.map f ≫ eqToHom (hObj Y) = 𝟙 (qZero A) :=
      Subsingleton.elim _ _
    exact ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm).trans (heq_of_eq ht)
  change classifyingMap (pointedQFunctor (zeroFunctor_exact A)) = _
  rw [hF, classifyingMap_const]
  rfl

private theorem groupMap_zeroFunctor (n : ℕ) (a : KGroup A n) :
    groupMap (zeroFunctor_exact A) n a = 1 := by
  have hc := bqMap_zeroFunctor A
  induction a using Quotient.inductionOn with | _ p =>
  change Quotient.mk _ (P202Specs.Topology.cubeMap (bqMap (zeroFunctor_exact A)) p) =
    Quotient.mk _ GenLoop.const
  apply congrArg (Quotient.mk _)
  exact GenLoop.ext _ _ fun t => congrFun (congrArg DFunLike.coe hc) (p t)

private def leftExtension : E ⥤ Extensions A :=
  extensionFunctor (𝟙 (𝟭 E)) (0 : 𝟭 E ⟶ zeroFunctor A) (by intro X; simp) (by
    intro X
    apply A.split_isConflation
    refine ⟨{
      r := 𝟙 X
      s := 0
      f_r := by simp [Specs.C05.naturalRow]
      s_g := A.isZero_zeroObject.eq_of_src _ _
      id := by
        change 𝟙 X ≫ 𝟙 X + (0 : X ⟶ A.zeroObject) ≫ (0 : A.zeroObject ⟶ X) = 𝟙 X
        simp }⟩)

private def rightExtension : E ⥤ Extensions A :=
  extensionFunctor (0 : zeroFunctor A ⟶ 𝟭 E) (𝟙 (𝟭 E)) (by intro X; simp) (by
    intro X
    apply A.split_isConflation
    refine ⟨{
      r := 0
      s := 𝟙 X
      f_r := A.isZero_zeroObject.eq_of_src _ _
      s_g := by simp [Specs.C05.naturalRow]
      id := by
        change (0 : X ⟶ A.zeroObject) ≫ (0 : A.zeroObject ⟶ X) + 𝟙 X ≫ 𝟙 X = 𝟙 X
        simp }⟩)

variable [HasFiniteBiproducts (Extensions A)] {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)

include hT in
private theorem leftExtension_exact : A.IsExactFunctor T (leftExtension A) := by
  let : (zeroFunctor A).Additive := (zeroFunctor_exact A).additive
  refine ⟨⟨?_⟩, fun {S} hS => (hT _).mpr ⟨hS, hS, (zeroFunctor_exact A).map_conflation hS⟩⟩
  intro X Y f g
  apply (forget A).map_injective
  exact ShortComplex.hom_ext _ _ rfl rfl ((zeroFunctor A).map_add (f := f) (g := g))

include hT in
private theorem rightExtension_exact : A.IsExactFunctor T (rightExtension A) := by
  let : (zeroFunctor A).Additive := (zeroFunctor_exact A).additive
  refine ⟨⟨?_⟩, fun {S} hS => (hT _).mpr ⟨(zeroFunctor_exact A).map_conflation hS, hS, hS⟩⟩
  intro X Y f g
  apply (forget A).map_injective
  exact ShortComplex.hom_ext _ _ ((zeroFunctor A).map_add (f := f) (g := g)) rfl rfl

include hT in
private theorem middleGroup_additive
    (hs : T.IsExactFunctor A (source A)) (hm : T.IsExactFunctor A (middle A))
    (hq : T.IsExactFunctor A (quotient A)) (n : ℕ) (a : KGroup T n) :
    groupMap hm n a = groupMap hs n a * groupMap hq n a := by
  let hL := leftExtension_exact A hT
  let hR := rightExtension_exact A hT
  have hLs (x : KGroup A n) : groupMap hs n (groupMap hL n x) = x := by
    exact (DFunLike.congr_fun (groupMap_comp hL hs (exact_id A) n) x).symm.trans
      (DFunLike.congr_fun (groupMap_id (exact_id A) n) x)
  have hRq (x : KGroup A n) : groupMap hq n (groupMap hR n x) = x := by
    exact (DFunLike.congr_fun (groupMap_comp hR hq (exact_id A) n) x).symm.trans
      (DFunLike.congr_fun (groupMap_id (exact_id A) n) x)
  have hLq (x : KGroup A n) : groupMap hq n (groupMap hL n x) = 1 :=
    (DFunLike.congr_fun (groupMap_comp hL hq (zeroFunctor_exact A) n) x).symm.trans
      (groupMap_zeroFunctor A n x)
  have hRs (x : KGroup A n) : groupMap hs n (groupMap hR n x) = 1 :=
    (DFunLike.congr_fun (groupMap_comp hR hs (zeroFunctor_exact A) n) x).symm.trans
      (groupMap_zeroFunctor A n x)
  have hLm (x : KGroup A n) : groupMap hm n (groupMap hL n x) = x := by
    exact (DFunLike.congr_fun (groupMap_comp hL hm (exact_id A) n) x).symm.trans
      (DFunLike.congr_fun (groupMap_id (exact_id A) n) x)
  have hRm (x : KGroup A n) : groupMap hm n (groupMap hR n x) = x := by
    exact (DFunLike.congr_fun (groupMap_comp hR hm (exact_id A) n) x).symm.trans
      (DFunLike.congr_fun (groupMap_id (exact_id A) n) x)
  let x := groupMap hs n a
  let y := groupMap hq n a
  have ha : a = groupMap hL n x * groupMap hR n y := by
    apply endpointGroups_injective hT hs hq n
    exact Prod.ext
      (by change x = groupMap hs n _; rw [map_mul, hLs, hRs, mul_one])
      (by change y = groupMap hq n _; rw [map_mul, hLq, hRq, one_mul])
  change groupMap hm n a = x * y
  rw [ha, map_mul, hLm, hRm]

omit [HasFiniteBiproducts (Extensions A)] in
private theorem spaceMap_zeroFunctor :
    (spaceMap (zeroFunctor_exact A)).map = ContinuousMap.const _ (KBasepoint A) := by
  ext p t
  change (bqMap (zeroFunctor_exact A)).map (p t) = zeroVertex A
  rw [bqMap_zeroFunctor]
  rfl

omit [HasFiniteBiproducts (Extensions A)] in
private theorem spaceMap_trans {X : Type u} [SmallCategory X] [Preadditive X]
    [HasFiniteBiproducts X] {B : ExactStructure X} {F : X ⥤ E}
    (hF : B.IsExactFunctor A F) (p q : KSpace B) :
    (spaceMap hF).map (p.trans q) = ((spaceMap hF).map p).trans ((spaceMap hF).map q) := by
  ext t
  change (bqMap hF).map ((p.trans q) t) =
    (((loopMap (bqMap hF)).map p).trans ((loopMap (bqMap hF)).map q)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private def axisLoopSection (hT : ∀ S, T.IsConflation S ↔ termwise A S) :
    C(KSpace A × KSpace A, KSpace T) :=
  HSpace.hmul.comp ((spaceMap (leftExtension_exact A hT)).map.prodMap
    (spaceMap (rightExtension_exact A hT)).map)

include hT in
private theorem endpointSpaceRightInverse
    (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A)) :
    (((spaceMap hs).map.prodMk (spaceMap hq).map).comp (axisLoopSection A hT)).Homotopic
      (ContinuousMap.id _) := by
  let L := (spaceMap (leftExtension_exact A hT)).map
  let R := (spaceMap (rightExtension_exact A hT)).map
  let j := axisLoopSection A hT
  change (((spaceMap hs).map.prodMk (spaceMap hq).map).comp j).Homotopic _
  let F := (spaceMap hs).map
  let G := (spaceMap hq).map
  have hFL : (F.comp L).Homotopic (ContinuousMap.id _) := by
    have h := (spaceMap_comp (leftExtension_exact A hT) hs (exact_id A)).homotopic.symm
    change (F.comp L).Homotopic (spaceMap (exact_id A)).map at h
    rw [spaceMap_id] at h
    exact h
  have hGR : (G.comp R).Homotopic (ContinuousMap.id _) := by
    have h := (spaceMap_comp (rightExtension_exact A hT) hq (exact_id A)).homotopic.symm
    change (G.comp R).Homotopic (spaceMap (exact_id A)).map at h
    rw [spaceMap_id] at h
    exact h
  have hFR : (F.comp R).Homotopic (ContinuousMap.const _ (KBasepoint A)) := by
    have h := (spaceMap_comp (rightExtension_exact A hT) hs (zeroFunctor_exact A)).homotopic.symm
    change (F.comp R).Homotopic (spaceMap (zeroFunctor_exact A)).map at h
    rw [spaceMap_zeroFunctor] at h
    exact h
  have hGL : (G.comp L).Homotopic (ContinuousMap.const _ (KBasepoint A)) := by
    have h := (spaceMap_comp (leftExtension_exact A hT) hq (zeroFunctor_exact A)).homotopic.symm
    change (G.comp L).Homotopic (spaceMap (zeroFunctor_exact A)).map at h
    rw [spaceMap_zeroFunctor] at h
    exact h
  have step (K : C(KSpace T, KSpace A))
      (hK : ∀ p q, K (p.trans q) = (K p).trans (K q)) :
      K.comp j = HSpace.hmul.comp ((K.comp L).prodMap (K.comp R)) := by
    apply ContinuousMap.ext
    intro p
    exact hK (L p.1) (R p.2)
  have h₁ : (F.comp j).Homotopic (ContinuousMap.fst : C(KSpace A × KSpace A, KSpace A)) := by
    rw [step F (spaceMap_trans A hs)]
    refine ((ContinuousMap.Homotopic.refl HSpace.hmul).comp (hFL.prodMap hFR)).trans ?_
    exact ContinuousMap.Homotopic.comp ⟨HSpace.hmulE.toHomotopy⟩
      (ContinuousMap.Homotopic.refl ContinuousMap.fst)
  have h₂ : (G.comp j).Homotopic (ContinuousMap.snd : C(KSpace A × KSpace A, KSpace A)) := by
    rw [step G (spaceMap_trans A hq)]
    refine ((ContinuousMap.Homotopic.refl HSpace.hmul).comp (hGL.prodMap hGR)).trans ?_
    exact ContinuousMap.Homotopic.comp ⟨HSpace.eHmul.toHomotopy⟩
      (ContinuousMap.Homotopic.refl ContinuousMap.snd)
  exact h₁.prodMk h₂

theorem endpointSpaceRightHomotopyInverse : Specs.C05.EndpointSpaceRightInverse.{u} := by
  intro E _ _ _ A _ T hT hs hq
  exact ⟨exactMaps hs, exactMaps hq, axisLoopSection A hT, endpointSpaceRightInverse A hT hs hq⟩

private theorem middleAxisSection_concat
    (hT : ∀ S, T.IsConflation S ↔ termwise A S) (hm : T.IsExactFunctor A (middle A)) :
    ((spaceMap hm).map.comp (axisLoopSection A hT)).Homotopic HSpace.hmul := by
  let j := axisLoopSection A hT
  let L := (spaceMap (leftExtension_exact A hT)).map
  let R := (spaceMap (rightExtension_exact A hT)).map
  let M := (spaceMap hm).map
  have h₁ : (M.comp L).Homotopic (ContinuousMap.id _) := by
    have h := (spaceMap_comp (leftExtension_exact A hT) hm (exact_id A)).homotopic.symm
    change (M.comp L).Homotopic (spaceMap (exact_id A)).map at h
    rw [spaceMap_id] at h
    exact h
  have h₂ : (M.comp R).Homotopic (ContinuousMap.id _) := by
    have h := (spaceMap_comp (rightExtension_exact A hT) hm (exact_id A)).homotopic.symm
    change (M.comp R).Homotopic (spaceMap (exact_id A)).map at h
    rw [spaceMap_id] at h
    exact h
  have hMj : M.comp j = HSpace.hmul.comp ((M.comp L).prodMap (M.comp R)) := by
    apply ContinuousMap.ext
    intro z
    exact spaceMap_trans A hm (L z.1) (R z.2)
  change (M.comp j).Homotopic HSpace.hmul
  rw [hMj]
  exact (ContinuousMap.Homotopic.refl HSpace.hmul).comp (h₁.prodMap h₂)

private theorem middleSpace_additive_of_leftInverse
    (hT : ∀ S, T.IsConflation S ↔ termwise A S)
    (hs : T.IsExactFunctor A (source A)) (hm : T.IsExactFunctor A (middle A))
    (hq : T.IsExactFunctor A (quotient A))
    (hleft : ((axisLoopSection A hT).comp ((spaceMap hs).map.prodMk (spaceMap hq).map)).Homotopic
      (ContinuousMap.id _)) :
    (spaceMap hm).map.Homotopic
      (HSpace.hmul.comp ((spaceMap hs).map.prodMk (spaceMap hq).map)) := by
  have h := (ContinuousMap.Homotopic.refl (spaceMap hm).map).comp hleft.symm
  rw [ContinuousMap.comp_id] at h
  exact h.trans ((middleAxisSection_concat A hT hm).comp (ContinuousMap.Homotopic.refl _))

end GroupAdditivity

theorem endpointSpaceEquivalence : Specs.C05.EndpointSpaceEquivalence.{u} := by
  intro E _ _ _ A _ T P hT hP hs hm hq hj
  open QuillenKSpace in
  let he := endpoints_toProduct_exact hP hs hq
  obtain ⟨k, hke, hek, hgf, hfg⟩ := endpointComparison_inverse hP hT hs hq he hj
  open QuillenKSpace in
  refine ⟨exactMaps hs, exactMaps hm, exactMaps hq, exactMaps hj, fst_exact hP, snd_exact hP,
    exactMaps (fst_exact hP), exactMaps (snd_exact hP), k, hke, hek, hgf, hfg, ?_⟩
  have H := (homotopic_to_leftInverse hgf (endpointSpaceRightInverse A hT hs hq)).symm
  open QuillenKSpace in
  exact ((ContinuousMap.Homotopic.refl (spaceMap hm).map).comp H).trans
    (middleAxisSection_concat A hT hm)

theorem extensionAdditivity : Specs.C05.ExtensionAdditivity.{u} := by
  intro E _ _ _ A
  open ExtensionCategory in
  exact ⟨inferInstance, exactStructure A, productExactStructure A, exactStructure_termwise A,
    productExactStructure_termwise A, source_exact A, middle_exact A, quotient_exact A, split_exact A,
    endpointSpaceEquivalence (exactStructure_termwise A) (productExactStructure_termwise A)
      (source_exact A) (middle_exact A) (quotient_exact A) (split_exact A)⟩

/-- An inverse for endpoint evaluation gives additivity after factoring through
the extension defined by the given natural sequence. -/
private theorem naturalAdditivity_of_leftInverse
    (hleft : ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructure E),
      let T := ExtensionCategory.exactStructure A
      let j := axisLoopSection A (ExtensionCategory.exactStructure_termwise A)
      let f := (QuillenKSpace.spaceMap (ExtensionCategory.source_exact A)).map.prodMk
        (QuillenKSpace.spaceMap (ExtensionCategory.quotient_exact A)).map
      (j.comp f).Homotopic (ContinuousMap.id (QuillenKSpace.KSpace T))) :
    Specs.C05.NaturalAdditivity.{u} := by
  intro D E _ _ _ _ _ _ B A F₁ F₂ F₃ i p w h h₁ h₂ h₃
  open ExtensionCategory in
  obtain ⟨L, _, e₁, e₂, e₃, hL⟩ :=
    naturalExtensionFunctor (T := exactStructure A) (exactStructure_termwise A) i p w h h₁ h₂ h₃
  open QuillenKSpace ExtensionCategory in
  refine ⟨exactMaps h₁, exactMaps h₂, exactMaps h₃, ?_, ?_⟩
  · change (QuillenKSpace.spaceMap h₂).map.Homotopic (HSpace.hmul.comp
      ((QuillenKSpace.spaceMap h₁).map.prodMk (QuillenKSpace.spaceMap h₃).map))
    subst F₁ F₂ F₃
    open QuillenKSpace ExtensionCategory in
    exact (spaceMap_comp hL (middle_exact A) h₂).homotopic.trans
      (((middleSpace_additive_of_leftInverse A (exactStructure_termwise A)
        (source_exact A) (middle_exact A) (quotient_exact A) (hleft A)).comp
        (ContinuousMap.Homotopic.refl (spaceMap hL).map)).trans
        ((ContinuousMap.Homotopic.refl HSpace.hmul).comp
          ((spaceMap_comp hL (source_exact A) h₁).homotopic.symm.prodMk
            (spaceMap_comp hL (quotient_exact A) h₃).homotopic.symm)))
  · intro n a
    change QuillenKSpace.groupMap h₂ n a =
      QuillenKSpace.groupMap h₁ n a * QuillenKSpace.groupMap h₃ n a
    subst F₁ F₂ F₃
    open QuillenKSpace ExtensionCategory in
    rw [groupMap_comp hL (source_exact A) h₁, groupMap_comp hL (middle_exact A) h₂,
      groupMap_comp hL (quotient_exact A) h₃]
    exact middleGroup_additive A (ExtensionCategory.exactStructure_termwise A) _ _ _ n
      (QuillenKSpace.groupMap hL n a)

theorem naturalAdditivity : Specs.C05.NaturalAdditivity.{u} := by
  apply naturalAdditivity_of_leftInverse
  intro E _ _ _ A
  let T := ExtensionCategory.exactStructure A
  let P := ExtensionCategory.productExactStructure A
  let hT := ExtensionCategory.exactStructure_termwise A
  let hP := ExtensionCategory.productExactStructure_termwise A
  let hs := ExtensionCategory.source_exact A
  let hq := ExtensionCategory.quotient_exact A
  let he := ExtensionCategory.endpoints_exact A
  let hj := ExtensionCategory.split_exact A
  obtain ⟨k, _, _, hgf, hfg⟩ := endpointComparison_inverse hP hT hs hq he hj
  exact leftHomotopy_of_rightInverse ⟨(QuillenKSpace.spaceMap hj).map.comp k, hgf, hfg⟩
    (endpointSpaceRightInverse A hT hs hq)

theorem naturalSpaceAdditivity : Specs.C05.NaturalSpaceAdditivity.{u} := by
  intro D E _ _ _ _ _ _ B A F₁ F₂ F₃ i p w h h₁ h₂ h₃
  obtain ⟨M₁, M₂, M₃, H, _⟩ := naturalAdditivity i p w h h₁ h₂ h₃
  exact ⟨M₁, M₂, M₃, H⟩

theorem naturalGroupAdditivity : Specs.C05.NaturalGroupAdditivity.{u} := by
  intro D E _ _ _ _ _ _ B A F₁ F₂ F₃ i p w h h₁ h₂ h₃
  obtain ⟨M₁, M₂, M₃, _, H⟩ := naturalAdditivity i p w h h₁ h₂ h₃
  exact ⟨M₁, M₂, M₃, H⟩

end KTheoryFoundations.QuillenAdditivity
