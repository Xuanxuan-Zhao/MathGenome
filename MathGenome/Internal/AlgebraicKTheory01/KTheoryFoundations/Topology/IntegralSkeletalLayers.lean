import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.IntegralSkeletalLayers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202.Cellular P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.RelativeSingularChains
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

namespace KTheoryFoundations.IntegralSkeletalLayers

private abbrev integralRelativeFunctor : Pair.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  relativeFunctor (ordinaryFunctor ℤ ℤ)

section SubcomplexCells

open P202.Cellular Set Topology
open private cell_unique cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

variable {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)

private lemma closedCell_in_subcomplex {n : ℕ} (d : A.cells n) :
    closedCell X n d.val ⊆ A.carrier := by
  rw [← P202.Topology.closureOpenCell]
  exact A.contains_closures n d.val d.property

private def subcomplexCharacteristic {n : ℕ} (d : A.cells n) : C(Disk n, A.carrier) :=
  ⟨fun z => ⟨characteristic X n d.val z, closedCell_in_subcomplex A d ⟨z,rfl⟩⟩,
    (characteristic X n d.val).continuous.subtype_mk _⟩

/-- The inherited CW cells of the actual subspace of a subcomplex. -/
@[instance_reducible] private def subcomplexCellStructure : CellStructure A.carrier where
  Cell n := ↥(A.cells n)
  characteristic _ c := subcomplexCharacteristic A c

private lemma subcomplexCell_open (n : ℕ) (c : A.cells n) :
    letI := subcomplexCellStructure A
    openCell A.carrier n c = Subtype.val ⁻¹' openCell X n c.val := by
  let := subcomplexCellStructure A
  ext x
  exact ⟨fun ⟨z,hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
    fun ⟨z,hz⟩ => ⟨z,Subtype.ext hz⟩⟩

private theorem subcomplexCell_skeleton (n : ℕ) :
    letI := subcomplexCellStructure A
    skeletonLT A.carrier n = Subtype.val ⁻¹' skeletonLT X n := by
  let := subcomplexCellStructure A
  ext x
  simp only [skeletonLT, mem_iUnion, subcomplexCell_open, mem_preimage]
  exact ⟨fun ⟨m, h, c, hx⟩ => ⟨m, h, c.val, hx⟩,
    fun ⟨m, h, c, hx⟩ => ⟨m, h, ⟨c, cell_selected x.property hx⟩, hx⟩⟩

private lemma subcomplexCell_closureFinite (n : ℕ) (c : A.cells n) :
    letI := subcomplexCellStructure A
    ∃ F : Finset (Σ m, A.cells m), closedCell A.carrier n c ⊆
      ⋃ d ∈ F, openCell A.carrier d.1 d.2 := by
  classical
  let := subcomplexCellStructure A
  obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.val
  let T := F.filter (fun d => d.2 ∈ A.cells d.1)
  let f : {d // d ∈ T} → Σ m, A.cells m := fun d =>
    ⟨d.val.1, d.val.2, (Finset.mem_filter.mp d.property).2⟩
  refine ⟨T.attach.image f, ?_⟩
  intro x hx
  have hx' : x.val ∈ closedCell X n c.val := by
    obtain ⟨z,hz⟩ := hx
    exact ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨d, hdF, hd⟩ := mem_iUnion₂.mp (hF hx')
  let e : {d // d ∈ T} := ⟨d, Finset.mem_filter.mpr ⟨hdF,cell_selected x.property hd⟩⟩
  refine mem_iUnion₂.mpr ⟨f e, Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩, ?_⟩
  rw [subcomplexCell_open]
  exact hd

/-- A closed cell selection, equipped with its actual subspace topology, is
a CW complex with the inherited characteristic maps. -/
@[instance_reducible] private def subcomplexCWStructure : CWStructure A.carrier := by
  letI := subcomplexCellStructure A
  apply P202.Topology.cwStructureOfWeak
  · intro n c
    exact (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
      (CWStructure.interior_embedding (X := X) n c.val)
  · rintro ⟨n,c⟩ _ ⟨m,d⟩ _ hne
    simp only [subcomplexCell_open]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hcd : (⟨n,c.val⟩ : Σ j, Cell X j) = ⟨m,d.val⟩ :=
      cell_unique (X := X) (d := ⟨n,c.val⟩) (e := ⟨m,d.val⟩) hx hy
    have hm : n = m := (Sigma.mk.inj_iff.mp hcd).1
    subst m
    have he : c = d := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp hcd).2)
    exact hne (by rw [he])
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨n,c,hx⟩ := mem_iUnion₂.mp x.property
      exact mem_iUnion₂.mpr ⟨n,c, (subcomplexCell_open A n c).symm ▸
        (show x ∈ Subtype.val ⁻¹' openCell X n c.val from hx)⟩
  · intro n c x hx
    rw [subcomplexCell_skeleton]
    exact CWStructure.boundary_lands n c.val hx
  · exact subcomplexCell_closureFinite A
  · intro B
    let B' : Set X := Subtype.val '' B
    have hB' : B' ⊆ A.carrier := fun _ ⟨_,_,h⟩ => h ▸ Subtype.property _
    have hB : (Subtype.val : A.carrier → X) ⁻¹' B' = B :=
      Set.preimage_image_eq _ Subtype.val_injective
    rw [← hB, P202.Topology.subcomplexWeakTopology A B' hB']
    constructor
    · intro h n c
      exact h n c.val c.property
    · intro h n c hc
      exact h n ⟨c,hc⟩

end SubcomplexCells

private abbrev simplexClass (P : Pair.{u}) (n : ℕ) (s : Simplex P.space n) :
    (ordinary ℤ ℤ P).X (n : ℤ) :=
  P202Specs.CellularDegrees.relativeSimplexChain ℤ ℤ P n s 1

private def relativeCoordinates (P : Pair.{u}) (n : ℕ) :
    (ordinary ℤ ℤ P).X (n : ℤ) ≃ₗ[ℤ] (Outside P n →₀ ℤ) :=
  (ordinaryDegreeIso ℤ ℤ P n).toLinearEquiv.trans
    ((quotient_coordinates ℤ ℤ P n).choose)

private lemma relativeCoordinates_class (P : Pair.{u}) (n : ℕ) (s : Simplex P.space n) :
    relativeCoordinates P n (simplexClass P n s) =
      outsideProjection ℤ ℤ P n (Finsupp.single s 1) := by
  let c : Chains ℤ P.space n := Finsupp.single s 1
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  have h := congrArg (fun f => f (e.inv c)) (ordinary_degree ℤ ℤ P n)
  change (ordinaryDegreeIso ℤ ℤ P n).hom (simplexClass P n s) =
    (projection (chainFunctor ℤ ℤ) P).f n (e.hom (e.inv c)) at h
  dsimp only [relativeCoordinates, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  have he : e.hom (e.inv c) = c := e.toLinearEquiv.apply_symm_apply c
  rw [h, he]
  exact (quotient_coordinates ℤ ℤ P n).choose_spec c

private lemma relativeCoordinates_outside (P : Pair.{u}) (n : ℕ) (s : Outside P n) :
    relativeCoordinates P n (simplexClass P n s.val) = Finsupp.single s 1 := by
  rw [relativeCoordinates_class]
  classical
  ext t
  change (Finsupp.single s.val (1 : ℤ)) t.val = (Finsupp.single s 1) t
  simp [Finsupp.single_apply, Subtype.ext_iff]

private def relativeBasis (P : Pair.{u}) (n : ℕ) :
    Module.Basis (Outside P n) ℤ ((ordinary ℤ ℤ P).X (n : ℤ)) :=
  Module.Basis.ofRepr (relativeCoordinates P n)

private lemma relativeBasis_apply (P : Pair.{u}) (n : ℕ) (s : Outside P n) :
    relativeBasis P n s = simplexClass P n s.val := by
  apply (relativeCoordinates P n).injective
  rw [relativeCoordinates_outside]
  exact (relativeBasis P n).repr_self s

private lemma simplexClass_map {P T : Pair.{u}} (f : P ⟶ T) (n : ℕ)
    (s : Simplex P.space n) :
    (integralRelativeFunctor.map f).f (n : ℤ) (simplexClass P n s) =
      simplexClass T n ((TopCat.toSSet.map f.map).app (op ⦋n⦌) s) :=
  P202.Homology.CellularDegrees.relativeSimplexChain_map ℤ ℤ f n s 1

private lemma relativeMap_injective {P W : Pair.{u}} (f : P ⟶ W)
    (hf : Function.Injective f.map) (hA : ∀ x, f.map x ∈ W.subspace ↔ x ∈ P.subspace)
    (i : ℤ) : Function.Injective ((integralRelativeFunctor.map f).f i) := by
  classical
  cases i with
  | ofNat n =>
    let sMap := (TopCat.toSSet.map f.map).app (op ⦋n⦌)
    have hS (s : Simplex P.space n) :
        InSubspace W n (sMap s) ↔ InSubspace P n s :=
      forall_congr' (fun z => hA (simplexEquiv P.space n s z))
    let embeds : Outside P n → Outside W n :=
      fun s => ⟨sMap s.val, (hS s.val).not.mpr s.property⟩
    have hEmb : Function.Injective embeds := by
      intro s t hst
      apply Subtype.ext
      apply (simplexEquiv P.space n).injective
      ext x
      exact hf (congrArg (fun z : Outside W n => (simplexEquiv W.space n) z.val x) hst)
    let F := Finsupp.lmapDomain ℤ ℤ embeds
    have hF : Function.Injective F := Finsupp.mapDomain_injective hEmb
    change Function.Injective ((integralRelativeFunctor.map f).f (n : ℤ))
    let g := (integralRelativeFunctor.map f).f (n : ℤ)
    have hComm :
        (relativeCoordinates W n).toLinearMap.comp g.hom =
          F.comp (relativeCoordinates P n).toLinearMap := by
      apply (relativeBasis P n).ext
      intro s
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relativeBasis_apply]
      change relativeCoordinates W n
        ((integralRelativeFunctor.map f).f (n : ℤ) (simplexClass P n s.val)) =
        F (relativeCoordinates P n (simplexClass P n s.val))
      rw [simplexClass_map, relativeCoordinates_outside P n s]
      exact (relativeCoordinates_outside W n (embeds s)).trans
        (Finsupp.mapDomain_single (f := embeds) (a := s) (b := (1 : ℤ))).symm
    intro x y hxy
    apply (relativeCoordinates P n).injective
    apply hF
    exact (congrFun (congrArg DFunLike.coe hComm) x).symm.trans
      ((congrArg (relativeCoordinates W n) hxy).trans
        (congrFun (congrArg DFunLike.coe hComm) y))
  | negSucc n =>
    have h0 := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (Int.negSucc n) (by omega)).1
    have : Subsingleton ((ordinary ℤ ℤ P).X (Int.negSucc n)) :=
      ModuleCat.isZero_iff_subsingleton.mp h0
    change Function.Injective (fun x : (ordinary ℤ ℤ P).X (Int.negSucc n) =>
      (integralRelativeFunctor.map f).f (Int.negSucc n) x)
    exact Function.injective_of_subsingleton _


/-- The cokernel row of a map of short exact rows is short exact when the
right vertical arrow is monic. -/
private lemma cokernelRow_shortExact {C : Type*} [Category* C] [Abelian C]
    {S T U : ShortComplex C} (φ : S ⟶ T) (ψ : T ⟶ U) (h : φ ≫ ψ = 0)
    (hS : S.ShortExact) (hT : T.ShortExact) (hφ : Mono φ.τ₃)
    (h₁ : IsColimit (CokernelCofork.ofπ ψ.τ₁
      (show φ.τ₁ ≫ ψ.τ₁ = 0 from congrArg ShortComplex.Hom.τ₁ h)))
    (h₂ : IsColimit (CokernelCofork.ofπ ψ.τ₂
      (show φ.τ₂ ≫ ψ.τ₂ = 0 from congrArg ShortComplex.Hom.τ₂ h)))
    (h₃ : IsColimit (CokernelCofork.ofπ ψ.τ₃
      (show φ.τ₃ ≫ ψ.τ₃ = 0 from congrArg ShortComplex.Hom.τ₃ h))) :
    U.ShortExact := by
  let snake : ShortComplex.SnakeInput C := {
    L₀ := kernel φ
    L₁ := S
    L₂ := T
    L₃ := U
    v₀₁ := kernel.ι φ
    v₁₂ := φ
    v₂₃ := ψ
    w₀₂ := kernel.condition φ
    w₁₃ := h
    h₀ := kernelIsKernel φ
    h₃ := ShortComplex.isColimitOfIsColimitπ (CokernelCofork.ofπ ψ h)
      ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₁ h).symm h₁)
      ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₂ h).symm h₂)
      ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₃ h).symm h₃)
    L₁_exact := hS.exact
    epi_L₁_g := hS.epi_g
    L₂_exact := hT.exact
    mono_L₂_f := hT.mono_f }
  have : Mono snake.v₁₂.τ₃ := hφ
  have hk : IsZero snake.L₀.X₃ := KernelFork.IsLimit.isZero_of_mono snake.h₀τ₃
  have : Epi snake.L₂.g := hT.epi_g
  exact ShortComplex.ShortExact.mk' snake.L₃_exact
    (snake.L₂'_exact.mono_g (hk.eq_of_src _ _)) (snake.epi_L₃_g)

section SkeletalSequence

variable {X : Type u} [TopologicalSpace X] [CWStructure X] (B : Subcomplex X)

local instance : CWStructure B.carrier := subcomplexCWStructure B

private def subcomplexInclusion : CellularMap B.carrier X where
  map := ⟨Subtype.val, continuous_subtype_val⟩
  skeletal n := by
    intro x hx
    exact (Set.ext_iff.mp (subcomplexCell_skeleton B n) x).mp hx

private def stageSubspaceIso (m : ℕ) :
    skeletalSpace B.carrier m ≅ (skeletalSubcomplexPair X B m).sub :=
  TopCat.isoOfHomeo {
    toFun := fun x => ⟨(subcomplexInclusion B).onSkeleton m x, x.val.property⟩
    invFun := fun x => ⟨⟨x.val.val, x.property⟩, (Set.ext_iff.mp (subcomplexCell_skeleton B m) _).mpr x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((subcomplexInclusion B).onSkeleton m).hom.continuous.subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

private abbrev intChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  ordinaryFunctor ℤ ℤ

private abbrev qStage (m : ℕ) := projection intChains (skeletalSubcomplexPair X B m)
private abbrev qSkeletal (Y : Type u) [TopologicalSpace Y] [CellStructure Y] (n : ℕ) :=
  projection intChains (skeletalPair Y n)
private abbrev qLayer (n : ℕ) :=
  cokernel.π (integralRelativeFunctor.map (skeletalSubcomplexInclusion X B n))

private def skeletalToLayer (n : ℕ) :
    ordinary ℤ ℤ (skeletalPair X n) ⟶ integralSkeletalLayer X B n :=
  cokernel.map _ _
    (intChains.map (lowerMap X n) ≫ qStage B n)
    (qStage B (n + 1)) (by
      rw [Category.assoc]
      have h := projection_map intChains (skeletalSubcomplexInclusion X B n)
      change qStage B n ≫ integralRelativeFunctor.map (skeletalSubcomplexInclusion X B n) = _ at h
      rw [h, ← Category.assoc, ← Functor.map_comp]
      rfl)

@[reassoc]
private lemma projection_skeletalToLayer (n : ℕ) :
    qSkeletal X n ≫ skeletalToLayer B n = qStage B (n + 1) ≫ qLayer B n :=
  cokernel.π_desc _ _ _

private abbrev subcomplexSkeletalMap (n : ℕ) :=
  integralRelativeFunctor.map ((subcomplexInclusion B).onPair n)

private def skeletalSequence (n : ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℤ) :=
  ShortComplex.mk (subcomplexSkeletalMap B n) (skeletalToLayer B n) (by
    apply (cancel_epi (qSkeletal B.carrier n)).mp
    rw [comp_zero]
    have hp := projection_map_assoc intChains ((subcomplexInclusion B).onPair n)
      (skeletalToLayer B n)
    change qSkeletal B.carrier n ≫ subcomplexSkeletalMap B n ≫ skeletalToLayer B n = _ at hp
    rw [hp, projection_skeletalToLayer]
    have h : (subcomplexInclusion B).onSkeleton (n + 1) =
        (stageSubspaceIso B (n + 1)).hom ≫ (skeletalSubcomplexPair X B (n + 1)).inclusion :=
      rfl
    change intChains.map ((subcomplexInclusion B).onSkeleton (n + 1)) ≫
      qStage B (n + 1) ≫ qLayer B n = 0
    rw [h, Functor.map_comp, Category.assoc]
    change intChains.map (stageSubspaceIso B (n + 1)).hom ≫
      inclusion intChains (skeletalSubcomplexPair X B (n + 1)) ≫
      qStage B (n + 1) ≫ qLayer B n = 0
    simp only [cokernel.condition_assoc, zero_comp, comp_zero])

private def lowerIso (Y : Type u) [TopologicalSpace Y] [CellStructure Y] (n : ℕ) :
    (skeletalPair Y n).sub ≅ skeletalSpace Y n :=
  TopCat.isoOfHomeo (lowerHomeomorph Y n)

private def projectionOfStage (n : ℕ) :
    sequence intChains (skeletalSubcomplexPair X B (n + 1)) ⟶ skeletalSequence B n where
  τ₁ := intChains.map (stageSubspaceIso B (n + 1)).inv ≫ qSkeletal B.carrier n
  τ₂ := qSkeletal X n
  τ₃ := qLayer B n
  comm₁₂ := by
    change (intChains.map (stageSubspaceIso B (n + 1)).inv ≫ qSkeletal B.carrier n) ≫
      subcomplexSkeletalMap B n = _
    rw [Category.assoc]
    have h := projection_map intChains ((subcomplexInclusion B).onPair n)
    change qSkeletal B.carrier n ≫ subcomplexSkeletalMap B n = _ at h
    rw [h, ← Category.assoc, ← Functor.map_comp]
    rfl
  comm₂₃ := projection_skeletalToLayer B n

/-- Transport the cokernel universal property of the skeletal pair along
the subspace homeomorphisms. -/
private def skeletalProjection_isCokernel {Y : Type u} [TopologicalSpace Y] [CellStructure Y]
    {D E : TopCat.{u}} {i : D ⟶ E} {n : ℕ}
    (eD : (skeletalPair Y n).sub ≅ D) (eE : skeletalSpace Y (n + 1) ≅ E)
    (h : eD.hom ≫ i = (skeletalPair Y n).inclusion ≫ eE.hom)
    {p : intChains.obj E ⟶ ordinary ℤ ℤ (skeletalPair Y n)}
    (hp : intChains.map eE.hom ≫ p = qSkeletal Y n) :
    IsColimit (CokernelCofork.ofπ p (f := intChains.map i) (by
      rw [← cancel_epi (intChains.map eD.hom), ← Category.assoc, ← Functor.map_comp, h,
        Functor.map_comp, Category.assoc, hp]
      exact cokernel.condition _)) :=
  IsCokernel.ofIso (inclusion intChains (skeletalPair Y n))
    (cokernelIsCokernel (inclusion intChains (skeletalPair Y n))) _
    (intChains.mapIso eD) (intChains.mapIso eE) (Iso.refl _)
    (by simpa only [Functor.mapIso_hom, ← Functor.map_comp] using congrArg intChains.map h)
    (by
      change intChains.map eE.hom ≫ p = qSkeletal Y n ≫ 𝟙 _
      simpa only [Category.comp_id] using hp)

private lemma cokernelVanishing {C : Type*} [Category* C] [HasZeroMorphisms C]
    {Y Z : C} {f : Y ⟶ Z} {c : CokernelCofork f} (_ : IsColimit c) :
    f ≫ c.π = 0 := c.condition

private lemma skeletalSequence_shortExact (n : ℕ) : (skeletalSequence B n).ShortExact := by
  let P := skeletalSubcomplexPair X B n
  let Q := skeletalSubcomplexPair X B (n + 1)
  let i := skeletalSubcomplexInclusion X B n
  let φ := sequenceMap intChains i
  let ψ := projectionOfStage B n
  have h₁ : IsColimit (CokernelCofork.ofπ ψ.τ₁ (f := φ.τ₁) (by
      change intChains.map i.restrict ≫
        intChains.map (stageSubspaceIso B (n + 1)).inv ≫ qSkeletal B.carrier n = 0
      have h : i.restrict ≫ (stageSubspaceIso B (n + 1)).inv =
          ((lowerIso B.carrier n) ≪≫ stageSubspaceIso B n).inv ≫
            (skeletalPair B.carrier n).inclusion := rfl
      rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
      simp only [qSkeletal, projection, cokernel.condition, comp_zero])) := by
    exact skeletalProjection_isCokernel
      ((lowerIso B.carrier n) ≪≫ stageSubspaceIso B n) (stageSubspaceIso B (n + 1))
      (i := i.restrict) rfl (by
        change intChains.map (stageSubspaceIso B (n + 1)).hom ≫
          intChains.map (stageSubspaceIso B (n + 1)).inv ≫ _ = _
        simp [← Functor.map_comp_assoc])
  have h₂ : IsColimit (CokernelCofork.ofπ ψ.τ₂ (f := φ.τ₂) (by
      change intChains.map i.map ≫ qSkeletal X n = 0
      have h : i.map = (lowerIso X n).inv ≫ (skeletalPair X n).inclusion := rfl
      rw [h, Functor.map_comp, Category.assoc]
      simp only [qSkeletal, projection, cokernel.condition, comp_zero])) := by
    exact skeletalProjection_isCokernel (lowerIso X n) (Iso.refl (skeletalSpace X (n + 1)))
      (i := i.map) rfl (by simp [ψ, projectionOfStage])
  have h₃ := cokernelIsCokernel (integralRelativeFunctor.map i)
  have hc : φ ≫ ψ = 0 := by
    apply ShortComplex.hom_ext
    · exact cokernelVanishing h₁
    · exact cokernelVanishing h₂
    · exact (cokernel.condition (integralRelativeFunctor.map i) : φ.τ₃ ≫ ψ.τ₃ = 0)
  have hm : Mono φ.τ₃ := by
    apply HomologicalComplex.mono_of_mono_f
    intro k
    apply (ModuleCat.mono_iff_injective _).mpr
    exact relativeMap_injective i (fun _ _ h => Subtype.ext (congrArg (fun z : Q.space => z.val) h))
      (fun _ => Iff.rfl) k
  exact cokernelRow_shortExact φ ψ hc
    (shortExact_of_degreewise_shortExact _ (sequence_shortExact intChains P))
    (shortExact_of_degreewise_shortExact _ (sequence_shortExact intChains Q))
    hm h₁ h₂ h₃

private abbrev DiskOrientation (n : ℕ) :=
  ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)

private lemma diskOrientation_nonempty (n : ℕ) : Nonempty (DiskOrientation.{u} n) := by
  obtain ⟨g⟩ : Nonempty
      (relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ) ≃ₗ[ℤ] ℤ) :=
    (P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ n n).1 rfl
  exact ⟨g.symm⟩

private lemma characteristic_naturality (n : ℕ) (c : B.cells n) :
    characteristicPairMap (X := B.carrier) n c ≫ (subcomplexInclusion B).onPair n =
      characteristicPairMap (X := X) n c.val := by
  apply PairMap.ext
  rfl

private abbrev skeletalCoordinates (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (n : ℕ) (g : DiskOrientation.{u} n) :=
  P202.Homology.orientedCellEquiv Y ℤ ℤ n g

private lemma skeletalCoordinates_disk (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (n : ℕ) (g : DiskOrientation.{u} n) (c : Cell Y n) (k : ℤ) :
    skeletalCoordinates Y n g (homologyMap (integralRelativeFunctor.map
      (characteristicPairMap n c)) (n : ℤ) (g k)) = Finsupp.single c k :=
  P202.Homology.orientedCellEquiv_characteristic Y ℤ ℤ n g c k

private lemma skeletalHomology_inclusion_coordinates (n : ℕ) (g : DiskOrientation.{u} n) :
    (skeletalCoordinates X n g).toLinearMap.comp
      ((homologyMap (subcomplexSkeletalMap B n) (n : ℤ)).hom.comp
        (skeletalCoordinates B.carrier n g).symm.toLinearMap) =
      Finsupp.lmapDomain ℤ ℤ (fun c : B.cells n => c.val) := by
  apply Finsupp.lhom_ext
  intro c k
  have h := skeletalCoordinates_disk B.carrier n g c k
  change skeletalCoordinates X n g
      (homologyMap (subcomplexSkeletalMap B n) (n : ℤ)
        ((skeletalCoordinates B.carrier n g).symm (Finsupp.single c k))) = _
  rw [← h, LinearEquiv.symm_apply_apply]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp]
  change skeletalCoordinates X n g (homologyMap
      (integralRelativeFunctor.map (characteristicPairMap (X := B.carrier) n c) ≫
        integralRelativeFunctor.map ((subcomplexInclusion B).onPair n)) (n : ℤ) (g k)) = _
  rw [← Functor.map_comp, characteristic_naturality, skeletalCoordinates_disk, h]
  exact (Finsupp.mapDomain_single (f := fun d : B.cells n => d.val) (a := c) (b := k)).symm

private lemma skeletalHomology_inclusion_apply (n : ℕ) (g : DiskOrientation.{u} n)
    (x : (ordinary ℤ ℤ (skeletalPair B.carrier n)).homology (n : ℤ)) :
    skeletalCoordinates X n g (homologyMap (subcomplexSkeletalMap B n) (n : ℤ) x) =
      Finsupp.mapDomain (fun c : B.cells n => c.val) (skeletalCoordinates B.carrier n g x) := by
  have h := LinearMap.congr_fun (skeletalHomology_inclusion_coordinates B n g)
    (skeletalCoordinates B.carrier n g x)
  change skeletalCoordinates X n g (homologyMap (subcomplexSkeletalMap B n) (n : ℤ)
    ((skeletalCoordinates B.carrier n g).symm (skeletalCoordinates B.carrier n g x))) = _ at h
  rwa [LinearEquiv.symm_apply_apply] at h

private lemma skeletalHomology_mono (n : ℕ) (g : DiskOrientation.{u} n) :
    Mono (homologyMap (subcomplexSkeletalMap B n) (n : ℤ)) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  apply (skeletalCoordinates B.carrier n g).injective
  apply Finsupp.mapDomain_injective (f := fun c : B.cells n => c.val) Subtype.val_injective
  rw [← skeletalHomology_inclusion_apply B n g, ← skeletalHomology_inclusion_apply B n g, h]

private lemma absoluteSkeletal_vanishing (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (n : ℕ) (j : ℤ) (h : j ≠ (n : ℤ)) :
    IsZero ((ordinary ℤ ℤ (skeletalPair Y n)).homology j) := by
  cases j with
  | ofNat j =>
    exact P202.Homology.cellularRelativeVanishing Y ℤ ℤ n j (fun e => h (congrArg Int.ofNat e))
  | negSucc j =>
    exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (skeletalPair Y n)
      (Int.negSucc j) (by omega)).2

private lemma layerVanishing (n : ℕ) (g : DiskOrientation.{u} n) (j : ℤ) (hj : j ≠ (n : ℤ)) :
    IsZero ((integralSkeletalLayer X B n).homology j) := by
  let S := skeletalSequence B n
  have hS := skeletalSequence_shortExact B n
  have hrel : (ComplexShape.down ℤ).Rel j (j - 1) := by
    change j - 1 + 1 = j
    omega
  have hex := hS.homology_exact₃ j (j - 1) hrel
  have hx := absoluteSkeletal_vanishing X n j hj
  apply hex.isZero_X₂ (hx.eq_of_src _ _)
  by_cases h : j - 1 = (n : ℤ)
  · have hm : Mono (homologyMap S.f (j - 1)) := by
      rw [h]
      exact skeletalHomology_mono B n g
    exact (cancel_mono (homologyMap S.f (j - 1))).mp
      ((hS.δ_comp j (j - 1) hrel).trans (by simp))
  · exact (absoluteSkeletal_vanishing B.carrier n (j - 1) h).eq_of_tgt _ _

private lemma layerProjection_epi (n : ℕ) :
    Epi (homologyMap (skeletalToLayer B n) (n : ℤ)) := by
  have hS := skeletalSequence_shortExact B n
  have hrel : (ComplexShape.down ℤ).Rel (n : ℤ) ((n : ℤ) - 1) := by
    change (n : ℤ) - 1 + 1 = n
    omega
  apply (hS.homology_exact₃ _ _ hrel).epi_f
  exact (absoluteSkeletal_vanishing B.carrier n ((n : ℤ) - 1) (by omega)).eq_of_tgt _ _

private abbrev cellHomologySequence (n : ℕ) : ShortComplex (ModuleCat.{u} ℤ) :=
  (skeletalSequence B n).map (HomologicalComplex.homologyFunctor _ _ (n : ℤ))

private lemma cellHomologySequence_exact (n : ℕ) : (cellHomologySequence B n).Exact :=
  (skeletalSequence_shortExact B n).homology_exact₂ (n : ℤ)

private lemma layerCoordinates (n : ℕ) (g : DiskOrientation.{u} n) :
    ∃ e : (integralSkeletalLayer X B n).homology (n : ℤ) ≃ₗ[ℤ]
      ({c : Cell X n // c ∉ B.cells n} →₀ ℤ),
      ∀ x, e (homologyMap (skeletalToLayer B n) (n : ℤ) x) =
        Finsupp.subtypeDomain (fun c => c ∉ B.cells n) (skeletalCoordinates X n g x) := by
  classical
  let H := cellHomologySequence B n
  let eX := skeletalCoordinates X n g
  let eB := skeletalCoordinates B.carrier n g
  let p : Set (Cell X n) := {c | c ∉ B.cells n}
  let r : H.X₂ ⟶ ModuleCat.of ℤ (p →₀ ℤ) :=
    ModuleCat.ofHom ((Finsupp.lsubtypeDomain p).comp eX.toLinearMap)
  have hr (x : H.X₂) (c : p) : r x c = eX x c.val := rfl
  have he := cellHomologySequence_exact B n
  have : Epi H.g := layerProjection_epi B n
  have hkill : H.f ≫ r = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    ext c
    change r (H.f x) c = 0
    rw [hr]
    change skeletalCoordinates X n g (homologyMap (subcomplexSkeletalMap B n) (n : ℤ) x) c.val = 0
    rw [skeletalHomology_inclusion_apply]
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨b, hb⟩ => c.property (hb ▸ b.property))
  let t := he.desc r hkill
  have ht (x : H.X₂) : t (H.g x) = r x := by
    exact congrArg (fun (f : H.X₂ ⟶ ModuleCat.of ℤ (p →₀ ℤ)) => f x) (he.g_desc r hkill)
  have hsurj := (ModuleCat.epi_iff_surjective H.g).mp inferInstance
  have hinj : Function.Injective t.hom := by
    apply (injective_iff_map_eq_zero t.hom).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := hsurj z
    have hzero : r x = 0 := (ht x).symm.trans hz
    obtain ⟨y, hy⟩ := (Finsupp.mem_range_mapDomain_iff
      (M := ℤ) (f := fun c : B.cells n => c.val) Subtype.val_injective (eX x)).mpr (by
        intro c hc
        have hn : c ∉ B.cells n := fun h => hc ⟨⟨c, h⟩, rfl⟩
        exact (hr x ⟨c, hn⟩).symm.trans (congrArg (fun v : p →₀ ℤ => v ⟨c, hn⟩) hzero))
    have hy' : H.f (eB.symm y) = x := by
      apply eX.injective
      change skeletalCoordinates X n g
        (homologyMap (subcomplexSkeletalMap B n) (n : ℤ) (eB.symm y)) = eX x
      rw [skeletalHomology_inclusion_apply]
      exact (congrArg (Finsupp.mapDomain (fun c : B.cells n => c.val))
        (eB.apply_symm_apply y)).trans hy
    exact hy' ▸ H.moduleCat_zero_apply (eB.symm y)
  have hont : Function.Surjective t.hom := by
    intro w
    refine ⟨H.g (eX.symm w.extendDomain), ?_⟩
    change t (H.g (eX.symm w.extendDomain)) = w
    rw [ht]
    ext c
    rw [hr, LinearEquiv.apply_symm_apply]
    simp [c.property]
  exact ⟨LinearEquiv.ofBijective t.hom ⟨hinj, hont⟩, ht⟩

private lemma layerBasis (n : ℕ) (g : DiskOrientation.{u} n) :
    ∃ b : Module.Basis {d : Cell X n // d ∉ B.cells n} ℤ
        ((integralSkeletalLayer X B n).homology (n : ℤ)),
      ∀ d, b d = homologyMap
        (integralRelativeFunctor.map (characteristicPairMap (X := X) n d.val) ≫
          skeletalToLayer B n) (n : ℤ) (g 1) := by
  classical
  obtain ⟨e, he⟩ := layerCoordinates B n g
  refine ⟨Finsupp.basisSingleOne.map e.symm, fun d => e.injective ?_⟩
  simp only [Module.Basis.map_apply, Finsupp.coe_basisSingleOne, LinearEquiv.apply_symm_apply]
  rw [homologyMap_comp, ModuleCat.comp_apply]
  let x : (ordinary ℤ ℤ (skeletalPair X n)).homology (n : ℤ) :=
    homologyMap (integralRelativeFunctor.map (characteristicPairMap n d.val)) (n : ℤ) (g 1)
  change Finsupp.single d 1 = e (homologyMap (skeletalToLayer B n) (n : ℤ) x)
  have hx : skeletalCoordinates X n g x = Finsupp.single d.val 1 :=
    skeletalCoordinates_disk X n g d.val 1
  rw [he, hx]
  ext c
  change Finsupp.single d (1 : ℤ) c = Finsupp.single d.val (1 : ℤ) c.val
  simp only [Finsupp.single_apply, Subtype.ext_iff]

end SkeletalSequence

/-- The successive relative skeletal quotient has the complementary cell classes
as its integral homology basis in the cellular degree. -/
theorem integralLayerCalculation : IntegralLayerCalculation.{u} := by
  intro X _ _ B n
  constructor
  · intro g
    obtain ⟨b, hb⟩ := layerBasis B n g
    refine ⟨b, fun d => ⟨integralRelativeFunctor.map (characteristicPairMap n d.val) ≫
      skeletalToLayer B n, ?_, hb d⟩⟩
    have h := projection_map_assoc intChains (characteristicPairMap n d.val) (skeletalToLayer B n)
    change projection intChains (referenceDiskPair.{u} n) ≫
      integralRelativeFunctor.map (characteristicPairMap n d.val) ≫ skeletalToLayer B n = _ at h
    exact h.trans (by rw [projection_skeletalToLayer])
  · obtain ⟨g⟩ := diskOrientation_nonempty.{u} n
    exact layerVanishing B n g

/-- Freeness with the prescribed index type, without an orientation parameter. -/
theorem integralSkeletalLayer_basis {X : Type u} [TopologicalSpace X] [CWStructure X]
    (B : Subcomplex X) (n : ℕ) :
    Nonempty (Module.Basis {d : Cell X n // d ∉ B.cells n} ℤ
      ((integralSkeletalLayer X B n).homology (n : ℤ))) := by
  obtain ⟨g⟩ := diskOrientation_nonempty.{u} n
  obtain ⟨b, _⟩ := (integralLayerCalculation X B n).1 g
  exact ⟨b⟩

end KTheoryFoundations.IntegralSkeletalLayers
