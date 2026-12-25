import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableCoefficients_RepresentedDuality
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Batteries.Tactic.OpenPrivate

/-! Stable ordinary coefficients and their comparison with cellular chains. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.CellularSpectrum.Specs (cellularComplex inducedHomology skeletonToSpectrum)
open JointGeometry.StableChains.Specs
  (Chains FilteredCW assembledChains assembledMap chainsDiagram chainsDiagramMap
    homology integralHomology modTwoHomology)

universe u v

namespace JointGeometry.StableCoefficients

open private homologyColimitIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange
open private ι_homologyColimitIso homologyColimitIso_natural cellularFiniteComparison
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum

/-- The comparison between the two ways of taking homology of the stabilized stages
identifies the canonical map out of the individual stage homology groups. -/
private theorem homologyColimitIso_hom (R : Type) [CommRing R] (E : Spectrum.{u}) (q : ℤ) :
    (homologyColimitIso R (chainsDiagram R E) q).hom = Specs.homologyToAssembled R E q := by
  unfold Specs.homologyToAssembled
  apply colimit.hom_ext
  intro n
  rw [ι_homologyColimitIso, colimit.ι_desc]
  rfl

/-- The two adjacent cellular differentials compute homology of the next
skeleton. Its inclusion then gives the homology of the whole spectrum. -/
private def cellularHomologyIso (R : Type v) [CommRing R] (E : FilteredCW.{u}) (q : ℤ) :
    (cellularComplex R E).homology q ≅ homology R E.spectrum q := by
  let K := E.skeleton (q + 1)
  let f := skeletonToSpectrum E (q + 1)
  let s := homologyColimitIso R (chainsDiagram R K) q
  let t := homologyColimitIso R (chainsDiagram R E.spectrum) q
  letI := CellularSpectrum.skeletalStabilization R E q (q + 1) le_rfl
  have eq : inducedHomology R f q ≫ t.hom = s.hom ≫ homologyMap (assembledMap R f) q :=
    homologyColimitIso_natural R (chainsDiagramMap R f) q
  have : IsIso (s.hom ≫ homologyMap (assembledMap R f) q) := eq ▸ inferInstance
  haveI := IsIso.of_isIso_comp_left s.hom (homologyMap (assembledMap R f) q)
  have hq : q + 1 - 1 = q := by omega
  let finite : (cellularComplex R E).homology q ≅ (assembledChains R K).homology q := by
    simpa only [hq] using cellularFiniteComparison R E (q + 1)
  exact finite ≪≫ asIso (homologyMap (assembledMap R f) q) ≪≫ t.symm

theorem integralComparisonUnrestricted : Specs.Expected.integralComparisonUnrestricted.{u} :=
  fun E q => ⟨cellularHomologyIso ℤ E q⟩

theorem integralComparison : Specs.Expected.integralComparison.{u} :=
  fun E _ q => integralComparisonUnrestricted E q

theorem fieldDualityUnrestricted : Specs.Expected.fieldDualityUnrestricted.{u} := by
  intro E q
  have comparison : Nonempty ((cellularComplex Specs.F₂ E).homology q ≅ modTwoHomology E.spectrum q) :=
    ⟨cellularHomologyIso Specs.F₂ E q⟩
  obtain ⟨e⟩ := comparison
  refine ⟨e, ?_⟩
  let transport : ((cellularComplex Specs.F₂ E).homology q →ₗ[Specs.F₂] Specs.F₂) ≃ₗ[Specs.F₂]
      (modTwoHomology E.spectrum q →ₗ[Specs.F₂] Specs.F₂) :=
    LinearEquiv.arrowCongr e.toLinearEquiv (LinearEquiv.refl Specs.F₂ Specs.F₂)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact transport.bijective.comp
    (P202.UniversalCoefficients.evaluation_bijective Specs.F₂ (cellularComplex Specs.F₂ E) q)

theorem fieldDuality : Specs.Expected.fieldDuality.{u} :=
  fun E _ q => fieldDualityUnrestricted E q

/-- Naturality identifies skeletal restriction with the dual of the skeletal homology map. -/
theorem skeletalConvergenceUnrestricted : Specs.Expected.skeletalConvergenceUnrestricted.{u} := by
  obtain ⟨p, comparison⟩ := RepresentedDuality.naturalDuality.{u}
  let := p
  obtain ⟨e, naturality⟩ := comparison
  intro D E hE q k hK hk
  let S := Specs.convenient (E.skeleton k) hK
  let T := Specs.convenient E.spectrum hE
  let f : S ⟶ T := ⟨skeletonToSpectrum E k⟩
  let skeletalHomologyMap := inducedHomology Specs.F₂ (skeletonToSpectrum E k) q
  let : IsIso skeletalHomologyMap := CellularSpectrum.skeletalStabilization Specs.F₂ E q k hk
  let dual : (modTwoHomology T.obj q →ₗ[Specs.F₂] Specs.F₂) ≃ₗ[Specs.F₂]
      (modTwoHomology S.obj q →ₗ[Specs.F₂] Specs.F₂) :=
    LinearEquiv.arrowCongr (asIso skeletalHomologyMap).symm.toLinearEquiv
      (LinearEquiv.refl Specs.F₂ Specs.F₂)
  change Function.Bijective (StableExact.Specs.restriction f (EM.Specs.spectrum D) q)
  apply ((e D S q).bijective.of_comp_iff' _).mp
  have commute : (e D S q) ∘ StableExact.Specs.restriction f (EM.Specs.spectrum D) q =
      dual ∘ e D T q := by
    funext a
    exact naturality D f q a
  rw [commute]
  exact dual.bijective.comp (e D T q).bijective

theorem skeletalConvergence : Specs.Expected.skeletalConvergence.{u} :=
  fun D E _ hE q k hK hk => skeletalConvergenceUnrestricted D E hE q k hK hk

/-- Compare represented classes and cellular cochains by evaluation in stable homology. -/
theorem representedComparisonUnrestricted : Specs.Expected.representedComparisonUnrestricted.{u} := by
  obtain ⟨p, comparison⟩ := RepresentedDuality.naturalDuality.{u}
  let := p
  obtain ⟨e, _⟩ := comparison
  refine ⟨p, ?_⟩
  intro D E hE q
  obtain ⟨i, hi⟩ := fieldDualityUnrestricted E q
  let transport : ((cellularComplex Specs.F₂ E).homology q →ₗ[Specs.F₂] Specs.F₂) ≃ₗ[Specs.F₂]
      (modTwoHomology E.spectrum q →ₗ[Specs.F₂] Specs.F₂) :=
    LinearEquiv.arrowCongr i.toLinearEquiv (LinearEquiv.refl Specs.F₂ Specs.F₂)
  let evaluate : (Specs.ModTwoCochains E).homology q →ₗ[Specs.F₂]
      (modTwoHomology E.spectrum q →ₗ[Specs.F₂] Specs.F₂) :=
    transport.toLinearMap.comp
      (P202Specs.UniversalCoefficients.evaluation Specs.F₂ Specs.F₂ (cellularComplex Specs.F₂ E) q)
  let cellularDuality := LinearEquiv.ofBijective evaluate hi
  exact ⟨(e D (Specs.convenient E.spectrum hE) q).trans cellularDuality.symm.toAddEquiv⟩

theorem representedComparison : Specs.Expected.representedComparison.{u} := by
  obtain ⟨p, comparison⟩ := representedComparisonUnrestricted.{u}
  exact ⟨p, fun D E _ hE q => comparison D E hE q⟩

theorem representedStableDuality : Specs.Expected.representedStableDuality.{u} := by
  obtain ⟨p, comparison⟩ := RepresentedDuality.naturalDuality.{u}
  obtain ⟨e, _⟩ := comparison
  exact ⟨p, fun D E _ q => ⟨e D E q⟩⟩

/-- The weak topology of a relative CW stage is compactly generated. -/
theorem filteredStage_isCGWH (E : FilteredCW.{u}) (n : ℕ) : IsCGWH (E.spectrum.stage n) := by
  let := E.hausdorff n
  let := E.cells n
  refine ⟨uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_, weakHausdorff_of_t2⟩
  apply Topology.RelCWComplex.closed' s (Set.subset_univ s)
  refine ⟨fun d j => ?_, Set.Subsingleton.isClosed (Set.subsingleton_singleton.anti Set.inter_subset_right)⟩
  let disk := Metric.closedBall (0 : Fin d → ℝ) 1
  let : CompactSpace disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : C(ULift.{u} disk, E.spectrum.stage n) :=
    ⟨fun x => Topology.RelCWComplex.map d j x.down.val,
      (continuousOn_iff_continuous_domRestrict.mp
        (Topology.RelCWComplex.continuousOn d j)).comp continuous_uliftDown⟩
  have hc := (hs (CompHaus.of (ULift.{u} disk)) g).isCompact.image g.continuous
  convert hc.isClosed using 1
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    exact ⟨ULift.up ⟨z, hz⟩, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.down.val, z.down.property, rfl⟩

/-- The actual subspace topology on each skeleton is compactly generated. -/
theorem filteredSkeleton_isCGWH (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    IsCGWH ((E.skeleton k).stage n) := by
  let := E.hausdorff n
  let := E.cells n
  let : UCompactlyGeneratedSpace.{u} (E.spectrum.stage n) := (filteredStage_isCGWH E n).1
  have hclosed : IsClosed (E.skel k n) := Topology.RelCWComplex.Subcomplex.closed _
  change UCompactlyGeneratedSpace.{u} (E.skel k n) ∧ WeakHausdorff.{u} (E.skel k n)
  refine ⟨uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_, weakHausdorff_of_t2⟩
  apply hclosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
  apply UCompactlyGeneratedSpace.isClosed
  rintro K ⟨a, ha⟩
  let p := a ⁻¹' E.skel k n
  have hp : IsClosed p := hclosed.preimage ha
  let : CompactSpace p := isCompact_iff_compactSpace.mp hp.isCompact
  let b : C(p, E.skel k n) :=
    ⟨fun x => ⟨a x, x.property⟩, (ha.comp continuous_subtype_val).subtype_mk _⟩
  have hc := (hs (CompHaus.of p) b).isCompact.image continuous_subtype_val
  convert hc.isClosed using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change y.val = a x at he
    have hx : x ∈ p := by
      change a x ∈ E.skel k n
      rw [← he]
      exact y.property
    have hb : b ⟨x, hx⟩ = y := Subtype.ext he.symm
    exact ⟨⟨x, hx⟩, (congrArg (· ∈ s) hb).mpr hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨b y, hy, rfl⟩

open CellularSpectrum.Specs (stageLayer)

/-- Stable integral cellular groups have no two-torsion. A representative
and any relation on it can be moved to a stage of positive cell dimension. -/
private theorem cellularTwoRegular
    (E : FilteredCW.{u}) (k : ℤ) (x : E.layer ℤ k) (hx : (2 : ℤ) • x = 0) :
    x = 0 := by
  have stageRegular (n : ℕ) (hn : 0 < k + (n : ℤ)) :
      ∀ y : stageLayer ℤ E k n, (2 : ℤ) • y = 0 → y = 0 := by
    let d := (k + (n : ℤ)).toNat
    have hd : 0 < d := by omega
    have hk : (d : ℤ) - n = k := by omega
    obtain ⟨A⟩ := CellularSpectrum.stagePresentation E n
    obtain ⟨φ, hfree, _⟩ := CellularSpectrum.stageCellularAssembly ℤ E n A
    obtain ⟨basis⟩ := hfree d
    rw [← hk]
    intro y hy
    let b := (φ d hd).symm.toLinearEquiv.trans basis
    apply b.injective
    have hz : (2 : ℤ) • b y = 0 := by rw [← map_zsmul, hy, map_zero]
    rw [map_zero]
    ext j
    have hj := DFunLike.congr_fun hz j
    change (2 : ℤ) * b y j = 0 at hj
    exact (mul_eq_zero.mp hj).resolve_left (by norm_num)
  obtain ⟨e, stages⟩ := CellularSpectrum.layerAssembly ℤ E k
  let f := E.skelInclusion (show k - 1 ≤ k by omega)
  let D := cokernel (chainsDiagramMap ℤ f) ⋙ homologyFunctor _ _ k
  change colimit D ≅ E.layer ℤ k at e
  let T := D ⋙ forget (ModuleCat.{u} ℤ)
  have : PreservesFilteredColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) :=
    ⟨fun _ _ _ => ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
      (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
        (F ⋙ forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}))⟩⟩
  have : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u} ℤ)) :=
    Limits.comp_preservesFilteredColimits (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
      (forget AddCommGrpCat.{u})
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} ℤ)) :=
    Limits.preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u}
      (forget (ModuleCat.{u} ℤ))
  have hc := isColimitOfPreserves (forget (ModuleCat.{u} ℤ)) (colimit.isColimit D)
  let z := e.inv x
  obtain ⟨n, y, hy⟩ := Types.jointly_surjective_of_isColimit hc z
  change colimit.ι D n y = z at hy
  have hy₂ : colimit.ι D n ((2 : ℤ) • y) = colimit.ι D n 0 := by
    rw [map_zsmul, hy, map_zero]
    change (2 : ℤ) • e.inv x = 0
    rw [← map_zsmul, hx, map_zero]
  have hmatch : ∃ (l : ℕ) (a : n ⟶ l), D.map a ((2 : ℤ) • y) = D.map a 0 :=
    (Types.FilteredColimit.isColimit_eq_iff' (F := T) hc _ _).mp hy₂
  obtain ⟨l, a, ha⟩ := hmatch
  let m := l + (-k).toNat + 1
  let b : l ⟶ m := homOfLE (by dsimp [m]; omega)
  let c := a ≫ b
  have hz : (2 : ℤ) • D.map c y = 0 := by
    rw [← map_zsmul, Functor.map_comp, ModuleCat.comp_apply, ha, map_zero, map_zero]
  obtain ⟨i, _⟩ := stages m
  change D.obj m ≅ stageLayer ℤ E k m at i
  have hi : (2 : ℤ) • i.hom (D.map c y) = 0 := by rw [← map_zsmul, hz, map_zero]
  have hz' : D.map c y = 0 := i.toLinearEquiv.injective
    ((stageRegular m (by dsimp [m]; omega) _ hi).trans (map_zero i.toLinearEquiv).symm)
  have hcomm := congrArg (fun g : D.obj n ⟶ colimit D => g y) (colimit.w D c)
  change colimit.ι D m (D.map c y) = colimit.ι D n y at hcomm
  rw [hz', map_zero, hy] at hcomm
  apply e.symm.toLinearEquiv.injective
  change z = e.inv (0 : E.layer ℤ k)
  rw [map_zero]
  exact hcomm.symm

private theorem twoId_apply (M : ModuleCat.{u} ℤ) (x : M) :
    ((2 : ℤ) • 𝟙 M) x = (2 : ℤ) • x := by
  change (((2 : ℤ) • 𝟙 M).hom) x = _
  rw [ModuleCat.hom_zsmul, ModuleCat.hom_id]
  exact map_zsmul (LinearMap.applyₗ (R := ℤ) (M₂ := ↥M) x)
    (2 : ℤ) (LinearMap.id : M →ₗ[ℤ] M)

private theorem modTwoQuotient_zero_iff {G : Type u} [AddCommGroup G] (x : G) :
    ModN.mkQ 2 x = 0 ↔ ∃ y : G, (2 : ℤ) • y = x := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

private theorem modTwoQuotient_surjective (G : Type u) [AddCommGroup G] :
    Function.Surjective (ModN.mkQ 2 : G →+ ModN G 2) :=
  Submodule.Quotient.mk_surjective _

private abbrev ChainsZ := Chains.{u,0} ℤ

open private diagramReduction extendReductionComponent extendReductionComponent_eq
  augmentedReduction freeReduction_apply assembledReduction stage_assembledReduction
  complexReductionSequence assembledReduction_shortExact homologyMap_two two_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange

open P202Specs.SingularChains in
/-- The stage map is reduction in the specified augmented coordinates. -/
private theorem diagramReduction_coordinates (E : Spectrum.{u}) (n a : ℕ) :
    (Specs.stageChainIso ℤ E n a).inv ≫
      ((diagramReduction E).app n).f (-1 + (a : ℤ) - n) ≫
      Specs.resTwo.map (Specs.stageChainIso Specs.F₂ E n a).hom =
        (augmentedReduction (E.stage n).space).f a := by
  let X := (E.stage n).space
  let d := degreeEmbedding (-1)
  let i : ℤ := -1 + (a : ℤ) - n
  have hi : d.f a = i + n := by change -1 + (a : ℤ) = i + n; dsimp [i]; omega
  let e := (augmentedShifted ℤ ℤ X).extendXIso d hi
  let m := (augmentedShifted Specs.F₂ Specs.F₂ X).extendXIso d hi
  change e.inv ≫ extendReductionComponent d (augmentedReduction X) (i + n) ≫
    Specs.resTwo.map m.hom = (augmentedReduction X).f a
  rw [extendReductionComponent_eq d _ hi]
  change e.inv ≫ (e.hom ≫ (augmentedReduction X).f a ≫ Specs.resTwo.map m.inv) ≫
    Specs.resTwo.map m.hom = (augmentedReduction X).f a
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Specs.resTwo.map_comp, Iso.inv_hom_id, Specs.resTwo.map_id]
  exact Category.comp_id _

open P202Specs.SingularChains in
private theorem diagramReduction_isSimplexReduction (E : Spectrum.{u}) :
    Specs.IsSimplexReduction E (diagramReduction E) := by
  constructor
  · intro n x
    let X := (E.stage n).space
    let eval (f : (augmentedShifted ℤ ℤ X).X 0 ⟶
        Specs.resTwo.obj ((augmentedShifted Specs.F₂ Specs.F₂ X).X 0)) : Specs.F₂ :=
      (show ULift.{u} Specs.F₂ from f x).down
    exact (congrArg eval (diagramReduction_coordinates E n 0)).trans rfl
  · intro n a x σ
    let X := (E.stage n).space
    let eval (f : (augmentedShifted ℤ ℤ X).X (a + 1) ⟶
        Specs.resTwo.obj ((augmentedShifted Specs.F₂ Specs.F₂ X).X (a + 1))) : Specs.F₂ :=
      (show Simplex X a →₀ Specs.F₂ from f x) σ
    exact (congrArg eval (diagramReduction_coordinates E n (a + 1))).trans (freeReduction_apply x σ)

private theorem assembledReduction_eq (E : Spectrum.{u}) :
    colimMap (diagramReduction E) ≫
      colimit.desc _ (Specs.resTwoChains.mapCocone (colimit.cocone (chainsDiagram Specs.F₂ E))) =
      assembledReduction E := by
  apply colimit.hom_ext
  intro n
  rw [ι_colimMap_assoc, colimit.ι_desc, stage_assembledReduction]
  rfl

private theorem exact_transport {A B C A' B' C' : ModuleCat.{u} ℤ}
    (a : A' ≅ A) (b : B' ≅ B) (c : C' ≅ C) {f : A ⟶ B} {g : B ⟶ C}
    (h : Function.Exact f g) :
    Function.Exact (a.hom ≫ f ≫ b.inv) (b.hom ≫ g ≫ c.inv) := by
  intro x
  change c.inv (g (b.hom x)) = 0 ↔ x ∈ Set.range (a.hom ≫ f ≫ b.inv)
  have hz : c.inv (g (b.hom x)) = 0 ↔ g (b.hom x) = 0 :=
    map_eq_zero_iff c.symm.toLinearEquiv c.symm.toLinearEquiv.injective
  rw [hz, h]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨a.inv y, ?_⟩
    change b.inv (f (a.hom (a.inv y))) = x
    rw [show a.hom (a.inv y) = y from a.toLinearEquiv.apply_symm_apply y, hy]
    exact b.toLinearEquiv.symm_apply_apply x
  · rintro ⟨y, rfl⟩
    exact ⟨a.hom y, (b.toLinearEquiv.apply_symm_apply (f (a.hom y))).symm⟩

private theorem two_transport {M N : ModuleCat.{u} ℤ} (e : M ≅ N) :
    e.hom ≫ ((2 : ℤ) • 𝟙 N) ≫ e.inv = (2 : ℤ) • 𝟙 M := by
  rw [← Category.assoc, two_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem quotientInjection {M : ModuleCat.{u} ℤ} {N : ModuleCat.{u} Specs.F₂}
    (r : M ⟶ Specs.resTwo.obj N) (hr : Function.Exact ((2 : ℤ) • 𝟙 M) r) :
    ∃ j : ModN M 2 →ₗ[Specs.F₂] N, Function.Injective j ∧
      ∀ x, j (ModN.mkQ 2 x) = r x := by
  let rAdd : M →+ N := r.hom.toAddMonoidHom
  have hkill (x : M) : 2 • rAdd x = 0 := by
    have hz := hr.apply_apply_eq_zero x
    rw [twoId_apply, map_zsmul] at hz
    exact (natCast_zsmul (rAdd x) 2).symm.trans hz
  let j := (ModN.liftEquiv' (n := 2) (G := ↥M) (H := ↥N)).symm ⟨rAdd, hkill⟩
  have hj (x : M) : j (ModN.mkQ 2 x) = r x := rfl
  refine ⟨j, (injective_iff_map_eq_zero j).mpr ?_, hj⟩
  intro z hz
  obtain ⟨x, rfl⟩ := modTwoQuotient_surjective M z
  rw [hj, hr] at hz
  obtain ⟨y, rfl⟩ := hz
  exact (modTwoQuotient_zero_iff _).mpr ⟨y, twoId_apply M y⟩

/-- Transport the relevant part of the long exact sequence through the homology
comparisons, using the specified maps in every degree. -/
private theorem coefficientHomologyExactness
    {C K : ChainsZ.{u}} {g : C ⟶ K} {zero : ((2 : ℤ) • 𝟙 C) ≫ g = 0}
    (hs : (ShortComplex.mk ((2 : ℤ) • 𝟙 C) g zero).ShortExact)
    {A : ℤ → ModuleCat.{u} ℤ} {B : ℤ → ModuleCat.{u} Specs.F₂}
    (e : ∀ q, A q ≅ C.homology q) (b : ∀ q, K.homology q ≅ Specs.resTwo.obj (B q)) (q : ℤ) :
    let r := (e q).hom ≫ homologyMap g q ≫ (b q).hom
    let δ := (b q).inv ≫ hs.δ q (q - 1) (by change q - 1 + 1 = q; omega) ≫ (e (q - 1)).inv
    ∃ j : ModN (A q) 2 →ₗ[Specs.F₂] B q,
      Function.Injective j ∧ (∀ x, j (ModN.mkQ 2 x) = r x) ∧
      Function.Exact ((2 : ℤ) • 𝟙 (A q)) r ∧ Function.Exact r δ ∧
      Function.Exact δ ((2 : ℤ) • 𝟙 (A (q - 1))) := by
  intro r δ
  have hrel : (ComplexShape.down ℤ).Rel q (q - 1) := by change q - 1 + 1 = q; omega
  have h₂ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs.homology_exact₂ q)
  have h₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs.homology_exact₃ q _ hrel)
  have h₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs.homology_exact₁ q _ hrel)
  change Function.Exact (homologyMap ((2 : ℤ) • 𝟙 C) q) (homologyMap g q) at h₂
  change Function.Exact (homologyMap g q) (hs.δ q (q - 1) hrel) at h₃
  change Function.Exact (hs.δ q (q - 1) hrel) (homologyMap ((2 : ℤ) • 𝟙 C) (q - 1)) at h₁
  rw [homologyMap_two] at h₂ h₁
  have hr := exact_transport (e q) (e q) (b q).symm h₂
  have hd := exact_transport (b q).symm (e (q - 1)) (e (q - 1)) h₁
  rw [two_transport] at hr hd
  obtain ⟨j, hj, hfactor⟩ := quotientInjection r hr
  exact ⟨j, hj, hfactor, hr, exact_transport (e q) (b q).symm (e (q - 1)) h₃, hd⟩

theorem stableCoefficientSequence : Specs.Expected.stableCoefficientSequence.{u} := by
  intro E
  refine ⟨diagramReduction E, diagramReduction_isSimplexReduction E, ?_⟩
  intro C D rC
  have hmap : rC = assembledReduction E := assembledReduction_eq E
  have hz : ((2 : ℤ) • 𝟙 C) ≫ rC = 0 :=
    (congrArg (((2 : ℤ) • 𝟙 C) ≫ ·) hmap).trans
      (complexReductionSequence (assembledReduction E)).zero
  have shortExactFor (r : C ⟶ Specs.resTwoChains.obj D)
      (w : ((2 : ℤ) • 𝟙 C) ≫ r = 0) (h : r = assembledReduction E) :
      (ShortComplex.mk ((2 : ℤ) • 𝟙 C) r w).ShortExact := by
    subst r
    exact assembledReduction_shortExact E
  have hs := shortExactFor rC hz hmap
  let e (q : ℤ) := homologyColimitIso ℤ (chainsDiagram ℤ E) q
  let m (q : ℤ) := homologyColimitIso Specs.F₂ (chainsDiagram Specs.F₂ E) q
  let b (q : ℤ) := (D.sc q).mapHomologyIso Specs.resTwo ≪≫
    Specs.resTwo.mapIso (m q).symm
  refine ⟨hz, hs, e, m, homologyColimitIso_hom ℤ E, homologyColimitIso_hom Specs.F₂ E, ?_⟩
  intro q
  exact coefficientHomologyExactness (A := integralHomology E) (B := modTwoHomology E) hs e b q

open private layerReduction layerReduction_boundary layerReduction_cokernel
  cellular_d_pred moduleReductionSequence
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange

/-- The cellular coefficient map is induced by reduction on the successive
skeletal pairs. Compatibility with their connecting maps gives a chain map. -/
private def cellularReduction (E : FilteredCW.{u}) :
    cellularComplex ℤ E ⟶ Specs.resTwoChains.obj (cellularComplex Specs.F₂ E) where
  f := layerReduction E
  comm' i j hij := by
    have hj : j = i - 1 := by change j + 1 = i at hij; omega
    subst j
    change layerReduction E i ≫ Specs.resTwo.map ((cellularComplex Specs.F₂ E).d i (i - 1)) =
      (cellularComplex ℤ E).d i (i - 1) ≫ layerReduction E (i - 1)
    rw [cellular_d_pred Specs.F₂ E i, cellular_d_pred ℤ E i]
    exact (layerReduction_boundary E i).symm

private theorem cellularReduction_shortExact (E : FilteredCW.{u}) :
    (complexReductionSequence (cellularReduction E)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun k => ?_)
  let S := moduleReductionSequence (layerReduction E k)
  change S.ShortExact
  have hc := layerReduction_cokernel E k (CellularSpectrum.layerVanishing ℤ E k (k - 1) (by omega))
  refine ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel hc)
    ((ModuleCat.mono_iff_injective _).mpr ?_) (Cofork.IsColimit.epi hc)
  intro x y hxy
  apply sub_eq_zero.mp
  apply cellularTwoRegular E k
  change ((2 : ℤ) • 𝟙 (E.layer ℤ k)) x = ((2 : ℤ) • 𝟙 (E.layer ℤ k)) y at hxy
  rw [twoId_apply, twoId_apply] at hxy
  rw [zsmul_sub, hxy, sub_self]

theorem coefficientSequence : Specs.Expected.coefficientSequence.{u} := by
  intro E _ C S
  let f : C ⟶ C := (2 : ℤ) • 𝟙 C
  let T := complexReductionSequence (cellularReduction E)
  have hT : T.ShortExact := cellularReduction_shortExact E
  have : Mono f := hT.mono_f
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) (inferInstanceAs (Mono f))
      (inferInstanceAs (Epi (cokernel.π f)))
  let σ : S.X₃ ≅ Specs.resTwoChains.obj (cellularComplex Specs.F₂ E) :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hT.gIsCokernel
  let e (q : ℤ) := Classical.choice (integralComparisonUnrestricted E q)
  have modTwoComparison (q : ℤ) :
      Nonempty ((cellularComplex Specs.F₂ E).homology q ≅ modTwoHomology E.spectrum q) :=
    ⟨cellularHomologyIso Specs.F₂ E q⟩
  let m (q : ℤ) : S.X₃.homology q ≅ Specs.resTwo.obj (modTwoHomology E.spectrum q) :=
    homologyMapIso σ q ≪≫ ((cellularComplex Specs.F₂ E).sc q).mapHomologyIso Specs.resTwo ≪≫
      Specs.resTwo.mapIso (Classical.choice (modTwoComparison q))
  refine ⟨hS, e, m, fun q => ?_⟩
  obtain ⟨j, hj, hjr, _, hrδ, hδ⟩ := coefficientHomologyExactness
    (C := C) (K := S.X₃) (g := S.g) (zero := S.zero)
    (A := integralHomology E.spectrum) (B := modTwoHomology E.spectrum) hS
    (fun k => (e k).symm) m q
  exact ⟨j, hj, hjr, hrδ, hδ⟩

end JointGeometry.StableCoefficients
