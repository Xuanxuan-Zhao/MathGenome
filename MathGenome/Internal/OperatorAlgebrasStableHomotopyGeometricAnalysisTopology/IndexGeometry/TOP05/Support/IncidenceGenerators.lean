import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceSuspension
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202.Cellular
open P202Specs.CellularChains P202.Homology.CellLocalization
open P202Specs.GoodPairQuotient Set Topology
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec IncidenceSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev RH (n : ℕ) := relativeHomologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

-- A quotient presentation with a possibly disjoint basepoint.
private theorem collapseIso {P : Pair.{u}} {Y : BasedSpace.{u}}
    (q : P ⟶ basePair Y)
    (hb : ∀ x, q.map x = Y.point ↔ x ∈ P.subspace)
    (hf : ∀ x y, q.map x = q.map y → x = y ∨ x ∈ P.subspace)
    (hs : ∀ y : Y, y = Y.point ∨ ∃ x, q.map x = y)
    (ho : ∀ U : Set Y, IsOpen (q.map ⁻¹' U) → IsOpen U)
    (hc : IsClosed P.subspace) (V : Set P.space) (hv : IsOpen V)
    (hd : StrongDeformationRetracts P.subspace V) (n : ℕ) :
    IsIso ((RH n).map q) := by
  by_cases hn : P.subspace.Nonempty
  · obtain ⟨ha,H,hz,he,hfix⟩ := hd
    let D : Data := ⟨P, hn, hc, V, hv, ha,
      ⟨fun z => H z.swap, H.continuous.comp continuous_swap⟩, hz, he, fun t x => hfix x t⟩
    have hi : IsIso ((RH n).map (quotientPairMap P)) := by
      have h := quotientIso D
      exact (quasiIsoAt_iff_isIso_homologyMap _ (n : ℤ)).mp
        ((quasiIso_iff _).mp h _)
    let b : (quotientPair P).space → Y := Quotient.lift (s := collapseSetoid P) q.map (by
      intro x y h
      rcases h with rfl|⟨hx,hy⟩
      · rfl
      exact ((hb x).mpr hx).trans ((hb y).mpr hy).symm)
    have bij : Function.Bijective b := by
      constructor
      · intro x y
        obtain ⟨a,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective x
        obtain ⟨c,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective y
        intro h
        apply (P202.GoodPairQuotient.quotient_eq_iff P a c).mpr
        exact (hf a c h).imp_right fun ha => ⟨ha, (hb c).mp
          ((show q.map a = q.map c from h).symm.trans ((hb a).mpr ha))⟩
      · intro y
        rcases hs y with rfl|⟨x,rfl⟩
        · obtain ⟨x,hx⟩ := hn
          exact ⟨quotientProjection P x,(hb x).mpr hx⟩
        exact ⟨quotientProjection P x,rfl⟩
    let e := (Equiv.ofBijective b bij).toHomeomorph fun U => by
      rw [← (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).isCoinducing.isOpen_preimage]
      exact ⟨ho U, fun h => h.preimage q.map.hom.continuous⟩
    let i := P202.GoodPairQuotient.pairIsoOfHomeomorph (quotientPair P) (basePair Y) e (by
      intro y
      obtain ⟨x,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective y
      constructor
      · rintro ⟨z,hz,h⟩
        exact (congrArg b h).symm.trans ((hb z).mpr hz)
      exact fun h => ⟨x,(hb x).mp h,rfl⟩)
    have eq : q = quotientPairMap P ≫ i.hom := by apply PairMap.ext; rfl
    rw [eq,Functor.map_comp]
    infer_instance
  · have hne (x : P.space) : q.map x ≠ Y.point := fun h => hn ⟨x,(hb x).mp h⟩
    have cl : IsClosed ({Y.point} : Set Y) := by
      apply isOpen_compl_iff.mp
      apply ho
      rw [show q.map ⁻¹' ({Y.point} : Set Y)ᶜ = univ from eq_univ_of_forall (fun x => hne x)]
      exact isOpen_univ
    have op : IsOpen ({Y.point} : Set Y) := by
      apply ho
      rw [show q.map ⁻¹' ({Y.point} : Set Y) = ∅ from eq_empty_of_forall_notMem (fun x => hne x)]
      exact isOpen_empty
    let D : P202Specs.Excision.Data := ⟨basePair Y,{Y.point},Subset.rfl,by
      change closure ({Y.point} : Set Y) ⊆ interior {Y.point}
      rw [cl.closure_eq,op.interior_eq]⟩
    let b : P.space → D.excised.space := fun x => ⟨q.map x,hne x⟩
    have bij : Function.Bijective b := by
      constructor
      · exact fun x y h => (hf x y (congrArg Subtype.val h)).resolve_right (fun hx => hn ⟨x,hx⟩)
      · intro y
        obtain ⟨x,hx⟩ := (hs y.val).resolve_left y.property
        exact ⟨x,Subtype.ext hx⟩
    let e := (Equiv.ofBijective b bij).toHomeomorphOfContinuousOpen
      (q.map.hom.continuous.subtype_mk _) (by
        intro U hU
        have h : IsOpen (q.map '' U) := by
          apply ho
          rwa [preimage_image_eq _ (show Function.Injective q.map from
            fun x y h => (hf x y h).resolve_right (fun hx => hn ⟨x,hx⟩))]
        have eq : b '' U = Subtype.val ⁻¹' (q.map '' U) := by
          ext y
          exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,congrArg Subtype.val h⟩,
            fun ⟨x,hx,h⟩ => ⟨x,hx,Subtype.ext h⟩⟩
        change IsOpen (b '' U)
        rw [eq]
        exact h.preimage continuous_subtype_val)
    let i := P202.GoodPairQuotient.pairIsoOfHomeomorph P D.excised e fun x => (hb x).symm
    have hi : IsIso ((RH n).map D.inclusion) := P202.Homology.Coefficients.excision ℤ ℤ D n
    have eq : q = i.hom ≫ D.inclusion := by apply PairMap.ext; rfl
    rw [eq,Functor.map_comp]
    infer_instance

variable {B F : FinCW.{u}}

private theorem layerIso (G : Geometry B) (n : ℕ) :
    IsIso ((RH n).map (layerPair G n)) := by
  let L := G.L n
  have lo : sk B (n-1) = skeletonLT B.X n := by simp [sk]
  let back : C(↥(sk B n),(skeletalPair B.X n).space) :=
    ⟨fun x => ⟨x.val,(skUpper B n).le x.property⟩, continuous_subtype_val.subtype_mk _⟩
  refine collapseIso (layerPair G n) ?_ ?_ ?_ ?_ (lowerSkeleton_closed B.X n) _
    (collarNeighborhood_open B.X n) (collarNeighborhood_deformation B.X n) n
  · intro x
    exact (L.base (intoSk B n x)).trans (by rw [lo]; rfl)
  · intro x y h
    rcases L.sep (intoSk B n x) (intoSk B n y) h with e|e
    · exact .inl (congrArg back e)
    rw [lo] at e
    exact .inr e
  · intro y
    obtain ⟨x,rfl⟩ := L.quot.surjective y
    cases x with
    | inl x => exact .inr ⟨back x,rfl⟩
    | inr x => cases x; exact .inl L.q.point_eq
  · intro U h
    apply L.quot.isCoinducing.isOpen_preimage.mp
    exact isOpen_sum_iff.mpr ⟨h.preimage back.continuous,isOpen_discrete _⟩

open JointGeometry.StableExact P202.Topology.Collar
open private sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point
  sphereIdentityLoop_eq_point from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private sphereT2 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree

private lemma diskBase (n : ℕ) (x : Disk n) :
    diskSphere.{u} n x = (sphStage n).point ↔ ‖x.val‖ = 1 := by
  let d := (HCubeSphere.disk n).choose
  have h := (HCubeSphere.disk n).choose_spec (d.symm x)
  change (d _).val ∈ _ ↔ _ at h
  rw [Homeomorph.apply_symm_apply] at h
  have k : diskSphere.{u} n x = (sphStage n).point ↔ x.val ∈ P202.Cellular.Sphere n :=
    Iff.trans ⟨sphereIdentityLoop_eq_point n _,GenLoop.boundary _ _⟩ h.symm
  simpa only [Metric.mem_sphere,dist_zero_right] using k

def diskPairMap (n : ℕ) : referenceDiskPair.{u} n ⟶ basePair (sphStage n) where
  map := TopCat.ofHom ⟨fun z => diskSphere n z.down,
    (diskSphere n).continuous.comp continuous_uliftDown⟩
  mapsTo := fun x h => (diskBase n x.down).mpr h

private def annulus (n : ℕ) : Set (referenceDiskPair.{u} n).space :=
  {x | 1 / 2 < ‖x.down.val‖}

private lemma retractAnnulus (n : ℕ) :
    StrongDeformationRetracts (referenceDiskPair.{u} n).subspace (annulus n) := by
  let e : annulus.{u} n ≃ₜ OuterDisk n :=
    { toFun := fun x => ⟨x.val.down,x.property⟩
      invFun := fun x => ⟨⟨x.val⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨?_, ⟨fun p => e.symm (outerDiskDeformation n (e p.1,p.2)),
    e.symm.continuous.comp ((outerDiskDeformation n).continuous.comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd))⟩, ?_, ?_, ?_⟩
  · intro x hx
    change 1 / 2 < ‖x.down.val‖
    change ‖x.down.val‖ = 1 at hx
    rw [hx]
    norm_num
  · exact fun x => congrArg e.symm (outerDiskDeformation_zero n (e x))
  · exact fun x => outerDiskDeformation_one n (e x)
  · exact fun x t h => congrArg e.symm (outerDiskDeformation_fixed n (e x) t h)

private theorem diskIso (n : ℕ) : IsIso ((RH n).map (diskPairMap.{u} n)) := by
  let d := (HCubeSphere.disk n).choose
  have hs (y : sphStage.{u} n) : y = (sphStage n).point ∨ ∃ x, diskSphere n x = y := by
    rcases sphereIdentityLoop_surj_or_point n y with e|⟨v,rfl⟩
    · exact .inl e
    refine .inr ⟨d v,?_⟩
    change sphereIdentityLoop n (d.symm (d v)) = _
    rw [Homeomorph.symm_apply_apply]
  have c : Continuous (fun x : (referenceDiskPair.{u} n).space => ‖x.down.val‖) :=
    (continuous_subtype_val.comp continuous_uliftDown).norm
  refine collapseIso (diskPairMap n) (fun x => diskBase n x.down) ?_ ?_ ?_
    (isClosed_eq c continuous_const) _ (isOpen_lt continuous_const c) (retractAnnulus n) n
  · intro x y h
    rcases sphereIdentityLoop_fibers n (d.symm x.down) (d.symm y.down) h with e|⟨hx,_⟩
    · exact .inl (ULift.ext (d.symm.injective e))
    exact .inr ((diskBase.{u} n x.down).mp (GenLoop.boundary (sphereIdentityLoop n) _ hx))
  · intro y
    exact (hs y).imp_right fun ⟨x,h⟩ => ⟨⟨x⟩,h⟩
  · intro U h
    let : T2Space (sphStage.{u} n) := sphereT2 n
    let p : C(Unit ⊕ Disk n,sphStage.{u} n) :=
      ⟨Sum.elim (fun _ => (sphStage n).point) (diskSphere n),
        continuous_const.sumElim (diskSphere n).continuous⟩
    have hp : IsQuotientMap p := by
      apply IsQuotientMap.of_surjective_continuous _ p.continuous
      intro y
      rcases hs y with rfl|⟨x,rfl⟩
      · exact ⟨.inl (),rfl⟩
      exact ⟨.inr x,rfl⟩
    apply hp.isCoinducing.isOpen_preimage.mp
    exact isOpen_sum_iff.mpr ⟨isOpen_discrete _, h.preimage continuous_uliftUp⟩

private def isoAdd {A C : ModuleCat.{u} ℤ} (f : A ⟶ C) (h : IsIso f) : A ≃+ C :=
  (LinearEquiv.ofBijective f.hom ((ConcreteCategory.isIso_iff_bijective _).mp h)).toAddEquiv

def layerEquiv (G : Geometry B) (n : ℕ) :
    chainGroup B.X ℤ ℤ n ≃+ R n (G.L n).obj.val :=
  isoAdd _ (layerIso G n)

def sphereGenerator (n : ℕ) : ℤ ≃+ R n (sphStage.{u} n) :=
  (Chains.diskOrientation n).toAddEquiv.trans (isoAdd _ (diskIso n))

private def basedPairMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    basePair X ⟶ basePair Y :=
  ⟨TopCat.ofHom f.hom, by rintro _ rfl; exact f.point_eq⟩

lemma layerNatural {G : Geometry B} {K : Geometry F} {f : CellularMap B.X F.X}
    (m : Induced G K f) (n : ℕ) (x : chainGroup B.X ℤ ℤ n) :
    layerEquiv K n (cellularDegreeMap ℤ ℤ f n x) =
      Rmap n (m.l n) (layerEquiv G n x) := by
  have e : f.onPair n ≫ layerPair K n = layerPair G n ≫ basedPairMap (m.l n) := by
    apply PairMap.ext
    ext z
    exact (m.eqL n (intoSk B n z)).symm
  change ((RH n).map (f.onPair n) ≫ (RH n).map (layerPair K n)) x =
    ((RH n).map (layerPair G n) ≫ (RH n).map (basedPairMap (m.l n))) x
  rw [← Functor.map_comp,← Functor.map_comp,e]

lemma layerSingle (G : Geometry B) (n : ℕ) (i : Cell B.X n)
    (a : BasedMap (sphStage n) (G.L n).obj.val)
    (ha : ∀ z, a (diskSphere n z) = (layerPair G n).map ((characteristicPairMap n i).map ⟨z⟩))
    (r : ℤ) :
    layerEquiv G n ((Chains.cellCoordinates B.X n).symm (Finsupp.single i r)) =
      Rmap n a (sphereGenerator n r) := by
  have e : characteristicPairMap n i ≫ layerPair G n = diskPairMap n ≫ basedPairMap a := by
    apply PairMap.ext
    ext z
    exact (ha z.down).symm
  have k : (Chains.cellCoordinates B.X n).symm (Finsupp.single i r) =
      (RH n).map (characteristicPairMap n i) (Chains.diskOrientation n r) := by
    apply (Chains.cellCoordinates B.X n).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (P202.Homology.orientedCellEquiv_characteristic B.X ℤ ℤ n
      (Chains.diskOrientation n) i r).symm
  rw [k]
  change ((RH n).map (characteristicPairMap n i) ≫ (RH n).map (layerPair G n))
      (Chains.diskOrientation n r) =
    ((RH n).map (diskPairMap n) ≫ (RH n).map (basedPairMap a)) (Chains.diskOrientation n r)
  rw [← Functor.map_comp,← Functor.map_comp,e]

private lemma Rcomp (n : ℕ) {X Y Z : BasedSpace.{u}} (a : BasedMap X Y)
    (b : BasedMap Y Z) (x : R n X) :
    Rmap n b (Rmap n a x) = Rmap n (b.comp a) x := by
  change (homologyMap (push a) (n : ℤ) ≫ homologyMap (push b) (n : ℤ)) x = _
  rw [← homologyMap_comp, Ordinary.push_comp]

lemma layerProjection (G : Geometry B) (n : ℕ)
    (a : Cell B.X n → BasedMap (sphStage n) (G.L n).obj.val)
    (j : Cell B.X n) (b : BasedMap (G.L n).obj.val (sphStage n))
    (ha : ∀ i z, a i (diskSphere n z) =
      (layerPair G n).map ((characteristicPairMap n i).map ⟨z⟩))
    (hj : ∀ z, b (a j z) = z)
    (hk : ∀ i, i ≠ j → ∀ z, b (a i z) = (sphStage n).point)
    (x : chainGroup B.X ℤ ℤ n) :
    Rmap n b (layerEquiv G n x) = sphereGenerator n (Chains.cellCoordinates B.X n x j) := by
  obtain ⟨v,rfl⟩ := (Chains.cellCoordinates B.X n).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero,Finsupp.zero_apply]
  | add v w hv hw => simp only [map_add,Finsupp.add_apply,hv,hw]
  | single i r =>
    rw [layerSingle G n i (a i) (ha i),Rcomp]
    by_cases h : i = j
    · subst i
      rw [show b.comp (a j) = .id _ from BasedMap.ext hj,Finsupp.single_eq_same]
      unfold Rmap
      rw [pushId,homologyMap_id]
      rfl
    · rw [show b.comp (a i) = .const _ _ from BasedMap.ext (hk i h),
        Finsupp.single_eq_of_ne (Ne.symm h),map_zero]
      unfold Rmap
      rw [Ordinary.push_const,homologyMap_zero]
      rfl

theorem layerComparison : layerExistence.{u} := by
  exact ⟨{
    disk := diskPairMap
    disk_eq := fun _ _ => rfl
    gen := sphereGenerator
    orientation := fun _ _ => rfl
    layer := layerEquiv
    quotient := fun _ _ _ => rfl
    natural := layerNatural
    inclusion := fun G n i a h => layerSingle G n i a h 1
    projection := layerProjection
  }⟩

end IndexGeometry.TOP05.IncidenceIntegral
