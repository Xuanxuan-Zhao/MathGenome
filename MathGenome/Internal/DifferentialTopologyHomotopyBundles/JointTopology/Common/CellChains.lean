import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.CellularDegrees
open JointTopology.CellQuotients P202.Homology
open P202Specs.RelativeFundamentalClass.Triple
universe u v w
namespace JointTopology.CellChains
open private JointTopology.CellQuotients.flatten from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients

def relativeComplex : Expected.complexType.{u,v,w} :=
  fun A R _ M _ _ => ChainComplex.of (group A R M) (boundary A R M) (square A R M)

theorem absolute : Expected.absolute.{u,v,w} :=
  ⟨cellularFormulas, cellularMaps, CellularComparison.comparison,
    CellularDegrees.chartDataExist, CellularDegrees.geometricBoundaryFormula,
    CellularDegrees.intervalParametrization_nonempty, CellularDegrees.intervalCellBoundary⟩

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

lemma commute {P Q U V : Pair.{w}} (p : P ⟶ Q) (q : U ⟶ V)
    (s : P.sub ⟶ U.space) (t : Q.sub ⟶ V.space)
    (hs : s ≫ q.map = p.restrict ≫ t) (n : ℕ) :
    (relativeHomologyFunctor R M ((n+1 : ℕ) : ℤ)).map p ≫
      pairConnecting R M Q n ≫ (homologyFunctor R M (n : ℤ)).map t ≫
        homologyMap (projection (ordinaryFunctor R M) V) (n : ℤ) =
    (pairConnecting R M P n ≫ (homologyFunctor R M (n : ℤ)).map s ≫
        homologyMap (projection (ordinaryFunctor R M) U) (n : ℤ)) ≫
      (relativeHomologyFunctor R M (n : ℤ)).map q := by
  let K := ordinaryFunctor R M
  have hp := congrArg (fun a => homologyMap a (n : ℤ)) (projection_map K q)
  simp only [homologyMap_comp] at hp
  have hd : pairConnecting R M P n ≫ (homologyFunctor R M (n : ℤ)).map p.restrict =
      (relativeHomologyFunctor R M ((n+1 : ℕ) : ℤ)).map p ≫ pairConnecting R M Q n :=
    pairConnecting_natural R M p n
  have hq : homologyMap (projection K U) (n : ℤ) ≫
      (relativeHomologyFunctor R M (n : ℤ)).map q =
      (homologyFunctor R M (n : ℤ)).map q.map ≫ homologyMap (projection K V) (n : ℤ) := hp
  simp only [Category.assoc]
  rw [← Category.assoc, ← hd, Category.assoc, hq, ← Category.assoc _ _ (homologyMap _ _),
    ← Functor.map_comp, ← hs, Functor.map_comp, Category.assoc]

def project : cellularComplex X R M ⟶ complex A R M :=
  ChainComplex.ofHom (quotientMap A R M) (fun n => by
    simp only [cellularComplex, complex, ChainComplex.of_d]
    exact commute R M (fromSkeleton A (n+1)) (fromSkeleton A n)
      (lowerMap X (n+1)) (lower A (n+1)) rfl n)

lemma killed {P Q : Pair.{w}} (p : P ⟶ Q) (h : ∀ x, p.map x ∈ Q.subspace) (i : ℤ) :
    (relativeHomologyFunctor R M i).map p = 0 := by
  let K := ordinaryFunctor R M
  let g : P.space ⟶ Q.sub := TopCat.ofHom ⟨fun x => ⟨p.map x,h x⟩,p.map.hom.continuous.subtype_mk _⟩
  have hz : relativeMap K p = 0 := by
    apply (cancel_epi (projection K P)).mp
    rw [projection_map, show p.map = g ≫ Q.inclusion from rfl, K.map_comp, Category.assoc,
      comp_zero]
    change _ ≫ inclusion K Q ≫ projection K Q = _
    rw [show inclusion K Q ≫ projection K Q = 0 from cokernel.condition _, comp_zero]
  change homologyMap (relativeMap K p) i = _
  rw [hz, homologyMap_zero]

theorem columns : Expected.columns.{u,v,w} := by
  intro R _ M _ _ X _ _ A n
  obtain ⟨g⟩ := (DiskBridge.referenceDiskHomology R M n n).1 rfl
  obtain ⟨e,he⟩ := diskSum R M A n n
  refine ⟨⟨project A R M,fun _ => rfl⟩,⟨g.symm⟩,e.symm,?_⟩
  intro c a
  let T := relativeHomologyFunctor R M (n : ℤ)
  change e.symm ((T.map (characteristicPairMap n c) ≫ T.map (fromSkeleton A n)) a) = _
  rw [← Functor.map_comp]
  split
  next hc =>
    have hh := A.contains_closures n c hc
    rw [P202.Topology.closureOpenCell] at hh
    rw [killed R M (characteristicPairMap n c ≫ fromSkeleton A n) (fun x => Or.inl (hh ⟨x.down,rfl⟩))]
    exact map_zero e.symm
  next hc =>
    exact e.symm_apply_eq.mpr (he ⟨c,hc⟩ a).symm

lemma base (m : ℕ) : (stagePair A (m+1)).subspace ⊆ (layer A m).subspace :=
  fun _ hx => Or.inl hx

abbrev seqT (m : ℕ) :=
  tripleSequence (ordinaryFunctor R M) (base A m)

lemma ses (m : ℕ) : (seqT A R M m).ShortExact :=
  shortExact_of_degreewise_shortExact _
    (Singular.tripleHomology R M (stage A (m+1)) _ _ (base A m)).1.1

abbrev proj (n : ℕ) :=
  (relativeHomologyFunctor R M (n : ℤ)).map (tripleProjection (base A n))

abbrev delta (n : ℕ) :=
  (ses A R M (n+1)).δ ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)

abbrev link (n : ℕ) :=
  delta A R M n ≫ (relativeHomologyFunctor R M (n : ℤ)).map (JointTopology.CellQuotients.flatten A (n+1)).hom

def step (m : ℕ) : stagePair A m ⟶ stagePair A (m+1) :=
  (JointTopology.CellQuotients.flatten A m).inv ≫ tripleInclusion _ (layer A m).subspace

abbrev advance (n : ℕ) :=
  (relativeHomologyFunctor R M (n : ℤ)).map (step A (n+1))

instance projMono (n : ℕ) : Mono (proj A R M n) := by
  have hz := ((relativeHomologyFunctor R M (n : ℤ)).mapIso (JointTopology.CellQuotients.flatten A n)).isZero_iff.mpr
    (vanishing R M A n n le_rfl)
  exact ((ses A R M n).homology_exact₂ (n : ℤ)).mono_g (hz.eq_zero_of_src _)

lemma link_proj (n : ℕ) :
    link A R M n ≫ proj A R M n = boundary A R M n := by
  let K := ordinaryFunctor R M
  let P := layer A (n+1)
  let U := subspacePair (stagePair A (n+2)).subspace P.subspace
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (pairToTripleMap K (base A (n+1)) (Set.Subset.refl P.subspace))
    (shortExact_of_degreewise_shortExact _ (P202.RelativeSingularChains.ordinary_short_exact R M P))
    (ses A R M (n+1)) ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
  have he : pairConnecting R M P n ≫ homologyMap (projection K U) (n : ℤ) =
      delta A R M n := by
    rw [pairConnecting_eq R M _ _ (P202.RelativeSingularChains.ordinary_short_exact R M P)]
    change _ ≫ homologyMap (K.map (𝟙 P.sub) ≫ projection K U) (n : ℤ) =
      (relativeHomologyFunctor R M ((n+1 : ℕ) : ℤ)).map (𝟙 P) ≫ delta A R M n at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  let p : U ⟶ layer A n := (JointTopology.CellQuotients.flatten A (n+1)).hom ≫ tripleProjection (base A n)
  have hp := congrArg (fun a => homologyMap a (n : ℤ)) (projection_map K p)
  simp only [homologyMap_comp] at hp
  unfold link proj
  rw [← he, Category.assoc, Category.assoc, ← Functor.map_comp]
  change pairConnecting R M P n ≫ homologyMap (projection K U) (n : ℤ) ≫
    homologyMap (relativeMap K p) (n : ℤ) = _
  rw [hp]
  rfl

lemma link_advance (n : ℕ) : link A R M n ≫ advance A R M n = 0 := by
  unfold link advance step
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  exact (ses A R M (n+1)).δ_comp _ _ _

instance advanceEpi (n : ℕ) : Epi (advance A R M n) := by
  let T := relativeHomologyFunctor R M (n : ℤ)
  have hz := layerZero A R M (n+1) n (by omega)
  have : Epi (T.map (tripleInclusion (stagePair A (n+2)).subspace
      (layer A (n+1)).subspace)) :=
    ((ses A R M (n+1)).homology_exact₂ (n : ℤ)).epi_f (hz.eq_zero_of_tgt _)
  unfold advance step
  rw [Functor.map_comp]
  infer_instance

lemma link_exact (n : ℕ) :
    (ShortComplex.mk (link A R M n) (advance A R M n) (link_advance A R M n)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  let T := relativeHomologyFunctor R M (n : ℤ)
  let i := T.mapIso (JointTopology.CellQuotients.flatten A (n+1))
  change T.map (step A (n+1)) a = 0 at ha
  rw [step,Functor.map_comp] at ha
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((ses A R M (n+1)).homology_exact₁ ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)) (i.inv a) ha
  change delta A R M n b = i.inv a at hb
  refine ⟨b,?_⟩
  exact (congrArg i.hom hb).trans (congrArg (fun f => f a) i.inv_hom_id)

instance projZeroIso : IsIso (proj A R M 0) := by
  have : IsIso (tripleProjection (base A 0)) := by
    refine ⟨⟨⟨𝟙 _,?_⟩,rfl,rfl⟩⟩
    intro x hx
    change x.val ∈ stage A 0 at hx
    change x.val ∈ A.carrier
    simpa only [stage,P202.Topology.HomotopyExtension.skeletonLT_zero,Set.union_empty] using hx
  unfold proj
  infer_instance

abbrev window (n : ℕ) := (complex A R M).sc' (n+1) n ((ComplexShape.down ℕ).next n)

set_option maxHeartbeats 230000
lemma proj_zero (n : ℕ) : proj A R M n ≫ (window A R M n).g = 0 := by
  cases n with
  | zero =>
    change proj A R M 0 ≫ (complex A R M).d 0 _ = _
    rw [(complex A R M).shape 0 _ (by simp),comp_zero]
  | succ n =>
    change proj A R M (n+1) ≫ (complex A R M).d (n+1) ((ComplexShape.down ℕ).next (n+1)) = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n by simp)]
    simp only [complex,ChainComplex.of_d]
    rw [← link_proj]
    unfold link
    have h : proj A R M (n+1) ≫ delta A R M n = 0 :=
      (ses A R M (n+1)).comp_δ _ _ _
    rw [← Category.assoc,← Category.assoc,h,zero_comp,zero_comp]

lemma proj_exact (n : ℕ) :
    (ShortComplex.mk (proj A R M n) (window A R M n).g (proj_zero A R M n)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  cases n with
  | zero => exact (ModuleCat.epi_iff_surjective (proj A R M 0)).mp inferInstance a
  | succ n =>
    have hh : boundary A R M n a = 0 := by
      change (complex A R M).d (n+1) ((ComplexShape.down ℕ).next (n+1)) a = 0 at ha
      rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n by simp)] at ha
      simpa only [complex,ChainComplex.of_d] using ha
    rw [← link_proj] at hh
    let i := (relativeHomologyFunctor R M (n : ℤ)).map (JointTopology.CellQuotients.flatten A (n+1)).hom
    have hd : delta A R M n a = 0 := by
      exact (ModuleCat.mono_iff_injective (i ≫ proj A R M n)).mp
        inferInstance (hh.trans (map_zero _).symm)
    exact (ShortComplex.moduleCat_exact_iff _).mp
      ((ses A R M (n+1)).homology_exact₃ ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)) a hd

def ker (n : ℕ) : IsLimit (KernelFork.ofι (proj A R M n) (proj_zero A R M n)) :=
  (proj_exact A R M n).fIsKernel

lemma lift_eq (n : ℕ) : (ker A R M n).lift
    (KernelFork.ofι (window A R M n).f (window A R M n).zero) = link A R M n := by
  apply (cancel_mono (proj A R M n)).mp
  rw [link_proj]
  have hf := (ker A R M n).fac
    (KernelFork.ofι (window A R M n).f (window A R M n).zero) WalkingParallelPair.zero
  refine hf.trans ?_
  change (complex A R M).d (n+1) n = _
  simp only [complex,ChainComplex.of_d]

def dataAt (n : ℕ) : (window A R M n).LeftHomologyData where
  K := relativeHomology R M (stagePair A (n+1)) (n : ℤ)
  H := relativeHomology R M (stagePair A (n+2)) (n : ℤ)
  i := proj A R M n
  π := advance A R M n
  wi := proj_zero A R M n
  hi := ker A R M n
  wπ := by rw [lift_eq,link_advance]
  hπ := by
    generalize_proofs _ _ h
    revert h
    rw [lift_eq]
    intro h
    exact (link_exact A R M n).gIsCokernel

def shift (n : ℕ) : (complex A R M).sc n ≅ window A R M n :=
  (complex A R M).isoSc' (n+1) n ((ComplexShape.down ℕ).next n)
    ((ComplexShape.down ℕ).prev_eq' (by simp)) rfl

def compareAt (n : ℕ) : (complex A R M).homology n ≅
    relativeHomology R M (total A) (n : ℤ) := by
  have := stabilization R M A (n+2) n le_rfl
  exact ShortComplex.homologyMapIso (shift A R M n) ≪≫ (dataAt A R M n).homologyIso ≪≫
    asIso ((relativeHomologyFunctor R M (n : ℤ)).map (toUnion A (n+2)))

variable (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)

def onStage (m : ℕ) : stagePair A m ⟶ stagePair B m :=
  ⟨TopCat.ofHom ⟨fun x => ⟨f.map x.val, preserves A B f h _ x.property⟩,
    (f.map.continuous.comp continuous_subtype_val).subtype_mk _⟩,fun _ hx => h hx⟩

abbrev component (n : ℕ) :=
  (relativeHomologyFunctor R M (n : ℤ)).map (onLayer A B f h n)

def chainMapOf : complex A R M ⟶ complex B R M :=
  ChainComplex.ofHom (component A B R M f h) (fun n => by
    simp only [complex,ChainComplex.of_d]
    exact commute R M (onLayer A B f h (n+1)) (onLayer A B f h n)
      (lower A (n+1)) (lower B (n+1)) rfl n)

lemma proj_nat (n : ℕ) :
    (relativeHomologyFunctor R M (n : ℤ)).map (onStage A B f h (n+1)) ≫ proj B R M n =
    proj A R M n ≫ component A B R M f h n := by
  unfold proj component
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl

def compatible (n : ℕ) : ShortComplex.LeftHomologyMapData
    ((shortComplexFunctor' _ _ (n+1) n ((ComplexShape.down ℕ).next n)).map
      (chainMapOf A B R M f h)) (dataAt A R M n) (dataAt B R M n) where
  φK := (relativeHomologyFunctor R M (n : ℤ)).map (onStage A B f h (n+1))
  φH := (relativeHomologyFunctor R M (n : ℤ)).map (onStage A B f h (n+2))
  commi := proj_nat A B R M f h n
  commf' := by
    apply (cancel_mono (dataAt B R M n).i).mp
    simp only [Category.assoc,ShortComplex.LeftHomologyData.f'_i]
    change (dataAt A R M n).f' ≫
      (relativeHomologyFunctor R M (n : ℤ)).map (onStage A B f h (n+1)) ≫ proj B R M n = _
    rw [proj_nat,← Category.assoc]
    change ((dataAt A R M n).f' ≫ (dataAt A R M n).i) ≫ _ = _
    rw [ShortComplex.LeftHomologyData.f'_i]
    exact ((chainMapOf A B R M f h).comm (n+1) n).symm
  commπ := by
    change advance A R M n ≫ _ = _ ≫ advance B R M n
    unfold advance
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl

theorem comparison : Expected.comparison.{u,v,w} := by
  intro R _ M _ _
  refine ⟨fun A n => compareAt A R M n,?_⟩
  intro X Y _ _ _ _ A B f h
  let F := chainMapOf A B R M f h
  refine ⟨F,fun n => rfl,?_⟩
  intro n
  let φ := (shortComplexFunctor' _ _ (n+1) n ((ComplexShape.down ℕ).next n)).map F
  have hn := (natIsoSc' (ModuleCat.{max v w} R) (ComplexShape.down ℕ)
    (n+1) n ((ComplexShape.down ℕ).next n)
    ((ComplexShape.down ℕ).prev_eq' (by simp)) rfl).hom.naturality F
  have hh := congrArg (fun g => ShortComplex.homologyMap g) hn
  rw [ShortComplex.homologyMap_comp,ShortComplex.homologyMap_comp] at hh
  change homologyMap F n ≫ ShortComplex.homologyMap (shift B R M n).hom =
    ShortComplex.homologyMap (shift A R M n).hom ≫ ShortComplex.homologyMap φ at hh
  dsimp only [compareAt,Iso.trans_hom,ShortComplex.homologyMapIso_hom,asIso_hom]
  rw [← Category.assoc,hh,Category.assoc,← Category.assoc (ShortComplex.homologyMap φ),
    (compatible A B R M f h n).homologyMap_comm]
  simp only [Category.assoc]
  congr 1
  congr 1
  change (relativeHomologyFunctor R M (n : ℤ)).map (onStage A B f h (n+2)) ≫ _ = _
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl

/-- On each surviving cell the projected column keeps exactly its original
coordinate, with independent choices of orientations on the target cells. -/
theorem survivingEntries (n : ℕ)
    (g : ∀ _c : Cell X n, M ≃ₗ[R] relativeHomology R M (referenceDiskPair.{w} n) (n : ℤ))
    (e : chainGroup X R M n ≃ₗ[R] (Cell X n →₀ M))
    (he : CellwiseCharacteristicCoordinates R M X n g e) :
    ∃ r : group A R M n ≃ₗ[R]
        (Index A n →₀ relativeHomology R M (referenceDiskPair.{w} n) (n : ℤ)),
      (∀ c a, r ((relativeHomologyFunctor R M (n : ℤ)).map (diskMap A n c) a) =
        Finsupp.single c a) ∧
      ∀ (c : Index A (n+1)) a (d : Index A n),
        (g d.val).symm (r (boundary A R M n
          ((relativeHomologyFunctor R M ((n+1 : ℕ) : ℤ)).map (diskMap A (n+1) c) a)) d) =
        e (differential X R M n (cellClass X R M (n+1) c.val a)) d.val := by
  classical
  obtain ⟨r,hr⟩ := (columns R M A n).2.2
  have gen (j : ℕ) (c : Index A j) a :
      (relativeHomologyFunctor R M (j : ℤ)).map (diskMap A j c) a =
      quotientMap A R M j (cellClass X R M j c.val a) := by
    unfold diskMap
    rw [Functor.map_comp]
    rfl
  refine ⟨r,fun c a => ?_,?_⟩
  · rw [gen,hr,dite_eq_right c.property]
  intro c a d
  have comm := (project A R M).comm (n+1) n
  simp only [complex, cellularComplex, ChainComplex.of_d] at comm
  have eq : ∀ y : Cell X n →₀ M,
      (g d.val).symm (r (quotientMap A R M n (e.symm y)) d) = y d.val := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | single b m =>
      rw [show e.symm (Finsupp.single b m) = cellClass X R M n b (g b m) from
        e.symm_apply_eq.mpr (he b m).symm,hr]
      by_cases hb : b = d.val
      · subst b
        rw [dite_eq_right d.property]
        simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hb)]
        split
        · simp
        next h =>
          rw [Finsupp.single_eq_of_ne (show d ≠ ⟨b,h⟩ from fun hd => hb (congrArg Subtype.val hd).symm),
            map_zero]
  let z := cellClass X R M (n+1) c.val a
  have hc : boundary A R M n (quotientMap A R M (n+1) z) =
      quotientMap A R M n (differential X R M n z) := congrArg (fun f => f z) comm
  rw [gen,hc]
  simpa only [LinearEquiv.symm_apply_apply] using eq (e (differential X R M n z))

/-- Endpoints in the relative group are the images of the vertex classes. -/
theorem endpoints (p : IntervalParametrization) :
    ∃ g : M ≃ₗ[R] relativeHomology R M (referenceDiskPair.{w} 1) 1,
      ∀ (c : Index A 1) (m : M),
        boundary A R M 0 ((relativeHomologyFunctor R M 1).map (diskMap A 1 c) (g m)) =
        quotientMap A R M 0 (relativePointClass R M (skeletalPair X 0)
          (attachingBoundary X 0 c.val (p.endpoint 0)) m) -
        quotientMap A R M 0 (relativePointClass R M (skeletalPair X 0)
          (attachingBoundary X 0 c.val (p.endpoint 1)) m) := by
  obtain ⟨g,e,_,hv,_,hc⟩ := CellularDegrees.intervalCellBoundary X R M p
  refine ⟨g,?_⟩
  intro c m
  obtain ⟨u,v,hu,hv',hd⟩ := hc c.val
  have comm := (project A R M).comm 1 0
  simp only [complex, cellularComplex] at comm
  let z := cellClass X R M 1 c.val (g m)
  have h : boundary A R M 0 (quotientMap A R M 1 z) =
      quotientMap A R M 0 (differential X R M 0 z) := congrArg (fun f => f z) comm
  unfold diskMap
  rw [Functor.map_comp,hu,hv',← map_sub]
  refine h.trans (congrArg (quotientMap A R M 0) (e.injective ?_))
  rw [map_sub,hv,hv]
  exact hd m

end JointTopology.CellChains
