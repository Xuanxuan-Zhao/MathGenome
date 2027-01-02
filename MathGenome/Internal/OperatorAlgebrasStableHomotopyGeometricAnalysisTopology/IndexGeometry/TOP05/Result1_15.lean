import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import Mathlib.LinearAlgebra.Projectivization.Action
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_4
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_15
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hopf

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs JointTopology.Homotopy.HHopf
open P202Specs.SingularChains P202Specs.CupProduct P202.CupProduct
namespace IndexGeometry.TOP05.HopfCone
open PowerLiftSpec (k)
open UniversalSquaresSpec (Abs)
open HopfConeSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open P202Specs.CohomologyPairs
variable {X : TopCat.{0}} {n : ℕ}

/-- Reduce on the simplex basis of the free singular chains. -/
def reduce : Cochain ℤ X n →+ Cochain k X n where
  toFun a := Finsupp.llift k k k _ (fun s => (a (Finsupp.single s 1) : k))
  map_zero' := by
    apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k X n)).ext
    intro s
    simp
  map_add' a b := by
    apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k X n)).ext
    intro s
    simp

lemma single (a : Cochain ℤ X n) (s : Simplex X n) :
    reduce a (Finsupp.single s 1) = (a (Finsupp.single s 1) : k) := by
  simp [reduce]

lemma differential (a : Cochain ℤ X n) :
    reduce (delta ℤ X n a) = delta k X n (reduce a) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k X (n+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, single]
  change (a (boundary ℤ ℤ X n (Finsupp.single s 1)) : k) =
    reduce a (boundary k k X n (Finsupp.single s 1))
  rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul, single, Int.cast_sum, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

lemma liftCo (b : Cochain k X n) : ∃ a : Cochain ℤ X n, reduce a = b := by
  refine ⟨Finsupp.llift ℤ ℤ ℤ _ (fun s => (b (Finsupp.single s 1)).val), ?_⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k X n)).ext
  intro s
  simp [single]

lemma halve (a : Cochain ℤ X n) (h : reduce a = 0) : ∃ b : Cochain ℤ X n, a = 2 • b := by
  refine ⟨Finsupp.llift ℤ ℤ ℤ _ (fun s => a (Finsupp.single s 1) / 2), ?_⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
  intro s
  have hz := (single a s).symm.trans (congrArg (fun f : Cochain k X n => f (Finsupp.single s 1)) h)
  have hd : (2 : ℤ) ∣ a (Finsupp.single s 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  simp [two_smul, ← two_mul, Int.mul_ediv_cancel' hd]

lemma cancelTwo (a : Cochain ℤ X n) (h : 2 • a = 0) : a = 0 := by
  apply LinearMap.ext
  intro z
  have e := congrArg (fun f : Cochain ℤ X n => f z) h
  simp [two_smul] at e
  simp only [LinearMap.zero_apply]
  omega

abbrev Z (R : Type) [CommRing R] (V : TopCat.{0}) (i : ℕ) :=
  (ordinaryCochains R R V).cycles (i : ℤ)

abbrev valC {R : Type} [CommRing R] := cocycleValueLinear R X n

def lower (a : Z ℤ X n) : Z k X n :=
  cycleOfCochain k X n (reduce (valC a)) (by
    rw [← differential, show delta ℤ X n (valC a) = 0 from cocycleValue_delta _ _ _ _, map_zero])

lemma value (a : Z ℤ X n) : valC (lower a) = reduce (valC a) :=
  cocycleValue_cycleOfCochain _ _ _ _ _


/-- Lift a cocycle by correcting an integral lift by twice a primitive. -/
lemma lifted (b : Z k X n) (h : Subsingleton (H ℤ X (n+1))) :
    ∃ a : Z ℤ X n, lower a = b := by
  obtain ⟨c,hc⟩ := liftCo (valC b)
  obtain ⟨d,hd⟩ := halve (delta ℤ X n c) (by
    rw [differential,hc]; exact cocycleValue_delta _ _ _ _)
  have hcl : delta ℤ X (n+1) d = 0 := by
    apply cancelTwo
    rw [← map_nsmul, ← hd]
    exact LinearMap.congr_fun (delta_squared ℤ X n) c
  let z := cycleOfCochain ℤ X (n+1) d hcl
  obtain ⟨e,he⟩ := (homologyπ_eq_zero_iff_positive ℤ X n z).mp
    (show classMap ℤ X (n+1) z = 0 from h.elim _ _)
  have he' : delta ℤ X n e = d := he.trans (cocycleValue_cycleOfCochain _ _ _ _ _)
  have h0 : delta ℤ X n (c - 2 • e) = 0 := by rw [map_sub,map_nsmul,he',hd,sub_self]
  refine ⟨cycleOfCochain ℤ X n _ h0, ?_⟩
  apply cocycleValue_injective k X n
  change valC (lower _) = valC b
  rw [value, show valC (cycleOfCochain ℤ X n _ h0) = _ from
    cocycleValue_cycleOfCochain _ _ _ _ _, map_sub,map_nsmul,hc]
  simp [← Nat.cast_smul_eq_nsmul k]
  exact .inl (by decide)


lemma zero_lower (a : Z ℤ X (n+1)) (ha : classMap ℤ X (n+1) a = 0) :
    classMap k X (n+1) (lower a) = 0 := by
  obtain ⟨c,hc⟩ := (homologyπ_eq_zero_iff_positive ℤ X n a).mp ha
  apply (homologyπ_eq_zero_iff_positive k X n _).mpr
  refine ⟨reduce c, ?_⟩
  rw [← differential,hc]
  exact (value a).symm

lemma even_of_zero (a : Z ℤ X (n+1)) (ha : classMap k X (n+1) (lower a) = 0) :
    ∃ b : H ℤ X (n+1), classMap ℤ X (n+1) a = 2 • b := by
  obtain ⟨c,hc⟩ := (homologyπ_eq_zero_iff_positive k X n _).mp ha
  obtain ⟨d,hd⟩ := liftCo c
  obtain ⟨e,he⟩ := halve (valC a - delta ℤ X n d) (by
    rw [map_sub,differential,hd,hc,← value]; exact sub_self _)
  have hz : delta ℤ X (n+1) e = 0 := by
    apply cancelTwo
    rw [← map_nsmul,← he,map_sub,show delta ℤ X (n+1) (valC a) = 0 from
      cocycleValue_delta _ _ _ _, show delta ℤ X (n+1) (delta ℤ X n d) = 0 from
      LinearMap.congr_fun (delta_squared ℤ X n) d, sub_self]
  let b := cycleOfCochain ℤ X (n+1) e hz
  refine ⟨classMap ℤ X (n+1) b, ?_⟩
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub]
  apply (homologyπ_eq_zero_iff_positive ℤ X n _).mpr
  refine ⟨d, ?_⟩
  change _ = valC (a - 2 • b)
  rw [map_sub,map_nsmul,show valC b = e from cocycleValue_cycleOfCochain _ _ _ _ _,← he]
  abel


lemma generates (a : Z ℤ X (n+1)) (ha : HopfSpec.Gen (classMap ℤ X _ a))
    (h : Subsingleton (H ℤ X (n+1+1))) :
    Function.Bijective (fun c : k => c • classMap k X _ (lower a)) := by
  have hn : classMap k X _ (lower a) ≠ 0 := by
    intro h0
    obtain ⟨b,hb⟩ := even_of_zero a h0
    obtain ⟨j,rfl⟩ := ha.2 b
    have eq : (1 : ℤ) = 2 * j := ha.1 (by
      simp only [one_smul, mul_smul, two_zsmul]
      simpa only [two_smul] using hb)
    omega
  constructor
  · intro i j hij
    exact (smul_left_injective k hn) hij
  · intro b
    obtain ⟨c,rfl⟩ := classMap_surjective k X _ b
    obtain ⟨d,rfl⟩ := lifted c h
    obtain ⟨j,hj⟩ := ha.2 (classMap ℤ X _ d)
    refine ⟨(j : k), ?_⟩
    have he := zero_lower (j • a - d) (by rw [map_sub,map_zsmul,sub_eq_zero]; exact hj)
    have hl : lower (j • a - d) = j • lower a - lower d := by
      apply cocycleValue_injective k X _
      change valC (lower _) = valC (j • lower a - lower d)
      rw [value,map_sub,map_zsmul,map_sub,map_zsmul,map_sub,map_zsmul,value,value]
    rw [hl,map_sub,map_zsmul,sub_eq_zero] at he
    simpa only [Int.cast_smul_eq_zsmul] using he

lemma lower_cup (a : Z ℤ X 2) :
    lower (cycleCup ℤ X 2 2 a a) = cycleCup k X 2 2 (lower a) (lower a) := by
  apply cocycleValue_injective k X (2+2)
  rw [cocycleValue_cycleCup]
  change valC (lower _) = cup k X 2 2 (valC (lower a)) (valC (lower a))
  rw [value,value,show valC (cycleCup ℤ X 2 2 a a) = _ from cocycleValue_cycleCup _ _ _ _ _ _]
  apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k X (2+2))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,single,cup_single,one_mul,Int.cast_mul]
  rfl


open JointGeometry.Homology.Specs (reducedHC reducedCohomologyFunctor)
open JointGeometry.RelativeExcision.SuspensionPairs (suspensionCW)
open JointGeometry.SpaceCofibers.Specs (pullback)
open private JointGeometry.EMSpaces.pullback_homotopic from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

abbrev R (Y : BasedSpace.{0}) (i : ℕ) := reducedHC k Y.space i

def Detect (T : SteenrodSpec.Squares) (Y : BasedSpace.{0}) (i : ℕ) :=
  ∀ a : R Y i, T.reduced Y.space i 2 a = 0 → a = 0

lemma suspDetect (T : SteenrodSpec.Squares) (Y : BasedCW.{0})
    (h : Detect T Y.toBasedSpace n) : Detect T (suspension Y.toBasedSpace) (n+1) := by
  obtain ⟨e,_,_,hs⟩ := T.suspension
  intro a ha
  obtain ⟨b,rfl⟩ := (e Y n).toLinearEquiv.surjective a
  change T.reduced _ _ _ ((e Y n).hom b) = 0 at ha
  rw [hs] at ha
  change (e Y (n+2 : ℕ)).hom (T.reduced _ _ _ b) = 0 at ha
  rw [h b ((e Y (n+2 : ℕ)).toLinearEquiv.map_eq_zero_iff.mp ha),map_zero]

/-- Exactness would turn a nullhomotopy into a retraction. Its pullback would
embed the nonzero bottom class into the kernel of the second square. -/
lemma obstruct (T : SteenrodSpec.Squares) {A : BasedSpace.{0}} (Y B : BasedCW.{0})
    (f : BasedMap A Y.toBasedSpace) (g : BasedMap Y.toBasedSpace B.toBasedSpace)
    (h : Detect T B.toBasedSpace n)
    (hy : Nontrivial (R Y.toBasedSpace n)) (hz : Subsingleton (R Y.toBasedSpace (n+2)))
    (r : ℕ) (hex : CofiberSpec.Stages f g r) : essential f r := by
  induction r generalizing A Y B n with
  | succ r ih =>
    obtain ⟨e,_⟩ := T.suspension
    exact ih (suspensionCW Y) (suspensionCW B) (suspMap f) (suspMap g)
      (suspDetect T B h) (e Y n).toLinearEquiv.toEquiv.symm.nontrivial
      (e Y (n+2 : ℕ)).toLinearEquiv.toEquiv.symm.subsingleton hex
  | zero =>
    intro hf
    have he : CofiberSpec.Exact f g := hex
    obtain ⟨q,hq⟩ := ((he Y.toBasedSpace).2.2 (CofiberSpec.cls (.id _))).mp
      (Quotient.sound hf)
    obtain ⟨q,rfl⟩ := Quotient.exists_rep q
    have hq' : (q.comp g).hom.HomotopicRel (ContinuousMap.id _) {Y.point} :=
      Quotient.exact hq
    obtain ⟨a,ha⟩ := exists_ne (0 : R Y.toBasedSpace n)
    have h0 : pullback k n q a = 0 := h _ (by
      change T.reduced _ n 2 ((reducedCohomologyFunctor k n).map (TopCat.ofHom q.hom).op a) = _
      erw [T.laws.reduced_natural, hz.elim (T.reduced _ _ _ a) 0, map_zero])
    have hh := JointGeometry.EMSpaces.pullback_homotopic
      (f := q.comp g) (g := BasedMap.id Y.toBasedSpace) hq'.homotopic (n : ℤ)
    let F := reducedCohomologyFunctor k (n : ℤ)
    change F.map ((TopCat.ofHom q.hom).op ≫ (TopCat.ofHom g.hom).op) =
      F.map (𝟙 _) at hh
    rw [F.map_comp,F.map_id] at hh
    apply ha
    change (𝟙 (R Y.toBasedSpace n)) a = 0
    erw [← hh]
    change pullback k n g (pullback k n q a) = _
    rw [h0,map_zero]


section Geometry
open P202.ComplexProjective P202.Cellular Set Topology

lemma homogeneous (m : ℕ) (a b : Space m) : ∃ e : Space m ≃ₜ Space m, e a = b := by
  by_cases h : a = b
  · exact ⟨Homeomorph.refl _,h⟩
  let V := Fin (m+1) → ℂ
  let G := V ≃ₗ[ℂ] V
  let P := Projectivization ℂ V
  obtain ⟨g,hg,_⟩ := (MulAction.is_two_pretransitive_iff (G := G) (α := P)).mp
    (Projectivization.linearEquiv_is_two_pretransitive ℂ V) h (Ne.symm h)
  have cont (u : G) : @Continuous (Space m) (Space m) _ _ (fun x : Space m => ((fun p : P => u • p) x : Space m)) := by
    apply (quotientMap_quotient m).continuous_iff.mpr
    exact (quotientMap_continuous m).comp
      ((u.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk
        (fun v => u.map_ne_zero_iff.mpr v.property))
  exact ⟨⟨(MulAction.toPerm g : Equiv.Perm P),cont g,cont g⁻¹⟩,hg⟩

/-- Move the standard vertex to the chosen basepoint before transporting the cells. -/
lemma projectiveCells (Y : BasedSpace.{0}) {m : ℕ} (s : Y ≃ₜ Space m) :
    Nonempty (Spaces.basedCells Y) := by
  obtain ⟨C,hC⟩ := standardCW m
  let := C
  obtain ⟨c⟩ : Nonempty (Cell (Space m) 0) := by
    change Nonempty (@Cell _ _ C.toCellStructure 0)
    rw [hC]
    exact ⟨⟨⟨0,by omega⟩,rfl⟩⟩
  let z : OpenDisk 0 := ⟨0,by simp⟩
  obtain ⟨t,ht⟩ := homogeneous m (interiorMap _ 0 c z) (s Y.point)
  let e := t.trans s.symm
  let : T2Space Y := s.isEmbedding.t2Space
  let : CellStructure Y := ⟨Cell (Space m),fun n i =>
    (e : C(Space m,Y)).comp (P202.Cellular.characteristic _ n i)⟩
  have mem (n) (i : Cell (Space m) n) (v : Space m) :
      e v ∈ openCell Y n i ↔ v ∈ openCell (Space m) n i :=
    ⟨fun ⟨w,hw⟩ => ⟨w,e.injective hw⟩,fun ⟨w,hw⟩ => ⟨w,congrArg e hw⟩⟩
  suffices ∃ D : CWStructure Y, D.toCellStructure = (inferInstance : CellStructure Y) by
    obtain ⟨D,hD⟩ := this
    refine ⟨D,?_⟩
    change ∃ i : @Cell Y _ D.toCellStructure 0, _ ∈ @openCell Y _ D.toCellStructure 0 i
    rw [hD]
    exact ⟨c,z, (congrArg s.symm ht).trans (s.symm_apply_apply _)⟩
  refine ⟨P202.Topology.cwStructureOfWeak (X := Y) ?_ ?_ ?_ ?_ ?_ ?_,rfl⟩
  · exact fun n i => e.isEmbedding.comp (CWStructure.interior_embedding (X := Space m) n i)
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨v,rfl⟩ := e.surjective y
    exact disjoint_left.mp (CWStructure.disjoint_interiors (X := Space m) hi hj hij)
      ((mem _ _ _).mp hy) ((mem _ _ _).mp hy')
  · apply eq_univ_of_forall
    intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    have hv := (CWStructure.cover (X := Space m)).symm ▸ mem_univ v
    simp only [mem_iUnion] at hv ⊢
    obtain ⟨n,i,hi⟩ := hv
    exact ⟨n,i,(mem _ _ _).mpr hi⟩
  · intro n i v hv
    have hi := CWStructure.boundary_lands (X := Space m) n i hv
    simp only [skeletonLT,mem_iUnion] at hi ⊢
    obtain ⟨j,hj,b,hb⟩ := hi
    exact ⟨j,hj,b,(mem _ _ _).mpr hb⟩
  · intro n i
    obtain ⟨F,hF⟩ := CWStructure.closure_finite (X := Space m) n i
    refine ⟨F,?_⟩
    rintro _ ⟨v,rfl⟩
    have hv := hF (show P202.Cellular.characteristic (Space m) n i v ∈
      closedCell (Space m) n i from ⟨v,rfl⟩)
    simp only [mem_iUnion] at hv ⊢
    obtain ⟨b,hb,hi⟩ := hv
    exact ⟨b,hb,(mem _ _ _).mpr hi⟩
  · intro A
    rw [← e.isClosed_preimage,CWStructure.weak_topology (X := Space m)]
    rfl
end Geometry


def squareData (T : SteenrodSpec.Squares) (Y : BasedSpace.{0}) :=
  ∃ a : Abs Y.space 2, Function.Bijective (fun c : k => c • a) ∧
    Function.Bijective (fun c : k => c • T.Sq _ 2 2 a) ∧ T.Sq _ 2 2 a ≠ 0

lemma square_of_integral (T : SteenrodSpec.Squares) (Y : BasedSpace.{0})
    (h3 : Subsingleton (H ℤ Y.space 3)) (h5 : Subsingleton (H ℤ Y.space 5))
    (v : H ℤ Y.space 2) (hv : HopfSpec.Gen v)
    (hs : HopfSpec.Gen (hCup ℤ Y.space 2 2 v v)) : squareData T Y := by
  obtain ⟨a,rfl⟩ := classMap_surjective ℤ Y.space 2 v
  refine ⟨classMap k Y.space 2 (lower a),generates (n := 1) a hv h3,?_⟩
  rw [T.laws.absolute_top]
  change Function.Bijective (fun c : k => c • hCup k Y.space 2 2 _ _) ∧
    hCup k Y.space 2 2 _ _ ≠ 0
  rw [hCup_rep,← lower_cup]
  rw [hCup_rep] at hs
  have hg := generates (n := 3) (cycleCup ℤ Y.space 2 2 a a) hs h5
  exact ⟨hg,fun h0 => one_ne_zero (hg.1 (by simp only [one_smul,zero_smul]; exact h0))⟩

lemma detect_of_square (T : SteenrodSpec.Squares) (Y : BasedSpace.{0})
    (h : squareData T Y) : Detect T Y 2 := by
  obtain ⟨a,ha,hb,_⟩ := h
  intro b h0
  obtain ⟨x,rfl⟩ := (P202.AlexanderDuality.positiveReducedCohomologyIso k Y.space 2
    (by decide)).toLinearEquiv.surjective b
  obtain ⟨c,rfl⟩ := ha.2 x
  change T.reduced _ 2 2 (CupSquaresSpec.aug _ _ (c • a)) = 0 at h0
  rw [T.consistent.2.2.1,map_smul] at h0
  have hz : c • T.Sq _ 2 2 a = 0 :=
    (P202.AlexanderDuality.positiveReducedCohomologyIso k Y.space 4
      (by decide)).toLinearEquiv.map_eq_zero_iff.mp h0
  have hc : c = 0 := hb.1 (by simpa only [zero_smul] using hz)
  simp only [hc,zero_smul,map_zero]

lemma vanish (h : Subsingleton (H ℤ X (n+1))) (h' : Subsingleton (H ℤ X (n+1+1))) :
    Subsingleton (Abs X (n+1)) := by
  suffices ∀ a : Abs X (n+1), a = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro a
  obtain ⟨b,rfl⟩ := classMap_surjective k X _ a
  obtain ⟨c,rfl⟩ := lifted b h'
  exact zero_lower c (h.elim _ _)


open JointTopology.Bundles.Projective HopfSpec

lemma reducedLine (Y : BasedSpace.{0}) (v : H ℤ Y.space 2) (hv : Gen v)
    (h3 : Subsingleton (H ℤ Y.space 3)) (h4 : Subsingleton (H ℤ Y.space 4))
    (h5 : Subsingleton (H ℤ Y.space 5)) : Nontrivial (R Y 2) ∧ Subsingleton (R Y 4) := by
  obtain ⟨a,rfl⟩ := classMap_surjective ℤ Y.space 2 v
  have g := generates (n := 1) a hv h3
  let : Nontrivial (ordinaryCohomology k k Y.space (2 : ℕ)) := g.1.nontrivial
  let : Subsingleton (ordinaryCohomology k k Y.space (4 : ℕ)) := vanish (n := 3) h4 h5
  exact ⟨(P202.AlexanderDuality.positiveReducedCohomologyIso k Y.space 2
    (by decide)).toLinearEquiv.toEquiv.symm.nontrivial,
    (P202.AlexanderDuality.positiveReducedCohomologyIso k Y.space 4
    (by decide)).toLinearEquiv.toEquiv.symm.subsingleton⟩

lemma stable {A Y B : BasedSpace.{0}} (f : BasedMap A Y) (g : BasedMap Y B)
    (s : Y ≃ₜ P202.ComplexProjective.Space 1) (t : B ≃ₜ P202.ComplexProjective.Space 2)
    (hy : Nontrivial (R Y 2) ∧ Subsingleton (R Y 4))
    (T : SteenrodSpec.Squares) (h : squareData T B)
    (r : ℕ) (he : CofiberSpec.Stages f g r) : essential f r := by
  obtain ⟨C⟩ := projectiveCells Y s
  obtain ⟨D⟩ := projectiveCells B t
  obtain ⟨U,⟨hu,_⟩,_⟩ := cwComparison Y C
  obtain ⟨V,⟨hv,_⟩,_⟩ := cwComparison B D
  exact obstruct T (BasedCW.mk Y C.val.hausdorff U hu) (BasedCW.mk B D.val.hausdorff V hv)
    f g (detect_of_square T B h) hy.1 hy.2 r he

/-- TOP05-1.15, including the unsuspended projection. -/
theorem detection : HopfConeSpec.detection := by
  refine ⟨Hopf.cone,?_⟩
  intro p hp x
  have heq := Hopf.projection_unique hp
  subst p
  let f := eta JointTopology.Homotopy.HHopf.p x
  let Y := target JointTopology.Homotopy.HHopf.p x
  let B := mappingCone f
  let s : Y ≃ₜ P202.ComplexProjective.Space 1 := (complexEquiv 1).symm
  let t : B ≃ₜ P202.ComplexProjective.Space 2 :=
    (Hopf.Disk.homeo x).trans (complexEquiv 2).symm
  obtain ⟨_,_,_,_,_,Hcup⟩ := Hopf.cone _ hp x
  obtain ⟨v,hv,hs,_⟩ := Hcup (naturalCupRing ℤ P202.EilenbergZilber.equivalence)
  have data (T : SteenrodSpec.Squares) : squareData T B :=
    square_of_integral T B
      (ModuleCat.isZero_iff_subsingleton.mp (Hopf.Inv.cpZero (Z := B.space) t 3 (by rintro ⟨i,hi,he⟩; omega)))
      (ModuleCat.isZero_iff_subsingleton.mp (Hopf.Inv.cpZero (Z := B.space) t 5 (by rintro ⟨i,hi,he⟩; omega)))
      v hv hs
  refine ⟨data,?_⟩
  obtain ⟨C⟩ := Hopf.Inv.cells x
  have gen := (Hopf.Inv.generator (coneInclusion f) 2 v (Hopf.Inv.bottom C f)).mpr hv
  have hz (n : ℕ) (hn : 2 < n) : Subsingleton (H ℤ Y.space n) :=
    ModuleCat.isZero_iff_subsingleton.mp (Hopf.Inv.cpZero (Z := Y.space) s n
      (by rintro ⟨i,hi,he⟩; omega))
  have line := reducedLine Y _ gen (hz 3 (by decide)) (hz 4 (by decide)) (hz 5 (by decide))
  obtain ⟨_,_,_,_,hex⟩ := Cofiber.sequence f
  exact fun r => stable f (coneInclusion f) s t line Steenrod.squares (data _) r (hex r).1

end IndexGeometry.TOP05.HopfCone

