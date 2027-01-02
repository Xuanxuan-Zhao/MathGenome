import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ComponentFrame
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.ComponentFrame
open JointTopology.Homotopy P202.Cellular P202Specs.Topology SubgroupCover
open P202.Topology.SubgroupCoverConstruction DeckSpec DeckChains Set
open JointTopology.CellComparison JointTopology.CellQuotients JointTopology.CellChains
open KTheoryFoundations.EquivariantPrismChainsSpec
open private liftedCW preimageComplex cells from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover

set_option maxHeartbeats 800000
variable {X : Type} [TopologicalSpace X] [CWStructure X] (b : X)

private lemma sheets {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U : Set B} {x : B} (hx : x ∈ U) (h : EvenlyCovered p U) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  classical
  obtain ⟨hu,S,dis,cov⟩ := h
  cases isEmpty_or_nonempty S with
  | inl empty =>
    have hz : p ⁻¹' U = ∅ := by
      rw [← cov]
      exact eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨s,hs,_⟩ := mem_iUnion₂.mp hz
        exact empty.false ⟨s,hs⟩
    exact (IsEvenlyCovered.of_preimage_eq_empty Empty (hu.mem_nhds hx) hz).to_isEvenlyCovered_preimage
  | inr ne =>
    obtain ⟨s,hs⟩ := ne
    have : Nonempty S := ⟨⟨s,hs⟩⟩
    have : Nonempty (B → E) := ⟨fun _ => s.chart.symm x⟩
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    let V (i : S) := i.val.chart.source
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := ↥S)
    refine IsEvenlyCovered.of_trivialization
      (t := hu.trivializationDiscrete V U ?_ ?_ ?_ ?_ ?_) hx
    · intro i W hw
      have ht : W ⊆ i.val.chart.target := i.val.target_eq.symm ▸ hw
      rw [← i.val.chart.isOpen_symm_image_iff_of_subset_target ht,
        i.val.chart.symm_image_eq_source_inter_preimage ht, i.val.projection, inter_comm]
    · intro i
      exact i.val.projection ▸ i.val.chart.injOn
    · intro i
      simpa only [i.val.projection, i.val.target_eq] using i.val.chart.surjOn
    · intro i j hij
      exact dis i.property j.property (fun e => hij (Subtype.ext e))
    · intro z hz
      rw [← cov] at hz
      obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hm⟩

local notation "componentProj" => projection (ContinuousMap.id X) b

lemma projection_cover : IsCoveringMap componentProj := by
  let := JointTopology.CWTopology.localPaths X
  have hs := JointTopology.CWTopology.semilocal X
  let p := endpoint (⊥ : Subgroup (Pi1 X b))
  have hp : IsCoveringMap p := by
    intro x
    obtain ⟨U,hx,_,hu⟩ := neighborhoodBasis X hs x univ isOpen_univ trivial
    exact sheets hx (evenlyCovered _ hs hu)
  let e : IdSpace b ≃ₜ HCover.Spec.Total b :=
    { toFun := fun z => z.val.2
      invFun := fun y => ⟨(p y,y),rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (hp.continuous.prodMk continuous_id).subtype_mk _ }
  have eq : componentProj = p ∘ e := funext fun z => z.property
  rw [eq]
  exact hp.comp_homeomorph e

lemma relative_lifts (A : Subcomplex X) (hA : (connectedComponent b)ᶜ ⊆ A.carrier) :
    Nonempty (Choices (ContinuousMap.id X) b A) := by
  let := JointTopology.CWTopology.localPaths X
  refine ⟨fun n c => Classical.choice ?_⟩
  let z : OpenDisk n := ⟨0,by simp⟩
  have hx : interiorMap X n c.val z ∈ connectedComponent b :=
    Classical.byContradiction fun h => c.property ((cell_mem A _ z).mpr (hA h))
  rw [← pathComponent_eq_connectedComponent] at hx
  obtain ⟨a⟩ := mem_pathComponent_iff.mp hx
  let y : IdSpace b := ⟨(interiorMap X n c.val z,SubgroupCover.mk ⊥ a),rfl⟩
  obtain ⟨l,hl,_⟩ := HCellCover.diskLift (projection_cover b) n c.val
    (interiorInclusion n z) y rfl
  exact ⟨⟨l,hl.1⟩⟩

private lemma orbit_bijective {n : ℕ} {c : Cell X n}
    (l : Lift (ContinuousMap.id X) b c) : Function.Bijective (translate l) := by
  let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have orbit (k : Lift (ContinuousMap.id X) b c) :
      ∃! g : Pi1 X b, translate l g = k := by
    have hx : (l.val z).val.1 = (k.val z).val.1 := (l.property z).trans (k.property z).symm
    obtain ⟨g,hg,unique⟩ := HCover.simplyTransitive (l.val z).val.2 (k.val z).val.2
      ((l.val z).property.symm.trans (hx.trans (k.val z).property))
    refine ⟨g,Subtype.ext ?_,fun h he => unique h
      (congrArg (fun t : Lift (ContinuousMap.id X) b c => (t.val z).val.2) he)⟩
    exact (HCellCover.diskLift (projection_cover b) n c z (k.val z) (k.property z)).unique
      ⟨(translate l g).property,Subtype.ext (Prod.ext hx hg)⟩ ⟨k.property,rfl⟩
  exact (Function.bijective_iff_existsUnique _).mpr orbit

open MonoidAlgebra
private lemma coordinatesAt [CWStructure (IdSpace b)] {A : Subcomplex X}
    {B : Subcomplex (IdSpace b)} (a : Action (Pi1 X b) B)
    (ha : ∀ g x, (a.act g).map x = move g x) {n : ℕ}
    (i : RelLift (ContinuousMap.id X) b A n ≃ Index B n)
    (hi : ∀ k, characteristic (IdSpace b) n (i k).val = k.2.val)
    (d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n))
    (hd : ∀ g k, leftC a g n (d k) = d (a.perm n g k))
    (l : ∀ c : RelCell A n, Lift (ContinuousMap.id X) b c.val) :
    ∃ r : group B ℤ ℤ n ≃+ (RelCell A n →₀ HCover.Spec.groupRing b),
      (∀ c, r (d (i ⟨c,l c⟩)) = Finsupp.single c 1) ∧
      ∀ g x, r (leftC a g n x) = single g (1 : ℤ) • r x := by
  classical
  let e : RelCell A n × Pi1 X b ≃ Index B n :=
    ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun c =>
      Equiv.ofBijective (translate (l c)) (orbit_bijective b (l c)))).trans i
  let r := d.repr.toAddEquiv.trans ((Finsupp.domCongr e.symm).trans
    (Finsupp.curryAddEquiv.trans (Finsupp.mapRange.addEquiv
      (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := Pi1 X b)).symm)))
  have eval (c g) : r (d (e (c,g))) = Finsupp.single c (single g 1) := by
    ext j h
    change Finsupp.equivMapDomain e.symm (d.repr (d (e (c,g)))) (j,h) = _
    rw [Finsupp.equivMapDomain_apply,Equiv.symm_symm,d.repr_self]
    by_cases hj : c = j
    · subst j
      simp [Finsupp.single_apply]
    · simp [hj]
  have chart (c g z) : characteristic (IdSpace b) n (e (c,g)).val z =
      move g ((l c).val z) :=
    DFunLike.congr_fun (hi ⟨c,translate (l c) g⟩) z
  refine ⟨r,fun c => ?_,fun g => from_basis d r (leftC a g n).hom (single g (1 : ℤ)) ?_⟩
  · have h : e (c,1) = i ⟨c,l c⟩ := by
      apply perm_ext
      intro z
      rw [chart,move_one,hi]
    rw [← h,eval]
    rfl
  · intro k
    obtain ⟨⟨c,h⟩,rfl⟩ := e.surjective k
    have hmul : a.perm n g (e (c,h)) = e (c,g*h) := by
      apply perm_ext
      intro z
      rw [← a.transport,ha,chart,chart,DeckChains.move_mul]
    change r (leftC a g n (d (e (c,h)))) = single g (1 : ℤ) • r (d (e (c,h)))
    rw [hd,hmul,eval,eval,Finsupp.smul_single,smul_eq_mul,single_mul_single,one_mul]

private lemma structure_over_component :
    ∃ _ : CWStructure (IdSpace b),
      ∃ e : ∀ n, HCellCover.Spec.Lifts componentProj n ≃ Cell (IdSpace b) n,
        ∀ n k, characteristic (IdSpace b) n (e n k) = k.val := by
  obtain ⟨C,hC⟩ := liftedCW (projection_cover b)
  refine ⟨C,fun n => Equiv.cast (congrArg (fun S => @Cell (IdSpace b) _ S n) hC.symm),?_⟩
  intro n k
  change @characteristic (IdSpace b) _ C.toCellStructure n
    (Equiv.cast (congrArg (fun S => @Cell (IdSpace b) _ S n) hC.symm) k) = _
  generalize C.toCellStructure = T at hC ⊢
  subst T
  rfl

theorem existsFrame : ComponentFrameSpec.existsFrame := by
  intro X _ _ _ b A hA
  obtain ⟨l⟩ := relative_lifts b A hA
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨C,e,he⟩ := structure_over_component b
  obtain ⟨B,hB⟩ := preimageComplex (projection_cover b) e he A
  obtain ⟨a,ha⟩ := action_exists (f := ContinuousMap.id X) (b := b) hB e he
  choose i hi using index_lifts (f := ContinuousMap.id X) (b := b) hB e he
  choose d hd act using fun n => basisWithOrientation a n (ω n)
  choose r gen equiv using fun n => coordinatesAt b a ha (i n) (hi n) (d n) (act n) (l n)
  obtain ⟨δ,comm,_⟩ := coordinateBoundary A a r equiv
  refine ⟨C,ω,l,⟨⟨B,hB,e,he,a,ha,(existsComparison a).1.some,i,hi,r,?_,equiv,δ,comm⟩⟩⟩
  intro n c
  rw [← hd]
  exact gen n c

end IndexGeometry.TOP08.ComponentFrame
