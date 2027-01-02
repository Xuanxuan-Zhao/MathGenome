import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Effects
open P202Specs.Topology P202.Topology
open P202.Cellular.DiskAttachment
open scoped unitInterval
variable {M : Geometry.Space} {p q : ℕ} (A : Datum M p q)
set_option maxHeartbeats 900000
open private disk back shrink expand leftInverse rightInverse cellMap vertical
  Data.run Data.wall Data.zero Data.cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_5

def compareCell : P202.Cellular.DiskAttachment.Space (attach A) ≃ₜ Cell A where
  toFun := Quotient.lift (s := setoid (attach A))
    (Sum.elim (base A) (fun x => cellMap A (back x))) (by
      intro x y h
      change _root_.Relation.EqvGen (Relation (attach A)) x y at h
      induction h with
      | rel _ _ h => cases h with
        | glue z => exact Quot.sound ⟨z,rfl,rfl⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ik => exact ih.trans ik)
  invFun := Quot.lift (Sum.elim (inclusion (attach A))
    (fun x => characteristic (attach A) (disk x))) (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact Quotient.sound (_root_.Relation.EqvGen.rel _ _ (Relation.glue z)))
  left_inv x := by refine Quotient.inductionOn x ?_; rintro (x|x) <;> rfl
  right_inv x := by refine Quot.inductionOn x ?_; rintro (x|x) <;> rfl
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨(base A).continuous,
      (cellMap A).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  continuous_invFun := by
    apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨(inclusion (attach A)).continuous,
      (characteristic (attach A)).continuous.comp (continuous_subtype_val.subtype_mk _)⟩

def compareTrace : ContinuousMap.HomotopyEquiv (P202.Cellular.DiskAttachment.Space (attach A)) (Trace A) :=
  (compareCell A).toHomotopyEquiv.trans
    ⟨expand A, shrink A, ⟨(rightInverse A).toHomotopy⟩, ⟨(leftInverse A).toHomotopy⟩⟩

lemma pi_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    piMap (g.comp f) x = (piMap g (f x)).comp (piMap f x) :=
  induced_comp (⟨f,rfl⟩ : PointedMap X Y x (f x)) (⟨g,rfl⟩ : PointedMap Y Z (f x) (g (f x)))

def transport (x : M) : Pi1 (P202.Cellular.DiskAttachment.Space (attach A)) (inclusion (attach A) x) ≃*
    Pi1 (Trace A) (incoming A x) :=
  MulEquiv.ofBijective _ (homotopyEquiv_induced_bijective (compareTrace A)
    (inclusion (attach A) x) (incoming A x) rfl)

lemma transport_inclusion (x : M) (b : Pi1 M x) :
    transport A x ((pointedInclusion (attach A) x).induced b) = piMap (start A) x b :=
  DFunLike.congr_fun (pi_comp (inclusion (attach A)) (compareTrace A).toFun x).symm b

theorem two : twoType := by
  intro M h q A z
  have := (Covering.manifold M.model M).2.1
  obtain ⟨η,hη⟩ := Covering.twoCell (attach A) z
  refine ⟨η,fun x d => ?_⟩
  obtain ⟨e,he⟩ := hη x d
  refine ⟨e.trans (transport A x),fun b => ?_⟩
  rw [MulEquiv.trans_apply, he, transport_inclusion]

theorem higher : higherType := by
  intro M h p q A hp x
  have := (Covering.manifold M.model M).2.1
  obtain ⟨e,he⟩ := Covering.higherCell (p+1) (by omega) (attach A) x
  have E : (e.trans (transport A x)).toMonoidHom = piMap (start A) x := by
    apply MonoidHom.ext
    intro b
    exact (congrArg (transport A x) (he b)).trans (transport_inclusion A x b)
  rw [← E]
  exact (e.trans (transport A x)).bijective

lemma pi_bij_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (hf : Function.Bijective (piMap f x))
    (hg : Function.Bijective (piMap g (f x))) :
    Function.Bijective (piMap (g.comp f) x) := by
  rw [pi_comp]
  exact hg.comp hf

theorem outgoing : outgoingType := by
  intro M h p q A _ hc hq
  obtain ⟨G,P,_⟩ := (IndexGeometry.TOP08.Rounding.realization A).1
  obtain ⟨B,H,Q,e,l,_,_,he,_⟩ := dualHandle A G P
  have : ConnectedSpace P.N := P.level.surjective.connectedSpace P.level.continuous
  let k := (Q.body.trans e.toHomeomorph).trans P.body.symm
  let i := P.level.toHomotopyEquiv.toFun
  let j := k.toHomotopyEquiv.toFun
  refine ⟨(IndexGeometry.TOP08.Rounding.outgoing_closed A).continuous, fun x => ?_⟩
  have E : (⟨outgoingMap A,(IndexGeometry.TOP08.Rounding.outgoing_closed A).continuous⟩ :
      C(Outgoing A,Trace A)) = j.comp ((start B).comp i) := by
    ext y
    exact (P.body.symm_apply_eq.mpr (he y)).symm
  rw [E]
  apply pi_bij_comp
  · apply pi_bij_comp
    · exact homotopyEquiv_induced_bijective P.level.toHomotopyEquiv x _ rfl
    · exact higher B hq _
  · exact homotopyEquiv_induced_bijective k.toHomotopyEquiv _ _ rfl

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open JointTopology.CellQuotients P202.Homology.CellLocalization
set_option backward.isDefEq.respectTransparency false

def cellPair : Pair := ⟨TopCat.of (Cell A),Set.range (base A)⟩

def charMap : diskPair (p+1) ⟶ cellPair A where
  map := TopCat.ofHom ⟨fun x => cellMap A (asBlock x),
    (cellMap A).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  mapsTo := by
    intro x hx
    exact ⟨core A (rim ⟨x,hx⟩),Quot.sound ⟨rim ⟨x,hx⟩,rfl,rfl⟩⟩

open scoped Classical in
def detect : Cell A → Option (D p) :=
  Quot.lift (Sum.elim (fun _ => none) (fun x => if ‖x.val‖ = 1 then none else some x))
    (by
      rintro _ _ ⟨z,rfl,rfl⟩
      simp [edge,mem_sphere_zero_iff_norm.mp z.property])

lemma detect_inside (x : (diskPair (p+1)).space) (hx : x ∉ (diskPair (p+1)).subspace) :
    detect A ((charMap A).map x) = some (asBlock x) := by
  classical
  exact if_neg (show ¬ ‖x.val‖ = 1 from hx)

def blockHomeo (p : ℕ) : (diskPair (p+1)).space ≃ₜ D p where
  toFun := asBlock
  invFun := disk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def gluing : Gluing (charMap A) M where
  i := base A
  old x := Set.mem_range_self x
  quot := by
    let e := (Homeomorph.refl M).sumCongr (blockHomeo p)
    have eq : Sum.elim (base A) (fun x : (diskPair (p+1)).space => cellMap A (asBlock x)) =
        Quot.mk (glue (core A) edge) ∘ e := by funext x; cases x <;> rfl
    exact eq.symm ▸ (isQuotientMap_quot_mk (r := glue (core A) edge)).comp e.isQuotientMap
  pre x := by
    refine ⟨?_, fun hx => (charMap A).mapsTo hx⟩
    rintro ⟨y,hy⟩
    by_contra hx
    have e : none = some (asBlock x) := (congrArg (detect A) hy).trans (detect_inside A x hx)
    contradiction
  inj := by
    intro x hx y hy e
    have h := congrArg (detect A) e
    rw [detect_inside A x hx, detect_inside A y hy] at h
    exact (blockHomeo p).injective (Option.some.inj h)

lemma charIso (j : ℕ) : IsIso ((H (↑j)).map (charMap A)) := by
  let n := p+1
  apply (gluing A).excision ℤ ℤ
    (isClosed_eq continuous_subtype_val.norm continuous_const)
    {x | 1/2 < ‖x.val‖} (isOpen_lt continuous_const continuous_subtype_val.norm) _ j
  refine ⟨?_,outerDiskDeformation n,outerDiskDeformation_zero n,
    outerDiskDeformation_one n,outerDiskDeformation_fixed n⟩
  intro x hx
  change ‖x.val‖ = 1 at hx
  change 1/2 < ‖x.val‖
  rw [hx]
  norm_num

def toTrace : cellPair A ⟶ tracePair A :=
  ⟨TopCat.ofHom (expand A), by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩⟩

def toCell : tracePair A ⟶ cellPair A :=
  ⟨TopCat.ofHom (shrink A), by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩⟩

lemma expandIso (j : ℤ) : IsIso ((H j).map (toTrace A)) := by
  have hr : P202Specs.PrismHomotopy.PairHomotopy (toTrace A ≫ toCell A) (𝟙 (cellPair A)) :=
    ⟨(rightInverse A).toHomotopy, by
      intro t x
      exact ((rightInverse A).eq_snd t x.property).symm ▸
        (show ContinuousMap.id (Cell A) x.val ∈ (cellPair A).subspace from x.property)⟩
  have hl : P202Specs.PrismHomotopy.PairHomotopy (toCell A ≫ toTrace A) (𝟙 (tracePair A)) :=
    ⟨(leftInverse A).toHomotopy, by
      intro t x
      exact ((leftInverse A).eq_snd t x.property).symm ▸
        (show ContinuousMap.id (Trace A) x.val ∈ (tracePair A).subspace from x.property)⟩
  refine ⟨(H j).map (toCell A),?_,?_⟩
  · rw [← Functor.map_comp, show (H j).map _ = (H j).map (𝟙 (cellPair A)) from
      (P202.PrismHomotopy.relativeHomology ℤ ℤ hr j).1, (H j).map_id]
  · rw [← Functor.map_comp, show (H j).map _ = (H j).map (𝟙 (tracePair A)) from
      (P202.PrismHomotopy.relativeHomology ℤ ℤ hl j).1, (H j).map_id]

def lowered : diskPair (p+1) ⟶ tracePair A := charMap A ≫ toTrace A

lemma loweredIso (j : ℕ) : IsIso ((H (↑j)).map (lowered A)) := by
  have := charIso A j
  have := expandIso A j
  rw [lowered, Functor.map_comp]
  infer_instance

def motion : C(I × (diskPair (p+1)).space,Trace A) :=
  ⟨fun z => Data.run (vertical A) z.1 (asBlock z.2) (center q),
    Data.cont (vertical A) continuous_fst (continuous_snd.subtype_val.subtype_mk _)
      continuous_const⟩

lemma motion_wall (t : I) (x : (diskPair (p+1)).sub) :
    motion A (t,x.val) = cylinder A (core A (rim x),unitInterval.symm t) :=
  Data.wall (vertical A) t (rim x) (center q)

theorem homology : homologyType := by
  intro M _ p q A _
  have hi : IsIso ((H (↑p+1)).map (lowered A)) := by
    rw [show (↑p+1 : ℤ) = ↑(p+1) by omega]
    exact loweredIso A (p+1)
  refine ⟨lowered A,motion A,fun x => Data.zero (vertical A) (asBlock x) (center q),
    motion_wall A,fun _ => rfl,?_,hi,?_,?_,?_⟩
  · intro x
    have h := motion_wall A 1 x
    rw [unitInterval.symm_one] at h
    exact h
  · obtain ⟨e⟩ := (P202.SpheresDisks.diskHomology ℤ ℤ (p+1) (p+1)).1 rfl
    rw [Nat.cast_add,Nat.cast_one] at e
    exact ⟨(asIso ((H (↑p+1)).map (lowered A))).symm.toLinearEquiv.trans e⟩
  · intro j hj
    by_cases h : j < 0
    · exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ _ j h).2
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
    have := loweredIso A n
    exact ((P202.SpheresDisks.diskHomology ℤ ℤ (p+1) n).2 (by omega)).of_iso
      (asIso ((H (↑n)).map (lowered A))).symm
  · obtain ⟨h,_,hn⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
    exact ⟨h,(hn _ _ (lowered A)).2.2 _ _ (by simp)⟩

end IndexGeometry.TOP08.Surgery.Effects
