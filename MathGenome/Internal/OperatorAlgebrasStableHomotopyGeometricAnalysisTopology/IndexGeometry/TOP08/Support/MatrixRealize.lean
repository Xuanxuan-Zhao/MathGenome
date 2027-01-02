import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixPairedTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixFaceCW
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SHandleBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckHomology
import Mathlib.Data.Matrix.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Realization of an invertible two-level handle matrix

For TOP08 3.A1 the paired trace supplies an ordinary marked cobordism.
The disk fillings give the incoming fundamental group comparison. In
reverse both handle indices are at least three. The two incidence
calculations take place on the same cover, with the row convention for
free left modules. Apply the lifted homology test to each marked face.
In rank zero the cylinder itself carries both empty layers.
-/

noncomputable section
namespace IndexGeometry.TOP08.MatrixRealize
open IndexGeometry.TOP08.Geometry BandSpec Set P202Specs.Topology
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Algebra
variable {G : Type} [Group G] {n : ℕ}
abbrev Square (G : Type) (n : ℕ) := Matrix (Fin n) (Fin n) (RingOf G)

def adjoint (A : Square G n) : Square G n :=
  Matrix.of fun i j => bar (A j i)

theorem adjoint_one : adjoint (1 : Square G n) = 1 := by
  apply Matrix.ext
  intro i j
  change bar ((1 : Square G n) j i) = _
  by_cases h : i = j
  · subst j
    simp [MonoidAlgebra.one_def,bar]
  · simp [h,Ne.symm h]

theorem adjoint_mul
    (A B : Square G n) : adjoint (A*B) = adjoint B * adjoint A := by
  apply Matrix.ext
  intro i j
  change bar ((A * B) j i) = _
  simp only [Matrix.mul_apply,map_sum,Bands.bar_mul,adjoint,Matrix.of_apply]

theorem reverseUnit
    {A B : Square G n} (h : IsUnit A) (e : ℤˣ)
    (eq : ∀ i j, B j i = e.val • bar (A i j)) : IsUnit B := by
  obtain ⟨u,rfl⟩ := h
  have hu : IsUnit (adjoint u.val) := by
    refine ⟨⟨adjoint u.val,adjoint u.inv,?_,?_⟩,rfl⟩
    · rw [← adjoint_mul,u.inv_val,adjoint_one]
    · rw [← adjoint_mul,u.val_inv,adjoint_one]
  rcases Int.units_eq_one_or e with rfl | rfl
  · have H : B = adjoint u.val := Matrix.ext fun i j => by simpa [adjoint] using eq j i
    exact H.symm ▸ hu
  · have H : B = -adjoint u.val := Matrix.ext fun i j => by
      simpa [adjoint] using eq j i
    rw [H]
    exact hu.neg

/-- Row coordinates for free left modules, including rank zero. -/
theorem rowBijective {R : Type} [Ring R] {A : Matrix (Fin n) (Fin n) R}
    (h : IsUnit A) : Function.Bijective (fun v : Fin n → R => v ᵥ* A) := by
  obtain ⟨u,rfl⟩ := h
  let f := fun v : Fin n → R => v ᵥ* u.val
  let g := fun v : Fin n → R => v ᵥ* u.inv
  have l : Function.LeftInverse g f := fun v => by
    dsimp [f,g]
    rw [Matrix.vecMul_vecMul,Units.mul_inv,Matrix.vecMul_one]
  have r : Function.RightInverse g f := fun v => by
    dsimp [f,g]
    rw [Matrix.vecMul_vecMul,Units.inv_mul,Matrix.vecMul_one]
  exact ⟨l.injective,r.surjective⟩

end Algebra
open CategoryTheory HomologicalComplex P202Specs.ChainLES
open JointTopology.Surgery.SDeckHomology.Spec

theorem bijectiveOfRows {n : ℕ} {R M N : Type} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (a : Module.Basis (Fin n) R M) (b : Module.Basis (Fin n) R N)
    (f : M →ₗ[R] N) (A : Matrix (Fin n) (Fin n) R) (unit : IsUnit A)
    (rows : ∀ i, f (a i) = ∑ j, A i j • b j) : Function.Bijective f := by
  have mat (i j : Fin n) : b.repr (f (a i)) j = A i j := by
    rw [rows,map_sum,Finsupp.finsetSum_apply]
    simp [map_smul,Finsupp.single_apply]
  have eq : (fun x => b.equivFun (f x)) = fun x => a.equivFun x ᵥ* A := by
    funext x j
    have h := congrFun (JointTopology.Surgery.SDeckHomology.rowCoordinates a b f x) j
    change b.repr (f x) j = ∑ i, a.repr x i * b.repr (f (a i)) j at h
    simp_rw [mat] at h
    exact h
  have H : Function.Bijective (b.equivFun ∘ f) := by
    rw [Function.comp_def, eq]
    exact (rowBijective unit).comp a.equivFun.bijective
  exact (b.equivFun.bijective.of_comp_iff' _).mp H

/-- A two-layer filtration with a bijective differential has zero total
relative homology in all degrees. The lower index is arbitrary so the
same argument applies after reversal. -/
theorem twoLayerZero {S : ShortComplex ComplexZ.{0}} (h : DegreewiseShortExact S)
    (k : ℤ) (lo : ∀ i, i ≠ k → Subsingleton (S.X₁.homology i))
    (hi : ∀ i, i ≠ k+1 → Subsingleton (S.X₃.homology i))
    (d : Function.Bijective (connecting h (k+1) k (by simp))) :
    ∀ i, Subsingleton (S.X₂.homology i) := by
  let se := shortExact_of_degreewise_shortExact S h
  have iso (i j : ℤ) (r : (ComplexShape.down ℤ).Rel i j) : IsIso (se.δ i j r) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change j + 1 = i at r
    subst i
    by_cases hj : j = k
    · subst j
      exact d
    have := lo j hj
    have := hi (j+1) (by omega)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  intro i
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (se.homology_exact₂ i).isZero_of_both_zeros
  · change homologyMap S.f i = 0
    rw [← cancel_epi (se.δ (i+1) i (by simp)),se.δ_comp,Limits.comp_zero]
  · change homologyMap S.g i = 0
    rw [← cancel_mono (se.δ i (i-1) (by simp)),se.comp_δ,Limits.zero_comp]
open JointTopology JointTopology.Surgery.SDeckAction.Spec
open JointTopology.DiskCopies P202Specs.RelativeSingularChains

/-- Pass from the differential expressed on marked generators to vanishing
of the lifted homology relative to the initial cylinder. -/
theorem liftedZero {Y E : Type} [TopologicalSpace E] (p : E → Y)
    {A V : Set Y} (sub : A ⊆ V)
    (h : DegreewiseShortExact (liftedSequence p (range id) sub))
    (k : ℤ)
    (lo : ∀ i, i ≠ k → Subsingleton (H (liftedPair p V A) i))
    (hi : ∀ i, i ≠ k+1 → Subsingleton (H (liftedPair p (range id) V) i))
    (lin : actsLinearly (action p (MonoidHom.id _) (range id) V)
      (action p (MonoidHom.id _) V A) (k+1) k
      (connecting h (k+1) k (by simp) ≫ pushH k (Incidence.forgetOuter p A V)))
    {n : ℕ} (R : Square (deckGroup p) n) (unit : IsUnit R)
    [m : Module (RingOf (deckGroup p)) (H (liftedPair p (range id) V) (k+1))]
    [l : Module (RingOf (deckGroup p)) (H (liftedPair p V A) k)]
    (hm : ∀ (r : RingOf (deckGroup p)) (x : H (liftedPair p (range id) V) (k+1)),
      r • x = (rep (action p (MonoidHom.id _) (range id) V) (k+1)).asAlgebraHom r x)
    (hl : ∀ (r : RingOf (deckGroup p)) (x : H (liftedPair p V A) k),
      r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x)
    (u : Module.Basis (Fin n) (RingOf (deckGroup p)) (H (liftedPair p (range id) V) (k+1)))
    (b : Module.Basis (Fin n) (RingOf (deckGroup p)) (H (liftedPair p V A) k))
    (rows : ∀ a, (connecting h (k+1) k (by simp) ≫
        pushH k (Incidence.forgetOuter p A V)) (u a) =
      ∑ j, (show H (liftedPair p V A) k from
        (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom (R a j) (b j))) :
    ∀ i, Subsingleton (H (liftedPair p (range id) A) i) := by
  let q := fun i => pushH i (Incidence.forgetOuter p A V)
  have flat (i : ℤ) : Function.Bijective (q i) :=
    ConcreteCategory.bijective_of_isIso
      ((relativeHomologyFunctor ℤ ℤ i).mapIso (HandleBoundary.flatten p A V)).hom
  refine twoLayerZero h k (fun i hi' => ?_) hi ?_
  · have : Subsingleton ((relativeHomologyFunctor ℤ ℤ i).obj (liftedPair p V A)) := lo i hi'
    exact (flat i).1.subsingleton
  let δ := connecting h (k+1) k (by simp) ≫ q k
  let f : H (liftedPair p (range id) V) (k+1) →ₗ[RingOf (deckGroup p)]
      H (liftedPair p V A) k :=
    { toFun := δ
      map_add' := map_add δ.hom
      map_smul' := by
        intro r x
        change δ (r • x) = r • (show H (liftedPair p V A) k from δ x)
        rw [hm,hl]
        exact lin r x }
  apply ((flat k).of_comp_iff' _).mp
  apply bijectiveOfRows u b f R unit
  intro a
  simp_rw [hl]
  exact rows a
open private relativeZero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_7

/-- Reduce from the cylinder to its marked end and remove the redundant
outer subtype of the total lift. -/
theorem endZero {Y E : Type} [TopologicalSpace E] (p : E → Y)
    {A V : Set Y} (sub : A ⊆ V)
    {K : unitInterval × fullLift p V → fullLift p V}
    (hk : CoreData.Strong {x | p x.val ∈ A} K)
    (hz : ∀ i, Subsingleton (H (liftedPair p (range id) V) i)) (i : ℤ) :
    Subsingleton (H ⟨TopCat.of E,p ⁻¹' A⟩ i) := by
  let P := liftedPair p A A
  let e : P.sub ≃ₜ P.space :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have self : Subsingleton ((relativeHomologyFunctor ℤ ℤ i).obj (liftedPair p A A)) := relativeZero P e.toHomotopyEquiv (fun _ => rfl) i
  have retract : IsIso (pushH i (OneLayer.inc p A sub)) :=
    OneLayer.incIso (Subset.rfl : A ⊆ A) sub hk i
  have low : Subsingleton (H (liftedPair p V A) i) :=
    (ConcreteCategory.bijective_of_isIso (pushH i (OneLayer.inc p A sub))).2.subsingleton
  let S := liftedSequence p (range id) sub
  obtain ⟨h,_⟩ := (JointTopology.Surgery.SDeckHomology.deckTriple p (MonoidHom.id _)
    (range id) A V sub).2
  have lower : Subsingleton (S.X₁.homology i) := by
    have : Subsingleton ((relativeHomologyFunctor ℤ ℤ i).obj (liftedPair p V A)) := low
    exact (ConcreteCategory.bijective_of_isIso
      ((relativeHomologyFunctor ℤ ℤ i).mapIso (HandleBoundary.flatten p A V)).hom).1.subsingleton
  have middle : Subsingleton (S.X₂.homology i) := by
    apply ModuleCat.isZero_iff_subsingleton.mp
    exact ((shortExact_of_degreewise_shortExact S h).homology_exact₂ i).isZero_of_both_zeros
      ((ModuleCat.isZero_iff_subsingleton.mpr lower).eq_of_src _ _)
      ((ModuleCat.isZero_iff_subsingleton.mpr (hz i)).eq_of_tgt _ _)
  let flat : (⟨TopCat.of E,p ⁻¹' A⟩ : Pair.{0}) ≅ liftedPair p (range id) A :=
    { hom := ⟨TopCat.ofHom ⟨fun x => ⟨x,⟨_,rfl⟩⟩,continuous_id.subtype_mk _⟩,fun _ h => h⟩
      inv := ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
      hom_inv_id := by rfl
      inv_hom_id := by rfl }
  have : Subsingleton ((relativeHomologyFunctor ℤ ℤ i).obj (liftedPair p (range id) A)) := middle
  exact (ConcreteCategory.bijective_of_isIso
    ((relativeHomologyFunctor ℤ ℤ i).mapIso flat).hom).1.subsingleton
open JointTopology.Incidence P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.CompactOrientation

theorem transportUnit {G G' : Type} [Group G] [Group G'] (φ : G →* G')
    {n : ℕ} {R : Square G n} (h : IsUnit R) :
    IsUnit (R.map (MonoidAlgebra.mapDomainRingHom ℤ φ)) :=
  h.map (MonoidAlgebra.mapDomainRingHom ℤ φ).mapMatrix

open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskSpec P202Specs.SingularChains
open private JointTopology.LocalDegree.gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

/-- The basis from a one-layer calculation can use the exact disk lifts
and orientations specified in the incidence formula. -/
theorem chosenBasis {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} (hp : regularCover p)
    {d k q n : ℕ} {L : HandleData.Closed.{0} d} {W X : Body (d+1)}
    {f : W.X → X.X} {ms : List (Mark L X k q)} {j : X.X → B} {V : Set B}
    (hc : OneLayer.calculation (W := W) p f ms j V)
    (e : Fin n ≃ {m // m ∈ ms})
    (c : Fin n → (diskPair k ⟶ liftedPair p V (j '' range f)))
    (z : Fin n → H (diskPair k) k) (hz : ∀ i, IsGenerator ℤ (z i))
    (proj : ∀ i x, p ((c i).map x).val = j ((e i).val.2 (axis k q (OneLayer.coord k x)))) :
    let Q := liftedPair p V (j '' range f)
    ∃ m : Module (RingOf (deckGroup p)) (H Q k),
      letI := m
      (∀ (r : RingOf (deckGroup p)) (x : H Q k),
        r • x = (rep (action p (MonoidHom.id _) V (j '' range f)) k).asAlgebraHom r x) ∧
      ∃ b : Module.Basis (Fin n) (RingOf (deckGroup p)) (H Q k),
        ∀ i, b i = pushH k (c i) (z i) := by
  let I := {m // m ∈ ms}
  let a : (diskPair k).space := ⟨0,by simp⟩
  let : Nonempty (diskPair k).space := ⟨a⟩
  let : ContractibleSpace (diskPair k).space := JointTopology.Singular.diskContractible _
  let u := axis k q (OneLayer.coord k a)
  obtain ⟨_,⟨l,hl⟩,calcBasis⟩ := hc
  have lift (i : I) : ∃ g : deckGroup p, g.val (l i u) = ((c (e.symm i)).map a).val := by
    apply hp.2
    rw [proj,e.apply_symm_apply]
    exact congrFun (hl i).2 u
  choose g hg using lift
  let l' := fun i : I => (g i).val ∘ l i
  have hl' (i : I) : Continuous (l' i) ∧ p ∘ l' i = j ∘ i.val.2 := by
    refine ⟨(g i).val.continuous.comp (hl i).1,funext fun x => ?_⟩
    exact ((g i).property _).trans (congrFun (hl i).2 x)
  have localIso : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  let o := fun i : I => pushH k (intoLocal k) (z (e.symm i))
  have ho (i : I) : IsGenerator ℤ (o i) :=
    (JointTopology.LocalDegree.gen_iff ℤ (pushH k (intoLocal k)) _).mpr (hz _)
  obtain ⟨w,b,hw,hb,m,hm,basis,he,_⟩ := (calcBasis l' hl').2 o ho
  refine ⟨m,hm,basis.reindex e.symm,fun i => ?_⟩
  have ew (i : I) : w i = z (e.symm i) :=
    (ConcreteCategory.bijective_of_isIso (pushH k (intoLocal k))).1 (hw i).2
  have eb (i : I) : b i = c (e.symm i) := by
    have eq := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
      (continuous_subtype_val.comp (b i).map.hom.continuous)
      (continuous_subtype_val.comp (c (e.symm i)).map.hom.continuous)
      (by
        funext x
        change p ((b i).map x).val = p ((c (e.symm i)).map x).val
        rw [hb,proj,e.apply_symm_apply]
        exact congrFun (hl' i).2 _) a ((hb i a).trans (hg i))
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrFun eq x)
  rw [Module.Basis.reindex_apply,he,eb,ew,Equiv.symm_symm,e.symm_apply_apply]

/-- No choice of orientation or lift is imposed on the input matrix. -/
theorem acyclicOfLayerMatrix {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) {E : Type} [TopologicalSpace E] [ConnectedSpace E] {p : E → C.W.X}
    (hp : regularCover p) {R : Square (deckGroup p) n} (unit : IsUnit R)
    (mat : MatrixDualSpec.incidenceAt T p R) :
    ∀ r, Subsingleton (H ⟨TopCat.of E,p ⁻¹' range C.incoming.map⟩ r) := by
  obtain ⟨i,t,h,c,u,z,w,gen,pc,pu,rows⟩ := mat
  obtain ⟨lo,hi,h',lin⟩ := Handles.stages T hp
  obtain ⟨_,sub,K,hK,_⟩ := Handles.incoming T hp
  obtain ⟨l,hl,b,hb⟩ := chosenBasis hp lo i c z (fun a => (gen a).1) pc
  have upper := chosenBasis hp hi t
  dsimp only at upper
  rw [image_id] at upper
  obtain ⟨m,hm,a,ha⟩ := upper u w (fun a => (gen a).2) pu
  have vl := lo.1
  have vu := hi.1
  rw [image_id] at vu
  apply endZero p sub hK
  refine liftedZero p _ h k vl vu lin R unit (m := m) (l := l) hm hl a b ?_
  intro r
  erw [ha r]
  simp_rw [hb]
  exact rows r

theorem acyclicOfIncidence {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C 2) {E : Type} [TopologicalSpace E] [ConnectedSpace E] {p : E → C.W.X}
    (hp : regularCover p) {R : Square (deckGroup p) n} (unit : IsUnit R)
    (mat : MatrixRealizeSpec.incidence T p R) :
    ∀ r, Subsingleton (H ⟨TopCat.of E,p ⁻¹' range C.incoming.map⟩ r) :=
  acyclicOfLayerMatrix T hp unit mat

end IndexGeometry.TOP08.MatrixRealize

namespace IndexGeometry.TOP08.MatrixRealize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set P202Specs.Topology JointTopology
namespace CellStep
open P202.Topology P202.Cellular
open P202.Topology.DiskAttachmentProof
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {k : ℕ}

def Preserves (f : C(X,Y)) : Prop :=
  ∀ x : X, Function.Bijective (show PointedMap X Y x (f x) from ⟨f,rfl⟩).induced

theorem Preserves.comp {g : C(Y,Z)} {f : C(X,Y)} (hg : Preserves g) (hf : Preserves f) :
    Preserves (g.comp f) := by
  intro x
  let a : PointedMap X Y x (f x) := ⟨f,rfl⟩
  let b : PointedMap Y Z (f x) (g (f x)) := ⟨g,rfl⟩
  change Function.Bijective (b.comp a).induced
  rw [induced_comp]
  exact (hg (f x)).comp (hf x)

theorem ofEquiv (e : ContinuousMap.HomotopyEquiv X Y) : Preserves e.toFun := by
  intro x
  have eq := funext (homotopyEquivPi1_apply e x)
  exact eq ▸ (homotopyEquivPi1 e x).bijective

theorem includeDisk [PathConnectedSpace X] (a : C(Sphere k,X)) (hk : 2 ≤ k)
    (z : Sphere k)
    (fill : k = 2 → ∃ d : C(Disk k,X), ∀ v, d (boundaryInclusion k v) = a v) :
    Preserves (DiskAttachment.inclusion a) := by
  intro x
  by_cases h : k = 2
  · obtain ⟨d,hd⟩ := fill h
    let r := descend a (ContinuousMap.id X) d (fun v => (hd v).symm)
    let b : PointedMap (DiskAttachment.Space a) X (DiskAttachment.inclusion a x) x :=
      ⟨r,rfl⟩
    let i := DiskAttachment.pointedInclusion a x
    have left : Function.LeftInverse b.induced i.induced := by
      intro u
      change (b.induced.comp i.induced) u = u
      rw [← induced_comp,show b.comp i = PointedMap.id x from rfl,P202.Topology.induced_id]
      rfl
    exact ⟨left.injective,(attachedDiskInducedSurjectiveAndKernel a hk z x
      (Classical.choice (PathConnectedSpace.joined x _))).1⟩
  · obtain ⟨e,he⟩ := attachedHigherCell k (by omega) a x
    change Function.Bijective (DiskAttachment.pointedInclusion a x).induced
    rw [← funext he]
    exact e.bijective

/- A compact embedded disk glued exactly along its boundary is the
topological adjunction with its actual old-space inclusion. -/
open private P202.Topology.sphere_pathConnected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

theorem insertDisk [CompactSpace X] [T2Space Y]
    (hk : 2 ≤ k) (f : C(X,Y)) (g : C(Disk k,Y))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (cover : ∀ y, y ∈ range f ∨ y ∈ range g)
    (meet : ∀ v, g v ∈ range f ↔ ‖v.val‖ = 1)
    (fill : k = 2 → ∃ d : C(Disk k,X), ∀ v : Sphere k,
      f (d (boundaryInclusion k v)) = g (boundaryInclusion k v)) :
    (ConnectedSpace Y → ConnectedSpace X) ∧
      (PathConnectedSpace X → PathConnectedSpace Y ∧ Preserves f) := by
  have old (z : Sphere k) : ∃ x, f x = g (boundaryInclusion k z) :=
    (meet _).mpr (mem_sphere_zero_iff_norm.mp z.property)
  choose a ha using old
  let b : C(Sphere k,X) := ⟨a,(f.continuous.isClosedEmbedding hf).isEmbedding.continuous_iff.mpr
    (by rw [show f ∘ a = g ∘ boundaryInclusion k from funext ha]
        exact g.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  let F := descend b f g ha
  have cross (x : X) (v : Disk k) (e : f x = g v) :
      DiskAttachment.inclusion b x = DiskAttachment.characteristic b v := by
    let z : Sphere k := ⟨v.val,mem_sphere_zero_iff_norm.mpr ((meet v).mp ⟨x,e⟩)⟩
    have eq : x = b z := hf (e.trans (ha z).symm)
    rw [eq]
    exact glue b z
  have bij : Function.Bijective F := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with
      | h u =>
        induction v using Quotient.inductionOn with
        | h v =>
          intro eq
          cases u <;> cases v
          · exact congrArg (DiskAttachment.inclusion b) (hf eq)
          · exact cross _ _ eq
          · exact (cross _ _ eq.symm).symm
          · exact congrArg (DiskAttachment.characteristic b) (hg eq)
    · intro y
      rcases cover y with ⟨x,rfl⟩ | ⟨v,rfl⟩
      · exact ⟨DiskAttachment.inclusion b x,rfl⟩
      · exact ⟨DiskAttachment.characteristic b v,rfl⟩
  let : CompactSpace (Disk k) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (DiskAttachment.Space b) :=
    @Quotient.compactSpace _ _ (DiskAttachment.setoid b) inferInstance
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij) F.continuous
  let z : Sphere k := ⟨EuclideanSpace.single ⟨0,by omega⟩ (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  constructor
  · intro cy
    have : ConnectedSpace (DiskAttachment.Space b) := H.symm.surjective.connectedSpace H.symm.continuous
    let := P202.Topology.sphere_pathConnected k hk
    have : PreconnectedSpace X := by
      apply preconnectedSpace_of_forall_constant
      intro u hu x y
      let v := ContinuousMap.const (Disk k) (u (b z))
      let w := descend b ⟨u,hu⟩ v (fun t =>
        PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Sphere k)) (hu.comp b.continuous))
      exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace (DiskAttachment.Space b))
        w.continuous (x := DiskAttachment.inclusion b x) (y := DiskAttachment.inclusion b y)
    exact { toNonempty := ⟨b z⟩ }
  intro px
  let := attachment_pathConnected b z
  refine ⟨H.surjective.pathConnectedSpace H.continuous,?_⟩
  have step := includeDisk b hk z (by
    intro h
    obtain ⟨d,hd⟩ := fill h
    exact ⟨d,fun v => hf ((hd v).trans (ha v).symm)⟩)
  have eq : H.toHomotopyEquiv.toFun.comp (DiskAttachment.inclusion b) = f := ContinuousMap.ext fun _ => rfl
  exact eq ▸ (ofEquiv H.toHomotopyEquiv).comp step

theorem fromStrong {A : Set Y} {K : unitInterval × Y → Y}
    (hk : CoreData.Strong A K) [PathConnectedSpace A] :
    PathConnectedSpace Y ∧ Preserves (⟨Subtype.val,continuous_subtype_val⟩ : C(A,Y)) := by
  let i : C(A,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : C(Y,A) := ⟨fun y => ⟨K (1,y),hk.2.2.1 y⟩,
    (hk.1.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have eq : r.comp i = ContinuousMap.id A := ContinuousMap.ext fun a =>
    Subtype.ext (hk.2.2.2 1 a.val a.property)
  let hom : (ContinuousMap.id Y).Homotopy (i.comp r) := ⟨⟨K,hk.1⟩,hk.2.1,fun _ => rfl⟩
  let e : ContinuousMap.HomotopyEquiv A Y :=
    ⟨i,r,by rw [eq],⟨hom.symm⟩⟩
  refine ⟨⟨⟨i (Classical.arbitrary A)⟩,fun y z => ?_⟩,ofEquiv e⟩
  have h (y : Y) : Joined y (i (r y)) := ⟨hom.evalAt y⟩
  exact (h y).trans (((PathConnectedSpace.joined (r y) (r z)).map i.continuous).trans (h z).symm)

open JointTopology.LayerData
variable {d q : ℕ} {L : HandleData.Closed.{0} d} {W U : HandleData.Body (d+1)}
  {F : HandleData.Face W L} {f : W.X → U.X} {ms : List (SurgeryData.Mark L U k q)}

def coreMap (m : SurgeryData.Mark L U k q) (v : Disk k) :=
  m.2 (axis k q (OneLayer.coord k v))

/-- For two-handles this asks only that the attaching circles bound
continuous disks in the old stage. -/
def Fills (f : W.X → U.X) (ms : List (SurgeryData.Mark L U k q)) : Prop :=
  k = 2 → ∀ m ∈ ms, ∃ a : C(Disk k,W.X), ∀ z : Sphere k,
    f (a (boundaryInclusion k z)) = coreMap m (boundaryInclusion k z)

theorem Preserves.congr {a b : C(X,Y)} (ha : Preserves a) (h : ∀ x, a x = b x) : Preserves b :=
  (ContinuousMap.ext h : a = b) ▸ ha

theorem cellStage [CompactSpace W.X]
    (h : marked F f ms) (hk : 2 ≤ k) (fill : Fills (W := W) f ms) :
    let A := cells (W := W) f ms
    CompactSpace A ∧ (ConnectedSpace A → ConnectedSpace W.X) ∧
    (PathConnectedSpace W.X → PathConnectedSpace A ∧
    Preserves (⟨fun x => ⟨f x,Or.inl (mem_range_self x)⟩,
      h.1.continuous.subtype_mk _⟩ : C(W.X,A))) := by
  let : T2Space U.X := U.smooth.topologicalManifold.hausdorff
  induction ms with
  | nil =>
    let A := cells (W := W) f ([] : List (SurgeryData.Mark L U k q))
    let i : W.X → A := fun x => ⟨f x,Or.inl (mem_range_self x)⟩
    have ci : Continuous i := h.1.continuous.subtype_mk _
    have bij : Function.Bijective i := by
      refine ⟨fun _ _ e => h.1.injective (congrArg Subtype.val e),?_⟩
      rintro ⟨y,⟨x,rfl⟩|⟨m,hm,_⟩⟩
      · exact ⟨x,rfl⟩
      · cases hm
    let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i bij) ci
    exact ⟨H.compactSpace,fun _ => H.symm.surjective.connectedSpace H.symm.continuous,fun _ => ⟨bij.2.pathConnectedSpace ci,ofEquiv H.toHomotopyEquiv⟩⟩
  | cons m ms ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp h.2.2
    have ht : marked F f ms :=
      ⟨h.1,fun a ha => h.2.1 a (List.mem_cons_of_mem _ ha),tail⟩
    obtain ⟨ca,back,forward⟩ := ih ht (fun e a ha => fill e a (List.mem_cons_of_mem _ ha))
    let A := cells (W := W) f ms
    let B := cells (W := W) f (m::ms)
    have sub : A ⊆ B := by
      rintro _ (x|⟨a,ha,y⟩)
      · exact .inl x
      · exact .inr ⟨a,List.mem_cons_of_mem _ ha,y⟩
    let inc : C(A,B) := ⟨Set.inclusion sub,continuous_inclusion sub⟩
    have data := (LayerRetract.cellTopology h).1 m (List.mem_cons_self ..)
    let g : C(Disk k,B) :=
      ⟨fun v => ⟨coreMap m v,Or.inr ⟨m,List.mem_cons_self ..,_,rfl,rfl⟩⟩,
        (data.1.continuous.comp (continuous_subtype_val.subtype_mk
          (fun v : Disk k => (OneLayer.coord k v).property))).subtype_mk _⟩
    have inj : Function.Injective g := by
      intro v w e
      have hcoord : OneLayer.coord k v = OneLayer.coord k w := data.1.injective (congrArg Subtype.val e)
      exact Subtype.ext (congrArg (fun x : HandleData.Disk k => x.val) hcoord)
    have cover (y : B) : y ∈ range inc ∨ y ∈ range g := by
      rcases y.property with hy|⟨a,ha,⟨v,t⟩,ht,he⟩
      · exact .inl ⟨⟨_,.inl hy⟩,rfl⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · let w : Disk k := ⟨v.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property⟩
        refine .inr ⟨w,Subtype.ext ?_⟩
        have pp : axis k q (OneLayer.coord k w) = (v,t) := Prod.ext rfl (Subtype.ext (show t.val = 0 from ht).symm)
        exact (congrArg a.2 pp).trans he
      · exact .inl ⟨⟨_,.inr ⟨a,ha,_,ht,he⟩⟩,rfl⟩
    have meet (v : Disk k) : g v ∈ range inc ↔ ‖v.val‖ = 1 := by
      constructor
      · rintro ⟨⟨y,hy⟩,e⟩
        have eq : y = coreMap m v := congrArg Subtype.val e
        rcases hy with ⟨x,rfl⟩|⟨b,hb,u,_,hu⟩
        · exact ((data.2 x (OneLayer.coord k v)).mp eq).choose
        · exact False.elim (disjoint_left.mp (apart b hb)
            (mem_range_self (axis k q (OneLayer.coord k v))) ⟨u,hu.trans eq⟩)
      · intro hv
        have ex : coreMap m v ∈ range f :=
          ⟨_,(data.2 _ (OneLayer.coord k v)).mpr ⟨hv,rfl⟩⟩
        exact ⟨⟨_,Or.inl ex⟩,rfl⟩
    have extend (e : k = 2) : ∃ a : C(Disk k,A), ∀ v : Sphere k,
        inc (a (boundaryInclusion k v)) = g (boundaryInclusion k v) := by
      obtain ⟨a,ha⟩ := fill e m (List.mem_cons_self ..)
      exact ⟨⟨fun v => ⟨f (a v),.inl (mem_range_self _)⟩,
        (h.1.continuous.comp a.continuous).subtype_mk _⟩,fun v => Subtype.ext (ha v)⟩
    have compact : CompactSpace B := by
      have : CompactSpace (Disk k) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact ⟨((isCompact_range inc.continuous).union (isCompact_range g.continuous)).of_isClosed_subset
        isClosed_univ (fun y _ => cover y)⟩
    obtain ⟨prev,next⟩ := insertDisk hk inc g (Set.inclusion_injective sub) inj cover meet extend
    refine ⟨compact,fun c => back (prev c),fun pw => ?_⟩
    obtain ⟨pa,pi⟩ := forward pw
    obtain ⟨pc,hpi⟩ := next pa
    refine ⟨pc,?_⟩
    exact (hpi.comp pi).congr (fun _ => rfl)

theorem layer {N : HandleData.Closed.{0} d} {G : HandleData.Face U N}
    (T : SurgeryData.HandleLayer F G k q) [CompactSpace W.X] [PathConnectedSpace W.X]
    (hk : 2 ≤ k) (fill : Fills (W := W) T.old (blocks T)) :
    PathConnectedSpace U.X ∧ ∃ c : Continuous T.old, Preserves ⟨T.old,c⟩ := by
  obtain ⟨h,_,H,hH⟩ := LayerRetract.layerMotion T (.inl inferInstance)
  obtain ⟨pa,pi⟩ := (cellStage h hk fill).2.2 inferInstance
  obtain ⟨pu,inc⟩ := fromStrong hH
  exact ⟨pu,h.1.continuous,(inc.comp pi).congr (fun _ => rfl)⟩

theorem cylinder {M : HandleData.Closed.{0} d} {C : HandleData.Cobordism L M}
    (T : SurgeryData.Cylinder C) [PathConnectedSpace L.X] :
    PathConnectedSpace C.W.X ∧ ∃ c : Continuous C.incoming.map, Preserves ⟨C.incoming.map,c⟩ := by
  let e := (Equiv.ofBijective T.j
    ⟨T.product.1.1.injective,T.product.2⟩).toHomeomorphOfIsInducing T.product.1.1.isInducing
  let i : C(L.X,L.X × unitInterval) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  let r : C(L.X × unitInterval,L.X) := ⟨Prod.fst,continuous_fst⟩
  let a : ContinuousMap.HomotopyEquiv L.X (L.X × unitInterval) :=
    ⟨i,r,.refl _,⟨⟨⟨fun z => (z.2.1,z.1*z.2.2),by fun_prop⟩,
      fun x => Prod.ext rfl (zero_mul _),fun x => Prod.ext rfl (one_mul _)⟩⟩⟩
  let b := a.trans e.toHomotopyEquiv
  have eq : ⇑b.toFun = C.incoming.map := funext T.base
  have hc : Continuous C.incoming.map := eq ▸ b.toFun.continuous
  have eq' : b.toFun = ⟨C.incoming.map,hc⟩ := ContinuousMap.ext T.base
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
  exact ⟨e.surjective.pathConnectedSpace e.continuous,hc,eq' ▸ ofEquiv b⟩

theorem layerConnected {N : HandleData.Closed.{0} d} {G : HandleData.Face U N}
    (T : SurgeryData.HandleLayer F G k q) [CompactSpace W.X] [ConnectedSpace U.X]
    (hk : 2 ≤ k) (fill : Fills (W := W) T.old (blocks T)) : ConnectedSpace W.X := by
  obtain ⟨h,_,H,hH⟩ := LayerRetract.layerMotion T (.inl inferInstance)
  let A := cells (W := W) T.old (blocks T)
  let r : U.X → A := fun y => ⟨H (1,y),hH.2.2.1 y⟩
  have cr : Continuous r := (hH.1.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have sr : Function.Surjective r := fun y => ⟨y.val,Subtype.ext (hH.2.2.2 1 _ y.property)⟩
  exact (cellStage h hk fill).2.1 (sr.connectedSpace cr)

variable {M : HandleData.Closed.{0} d} {C : HandleData.Cobordism L M}

theorem twoLayer (T : SurgeryData.TwoLayer C k) [PathConnectedSpace L.X]
    (hk : 2 ≤ k) (fill : Fills (W := T.initial.W) T.lower.old (blocks T.lower)) :
    PathConnectedSpace C.W.X ∧ ∃ c : Continuous C.incoming.map, Preserves ⟨C.incoming.map,c⟩ := by
  have := T.initial.compact
  have := T.intermediate.compact
  obtain ⟨p₀,c₀,h₀⟩ := cylinder T.cylinder
  obtain ⟨p₁,c₁,h₁⟩ := layer T.lower hk fill
  obtain ⟨p₂,c₂,h₂⟩ := layer T.upper (by omega) (fun h => by omega)
  have eq : T.upper.old ∘ T.lower.old ∘ T.initial.incoming.map = C.incoming.map := by
    rw [T.lowerBase,T.upperBase]
  exact ⟨p₂,eq ▸ c₂.comp (c₁.comp c₀),(h₂.comp (h₁.comp h₀)).congr (congrFun eq)⟩

/-- A presentation read from an a priori possibly disconnected end.
Indices at least three imply both connectedness and the π₁ comparison. -/
theorem highIndices (T : SurgeryData.TwoLayer C k) [ConnectedSpace C.W.X]
    (hk : 3 ≤ k) : PathConnectedSpace L.X ∧
    ∃ c : Continuous C.incoming.map, Preserves ⟨C.incoming.map,c⟩ := by
  have := T.initial.compact
  have := T.intermediate.compact
  have := layerConnected T.upper (by omega) (fun h => by omega)
  have := layerConnected T.lower (by omega) (fun h => by omega)
  let e := (Equiv.ofBijective T.cylinder.j
    ⟨T.cylinder.product.1.1.injective,T.cylinder.product.2⟩).toHomeomorphOfIsInducing
      T.cylinder.product.1.1.isInducing
  have : ConnectedSpace L.X :=
    (show Function.Surjective (Prod.fst ∘ e.symm) from
      fun x => ⟨e (x,0),by simp⟩).connectedSpace (continuous_fst.comp e.symm.continuous)
  have : LocallyPathConnectedSpace L.X := (JointTopology.Surgery.SEndLift.manifoldGood L.smooth).1
  have pc : PathConnectedSpace L.X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨pc,(twoLayer T (by omega) (fun h => by omega)).2⟩

end CellStep

open IndexGeometry.TOP08.Geometry BandSpec JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Homotopy CellStep

/-- Apply the lifted test to the actual incoming face. The argument also
works for the outgoing face in a turned presentation. -/
theorem faceEquivalence {d k n : ℕ} {L M : HandleData.Closed.{0} d}
    {C : Cobordism L M} (T : TwoLayer C k)
    [PathConnectedSpace L.X] [PathConnectedSpace C.W.X]
    (model : LiftedTestSpec.cwPairType (range C.incoming.map))
    (c : Continuous C.incoming.map) (pi : Preserves ⟨C.incoming.map,c⟩)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → C.W.X}
    (hp : regularCover p) {R : Square (deckGroup p) n} (unit : IsUnit R)
    (mat : MatrixDualSpec.incidenceAt T p R) :
    ∃ e : ContinuousMap.HomotopyEquiv L.X C.W.X, ⇑e.toFun = C.incoming.map := by
  have := L.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  let A := range C.incoming.map
  have emb : Topology.IsEmbedding C.incoming.map :=
    (c.isClosedEmbedding (Subtype.val_injective.comp C.incoming.embedding.2.1)).isEmbedding
  let e : L.X ≃ₜ A := emb.toHomeomorph
  have : PathConnectedSpace A := e.pathConnectedSpace
  let x := Classical.arbitrary L.X
  let i : PointedMap A C.W.X (e x) (e x).val := ⟨LiftedTest.inc A,rfl⟩
  let a : PointedMap L.X A x (e x) := ⟨e.toHomotopyEquiv.toFun,rfl⟩
  have bij : Function.Bijective i.induced := by
    have h : Function.Bijective (i.comp a).induced := pi x
    rw [P202.Topology.induced_comp] at h
    have ba : Function.Bijective a.induced := ofEquiv e.toHomotopyEquiv x
    exact ⟨fun y z hyz => by
      obtain ⟨u,rfl⟩ := ba.2 y
      obtain ⟨v,rfl⟩ := ba.2 z
      exact congrArg a.induced (h.1 hyz),
      fun y => by obtain ⟨u,hu⟩ := h.2 y; exact ⟨a.induced u,hu⟩⟩
  have van := acyclicOfLayerMatrix T hp unit mat
  obtain ⟨g,l,r⟩ := (liftedTest A model (e x) bij p hp.1).mpr
    ((LiftedTest.allDegrees _).mp (fun n => van n))
  let t : ContinuousMap.HomotopyEquiv A C.W.X := ⟨LiftedTest.inc A,g,l,r⟩
  exact ⟨e.toHomotopyEquiv.trans t,rfl⟩

theorem carryFace {B W : Space} (j : BoundaryMarking B W)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (a : B ≃ₜ X) (f : W ≃ₜ Y)
    (e : ContinuousMap.HomotopyEquiv X Y) (h : f ∘ j.incl = e.toFun ∘ a) :
    IsBoundaryEquivalence j := by
  refine ⟨(a.toHomotopyEquiv.trans e).trans f.symm.toHomotopyEquiv,fun x => ?_⟩
  exact f.symm_apply_eq.mpr (congrFun h x).symm

/-- Turn the two presentations of the paired trace into a marked
h-cobordism, keeping the specified lifts of the forward matrix. -/
theorem positiveRank (B : IncomingManifold) (dim : 5 ≤ B.M.dim)
    (x : B.M) {n : ℕ} (hn : 0 < n) (R : Square (Pi1 B.M x) n) (unit : IsUnit R) :
    MatrixRealizeSpec.realizes B x R := by
  obtain ⟨D,L,N,C,T,U,a,b,f,sa,sb,sf,left,right,fill,mat⟩ :=
    MatrixPairedTrace.build B dim x n hn R unit
  obtain ⟨cw₀,cw₁⟩ := MatrixFaceCW.faces C dim T.collars
  have := B.connected
  have : LocallyPathConnectedSpace B.M :=
    (JointTopology.Surgery.SEndLift.manifoldGood B.M.presentation).1
  have : PathConnectedSpace B.M := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace L.X := a.pathConnectedSpace
  obtain ⟨pc,c₀,pi₀⟩ := twoLayer T (by decide) (fun _ => fill)
  have : PathConnectedSpace (DualData.turn C).W.X := pc
  obtain ⟨pn,c₁,pi₁⟩ := highIndices U (by omega)
  let y := f (D.incoming.incl x)
  let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
  let i : PointedMap B.M C.W.X x y :=
    ⟨⟨f ∘ D.incoming.incl,f.continuous.comp D.incoming.embedding.2.continuous⟩,rfl⟩
  have hi : Preserves i.map :=
    (pi₀.comp (ofEquiv a.toHomotopyEquiv)).congr (fun z => (congrFun left z).symm)
  obtain ⟨sc,hp,e,he⟩ := Handles.covers C.W y
  obtain ⟨forward,matched⟩ := mat (inferInstanceAs (ConnectedSpace (HCover.Spec.Total y))) hp e he
  obtain ⟨s,A',adj,backward⟩ := MatrixDualIncidence.compare dim T U hp _ matched
  have inv := transportUnit (e.toMonoidHom.comp i.induced) unit
  obtain ⟨l,hl⟩ := faceEquivalence T cw₀ c₀ pi₀ hp inv forward
  obtain ⟨r,hr⟩ := faceEquivalence U cw₁ c₁ pi₁ hp (reverseUnit inv s adj) backward
  have hD : IndexGeometry.TOP08.Geometry.IsHCobordism D :=
    ⟨carryFace D.incoming a f l (by rw [hl,left]),
      carryFace D.outgoing b f r (by erw [hr]; exact right)⟩
  exact ⟨⟨D,hD⟩,L,N,C,T,a,b,f,sa,sb,sf,left,right,sc,hp,i,e,rfl,hi x,he,forward⟩

section Empty
variable {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}

open JointTopology.ReorderData.Lower (emptyLayer)

/-- Insert both empty batches on a product, preserving the incoming collar. -/
def emptyLayers (prod : Cylinder C) (coll : Collared C) (hd : 2 ≤ d)
    (germ : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < coll.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) coll.left.width), t.val ≤ δ →
        s.val = r * t.val → prod.j (a,t) = coll.left.j (a,s)) : TwoLayer C 2 where
  collars := coll
  initialLevel := N
  middle := N
  initial := C
  cylinder := prod
  intermediate := C
  lower := emptyLayer C.outgoing (by omega)
  upper := emptyLayer C.outgoing (by omega)
  lowerBase := rfl
  upperBase := rfl
  incomingGerm := germ

theorem emptyIncidence (T : TwoLayer C 2)
    (lo : T.lower.marks = []) (hi : T.upper.marks = [])
    {E : Type} [TopologicalSpace E] [ConnectedSpace E] {p : E → C.W.X} (hp : regularCover p)
    (R : Square (deckGroup p) 0) : MatrixRealizeSpec.incidence T p R := by
  have : IsEmpty {m // m ∈ T.lower.marks} := ⟨fun i => by simpa [lo] using i.property⟩
  have : IsEmpty {m // m ∈ LayerData.blocks T.upper} :=
    ⟨fun i => by simpa [LayerData.blocks,hi] using i.property⟩
  obtain ⟨_,_,h,_⟩ := Handles.stages T hp
  exact ⟨Equiv.equivOfIsEmpty _ _,Equiv.equivOfIsEmpty _ _,h,
    Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,fun i => i.elim0⟩

/-- An ordinary marked product suffices in rank zero. No CW comparison,
reversed presentation or assumption of boundary equivalences is needed. -/
theorem zeroOfProduct (B : IncomingManifold) (dim : 2 ≤ B.M.dim)
    (x : B.M) (R : Square (Pi1 B.M x) 0) (D : MarkedCobordism B)
    {L : HandleData.Closed.{0} B.M.dim} {C : Cobordism L L}
    (a : B.M ≃ₜ L.X) (b : D.M₁ ≃ₜ L.X) (f : D.W ≃ₜ C.W.X)
    (sa : IsDiffeomorphism B.M.presentation L.smooth a)
    (sb : IsDiffeomorphism D.M₁.presentation L.smooth b)
    (sf : IsDiffeomorphism D.W.presentation C.W.smooth f)
    (left : f ∘ D.incoming.incl = C.incoming.map ∘ a)
    (right : f ∘ D.outgoing.incl = C.outgoing.map ∘ b)
    (prod : Cylinder C) (coll : Collared C)
    (top : ∀ z, prod.j (z,1) = C.outgoing.map z)
    (germ : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < coll.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) coll.left.width), t.val ≤ δ →
        s.val = r * t.val → prod.j (a,t) = coll.left.j (a,s)) :
    MatrixRealizeSpec.realizes B x R := by
  let e := (Equiv.ofBijective prod.j
    ⟨prod.product.1.1.injective,prod.product.2⟩).toHomeomorphOfIsInducing
      prod.product.1.1.isInducing
  let r : C(L.X × unitInterval,L.X) := ⟨Prod.fst,continuous_fst⟩
  let slice (t : unitInterval) : C(L.X,L.X × unitInterval) :=
    ⟨fun z => (z,t),continuous_id.prodMk continuous_const⟩
  have each (t : unitInterval) : ∃ q : ContinuousMap.HomotopyEquiv L.X C.W.X,
      ∀ z, q.toFun z = prod.j (z,t) := by
    let hom : ((slice t).comp r).Homotopy (ContinuousMap.id (L.X × unitInterval)) :=
      ⟨⟨fun z => (z.2.1,Set.Icc.convexComb t z.2.2 z.1),by unfold Set.Icc.convexComb; fun_prop⟩,
        fun z => Prod.ext rfl (Set.Icc.convexComb_zero t z.2),
        fun z => Prod.ext rfl (Set.Icc.convexComb_one t z.2)⟩
    let q : ContinuousMap.HomotopyEquiv L.X (L.X × unitInterval) := ⟨slice t,r,.refl _,⟨hom⟩⟩
    exact ⟨q.trans e.toHomotopyEquiv,fun _ => rfl⟩
  obtain ⟨l,hl⟩ := each 0
  obtain ⟨u,hu⟩ := each 1
  have he : f ∘ D.incoming.incl = l.toFun ∘ a :=
    left.trans (funext fun z => ((hl _).trans (prod.base (a z))).symm)
  have hD : IndexGeometry.TOP08.Geometry.IsHCobordism D :=
    ⟨carryFace D.incoming a f l he, carryFace D.outgoing b f u
      (right.trans (funext fun z => ((hu _).trans (top (b z))).symm))⟩
  have := B.connected
  have : ConnectedSpace L.X := a.surjective.connectedSpace a.continuous
  have : ConnectedSpace C.W.X := e.surjective.connectedSpace e.continuous
  let y := f (D.incoming.incl x)
  obtain ⟨sc,hp,deck,hd⟩ := Handles.covers C.W y
  let i : PointedMap B.M C.W.X x y :=
    ⟨⟨f ∘ D.incoming.incl,f.continuous.comp D.incoming.embedding.2.continuous⟩,rfl⟩
  have hi : Preserves i.map :=
    ((ofEquiv l).comp (ofEquiv a.toHomotopyEquiv)).congr (fun z => (congrFun he z).symm)
  let T := emptyLayers prod coll dim germ
  exact ⟨⟨D,hD⟩,L,L,C,T,a,b,f,sa,sb,sf,left,right,sc,hp,i,deck,rfl,hi x,hd,
    emptyIncidence T rfl rfl hp _⟩

end Empty
end IndexGeometry.TOP08.MatrixRealize
namespace IndexGeometry.TOP08.MatrixRealize.Product
open Geometry JointTopology HandleData SurgeryData Set BandSpec P202Specs.Topology
open JointTopology.ReorderData.Lower (identityDiffeo cylinderCollar)
open PairedLowerLinks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Mark the product on both ends by the original manifold. Extend the
prescribed orientation from the incoming slice and take the opposite
of the induced orientation on the outgoing slice. -/
theorem rankZero (B : IncomingManifold) (dim : 2 ≤ B.M.dim)
    (x : B.M) (R : Square (Pi1 B.M x) 0) : MatrixRealizeSpec.realizes B x R := by
  obtain ⟨C,p,top⟩ := LowerBatchPair.initial (Charts.base B)
  obtain ⟨l,width,base⟩ := cylinderCollar p
  obtain ⟨r,_,_⟩ := DCollar.disjoint C.outgoing C.incoming C.separate.symm
  let W := Models.space C.W (Nat.succ_pos _)
  let j := Models.mark (M := B.M) (cl := B.closed) C.incoming
  let k := Models.mark (M := B.M) (cl := B.closed) C.outgoing
  have extendsSign : Signs.Extends j := by
    intro u cu pu
    obtain ⟨v,⟨cv,pv⟩,ev⟩ := Signs.cylinder (W := W) p id continuous_id u ⟨cu,pu⟩
    exact ⟨v,cv,pv,ev⟩
  obtain ⟨w,o,hl,hr⟩ := Signs.orientations j k B.orientation extendsSign
  let lc := Collars.chart (B := B.M) (Y := C.W) (i := j) l
  let rc := Collars.chart (B := B.M) (Y := C.W) (i := k) r
  let D : MarkedCobordism B :=
    ⟨W,C.compact,w,B.M,B.closed,o,j,k,Models.separate (cl := B.closed) C,
      Models.cover (cl := B.closed) C,⟨_,mem_range_self lc⟩,⟨_,mem_range_self rc⟩,hl,hr⟩
  have hi := identityDiffeo (Charts.base B).toBody
  refine zeroOfProduct B dim x R D (C := C) (Homeomorph.refl _) (Homeomorph.refl _)
    (Homeomorph.refl _) hi hi (identityDiffeo C.W) rfl rfl p ⟨l,r⟩ top ?_
  refine ⟨1,1/2,one_pos,by norm_num,by norm_num,?_,?_⟩
  · change 1 * (1/2 : ℝ) < l.width
    rw [width]
    norm_num
  · intro a t s _ h
    exact (base a s t (h.trans (one_mul _))).symm

end IndexGeometry.TOP08.MatrixRealize.Product

namespace IndexGeometry.TOP08.MatrixRealize

/-- The realization direction of TOP08 3.A1 and 3.7, in every finite rank. -/
theorem result : MatrixRealizeSpec.statement := by
  intro B dim x n R unit
  cases n with
  | zero => exact Product.rankZero B (by omega) x R
  | succ n => exact positiveRank B dim x (Nat.succ_pos n) R unit

end IndexGeometry.TOP08.MatrixRealize
