import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Counit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointTopology JointTopology.Homotopy
open P202Specs.RelativeSingularChains P202Specs.ChainLES P202Specs.Topology
namespace IndexGeometry.TOP05.Counit
open EMRepresentSpec OrdinarySpec SmashSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {X Y : BasedSpace.{u}}

def toPoint (X : BasedSpace.{u}) : X.space ⟶ (pt X).sub :=
  TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)

lemma pt_id (X : BasedSpace.{u}) : inclusion sing (pt X) ≫ sing.map (toPoint X) = 𝟙 _ := by
  rw [← Functor.map_comp, ← sing.map_id]
  apply congrArg sing.map
  ext x
  exact x.property.symm

def split (X : BasedSpace.{u}) : red X ⟶ sing.obj X.space :=
  cokernel.desc (inclusion sing (pt X)) (𝟙 _ - sing.map (toPoint X) ≫ inclusion sing (pt X))
    (by rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,pt_id,Category.id_comp,sub_self])

lemma split_eq (X : BasedSpace.{u}) : projection sing (pt X) ≫ split X =
    𝟙 _ - sing.map (toPoint X) ≫ inclusion sing (pt X) := cokernel.π_desc _ _ _

lemma split_id (X : BasedSpace.{u}) : split X ≫ projection sing (pt X) = 𝟙 _ := by
  apply (cancel_epi (projection sing (pt X))).mp
  rw [← Category.assoc,split_eq,Preadditive.sub_comp,Category.id_comp,Category.assoc,
    cokernel.condition,comp_zero,sub_zero,Category.comp_id]

lemma split_nat (f : BasedMap X Y) : push f ≫ split Y = split X ≫ sing.map (pointed f).map := by
  have h : sing.map (pointed f).map ≫ sing.map (toPoint Y) =
      sing.map (toPoint X) ≫ sing.map (pointed f).restrict := by
    rw [← Functor.map_comp,← Functor.map_comp]
    apply congrArg sing.map
    ext x
    exact f.point_eq.symm
  apply (cancel_epi (projection sing (pt X))).mp
  change projection sing (pt X) ≫ relativeMap sing (pointed f) ≫ _ = _
  rw [← Category.assoc, projection_map, Category.assoc,split_eq,← Category.assoc,
    split_eq,Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,Category.id_comp,
    ← Category.assoc,h,Category.assoc,Category.assoc,inclusion_square]

def co (A : Type u) [AddCommGroup A] (i : ℤ) :=
  contra.{u,u} A ⋙ homologyFunctor _ _ i

/-- The constant map to the basepoint gives a natural splitting on chains.
Both injectivity and surjectivity therefore descend to reduced cohomology. -/
lemma reduced (f : BasedMap X Y) (A : Type u) [AddCommGroup A] (i : ℕ)
    (hin : Mono ((co A i).map (sing.map (pointed f).map).op)) :
    Function.Injective (pullH f A i) ∧
    (Epi ((co A i).map (sing.map (pointed f).map).op) → Function.Bijective (pullH f A i)) := by
  let F := co A i
  have s (Z : BasedSpace.{u}) : F.map (projection sing (pt Z)).op ≫ F.map (split Z).op = 𝟙 _ := by
    rw [← Functor.map_comp,← op_comp,split_id,op_id,F.map_id]
  have a : F.map (push f).op ≫ F.map (projection sing (pt X)).op =
      F.map (projection sing (pt Y)).op ≫ F.map (sing.map (pointed f).map).op := by
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp]
    exact congrArg (fun t => F.map (Quiver.Hom.op t)) (projection_map sing (pointed f))
  have b : F.map (split Y).op ≫ F.map (push f).op =
      F.map (sing.map (pointed f).map).op ≫ F.map (split X).op := by
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,split_nat]
  have m : Mono (F.map (push f).op) := by
    constructor
    intro Z g k h
    have e := congrArg (fun t => t ≫ F.map (projection sing (pt X)).op) h
    dsimp only at e
    rw [Category.assoc,Category.assoc,a,← Category.assoc,← Category.assoc,cancel_mono] at e
    simpa only [Category.assoc,s,Category.comp_id] using
      congrArg (fun t => t ≫ F.map (split Y).op) e
  have inj := (ModuleCat.mono_iff_injective _).mp m
  refine ⟨inj,fun he => ⟨inj,(ModuleCat.epi_iff_surjective (F.map (push f).op)).mp ?_⟩⟩
  constructor
  intro Z g k h
  have e := congrArg (fun t => F.map (split Y).op ≫ t) h
  rw [← Category.assoc,← Category.assoc,b,Category.assoc,Category.assoc,cancel_epi] at e
  simpa only [← Category.assoc,s,Category.id_comp] using
    congrArg (fun t => F.map (projection sing (pt X)).op ≫ t) e

open HConnectedHomology
open private splitExact transport relativeVanishing from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
open P202Specs.CohomologyPairs (dualFunctor)

/-- Lift the identity modulo the previous contracting homotopy. Only exactness
through degree i is needed to contract in this degree. -/
lemma partialSplit (P : Pair.{u}) (i : ℕ)
    (h : ∀ j : ℕ, j ≤ i → Subsingleton (relativeHomology ℤ ℤ P j)) :
    let L := ordinary ℤ ℤ P
    ∃ (r : L.X i ⟶ L.X (i+1 : ℕ)) (s : L.X ((i : ℤ)-1) ⟶ L.X i),
      r ≫ L.d (i+1 : ℕ) i + L.d i ((i : ℤ)-1) ≫ s = 𝟙 _ := by
  let L := ordinary ℤ ℤ P
  have proj (j : ℤ) : Projective (L.X j) := by
    have : Module.Free ℤ (L.X j) := P202.CohomologyExcisionMV.relative_ordinary_free ℤ P j
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  have ex (j : ℕ) (hj : Subsingleton (relativeHomology ℤ ℤ P j)) :
      (L.sc' (j+1 : ℕ) j ((j : ℤ)-1)).Exact :=
    (exactAt_iff' _ _ _ _ (by simp) (by simp)).mp
      ((exactAt_iff_isZero_homology _ _).mpr (ModuleCat.isZero_iff_subsingleton.mpr hj))
  induction i with
  | zero =>
    have e := ex 0 (h 0 le_rfl)
    have z : IsZero (L.X ((↑(0 : ℕ) : ℤ)-1)) :=
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P _ (by decide)).1
    refine ⟨e.liftFromProjective (𝟙 _) (z.eq_of_tgt _ _),0,?_⟩
    rw [comp_zero,add_zero]
    exact e.liftFromProjective_comp _ _
  | succ i ih =>
    obtain ⟨r,s,eq⟩ := ih (fun j hj => h j (by omega))
    have e := ex (i+1) (h _ le_rfl)
    dsimp only
    rw [show (↑(i+1 : ℕ) : ℤ)-1 = i by omega] at e ⊢
    have z : (𝟙 _ - L.d (i+1 : ℕ) i ≫ r) ≫ L.d (i+1 : ℕ) i = 0 := by
      rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,eq_sub_iff_add_eq.mpr eq,
        Preadditive.comp_sub,Category.comp_id,← Category.assoc,d_comp_d,zero_comp,sub_zero,sub_self]
    exact ⟨e.liftFromProjective _ z,r,eq_add_of_sub_eq (e.liftFromProjective_comp _ z).symm |>.symm⟩

lemma vanish (P : Pair.{u}) (i : ℕ)
    (h : ∀ j : ℕ, j ≤ i → Subsingleton (relativeHomology ℤ ℤ P j))
    (A : Type u) [AddCommGroup A] :
    IsZero ((co A i).obj (.op (ordinary ℤ ℤ P))) := by
  obtain ⟨r,s,eq⟩ := partialSplit P i h
  apply (exactAt_iff_isZero_homology ((contra A).obj (.op (ordinary ℤ ℤ P))) (i : ℤ)).mp
  rw [exactAt_iff' _ ((i : ℤ)-1) i (i+1 : ℕ) (by change (ComplexShape.up ℤ).prev _ = _; simp) (by change (ComplexShape.up ℤ).next _ = _; simp)]
  apply splitExact ((dualFunctor ℤ A).map s.op) ((dualFunctor ℤ A).map r.op)
  apply Eq.trans (add_comm _ _)
  have e := congrArg Quiver.Hom.op eq
  rw [op_add,op_comp,op_comp,op_id] at e
  exact transport (dualFunctor ℤ A) e

/-- In the cohomology sequence, injectivity needs one fewer vanishing group
than surjectivity. -/
lemma incl_range (P : Pair.{u}) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n+1 → Subsingleton (relativeHomology ℤ ℤ P j))
    (A : Type u) [AddCommGroup A] (i : ℕ) (hi : i ≤ n+1) :
    Mono ((co A i).map (inclusion sing P).op) ∧
      (i ≤ n → Epi ((co A i).map (inclusion sing P).op)) := by
  have he := shortExact_of_degreewise_shortExact _ (Ordinary.pairs P A).2.1
  have ha := vanish P i (fun j hj => h j (by omega)) A
  refine ⟨(he.homology_exact₂ (i : ℤ)).mono_g (ha.eq_of_src _ _),fun hle => ?_⟩
  have hb := vanish P (i+1) (fun j hj => h j (by omega)) A
  exact (he.homology_exact₃ (i : ℤ) (i+1 : ℕ) (by simp)).epi_f (hb.eq_of_tgt _ _)

open HReplacements.Spec HPi.Spec P202Specs.RelativeFundamentalClass
open private proj embedding target slide from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep

lemma projectionIso {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CompactlyGeneratedSpace U] [CompactlyGeneratedSpace V] (f : C(U,V))
    (A : Type u) [AddCommGroup A] (i : ℕ) :
    IsIso ((co A i).map (sing.map (TopCat.ofHom (⟨_,proj f⟩ : C(cylinder f,V)))).op) := by
  let p := TopCat.ofHom (⟨_,proj f⟩ : C(cylinder f,V))
  let j := TopCat.ofHom (⟨_,target f⟩ : C(V,cylinder f))
  let F := co A i
  obtain ⟨D,h0,h1,-⟩ := slide f
  let H : TopCat.Homotopy (𝟙 (TopCat.of (cylinder f))) (p ≫ j) :=
    { toFun := fun z => D z.2 z.1
      continuous_toFun := D.uncurry.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := h1 }
  change IsIso (F.map (sing.map p).op)
  refine ⟨F.map (sing.map j).op,?_,?_⟩
  · rw [← F.map_comp,← op_comp,← sing.map_comp,show j ≫ p = 𝟙 _ from rfl,
      sing.map_id,op_id,F.map_id]
  · rw [← F.map_comp,← op_comp,← sing.map_comp]
    have eq : F.map (sing.map (𝟙 (TopCat.of (cylinder f)))).op = F.map (sing.map (p ≫ j)).op :=
      ((Ordinary.homotopy A).1 H i).2
    rw [← eq,sing.map_id,op_id,F.map_id]

/-- Factor through the mapping cylinder. Relative Hurewicz applies because the
source is simply connected and the target is truncated above n, giving
surjectivity in degree n+1 as well as the assumed isomorphisms. -/
lemma comparison (f : BasedMap X Y) [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]
    (n : ℕ) (cx : PathConnectedSpace X) (cy : PathConnectedSpace Y)
    (sx : ∀ x : X, Subsingleton (positivePi 0 X x))
    (ty : ∀ r : ℕ, n < r+1 → ∀ y : Y, Subsingleton (positivePi r Y y))
    (iso : ∀ r : ℕ, r+1 ≤ n → ∀ x : X,
      Function.Bijective (higherInduced r (⟨f.hom,rfl⟩ : PointedMap X Y x (f x))))
    (A : Type u) [AddCommGroup A] (i : ℕ) (hi : i ≤ n+1) :
    Function.Injective (pullH f A i) ∧ (i ≤ n → Function.Bijective (pullH f A i)) := by
  obtain ⟨⟨gen,_,_⟩,_⟩ := HCylinder.factor.{u,u} f.hom
  let p : C(cylinder f.hom,Y) := ⟨_,proj f.hom⟩
  let e := (embedding f.hom).toHomeomorph
  let P := boundaryPair (cylinder f.hom) (Set.range (cylinderIn f.hom))
  have van := relativeVanishing C2_8.hurewicz _ e p (projWeak f.hom) n X.point
    (fun _ _ => PathConnectedSpace.joined _ _) (fun _ _ => PathConnectedSpace.joined _ _) sx ty iso
  obtain ⟨hm,he⟩ := incl_range P n van A i hi
  let d := (TopCat.isoOfHomeo (X := X.space) (Y := P.sub) e).hom
  let F := co A i
  have hp := projectionIso f.hom A i
  have eq : F.map (sing.map (pointed f).map).op =
      F.map (sing.map (TopCat.ofHom p)).op ≫ F.map (inclusion sing P).op ≫ F.map (sing.map d).op := by
    change F.map (sing.map (d ≫ P.inclusion ≫ TopCat.ofHom p)).op = _
    rw [sing.map_comp,sing.map_comp,op_comp,op_comp,F.map_comp,F.map_comp,Category.assoc]
  have m : Mono (F.map (sing.map (pointed f).map).op) := by
    rw [eq]
    infer_instance
  refine ⟨(reduced f A i m).1,fun h => (reduced f A i m).2 ?_⟩
  have := he h
  rw [eq]
  infer_instance

open JointGeometry.RelativeExcision.Specs JointGeometry.RelativeExcision.SuspensionPairs

lemma suspCells (h : Nonempty (Spaces.basedCells X)) :
    Nonempty (Spaces.basedCells (suspension X)) := by
  obtain ⟨D,⟨p,_⟩,_⟩ := cwComparison X h.some
  let Z := BasedCW.mk X h.some.val.hausdorff D p
  let W := suspensionCW Z
  have : T2Space (suspension X) := W.hausdorff
  exact EMLetters.cells_of_vertex _ ⟨W.cells,W.pointCell⟩

lemma generated (h : Nonempty (Spaces.basedCells X)) : CompactlyGeneratedSpace X := by
  let := h.some.val
  exact C1_6.cwGenerated X

lemma move {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    {x : U} {y : V} (p : PointedMap U V x y) (n : ℕ)
    (hs : Function.Bijective (higherInduced n p)) {z : U} (d : Path x z) :
    Function.Bijective (higherInduced n (⟨p.map,rfl⟩ : PointedMap U V z (p.map z))) := by
  rcases p with ⟨k,rfl⟩
  obtain ⟨E,hE,_⟩ := (C1_3.existence.1 U _ _ d n).1
  obtain ⟨F,hF,_⟩ := (C1_3.existence.1 V _ _ (d.map k.continuous) n).1
  apply (Function.Bijective.of_comp_iff _ E.bijective).mp
  exact (congrArg Function.Bijective (funext ((C1_3.naturality U V k n).1 _ _ _ E F hE hF))).mpr (F.bijective.comp hs)

lemma movePi (f : BasedMap X Y) [PathConnectedSpace X] (r : ℕ)
    (h : Function.Bijective (Linearize.onPi f (r+1))) (x : X) :
    Function.Bijective (higherInduced r (⟨f.hom,rfl⟩ : PointedMap X Y x (f x))) := by
  let p : PointedMap X Y X.point Y.point := ⟨f.hom,f.point_eq⟩
  apply move p r _ (PathConnectedSpace.somePath _ x)
  have eq : higherInduced r p ∘ MulOpposite.op = MulOpposite.op ∘ Linearize.onPi f (r+1) := by
    funext a
    exact Quotient.inductionOn a fun _ => rfl
  apply (Function.Bijective.of_comp_iff _ MulOpposite.opEquiv.bijective).mp
  exact (congrArg Function.Bijective eq).mpr (MulOpposite.opEquiv.bijective.comp h)

variable {A : Type u} [AddCommGroup A]

lemma connectedK (A : Type u) [AddCommGroup A] (n : ℕ) (hn : 1 ≤ n) :
    ConnectedThrough (K A n) (n-1) := by
  have v := (Linearize.levels A (Linearize.spectrum A)).1 n
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr ?_,fun i _ hi => v i (by omega)⟩
  have : Subsingleton (HomotopyGroup.Pi 0 (K A n) (K A n).point) := v 0 (by omega)
  exact ⟨⟨ZerothHomotopy.mk (K A n).point⟩,
    (HomotopyGroup.pi0EquivZerothHomotopy (X := K A n) (x := (K A n).point)).symm.injective.subsingleton⟩

lemma truncated (A : Type u) [AddCommGroup A] (n r : ℕ) (hn : 1 ≤ n) (hr : r+1 ≠ n)
    (x : K A n) : Subsingleton (positivePi r (K A n) x) := by
  have := (connectedK A n hn).1
  obtain ⟨E,_⟩ := P202.Topology.higherBasepointTransport r (K A n) x (K A n).point
    (PathConnectedSpace.somePath _ _)
  refine ⟨fun a b => E.injective (MulOpposite.unop_injective ?_)⟩
  exact ((Linearize.levels A (Linearize.spectrum A)).1 n (r+1) hr).elim _ _

/-- The adjunction identity on sphere representatives says that suspension
followed by the counit induces the structure isomorphism. Freudenthal gives
surjectivity of the first factor even at the upper endpoint. -/
lemma sigmaPi (A : Type u) [AddCommGroup A] (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : r+2 ≤ 2*n) :
    Function.Bijective (Linearize.onPi (sigma A h n) (r+2)) := by
  obtain ⟨hv,e,_,_,hs⟩ := Linearize.levels A h
  let S := suspendPositive (K A n) r
  let F := Linearize.onPi (sigma A h n) (r+2)
  have comp : Function.Bijective (F ∘ S) := by
    by_cases he : r+1 = n
    · subst n
      have eq : F ∘ S = (e (r+2)).symm ∘ e (r+1) := by
        funext z
        obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
        exact (e _).eq_symm_apply.mpr (hs _ a)
      rw [eq]
      exact (e _).symm.bijective.comp (e _).bijective
    · exact ⟨fun a b _ => (hv n (r+1) he).elim a b,
        fun y => ⟨⟦GenLoop.const⟧,(hv (n+1) (r+2) (by omega)).elim _ y⟩⟩
  have sur : Function.Surjective S := by
    obtain ⟨D,⟨p,_⟩,_⟩ := cwComparison _ (EMLetters.cells A n).some
    let Z := BasedCW.mk (K A n) (EMLetters.cells A n).some.val.hausdorff D p
    obtain ⟨bij,onto⟩ := JointGeometry.RelativeExcision.suspensionRange Z (n-1) (connectedK A n hn)
    by_cases le : r+1 ≤ 2*(n-1)
    · exact (bij r le).2
    · exact onto r (by omega)
  exact (Function.Bijective.of_comp_iff F ⟨comp.injective.of_comp,sur⟩).mp comp

theorem range : CounitSpec.range.{u} := by
  intro A _ h n hn
  have cells := EMLetters.cells A n
  refine ⟨cells,(Linearize.stable A h).1 n,fun _ _ => rfl,?_⟩
  intro B _ i
  obtain ⟨D,⟨p,_⟩,_⟩ := cwComparison _ cells.some
  let Z := BasedCW.mk (K A n) cells.some.val.hausdorff D p
  have sc : SimplyConnectedSpace (suspension (K A n)) :=
    suspension_simplyConnected Z (connectedK A n hn).1
  have sx (x : suspension (K A n)) : Subsingleton (positivePi 0 (suspension (K A n)) x) := by
    have t := (KTheoryFoundations.TopologyModelSpec.piOneIso x).injective.subsingleton
    exact MulOpposite.unop_injective.subsingleton
  have := generated (suspCells cells)
  have := generated (EMLetters.cells A (n+1))
  have iso (r : ℕ) (hr : r+1 ≤ 2*n) (x : suspension (K A n)) :
      Function.Bijective (higherInduced r
        (⟨(sigma A h n).hom,rfl⟩ : PointedMap _ _ x (sigma A h n x))) := by
    cases r with
    | zero =>
      exact ⟨fun a b _ => (sx x).elim a b,fun y =>
        ⟨1,(truncated A (n+1) 0 (by omega) (by omega) _).elim _ y⟩⟩
    | succ r => exact movePi (X := suspension (K A n)) (Y := K A (n+1)) (sigma A h n) _ (sigmaPi A h n hn r hr) x
  have c := comparison (X := suspension (K A n)) (Y := K A (n+1)) (sigma A h n) (2*n) inferInstance (connectedK A (n+1) (by omega)).1
    sx (fun r hr => truncated A _ _ (by omega) (by omega)) iso B i
  exact ⟨fun hi => (c (by omega)).2 hi,fun hi => (c hi).1⟩

open EMNormalization (susp_exists suspended_unique)

theorem detection : CounitSpec.detection.{u} := by
  intro A _ ι hr hs T U ht hu h1
  let h := Linearize.spectrum A
  have pos (n : ℕ) (hn : 1 ≤ n) : T n (K A n) (ι A n) = U n (K A n) (ι A n) := by
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ n hn ih =>
      have hx := EMLetters.cells A n
      have hy := EMLetters.cells A (n+1)
      have hz := suspCells hx
      let f : BasedMap (suspension (K A n)) (K A (n+1)) := sigma A h n
      have sf : Suspended (ι A n) (pullH f A (n+1) (ι A (n+1))) := (hs A h n).1
      apply ((range A h n hn).2.2.2 A (n+2)).2 (by omega)
      refine (ht.1 (n+1) _ _ hz hy f (ι A (n+1))).trans
        (Eq.trans ?_ (hu.1 (n+1) _ _ hz hy f (ι A (n+1))).symm)
      have st := ht.2 n _ hx _ _ sf
      rw [ih] at st
      exact suspended_unique st (hu.2 n _ hx _ _ sf)
  have allPos (n : ℕ) (hn : 1 ≤ n) (X : BasedSpace.{u}) (hx : Nonempty (Spaces.basedCells X))
      (x : H X A n) : T n X x = U n X x := by
    obtain ⟨e,he,_⟩ := hr A n X hx
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨f,rfl⟩ := Quotient.mk_surjective a
    change T n X (e (CofiberSpec.cls f)) = U n X (e (CofiberSpec.cls f))
    rw [he]
    unfold ev
    rw [← ht.1 n _ _ hx (EMLetters.cells A n) f,← hu.1 n _ _ hx (EMLetters.cells A n) f,pos n hn]
  intro n X hx x
  cases n with
  | succ n => exact allPos _ (by omega) X hx x
  | zero =>
    obtain ⟨e,he⟩ := susp_exists hx A 0
    obtain ⟨d,hd⟩ := susp_exists hx A 1
    apply d.injective
    exact (suspended_unique (hd _) (ht.2 0 X hx _ _ (he x))).trans
      ((allPos 1 le_rfl _ (suspCells hx) (e x)).trans
        (suspended_unique (hu.2 0 X hx _ _ (he x)) (hd _)))

end IndexGeometry.TOP05.Counit
