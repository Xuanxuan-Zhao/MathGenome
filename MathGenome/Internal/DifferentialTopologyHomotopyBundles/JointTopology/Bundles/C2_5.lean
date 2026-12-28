import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology

/-! The sphere Gysin sequence with local coefficients.

Construct the connecting map directly on relative cochains. Identify the
absolute disk term by contraction and the relative term by the Thom
isomorphism with the orientation system tensored in twice. For a sphere
class in degree `k`, the output degree `q` satisfies `q + V.rank = k + 1`.
The sign on the inverse Thom map is therefore `(-1)^q`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace JointTopology.SphereGysin
open BOrientationSpec BundleOrientationSpec ThomSpec LocalSystems SphereGysinSpec
universe u v w

/-- In rank zero the sphere is empty and the Euler class is the unit. -/
theorem zero : SphereGysinSpec.zeroType.{u,v,w} := by
  intro X _ V g h R _ M
  have hempty : IsEmpty (Space V g) := by
    constructor
    intro z
    have hn : z.val.val ∈ (punctured V).subspace := (diskIn V g).mapsTo z.property
    rw [(ThomClass.zero V h).1] at hn
    exact hn
  refine ⟨hempty, (EulerLaws.zero V h R).2.1, ?_⟩
  intro k
  have hs : Subsingleton (Coh (S V g M) k) := by
    constructor
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        apply Subtype.ext
        funext s
        exact (hempty.false (vertex s 0)).elim
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · intro x
    exact ⟨fun _ => ⟨0,hs.elim _ _⟩,fun _ => rfl⟩
  · intro x
    change x = 0 ↔ _
    exact ⟨fun h => ⟨0,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩

open scoped Simplicial in
open CupCapSpec P202Specs.AlexanderWhitney in
/-- In the canonical rank-zero trivialization the zero restriction is induced
by the projection, and right cup product with any Euler representative
becomes the identity under the tensor unitor. -/
theorem zero_maps {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
    (g : V.Metric) (h : V.rank = 0) {R : Type u} [CommRing R] (M : System.{u,v} R X) :
    (∀ k, Induced (piS V g) (K := M) (𝟙 _) k (0 : Coh M k →ₗ[R] Coh (S V g M) k)) ∧
    ∀ b : Z (constLine R X) 0, cl b = EulerSpec.signedEuler V R h (Iso.refl _) →
      ∀ k (a : Z M k) (s : P202Specs.SingularChains.Simplex (TopCat.of X) k),
        TensorProduct.rid R (Fiber M s)
          (readFace (L := M) a.val.val (intervalInclusion 0 k k (by omega)) s ⊗ₜ[R]
            readFace (L := constLine R X) b.val.val (intervalInclusion k 0 k le_rfl) s) =
          a.val.val s := by
  obtain ⟨empty,⟨u,eu,hu⟩,_⟩ := zero V g h R M
  constructor
  · intro k a
    refine ⟨0,?_,rfl⟩
    funext s
    exact (empty.false (vertex s 0)).elim
  intro b eb k a s
  have hm := (Submodule.Quotient.eq _).mp (eb.trans eu.symm)
  have e : b = u := Subtype.ext (sub_eq_zero.mp (show b.val - u.val = 0 from hm))
  subst u
  have hi : intervalInclusion 0 k k (by omega) = 𝟙 _ := by
    ext i
    exact Nat.zero_add _
  have full : readFace (L := M) a.val.val (𝟙 _) s = a.val.val s := by
    let C := Top03Specs.LocalSingular.cosimplicialCochains
      (Compare.forgetSystem (X := TopCat.of X) M)
    change M.map (Groupoid.inv (Top03Specs.LocalSingular.simplexArrow (𝟙 _) s))
      (a.val.val (Top03Specs.LocalSingular.precompose (𝟙 _) s)) = a.val.val s
    rw [Groupoid.inv_eq_inv]
    exact congrArg (fun f : C.obj ⦋k⦌ ⟶ C.obj ⦋k⦌ => f a.val.val s) (C.map_id _)
  rw [hi,full]
  change TensorProduct.rid R (Fiber M s) (a.val.val s ⊗ₜ[R]
    b.val.val (Top03Specs.LocalSingular.precompose (intervalInclusion k 0 k le_rfl).op s)) = _
  rw [hu, TensorProduct.rid_tmul, one_smul]

/-- In rank zero the sphere class and its product can both be represented by
zero. The left product on the base takes the zero representative to zero. -/
theorem zero_projection {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
    (g : V.Metric) (h : V.rank = 0) {R : Type u} [CommRing R] (M : System.{u,v} R X)
    (d k : ℕ) (b : Z (constLine R X) d) (x : Z (S V g M) k) :
    ∃ (z : Z (S V g M) (d+k)) (a : Z M (k+1)) (y : Z M (d+(k+1))),
      z.val.val = left (L := S V g M)
        (fun s => b.val.val (Top03Specs.LocalSingular.postcompose (piS V g) s)) x.val.val ∧
      (0 : Coh (S V g M) k →ₗ[R] Coh M (k+1)) (cl x) = cl a ∧
      y.val.val = left (L := M) b.val.val a.val.val ∧
      (0 : Coh (S V g M) (d+k) →ₗ[R] Coh M (d+(k+1))) (cl z) = cl y := by
  refine ⟨0,0,0,?_,rfl,?_,rfl⟩
  · funext s
    exact ((zero V g h R M).1.false (vertex s 0)).elim
  · exact (SphereProjection.act_zero (L := M) (k := k+1) b.val.val rfl).symm

set_option maxHeartbeats 1600000 in
/-- Naturality in the canonical trivialization of the two rank-zero lines.
The same base pullback acts on both sides of the identity Euler map. -/
theorem zero_natural {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Type u} [CommRing R] (V : VBundle ℝ X) (g : V.Metric) (h : V.rank = 0)
    (M : System.{u,v} R X) (W : VBundle ℝ Y) (j : W.Metric) (i : W.rank = 0)
    (N : System.{u,v} R Y) (f : C(X,Y)) (η : pullback (TopCat.ofHom f) N ⟶ M)
    (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (hc : Continuous (fun p : V.Total => (⟨f p.1,a p.1 p.2⟩ : W.Total)))
    (hi : ∀ x v, j.inner (f x) (a x v) (a x v) = g.inner x v v) :
    let s := SphereNatural.sphereMap V g W j f a hc hi
    let σ := SphereNatural.sphereCoeff V g W j f a hc hi η
    ∃ (l : ∀ k, Coh N k →ₗ[R] Coh M k)
      (p : ∀ k, Coh (S W j N) k →ₗ[R] Coh (S V g M) k), ∀ k,
      Induced (TopCat.ofHom f) (K := N) η k (l k) ∧
      Induced s (K := S W j N) σ k (p k) ∧
      Induced (piS V g) (K := M) (𝟙 _) k (0 : Coh M k →ₗ[R] Coh (S V g M) k) ∧
      Induced (piS W j) (K := N) (𝟙 _) k (0 : Coh N k →ₗ[R] Coh (S W j N) k) ∧
      (l k).comp LinearMap.id = LinearMap.id.comp (l k) ∧
      (p k).comp (0 : Coh N k →ₗ[R] Coh (S W j N) k) =
        (0 : Coh M k →ₗ[R] Coh (S V g M) k).comp (l k) ∧
      (l (k+1)).comp (0 : Coh (S W j N) k →ₗ[R] Coh N (k+1)) =
        (0 : Coh (S V g M) k →ₗ[R] Coh M (k+1)).comp (p k) := by
  intro s σ
  obtain ⟨l,hl⟩ := SphereNatural.induced_exists (TopCat.ofHom f) (N := N) η
  obtain ⟨p,hp⟩ := SphereNatural.induced_exists s (N := S W j N) σ
  refine ⟨l,p,?_⟩
  intro k
  refine ⟨hl k,hp k,(zero_maps V g h M).1 k,(zero_maps W j i N).1 k,?_,?_,?_⟩
  · rw [LinearMap.comp_id, LinearMap.id_comp]
  · rw [LinearMap.comp_zero, LinearMap.zero_comp]
  · rw [LinearMap.comp_zero, LinearMap.zero_comp]

/-! ### Cohomology sequence of a pair -/

namespace Boundary
variable {R : Type u} [CommRing R] (P : Pair.{w}) (L : System.{u,v} R P.space)
abbrev K := pullback (SphereLift.subspaceMap P) L
abbrev restrict (k : ℕ) := pull (SphereLift.subspaceMap P) (K := L) (𝟙 (K P L)) k

lemma comm (k : ℕ) (a : Cochain L k) :
    coboundary (K P L) k (restrict P L k a) = restrict P L (k+1) (coboundary L k a) :=
  (((Compare.maps (K := L) (SphereLift.subspaceMap P) k).2 (𝟙 (K P L))).1).2 a

lemma square (k : ℕ) (a : Cochain L k) :
    coboundary L (k+1) (coboundary L k a) = 0 := (Compare.absolute L k).1.2.2.2 a

variable (surj : ∀ k, Function.Surjective (restrict P L k))
  (null : ∀ k a, restrict P L k a = 0 → a ∈ vanishing P L k)

def lift (k : ℕ) (x : Cochain (K P L) k) := (surj k x).choose

lemma lift_eq (k : ℕ) (x : Cochain (K P L) k) :
    restrict P L k (lift P L surj k x) = x := (surj k x).choose_spec

def differential (k : ℕ) (a : Cochain L k) (ha : restrict P L (k+1) (coboundary L k a) = 0) :
    cycles R P L (k+1) :=
  ⟨⟨_, null _ _ ha⟩, LinearMap.mem_ker.mpr (Subtype.ext (square P L k a))⟩

lemma independent (k : ℕ) (a b : Cochain L k) (ha hb)
    (h : restrict P L k a = restrict P L k b) :
    (Submodule.Quotient.mk (differential P L null k a ha) : localH R P L (k+1)) =
      Submodule.Quotient.mk (differential P L null k b hb) := by
  exact (SphereLift.adjust P L k a (differential P L null k a ha)
    (differential P L null k b hb) rfl).mpr ⟨b,fun s => congrFun h.symm s,rfl⟩

def connectingCycle (k : ℕ) (x : Z (K P L) k) : cycles R P L (k+1) :=
  differential P L null k (lift P L surj k x.val.val) (by
    rw [← comm, lift_eq]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp x.property))

def connectingLinear (k : ℕ) : Z (K P L) k →ₗ[R] localH R P L (k+1) where
  toFun x := Submodule.Quotient.mk (connectingCycle P L surj null k x)
  map_add' x y := by
    let a := lift P L surj k x.val.val
    let b := lift P L surj k y.val.val
    have hab : restrict P L k (a+b) = (x+y).val.val := by
      rw [map_add,show restrict P L k a = _ from lift_eq P L surj k x.val.val,
        show restrict P L k b = _ from lift_eq P L surj k y.val.val]
      rfl
    have hc : restrict P L (k+1) (coboundary L k (a+b)) = 0 := by
      rw [← comm,hab]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp (x+y).property)
    refine (independent P L null k _ (a+b) _ hc ((lift_eq P L surj k _).trans hab.symm)).trans ?_
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (map_add _ a b)))
  map_smul' r x := by
    let a := lift P L surj k x.val.val
    have hab : restrict P L k (r • a) = (r • x).val.val := by
      rw [map_smul,show restrict P L k a = _ from lift_eq P L surj k x.val.val]
      rfl
    have hc : restrict P L (k+1) (coboundary L k (r • a)) = 0 := by
      rw [← comm,hab]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp (r • x).property)
    refine (independent P L null k _ (r • a) _ hc ((lift_eq P L surj k _).trans hab.symm)).trans ?_
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (map_smul _ r a)))

lemma connecting_eval (k : ℕ) (x : Z (K P L) k) (z : Cochain L k)
    (hz : restrict P L k z = x.val.val) (a : cycles R P L (k+1))
    (ha : coboundary L k z = a.val.val) :
    connectingLinear P L surj null k x = Submodule.Quotient.mk a := by
  have hc : restrict P L (k+1) (coboundary L k z) = 0 := by
    rw [← comm,hz]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  refine (independent P L null k _ z _ hc ((lift_eq P L surj k _).trans hz.symm)).trans ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ha))

/-- Extend a cocycle from the subspace and take the relative class of
the coboundary. A coboundary on the subspace has a closed extension. -/
def delta (k : ℕ) : Coh (K P L) k →ₗ[R] localH R P L (k+1) :=
  Submodule.liftQ _ (connectingLinear P L surj null k) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change x.val ∈ boundaries R (EulerSpec.base P.subspace) (K P L) k at hx
    cases k with
    | zero =>
      change x.val = 0 at hx
      rw [show x = 0 from Subtype.ext hx, map_zero]
    | succ n =>
      obtain ⟨b,hb⟩ := hx
      obtain ⟨c,hc⟩ := surj n b.val
      apply connecting_eval P L surj null (n+1) x (coboundary L n c) _ 0
      · exact square P L n c
      · rw [← comm,hc]
        exact congrArg Subtype.val hb)

lemma adjusted (k : ℕ) (x : Z (K P L) k) (a : cycles R P L (k+1))
    (ha : delta P L surj null k (cl x) = Submodule.Quotient.mk a) :
    ∃ z : Cochain L k, restrict P L k z = x.val.val ∧ coboundary L k z = a.val.val := by
  obtain ⟨z,hz,hd⟩ := (SphereLift.adjust P L k (lift P L surj k x.val.val)
    (connectingCycle P L surj null k x) a rfl).mp ha
  exact ⟨z,funext fun s => (hz s).trans (congrFun (lift_eq P L surj k x.val.val) s),hd⟩

lemma restrict_null (k : ℕ) (a : Cochain L k) (ha : restrict P L k a = 0) :
    a ∈ vanishing P L k := by
  intro s hs
  obtain ⟨t,ht⟩ := (P202.RelativeSingularChains.simplex_image P k s).mpr hs
  subst s
  exact congrFun ha t

def absCo {k : ℕ} (a : Cochain L k) : RelativeCochain (absolutePair P) L k :=
  ⟨a,fun _ hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩

def absZ {k : ℕ} (a : Cochain L k) (ha : coboundary L k a = 0) : Z L k :=
  ⟨absCo P L a, LinearMap.mem_ker.mpr (Subtype.ext ha)⟩

def restrictionCycle (k : ℕ) (a : Z L k) : Z (K P L) k :=
  absZ (absolutePair (EulerSpec.base P.subspace)) (K P L) (restrict P L k a.val.val) (by
    have h : coboundary L k a.val.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
    rw [comm,h,map_zero])

variable (i : ∀ k, Coh L k →ₗ[R] Coh (K P L) k)
  (hi : ∀ k (a : Z L k), i k (cl a) = cl (restrictionCycle P L k a))

include surj null hi in
lemma atSphere (k : ℕ) : Function.Exact (i k) (delta P L surj null k) := by
  intro y
  constructor
  · induction y using Submodule.Quotient.induction_on with
    | _ x =>
      intro h
      obtain ⟨z,hz,hd⟩ := adjusted P L surj null k x 0 h
      refine ⟨cl (absZ P L z hd), ?_⟩
      rw [hi]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext hz))
  · rintro ⟨x,rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      rw [hi]
      exact connecting_eval P L surj null k _ a.val.val rfl 0
        (congrArg Subtype.val (LinearMap.mem_ker.mp a.property))

include surj null in
lemma atRelative (k : ℕ) : Function.Exact (delta P L surj null k) (forgetLocal R P L (k+1)) := by
  intro y
  constructor
  · induction y using Submodule.Quotient.induction_on with
    | _ a =>
      intro h
      have ha := (Submodule.Quotient.mk_eq_zero _).mp
        (show cl (dropCycles R P L (k+1) a) = 0 from h)
      obtain ⟨z,hz⟩ := (show (dropCycles R P L (k+1) a).val ∈
        boundaries R (absolutePair P) L (k+1) from ha)
      have hd : coboundary L k z.val = a.val.val := congrArg Subtype.val hz
      have hc : coboundary (K P L) k (restrict P L k z.val) = 0 := by
        rw [comm,hd]
        funext s
        exact a.val.property (Top03Specs.LocalSingular.postcompose (SphereLift.subspaceMap P) s)
          (fun t => (Top03Specs.LocalSingular.realize s t).property)
      let x := absZ (EulerSpec.base P.subspace) (K P L) _ hc
      exact ⟨cl x,connecting_eval P L surj null k x z.val rfl a hd⟩
  · rintro ⟨x,rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      change cl (dropCycles R P L (k+1) (connectingCycle P L surj null k a)) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨absCo P L (lift P L surj k a.val.val),rfl⟩

include surj null hi in
lemma atAbsolute (k : ℕ) : Function.Exact (forgetLocal R P L k) (i k) := by
  intro y
  constructor
  · induction y using Submodule.Quotient.induction_on with
    | _ a =>
      rw [hi]
      intro h
      have ha : coboundary L k a.val.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
      have hx := (Submodule.Quotient.mk_eq_zero _).mp h
      change (restrictionCycle P L k a).val ∈ boundaries R (EulerSpec.base P.subspace) (K P L) k at hx
      cases k with
      | zero =>
        have hz : restrict P L 0 a.val.val = 0 := congrArg Subtype.val
          (show (restrictionCycle P L 0 a).val = 0 from hx)
        let b : cycles R P L 0 := ⟨⟨_, null _ _ hz⟩,LinearMap.mem_ker.mpr (Subtype.ext ha)⟩
        exact ⟨Submodule.Quotient.mk b,rfl⟩
      | succ n =>
        obtain ⟨b,hb⟩ := hx
        obtain ⟨z,hz⟩ := surj n b.val
        have h0 : restrict P L (n+1) (a.val.val - coboundary L n z) = 0 := by
          rw [map_sub,← comm,hz,sub_eq_zero]
          exact (congrArg Subtype.val hb).symm
        have h1 : coboundary L (n+1) (a.val.val - coboundary L n z) = 0 := by
          rw [map_sub,ha,square P L,sub_zero]
        let c : cycles R P L (n+1) := ⟨⟨_,null _ _ h0⟩,LinearMap.mem_ker.mpr (Subtype.ext h1)⟩
        refine ⟨Submodule.Quotient.mk c, Eq.symm ?_⟩
        change cl a = cl (dropCycles R P L (n+1) c)
        apply (Submodule.Quotient.eq _).mpr
        exact ⟨absCo P L z,Subtype.ext (sub_sub_cancel a.val.val (coboundary L n z)).symm⟩
  · rintro ⟨x,rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      change i k (cl (dropCycles R P L k a)) = 0
      rw [hi]
      have hz : restrictionCycle P L k (dropCycles R P L k a) = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        funext s
        exact a.val.property (Top03Specs.LocalSingular.postcompose (SphereLift.subspaceMap P) s)
          (fun t => (Top03Specs.LocalSingular.realize s t).property)
      rw [hz]
      rfl
lemma restrict_surjective (k : ℕ) : Function.Surjective (restrict P L k) := by
  intro x
  obtain ⟨a,ha,_⟩ := LocalHomology.extendZero _
    (P202.RelativeSingularChains.simplex_injective P k) (fun s => Fiber L s) x
  exact ⟨a,funext ha⟩

def inclusion : EulerSpec.base P.subspace ⟶ absolutePair P :=
  ⟨SphereLift.subspaceMap P, fun _ h => h.elim⟩

def iH := ThomIso.onH (P := EulerSpec.base P.subspace) (Q := absolutePair P)
  (L := K P L) (inclusion P) (K := L) (𝟙 (K P L))
def dH := delta P L (restrict_surjective P L) (restrict_null P L)

lemma base_exact (k : ℕ) : Function.Exact (forgetLocal R P L k) (iH P L k) :=
  atAbsolute P L (restrict_surjective P L) (restrict_null P L) (iH P L) (fun _ _ => rfl) k
lemma sub_exact (k : ℕ) : Function.Exact (iH P L k) (dH P L k) :=
  atSphere P L (restrict_surjective P L) (restrict_null P L) (iH P L) (fun _ _ => rfl) k
lemma rel_exact (k : ℕ) : Function.Exact (dH P L k) (forgetLocal R P L (k+1)) :=
  atRelative P L (restrict_surjective P L) (restrict_null P L) k

end Boundary

/-! ### From the disk pair to cohomology of the base -/

section Disk
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)
  {R : Type u} [CommRing R] (M : System.{u,v} R X)

abbrev diskAbs := absolutePair (diskPair V g)

def piD : diskAbs V g ⟶ EulerSpec.base X :=
  ⟨(diskIn V g).map ≫ projection V,fun _ h => h.elim⟩

lemma zero_size (x : X) : g.inner x 0 0 = 0 := by
  have h := g.smul x 0 0 0
  simpa using h

def origin : EulerSpec.base X ⟶ diskAbs V g where
  map := TopCat.ofHom ⟨fun x => ⟨⟨x,0⟩, (zero_size V g x).le.trans zero_le_one⟩,
    (Bundle.Trivialization.continuous_zeroSection ℝ (F := V.F) (E := V.E)).subtype_mk _⟩
  mapsTo := fun _ h => h.elim

def radial (t : unitInterval) (z : disk V g) : disk V g :=
  ⟨⟨z.val.1,t.val • z.val.2⟩, by
    change g.inner _ _ _ ≤ 1
    rw [ThomIso.quad]
    have hn : 0 ≤ g.inner z.val.1 z.val.2 z.val.2 := by
      by_cases h : z.val.2 = 0
      · rw [h,zero_size]
      · exact ((ThomIso.pos_iff V g _ _).mp h).le
    exact (mul_le_of_le_one_left hn (pow_le_one₀ t.property.1 t.property.2)).trans z.property⟩

def contractDisk : ContinuousMap.Homotopy ((piD V g ≫ origin V g).map.hom)
    (𝟙 (diskAbs V g) : diskAbs V g ⟶ diskAbs V g).map.hom where
  toFun p := radial V g p.1 p.2
  continuous_toFun := ((ThomIso.action_cont V).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left p := Subtype.ext (congrArg (fun z => (⟨p.val.1,z⟩ : V.Total))
    (zero_smul ℝ p.val.2))
  map_one_left p := Subtype.ext (congrArg (fun z => (⟨p.val.1,z⟩ : V.Total))
    (one_smul ℝ p.val.2))

open LocalHomology Compare HomologicalComplex in
lemma disk_quasi : QuasiIso (contra pairs (piD V g) (K := M) (𝟙 _)) := by
  let s := origin V g
  let p := piD V g
  let L := pullback p.map M
  let e : pullback s.map L ≅ M :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      rintro x y ⟨q⟩
      simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl)
  let A := contra pairs p (K := M) (𝟙 L)
  let B := contra pairs s (K := L) e.hom
  have hab : QuasiIso (A ≫ B) := by
    obtain ⟨d,hd⟩ := ThomIso.contra_comp_iso (L := M) (K := L) (N := M) s p e (Iso.refl L)
    change QuasiIso (contra pairs p (K := M) (Iso.refl L).hom ≫ contra pairs s (K := L) e.hom)
    rw [hd]
    have hi : ∀ j : EulerSpec.base X ⟶ EulerSpec.base X, j = 𝟙 _ →
        ∀ c : pullback j.map M ≅ M, QuasiIso (contra pairs j (K := M) c.hom) := by
      rintro _ rfl c
      have := ThomIso.contra_id_iso (P := EulerSpec.base X) (L := M) c
      infer_instance
    exact hi _ (by apply PairMap.ext; rfl) d
  have hba : QuasiIso (B ≫ A) := by
    obtain ⟨d,hd⟩ := ThomIso.contra_comp_iso (L := L) (K := M) (N := L) p s (Iso.refl L) e
    change QuasiIso (contra pairs s (K := L) e.hom ≫ contra pairs p (K := M) (Iso.refl L).hom)
    rw [hd]
    exact ThomIso.quasi_end (P := diskAbs V g) (L := L) LocalHomology.homotopy (p ≫ s) (contractDisk V g)
      (fun _ x => x.property.elim) d
  change QuasiIso A
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hab n)
  have k := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hba n)
  rw [homologyMap_comp] at h k
  have := mono_of_mono (homologyMap A n) (homologyMap B n)
  have := epi_of_epi (homologyMap B n) (homologyMap A n)
  exact isIso_of_mono_of_epi _

lemma diskIso (k : ℕ) :
    ∃ E : Coh M k ≃ₗ[R] Coh (D V g M) k,
      Induced (piD V g).map (K := M) (𝟙 _) k E.toLinearMap :=
  ThomIso.restriction_of_quasi (piD V g) M (disk_quasi V g M) k

end Disk

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

section Transfer
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
  {R : Type u} [CommRing R] (M : System.{u,v} R X)

open ThomClass in
/-- The initial terms of the sequence use vanishing of relative cohomology
below the rank, including degree zero. -/
theorem below (n : ℕ) (hn : n < V.rank) :
    Subsingleton (localH R (punctured V) (pullback (projection V) M) n) := by
  classical
  let : LinearOrder (Chart V) := linearOrderOfSTO WellOrderingRel
  let P := punctured V
  let L := pullback (projection V) M
  let U := chartCover V
  have hv : Vanishes L U V.rank := chartVanishes V M (by omega)
  suffices h : ∀ x : localH R P L n, x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val ∈ boundaries R P L n
    have ha : relativeCoboundary P L n a.val = 0 := a.property
    have hc := res_d L U n a.val
    rw [ha,map_zero] at hc
    cases n with
    | zero =>
      have he := hv.1 0 (hc.symm.trans (map_zero _).symm)
      obtain ⟨p,_,_,_,hk,_,hzero,_⟩ := (LocalSmall.comparison P U L).2.2
      have hb := hzero a.val
      rw [ha,map_zero,hk 0 _ ((res_zero L U 0 _).mp he),sub_zero] at hb
      exact (show a.val = 0 from hb)
    | succ q =>
      obtain ⟨b,hb⟩ := (hv.2 0 q hn _).mp hc.symm
      exact detect L U q ⟨hv.1,fun p j hj => hv.2 p j (by omega)⟩ a b hb

theorem diskBelow (g : V.Metric) (n : ℕ) (hn : n < V.rank) :
    Subsingleton (localH R (diskPair V g) (D V g M) n) := by
  obtain ⟨e,_⟩ := ThomIso.restriction V g R M n
  have := below V M n hn
  exact e.symm.injective.subsingleton

variable (g : V.Metric) (O : Orientation V)
abbrev Rel (n : ℕ) := localH R (diskPair V g) (D V g M) n

/-- Write the disk term in base coordinates. -/
structure PairSequence where
  forget : ∀ k, Rel V M g k →ₗ[R] Coh M k
  restrict : ∀ k, Coh M k →ₗ[R] Coh (S V g M) k
  delta : ∀ k, Coh (S V g M) k →ₗ[R] Rel V M g (k+1)
  atBase : ∀ k, Function.Exact (forget k) (restrict k)
  atSphere : ∀ k, Function.Exact (restrict k) (delta k)
  atRel : ∀ k, Function.Exact (delta k) (forget (k+1))

abbrev ThomFamily := ∀ q n : ℕ, q + V.rank = n →
  Coh (T V O M) q ≃ₗ[R] Rel V M g n

def parity (q : ℕ) (E : Type*) [AddCommGroup E] [Module R E] : E ≃ₗ[R] E :=
  let f := (-1 : ℤ)^q • (LinearMap.id : E →ₗ[R] E)
  have inv : Function.Involutive f := by
    intro x
    change (-1 : ℤ)^q • ((-1 : ℤ)^q • x) = x
    rw [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  LinearEquiv.ofInvolutive f inv

variable (B : PairSequence V M g) (Φ : ThomFamily V M g O)
def transfer : Maps V g O M where
  mul q := (B.forget _).comp (Φ q _ rfl).toLinearMap
  res := B.restrict
  push k q h := ((Φ q (k+1) h).symm.trans (parity (R := R) q _)).toLinearMap.comp (B.delta k)

lemma forget_zero_iff (q n : ℕ) (h : q + V.rank = n) (y : Coh (T V O M) q) :
    (transfer V M g O B Φ).mul q y = 0 ↔ B.forget n (Φ q n h y) = 0 := by
  subst n
  rfl

theorem transfer_exact (low : ∀ n, n < V.rank → Subsingleton (Rel V M g n)) :
    Exact V g O M (transfer V M g O B Φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q x
    change B.restrict _ x = 0 ↔ ∃ y, B.forget _ (Φ q _ rfl y) = x
    rw [B.atBase]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(Φ q _ rfl).symm z, by rw [LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,rfl⟩
  · intro k hk
    change Function.Injective (B.restrict k)
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := (B.atBase k x).mp hx
    rw [(low k hk).elim a 0, map_zero]
  · intro k hk x
    exact (B.atSphere k x).mp ((low _ hk).elim _ _)
  · intro k q h
    let e := (Φ q (k+1) h).symm.trans (parity (R := R) q _)
    constructor
    · intro x
      change e (B.delta k x) = 0 ↔ x ∈ Set.range (B.restrict k)
      rw [map_eq_zero_iff _ e.injective, B.atSphere]
    · intro y
      rw [forget_zero_iff V M g O B Φ q (k+1) h y]
      have hz : B.forget (k+1) (e.symm y) = 0 ↔
          B.forget (k+1) (Φ q (k+1) h y) = 0 := by
        change B.forget (k+1) (Φ q (k+1) h ((-1 : ℤ)^q • y)) = 0 ↔ _
        rw [map_zsmul,map_zsmul]
        exact map_eq_zero_iff (parity (R := R) q (Coh M (k+1))) (LinearEquiv.injective _)
      rw [← hz, B.atRel]
      exact exists_congr fun x => e.eq_symm_apply

open Boundary in
def diskSequence : PairSequence V M g where
  forget n := (diskIso V g M n).choose.symm.toLinearMap.comp
    (forgetLocal R (diskPair V g) (D V g M) n)
  restrict n := (iH (diskPair V g) (D V g M) n).comp (diskIso V g M n).choose.toLinearMap
  delta := dH (diskPair V g) (D V g M)
  atBase := by
    intro n x
    let E := (diskIso V g M n).choose
    change iH (diskPair V g) (D V g M) n (E x) = 0 ↔
      ∃ y, E.symm (forgetLocal R (diskPair V g) (D V g M) n y) = x
    rw [base_exact]
    exact exists_congr fun _ => E.symm_apply_eq.symm
  atSphere := by
    intro n x
    refine Iff.trans (sub_exact (diskPair V g) (D V g M) n x) ?_
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨(diskIso V g M n).choose.symm y, ?_⟩
      exact congrArg (iH (diskPair V g) (D V g M) n) ((diskIso V g M n).choose.apply_symm_apply y)
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩
  atRel := by
    intro n y
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact rel_exact (diskPair V g) (D V g M) n y

theorem res_induced (n : ℕ) :
    Induced (piS V g) (K := M) (𝟙 _) n ((diskSequence V M g).restrict n) := by
  intro a
  obtain ⟨b,hb,he⟩ := (diskIso V g M n).choose_spec a
  refine ⟨Boundary.restrictionCycle (diskPair V g) (D V g M) n b,?_,?_⟩
  · change Boundary.restrict (diskPair V g) (D V g M) n b.val.val = _
    rw [hb]
    rfl
  · change Boundary.iH (diskPair V g) (D V g M) n
      ((diskIso V g M n).choose.toLinearMap (cl a)) = _
    exact congrArg (Boundary.iH (diskPair V g) (D V g M) n) he

theorem signed_exact (F : ThomFamily V M g O) :
    Exact V g O M (transfer V M g O (diskSequence V M g) F) :=
  transfer_exact V M g O _ _ (diskBelow V M g)
end Transfer

/-! ### Double orientation twist and signed inverse Thom map -/

open SphereLift (Contract Twice onDisk)
section ContractSection
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X)

/-- The orientation square contracts by sending the square of either
integral generator to one. This commutes with all transports. -/
theorem contract_exists :
    ∃ c : Contract V O M, Canonical V O M (fun x => c.app ⟨x⟩) := by
  obtain ⟨_,e,he⟩ := BundleOrientation.scalar V O R
  let L := line V O R
  let b (x : FundamentalGroupoid X) : (L.obj x ⊗[R] L.obj x) ≃ₗ[R] R :=
    (e.app x).toLinearEquiv
  let c (x : FundamentalGroupoid X) : (Twice V O M).obj x ≃ₗ[R] M.obj x :=
    (TensorProduct.assoc R (M.obj x) (L.obj x) (L.obj x)).trans
      ((TensorProduct.congr (LinearEquiv.refl R (M.obj x)) (b x)).trans
        (TensorProduct.rid R (M.obj x)))
  have nat : ∀ {x y} (p : x ⟶ y) z, M.map p (c x z) = c y ((Twice V O M).map p z) := by
    intro x y p z
    change (M.obj x ⊗[R] L.obj x) ⊗[R] L.obj x at z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul a d =>
      induction a using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
      | tmul m l =>
        have h : b y (L.map p l ⊗ₜ[R] L.map p d) = b x (l ⊗ₜ[R] d) :=
          ConcreteCategory.congr_hom (e.hom.naturality p) (l ⊗ₜ[R] d)
        change M.map p (b x (l ⊗ₜ[R] d) • m) =
          b y (L.map p l ⊗ₜ[R] L.map p d) • M.map p m
        rw [h,map_smul]
  refine ⟨⟨c,nat⟩, ?_⟩
  intro x a ha m
  have hb : b ⟨x⟩ (image V O R x a ⊗ₜ[R] image V O R x a) = 1 := he x a ha
  change (b ⟨x⟩ (image V O R x a ⊗ₜ[R] image V O R x a)) • m = m
  rw [hb, one_smul]

variable (g : V.Metric)

open ThomClassSpec
def RepresentsThom (c : Contract V O M)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (q : ℕ) (E : Coh (T V O M) q ≃ₗ[R] localH R (diskPair V g) (D V g M) (q+V.rank)) : Prop :=
  ∀ a : Z (T V O M) q, ∃ d : cycles R (diskPair V g) (D V g M) (q+V.rank),
    E (cl a) = Submodule.Quotient.mk d ∧
    ∀ s, d.val.val s = c.app ⟨V.proj (vertex (Top03Specs.LocalSingular.postcompose
      (diskIn V g).map s) 0)⟩ (ThomIsoSpec.right V O R (T V O M) q a.val.val b.val.val
        (Top03Specs.LocalSingular.postcompose (diskIn V g).map s))

theorem diskThom (h : 0 < V.rank) (c : Contract V O M) :
    ∃ (a : cycles ℤ (punctured V) (coeff V O) V.rank)
      (b : cycles R (punctured V) (twist V R O.system) V.rank),
      normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a) ∧
      ThomIsoSpec.reduces V O R a b ∧
      ∀ q, ∃ E, RepresentsThom V O M g c b q E := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (ThomClass.thomClass V O h)
  have hn : normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a) := by
    rw [ha]
    exact (ThomClass.canonical_unique V O h).exists.choose_spec
  obtain ⟨b,hb,hp⟩ := ThomIso.product V O h (ThomClass.canonicalLift V)
    (fun x => (BundleOrientation.bridge V x).1.choose_spec) a hn R
  refine ⟨a,b,hn,hb,?_⟩
  intro q
  obtain ⟨E,hE⟩ := hp (T V O M) q
  obtain ⟨F,hF⟩ := ThomIso.restriction V g R (Twice V O M) (q+V.rank)
  let C := onDisk V O M g c
  refine ⟨E.trans (F.trans (C.onH (P := diskPair V g) _)), ?_⟩
  intro x
  obtain ⟨y,hy,hey⟩ := hE x
  obtain ⟨z,hz,hfz⟩ := hF y
  refine ⟨C.onZ (P := diskPair V g) _ z,?_,?_⟩
  · rw [LinearEquiv.trans_apply,hey,LinearEquiv.trans_apply,hfz]
    rfl
  · intro s
    change c.app _ (z.val.val s) = _
    rw [hz,hy]
    rfl
end ContractSection

section Signed
open ThomClassSpec
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X) (g : V.Metric)
  (c : Contract V O M)
  (b : cycles R (punctured V) (twist V R O.system) V.rank)

def family (E : ∀ q, Coh (T V O M) q ≃ₗ[R] Rel V M g (q+V.rank)) :
    ThomFamily V M g O := by
  intro q n h
  subst n
  exact E q

theorem signed_connecting (F : ThomFamily V M g O)
    (hf : ∀ q, RepresentsThom V O M g c b q (F q _ rfl)) :
    Connecting V g O M (transfer V M g O (diskSequence V M g) F) (fun x => c.app ⟨x⟩) b := by
  intro k q h x
  let d := Boundary.dH (diskPair V g) (D V g M) k (cl x)
  let y := (F q (k+1) h).symm d
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ ((-1 : ℤ)^q • y)
  have hv : d = (-1 : ℤ)^q • F q (k+1) h (cl a) := by
    unfold cl
    rw [ha,map_zsmul,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
    exact ((F q (k+1) h).apply_symm_apply d).symm
  have aux : ∀ (n : ℕ) (hn : q + V.rank = n), ∃ u : cycles R (diskPair V g) (D V g M) n,
      F q n hn (cl a) = Submodule.Quotient.mk u ∧
      ∀ s, (cast (congrArg (Cochain (D V g M)) hn.symm) u.val.val) s =
        c.app ⟨V.proj (vertex (Top03Specs.LocalSingular.postcompose (diskIn V g).map s) 0)⟩
          (ThomIsoSpec.right V O R (T V O M) q a.val.val b.val.val
            (Top03Specs.LocalSingular.postcompose (diskIn V g).map s)) := by
    intro n hn
    subst n
    exact hf q a
  obtain ⟨u,hu,hu'⟩ := aux _ h
  rw [hu,← Submodule.Quotient.mk_smul] at hv
  obtain ⟨z,hz,hd⟩ := Boundary.adjusted (diskPair V g) (D V g M)
    (Boundary.restrict_surjective _ _) (Boundary.restrict_null _ _) k x _ hv
  refine ⟨a,z,ha.symm,fun s => congrFun hz s,?_⟩
  rw [hd]
  have cast_smul : ∀ n (he : q + V.rank = n) (w : Cochain (D V g M) n),
      cast (congrArg (Cochain (D V g M)) he.symm) ((-1 : ℤ)^q • w) =
        (-1 : ℤ)^q • cast (congrArg (Cochain (D V g M)) he.symm) w := by
    rintro _ rfl w
    rfl
  exact (cast_smul _ h u.val.val).trans (congrArg ((-1 : ℤ)^q • ·) (funext hu'))
end Signed

/-! ### Identification of the Euler map -/

section Euler
open ThomClassSpec EulerSpec
open Top03Specs.LocalSingular (postcompose)
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X) (g : V.Metric)

lemma section_euler (h : 0 < V.rank)
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (ha : normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a))
    (hb : ThomIsoSpec.reduces V O R a b) :
    ∃ z : Z (line V O R) V.rank, cl z = euler V O R h ∧
      z.val.val = fun s => b.val.val (postcompose (sectionMap V).map s) := by
  obtain ⟨y,hy,ey⟩ := EulerLaws.restrictRep Euler.restriction V O h a ha
  obtain ⟨z,hz,ez⟩ := (Euler.images V O R h).1 y hy
  refine ⟨z,hz,?_⟩
  funext s
  obtain ⟨w,hw,hw'⟩ := hb (postcompose (sectionMap V).map s)
  rw [ez,ey,hw,hw']
  have he : image V O ℤ (vertex s 0) w =
      collapse.inv.app (O.system.obj ⟨vertex s 0⟩) (O.fiber _ w) :=
    EulerLaws.scalarInv _ _
  change scalarMap R _ (collapse.hom.app _ (image V O ℤ (vertex s 0) w)) = _
  rw [he]
  exact congrArg (scalarMap R (O.system.obj ⟨vertex s 0⟩))
    (Iso.inv_hom_id_apply (collapse.app (O.system.obj ⟨vertex s 0⟩)) (O.fiber _ w))

def sectionId : pullback (origin V g).map (D V g M) ⟶ M where
  app _ := 𝟙 _
  naturality := by
    rintro x y ⟨p⟩
    simp only [Category.comp_id,Category.id_comp]
    rfl

lemma disk_inverse (n : ℕ) (x : Coh (D V g M) n) :
    (diskIso V g M n).choose.symm x =
      ThomIso.onH (P := base X) (Q := diskAbs V g) (L := M) (K := D V g M)
        (origin V g) (sectionId V M g) n x := by
  obtain ⟨y,rfl⟩ := (diskIso V g M n).choose.surjective x
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b,hb,he⟩ := (diskIso V g M n).choose_spec a
  change (diskIso V g M n).choose (cl a) = cl b at he
  erw [he]
  exact congrArg Submodule.Quotient.mk (show a = ThomIso.onCycles
    (P := base X) (Q := diskAbs V g) (L := M) (K := D V g M) (origin V g)
      (sectionId V M g) n b from Subtype.ext (Subtype.ext (funext fun s =>
        (congrFun hb (postcompose (origin V g).map s)).symm)))
end Euler

section EulerProduct
open ThomClassSpec EulerSpec
open Top03Specs.LocalSingular (postcompose)
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X) (g : V.Metric)
  (c : Contract V O M)

def productCycle (q : ℕ) (a : Z (T V O M) q) (b : Z (line V O R) V.rank) :
    Z M (q+V.rank) :=
  c.onZ (P := base X) _ (ThomIso.mulCycles (P := base X) (T V O M) b q a)

lemma product_congr (q : ℕ) (a : Z (T V O M) q)
    (b b' : Z (line V O R) V.rank) (h : cl b = cl b') :
    cl (productCycle V O M c q a b) = cl (productCycle V O M c q a b') :=
  congrArg (c.onH (P := base X) (q+V.rank)) (DFunLike.congr_fun
    (ThomIso.mulH_congr (P := base X) (A := T V O M) b b' h q) (cl a))

lemma restrict_product (q : ℕ) (a : Z (T V O M) q)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (e : Z (line V O R) V.rank)
    (he : e.val.val = fun s => b.val.val (postcompose (sectionMap V).map s))
    (z : cycles R (diskPair V g) (D V g M) (q+V.rank))
    (hz : ∀ s, z.val.val s = c.app ⟨V.proj (vertex (postcompose (diskIn V g).map s) 0)⟩
      (ThomIsoSpec.right V O R (T V O M) q a.val.val b.val.val (postcompose (diskIn V g).map s))) :
    (diskIso V g M _).choose.symm (forgetLocal R (diskPair V g) (D V g M) _
      (Submodule.Quotient.mk z)) = cl (productCycle V O M c q a e) := by
  rw [disk_inverse]
  apply congrArg Submodule.Quotient.mk (show ThomIso.onCycles
    (P := base X) (Q := diskAbs V g) (L := M) (K := D V g M) (origin V g)
    (sectionId V M g) (q+V.rank) (dropCycles R (diskPair V g) (D V g M) _ z) =
    productCycle V O M c q a e from ?_)
  apply Subtype.ext
  apply Subtype.ext
  funext s
  change z.val.val (postcompose (origin V g).map s) =
    contracted V O M (fun x => c.app ⟨x⟩) a.val.val e.val.val s
  rw [hz,he]
  rfl
end EulerProduct

section EulerMaps
open ThomClassSpec
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X) (g : V.Metric)
  (c : Contract V O M)

lemma signed_euler (h : 0 < V.rank)
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (ha : normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a))
    (hb : ThomIsoSpec.reduces V O R a b) (F : ThomFamily V M g O)
    (hf : ∀ q, RepresentsThom V O M g c b q (F q _ rfl)) :
    EulerMap V g O M (transfer V M g O (diskSequence V M g) F) h (fun x => c.app ⟨x⟩) := by
  obtain ⟨e,he,ee⟩ := section_euler V O h a b ha hb
  intro q x u hu
  refine ⟨productCycle V O M c q x u, rfl, ?_⟩
  obtain ⟨z,hz,ez⟩ := hf q x
  change (diskIso V g M _).choose.symm
    (forgetLocal R (diskPair V g) (D V g M) _ (F q _ rfl (cl x))) = _
  rw [hz]
  exact (restrict_product V O M g c q x b e ee z ez).trans
    (product_congr V O M c q x e u (he.trans hu.symm))
end EulerMaps

/-- The disk sequence supplies the input to the lift characterization, including
a parallel contraction, a normalized Thom representative and its reduction. -/
theorem exact_sequence {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
    (O : Orientation V) {R : Type u} [CommRing R] (M : System.{u,v} R X)
    (g : V.Metric) (h : 0 < V.rank) :
    ∃ A : Maps V g O M, SphereLiftSpec.Data V g O M A := by
  obtain ⟨c,hc⟩ := contract_exists V O M
  obtain ⟨a,b,ha,hb,he⟩ := diskThom V O M g h c
  choose E hE using he
  let F := family V O M g E
  exact ⟨transfer V M g O (diskSequence V M g) F, h, signed_exact V M g O F,
    res_induced V M g, (fun x => c.app ⟨x⟩), ThomClass.canonicalLift V, a, b,
    hc, c.comm, signed_euler V O M g c h a b ha hb F hE,
    (fun x => (BundleOrientation.bridge V x).1.choose_spec), ha, hb,
    signed_connecting V O M g c b F hE⟩

/-- Choose the maps simultaneously. The signed lift characterization applies
to every normalized Thom representative, so the choices need no compatibility
assumption along pullbacks. -/
theorem sequence : SphereGysinSpec.sequenceType.{u,v,w} := by
  intro R _
  let G {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)
      (O : Orientation V) (M : System.{u,v} R X) (h : 0 < V.rank) :=
    (exact_sequence V O M g h).choose
  refine ⟨@G, ?_, ?_⟩
  · intro X _ V g O M h
    have d : SphereLiftSpec.Data V g O M (G V g O M h) :=
      (exact_sequence V O M g h).choose_spec
    have graph := SphereLift.graph V g O M (G V g O M h) d
    have proj := SphereProjection.projection V g O M (G V g O M h) d graph
    obtain ⟨_,ex,res,c,e,a,b,hc,_,mul,he,ha,hb,conn⟩ := d
    exact ⟨ex,proj,res,c,e,a,b,hc,mul,he,ha,hb,conn⟩
  · intro X Y _ _ V g O M h W j B N i
    have d := (exact_sequence V O M g h).choose_spec
    have d' := (exact_sequence W B N j i).choose_spec
    exact SphereNatural.natural V g O M (G V g O M h) W j B N (G W j B N i)
      d (SphereLift.graph V g O M _ d) d' (SphereLift.graph W j B N _ d')

end JointTopology.SphereGysin
