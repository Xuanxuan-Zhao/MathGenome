import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipalRange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFibration

noncomputable section
universe u
open P202Specs.Topology Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BPrincipalRange
open Homotopy Homotopy.HCG Homotopy.C1_8.Spec BFibration
attribute [local instance] HPi.Spec.componentGroup
variable {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E]
  [Group G] [TopologicalSpace G] (P : PrincipalBundle G B E)

theorem projectionSurjective : Function.Surjective P.proj := by
  intro b
  obtain ⟨c,_,h⟩ := P.covers b
  exact ⟨c.section ⟨b,h⟩,c.section_proj _⟩

/-- Express the two principal boundary maps in the coordinates of the
Serre sequence, retaining inversion for a right action in degree one. -/
theorem boundaryRange (h : NumerablePrincipal P) (e : E) (D : Boundary P e)
    (k : ℕ) (hk : 1 ≤ k) (he : PathConnectedSpace E)
    (hv : ∀ n : ℕ, n < k → Subsingleton (HigherPi (n+1) E e)) :
    Function.Bijective D.low ∧
    (∀ n : ℕ, n < k → Function.Surjective (D.high n)) ∧
    ∀ n : ℕ, n+1 < k → Function.Injective (D.high n) := by
  let := P.group_topology
  obtain ⟨c,lc,rc⟩ := coords P e
  obtain ⟨bc,hc⟩ := coordBij P e c lc rc
  obtain ⟨L,hl,_,_,_,_,onto,_,ker,ker₀,onto₀,_⟩ :=
    C1_8.sequence (kp P) (serre P h) (ke e)
  have hs (n : ℕ) (hn : n < k) : Subsingleton (HigherPi (n+1) (K E) (ke e)) :=
    ⟨fun a b => (raisePi e n).symm.injective (@Subsingleton.elim _ (hv n hn) _ _)⟩
  have high (n : ℕ) (a : HigherPi (n+2) B (P.proj e)) :
      D.high n a = higherInduced n c
        (delta (kp P) (ke e) L n (raisePi (P.proj e) (n+1) a)) := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨g,hg⟩ := D.existsLift (n+1) a
    obtain ⟨f,hf,rfl⟩ := liftFormula P e c lc L hl a g hg
    rw [D.face n a _ hg]
    unfold delta
    erw [Function.comp_apply,hf]
    rfl
  let last := lastMap (kp P) (ke e) L
  have low (a : HigherPi 1 B (P.proj e)) :
      D.low a = (componentMap c.map (last (raisePi (P.proj e) 0 a)))⁻¹ := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨g,hg⟩ := D.existsLift 0 a
    obtain ⟨f,hf,rfl⟩ := liftFormula P e c lc L hl a g hg
    rw [D.endpoint a _ hg]
    unfold last lastMap
    erw [Function.comp_apply,hf]
    rfl
  have vanish (n : ℕ) (hn : n < k) (a : HigherPi (n+1) B (P.proj e))
      (ha : raisePi (P.proj e) n a ∈ Set.range (higherInduced n (proj (kp P) (ke e)))) :
      a = 1 := by
    obtain ⟨x,hx⟩ := ha
    apply (raisePi (P.proj e) n).injective
    erw [← hx,@Subsingleton.elim _ (hs n hn) x 1,map_one,map_one]
    rfl
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply (injective_iff_map_eq_one D.low).mpr
    intro a ha
    apply vanish 0 hk a
    apply (ker₀ _).mpr
    apply bc.1
    rw [low] at ha
    exact (inv_eq_one.mp ha).trans (congrArg ZerothHomotopy.mk c.point.symm)
  · have z : Subsingleton (PathComponents (K E)) :=
      ⟨fun _ _ => (HCGMaps.weak E).choose_spec.1.1 (Subsingleton.elim _ _)⟩
    have sur : Function.Surjective last := fun a => (onto₀ a).mpr (Subsingleton.elim _ _)
    intro b
    obtain ⟨a,ha⟩ := (bc.2.comp (sur.comp (raisePi (P.proj e) 0).surjective)) b⁻¹
    exact ⟨a,(low a).trans ((congrArg Inv.inv ha).trans (inv_inv b))⟩
  · intro n hn b
    have sur : Function.Surjective (delta (kp P) (ke e) L n) :=
      fun a => (onto n a).mpr (@Subsingleton.elim _ (hs n hn) _ _)
    obtain ⟨a,ha⟩ := ((hc n).2.comp (sur.comp (raisePi (P.proj e) (n+1)).surjective)) b
    exact ⟨a,(high n a).trans ha⟩
  · intro n hn
    apply (injective_iff_map_eq_one (D.high n)).mpr
    intro a ha
    apply vanish (n+1) hn a
    apply (ker n _).mpr
    apply (hc n).1
    rw [← high,ha,map_one]

private theorem transfer {A V W : Type u} (f : A → V) (d : A → W) (r : V → W)
    (comm : ∀ a, r (f a) = d a) (hr : Function.Injective r) :
    (Function.Injective d → Function.Injective f) ∧
    (Function.Surjective d → Function.Surjective f) := by
  constructor
  · intro hd a b h
    exact hd ((comm a).symm.trans ((congrArg r h).trans (comm b)))
  · intro hd b
    obtain ⟨a,h⟩ := hd (r b)
    exact ⟨a,hr ((comm a).trans h)⟩

private theorem changeTarget {Y : Type u} [TopologicalSpace Y] (f : C(B,Y)) (b : B)
    (y : Y) (h : f b = y) (k : ℕ) :
    let l : PointedMap B Y b y := ⟨f,h⟩
    let m : PointedMap B Y b (f b) := ⟨f,rfl⟩
    ((∀ n : ℕ, n < k → Function.Bijective (higherInduced n l)) ∧
      Function.Surjective (higherInduced k l)) →
    ((∀ n : ℕ, n < k → Function.Bijective (higherInduced n m)) ∧
      Function.Surjective (higherInduced k m)) := by
  subst y
  exact id

theorem comparison : comparisonType.{u} := by
  intro B E Y T G _ _ _ _ _ _ P Q hp hq f F k hk he hv ht
  let := P.group_topology
  constructor
  · have : PathConnectedSpace T := ht.1
    have := (projectionSurjective P).pathConnectedSpace P.continuous_proj
    have := (projectionSurjective Q).pathConnectedSpace Q.continuous_proj
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨ZerothHomotopy.mk b,Subsingleton.elim _ _⟩⟩
  intro b
  obtain ⟨e,rfl⟩ := projectionSurjective P b
  let t := F.toFun e
  let l : PointedMap B Y (P.proj e) (Q.proj t) := ⟨f,(F.over_base e).symm⟩
  apply changeTarget f (P.proj e) (Q.proj t) l.point k
  obtain ⟨D,_⟩ := BFibration.boundary P hp e
  obtain ⟨R,hR⟩ := BFibration.boundary Q hq t
  obtain ⟨_,rh,rl⟩ := hR ht
  obtain ⟨dl,ds,di⟩ := boundaryRange P hp e D k hk he (fun n hn => hv n hn e)
  obtain ⟨high,low⟩ := BFibration.natural P Q e t D R ⟨F.toFun,rfl⟩ l
    (MonoidHom.id G) continuous_id F.over_base F.equivariant
  have H (n : ℕ) (a) : R.high n (higherInduced (n+1) l a) = D.high n a := by
    refine (high n a).trans ?_
    change higherInduced n (PointedMap.id (1 : G)) _ = _
    rw [P202.Topology.higherInduced_id]
    rfl
  have L (a) : R.low (higherInduced 0 l a) = D.low a := by
    refine (low a).trans ?_
    obtain ⟨x,hx⟩ := ZerothHomotopy.mk_surjective (D.low a)
    rw [← hx]
    rfl
  have tr (n : ℕ) := transfer _ _ _ (H n) (rh n).1
  constructor
  · intro n hn
    cases n with
    | zero =>
      have tr₀ := transfer _ _ _ L rl.1
      exact ⟨tr₀.1 dl.1,tr₀.2 dl.2⟩
    | succ n =>
      exact ⟨(tr n).1 (di n hn),(tr n).2 (ds n (Nat.lt_of_succ_lt hn))⟩
  · cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ n => exact (tr n).2 (ds n (Nat.lt_succ_self n))

end JointTopology.Bundles.BPrincipalRange
