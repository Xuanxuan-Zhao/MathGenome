import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Batteries.Tactic.OpenPrivate

universe u
open P202.Cellular P202Specs.Topology P202.Topology Function
namespace JointTopology.Homotopy.C3_14
open C3_13.Spec
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

private lemma induced_square (n : ℕ) (f : PointedMap X Y x y)
    (g : PointedMap Y Z y z) (h : PointedMap X Z x z)
    (comm : g.map.comp f.map = h.map) :
    higherInduced n g ∘ higherInduced n f = higherInduced n h := by
  have eq : g.comp f = h := by
    rcases h with ⟨k,hk⟩
    change g.map.comp f.map = k at comm
    subst k
    rfl
  rw [← eq, higherInduced_comp, MonoidHom.coe_comp]

private lemma weak_at_base (c : PointedMap X Y x y)
    (h : ∀ n, Bijective (higherInduced n c))
    [PathConnectedSpace X] [PathConnectedSpace Y] :
    IsWeakHomotopyEquivalence c.map := by
  rcases c with ⟨f,rfl⟩
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨ZerothHomotopy.mk x,Subsingleton.elim _ _⟩⟩,?_⟩
  intro n a
  exact moveBij f n (PathConnectedSpace.somePath x a) (h n)

/-- Once the bonding maps are injective, a thread is determined by its
coordinate at the start of that tail. -/
private lemma eval_injective (T : Tower.{u}) (n r : ℕ)
    (hi : ∀ j ≥ r, Injective (higherInduced n (T.p j))) :
    Injective (fun a : T.groups n => a.val r) := by
  intro a b he
  change a.val r = b.val r at he
  apply Subtype.ext
  funext j
  rcases le_total r j with h | h
  · induction h with
    | refl => exact he
    | step h ih =>
      apply hi _ h
      rw [a.property, b.property, ih]
  · induction h using Nat.decreasingInduction with
    | self => exact he
    | of_succ j _ ih =>
      rw [← a.property j, ← b.property j, ih]

theorem strict : Spec.strict.{u} := by
  intro X _ _ x T f paths components low comm
  let := C1_6.cwGenerated X
  let a : X → T.Threads := fun t =>
    ⟨fun j => (f j).map t,fun j => DFunLike.congr_fun (comm j) t⟩
  have ha : Continuous a := (continuous_pi fun j => (f j).map.continuous).subtype_mk _
  let c : PointedMap X T.Limit x T.base :=
    ⟨⟨_,HCGMaps.liftContinuous ha⟩,
      C3_13.project_ext T (fun j => (f j).point)⟩
  have proj (j) : (T.proj j).map.comp c.map = (f j).map := rfl
  refine ⟨c,proj,?_⟩
  have bonds (n j : ℕ) (hj : n+1 ≤ j) : Bijective (higherInduced n (T.p j)) := by
    apply ((low n (j+1) (Nat.le_succ_of_le hj)).of_comp_iff _).mp
    rw [induced_square n (f (j+1)) (T.p j) (f j) (comm j)]
    exact low n j hj
  have stable (n) : T.stable n := ⟨n+1,fun j h => (bonds n j h).2⟩
  have : PathConnectedSpace T.Limit := C3_13.connected T paths (stable 0)
  have : PathConnectedSpace X := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk x⟩,(components 0).1.subsingleton⟩
  apply weak_at_base c
  intro n
  obtain ⟨e,he⟩ := C3_13.iso T n (stable n) (stable (n+1))
  have inj : Injective (higherInduced n (T.proj (n+1))) := by
    intro u v h
    apply e.injective
    apply eval_injective T n (n+1) (fun j hj => (bonds n j hj).1)
    exact (he u _).trans (h.trans (he v _).symm)
  have bij : Bijective (higherInduced n (T.proj (n+1)) ∘ higherInduced n c) := by
    rw [induced_square n c (T.proj (n+1)) (f (n+1)) (proj (n+1))]
    exact low n _ le_rfl
  refine ⟨bij.1.of_comp,fun b => ?_⟩
  obtain ⟨t,ht⟩ := bij.2 (higherInduced n (T.proj (n+1)) b)
  exact ⟨t,inj ht⟩

private lemma weak_induced (e : PointedMap X Y x y)
    (h : IsWeakHomotopyEquivalence e.map) (n : ℕ) :
    Bijective (higherInduced n e) := by
  rcases e with ⟨k,rfl⟩
  exact h.2 n x

theorem recovery : Spec.recovery.{u} := by
  intro X _ _ x b P T e w comm
  let i (j) : PointedMap X (P j).space x ((P j).i x) := ⟨(P j).i,rfl⟩
  refine strict X x T (fun j => (e j).comp (i j)) ?_ ?_ ?_ comm
  · intro j
    exact pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (T.x j)⟩,(w j).1.2.subsingleton⟩
  · intro j
    change Bijective (componentMap ((e j).map.comp (P j).i))
    rw [componentMap_comp]
    exact (w j).1.comp (P j).components
  · intro n j hj
    rw [higherInduced_comp, MonoidHom.coe_comp]
    exact (weak_induced (e j) (w j) n).comp ((P j).low n hj)

end JointTopology.Homotopy.C3_14
