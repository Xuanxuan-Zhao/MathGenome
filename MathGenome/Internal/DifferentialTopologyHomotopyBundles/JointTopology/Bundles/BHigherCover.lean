import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

noncomputable section
universe u v
namespace JointTopology.Bundles.BHigherCover
open P202Specs.Topology P202.Topology
open scoped unitInterval

theorem injective : Spec.injectiveType.{u,v} := coveringInducedInjective
theorem closedLift : Spec.closedLiftType.{u,v} := closedLiftCriterion

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {e : E} {b : B}

private theorem liftCube (p : PointedMap E B e b) (hp : Covering p.map)
    {n : ℕ} (a : CubeMap (n+2) b) : ∃ c : CubeMap (n+2) e, cubeMap p c = a := by
  let cov := covering_to_library hp
  let H : C(I × UnitCube (n+2), B) :=
    ⟨fun z => a.val (Function.update z.2 0 z.1),
      a.val.continuous.comp (continuous_snd.update 0 continuous_fst)⟩
  let f := ContinuousMap.const (UnitCube (n+2)) e
  have h0 : ∀ x, H (0,x) = p.map (f x) := fun x =>
    (GenLoop.boundary a _ ⟨0, Or.inl (Function.update_self ..)⟩).trans p.point.symm
  let L := cov.liftHomotopy H f h0
  let c : C(UnitCube (n+2), E) :=
    ⟨fun x => L (x 0,x), L.continuous.comp ((continuous_apply 0).prodMk continuous_id)⟩
  have hc (x) : p.map (c x) = a.val x := by
    have h := congr_fun (cov.liftHomotopy_lifts H f h0) (x 0,x)
    change p.map (c x) = a.val (Function.update x 0 (x 0)) at h
    simpa using h
  have side (x : UnitCube (n+2)) (i : Fin (n+2)) (hi : i ≠ 0)
      (hx : x i = 0 ∨ x i = 1) : c x = e := by
    have he (t : I) : p.map (L (t,x)) = b := by
      refine (congr_fun (cov.liftHomotopy_lifts H f h0) (t,x)).trans ?_
      apply GenLoop.boundary a (Function.update x 0 t)
      exact ⟨i, by rwa [Function.update_of_ne hi]⟩
    exact (cov.const_of_comp (g := fun t => L (t,x))
      (by fun_prop) (fun s t => (he s).trans (he t).symm) (x 0) 0).trans
        (cov.liftHomotopy_zero H f h0 x)
  refine ⟨⟨c, ?_⟩, Subtype.ext (ContinuousMap.ext hc)⟩
  rintro x ⟨i, hi⟩
  by_cases h : i = 0
  · subst i
    let d := fun t : I => c (Function.update x 1 t)
    have hd (t : I) : p.map (d t) = b := by
      refine (hc _).trans (GenLoop.boundary a _ ⟨0, ?_⟩)
      rwa [Function.update_of_ne (show (0 : Fin (n+2)) ≠ 1 from zero_ne_one)]
    have eq := cov.const_of_comp (g := d) (by unfold d; fun_prop)
      (fun s t => (hd s).trans (hd t).symm) (x 1) 0
    simpa [d] using eq.trans (side (Function.update x 1 0) 1 one_ne_zero
      (Or.inl (Function.update_self ..)))
  · exact side x i h hi

theorem higher : Spec.higherType.{u,v} := by
  intro E B _ _ e b p hp n
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := cubeClass_surjective x
    obtain ⟨c, rfl⟩ := cubeClass_surjective y
    change cubeClass (cubeMap p a) = cubeClass (cubeMap p c) at h
    have rel : GenLoop.Homotopic (cubeMap p a) (cubeMap p c) :=
      Quotient.exact (congrArg MulOpposite.unop h)
    have hz : (0 : UnitCube (n+2)) ∈ CubeBoundary (n+2) := ⟨0, Or.inl rfl⟩
    have hrel : GenLoop.Homotopic a c :=
      ((covering_to_library hp).homotopicRel_iff_comp
        (f₀ := a.val) (f₁ := c.val) (S := CubeBoundary (n+2))
        ⟨0, hz, (a.property _ hz).trans (c.property _ hz).symm⟩).mpr rel
    exact congrArg MulOpposite.op (Quotient.sound hrel)
  · intro y
    obtain ⟨a, rfl⟩ := cubeClass_surjective y
    obtain ⟨c, hc⟩ := liftCube p hp a
    exact ⟨cubeClass c, congrArg cubeClass hc⟩

theorem sign : Spec.signType.{u,v} := by
  classical
  intro E B _ _ _ _ _ e b p hp hcard
  let : PathConnectedSpace E :=
    CoveringClassification.connectedCoverPathConnected E B p.map hp
  let : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  let x : Fiber p.map b := ⟨e, p.point⟩
  let A := fiberAction p.map b
  obtain ⟨unit, mul⟩ := monodromyActionLaws E B p.map hp b
  have inj (g : Pi1 B b) : Function.Injective (fun y => A y g) := by
    intro y z h
    have k : A y (g * g⁻¹) = A z (g * g⁻¹) :=
      (mul y g g⁻¹).trans ((congrArg (fun w => A w g⁻¹) h).trans (mul z g g⁻¹).symm)
    simpa only [A, mul_inv_cancel, unit] using k
  have pair := (Nat.card_eq_two_iff' x).mp hcard
  let s := fun g : Pi1 B b => if A x g = x then (0 : ZMod 2) else 1
  have add (g h : Pi1 B b) : s (g*h) = s g + s h := by
    have m : A x (g*h) = A (A x g) h := mul x g h
    unfold s
    rw [m]
    by_cases hg : A x g = x
    · simp [hg]
    have ne : A (A x g) h ≠ A x h := fun k => hg (inj h k)
    by_cases hh : A x h = x
    · have hn := ne
      rw [hh] at hn
      simp [hg, hh, hn]
    have he : A (A x g) h = x := by
      by_contra hn
      exact ne (pair.unique hn hh)
    rw [ite_eq_left he, ite_eq_right hg, ite_eq_right hh]
    decide
  let χ : Pi1 B b →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (s g)
      map_one' := congrArg Multiplicative.ofAdd (show s 1 = 0 from ite_eq_left (unit x))
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (add g h) }
  refine ⟨χ, ?_, ?_⟩
  · obtain ⟨y, hy, _⟩ := pair
    obtain ⟨g, hg⟩ := monodromyTransitive E B p.map hp b x y
    have hn : A x g ≠ x := fun k => hy (hg.symm.trans k)
    intro z
    have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases₂ z.toAdd with hz | hz
    · exact ⟨1, (map_one χ).trans (congrArg Multiplicative.ofAdd hz.symm)⟩
    · exact ⟨g, congrArg Multiplicative.ofAdd ((show s g = 1 from ite_eq_right hn).trans hz.symm)⟩
  · ext g
    change Multiplicative.ofAdd (s g) = Multiplicative.ofAdd 0 ↔ g ∈ fiberSubgroup p.map b x
    rw [← monodromyStabilizer E B p.map hp b x g, Multiplicative.ofAdd.injective.eq_iff]
    change s g = 0 ↔ A x g = x
    simp [s]

end JointTopology.Bundles.BHigherCover
