import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces_HomotopyGroups
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_LoopEquivalences
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Cubical homotopy groups of the mod-two representing stages. -/

noncomputable section

open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.EMSpaces.Specs
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace JointGeometry.EMSpaces

private theorem cubicalHomotopic_iff_joined {N X : Type*} [TopologicalSpace X] {x : X}
    (p q : GenLoop N X x) : GenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨h⟩
    let c := h.toHomotopy.curry
    refine ⟨⟨⟨fun t => ⟨c t, fun z hz => (h.eq_fst t hz).trans (p.property z hz)⟩,
      c.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
    · exact GenLoop.ext _ _ h.apply_zero
    · exact GenLoop.ext _ _ h.apply_one
  · rintro ⟨h⟩
    let c : C(I × (I^N), X) :=
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(GenLoop N X x, C(I^N, X))).comp
        h.toContinuousMap).uncurry
    refine ⟨⟨⟨c, ?_, ?_⟩, ?_⟩⟩
    · intro z
      exact congrArg (fun a : GenLoop N X x => a z) h.source
    · intro z
      exact congrArg (fun a : GenLoop N X x => a z) h.target
    · intro t z hz
      exact ((h t).property z hz).trans (p.property z hz).symm

private def cubicalClassesEquivComponents (n : ℕ) (X : BasedSpace.{u}) :
    π_ n X X.point ≃ ZerothHomotopy (CubicalLoop n X) :=
  Quotient.congr (Equiv.refl _) cubicalHomotopic_iff_joined

private def cubicalPostcompose {X Y : BasedSpace.{u}} (f : BasedMap X Y) (n : ℕ) :
    C(CubicalLoop n X, CubicalLoop n Y) where
  toFun p := ⟨f.hom.comp p.val, fun z hz =>
    (congrArg f (p.property z hz)).trans f.point_eq⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp f.hom).comp continuous_subtype_val).subtype_mk _

private theorem cubicalPostcompose_joined {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : f.hom.HomotopicRel g.hom {X.point}) (n : ℕ) (p : CubicalLoop n X) :
    Joined (cubicalPostcompose f n p) (cubicalPostcompose g n p) := by
  obtain ⟨H⟩ := h
  let c : C(I, C(I^(Fin n), Y)) :=
    (H.toHomotopy.toContinuousMap.comp (ContinuousMap.id I |>.prodMap p.val)).curry
  have hc : ∀ t, c t ∈ CubicalLoop n Y := by
    intro t z hz
    exact (H.eq_fst t (show p z ∈ ({X.point} : Set X) from p.property z hz)).trans
      ((congrArg f (p.property z hz)).trans f.point_eq)
  refine ⟨⟨⟨fun t => ⟨c t, hc t⟩, c.continuous.subtype_mk hc⟩, ?_, ?_⟩⟩
  · apply GenLoop.ext
    exact fun z => H.apply_zero (p z)
  · apply GenLoop.ext
    exact fun z => H.apply_one (p z)

private theorem cubicalEquivOfBasedInverse {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : HasBasedInverse f) (n : ℕ) : Nonempty (π_ n X X.point ≃ π_ n Y Y.point) := by
  obtain ⟨g, hX, hY⟩ := hf
  let e : ZerothHomotopy (CubicalLoop n X) ≃ ZerothHomotopy (CubicalLoop n Y) :=
    { toFun := Quotient.map (cubicalPostcompose f n) (fun _ _ h =>
        h.map (cubicalPostcompose f n).continuous)
      invFun := Quotient.map (cubicalPostcompose g n) (fun _ _ h =>
        h.map (cubicalPostcompose g n).continuous)
      left_inv := fun a => Quotient.inductionOn a fun p =>
        Quotient.sound (cubicalPostcompose_joined hX n p)
      right_inv := fun a => Quotient.inductionOn a fun p =>
        Quotient.sound (cubicalPostcompose_joined hY n p) }
  exact ⟨(cubicalClassesEquivComponents n X).trans
    (e.trans (cubicalClassesEquivComponents n Y).symm)⟩

private def oneCubeHomeomorph (Y : BasedSpace.{u}) :
    CubicalLoop 1 Y ≃ₜ loops Y where
  toEquiv := genLoopEquivOfUnique (Fin 1)
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : CubicalLoop 1 Y × I => z.1 (fun _ => z.2))
    fun_prop
  continuous_invFun := by
    let c : C(I^(Fin 1), I) := ⟨fun z => z 0, continuous_apply 0⟩
    exact ((ContinuousMap.continuous_precomp c).comp continuous_induced_dom).subtype_mk _

private def changeCubeTarget {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (h : e x = y) :
    GenLoop N X x ≃ₜ GenLoop N Y y where
  toFun p := ⟨(e : C(X, Y)).comp p.val, fun z hz => (congrArg e (p.property z hz)).trans h⟩
  invFun p := ⟨(e.symm : C(Y, X)).comp p.val, fun z hz =>
    (congrArg e.symm (p.property z hz)).trans (e.symm_apply_eq.mpr h.symm)⟩
  left_inv p := GenLoop.ext _ _ (fun z => e.symm_apply_apply (p z))
  right_inv p := GenLoop.ext _ _ (fun z => e.apply_symm_apply (p z))
  continuous_toFun := ((ContinuousMap.continuous_postcomp (e : C(X, Y))).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ContinuousMap.continuous_postcomp (e.symm : C(Y, X))).comp
    continuous_subtype_val).subtype_mk _

/-- Currying a cube coordinate induces dimension shift on boundary-relative classes. -/
private def cubicalLoopShift (Y : BasedSpace.{u}) (m : ℕ) :
    π_ (m + 1) Y Y.point ≃ π_ m (loops Y) (loops Y).point := by
  let e : CubicalLoop (m + 1) Y ≃ₜ CubicalLoop m (loops Y) :=
    (GenLoop.congr Y.point finSumFinEquiv).symm.trans
      ((GenLoop.genLoopGenLoopEquiv Y.point).symm.trans
        (changeCubeTarget (oneCubeHomeomorph Y) (by
          apply Path.ext
          rfl)))
  let c : ZerothHomotopy (CubicalLoop (m + 1) Y) ≃ ZerothHomotopy (CubicalLoop m (loops Y)) :=
    Quotient.congr e.toEquiv (fun p q => by
      change Joined p q ↔ Joined (e p) (e q)
      exact ⟨fun h => h.map e.continuous, fun h => by simpa using h.map e.symm.continuous⟩)
  exact (cubicalClassesEquivComponents (m + 1) Y).trans
    (c.trans (cubicalClassesEquivComponents m (loops Y)).symm)

private theorem stagePiShift (m n : ℕ) :
    Nonempty (π_ (m + 1) (stageModel.{u} (n + 1)).toBasedSpace (stageModel (n + 1)).point ≃
      π_ m (stageModel.{u} n).toBasedSpace (stageModel n).point) := by
  obtain ⟨structureMap, hstructureMap⟩ := stageStructureMaps.{u}
  obtain ⟨e⟩ := cubicalEquivOfBasedInverse (loopAdjoint (structureMap n)) (hstructureMap n).1 m
  exact ⟨(cubicalLoopShift (stageModel (n + 1)).toBasedSpace m).trans e.symm⟩

private theorem stageZeroPiZeroCard :
    Nat.card (π_ 0 (stageModel.{u} 0).toBasedSpace (stageModel 0).point) = 2 := by
  change Nat.card (π_ 0 discreteCoefficients.{u} discreteCoefficients.point) = 2
  let : DiscreteTopology discreteCoefficients.{u} := discreteTopology_bot _
  let e : discreteCoefficients.{u} ≃ ZerothHomotopy discreteCoefficients.{u} :=
    Equiv.ofBijective ZerothHomotopy.mk ⟨fun x y h => by
      obtain ⟨p⟩ := Quotient.exact h
      exact p.source.symm.trans
        ((PreconnectedSpace.constant inferInstance p.continuous).trans p.target),
      ZerothHomotopy.mk_surjective⟩
  rw [Nat.card_congr (HomotopyGroup.pi0EquivZerothHomotopy.trans e.symm)]
  change Nat.card (ULift.{u} F₂) = 2
  rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, ZMod.card]

private theorem stagePi (m n : ℕ) :
    (m ≠ n → Subsingleton (π_ m (stageModel.{u} n).toBasedSpace (stageModel n).point)) ∧
    (m = n → Nat.card (π_ m (stageModel.{u} n).toBasedSpace (stageModel n).point) = 2) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨fun h => (h rfl).elim, fun _ => stageZeroPiZeroCard⟩
    | succ m => exact ⟨stageZeroHomotopyGroups.1 m, fun h => by omega⟩
  | succ n ih =>
    cases m with
    | zero =>
      let : PathConnectedSpace (stageModel.{u} (n + 1)).toBasedSpace :=
        stagePathConnected (n + 1) (Nat.succ_pos n)
      exact ⟨fun _ => HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton,
        fun h => by omega⟩
    | succ m =>
      obtain ⟨e⟩ := stagePiShift.{u} m n
      refine ⟨fun h => ?_, fun h => ?_⟩
      · let : Subsingleton (π_ m (stageModel.{u} n).toBasedSpace (stageModel n).point) :=
          (ih m).1 (fun h' => h (congrArg Nat.succ h'))
        exact e.injective.subsingleton
      · exact (Nat.card_congr e).trans ((ih m).2 (Nat.succ.inj h))

theorem stageHomotopyGroups : Specs.Expected.stageHomotopyGroups.{u} := by
  intro n
  refine ⟨fun m => (stagePi.{u} (m + 1) n).1, fun m h => ?_, stagePathConnected n, ?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h₂ : Nat.card (Multiplicative F₂) = 2 := by
      change Nat.card F₂ = 2
      rw [Nat.card_eq_fintype_card, ZMod.card]
    exact ⟨mulEquivOfPrimeCardEq ((stagePi.{u} (m + 1) n).2 h) h₂⟩
  · rintro rfl
    exact stageZeroHomeomorph

end JointGeometry.EMSpaces
