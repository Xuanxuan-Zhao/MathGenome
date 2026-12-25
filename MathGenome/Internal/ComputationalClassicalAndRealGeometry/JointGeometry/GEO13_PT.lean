import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_TransverseRepresentative
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_HomotopyBordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_CollapseRecovery
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_Straightening
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! The transverse inverse-image construction on the stable colimit. -/

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece HasBordism)
open CategoryTheory CategoryTheory.Limits

open private castLoop stableClass_formula castLoop_mapSuspend onePieceDiffeomorph
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private finiteDiffeomorph_symm finiteDiffeomorph_trans finiteDiffeomorph_refl hasBordism_changeEnds
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

theorem transverseRepresentative : transverseRepresentativeType :=
  TransverseRepresentative.transverseRepresentative

theorem homotopyInvariance : homotopyInvarianceType :=
  HomotopyBordism.homotopyInvariance

theorem collapseRecovery : collapseRecoveryType :=
  CollapseRecovery.collapseRecovery

theorem normalForm : normalFormType :=
  Straightening.normalForm

/-- Line stabilization appends one zero coordinate to the inverse image.
Relative homotopy invariance then compares it with the new transverse representative. -/
theorem suspensionInvariance : suspensionInvarianceType := by
  intro d n maps hm f g F G h
  obtain ⟨F', _, e, _, _⟩ := transverse_suspension_lift maps hm F
  exact hasBordism_changeEnds (homotopyInvariance F' G h)
    (finiteDiffeomorph_symm (onePieceDiffeomorph e)) (finiteDiffeomorph_refl _)

private theorem castLoop_cancel {a b : ℕ} {X : BasedSpace.{0}} (h : a = b)
    (f : CubicalLoop b X) : castLoop h rfl (castLoop h.symm rfl f) = f := by
  cases h
  rfl

/-- Every element of the stable group is represented by one cubical loop
in the tail used in the definition of stable homotopy. -/
private theorem exists_stableClass (d : ℕ) (maps : StructureMaps)
    (x : stablePi (thomSpectrum maps) (d : ℤ)) :
    ∃ (n : ℕ) (hn : tailStart (d : ℤ) ≤ n) (f : CubicalLoop (d + n) (thomStage n)),
      stableClass maps hn f = x := by
  let D := stablePiDiagram (thomSpectrum maps) (d : ℤ)
  let U := forget AddCommGrpCat.{0}
  obtain ⟨k, a, ha⟩ := Types.jointly_surjective (D ⋙ U)
    (isColimitOfPreserves U (colimit.isColimit D)) x
  let n := tailStart (d : ℤ) + k
  have hn : tailStart (d : ℤ) ≤ n := by dsimp [n]; omega
  have hk : k = n - tailStart (d : ℤ) := by dsimp [n]; omega
  have hd : d + n = excessDegree (d : ℤ) + k + 2 := by
    have h := tail_degree (d : ℤ) k
    dsimp [n]
    omega
  change (colimit.ι D k).hom a = x at ha
  change Additive (HomotopyGroup.Pi (excessDegree (d : ℤ) + k + 2)
    (thomStage n) (thomStage n).point) at a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a.toMul
  refine ⟨n, hn, castLoop hd.symm rfl g, ?_⟩
  rw [stableClass_formula maps hn hk rfl hd]
  exact (congrArg (fun u : CubicalLoop (excessDegree (d : ℤ) + k + 2) (thomStage n) =>
    (colimit.ι D k).hom (Additive.ofMul (Quotient.mk'' u)))
      (castLoop_cancel hd g)).trans ha

private theorem embedded_closed {d n : ℕ} (E : Embedded d n) :
    JointGeometry.Smooth.IsClosedManifold E.manifold :=
  ⟨isCompact_iff_compactSpace.mp E.compact,
    SmoothManifolds.intrinsicBoundary_euclidean E.manifold⟩

private noncomputable def liftClass {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) : Bordism.N d :=
  Bordism.closedClass F.preimage.manifold (embedded_closed F.preimage)

private theorem liftClass_eq_of_bordism {d n m : ℕ}
    {f : CubicalLoop (d + n) (thomStage n)} {g : CubicalLoop (d + m) (thomStage m)}
    {F : TransverseLift f} {G : TransverseLift g}
    (h : HasBordism d
      (onePiece F.preimage.manifold) (onePiece G.preimage.manifold)) :
    liftClass F = liftClass G :=
  (Bordism.closedClass_eq_iff (embedded_closed F.preimage) (embedded_closed G.preimage)).2 h

private noncomputable def chosenLoop {d n : ℕ} (hrep : transverseRepresentativeType)
    (f : CubicalLoop (d + n) (thomStage n)) : CubicalLoop (d + n) (thomStage n) :=
  (hrep f).choose

private theorem chosenLoop_homotopic {d n : ℕ} (hrep : transverseRepresentativeType)
    (f : CubicalLoop (d + n) (thomStage n)) : GenLoop.Homotopic f (chosenLoop hrep f) :=
  (hrep f).choose_spec.1

private noncomputable def chosenLift {d n : ℕ} (hrep : transverseRepresentativeType)
    (f : CubicalLoop (d + n) (thomStage n)) : TransverseLift (chosenLoop hrep f) :=
  (hrep f).choose_spec.2.some

private theorem chosenLift_class_eq {d n : ℕ} (hrep : transverseRepresentativeType)
    (hhom : homotopyInvarianceType) {f g : CubicalLoop (d + n) (thomStage n)}
    (G : TransverseLift g) (h : GenLoop.Homotopic f g) :
    liftClass (chosenLift hrep f) = liftClass G :=
  liftClass_eq_of_bordism <| hhom (chosenLift hrep f) G ((chosenLoop_homotopic hrep f).symm.trans h)

private theorem chosenLift_class_suspension {d n : ℕ} (hrep : transverseRepresentativeType)
    (hsusp : suspensionInvarianceType) (maps : StructureMaps) (hm : UsesLineStabilization maps)
    (f : CubicalLoop (d + n) (thomStage n)) :
    liftClass (chosenLift hrep (mapLoop (maps n) (suspendLoop f))) =
      liftClass (chosenLift hrep f) := by
  let f' := mapLoop (maps n) (suspendLoop f)
  have h := mapLoop_homotopic (maps n) (suspendLoop_homotopic (chosenLoop_homotopic hrep f))
  exact (liftClass_eq_of_bordism (hsusp maps hm (chosenLift hrep f)
    (chosenLift hrep f') (h.symm.trans (chosenLoop_homotopic (d := d) (n := n + 1) hrep f')))).symm

private theorem degree_eq (d k : ℕ) :
    excessDegree (d : ℤ) + k + 2 = d + (tailStart (d : ℤ) + k) := by
  have h := tail_degree (d : ℤ) k
  omega

private theorem castLoop_homotopic {a b : ℕ} {X : BasedSpace.{0}} (h : a = b)
    {f g : CubicalLoop a X} (hfg : GenLoop.Homotopic f g) :
    GenLoop.Homotopic (castLoop h rfl f) (castLoop h rfl g) := by
  cases h
  exact hfg

private noncomputable def preimageAt (d : ℕ) (maps : StructureMaps)
    (hrep : transverseRepresentativeType) (hhom : homotopyInvarianceType) (k : ℕ) :
    (stablePiDiagram (thomSpectrum maps) (d : ℤ)).obj k → Bordism.N d :=
  Quotient.lift (fun f => liftClass (chosenLift hrep (castLoop (degree_eq d k) rfl f)))
    (fun _a b h => chosenLift_class_eq hrep hhom (chosenLift hrep (castLoop (degree_eq d k) rfl b))
      ((castLoop_homotopic _ h).trans (chosenLoop_homotopic hrep _)))

private theorem preimageAt_succ (d : ℕ) (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hrep : transverseRepresentativeType)
    (hhom : homotopyInvarianceType) (hsusp : suspensionInvarianceType) (k : ℕ)
    (a : (stablePiDiagram (thomSpectrum maps) (d : ℤ)).obj k) :
    preimageAt d maps hrep hhom (k + 1)
        (((stablePiDiagram (thomSpectrum maps) (d : ℤ)).map (homOfLE (Nat.le_succ k))).hom a) =
      preimageAt d maps hrep hhom k a := by
  let n := tailStart (d : ℤ) + k
  change Additive (HomotopyGroup.Pi (excessDegree (d : ℤ) + k + 2)
    (thomStage n) (thomStage n).point) at a
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a.toMul
  have hmap : (((stablePiDiagram (thomSpectrum maps) (d : ℤ)).map
      (homOfLE (Nat.le_succ k))).hom (Additive.ofMul (Quotient.mk'' f))) =
      Additive.ofMul (Quotient.mk'' (mapLoop (maps n) (suspendLoop f))) := by
    dsimp only [stablePiDiagram]
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  refine (congrArg (preimageAt d maps hrep hhom (k + 1)) hmap).trans ?_
  change liftClass (chosenLift hrep
    (castLoop (degree_eq d (k + 1)) rfl (mapLoop (maps n) (suspendLoop f)))) =
    liftClass (chosenLift hrep (castLoop (degree_eq d k) rfl f))
  have hcast := castLoop_mapSuspend (degree_eq d k) rfl rfl (maps n) (maps n) HEq.rfl f
  rw [show castLoop (degree_eq d (k + 1)) rfl (mapLoop (maps n) (suspendLoop f)) =
    mapLoop (maps n) (suspendLoop (castLoop (degree_eq d k) rfl f)) from hcast]
  exact chosenLift_class_suspension hrep hsusp maps hm _

private noncomputable def preimageCocone (d : ℕ) (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hrep : transverseRepresentativeType)
    (hhom : homotopyInvarianceType) (hsusp : suspensionInvarianceType) :
    Cocone (stablePiDiagram (thomSpectrum maps) (d : ℤ) ⋙ forget AddCommGrpCat) where
  pt := Bordism.N d
  ι := NatTrans.ofSequence (fun k => TypeCat.ofHom (preimageAt d maps hrep hhom k))
    (fun k => by
      ext a
      exact preimageAt_succ d maps hm hrep hhom hsusp k a)

private noncomputable def stablePreimage (d : ℕ) (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hrep : transverseRepresentativeType)
    (hhom : homotopyInvarianceType) (hsusp : suspensionInvarianceType) :
    stablePi (thomSpectrum maps) (d : ℤ) → Bordism.N d :=
  (isColimitOfPreserves (forget AddCommGrpCat) (colimit.isColimit
    (stablePiDiagram (thomSpectrum maps) (d : ℤ)))).desc
      (preimageCocone d maps hm hrep hhom hsusp)

private theorem stablePreimage_stableClass {d n : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hrep : transverseRepresentativeType)
    (hhom : homotopyInvarianceType) (hsusp : suspensionInvarianceType)
    (hn : tailStart (d : ℤ) ≤ n) {f g : CubicalLoop (d + n) (thomStage n)}
    (G : TransverseLift g) (hfg : GenLoop.Homotopic f g) :
    stablePreimage d maps hm hrep hhom hsusp (stableClass maps hn f) = liftClass G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk : k = (tailStart (d : ℤ) + k) - tailStart (d : ℤ) := by omega
  rw [stableClass_formula maps hn hk rfl (degree_eq d k).symm]
  let D := stablePiDiagram (thomSpectrum maps) (d : ℤ)
  let U := forget AddCommGrpCat.{0}
  let a : D.obj k := Additive.ofMul (Quotient.mk'' (castLoop (degree_eq d k).symm rfl f))
  have fac := (isColimitOfPreserves U (colimit.isColimit D)).fac
    (preimageCocone d maps hm hrep hhom hsusp) k
  have he := congrArg (fun p : U.obj (D.obj k) ⟶ Bordism.N d => p a) fac
  change stablePreimage d maps hm hrep hhom hsusp ((colimit.ι D k).hom a) =
    preimageAt d maps hrep hhom k a at he
  refine he.trans ?_
  change liftClass (chosenLift hrep (castLoop (degree_eq d k) rfl
    (castLoop (degree_eq d k).symm rfl f))) = liftClass G
  rw [castLoop_cancel]
  exact chosenLift_class_eq hrep hhom G hfg

/-- The inverse-image map on the colimit is inverse to the collapse homomorphism.
Collapse recovery and straightening verify the two inverse identities. -/
theorem pontryaginThom : pontryaginThomType := by
  intro d maps hm
  let inv := stablePreimage d maps hm transverseRepresentative homotopyInvariance
    suspensionInvariance
  have inv_stableClass {n : ℕ} (hn : tailStart (d : ℤ) ≤ n)
      {f g : CubicalLoop (d + n) (thomStage n)} (G : TransverseLift g)
      (hfg : GenLoop.Homotopic f g) : inv (stableClass maps hn f) = liftClass G :=
    stablePreimage_stableClass maps hm transverseRepresentative homotopyInvariance
      suspensionInvariance hn G hfg
  have hleft : Function.LeftInverse inv (PTCollapse.collapseHom d maps hm) := by
    intro x
    obtain ⟨A, rfl⟩ := Bordism.classOfSurjective d x
    let n := max (d + 1) (tailStart (d : ℤ))
    have hn : tailStart (d : ℤ) ≤ n := le_max_right _ _
    obtain ⟨E, hE⟩ := PTCollapse.Closed.representative_realization (n := n) A
      (by have h : d + 1 ≤ n := le_max_left _ _; omega)
    obtain ⟨f, hf⟩ := PTCollapse.gaussCollapseExists E
    have hf' := PTCollapse.Closed.gaussCollapse_isEmbeddedCollapse hf
    obtain ⟨g, hfg, G, ⟨e⟩⟩ := collapseRecovery hf'
    obtain ⟨a⟩ := hE
    change inv (PTCollapse.collapseHom d maps hm (Bordism.classOf A)) = Bordism.classOf A
    rw [PTCollapse.collapseHom_classOf maps hm hn A ⟨a⟩ hf', inv_stableClass hn G hfg]
    exact Bordism.closedClass_eq_classOf (embedded_closed G.preimage)
      (finiteDiffeomorph_symm (finiteDiffeomorph_trans a e))
  have hright : Function.RightInverse inv (PTCollapse.collapseHom d maps hm) := by
    intro x
    obtain ⟨n, hn, f, rfl⟩ := exists_stableClass d maps x
    obtain ⟨g, hfg, ⟨F⟩⟩ := transverseRepresentative f
    obtain ⟨A, ⟨a⟩⟩ := Bordism.represents F.preimage.manifold (embedded_closed F.preimage)
    rw [inv_stableClass hn F hfg]
    have hA : liftClass F = Bordism.classOf A :=
      Bordism.closedClass_eq_classOf (embedded_closed F.preimage) a
    rw [hA]
    obtain ⟨G, U, B, g', _, hg', hgg', _⟩ := normalForm F
    exact (PTCollapse.collapseHom_classOf maps hm hn A ⟨finiteDiffeomorph_symm a⟩
      ⟨G, U, F.ambientDim, B, hg'⟩).trans
      (PTCollapse.Closed.stableClass_of_homotopic maps hn (hfg.trans hgg').symm)
  let e : Bordism.N d ≃+ stablePi (thomSpectrum maps) (d : ℤ) :=
    { toFun := PTCollapse.collapseHom d maps hm
      invFun := inv
      left_inv := hleft
      right_inv := hright
      map_add' := map_add (PTCollapse.collapseHom d maps hm) }
  refine ⟨e.symm, fun _ => rfl, ?_⟩
  intro n hn f F A hA
  obtain ⟨a⟩ := hA
  change inv (stableClass maps hn f) = Bordism.classOf A
  rw [inv_stableClass hn F (GenLoop.Homotopic.refl f)]
  exact Bordism.closedClass_eq_classOf (embedded_closed F.preimage) (finiteDiffeomorph_symm a)

/-- The additive inverse-image equivalence transports the cylinder relation. -/
theorem stablePiAddSelf : stablePiAddSelfType := by
  intro d maps hm x
  obtain ⟨inv, _, _⟩ := pontryaginThom d maps hm
  apply inv.injective
  rw [map_add, map_zero]
  exact Bordism.add_self_eq_zero (inv x)

end JointGeometry.PT
