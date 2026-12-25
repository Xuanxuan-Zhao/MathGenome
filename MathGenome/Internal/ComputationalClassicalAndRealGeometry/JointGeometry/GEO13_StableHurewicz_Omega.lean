import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz_Omega
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_Absolute
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.CWComplex.Classical.Finite
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs (HasCWStructure IsOmegaSpectrum adjoint)
open JointGeometry.RelativeExcision.Specs (ConnectedThrough)
open JointGeometry.StableChains (reducedHomologyDiagram reducedHomologyColimitIso)
open JointGeometry.StableModels (basedPiMap)

universe u

namespace JointGeometry.StableHurewicz.Omega

open private omegaWindow_ι_isIso basedPiMap_bijective_of_weakEquivalence
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
open private homeomorphMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs

private def levelStepEquiv (C : Spectrum.{u}) (hC : IsOmegaSpectrum C) (n d : ℕ) :
    HomotopyGroup.Pi d (C.stage n) (C.stage n).point ≃
      HomotopyGroup.Pi (d + 1) (C.stage (n + 1)) (C.stage (n + 1)).point :=
  (Equiv.ofBijective (basedPiMap (adjoint (C.structureMap n)) d)
    (basedPiMap_bijective_of_weakEquivalence _ (hC n) d)).trans
      (JointGeometry.CWReplacement.loopPiEquiv _ d)

private def levelStableEquivHigh (C : Spectrum.{u}) (hC : IsOmegaSpectrum C) (n d : ℕ) :
    Additive (HomotopyGroup.Pi (d + 2) (C.stage n) (C.stage n).point) ≃+
      stablePi C ((d : ℤ) + 2 - n) := by
  let j : ℤ := (d : ℤ) + 2 - n
  let m := min n d
  have hn : tailStart j + m = n := by unfold j m tailStart; omega
  have hd : excessDegree j + m = d := by unfold j m excessDegree; omega
  letI : IsIso (colimit.ι (stablePiDiagram C j) m) :=
    omegaWindow_ι_isIso C hC (tailStart j) (excessDegree j) m
  let e := (asIso (colimit.ι (stablePiDiagram C j) m)).addCommGroupIsoToAddEquiv
  change Additive (HomotopyGroup.Pi (excessDegree j + m + 2)
    (C.stage (tailStart j + m)) (C.stage (tailStart j + m)).point) ≃+ stablePi C j at e
  rw [hn, hd] at e
  exact e

/-- Each stage homotopy set of an Ω-spectrum represents the corresponding
stable degree. This includes the components and the fundamental group. -/
def levelStableEquiv (C : Spectrum.{u}) (hC : IsOmegaSpectrum C) (n d : ℕ) :
    HomotopyGroup.Pi d (C.stage n) (C.stage n).point ≃ stablePi C ((d : ℤ) - n) := by
  rcases d with _ | _ | d
  · have e := (levelStableEquivHigh C hC (n + 2) 0).toEquiv
    rw [show ((0 : ℕ) : ℤ) + 2 - ((n + 2 : ℕ) : ℤ) = 0 - (n : ℤ) by omega] at e
    exact (levelStepEquiv C hC n 0).trans ((levelStepEquiv C hC (n + 1) 1).trans e)
  · have e := (levelStableEquivHigh C hC (n + 1) 0).toEquiv
    rw [show ((0 : ℕ) : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) = 1 - (n : ℤ) by omega] at e
    exact (levelStepEquiv C hC n 1).trans e
  · have e := (levelStableEquivHigh C hC n d).toEquiv
    rw [show (d : ℤ) + 2 - n = ((d + 2 : ℕ) : ℤ) - n by omega] at e
    exact e

private theorem connectedStage (C : Spectrum.{u}) (hC : IsOmegaSpectrum C) {k : ℤ}
    (h : ∀ j : ℤ, j < k → Subsingleton (stablePi C j))
    (n d : ℕ) (hd : (d : ℤ) < k + n) :
    ConnectedThrough (C.stage n) d := by
  have small (i : ℕ) (hi : i ≤ d) :
      Subsingleton (HomotopyGroup.Pi i (C.stage n) (C.stage n).point) :=
    letI := h ((i : ℤ) - n) (by omega)
    (levelStableEquiv C hC n i).injective.subsingleton
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (C.stage n).point⟩, ?_⟩, fun i _ hi => small i hi⟩
  let := small 0 (Nat.zero_le _)
  exact (HomotopyGroup.pi0EquivZerothHomotopy (x := (C.stage n).point)).surjective.subsingleton

private def shiftIndex (N : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun n : ℕ => N + n) from fun _ _ h => Nat.add_le_add_left h N).functor

private instance (N : ℕ) : (shiftIndex N).Final :=
  (Monotone.final_functor_iff _).2 (fun n => ⟨n, Nat.le_add_left _ _⟩)

private theorem colimitIsZeroOnTail {A : Type*} [Category A] [HasZeroMorphisms A]
    [HasColimitsOfShape ℕ A] (D : ℕ ⥤ A) (N : ℕ)
    (h : ∀ n ≥ N, IsZero (D.obj n)) : IsZero (colimit D) := by
  apply IsZero.of_iso _ (Functor.Final.colimitIso (shiftIndex N) D).symm
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro i
  exact (h (N + i) (Nat.le_add_right N i)).eq_of_src _ _

/-- The integral homology vanishes below the first possible stable
homotopy degree, using the actual shifted singular chain colimit. -/
theorem integralHomology_isZero_below (C : Spectrum.{u}) (hCW : HasCWStructure C)
    (hΩ : IsOmegaSpectrum C) (k : ℤ)
    (h : ∀ j : ℤ, j < k → Subsingleton (stablePi C j)) (q : ℤ) (hq : q < k) :
    IsZero (StableChains.Specs.integralHomology C q) := by
  refine IsZero.of_iso ?_ (reducedHomologyColimitIso ℤ C q)
  apply colimitIsZeroOnTail _ (tailStart k)
  intro n hn
  rcases hCW with ⟨X, e, ep, _⟩
  have hd : 2 ≤ k + (n : ℤ) := by
    unfold tailStart at hn
    omega
  let d := (k + (n : ℤ) - 2).toNat
  have hc := connectedStage C hΩ h n (d + 1) (by dsimp [d]; omega)
  have hX := JointGeometry.RelativeExcision.SuspensionPairs.connectedThrough_of_homeomorph (e n) (ep n) hc
  have hz := (Absolute.comparison d (X n) hX).1 (q + n) (by dsimp [d]; omega)
  exact hz.of_iso ((Absolute.Specs.reducedIntegralHomology (q + n)).mapIso
    (TopCat.isoOfHomeo (e n))).symm


section CubicalSuspension

set_option backward.isDefEq.respectTransparency false

open Absolute.Specs (cubeSphere representative)
open KTheoryFoundations.RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (quotientProjection collapseSetoid)
private def cubeSucc (d : ℕ) : (Fin (d + 1) → I) ≃ₜ (Fin d → I) × I where
  toFun v := (Fin.init v, v (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv := by
    rintro ⟨x, t⟩
    change (Fin.init (Fin.snoc (α := fun _ : Fin (d + 1) => I) x t),
      Fin.snoc (α := fun _ : Fin (d + 1) => I) x t (Fin.last d)) = (x, t)
    simp only [Fin.init_snoc, Fin.snoc_last]
  continuous_toFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last d))
  continuous_invFun := Continuous.finSnoc (A := fun _ : Fin (d + 1) => I)
    continuous_fst continuous_snd

private theorem cubeSucc_boundary (d : ℕ) (v : Fin (d + 1) → I) :
    v ∈ Cube.boundary (Fin (d + 1)) ↔ (cubeSucc d v).1 ∈ Cube.boundary (Fin d) ∨
      (cubeSucc d v).2 = 0 ∨ (cubeSucc d v).2 = 1 := by
  change (∃ i, v i = 0 ∨ v i = 1) ↔
    (∃ i : Fin d, (Fin.init v) i = 0 ∨ (Fin.init v) i = 1) ∨
    v (Fin.last d) = 0 ∨ v (Fin.last d) = 1
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.lastCases (motive := fun j => (v j = 0 ∨ v j = 1) → _) Or.inr
      (fun j hj => Or.inl ⟨j, hj⟩) i hi
  · rintro (⟨i, hi⟩ | h | h)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last d, Or.inl h⟩
    · exact ⟨Fin.last d, Or.inr h⟩

private abbrev cubeProjection (d : ℕ) (v : Fin d → I) : cubeSphere.{u} d :=
  quotientProjection (cubePair d) (ULift.up v)

private theorem cubeProjection_boundary {d : ℕ} {v : Fin d → I}
    (hd : 0 < d) (h : v ∈ Cube.boundary (Fin d)) :
    cubeProjection.{u} d v = (cubeSphere.{u} d).point :=
  Quotient.sound (Or.inr ⟨h, ⟨⟨0, hd⟩, Or.inl rfl⟩⟩)

private def fromNextCube (d : ℕ) : BasedMap (cubeSphere.{u} (d + 1))
    (suspension (cubeSphere.{u} d)) where
  hom :=
    let f : (cubePair.{u} (d + 1)).space → suspension (cubeSphere.{u} d) :=
      fun z => suspMk _ (cubeSucc d z.down).2 (cubeProjection d (cubeSucc d z.down).1)
    ⟨Quotient.lift f (by
      intro a b h
      have collapse (z : (cubePair.{u} (d + 1)).space)
          (hz : z.down ∈ Cube.boundary (Fin (d + 1))) :
          f z = (suspension (cubeSphere.{u} d)).point := by
        rcases (cubeSucc_boundary d z.down).mp hz with hz | hz | hz
        · obtain ⟨i, _⟩ := hz
          exact suspMk_eq_point (Or.inr (Or.inr
            (cubeProjection_boundary (Nat.zero_lt_of_lt i.isLt) ⟨i, ‹_›⟩)))
        · exact suspMk_eq_point (Or.inl hz)
        · exact suspMk_eq_point (Or.inr (Or.inl hz))
      change a = b ∨ _ at h
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · exact (collapse a ha).trans (collapse b hb).symm),
      continuous_quot_lift _ ((continuous_suspMk _).comp
        (((cubeSucc d).continuous.snd.comp continuous_uliftDown).prodMk
          ((quotientProjection (cubePair d)).hom.continuous.comp
            (continuous_uliftUp.comp ((cubeSucc d).continuous.fst.comp continuous_uliftDown)))))⟩
  point_eq := by
    apply suspMk_eq_point
    left
    rfl

private def appendOnCylinder (d : ℕ) : C(I × cubeSphere.{u} d, cubeSphere.{u} (d + 1)) :=
  ⟨fun p => Quotient.lift (fun z : (cubePair.{u} d).space =>
      cubeProjection (d + 1) ((cubeSucc d).symm (z.down, p.1))) (by
    intro a b h
    change a = b ∨ _ at h
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · exact (cubeProjection_boundary (Nat.succ_pos _) ((cubeSucc_boundary d _).mpr (by
        rw [(cubeSucc d).apply_symm_apply]; exact Or.inl ha))).trans
        (cubeProjection_boundary (Nat.succ_pos _) ((cubeSucc_boundary d _).mpr (by
          rw [(cubeSucc d).apply_symm_apply]; exact Or.inl hb))).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right
      ((quotientProjection (cubePair (d + 1))).hom.continuous.comp
        (continuous_uliftUp.comp ((cubeSucc d).symm.continuous.comp
          ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst))))⟩

private def toNextCube (d : ℕ) (hd : 0 < d) :
    BasedMap (suspension (cubeSphere.{u} d)) (cubeSphere.{u} (d + 1)) :=
  suspDesc (appendOnCylinder d) (by
    rintro ⟨t, x⟩ (ht | ht | hx)
    · refine Quotient.inductionOn x fun z => ?_
      apply cubeProjection_boundary (Nat.succ_pos _)
      rw [cubeSucc_boundary, (cubeSucc d).apply_symm_apply]
      exact Or.inr (Or.inl ht)
    · refine Quotient.inductionOn x fun z => ?_
      apply cubeProjection_boundary (Nat.succ_pos _)
      rw [cubeSucc_boundary, (cubeSucc d).apply_symm_apply]
      exact Or.inr (Or.inr ht)
    · change x = (cubeSphere.{u} d).point at hx
      subst x
      apply cubeProjection_boundary (Nat.succ_pos _)
      rw [cubeSucc_boundary, (cubeSucc d).apply_symm_apply]
      exact Or.inl ⟨⟨0, hd⟩, Or.inl rfl⟩)

/-- The suspension of the cube quotient is the next cube quotient,
with the suspension parameter in the last coordinate. -/
def cubeSuspensionHomeomorph (d : ℕ) (hd : 0 < d) :
    suspension (cubeSphere.{u} d) ≃ₜ cubeSphere.{u} (d + 1) where
  toFun := toNextCube d hd
  invFun := fromNextCube d
  left_inv := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨t, z⟩
    refine Quotient.inductionOn z ?_
    intro v
    change suspMk (cubeSphere.{u} d) ((cubeSucc d) ((cubeSucc d).symm (v.down, t))).2
      (cubeProjection.{u} d ((cubeSucc d) ((cubeSucc d).symm (v.down, t))).1) =
        suspMk (cubeSphere.{u} d) t (cubeProjection.{u} d v.down)
    rw [(cubeSucc d).apply_symm_apply]
  right_inv := by
    intro z
    refine Quotient.inductionOn z ?_
    intro v
    change cubeProjection.{u} (d + 1) ((cubeSucc d).symm (cubeSucc d v.down)) =
      cubeProjection.{u} (d + 1) v.down
    rw [(cubeSucc d).symm_apply_apply]
  continuous_toFun := (toNextCube d hd).hom.continuous
  continuous_invFun := (fromNextCube d).hom.continuous

private theorem representative_suspend {X : BasedSpace.{u}} {d : ℕ}
    (hd : 0 < d) (g : CubicalLoop d X) :
    (suspMap (representative hd g)).comp (fromNextCube d) =
      representative (Nat.succ_pos d) (suspendLoop g) := by
  apply BasedMap.ext
  intro z
  refine Quotient.inductionOn z fun v => ?_
  change suspMk X (v.down (Fin.last d)) (g (Fin.init v.down)) =
    suspMk X (v.down (Fin.last d)) (g (Fin.init v.down))
  rfl

end CubicalSuspension


section HomologyTransition

set_option backward.isDefEq.respectTransparency false

open Absolute.Specs (cubeSphere representative Orientation reducedIntegralHomology)
open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.Homology.Specs (reducedH)

private theorem basedArrow_comp {X Y Z : BasedSpace.{u}} (g : BasedMap Y Z)
    (f : BasedMap X Y) : basedArrow (g.comp f) = basedArrow f ≫ basedArrow g := rfl

private theorem generator_unit {M : Type*} [AddCommGroup M] [Module ℤ M]
    (a b : ℤ ≃ₗ[ℤ] M) : ∃ v : ℤˣ, a 1 = (v : ℤ) • b 1 := by
  let e := a.trans b.symm
  have he (n : ℤ) : e n = n * e 1 := by
    simpa [smul_eq_mul] using e.map_smul n 1
  have hu : IsUnit (e 1) := by
    obtain ⟨n, hn⟩ := e.surjective 1
    apply isUnit_iff_exists_inv.mpr
    exact ⟨n, by rw [mul_comm, ← he, hn]⟩
  rcases hu with ⟨v, hv⟩
  refine ⟨v, b.symm.injective ?_⟩
  rw [map_zsmul b.symm, b.symm_apply_apply, smul_eq_mul, mul_one]
  exact hv.symm

/-- The positive suspension and the structure map give a bijective
homology transition whenever the first-degree representatives compare
to an Ω-spectrum's bijective homotopy transition. -/
private theorem transition_isIso {X Y : BasedSpace.{u}} (d : ℕ) (hd : 0 < d)
    (f : BasedMap (suspension X) Y)
    (t : HomotopyGroup.Pi d X X.point ≃ HomotopyGroup.Pi (d + 1) Y Y.point)
    (ht : ∀ g : CubicalLoop d X, t (Quotient.mk _ g) =
      Quotient.mk _ (mapLoop f (suspendLoop g)))
    (a : Orientation.{u} d) (b : Orientation.{u} (d + 1))
    (eX : HomotopyGroup.Pi d X X.point ≃ reducedH ℤ X.space d)
    (eY : HomotopyGroup.Pi (d + 1) Y Y.point ≃ reducedH ℤ Y.space (d + 1 : ℕ))
    (hX : ∀ g : CubicalLoop d X, eX (Quotient.mk _ g) =
      homologyMapOf ℤ (representative hd g) d (a 1))
    (hY : ∀ g : CubicalLoop (d + 1) Y, eY (Quotient.mk _ g) =
      homologyMapOf ℤ (representative (Nat.succ_pos d) g) (d + 1 : ℕ) (b 1))
    (s : reducedH ℤ X.space d ≅ reducedH ℤ (suspension X).space (d + 1 : ℕ))
    (r : reducedH ℤ (cubeSphere.{u} d).space d ≅
      reducedH ℤ (suspension (cubeSphere.{u} d)).space (d + 1 : ℕ))
    (hs : Realizes ℤ (show reducedH ℤ X.space (d : ℤ) ⟶
      reducedH ℤ (suspension X).space ((d : ℤ) + 1) from s.hom))
    (hr : Realizes ℤ (show reducedH ℤ (cubeSphere.{u} d).space (d : ℤ) ⟶
      reducedH ℤ (suspension (cubeSphere.{u} d)).space ((d : ℤ) + 1) from r.hom))
    (hnat : Specs.integralSuspensionNaturality.{u}) :
    IsIso (s.hom ≫ homologyMapOf ℤ f (d + 1 : ℕ)) := by
  let q := fromNextCube.{u} d
  let F := reducedIntegralHomology.{u} (d + 1 : ℕ)
  let J := F.mapIso (TopCat.isoOfHomeo (cubeSuspensionHomeomorph.{u} d hd))
  have hJ : J.inv = homologyMapOf ℤ q (d + 1 : ℕ) := rfl
  let a' : Orientation.{u} (d + 1) := a.trans (r ≪≫ J).toLinearEquiv
  obtain ⟨v, hv⟩ := generator_unit a' b
  have hGenerator : r.hom (a 1) =
      (v : ℤ) • homologyMapOf ℤ q (d + 1 : ℕ) (b 1) := by
    have h := congrArg J.inv hv
    change J.inv (J.hom (r.hom (a 1))) = _ at h
    rw [← ModuleCat.comp_apply, J.hom_inv_id, ModuleCat.id_apply, map_zsmul, hJ] at h
    exact h
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have intertwines (z : HomotopyGroup.Pi d X X.point) :
      (s.hom ≫ homologyMapOf ℤ f (d + 1 : ℕ)) (eX z) =
        (v : ℤ) • eY (t z) := by
    refine Quotient.inductionOn z fun g => ?_
    let p := representative hd g
    have hnat' := hnat p d r.hom s.hom hr hs
    have hn := ConcreteCategory.congr_hom hnat' (a 1)
    rw [hX, ht, hY]
    change homologyMapOf ℤ f (d + 1 : ℕ) (s.hom (homologyMapOf ℤ p d (a 1))) = _
    change s.hom (homologyMapOf ℤ p d (a 1)) =
      homologyMapOf ℤ (suspMap p) (d + 1 : ℕ) (r.hom (a 1)) at hn
    rw [hn, hGenerator, map_zsmul, map_zsmul]
    congr 1
    have hp : representative (Nat.succ_pos d) (mapLoop f (suspendLoop g)) =
        f.comp ((suspMap p).comp q) := by
      rw [representative_suspend hd g]
      apply BasedMap.ext
      intro z
      exact Quotient.inductionOn z (fun _ => rfl)
    rw [hp, show homologyMapOf ℤ (f.comp ((suspMap p).comp q)) (d + 1 : ℕ) =
      (homologyMapOf ℤ q (d + 1 : ℕ) ≫ homologyMapOf ℤ (suspMap p) (d + 1 : ℕ)) ≫
        homologyMapOf ℤ f (d + 1 : ℕ) by
      simp only [homologyMapOf, basedArrow_comp, Functor.map_comp]]
    rfl
  have hvBij : Function.Bijective (fun z : reducedH ℤ Y.space (d + 1 : ℕ) => (v : ℤ) • z) :=
    (MulAction.toPerm v : Equiv (reducedH ℤ Y.space (d + 1 : ℕ))
      (reducedH ℤ Y.space (d + 1 : ℕ))).bijective
  have he : (s.hom ≫ homologyMapOf ℤ f (d + 1 : ℕ)) ∘ eX =
      fun z => (v : ℤ) • eY (t z) := funext intertwines
  apply (Function.Bijective.of_comp_iff _ eX.bijective).mp
  rw [he]
  exact hvBij.comp (eY.bijective.comp t.bijective)

end HomologyTransition


private theorem allMapsIso {A : Type*} [Category A] (D : ℕ ⥤ A)
    (h : ∀ n, IsIso (D.map (homOfLE (Nat.le_succ n)))) {i j : ℕ} (a : i ⟶ j) :
    IsIso (D.map a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom a)
  induction m with
  | zero =>
    rw [Subsingleton.elim a (𝟙 i), D.map_id]
    infer_instance
  | succ m ih =>
    let b : i ⟶ i + m := homOfLE (Nat.le_add_right i m)
    let c : i + m ⟶ i + (m + 1) := homOfLE (Nat.le_succ (i + m))
    haveI : IsIso (D.map b) := ih b
    haveI : IsIso (D.map c) := h (i + m)
    rw [Subsingleton.elim a (b ≫ c), D.map_comp]
    infer_instance

private theorem colimitLeg_isIso_onTail {A : Type*} [Category A] [HasColimitsOfShape ℕ A]
    (D : ℕ ⥤ A) (N : ℕ)
    (h : ∀ n ≥ N, IsIso (D.map (homOfLE (Nat.le_succ n)))) :
    IsIso (colimit.ι D N) := by
  let T := shiftIndex N
  let F := T ⋙ D
  have hF (n : ℕ) : IsIso (F.map (homOfLE (Nat.le_succ n))) :=
    h (N + n) (Nat.le_add_right _ _)
  let a (n : ℕ) : 0 ⟶ n := homOfLE (Nat.zero_le _)
  let η : (Functor.const ℕ).obj (F.obj 0) ⟶ F :=
    { app := fun n => F.map (a n)
      naturality := by
        intro i j f
        change 𝟙 (F.obj 0) ≫ F.map (a j) = F.map (a i) ≫ F.map f
        rw [Category.id_comp, ← F.map_comp, Subsingleton.elim (a i ≫ f) (a j)] }
  haveI (n : ℕ) : IsIso (η.app n) := allMapsIso F hF _
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  let M := (Functor.const ℕ).obj (F.obj 0)
  have hc : IsIso (colimit.ι M 0) := by
    let i := (colimit.isColimit M).coconePointUniqueUpToIso (isColimitConstCocone ℕ (F.obj 0))
    have hi : colimit.ι M 0 ≫ i.hom = 𝟙 _ := by simp [i, M, constCocone]
    haveI : IsIso (colimit.ι M 0 ≫ i.hom) := hi.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ i.hom
  have hw : η.app 0 ≫ colimit.ι F 0 = colimit.ι M 0 ≫ colimMap η :=
    (ι_colimMap η 0).symm
  haveI : IsIso (η.app 0 ≫ colimit.ι F 0) := hw.symm ▸ inferInstance
  haveI : IsIso (colimit.ι F 0) := IsIso.of_isIso_comp_left (η.app 0) _
  have hg : colimit.ι F 0 ≫ (Functor.Final.colimitIso T D).hom = colimit.ι D N :=
    Functor.Final.ι_colimitIso_hom T D 0
  have hi : IsIso ((Functor.Final.colimitIso T D).hom) := Iso.isIso_hom _
  exact hg ▸ CategoryTheory.IsIso.comp_isIso' (by assumption : IsIso (colimit.ι F 0)) hi


section StageComparison

set_option backward.isDefEq.respectTransparency false

open Absolute.Specs (cubeSphere representative reducedIntegralHomology)
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow homologyMapOf)

private theorem levelStepEquiv_mk (C : Spectrum.{u}) (hC : IsOmegaSpectrum C)
    (n d : ℕ) (g : CubicalLoop d (C.stage n)) :
    levelStepEquiv C hC n d (Quotient.mk _ g) =
      Quotient.mk _ (mapLoop (C.structureMap n) (suspendLoop g)) := rfl

private theorem comparison_of_homeomorph (d : ℕ) (X : BasedCW.{u}) (Y : BasedSpace.{u})
    (f : X.toBasedSpace ≃ₜ Y) (hf : f X.point = Y.point)
    (hY : ConnectedThrough Y (d + 1)) :
    ∃ e : HomotopyGroup.Pi (d + 2) Y Y.point ≃*
        Multiplicative ((reducedIntegralHomology ((d + 2 : ℕ) : ℤ)).obj Y.space),
      ∀ g : CubicalLoop (d + 2) Y,
        e (Quotient.mk _ g) = Multiplicative.ofAdd
          (homologyMapOf ℤ (representative (by omega) g) ((d + 2 : ℕ) : ℤ)
            (Absolute.orientation.{u} d 1)) := by
  let f' : BasedMap Y X.toBasedSpace :=
    homeomorphMap f.symm (f.symm_apply_eq.mpr hf.symm)
  have hn := P202.Topology.homeomorph_weakHomotopyEquivalence f.symm
  let p := piMap f' d
  have hp : Function.Bijective p :=
    basedPiMap_bijective_of_weakEquivalence f' hn (d + 2)
  obtain ⟨e, he⟩ := (Absolute.comparison d X
    (JointGeometry.RelativeExcision.SuspensionPairs.connectedThrough_of_homeomorph f hf hY)).2
  let F := reducedIntegralHomology.{u} ((d + 2 : ℕ) : ℤ)
  let J := F.mapIso (TopCat.isoOfHomeo f)
  refine ⟨(MulEquiv.ofBijective p hp).trans
    (e.trans (AddEquiv.toMultiplicative J.toLinearEquiv.toAddEquiv)), fun g => ?_⟩
  change Multiplicative.ofAdd (J.hom (Multiplicative.toAdd
    (e (Quotient.mk _ (mapLoop f' g))))) = _
  rw [he]
  apply congrArg Multiplicative.ofAdd
  have h : (representative (by omega) (mapLoop f' g) |> basedArrow) ≫
      (TopCat.isoOfHomeo f).hom = basedArrow (representative (by omega) g) := by
    ext z
    refine Quotient.inductionOn z fun w => ?_
    exact f.apply_symm_apply (g w.down)
  change (F.map (basedArrow (representative (by omega) (mapLoop f' g))) ≫ J.hom)
    (Absolute.orientation.{u} d 1) = _
  rw [show J.hom = F.map (TopCat.isoOfHomeo f).hom from rfl, ← F.map_comp, h]

private theorem firstDegree_from_tail (C : Spectrum.{u}) (hCW : HasCWStructure C)
    (hΩ : IsOmegaSpectrum C) (k : ℤ)
    (h : ∀ j : ℤ, j < k → Subsingleton (stablePi C j))
    (htail : ∀ n ≥ tailStart k,
      IsIso ((reducedHomologyDiagram ℤ C k).map (homOfLE (Nat.le_succ n)))) :
    Nonempty (stablePi C k ≃+ StableChains.Specs.integralHomology C k) := by
  let N := tailStart k
  let d := excessDegree k
  have hd : k + (N : ℤ) = ((d + 2 : ℕ) : ℤ) := by
    simpa only [Nat.add_zero] using tail_degree k 0
  rcases hCW with ⟨X, f, hf, _⟩
  obtain ⟨e, _⟩ := comparison_of_homeomorph d (X N) (C.stage N) (f N) (hf N)
    (connectedStage C hΩ h N (d + 1) (by omega))
  have hs := levelStableEquivHigh C hΩ N d
  rw [show (d : ℤ) + 2 - (N : ℤ) = k by omega] at hs
  let D := reducedHomologyDiagram ℤ C k
  haveI : IsIso (colimit.ι D N) := colimitLeg_isIso_onTail D N htail
  have st : Additive (HomotopyGroup.Pi (d + 2) (C.stage N) (C.stage N).point) ≃+ D.obj N := by
    change _ ≃+ (reducedIntegralHomology (k + N)).obj (C.stage N).space
    rw [hd]
    exact
      { toEquiv := e.toEquiv
        map_add' := e.map_mul }
  exact ⟨hs.symm.trans (st.trans
    ((asIso (colimit.ι D N)).toLinearEquiv.toAddEquiv.trans
      (reducedHomologyColimitIso ℤ C k).symm.toLinearEquiv.toAddEquiv))⟩

end StageComparison


section CubicalCW

set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
local instance (P : Prop) : Decidable P := Classical.propDecidable P
open Absolute.Specs (cubeSphere)
open KTheoryFoundations.RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (collapseSetoid quotientProjection)
open P202Specs.CellularChains (referenceDiskPair)
open private referenceCubeIso quotientPairFunctor ambientFunctor
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz

private theorem cubeSphere_t2 (d : ℕ) (hd : 0 < d) : T2Space (cubeSphere.{u} d) := by
  let b : ↥(sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp⟩
  let e := (TopCat.homeoOfIso
    ((quotientPairFunctor ⋙ ambientFunctor).mapIso (referenceCubeIso.{u} d))).symm.trans
      (P202.Homology.CellularDegrees.Geometry.referenceDiskQuotientSphereHomeomorph d b)
  exact e.isEmbedding.t2Space

private def ballCube (d : ℕ) : closedBall (0 : Fin d → ℝ) 1 ≃ₜ (Fin d → I) where
  toFun x i := ⟨(x.val i + 1) / 2, by
    have hi := (dist_pi_le_iff zero_le_one).mp x.property i
    change dist (x.val i) 0 ≤ 1 at hi
    rw [Real.dist_eq, sub_zero, abs_le] at hi
    constructor <;> linarith [hi.1, hi.2]⟩
  invFun x := ⟨fun i => 2 * (x i : ℝ) - 1, by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    have hx := (x i).property
    change dist (2 * (x i : ℝ) - 1) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_le]
    constructor <;> linarith [hx.1, hx.2]⟩
  left_inv x := by ext i; change 2 * ((x.val i + 1) / 2) - 1 = x.val i; ring
  right_inv x := by ext i; change (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ); ring
  continuous_toFun := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_subtype_val).add continuous_const |>.div_const 2).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const).subtype_mk _

private theorem ballCube_boundary {d : ℕ} (x : closedBall (0 : Fin d → ℝ) 1) :
    ballCube d x ∈ Cube.boundary (Fin d) ↔ x.val ∈ sphere (0 : Fin d → ℝ) 1 := by
  change (∃ i, ballCube d x i = 0 ∨ ballCube d x i = 1) ↔ dist x.val 0 = 1
  rw [dist_pi_eq_iff (by norm_num : (0 : ℝ) < 1)]
  refine ⟨fun ⟨i, hi⟩ => ⟨⟨i, ?_⟩, fun j => (dist_pi_le_iff zero_le_one).mp x.property j⟩,
    fun ⟨⟨i, hi⟩, _⟩ => ⟨i, ?_⟩⟩
  · change dist (x.val i) 0 = 1
    rw [Real.dist_eq, sub_zero, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    rcases hi with hi | hi
    · right
      have h := congrArg Subtype.val hi
      change (x.val i + 1) / 2 = 0 at h
      linarith
    · left
      have h := congrArg Subtype.val hi
      change (x.val i + 1) / 2 = 1 at h
      linarith
  · change dist (x.val i) 0 = 1 at hi
    rw [Real.dist_eq, sub_zero, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hi
    rcases hi with hi | hi
    · right
      apply Subtype.ext
      change (x.val i + 1) / 2 = 1
      linarith
    · left
      apply Subtype.ext
      change (x.val i + 1) / 2 = 0
      linarith

private def diskQ (d : ℕ) : C(closedBall (0 : Fin d → ℝ) 1, cubeSphere.{u} d) :=
  ⟨fun x => cubeProjection d (ballCube d x),
    (quotientProjection (cubePair d)).hom.continuous.comp
      (continuous_uliftUp.comp (ballCube d).continuous)⟩

private theorem diskQ_point {d : ℕ} (hd : 0 < d) (x : closedBall (0 : Fin d → ℝ) 1) :
    diskQ.{u} d x = (cubeSphere.{u} d).point ↔ x.val ∈ sphere (0 : Fin d → ℝ) 1 := by
  rw [← ballCube_boundary]
  constructor
  · intro h
    have hr := Quotient.exact h
    change (ULift.up (ballCube d x) : (cubePair.{u} d).space) = ULift.up (fun _ => 0) ∨
      (ballCube d x ∈ Cube.boundary (Fin d) ∧ _) at hr
    rcases hr with h | h
    · have hz : ballCube d x = fun _ => 0 := ULift.up.inj h
      rw [hz]
      exact ⟨⟨0, hd⟩, Or.inl rfl⟩
    · exact h.1
  · exact cubeProjection_boundary hd

private theorem diskQ_isQuotientMap (d : ℕ) : IsQuotientMap (diskQ.{u} d) := by
  have h : IsQuotientMap
      (Quotient.mk (collapseSetoid (cubePair.{u} d))) := isQuotientMap_quot_mk
  exact h.comp ((ballCube d).trans Homeomorph.ulift.symm).isQuotientMap

private def ballQHomeo (d : ℕ) (hd : 0 < d) :
    ball (0 : Fin d → ℝ) 1 ≃ₜ {x : cubeSphere.{u} d // x ≠ (cubeSphere.{u} d).point} := by
  let q := diskQ.{u} d
  let W : Set (cubeSphere.{u} d) := {(cubeSphere.{u} d).point}ᶜ
  letI := cubeSphere_t2.{u} d hd
  have hW : IsOpen W := isClosed_singleton.isOpen_compl
  let e : ball (0 : Fin d → ℝ) 1 ≃ₜ q ⁻¹' W :=
    { toFun x := ⟨⟨x.val, ball_subset_closedBall x.property⟩, by
        exact fun hx => (ne_of_lt x.property) ((diskQ_point hd _).mp hx)⟩
      invFun x := ⟨x.val.val, lt_of_le_of_ne x.val.property
        (fun hx => x.property ((diskQ_point hd x.val).mpr hx))⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.subtype_mk (fun x : ball (0 : Fin d → ℝ) 1 =>
          ball_subset_closedBall x.property)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  let Q := W.restrictPreimage q
  have hQ : IsQuotientMap Q := (diskQ_isQuotientMap d).restrictPreimage_isOpen hW
  have hi : Function.Injective Q := by
    intro x y hxy
    have h' : q x.val = q y.val := congrArg Subtype.val hxy
    have hrel := Quotient.exact h'
    change _ = _ ∨ (ballCube d x.val ∈ Cube.boundary (Fin d) ∧ _) at hrel
    rcases hrel with h | h
    · exact Subtype.ext ((ballCube d).injective (ULift.up.inj h))
    · exact False.elim (x.property ((diskQ_point hd x.val).mpr ((ballCube_boundary _).mp h.1)))
  exact e.trans (((isHomeomorph_iff_isQuotientMap_injective).2 ⟨hQ, hi⟩).homeomorph)


private def topCellChart (d : ℕ) (hd : 0 < d) :
    PartialEquiv (Fin d → ℝ) (cubeSphere.{u} d) where
  toFun x := if h : x ∈ closedBall 0 1 then diskQ d ⟨x, h⟩ else (cubeSphere d).point
  invFun y := if h : y ≠ (cubeSphere d).point then (ballQHomeo d hd).symm ⟨y, h⟩ else 0
  source := ball 0 1
  target := {(cubeSphere d).point}ᶜ
  map_source' := by
    intro x hx
    rw [dite_eq_left (ball_subset_closedBall hx)]
    exact ((ballQHomeo d hd) ⟨x, hx⟩).property
  map_target' := by
    intro y hy
    change y ≠ (cubeSphere.{u} d).point at hy
    rw [dite_eq_left hy]
    exact ((ballQHomeo d hd).symm ⟨y, hy⟩).property
  left_inv' := by
    intro x hx
    rw [dite_eq_left (ball_subset_closedBall hx)]
    have h := ((ballQHomeo d hd) ⟨x, hx⟩).property
    change diskQ d ⟨x, ball_subset_closedBall hx⟩ ≠ _ at h
    rw [dite_eq_left h]
    exact congrArg Subtype.val ((ballQHomeo d hd).symm_apply_apply ⟨x, hx⟩)
  right_inv' := by
    intro y hy
    change y ≠ (cubeSphere.{u} d).point at hy
    rw [dite_eq_left hy, dite_eq_left (ball_subset_closedBall
      ((ballQHomeo d hd).symm ⟨y, hy⟩).property)]
    exact congrArg Subtype.val ((ballQHomeo d hd).apply_symm_apply ⟨y, hy⟩)

private theorem topCellChart_closed (d : ℕ) (hd : 0 < d)
    (x : closedBall (0 : Fin d → ℝ) 1) : topCellChart.{u} d hd x.val = diskQ d x := by
  change (if h : x.val ∈ closedBall 0 1 then diskQ d ⟨x.val, h⟩ else _) = _
  rw [dite_eq_left x.property]

private abbrev CubeCell (d n : ℕ) := ULift.{u} (PLift (n = 0 ∨ n = d))

private def cubeChart {d : ℕ} (hd : 0 < d) (n : ℕ) (i : CubeCell.{u} d n) :
    PartialEquiv (Fin n → ℝ) (cubeSphere.{u} d) :=
  if h : n = 0 then PartialEquiv.single 0 (cubeSphere d).point
  else (i.down.down.resolve_left h).symm ▸ topCellChart d hd

private theorem zeroChart (d : ℕ) (hd : 0 < d) (i : CubeCell.{u} d 0) :
    cubeChart hd 0 i = PartialEquiv.single 0 (cubeSphere.{u} d).point := by
  simp [cubeChart]

private theorem topChart (d : ℕ) (hd : 0 < d) (i : CubeCell.{u} d d) :
    cubeChart hd d i = topCellChart.{u} d hd := by
  simp [cubeChart, Nat.ne_of_gt hd]

@[instance_reducible] private def cubeCWStructure (d : ℕ) (hd : 0 < d) : CWComplex (univ : Set (cubeSphere.{u} d)) := by
  refine CWComplex.mkFinite _ (CubeCell.{u} d) (cubeChart hd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop d] with n hn
    exact ⟨fun i => i.down.down.elim (by omega) (by omega)⟩
  · intro n
    infer_instance
  · intro n i
    rcases i.down.down with h | h <;> subst n
    · rw [zeroChart]
      exact eq_univ_of_forall (fun x => Subsingleton.elim x 0) |>.trans
        (eq_univ_of_forall (fun x => by rw [Subsingleton.elim x 0]; simp)).symm
    · rw [topChart]
      rfl
  · intro n i
    rcases i.down.down with h | h <;> subst n
    · rw [zeroChart]
      exact continuous_const.continuousOn
    · rw [topChart, continuousOn_iff_continuous_domRestrict]
      exact (diskQ.{u} d).continuous.congr (fun x => (topCellChart_closed d hd x).symm)
  · intro n i
    rcases i.down.down with h | h <;> subst n
    · rw [zeroChart]
      exact continuous_const.continuousOn
    · rw [topChart]
      change ContinuousOn _ ({(cubeSphere.{u} d).point}ᶜ)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (ballQHomeo.{u} d hd).symm.continuous).congr
        (fun x => by change _ = if h : x.val ≠ (cubeSphere.{u} d).point then _ else _
                     rw [dite_eq_left x.property]; rfl)
  · rintro ⟨n, i⟩ _ ⟨m, j⟩ _ h
    rcases i.down.down with hn | hn <;> subst n <;> rcases j.down.down with hm | hm <;> subst m
    · exact (h (congrArg (Sigma.mk 0) (Subsingleton.elim i j))).elim
    · change Disjoint (cubeChart hd 0 i '' ball 0 1) (cubeChart hd d j '' ball 0 1)
      rw [zeroChart, topChart]
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨x, _, rfl⟩ ⟨y, hy, hh⟩
      exact (topCellChart.{u} d hd).map_source' hy hh
    · change Disjoint (cubeChart hd d i '' ball 0 1) (cubeChart hd 0 j '' ball 0 1)
      rw [topChart, zeroChart, disjoint_comm]
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨x, _, rfl⟩ ⟨y, hy, hh⟩
      exact (topCellChart.{u} d hd).map_source' hy hh
    · exact (h (congrArg (Sigma.mk d) (Subsingleton.elim i j))).elim
  · intro n i x hx
    rcases i.down.down with h | h <;> subst n
    · rw [sphere_eq_empty_of_subsingleton one_ne_zero] at hx
      exact hx.elim
    · rw [topChart, topCellChart_closed d hd ⟨x, sphere_subset_closedBall hx⟩,
        (diskQ_point hd _).mpr hx]
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hd, mem_iUnion.mpr
        ⟨⟨⟨Or.inl rfl⟩⟩, 0, by simp, rfl⟩⟩⟩
  · apply eq_univ_of_forall
    intro z
    obtain ⟨x, rfl⟩ := (diskQ_isQuotientMap.{u} d).surjective z
    refine mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨⟨Or.inr rfl⟩⟩, ⟨x.val, x.property, ?_⟩⟩⟩
    rw [topChart, topCellChart_closed d hd x]

private def cubeBasedCW (d : ℕ) (hd : 0 < d) : BasedCW.{u} where
  toBasedSpace := cubeSphere d
  hausdorff := cubeSphere_t2 d hd
  cells := cubeCWStructure d hd
  pointCell := by
    let i : CubeCell.{u} d 0 := ⟨⟨Or.inl rfl⟩⟩
    refine ⟨i, ?_⟩
    change (cubeSphere.{u} d).point ∈ cubeChart hd 0 i '' ball 0 1
    rw [zeroChart]
    exact ⟨0, by simp, rfl⟩

end CubicalCW


section CycleComparison
open Absolute.Specs (reducedIntegralHomology)

set_option backward.isDefEq.respectTransparency false

open HomologicalComplex
open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.Homology.Specs (reducedChains reducedH)
open private stagePrism_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains

private def suspensionSpectrumMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    suspensionSpectrum X ⟶ suspensionSpectrum Y where
  level := Nat.rec (motive := fun n =>
    BasedMap ((suspensionSpectrum X).stage n) ((suspensionSpectrum Y).stage n))
    f (fun _ g => suspMap g)
  commute _ _ _ := rfl

private theorem suspension_prism_natural {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℤ) :
    ((reducedChains ℤ).map (basedArrow f)).f d ≫ prism ℤ (BasedMap.id (suspension Y)) d =
      prism ℤ (BasedMap.id (suspension X)) d ≫
        ((reducedChains ℤ).map (basedArrow (suspMap f))).f (d + 1) := by
  exact stagePrism_natural ℤ (suspensionSpectrumMap f) 0 d (d + 1)

private abbrev IntegralChains := JointGeometry.StableChains.Specs.Chains.{u, 0} ℤ

private theorem cycle_maps_to_cycle {K L : IntegralChains.{u}} (f : K ⟶ L)
    {i j : ℤ} {z : K.X i} (hz : K.d i j z = 0) : L.d i j (f.f i z) = 0 := by
  simpa only [ModuleCat.comp_apply, hz, map_zero] using ConcreteCategory.congr_hom (f.comm i j) z

private theorem cycle_inclusion {K : IntegralChains.{u}} {i j : ℤ}
    (hj : (ComplexShape.down ℤ).next i = j) (z : K.X i) (hz : K.d i j z = 0) :
    K.iCycles i (K.cyclesMk z j hj hz) = z :=
  K.i_cyclesMk z j hj hz

private theorem map_cycle_class {K L : IntegralChains.{u}} (f : K ⟶ L) {i j : ℤ}
    (hj : (ComplexShape.down ℤ).next i = j) (z : K.X i) (hz : K.d i j z = 0) :
    homologyMap f i (K.homologyπ i (K.cyclesMk z j hj hz)) =
      L.homologyπ i (L.cyclesMk (f.f i z) j hj (cycle_maps_to_cycle f hz)) := by
  change (K.homologyπ i ≫ homologyMap f i) (K.cyclesMk z j hj hz) = _
  rw [homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
  change (cyclesMap f i ≫ L.iCycles i) (K.cyclesMk z j hj hz) = _
  rw [cyclesMap_i, ModuleCat.comp_apply, cycle_inclusion, cycle_inclusion]

private theorem realizedSuspension_of_homeomorph {X : BasedSpace.{u}} (Y : BasedCW.{u})
    (f : X ≃ₜ Y.toBasedSpace) (hf : f X.point = Y.point)
    (cw : Specs.integralCwSuspensionIso.{u}) (d : ℤ) :
    ∃ r : reducedH ℤ X.space d ≅ reducedH ℤ (suspension X).space (d + 1), Realizes ℤ r.hom := by
  obtain ⟨s, hs⟩ := cw Y d
  let fs := JointGeometry.RelativeExcision.SuspensionPairs.suspensionHomeomorph f hf
  let A := (reducedIntegralHomology.{u} d).mapIso (TopCat.isoOfHomeo f)
  let B := (reducedIntegralHomology.{u} (d + 1)).mapIso (TopCat.isoOfHomeo fs)
  let r := A ≪≫ s ≪≫ B.symm
  refine ⟨r, fun z hz => ?_⟩
  let P := (reducedChains ℤ).map (basedArrow (homeomorphMap f hf))
  let Q := (reducedChains ℤ).map (basedArrow (suspMap (homeomorphMap f hf)))
  haveI : IsIso Q := (reducedChains ℤ).map_isIso (TopCat.isoOfHomeo fs).hom
  let w := prism ℤ (BasedMap.id (suspension X)) d z
  have he : prism ℤ (BasedMap.id (suspension Y.toBasedSpace)) d (P.f d z) = Q.f (d + 1) w :=
    ConcreteCategory.congr_hom (suspension_prism_natural (homeomorphMap f hf) d) z
  obtain ⟨hsz, hsz'⟩ := hs (P.f d z) (cycle_maps_to_cycle P hz)
  have hw : (chain ℤ (suspension X)).d (d + 1) d w = 0 := by
    apply (ConcreteCategory.isIso_iff_bijective (Q.f d)).mp inferInstance |>.1
    have hq := ConcreteCategory.congr_hom (Q.comm (d + 1) d).symm w
    change Q.f d ((chain ℤ (suspension X)).d (d + 1) d w) =
      (chain ℤ (suspension Y.toBasedSpace)).d (d + 1) d (Q.f (d + 1) w) at hq
    rw [hq, ← he, hsz, map_zero]
  refine ⟨hw, ?_⟩
  apply B.toLinearEquiv.injective
  change B.hom (r.hom (classOf ℤ d z hz)) =
    homologyMap Q (d + 1) ((chain ℤ (suspension X)).homologyπ (d + 1)
      ((chain ℤ (suspension X)).cyclesMk w d (by simp) hw))
  have hcomp : r.hom ≫ B.hom = A.hom ≫ s.hom := by simp [r]
  rw [← ModuleCat.comp_apply, hcomp, ModuleCat.comp_apply]
  change s.hom (homologyMap P d _) = _
  rw [map_cycle_class, map_cycle_class]
  change s.hom (classOf ℤ d (P.f d z) (cycle_maps_to_cycle P hz)) = _
  rw [hsz']
  congr 1
  apply (ModuleCat.mono_iff_injective ((chain ℤ (suspension Y.toBasedSpace)).iCycles (d + 1))).mp
    inferInstance
  rw [cycle_inclusion, cycle_inclusion]
  exact he

end CycleComparison



section Regrading

set_option backward.isDefEq.respectTransparency false

open HomologicalComplex
open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.Homology.Specs (reducedChains reducedH)
open JointGeometry.StableChains (stageHomologyIso)
open JointGeometry.StableChains.Specs (chainsDiagram stageChains stageTransition)

private theorem shortComplexIso_cycles {K L : IntegralChains.{u}} (i j k i' j' k' : ℤ)
    (hi : (ComplexShape.down ℤ).prev j = i) (hk : (ComplexShape.down ℤ).next j = k)
    (hi' : (ComplexShape.down ℤ).prev j' = i') (hk' : (ComplexShape.down ℤ).next j' = k')
    (S : K.sc' i j k ≅ L.sc' i' j' k') :
    ∃ c : K.cycles j ⟶ L.cycles j',
      c ≫ L.iCycles j' = K.iCycles j ≫ S.hom.τ₂ ∧
      c ≫ L.homologyπ j' =
        K.homologyπ j ≫ ((K.homologyIsoSc' i j k hi hk) ≪≫
          ShortComplex.homologyMapIso S ≪≫ (L.homologyIsoSc' i' j' k' hi' hk').symm).hom := by
  let a := K.cyclesIsoSc' i j k hi hk
  let b := L.cyclesIsoSc' i' j' k' hi' hk'
  refine ⟨a.hom ≫ ShortComplex.cyclesMap S.hom ≫ b.inv, ?_, ?_⟩
  · simp only [Category.assoc, cyclesIsoSc'_inv_iCycles, ShortComplex.cyclesMap_i,
      cyclesIsoSc'_hom_iCycles_assoc, a, b]
  · simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom,
      π_homologyIsoSc'_hom_assoc, π_homologyIsoSc'_inv, ShortComplex.homologyπ_naturality_assoc,
      a, b]

private theorem regraded_cycles (C : Spectrum.{u}) (n : ℕ) (k : ℤ) :
    ∃ c : ((chainsDiagram ℤ C).obj n).cycles k ⟶ (stageChains ℤ C n).cycles (k + n),
      c ≫ (stageChains ℤ C n).iCycles (k + n) = ((chainsDiagram ℤ C).obj n).iCycles k ∧
      c ≫ (stageChains ℤ C n).homologyπ (k + n) =
        ((chainsDiagram ℤ C).obj n).homologyπ k ≫ (stageHomologyIso ℤ C n k).hom := by
  unfold stageHomologyIso
  obtain ⟨c, h₁, h₂⟩ := shortComplexIso_cycles _ _ _ _ _ _ _ _ _ _ _
  refine ⟨c, ?_, h₂⟩
  trans ((chainsDiagram ℤ C).obj n).iCycles k ≫ 𝟙 _
  · exact h₁
  · exact Category.comp_id _

private theorem diagram_step (hstage : Specs.integralStageComparison.{u})
    (C : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (s : reducedH ℤ (C.stage n).space (k + n) ⟶
      reducedH ℤ (suspension (C.stage n)).space ((k + n) + 1))
    (hs : Realizes ℤ s) :
    (reducedHomologyDiagram ℤ C k).map (homOfLE (Nat.le_succ n)) ≫
      eqToHom (congrArg (reducedH ℤ (C.stage (n + 1)).space)
        (show k + ((n + 1 : ℕ) : ℤ) = (k + n) + 1 by omega)) =
      s ≫ homologyMapOf ℤ (C.structureMap n) ((k + n) + 1) := by
  let d := k + (n : ℤ)
  let K := stageChains ℤ C n
  let L := stageChains ℤ C (n + 1)
  let a := k + ((n + 1 : ℕ) : ℤ)
  have ha : a = d + 1 := by unfold a d; omega
  let F := (reducedChains ℤ).map (basedArrow (C.structureMap n))
  let J := stageHomologyIso ℤ C n k
  let J' := stageHomologyIso ℤ C (n + 1) k
  let A := (chainsDiagram ℤ C).obj n
  let B := (chainsDiagram ℤ C).obj (n + 1)
  let τ : A ⟶ B := stageTransition ℤ C n
  unfold reducedHomologyDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  let tr : L.homology a ⟶ L.homology (d + 1) :=
    eqToHom (congrArg (fun j => L.homology j) ha)
  change J.inv ≫ homologyMap τ k ≫ J'.hom ≫ tr = _
  rw [← Category.assoc, ← Category.assoc]
  apply (cancel_epi J.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply (cancel_epi (A.homologyπ k)).mp
  obtain ⟨c, ci, cp⟩ := regraded_cycles C n k
  obtain ⟨c', ci', cp'⟩ := regraded_cycles C (n + 1) k
  change (_ ≫ homologyMap τ k ≫ J'.hom ≫ tr) =
    _ ≫ J.hom ≫ s ≫ homologyMap F (d + 1)
  change c ≫ K.iCycles d = A.iCycles k at ci
  change c' ≫ L.iCycles a = B.iCycles k at ci'
  change c ≫ K.homologyπ d = A.homologyπ k ≫ J.hom at cp
  change c' ≫ L.homologyπ a = B.homologyπ k ≫ J'.hom at cp'
  rw [homologyπ_naturality_assoc, ← reassoc_of% cp', ← reassoc_of% cp]
  apply ConcreteCategory.hom_ext
  intro x
  let z : K.X d := A.iCycles k x
  have hz : K.d d (d - 1) z = 0 := by
    have h₀ := ConcreteCategory.congr_hom ci x
    change K.iCycles d (c x) = z at h₀
    rw [← h₀, ← ModuleCat.comp_apply, K.iCycles_d]
    rfl
  have hcz : c x = K.cyclesMk z (d - 1) (by simp) hz := by
    apply (ModuleCat.mono_iff_injective (K.iCycles d)).mp inferInstance
    rw [cycle_inclusion]
    exact ConcreteCategory.congr_hom ci x
  obtain ⟨hw, hsx⟩ := hs z hz
  let w := prism ℤ (BasedMap.id (suspension (C.stage n))) d z
  let y := c' (cyclesMap τ k x)
  let tx {i j : ℤ} (e : i = j) : L.X i ⟶ L.X j :=
    eqToHom (congrArg (fun k => L.X k) e)
  let tc {i j : ℤ} (e : i = j) : L.cycles i ⟶ L.cycles j :=
    eqToHom (congrArg (fun k => L.cycles k) e)
  let th {i j : ℤ} (e : i = j) : L.homology i ⟶ L.homology j :=
    eqToHom (congrArg (fun k => L.homology k) e)
  have hy : tx ha (L.iCycles a y) = F.f (d + 1) w := by
    have hi := ConcreteCategory.congr_hom ci' (cyclesMap τ k x)
    have hc := ConcreteCategory.congr_hom (cyclesMap_i τ k) x
    have h := ConcreteCategory.congr_hom (hstage C n k s hs) z
    change L.iCycles a y = B.iCycles k (cyclesMap τ k x) at hi
    change B.iCycles k (cyclesMap τ k x) = τ.f k z at hc
    change F.f (d + 1) w = tx ha (τ.f k z) at h
    exact (congrArg (fun z => tx ha z) (hi.trans hc)).trans h.symm
  have htransport {i j : ℤ} (e : i = j) (η : L.cycles i) :
      th e (L.homologyπ i η) = L.homologyπ j (tc e η) := by
    subst j
    simp [th, tc]
  have hy' {i j : ℤ} (e : i = j) (η : L.cycles i) :
      L.iCycles j (tc e η) = tx e (L.iCycles i η) := by
    subst j
    simp [tc, tx]
  change tr (L.homologyπ a y) =
    homologyMap F (d + 1) (s (K.homologyπ d (c x)))
  rw [hcz, show s (K.homologyπ d (K.cyclesMk z (d - 1) (by simp) hz)) =
    (chain ℤ (suspension (C.stage n))).homologyπ (d + 1)
      ((chain ℤ (suspension (C.stage n))).cyclesMk w d (by simp) hw) from hsx]
  rw [show tr = th ha from rfl,
    htransport ha y, map_cycle_class]
  congr 1
  apply (ModuleCat.mono_iff_injective (L.iCycles (d + 1))).mp inferInstance
  rw [hy' ha y, cycle_inclusion]
  exact hy

end Regrading

section Assembly

set_option backward.isDefEq.respectTransparency false

open Absolute.Specs (cubeSphere reducedIntegralHomology)
open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.Homology.Specs (reducedH)

/-- The integral homology of a CW Ω-spectrum vanishes below its first
possible nontrivial homotopy group and agrees with it in that degree. -/
theorem omegaHurewicz : Specs.omegaHurewicz.{u} := by
  intro cw hnat _hpost hstage C hCW hΩ k h
  refine ⟨integralHomology_isZero_below C hCW hΩ k h, ?_⟩
  apply firstDegree_from_tail C hCW hΩ k h
  intro n hn
  let d := (k + (n : ℤ) - 2).toNat
  have hge : 2 ≤ k + (n : ℤ) := by unfold tailStart at hn; omega
  have hd : k + (n : ℤ) = ((d + 2 : ℕ) : ℤ) := by unfold d; omega
  have hx := connectedStage C hΩ h n (d + 1) (by omega)
  have hy := connectedStage C hΩ h (n + 1) ((d + 1) + 1) (by omega)
  rcases hCW with ⟨X, f, hf, _⟩
  obtain ⟨eX, heX⟩ := comparison_of_homeomorph d (X n) (C.stage n) (f n) (hf n) hx
  obtain ⟨eY, heY⟩ := comparison_of_homeomorph (d + 1) (X (n + 1)) (C.stage (n + 1))
    (f (n + 1)) (hf (n + 1)) hy
  obtain ⟨r, hr⟩ := cw (cubeBasedCW.{u} (d + 2) (by omega)) (d + 2 : ℕ)
  obtain ⟨s, hs⟩ := realizedSuspension_of_homeomorph (X n) (f n).symm
    ((f n).symm_apply_eq.mpr (hf n).symm) cw (d + 2 : ℕ)
  have hstep := transition_isIso (d + 2) (by omega) (C.structureMap n)
    (levelStepEquiv C hΩ n (d + 2)) (levelStepEquiv_mk C hΩ n (d + 2))
    (Absolute.orientation d) (Absolute.orientation (d + 1))
    eX.toEquiv eY.toEquiv heX heY s r hs hr hnat
  have H : ∃ S : reducedH ℤ (C.stage n).space (k + n) ≅
      reducedH ℤ (suspension (C.stage n)).space ((k + n) + 1),
      Realizes ℤ S.hom ∧ IsIso (S.hom ≫ homologyMapOf ℤ (C.structureMap n) ((k + n) + 1)) := by
    rw [hd]
    exact ⟨s, hs, hstep⟩
  obtain ⟨S, hS, hiso⟩ := H
  have hi := diagram_step hstage C n k S.hom hS
  let i := eqToHom (congrArg (reducedH ℤ (C.stage (n + 1)).space)
    (show k + ((n + 1 : ℕ) : ℤ) = (k + n) + 1 by omega))
  haveI : IsIso i := by dsimp [i]; infer_instance
  haveI : IsIso ((reducedHomologyDiagram ℤ C k).map (homOfLE (Nat.le_succ n)) ≫ i) :=
    hi.symm ▸ hiso
  exact IsIso.of_isIso_comp_right _ i

end Assembly

end JointGeometry.StableHurewicz.Omega
