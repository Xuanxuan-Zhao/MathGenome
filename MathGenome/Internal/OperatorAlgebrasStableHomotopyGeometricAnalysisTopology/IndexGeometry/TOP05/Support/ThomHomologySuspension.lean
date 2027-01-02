import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped OnePoint unitInterval
open Topology TopologicalSpace JointGeometry.Spectra.Specs JointTopology.Bundles
namespace IndexGeometry.TOP05.ThomHomologySuspension
open ThomHomologySpec ThomLevels
open private lineCoord lineCoord_mono lineCoord_surj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open private compactlyGenerated_prod_compact continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private abbrev S := OnePoint (Frames.Std ℂ 1)
private abbrev J' := Set.Ioo (0 : I) 1
private def coord : J' ≃ ℝ :=
  Equiv.ofBijective lineCoord ⟨lineCoord_mono.injective, lineCoord_surj⟩

private def finitePt (t u : I) : S :=
  OnePoint.some (fun _ => ⟨chart t, chart u⟩)

private theorem cover (s : S) :
    s = ∞ ∨ ∃ t u : J', s = finitePt t u := by
  induction s using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe v =>
    obtain ⟨t,ht⟩ := coord.surjective (v 0).re
    obtain ⟨u,hu⟩ := coord.surjective (v 0).im
    refine Or.inr ⟨t,u,congrArg OnePoint.some ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact Complex.ext ht.symm hu.symm

private def nested (X : BasedSpace.{0}) (z : (I × I) × X) :=
  suspMk _ z.1.1 (suspMk X z.1.2 z.2)

private theorem nestedCont (X : BasedSpace.{0}) : Continuous (nested X) :=
  (continuous_suspMk _).comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_suspMk X).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private theorem boundary (X : BasedSpace.{0}) (t u : I) (y : X)
    (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) :
    nested X ((t,u),y) = (suspension (suspension X)).point :=
  suspMk_eq_point (h.imp_right fun h' => h'.imp_right fun h'' =>
    suspMk_eq_point (h''.imp_right Or.inl))

private theorem square :
    ∃ f : C(I × I, S), Function.Surjective f ∧
      (∀ t u, t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 → f (t,u) = ∞) ∧
      ∀ t u : J', f (t,u) = finitePt t u := by
  obtain ⟨g,hg,eg⟩ := complexLineFormula Unit
  let k := ((Homeomorph.prodUnique ℂ Unit).trans
    (Homeomorph.piUnique (fun _ : Fin 1 => ℂ)).symm).onePointCongr
  let b : compactify Unit := OnePoint.some ()
  let f : C(I × I, S) := ⟨fun z => k (g (nested (compactify Unit) (z,b))),
    k.continuous.comp (g.continuous.comp ((nestedCont _).comp
      (continuous_id.prodMk continuous_const)))⟩
  have bd (t u : I) (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) : f (t,u) = ∞ := by
    change k (g (nested _ ((t,u),b))) = _
    rw [boundary _ _ _ _ h,hg]
    rfl
  have mid (t u : J') : f (t,u) = finitePt t u := by
    change k (g (suspMk _ t.val (suspMk (compactify Unit) u.val (OnePoint.some ())))) = _
    rw [eg _ _ t.property.1.ne' t.property.2.ne u.property.1.ne' u.property.2.ne]
    rfl
  refine ⟨f,?_,bd,mid⟩
  intro s
  rcases cover s with rfl | ⟨t,u,rfl⟩
  · exact ⟨(0,0),bd _ _ (.inl rfl)⟩
  · exact ⟨(t,u),mid t u⟩

private def dropSquare (X : BasedSpace.{0}) (z : S × X) : suspension (suspension X) :=
  OnePoint.rec (C := fun _ : S => ↥(suspension (suspension X)))
    (suspension (suspension X)).point
    (fun v => nested X (((coord.symm (v 0).re).val,(coord.symm (v 0).im).val),z.2)) z.1

private theorem dropMid (X : BasedSpace.{0}) (t u : J') (y : X) :
    dropSquare X (finitePt t u,y) = nested X ((t,u),y) := by
  change nested X (((coord.symm (coord t)).val,(coord.symm (coord u)).val),y) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

private theorem dropCont (X : BasedSpace.{0}) : Continuous (dropSquare X) := by
  obtain ⟨f,sur,bd,mid⟩ := square
  have hp := f.continuous.isProperMap.prodMap (isProperMap_id (X := ↥X))
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (by
    rintro ⟨s,y⟩
    obtain ⟨z,rfl⟩ := sur s
    exact ⟨(z,y),rfl⟩)
  apply hq.continuous_iff.mpr
  apply (nestedCont X).congr
  rintro ⟨⟨t,u⟩,y⟩
  change nested X ((t,u),y) = dropSquare X (f (t,u),y)
  by_cases h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1
  · rw [boundary _ _ _ _ h,bd t u h]
    rfl
  push Not at h
  let a : J' := ⟨t,lt_of_le_of_ne bot_le h.1.symm,lt_of_le_of_ne le_top h.2.1⟩
  let b : J' := ⟨u,lt_of_le_of_ne bot_le h.2.2.1.symm,lt_of_le_of_ne le_top h.2.2.2⟩
  exact (dropMid X a b y).symm.trans
    (congrArg (fun s => dropSquare X (s,y)) (mid a b).symm)

private theorem liftCont (X Y : BasedSpace.{0}) (hc : IsCGWH Y) (f : C(S,X)) :
    Continuous (Y := Spaces.product X Y) (fun z : S × Y => (f z.1,z.2)) := by
  let : UCompactlyGeneratedSpace.{0} Y := hc.1
  let : UCompactlyGeneratedSpace.{0} (Y × S) := compactlyGenerated_prod_compact S
  suffices h : Continuous (Y := Spaces.product X Y) (fun z : Y × S => (f z.2,z.1)) from
    h.comp continuous_swap
  apply continuous_from_uCompactlyGeneratedSpace _
  intro K g
  exact continuous_to_kification (K := K) (A := ↥X × ↥Y)
    ⟨fun p => (f (g p).2,(g p).1),
      (f.continuous.comp (continuous_snd.comp g.continuous)).prodMk
        (continuous_fst.comp g.continuous)⟩

theorem collapse :
  ∀ (A : Utower) (R : ThomRingSpec.Ring A) (d : StructureMaps A),
  RankOneSpec.Stage A R d → ∀ (e : LineSpaces.CP ≃ₜ Sphere) (r : ℕ),
  ∃ q : C(LineSpaces.CP × A.level r, suspension (suspension (A.level r))),
    quotientChart e (A.level r) q ∧
    Continuous (Y := Spaces.product (A.level 1) (A.level r))
      (fun z : LineSpaces.CP × A.level r => (R.η 1 (e z.1), z.2)) ∧
    ∀ p y, d r (q (p,y)) =
      R.act (finCongr (Nat.add_comm 1 r)) (R.mul 1 r (R.η 1 (e p)) y) := by
  intro A R d stage e r
  let X := A.level r
  let q : C(LineSpaces.CP × X, suspension (suspension X)) :=
    ⟨fun z => dropSquare X (e z.1,z.2),
      (dropCont X).comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have evalQ (s : S) (y : X) : q (e.symm s,y) = dropSquare X (s,y) := by
    change dropSquare X (e (e.symm s),y) = _
    exact congrArg (fun w : S => dropSquare X (w,y)) (e.apply_symm_apply s)
  refine ⟨q,⟨fun y => evalQ ∞ y,?_,?_⟩,?_,?_⟩
  · intro p
    change dropSquare X (e p,X.point) = _
    rcases cover (e p) with h | ⟨t,u,h⟩
    · rw [h]; rfl
    rw [h,dropMid]
    exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inr (.inr rfl)))))
  · intro t u ht ht' hu hu' y
    rw [evalQ]
    exact dropMid X ⟨t,lt_of_le_of_ne bot_le ht.symm,lt_of_le_of_ne le_top ht'⟩
      ⟨u,lt_of_le_of_ne bot_le hu.symm,lt_of_le_of_ne le_top hu'⟩ y
  · exact (liftCont _ _ (A.cg r) (R.η 1).hom).comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  · intro p y
    change d r (dropSquare X (e p,y)) = _
    rcases cover (e p) with h | ⟨t,u,h⟩
    · rw [h]
      have hη : R.η 1 ∞ = A.pt 1 := (R.η 1).point_eq
      rw [hη,R.left]
      exact (d r).point_eq.trans (R.act (finCongr (Nat.add_comm 1 r))).point_eq.symm
    rw [h,dropMid]
    exact stage r t u t.property.1.ne' t.property.2.ne u.property.1.ne' u.property.2.ne y

end IndexGeometry.TOP05.ThomHomologySuspension
