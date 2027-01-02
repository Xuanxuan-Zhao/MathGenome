import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hurewicz
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact JointGeometry.StableExact.Specs
open JointTopology.Homotopy HDiskClass.Spec P202Specs.Topology
universe u
namespace IndexGeometry.TOP05
open SphereDegreeSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open private sphereStage_step_bijective sphereStageCW sphereStageCW_space
  sphereStageCW_connectivity sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

private theorem stageBij (i j : ℕ) (f : i ⟶ j) :
    Function.Bijective (D.{u}.map f) := by
  have h := leOfHom f
  induction h with
  | refl =>
    rw [Subsingleton.elim f (𝟙 i), D.{u}.map_id]
    exact Function.bijective_id
  | @step j h ih =>
    rw [Subsingleton.elim f (homOfLE h ≫ homOfLE (Nat.le_succ j)), Functor.map_comp]
    exact (sphereStage_step_bijective j).comp (ih _)

theorem sphereStageBijective (i : ℕ) : Function.Bijective (colimit.ι D.{u} i) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  constructor
  · intro x y h
    obtain ⟨j,f,g,he⟩ := Concrete.colimit_exists_of_rep_eq D.{u} x y h
    rw [Subsingleton.elim g f] at he
    exact (stageBij i j f).1 he
  · intro x
    obtain ⟨j,f,y,hy⟩ := Concrete.exists_hom_ι_eq_of_isColimit D.{u} (colimit.isColimit _) x i
    obtain ⟨z,rfl⟩ := (stageBij i j f).2 y
    exact ⟨z,(colimit.w_apply D.{u} f z).symm.trans hy⟩

private theorem cubeStep (m l : ℕ) (h : m = l) :
    identityCube.{u} (m+1) (l+1) (congrArg Nat.succ h) =
      suspendLoop (identityCube m l h) := by
  subst l
  rfl

private theorem unitAt (i : ℕ) :
    colimit.ι D.{u} i (Quotient.mk' (q i)) = sphereUnit := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let f : i ⟶ i+1 := homOfLE (Nat.le_succ i)
    refine Eq.trans ?_ ((colimit.w_apply D.{u} f (Quotient.mk' (q i))).trans ih)
    apply congrArg (colimit.ι D.{u} (i+1))
    unfold D stablePiDiagram f
    rw [Functor.ofSequence_map_homOfLE_succ]
    apply congrArg Quotient.mk'
    exact cubeStep _ _ (show tailStart 0 + i = k i + 2 by
      simp [tailStart, k, excessDegree, Nat.add_comm])

private theorem sphereT2 (m : ℕ) : T2Space (sphereSpectrum.{u}.stage m) := by
  rw [← sphereStageCW_space]
  exact (sphereStageCW m).hausdorff

private theorem cubeOnto (m l : ℕ) (h : m = l) (hl : 0 < l) :
    Function.Surjective (identityCube.{u} m l h).val := by
  subst l
  intro x
  rcases sphereIdentityLoop_surj_or_point m x with rfl | hx
  · exact ⟨fun _ => 0, GenLoop.boundary (sphereIdentityLoop m) _ ⟨⟨0,hl⟩,Or.inl rfl⟩⟩
  · exact hx

private theorem descend (m l : ℕ) (h : m = l) (hl : 0 < l)
    (a : CubicalLoop l (sphereSpectrum.{u}.stage m)) :
    ∃ g : BasedMap (sphereSpectrum.{u}.stage m) (sphereSpectrum.{u}.stage m),
      mapLoop g (identityCube m l h) = a := by
  subst l
  let := sphereT2.{u} m
  let b := sphereIdentityLoop.{u} m
  have hq := b.val.continuous.isClosedMap.isQuotientMap b.val.continuous (cubeOnto m m rfl hl)
  have hf : Function.FactorsThrough a.val b.val := by
    intro v w hv
    rcases sphereIdentityLoop_fibers m v w hv with rfl | ⟨h₁,h₂⟩
    · rfl
    exact (GenLoop.boundary a v h₁).trans (GenLoop.boundary a w h₂).symm
  let g := hq.lift a.val hf
  have hg (v) : g (b v) = a v := DFunLike.congr_fun (hq.lift_comp a.val hf) v
  have hp : g (sphereSpectrum.{u}.stage m).point = (sphereSpectrum.{u}.stage m).point := by
    have hz : (fun _ => 0) ∈ Cube.boundary (Fin m) := ⟨⟨0,hl⟩,Or.inl rfl⟩
    exact (congrArg g (GenLoop.boundary b _ hz)).symm.trans
      ((hg _).trans (GenLoop.boundary a _ hz))
  exact ⟨⟨g,hp⟩, GenLoop.ext _ _ hg⟩

private theorem hureBij (f : Absolute.{u}) (hf : C2_8.Spec.absolute f) (i : ℕ) :
    Function.Bijective (f (k i) (X.{u} i) (X i).point) := by
  have hn : 0 < tailStart 0 + i := by simp [tailStart]
  have hc := sphereStageCW_connectivity.{u} _ hn
  rw [sphereStageCW_space] at hc
  let := sphereT2.{u} (tailStart 0 + i)
  let : CompactSpace (X.{u} i) :=
    Function.Surjective.compactSpace (q.{u} i).val.continuous
      (cubeOnto _ _ (by simp [k, excessDegree, tailStart, Nat.add_comm]) (by omega))
  apply (hf (k i) (X.{u} i) (X i).point (fun y => hc.1.joined y _) ?_).1
  intro r hr y
  obtain ⟨p⟩ := hc.1.joined (X i).point y
  obtain ⟨E,_,_⟩ := (C1_3.existence.1 _ _ _ p r).1
  have hle : r+1 ≤ tailStart 0 + i - 1 := by
    simp [k, excessDegree, tailStart] at *
    omega
  let : Subsingleton (HomotopyGroup.Pi (r+1) (X.{u} i) (X i).point) :=
    hc.2 _ (by omega) hle
  let : Subsingleton (HigherPi (r+1) (X.{u} i) (X i).point) :=
    MulOpposite.unop_injective.subsingleton
  exact E.surjective.subsingleton

theorem sphereDegree : SphereDegreeSpec.calculation.{u} := by
  obtain ⟨d,hd⟩ := JointGeometry.StableExact.sphereDegreeZero.{u}
  refine ⟨JointGeometry.StableExact.sphereNegative, d, hd, fun i =>
    ⟨sphereStageBijective i, fun a => descend _ _ _ (by omega) a, ?_⟩⟩
  obtain ⟨_,_,h,f,_,_,_,_,_,_,hs,_,hn,_,hf,_⟩ := integralHurewicz.{u}
  let φ : D.{u}.obj i →+ (H (k i + 2)).obj (X.{u} i).space :=
    AddMonoidHom.mk' (fun a => f (k i) (X i) (X i).point (MulOpposite.op a.toMul)) (by
      intro a b
      exact ((hs (k i) (X.{u} i) (X i).point).2.1 (MulOpposite.op b.toMul)
        (MulOpposite.op a.toMul)).trans (add_comm _ _))
  have hb : Function.Bijective φ :=
    (hureBij f hf i).comp (MulOpposite.op_bijective.comp Additive.toMul.bijective)
  let e := AddEquiv.ofBijective φ hb
  let s := (AddEquiv.ofBijective (colimit.ι D.{u} i).hom (sphereStageBijective i)).trans d
  have hu : s (Quotient.mk' (q i)) = 1 := (congrArg d (unitAt i)).trans hd
  refine ⟨e.symm.trans s, fun g => ?_⟩
  have he : (e.symm.trans s).symm 1 = e (Quotient.mk' (q i)) := by
    apply (e.symm.trans s).symm_apply_eq.mpr
    simp [hu]
  rw [he]
  have hn' : (H (k i + 2)).map (TopCat.ofHom g.hom) (e (Quotient.mk' (q i))) =
      e (Quotient.mk' (mapLoop g (q i))) :=
    (hn (k i) (X i) (X i) (X i).point (X i).point ⟨g.hom,g.point_eq⟩
      (cubeClass (q i))).symm
  rw [hn', AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

end IndexGeometry.TOP05
