import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocStages

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace TripleDescent
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (A : BinaryModel F M) {P Q U P' Q' U' : Base B}
  (a : Over P P') (b : Over Q Q') (c : Over U U')

local notation "T" => Tobj M A.day

theorem compare_eq_iff (P Q U : Base B) :
    letI := A.day.derivedTensor
    compare A P Q U = M.arrow (assocRight F P Q U) ↔
      ((A.ext P Q).hom ▷ T U) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (T P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  let _ := A.day.derivedTensor
  rw [← A.day.e.functor.map_injective.eq_iff,compare,Functor.map_preimage,
    ← cancel_epi (rhsIso A P Q U).hom,Iso.hom_inv_id_assoc]
  simp only [rhsIso,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,id_tensorHom,Category.assoc,lhs]

theorem lhs_natural :
    letI := A.day.derivedTensor
    ((A.day.e.functor.map (M.arrow a) ⊗ₘ A.day.e.functor.map (M.arrow b)) ⊗ₘ A.day.e.functor.map (M.arrow c)) ≫ lhs A P' Q' U' =
      lhs A P Q U ≫ A.day.e.functor.map (M.arrow (cylinderMap F a b c)) := by
  let _ := A.day.derivedTensor
  unfold lhs
  rw [tensorHom_comp_whiskerRight_assoc,A.natural a b,← whiskerRight_comp_tensorHom_assoc,
    reassoc_of% (A.natural (boxMap F a b) c),← A.day.e.functor.map_comp,
    arrowSquare M (boxMap F (boxMap F a b) c) (assocLeft F P' Q' U') (assocLeft F P Q U) (cylinderMap F a b c) (fun _ => rfl),
    A.day.e.functor.map_comp,Category.assoc,Category.assoc]

theorem rhs_natural :
    letI := A.day.derivedTensor
    ((A.day.e.functor.map (M.arrow a) ⊗ₘ A.day.e.functor.map (M.arrow b)) ⊗ₘ A.day.e.functor.map (M.arrow c)) ≫ (rhsIso A P' Q' U').hom =
      (rhsIso A P Q U).hom ≫ A.day.e.functor.map (M.arrow (boxMap F a (boxMap F b c))) := by
  let _ := A.day.derivedTensor
  simp only [rhsIso,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,id_tensorHom,Category.assoc]
  rw [associator_naturality_assoc,tensorHom_comp_whiskerLeft_assoc,A.natural b c,
    ← whiskerLeft_comp_tensorHom_assoc,A.natural a (boxMap F b c)]

theorem natural :
    M.arrow (boxMap F a (boxMap F b c)) ≫ compare A P' Q' U' =
      compare A P Q U ≫ M.arrow (cylinderMap F a b c) := by
  let _ := A.day.derivedTensor
  apply A.day.e.functor.map_injective
  simp only [compare,Functor.map_comp,Functor.map_preimage]
  apply (cancel_epi (rhsIso A P Q U).hom).mp
  rw [← Category.assoc,← rhs_natural,Category.assoc,Iso.hom_inv_id_assoc,
    Category.assoc,Iso.hom_inv_id_assoc,lhs_natural]


variable (F M) (w : M.Invariance)
include w in
theorem invariant (A : BinaryModel F M) (a : Over P P') (b : Over Q Q') (c : Over U U')
    [IsIso (M.arrow a)] [IsIso (M.arrow b)] [IsIso (M.arrow c)] :
    compare A P Q U = M.arrow (assocRight F P Q U) ↔
    compare A P' Q' U' = M.arrow (assocRight F P' Q' U') := by
  let _ := A.day.derivedTensor
  let i := M.arrow (boxMap F a (boxMap F b c))
  let j := M.arrow (cylinderMap F a b c)
  have hi : IsIso i := by
    have h : IsIso ((rhsIso A P Q U).hom ≫ A.day.e.functor.map i) := by
      unfold i
      rw [← rhs_natural]
      infer_instance
    have : IsIso (A.day.e.functor.map i) := IsIso.of_isIso_comp_left (rhsIso A P Q U).hom _
    exact isIso_of_reflects_iso i A.day.e.functor
  have h : i ≫ M.arrow (assocRight F P' Q' U') = M.arrow (assocRight F P Q U) ≫ j :=
    arrowSquare M _ _ _ _ (fun _ => rfl)
  have hj : IsIso j := by
    have : IsIso (M.arrow (assocRight F P Q U)) := w _ (sectionWeak _ 1)
    have : IsIso (M.arrow (assocRight F P' Q' U')) := w _ (sectionWeak _ 1)
    have : IsIso (M.arrow (assocRight F P Q U) ≫ j) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left (M.arrow (assocRight F P Q U)) _
  rw [← cancel_mono j,← cancel_epi i,h]
  exact (congrArg (fun f => f = M.arrow (assocRight F P Q U) ≫ j) (natural A a b c).symm).to_iff

include w in
lemma cylinder (hp : Deformable P) :
    ∃ (V W : Base B) (a : Over P V) (b : Over W V),
      IsIso (M.arrow a) ∧ IsIso (M.arrow b) ∧ ∃ r, Presented W r := by
  obtain ⟨g,r,⟨d⟩,hp⟩ := hp
  exact ⟨pathBase d.toContinuousMap,⟨P.X,g⟩,⟨sectionAt _ 0,d.map_zero_left⟩,
    ⟨sectionAt _ 1,d.map_one_left⟩,w _ (sectionWeak _ 0),w _ (sectionWeak _ 1),r,hp⟩

theorem assoc_of_deformable (hp : Deformable P) (hq : Deformable Q) (hu : Deformable U) :
    let A := model F M w
    letI := A.day.derivedTensor
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  obtain ⟨_,_,a,a',ha,ha',p⟩ := cylinder M w hp
  obtain ⟨_,_,b,b',hb,hb',q⟩ := cylinder M w hq
  obtain ⟨_,_,c,c',hc,hc',u⟩ := cylinder M w hu
  let A := model F M w
  exact (compare_eq_iff A P Q U).mp ((invariant F M w A a b c).mpr
    ((invariant F M w A a' b' c').mp ((compare_eq_iff A _ _ _).mpr
      ((presentedCoherence F M w).2.2 _ _ _ p q u))))


theorem restrict_compare (E : Exhaustion B) (P Q U : Base B) (i : Index) :
    M.arrow ((stages F E P Q U).incl i) ≫ compare (model F M w) P Q U =
    M.arrow ((stages F E P Q U).incl i) ≫ M.arrow (assocRight F P Q U) := by
  have h := (compare_eq_iff (model F M w) _ _ _).mpr
    ((presentedCoherence F M w).2.2 _ _ _ (boundedPart F E P i)
      (boundedPart F E Q i) (boundedPart F E U i))
  exact (natural (model F M w) (inc E P i) (inc E Q i) (inc E U i)).trans
    ((congrArg (fun f => f ≫ M.arrow (cylinderMap F (inc E P i) (inc E Q i) (inc E U i))) h).trans
      (arrowSquare M _ _ _ _ (fun _ => rfl)))

open HomotopicalAlgebra OrthogonalComparison OrthogonalSpec ConvolutionSpec

theorem StageData.face_iff {F M w} {P Q U : Base B} (s : StageData F M w P Q U) :
    orthQ.map s.f = orthQ.map s.g ↔
    let A := model F M w
    letI := A.day.derivedTensor
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  have hj := orthWeak.Q_inverts s.j s.weak
  let D := (construction F M w).day
  rw [← compare_eq_iff,s.hf,s.hg,
    cancel_epi (resolved M D (box F P (box F Q U))).iso.hom,
    cancel_mono ((resolved M D (pathBase (assocPath F P Q U))).iso.inv ≫ orthQ.map s.j),
    D.e.functor.map_injective.eq_iff]

/-- Restrict before passing to the Reedy replacement. This keeps the
cofibrancy witness at each stage exactly the one from the resolution. -/
theorem StageData.paths_nonempty {F M w} (s : StageData F M w P Q U) (i : Index) :
    Nonempty (s.paths i) := by
  let D := (construction F M w).day
  let := D.mc
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [D.hw]
    infer_instance
  let E := (construction F M w).exhaustion
  let S := stages F E P Q U
  let X := towerModel F M w P Q U
  let : IsCofibrant (X.diagram.obj i) := (resolved M D (S.stage i)).cof
  let : IsFibrant s.Y := s.fib
  let : s.J.IsGood := s.good
  have h : RightHomotopyRel (X.cone.ι.app i ≫ s.f) (X.cone.ι.app i ≫ s.g) := by
    apply (RightHomotopyRel.iff_map_eq orthQ (X.diagram.obj i) s.Y).mpr
    rw [Functor.map_comp,Functor.map_comp,s.hf,s.hg]
    have n : orthQ.map (X.cone.ι.app i) ≫ (resolved M D (box F P (box F Q U))).iso.hom =
        (resolved M D (S.stage i)).iso.hom ≫ D.e.functor.map (M.arrow (S.incl i)) :=
      resolvedNatural M D (S.incl i)
    have e := congrArg (fun k => D.e.functor.map k) (restrict_compare F M w E P Q U i)
    simp only [Functor.map_comp] at e
    rw [reassoc_of% n,reassoc_of% n,reassoc_of% e]
  have p := (h.rightHomotopy s.J).precomp ((Reedy.project X.diagram).app i)
  unfold StageData.paths
  dsimp only
  rw [Category.assoc,Category.assoc]
  exact ⟨p⟩

theorem stageData_exists (P Q U : Base B) :
    ∃ s : StageData F M w P Q U, ∀ i, Nonempty (s.paths i) := by
  let D := (construction F M w).day
  let := D.mc
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [D.hw]
    infer_instance
  let R := resolved M D (box F P (box F Q U))
  let Z := resolved M D (pathBase (assocPath F P Q U))
  let : IsCofibrant R.C := R.cof
  let Y := FibrantObject.HoCat.resolutionObj Z.C
  let j := FibrantObject.HoCat.iResolutionObj Z.C
  have hj : orthWeak j := by rw [← D.hw, ← weakEquivalence_iff]; infer_instance
  obtain ⟨J,hJ⟩ := PathObject.exists_very_good Y
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization orthQ R.C Y
    (R.iso.hom ≫ D.e.functor.map (compare (model F M w) P Q U) ≫ Z.iso.inv ≫ orthQ.map j)
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization orthQ R.C Y
    (R.iso.hom ≫ D.e.functor.map (M.arrow (assocRight F P Q U)) ≫ Z.iso.inv ≫ orthQ.map j)
  let s : StageData F M w P Q U :=
    ⟨Y,inferInstance,j,inferInstance,hj,J,inferInstance,f,g,hf,hg⟩
  exact ⟨s,s.paths_nonempty⟩

end TripleDescent
end IndexGeometry.TOP05.ThomFunctor.Exterior
