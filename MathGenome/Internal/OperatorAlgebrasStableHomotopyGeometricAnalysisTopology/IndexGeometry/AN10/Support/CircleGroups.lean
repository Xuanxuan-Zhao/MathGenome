import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CircleGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ScalarK

noncomputable section
namespace IndexGeometry.AN10.CircleGroups
open StableData.Spec Suspension.Spec StableOperations D01.Groups D01.Basics
open ProjectionNormal Algebra GrothendieckAddGroup
open BottOnto (wind windC windSurj windEq windEnd windVal)
set_option maxHeartbeats 1500000

def evaluation : Spec.B →⋆ₙₐ[ℂ] ℂ where
  toFun f := f 1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def constants : ℂ →⋆ₙₐ[ℂ] Spec.B where
  toFun := ContinuousMap.const Circle
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma section_eval : Function.RightInverse constants evaluation := fun _ => rfl

def parameter : Circle → unitInterval := windSurj.hasRightInverse.choose

lemma atParameter (f : SA ℂ) (t : unitInterval) :
    f.val (parameter (wind t)) = f.val t := by
  suffices h : f.val (parameter (wind t)) + 1 = f.val t + 1 from add_right_cancel h
  exact windEq (fun s => f.val s + 1) (fun s hs => by rw [f.property s hs,zero_add])
    _ _ (windSurj.hasRightInverse.choose_spec (wind t))

def includeLoop : SA ℂ →⋆ₙₐ[ℂ] Spec.B where
  toFun f := ⟨f.val ∘ parameter, by
    apply (windC.isClosedMap.isQuotientMap windC windSurj).continuous_iff.mpr
    rw [show (f.val ∘ parameter) ∘ wind = ⇑f.val from funext (atParameter f)]
    exact f.val.continuous⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma include_wind (f : SA ℂ) (t : unitInterval) : includeLoop f (wind t) = f.val t :=
  atParameter f t

lemma circleExtension : IsExtension includeLoop evaluation := by
  refine ⟨?_,?_,section_eval.surjective⟩
  · intro f g h
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [← include_wind,← include_wind,h]
  · ext f
    change (∃ g, includeLoop g = f) ↔ f 1 = 0
    constructor
    · rintro ⟨g,rfl⟩
      rw [← windEnd 0 (by simp),include_wind]
      exact g.property 0 (by simp)
    · intro h
      let g : SA ℂ := ⟨⟨f ∘ wind, f.continuous.comp windC⟩,fun t ht =>
        (congrArg f (windEnd t ht)).trans h⟩
      refine ⟨g,ContinuousMap.ext fun w => ?_⟩
      obtain ⟨t,rfl⟩ := windSurj w
      exact include_wind g t

lemma constantBijective : Function.Bijective (kZero constants) := by
  have h := D01.Split.zeroSplit circleExtension section_eval
  refine ⟨h.2.2.2.injective,fun y => ⟨kZero evaluation y,?_⟩⟩
  have e : kZero evaluation (kZero constants (kZero evaluation y) - y) = 0 := by
    rw [map_sub,h.2.2.2 _,sub_self]
  obtain ⟨x,hx⟩ := (h.2.1 _).mp e
  have ex : x = 0 := (D01.Clutching.suspensionIso ℂ).injective
    (ScalarK.trivialK1.elim _ _)
  rw [ex,map_zero] at hx
  exact sub_eq_zero.mp hx.symm

lemma loopBijective : Function.Bijective (kOne includeLoop) := by
  have h := D01.Split.oneSplit circleExtension section_eval
  exact ⟨h.1, fun y => (h.2.1 y).mp (ScalarK.k1_zero _)⟩

def scalarIso : ℤ ≃+ GV ℂ :=
  (AddEquiv.ofBijective ScalarK.rankMap
    ⟨ScalarK.rank_injective,ScalarK.rank_surjective⟩).symm

lemma scalar_one : scalarIso 1 = of (v (po (C:=ℂ) (n:=1))) := by
  apply scalarIso.symm.injective
  rw [AddEquiv.symm_apply_apply]
  change 1 = ScalarK.rankMap _
  rw [ScalarK.rank_of]
  change 1 = ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank : ℤ)
  simp [Matrix.rank_one]

def zeroIso : ℤ ≃+ K0 Spec.B :=
  (scalarIso.trans (kernelEquiv ℂ).symm).trans
    (AddEquiv.ofBijective _ constantBijective)

def oneIso : ℤ ≃+ K1 Spec.B :=
  ((scalarIso.trans (kernelEquiv ℂ).symm).trans (D01.Bott.bottIso ℂ)).trans
    (AddEquiv.ofBijective _ loopBijective)

lemma constantProjection :
    amp (unitMap constants) (amp (Star.Spec.inclusion ℂ) (1 : Mat ℂ 1)) =
      amp (Star.Spec.inclusion Spec.B) (1 : Mat Spec.B 1) := by
  apply CStarMatrix.ext
  intro i j
  have e : i = j := Subsingleton.elim _ _
  subst j
  change Unitization.starMap constants (Unitization.inr ((1 : Mat ℂ 1) i i)) =
    Unitization.inr ((1 : Mat Spec.B 1) i i)
  rw [Unitization.starMap_inr,CStarMatrix.one_apply_eq,CStarMatrix.one_apply_eq]
  rfl

open BottMap (loop loopRel intrinsic extension onGen)

lemma coordinate (w : Circle) :
    let x := loop (ampP (Star.Spec.inclusion ℂ) (po (C:=ℂ) (n:=1)))
    let y := amp (unitMap includeLoop) x
    (y 0 0).snd w + (y 0 0).fst = (w : ℂ) := by
  let x := loop (ampP (Star.Spec.inclusion ℂ) (po (C:=ℂ) (n:=1)))
  obtain ⟨t,rfl⟩ := windSurj w
  change (Unitization.starMap includeLoop (x 0 0)).snd (wind t) +
    (Unitization.starMap includeLoop (x 0 0)).fst = _
  have fst : (Unitization.starMap includeLoop (x 0 0)).fst = (x 0 0).fst := by
    simp [Unitization.starMap_apply]
    rfl
  rw [D01.Split.sndF,fst,include_wind,windVal]
  have h := congrArg (fun a : Mat ℂ 1 => a 0 0) (intrinsic (po (C:=ℂ) (n:=1)) t)
  change (x 0 0).snd.val t + (x 0 0).fst • (1 : ℂ) =
    (BottMap.Spec.phase (1 : Mat ℂ 1) t) 0 0 at h
  simpa only [BottMap.Spec.phase,sub_self,zero_add,CStarMatrix.smul_apply,
    CStarMatrix.one_apply_eq,smul_eq_mul,mul_one] using h

theorem circleGroups : Spec.circleGroups := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,zeroIso,oneIso,?_,?_⟩
  · refine ⟨ampP (Star.Spec.inclusion Spec.B) (po (C:=Spec.B) (n:=1)),?_⟩
    change gvMap (unitMap constants) (gvMap (Star.Spec.inclusion ℂ) (scalarIso 1)) =
      of (v (ampP (Star.Spec.inclusion Spec.B) (po (C:=Spec.B) (n:=1))))
    rw [scalar_one,gv_of,gv_of]
    exact congrArg of (vcongr _ _ constantProjection)
  · refine ⟨_,ampU includeLoop (loopRel (ampP (Star.Spec.inclusion ℂ)
      (po (C:=ℂ) (n:=1)))),?_,coordinate⟩
    change kOne includeLoop (extension ℂ (gvMap (Star.Spec.inclusion ℂ) (scalarIso 1))) = _
    rw [scalar_one,gv_of,onGen]
    rfl

end IndexGeometry.AN10.CircleGroups
