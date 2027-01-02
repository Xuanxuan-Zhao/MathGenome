import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ScalarK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.ScalarK
open scoped ComplexOrder
open StableData.Spec Star.Spec StableOperations D01.Groups D01.Basics
open ProjectionNormal Algebra GrothendieckAddGroup
set_option maxHeartbeats 1200000
variable {m n : ℕ}

/-- Pull the augmentation rank back along the scalar section. -/
def rankMap : GV ℂ →+ ℤ :=
  (epsilonStar ℂ).comp (gvMap (StarAlgHom.ofId ℂ (U ℂ)).toNonUnitalStarAlgHom)

lemma rank_of {x : M ℂ n} (hx : Projection ℂ x) :
    rankMap (of (v hx)) = ((raw x).rank : ℤ) := by
  rw [rankMap,AddMonoidHom.comp_apply,gv_of]
  exact epsilonStar_of ℂ ⟨n,_,liftP (A:=ℂ) hx⟩

lemma sameSize {x y : M ℂ n} (hx : Projection ℂ x) (hy : Projection ℂ y)
    (h : rankMap (of (v hx)) = rankMap (of (v hy))) : of (v hx) = of (v hy) := by
  rw [rank_of,rank_of] at h
  exact congrArg of (veq hx hy (scalarEq hx hy (Int.ofNat_inj.mp h)))

lemma rank_injective : Function.Injective rankMap := by
  suffices ker : ∀ z, rankMap z = 0 → z = 0 by
    intro a b h
    exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,h,sub_self]))
  intro z
  induction z using gv_ind with
  | @diff i j x y hx hy =>
    rw [map_sub,sub_eq_zero,sub_eq_zero]
    intro h
    have l := projB hx (pz (C:=ℂ) (n:=j))
    have r := projB (pz (C:=ℂ) (n:=i)) hy
    have a : v l = v hx := by rw [vadd hx pz,vz,add_zero]
    have b : v r = v hy := by rw [vadd pz hy,vz,zero_add]
    rw [← a,← b]
    exact sameSize l r (by rw [a,b,h])

lemma rank_surjective : Function.Surjective rankMap := by
  intro z
  refine ⟨z • of (v (po (C:=ℂ) (n:=1))),?_⟩
  rw [map_zsmul,rank_of]
  change z • ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank : ℤ) = z
  simp [Matrix.rank_one]

theorem rankIso : Spec.rankIso := by
  let e := AddEquiv.ofBijective rankMap ⟨rank_injective,rank_surjective⟩
  refine ⟨projectionMonoid,scalarRank,(kernelEquiv ℂ).trans e,?_⟩
  intro n x hx
  refine ⟨ampP (inclusion ℂ) hx,?_⟩
  change gvMap (inclusion ℂ) (e.symm ((raw x).rank : ℤ)) = of (v (ampP (inclusion ℂ) hx))
  have h : e (of (v hx)) = ((raw x).rank : ℤ) := rank_of hx
  rw [← h,e.symm_apply_apply,gv_of]

open selfAdjoint Unitary
theorem logarithm : Spec.logarithm := by
  intro n u
  exact ⟨argSelfAdjoint u, expArg (C:=M ℂ n) u (Matrix.finite_spectrum (raw u.val))⟩

open InvertiblePicture (uc up down downR upR cup u1 ud)
lemma k1_zero (z : K1 ℂ) : z = 0 := by
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
  let u : unitary (M ℂ n) := ⟨down x, downR hx⟩
  obtain ⟨a,ha⟩ := logarithm n u
  let γ := expUnitaryPathToOne (A:=M ℂ n) a
  change uc x hx = 0
  refine (ucPath (rel_one (A:=ℂ) (n:=n)) hx ?_).symm.trans ucZero
  refine ⟨fun t => up (γ t).val, cup.comp (continuous_subtype_val.comp γ.continuous),
    ?_,?_,fun t => upR (γ t).property⟩
  · exact (congrArg up (congrArg Subtype.val γ.source)).trans u1
  · exact (congrArg up (congrArg Subtype.val (γ.target.trans ha))).trans (ud hx.2)

theorem trivialK1 : Spec.trivialK1 :=
  ⟨fun x y => (k1_zero x).trans (k1_zero y).symm⟩

end IndexGeometry.AN10.ScalarK
