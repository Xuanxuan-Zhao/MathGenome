import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridRows
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalSmall
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Classical
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open JointTopology.LocalSystems
open JointTopology.BCoverGrid JointTopology.CoverComparison
open private CycleComparison cycleComparison_iff from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison

namespace JointTopology.Bundles.Cover
universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem columns : columnsType.{u,v} := Geo0702.TotalComparison.columnComparison
theorem shifted : shiftedType.{u,v} := by
  intro R _ r B s K f h
  exact Geo0702.TotalComparison.shiftedGridSumComparison r B s f h

variable {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z}
  (L : System.{u,v} R P.space) (U : OpenCover P.space ι)

lemma restrict_d (n : ℕ) (b : RelativeCochain P L n) :
    restrictSmall L U (n+1) (relativeCoboundary P L n b) =
      differential L (smallFamily U) n (restrictSmall L U n b) := by
  apply Subtype.ext
  funext s
  change coboundary L n b.val s.val = _
  rw [Compare.coboundary_eval]
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Finset.sum_apply]
  rfl

lemma restrict_surj (n : ℕ) : Function.Surjective (restrictSmall L U n) := by
  intro a
  let b : Cochain L n := fun s =>
    if h : (smallFamily U).mem s then a.val ⟨s,h⟩ else 0
  have hb : b ∈ vanishing P L n := by
    intro s hs
    unfold b
    split
    · exact a.property _ hs
    · rfl
  refine ⟨⟨b,hb⟩, ?_⟩
  apply Subtype.ext
  funext s
  exact dite_eq_left s.property

lemma restrict_null (n : ℕ) (b : RelativeCochain P L n) :
    restrictSmall L U n b = 0 ↔ b ∈ LocalSmall.nullPart P U L n := by
  constructor
  · intro h s hs
    obtain ⟨i,hi⟩ := hs
    exact congrArg (fun a : relative L (smallFamily U) n =>
      a.val ⟨s, i, Set.range_subset_iff.mpr hi⟩) h
  · intro h
    apply Subtype.ext
    funext s
    obtain ⟨i,hi⟩ := s.property
    exact h s.val ⟨i, Set.range_subset_iff.mp hi⟩

def restrictionMap (h : Square L) : full.{u,v,w,z} L h ⟶ smallComplex L U :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((restrictSmall L U n).comp ULift.moduleEquiv.toLinearMap))) (by
      intro n
      simp only [full, smallComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x : 1
      exact congrArg ULift.up (restrict_d L U n x.down).symm)

lemma restriction_quasi (sq : Square L) : QuasiIso (restrictionMap L U sq) := by
  obtain ⟨p,k,hmod,_,hkill,hcomm,hzero,hsucc⟩ := (LocalSmall.comparison P U L).2.2
  have kill (n) (b : RelativeCochain P L n) (hb : restrictSmall L U n b = 0) :
      p n b = 0 := hkill n b ((restrict_null L U n b).mp hb)
  constructor
  intro q
  apply (cycleComparison_iff _ _).mpr
  constructor
  · rintro x hx ⟨b,hb⟩
    simp only [full, CochainComplex.of_d] at hx
    have hc : relativeCoboundary P L q x.down = 0 := congrArg ULift.down hx
    cases q with
    | zero =>
      rw [(smallComplex L U).shape (0-1) 0 (by decide)] at hb
      have hp := kill 0 x.down (congrArg ULift.down hb.symm)
      have he := hzero x.down
      rw [hp, hc, map_zero, sub_zero] at he
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact ULift.down_injective he.symm
    | succ n =>
      simp only [Nat.succ_sub_one, smallComplex, CochainComplex.of_d] at hb
      obtain ⟨a,ha⟩ := restrict_surj L U n b.down
      have hp := kill (n+1) (x.down - relativeCoboundary P L n a) (by
        rw [map_sub, restrict_d, ha, sub_eq_zero]
        exact congrArg ULift.down hb.symm)
      rw [map_sub, sub_eq_zero, ← hcomm] at hp
      have he := hsucc n x.down
      rw [hc, map_zero, add_zero, hp] at he
      refine ⟨ULift.up (k n x.down + p n a), ?_⟩
      simp only [Nat.succ_sub_one, full, CochainComplex.of_d]
      apply ULift.down_injective
      change relativeCoboundary P L n (k n x.down + p n a) = x.down
      rw [map_add, ← he, sub_add_cancel]
  · intro y hy
    simp only [smallComplex, CochainComplex.of_d] at hy
    obtain ⟨a,ha⟩ := restrict_surj L U q y.down
    have hp := kill (q+1) (relativeCoboundary P L q a) (by
      rw [restrict_d, ha]
      exact congrArg ULift.down hy)
    refine ⟨ULift.up (p q a), ?_, 0, ?_⟩
    · simp only [full, CochainComplex.of_d]
      exact congrArg ULift.up ((hcomm q a).trans hp)
    · rw [map_zero, sub_eq_zero]
      have he := (restrict_null L U q _).mpr (hmod q a)
      rw [map_sub, sub_eq_zero, ha] at he
      exact ULift.down_injective he.symm

theorem computes : computesType.{u,v,w,z} := by
  intro R _ P ι _ L U
  have sq : Square L := fun n b => (Compare.pairs P L n).1.2.2.2.1 b
  refine ⟨sq, restrictionMap L U sq, fun _ _ => rfl, ?_⟩
  have hres := restriction_quasi L U sq
  have haug := (smallToTotalQuasiIso L U).2
  infer_instance

end JointTopology.Bundles.Cover
