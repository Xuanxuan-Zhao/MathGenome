import Mathlib.Topology.ContinuousMap.Units
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Rotation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RotationTrace
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.Rotation
open Covariance.Spec FullNorm.Spec Spec Filter Topology
open scoped ComplexOrder CStarAlgebra
open private atom_mul getExpectation from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RotationTrace
universe u v
set_option maxHeartbeats 900000

variable {α : System A G} {h : Haar.Spec.LeftHaar counting}
  {B : Type u} [CStarAlgebra B] {j : D →ₗ[ℂ] B} {θ : ℝ}

private lemma orbit (hi : Irrational θ) (z : Circle) :
    DenseRange (fun k : ℤ => phase θ ^ k * z) := by
  have hd := (AddCircle.denseRange_zsmul_coe_iff (a := θ) (p := 1)).2 (by simpa)
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hd' := e.surjective.denseRange.comp hd e.continuous
  have hm := (Homeomorph.mulRight z).surjective.denseRange.comp hd'
    (Homeomorph.mulRight z).continuous
  simpa [Function.comp_def, e, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zsmul, AddCircle.toCircle_apply_mk, phase] using hm

private lemma translates (hi : Irrational θ) (ha : Rotates (phase θ) α)
    (a : A) (hne : star a * a ≠ 0) :
    ∃ s : Finset G, IsUnit (∑ n ∈ s, α.val n (star a * a)) := by
  let U := fun n : G => {z : Circle | a (phase θ ^ n.toAdd * z) ≠ 0}
  have ho (n) : IsOpen (U n) := isOpen_ne_fun (by fun_prop) continuous_const
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro z _
    by_contra h
    apply hne
    have haz : a = 0 := by
      ext1 w
      refine (orbit hi z).induction_on (p := fun t => a t = 0) w
        (isClosed_eq a.continuous continuous_const) fun k => ?_
      by_contra hk
      exact h (Set.mem_iUnion.mpr ⟨Multiplicative.ofAdd k, hk⟩)
    simp [haz]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s, (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun z => ?_⟩
  obtain ⟨n, hn, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  rw [ContinuousMap.sum_apply]
  have he (m : G) : α.val m (star a * a) z =
      (Complex.normSq (a (phase θ ^ m.toAdd * z)) : ℂ) := by
    rw [ha]
    change star (a _) * a _ = _
    rw [mul_comm]
    exact Complex.mul_conj _
  simp_rw [he]
  rw [← Complex.ofReal_sum, Ne, Complex.ofReal_eq_zero]
  exact (Finset.sum_pos' (fun m _ => Complex.normSq_nonneg (a (phase θ ^ m.toAdd * z)))
    ⟨n, hn, Complex.normSq_pos.mpr hz⟩).ne'

private lemma coboundary (F : B ≃⋆ₐ[ℂ] B) (y : B) :
    Tendsto (birkhoffAverage ℂ F id · (F y - y)) atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (Set.range (id <| F^[·] y)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖y‖, Set.forall_mem_range.2 fun n => ?_⟩
    have hz : F^[n] 0 = 0 := iterate_map_zero (F : B →+ B) n
    simpa [hz] using ((StarAlgEquiv.isometry F).lipschitzWith.iterate n).dist_le_mul y 0
  have H : ∀ n x y, F^[n] (x - y) = F^[n] x - F^[n] y := iterate_map_sub (F : B →+ B)
  simpa [birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, smul_sub, H]
    using tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℂ hb

private lemma eigZero (F : B ≃⋆ₐ[ℂ] B) (x : B) (c : ℂ) (hc : c ≠ 1)
    (he : c • F x = x) :
    Tendsto (birkhoffAverage ℂ F id · x) atTop (𝓝 0) := by
  let y := (1-c)⁻¹ • c • x
  have hy : F y - y = x := by
    unfold y
    rw [map_smul, map_smul, he, ← smul_sub, show x - c • x = (1-c) • x by rw [sub_smul, one_smul], inv_smul_smul₀ (sub_ne_zero.mpr hc.symm)]
  exact hy ▸ coboundary F y

private lemma averages (hi : Irrational θ) (ha : Rotates (phase θ) α)
    (hj : IsFull α counting h j) (i : A →⋆ₐ[ℂ] B)
    (hi₀ : ∀ a, j (single 1 a) = i a)
    (E : B →L[ℂ] A) (he : ∀ f, E (j f) = f 1)
    (Z : unitary B) (hz : (Z : B) = j (single 1 coord)) (x : B) :
    Tendsto (birkhoffAverage ℂ (Unitary.conjStarAlgAut ℂ B Z) id · x) atTop (𝓝 (i (E x))) := by
  let F := Unitary.conjStarAlgAut ℂ B Z
  let P := fun y : B => Tendsto (birkhoffAverage ℂ F id · y) atTop (𝓝 (i (E y)))
  have hatom (n : G) (a : A) : P (j (single n a)) := by
    let c := ((phase θ ^ n.toAdd : Circle) : ℂ)
    let t := j (single n a)
    have rot : α.val n coord = c • coord := by
      ext1 z
      rw [ha]
      exact Circle.coe_mul _ _
    obtain ⟨ι,V,hj',_⟩ := generators ha hj
    have comm : t * (Z : B) = c • ((Z : B) * t) := by
      unfold t
      rw [hz, atom_mul hj, atom_mul hj, mul_one, one_mul, rot, mul_smul_comm,
        map_one, show (1 : A ≃⋆ₐ[ℂ] A) a = a from rfl, mul_comm coord,
        hj', hj', map_smul, smul_mul_assoc]
    have ht : c • F t = t := by
      change c • ((Z : B) * t * star (Z : B)) = t
      rw [← smul_mul_assoc, ← comm, mul_assoc, (Unitary.mem_iff.mp Z.property).2, mul_one]
    unfold P
    rw [he, single_apply]
    by_cases hn : n = 1
    · have hc : c = 1 := by simp [c,hn]
      rw [hc, one_smul] at ht
      rw [if_pos hn.symm, ← hi₀, ← hn]
      exact Function.IsFixedPt.tendsto_birkhoffAverage ℂ ht id
    · rw [if_neg (Ne.symm hn), map_zero]
      exact eigZero F t c (phase_ne hi (show n.toAdd ≠ 0 from hn)) ht
  refine hj.2.1.induction_on (p := P) x
    (isClosed_setOfPred_tendsto_birkhoffAverage ℂ (StarAlgEquiv.isometry F).lipschitzWith
      uniformContinuous_id (show Continuous (fun y => i (E y)) by fun_prop)) fun f => ?_
  obtain ⟨s,hs⟩ := finiteSum f
  rw [hs, map_sum]
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    unfold P
    rw [map_zero,map_zero]
    exact Function.IsFixedPt.tendsto_birkhoffAverage ℂ (show Function.IsFixedPt F 0 from map_zero F) id
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    have H : ∀ k x y, F^[k] (x + y) = F^[k] x + F^[k] y := iterate_map_add (F : B →+ B)
    unfold P at ih hatom ⊢
    simpa only [map_add, birkhoffAverage, birkhoffSum, id_eq, H, Finset.sum_add_distrib, smul_add]
      using (hatom n (f n)).add ih

theorem irrationalRotation : Spec.irrationalRotation.{u,v} := by
  refine ⟨presentation, rotationTrace, ?_⟩
  intro θ hi α h ha B inst j hj
  obtain ⟨hone,hZ,_⟩ := (presentation.{u,0} θ hi).2 α h ha j hj
  obtain ⟨i,V,hj',_⟩ := generators ha hj
  have hi₀ (a) : j (single 1 a) = i a := by
    rw [hj', map_one, show ((1 : unitary B) : B) = 1 from rfl, mul_one]
  obtain ⟨E,he,_,hf⟩ := getExpectation hi ha hj
  constructor
  · refine ⟨1, 0, fun eq => ?_⟩
    have hh := he (single 1 1)
    rw [hone, eq, map_zero, single_apply, if_pos rfl] at hh
    exact zero_ne_one hh
  intro I hI
  obtain ⟨x,hx,hne⟩ := I.toSubmodule.ne_bot_iff.mp hI
  obtain ⟨⟨a,ha'⟩,hfaith⟩ := hf x
  have hpos : star a * a ≠ 0 := fun heq => hne (hfaith (ha'.trans heq))
  let Z : unitary B := ⟨j (single 1 coord),hZ⟩
  let F := Unitary.conjStarAlgAut ℂ B Z
  have hit (k : ℕ) : F^[k] (star x * x) ∈ I.toSubmodule := by
    induction k with
    | zero => exact I.mul_mem_left _ _ hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact I.mul_mem_right _ (star (Z : B)) (I.mul_mem_left (Z : B) _ ih)
  have hm : i (star a * a) ∈ I.toSubmodule := by
    rw [← ha']
    apply I.isClosed.mem_of_tendsto (averages hi ha hj i hi₀ E he Z rfl (star x * x))
    exact Eventually.of_forall fun N => I.toSubmodule.smul_mem _
      (I.toSubmodule.sum_mem fun k _ => hit k)
  obtain ⟨s,hs⟩ := translates hi ha a hpos
  have hsum : i (∑ n ∈ s, α.val n (star a * a)) ∈ I.toSubmodule := by
    rw [map_sum]
    apply I.toSubmodule.sum_mem
    intro n _
    have htrans := I.mul_mem_right _ (j (single n⁻¹ 1))
      (I.mul_mem_left (j (single n 1)) _ hm)
    rw [← hi₀, atom_mul hj, mul_one, one_mul, atom_mul hj, mul_inv_cancel,
      map_one, mul_one, hi₀] at htrans
    exact htrans
  obtain ⟨u,hu⟩ := hs.map i
  rw [← hu] at hsum
  apply top_unique
  intro b _
  have hb := I.mul_mem_left (b * (↑u⁻¹ : B)) _ hsum
  rwa [mul_assoc, Units.inv_mul, mul_one] at hb

end IndexGeometry.AN10.Rotation
