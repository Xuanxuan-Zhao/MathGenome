import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.Support
open IndexGeometry.AN10.Star IndexGeometry.AN10.C05
open scoped ComplexOrder
open private normClosed increasing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
open private cut from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LocalCoefficient
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {φ : M →L[ℂ] ℂ}
set_option maxHeartbeats 1200000

private lemma maximalNull (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (hn : isNormalFunctional H M φ.toLinearMap)
    (U : Set M) (hu : ∀ q ∈ U, IsStarProjection q) (h1 : 1 ∈ U) :
    ∃ b : M, Maximal (fun b => 0 ≤ b ∧ φ b = 0 ∧ ∀ q ∈ U, b ≤ q) b := by
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  let D : Set M := {b | 0 ≤ b ∧ φ b = 0 ∧ ∀ q ∈ U, b ≤ q}
  have hz : (0 : M) ∈ D := ⟨le_rfl, map_zero _, fun q hq => (hu q hq).nonneg⟩
  suffices ∃ b, (0 : M) ≤ b ∧ Maximal (· ∈ D) b from this.imp fun _ h => h.2
  apply zorn_le_nonempty₀ D _ 0 hz
  intro c hd hchain y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  let : IsDirectedOrder c := ⟨hchain.directedOn.directed_val⟩
  let A : c → M := Subtype.val
  have ha (i : c) : 0 ≤ (A i).val := (hd i.property).1
  have hm : Monotone (fun i => (A i).val) := fun _ _ h => h
  have hb : ∃ C : ℝ, ∀ i, ‖A i‖ ≤ C :=
    ⟨‖(1 : M).val‖, fun i => CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (show (A i).val ≤ (1 : M).val from (hd i.property).2.2 1 h1) (ha i)⟩
  obtain ⟨L,hl,h0,lub,-⟩ := MonotoneNets.vonNeumannSupremum H M hM c
    (fun i => (A i).val) (fun i => (A i).property) ha hm hb
  let a : M := ⟨L,hl⟩
  refine ⟨a, ⟨h0, ?_, fun q hq => lub.2 (Set.forall_mem_range.mpr
    fun i => (hd i.property).2.2 q hq)⟩, fun z hz => lub.1 (Set.mem_range_self (⟨z,hz⟩ : c))⟩
  have hs := ((normality.{u,u} H M hM φ hp).2.1.mp hn).1 c A ha hm hb a lub
  have hr : (φ a).re ≤ 0 := hs.2 (Set.forall_mem_range.mpr fun i => by
    rw [show φ (A i) = 0 from (hd i.property).2.1]; exact le_rfl)
  have hpos := increasing hM hp (x := 0) (y := a) h0
  rw [map_zero] at hpos
  exact le_antisymm (Complex.le_def.mpr ⟨hr,(Complex.le_def.mp hpos).2.symm⟩) hpos

private lemma compression (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) {r : M}
    (hr : IsStarProjection r) (hz : φ r = 0) (x : M) :
    φ x = φ ((1-r) * x * (1-r)) := by
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  have hs := (C03.PositiveExtension.schwarz M φ hp).2
  have left (y : M) : φ (r * y) = 0 := by
    have h := hs r y
    rw [hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq, hz, Complex.zero_re, zero_mul] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have right (y : M) : φ (y * r) = 0 := by
    have h := hs (star y) r
    rw [star_star, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq, hz, Complex.zero_re, mul_zero] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  rw [mul_sub, mul_one, map_sub, right, sub_zero, sub_mul, one_mul, map_sub, left, sub_zero]

theorem nullJoins : Spec.nullJoins.{u} := by
  intro H _ _ _ M hM φ hp hn S hS
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  let U : Set M := {q | IsStarProjection q ∧ ∀ p ∈ S, p ≤ q}
  have h1 : (1 : M) ∈ U :=
    ⟨IsStarProjection.one M, fun p h => (hS p h).1.le_one⟩
  obtain ⟨r,⟨hr,hz,hu⟩,hmax⟩ := maximalNull hM hp hn U (fun _ h => h.1) h1
  have hrr := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg r hr).mpr (hu 1 h1))
  have hpos := Commute.mul_nonneg hr hr (Commute.refl r)
  have hzero : φ (r*r) = 0 := by
    have h := increasing hM hp (x := r*r) (y := r) hrr
    have h' := increasing hM hp (x := 0) (y := r*r) hpos
    rw [hz] at h
    rw [map_zero] at h'
    exact le_antisymm h h'
  have hproj : IsStarProjection r := by
    have hl : r ≤ r + (r - r*r) := le_add_of_nonneg_right (sub_nonneg.mpr hrr)
    have hh : r + (r - r*r) ≤ r := by
      apply hmax _ hl
      refine ⟨hr.trans hl, by rw [map_add, map_sub, hz, hzero, sub_zero, add_zero], ?_⟩
      intro q hq
      obtain ⟨h₁,h₂⟩ := hq.1.mul_right_and_mul_left_of_nonneg_of_le hr (hu q hq)
      have h := star_mul_self_nonneg (q-r)
      rw [star_sub, hq.1.isSelfAdjoint.star_eq, hr.star_eq, sub_mul, mul_sub,
        hq.1.isIdempotentElem.eq, h₂, mul_sub, h₁, ← sub_add_eq_sub_sub] at h
      exact sub_nonneg.mp h
    exact ⟨show r*r = r from le_antisymm hrr (sub_nonpos.mp
      (le_of_add_le_add_left (hh.trans_eq (add_zero r).symm))), hr.isSelfAdjoint⟩
  refine ⟨r,hproj,hz,?_,fun q hq hb => hu q ⟨hq,hb⟩⟩
  intro p h
  obtain ⟨hpr,hpz⟩ := hS p h
  let d := (1-r)*p*(1-r)
  have hd : 0 ≤ d := by
    simpa only [hproj.one_sub.isSelfAdjoint.star_eq] using
      star_left_conjugate_nonneg hpr.nonneg (1-r)
  have he : r + d ≤ r := by
    apply hmax _ (le_add_of_nonneg_right hd)
    refine ⟨add_nonneg hr hd, ?_, ?_⟩
    · rw [map_add, hz, zero_add]
      exact (compression hM hp hproj hz p).symm.trans hpz
    intro q hq
    have hqr := (hproj.le_iff_mul_eq_left hq.1).mp (hu q hq)
    have hrq := (hproj.le_iff_mul_eq_right hq.1).mp (hu q hq)
    have hb := conjugate_le_conjugate_of_nonneg (hq.2 p h) hproj.one_sub.nonneg
    rw [sub_mul 1 r q, one_mul, hqr, mul_sub (q-r), mul_one, sub_mul q r r, hrq,
      hproj.isIdempotentElem.eq, sub_self, sub_zero] at hb
    exact le_sub_iff_add_le'.mp hb
  have he' : d = 0 := le_antisymm
    (le_of_add_le_add_left (he.trans_eq (add_zero r).symm)) hd
  have ht : star (p*(1-r)) * (p*(1-r)) = 0 := by
    rw [star_mul, hpr.isSelfAdjoint.star_eq, hproj.one_sub.isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc (1-r) p p, hpr.isIdempotentElem.eq]
    exact he'
  have ht' := star_mul_self_eq_zero.mp ht
  rw [mul_sub, mul_one] at ht'
  exact (hpr.le_iff_mul_eq_left hproj).mpr (sub_eq_zero.mp ht').symm

theorem support : Spec.support.{u} := by
  intro H _ _ _ M hM φ hp hn
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  obtain ⟨r,hr,hz,hub,-⟩ := nullJoins H M hM φ hp hn
    {p | IsStarProjection p ∧ φ p = 0} (fun _ h => h)
  refine ⟨1-r, hr.one_sub, by rw [sub_sub_cancel, hz], ?_, compression hM hp hr hz, ?_⟩
  · intro q hq h
    have hle : 1-q ≤ r := hub (1-q) ⟨hq.one_sub,h⟩
    exact (show 1-r ≤ q by simpa using sub_le_sub_left hle (1 : M))
  intro a ha hcorner hnull
  by_contra hne
  obtain ⟨Q, hQ, hproj, hneQ, ε, he, hle⟩ := cut hM a.val a.property ha
    (fun h => hne (Subtype.ext h))
  let q : M := ⟨Q,hQ⟩
  have hq : IsStarProjection q :=
    ⟨show q * q = q from Subtype.ext hproj.isIdempotentElem.eq,
      show star q = q from Subtype.ext hproj.isSelfAdjoint.star_eq⟩
  have hv : φ q = 0 := by
    have hu := increasing hM hp (x := ε • q) (y := a) hle
    have hl := increasing hM hp (x := 0) (y := ε • q)
      (show 0 ≤ ε • Q from smul_nonneg he.le hproj.nonneg)
    rw [hnull] at hu
    rw [map_zero] at hl
    have hh := le_antisymm hu hl
    change φ.toLinearMap (ε • q) = 0 at hh
    rw [LinearMap.map_smul_of_tower] at hh
    exact (smul_eq_zero.mp hh).resolve_left he.ne'
  have hqr : q ≤ r := hub q ⟨hq,hv⟩
  have hcomp := conjugate_le_conjugate_of_nonneg (show ε • q ≤ a from hle) hr.nonneg
  have hra : r * a = 0 := by
    rw [← hcorner, ← mul_assoc, ← mul_assoc, hr.mul_one_sub_self, zero_mul, zero_mul]
  rw [hra, zero_mul, mul_smul_comm, smul_mul_assoc, hr.conjugate_of_nonneg_of_le hq.nonneg hqr] at hcomp
  have hh := le_antisymm hcomp (smul_nonneg he.le hq.nonneg)
  exact hneQ (congrArg Subtype.val ((smul_eq_zero.mp hh).resolve_left he.ne'))

/-- The positive-cone formulation gives the square test of AN-10 L600. -/
lemma faithfulOnCorner {s : M} (hs : IsStarProjection s)
    (hf : ∀ a : M, 0 ≤ a.val → s * a * s = a → φ a = 0 → a = 0)
    (x : M) (hx : s * x * s = x) (hz : φ (star x * x) = 0) : x = 0 := by
  have hxs : x * s = x := by
    calc
      x * s = s * x * s * s := congrArg (· * s) hx.symm
      _ = x := by rw [mul_assoc, hs.isIdempotentElem.eq, hx]
  have hsx : s * star x = star x := by
    simpa only [star_mul, hs.isSelfAdjoint.star_eq] using congrArg star hxs
  apply star_mul_self_eq_zero.mp
  apply hf _ (star_mul_self_nonneg x.val) _ hz
  rw [← mul_assoc, hsx, mul_assoc, hxs]

end IndexGeometry.AN10.Support
