import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Four
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

namespace YeChenII

open Set
open DiskSpec (S)

private theorem four_count {d : ℕ} (f : RatdefsSpec.Rat d) (B C : Finset S)
    (hpre : f.val ⁻¹' (B : Set S) = (B : Set S) ∪ (C : Set S))
    (hdisj : Disjoint B C)
    (hB : ∀ x ∈ B, DegreeDefsSpec.localDegree f.val x = 1)
    (hC : ∀ x ∈ C, DegreeDefsSpec.localDegree f.val x = 2) :
    d * B.card = B.card + 2 * C.card := by
  classical
  have hmaps : ∀ x ∈ B ∪ C, f.val x ∈ B := by
    intro x hx
    have hx' : x ∈ (B : Set S) ∪ (C : Set S) := Finset.mem_union.mp hx
    rwa [← hpre] at hx'
  have hfiber (y : S) (hy : y ∈ B) :
      ∑ x ∈ (B ∪ C).filter (fun x => f.val x = y), DegreeDefsSpec.localDegree f.val x = d := by
    obtain ⟨F, hF, hsum⟩ := rat_fiber_total f y
    convert hsum using 2
    ext x
    rw [Finset.mem_filter, hF]
    refine ⟨And.right, fun hxy => ⟨?_, hxy⟩⟩
    have hx : x ∈ f.val ⁻¹' (B : Set S) := by
      change f.val x ∈ B
      rwa [hxy]
    rw [hpre] at hx
    exact Finset.mem_union.mpr hx
  calc
    d * B.card = ∑ _y ∈ B, d := by simp [Nat.mul_comm]
    _ = ∑ y ∈ B, ∑ x ∈ (B ∪ C).filter (fun x => f.val x = y),
        DegreeDefsSpec.localDegree f.val x :=
      Finset.sum_congr rfl fun y hy => (hfiber y hy).symm
    _ = ∑ x ∈ B ∪ C, DegreeDefsSpec.localDegree f.val x :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = B.card + 2 * C.card := by
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]
      simp [Nat.mul_comm]

theorem four : FourSpec.four_type := by
  classical
  intro d hd f v U hv hU hnU hrep
  obtain ⟨hUJ, hJ, honto⟩ := cl_onto hd f v U hv hU hnU hrep
  obtain ⟨k, hk, hmodel, hfinite, hregular, hindex, hweight⟩ :=
    cl_winding hd f v U hv hU hnU hrep
  let B := hfinite.toFinset
  have hB (x : S) : x ∈ B ↔ k x = 1 := hfinite.mem_toFinset
  have heq (x : S) :
      k x = (DegreeDefsSpec.localDegree f.val x : ℤ) * k (f.val x) -
        2 * ((DegreeDefsSpec.localDegree f.val x : ℤ) - 1) := hindex x
  have hcrit (x : S) :
      x ∈ DegreeDefsSpec.criticalSet univ f.val ↔ 1 < DegreeDefsSpec.localDegree f.val x := by
    simp [DegreeDefsSpec.criticalSet]
  have htraj (x : S) :
      (x ∉ B ∧ f.val x ∉ B ∧ DegreeDefsSpec.localDegree f.val x = 1) ∨
      (x ∈ B ∧ f.val x ∈ B ∧ DegreeDefsSpec.localDegree f.val x = 1) ∨
      (x ∉ B ∧ f.val x ∈ B ∧ DegreeDefsSpec.localDegree f.val x = 2) := by
    have h := heq x
    rcases hk x with hx | hx <;> rcases hk (f.val x) with hy | hy <;>
      simp only [hx, hy, mul_zero, mul_one] at h
    · exact Or.inl ⟨by simp [hB, hx], by simp [hB, hy], by omega⟩
    · exact Or.inr (Or.inr ⟨by simp [hB, hx], (hB _).mpr hy, by omega⟩)
    · omega
    · exact Or.inr (Or.inl ⟨(hB x).mpr hx, (hB _).mpr hy, by omega⟩)
  have hbranch (x : S) (hx : x ∈ B) :
      f.val x ∈ B ∧ DegreeDefsSpec.localDegree f.val x = 1 := by
    rcases htraj x with ⟨hn, _, _⟩ | ⟨_, hy, he⟩ | ⟨hn, _, _⟩
    · exact (hn hx).elim
    · exact ⟨hy, he⟩
    · exact (hn hx).elim
  have hcritical (x : S) (hx : x ∈ DegreeDefsSpec.criticalSet univ f.val) :
      x ∉ B ∧ f.val x ∈ B ∧ DegreeDefsSpec.localDegree f.val x = 2 := by
    have hgt := (hcrit x).mp hx
    rcases htraj x with ⟨_, _, he⟩ | ⟨_, _, he⟩ | h
    · omega
    · omega
    · exact h
  have hforward : MapsTo f.val (B : Set S) (B : Set S) :=
    fun x hx => (hbranch x hx).1
  have hpre : f.val ⁻¹' (B : Set S) = (B : Set S) ∪ DegreeDefsSpec.criticalSet univ f.val := by
    ext x
    change f.val x ∈ B ↔ x ∈ B ∨ x ∈ DegreeDefsSpec.criticalSet univ f.val
    refine ⟨fun hy => ?_, fun hx => hx.elim (fun h => (hbranch x h).1)
      (fun h => (hcritical x h).2.1)⟩
    rcases htraj x with ⟨_, hn, _⟩ | ⟨hx, _, _⟩ | ⟨_, _, he⟩
    · exact (hn hy).elim
    · exact Or.inl hx
    · exact Or.inr ((hcrit x).mpr (by omega))
  have hdisj : Disjoint (B : Set S) (DegreeDefsSpec.criticalSet univ f.val) :=
    Set.disjoint_left.mpr fun _ hx hc => (hcritical _ hc).1 hx
  obtain ⟨C, hC, hram⟩ := rat_total_ramification hd f
  have hcoe : (C : Set S) = DegreeDefsSpec.criticalSet univ f.val := Set.ext hC
  have hsimple (x : S) (hx : x ∈ C) : DegreeDefsSpec.localDegree f.val x = 2 :=
    (hcritical x ((hC x).mp hx)).2.2
  have hcardC : C.card = 2 * d - 2 := by
    calc
      C.card = ∑ x ∈ C, (DegreeDefsSpec.localDegree f.val x - 1) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun x hx => by rw [hsimple x hx]
      _ = _ := hram
  have hcount : d * B.card = B.card + 2 * (2 * d - 2) := by
    rw [← hcardC]
    exact four_count f B C (by rw [hcoe]; exact hpre)
      (Finset.disjoint_left.mpr fun {x} hx hc => (hcritical x ((hC x).mp hc)).1 hx)
      (fun x hx => (hbranch x hx).2) hsimple
  have hcardB : B.card = 4 := by
    apply Nat.eq_of_mul_eq_mul_left (n := d - 1) (by omega)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul]
    omega
  have hreg : ClOntoSpec.HasContinuousNonvanishingRepresentative v ((B : Set S)ᶜ) := by
    have hcompl : (B : Set S)ᶜ = {x | k x ≠ 1} := by
      ext x
      exact not_congr (hB x)
    rwa [hcompl]
  refine ⟨hUJ, hJ, honto, B, k, hk, hB, hmodel, hreg, heq, hweight,
    fun x hx => (hcritical x hx).2.2, hforward, hpre, hdisj, hcount, hcardB, ?_⟩
  intro x hx n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hin : f.val x ∈ B := (hcritical x hx).2.1
  change f.val^[m.succ] x ∈ B
  rw [Function.iterate_succ_apply]
  clear hn
  induction m with
  | zero => exact hin
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hforward ih

end YeChenII
