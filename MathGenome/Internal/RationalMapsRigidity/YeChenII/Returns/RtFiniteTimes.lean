import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFiniteTimes
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import Batteries.Tactic.OpenPrivate

namespace YeChenII

open Set GermSpec
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private componentwiseNonconstant_of_injOn degree_one_of_injOn inverse_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private normalOn_pullback from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem iterate_sphere_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
  obtain ⟨r, hr⟩ := rat_iterate f n
  change Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n)
  rw [← hr]
  exact rat_holomorphic r

private theorem injOn_iterate_prefix {d : ℕ} (f : Rat d) {U : Set S} {n m : ℕ}
    (hnm : n ≤ m) (hm : InjOn (ratIterate f m) U) : InjOn (ratIterate f n) U := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
  intro x hx y hy he
  apply hm hx hy
  change f.val^[n] x = f.val^[n] y at he
  change f.val^[m] x = f.val^[m] y
  rw [hk, Nat.add_comm n k, Function.iterate_add_apply, Function.iterate_add_apply, he]

private theorem iterate_image_avoids_critical {d : ℕ} (f : Rat d) {U : Set S}
    (hU : IsOpen U) (n : ℕ) (hi : InjOn (ratIterate f n) U)
    (hs : InjOn (ratIterate f (n + 1)) U) {p : S}
    (hp : p ∈ criticalSet univ f.val) : p ∉ ratIterate f n '' U := by
  have hh := holomorphic_restrict (iterate_sphere_holomorphic f n) hU (subset_univ U)
  have hnonconstant := componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere) hU hi
  have hopen := Germs.open_image hh hnonconstant hU Subset.rfl
  have hf : InjOn f.val (ratIterate f n '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have he : x = y := hs hx hy (by
      change f.val^[n.succ] x = f.val^[n.succ] y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hxy)
    exact congrArg (ratIterate f n) he
  intro hmem
  have hdeg : localDegree f.val p = 1 :=
    degree_one_of_injOn (M := .sphere) (N := .sphere)
      (holomorphic_restrict (rat_holomorphic f) hopen (subset_univ _)) hf hmem
  change p ∈ {x : S | x ∈ (univ : Set S) ∧ 1 < localDegree f.val x} at hp
  exact (not_lt_of_ge hdeg.le) hp.2

theorem finiteUnivalentIterateTimes : RtFiniteTimesSpec.finiteUnivalentIterateTimes_type := by
  classical
  intro d f hd Y a r hr hY hJ
  let B : Set ℂ := disk a r
  let U : Set S := Y '' B
  let e : S → ℂ := LimitSpec.chartInverse B Y
  have hYh : Holomorphic (M := .plane) (N := .sphere) B Y := hY.1
  have hYi : InjOn Y B := hY.2
  have hE := inverse_holomorphic hYh hYi
  have hE' := (Germs.holomorphic_iff (M := .sphere) (N := .plane) U e).mp hE
  have heB : MapsTo e U B := (surjOn_image Y B).mapsTo_invFunOn
  have hYe : RightInvOn e Y U := (surjOn_image Y B).rightInvOn_invFunOn
  by_contra hfin
  have hall : ∀ n, InjOn (ratIterate f n) U := by
    intro n
    obtain ⟨m, hm, hnm⟩ := Set.Infinite.exists_gt hfin n
    exact injOn_iterate_prefix f hnm.le hm.2.2
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  have hsep : 0 < DiskSpec.sphericalDist p q := by
    obtain ⟨metric, _, hdist, _⟩ := sphericalMetric
    rw [← hdist p q]
    exact (@dist_pos S metric p q).mpr hpq
  have hfamily : ∀ n, ratIterate f n ∘ Y ∈ GeomDistortionSpec.family B (DiskSpec.sphericalDist p q) := by
    intro n
    have hmaps : MapsTo Y B U := mapsTo_image Y B
    have hhol := Germs.holomorphic_comp hYh (iterate_sphere_holomorphic f n)
      (mapsTo_univ Y B)
    refine ⟨⟨hhol, (hall n).comp hYi hmaps⟩, p, q, ?_, ?_, le_rfl⟩
    · rw [Set.image_comp]
      exact iterate_image_avoids_critical f hE'.1 n (hall n) (hall (n + 1)) hp
    · rw [Set.image_comp]
      exact iterate_image_avoids_critical f hE'.1 n (hall n) (hall (n + 1)) hq
  have hnorm : NormalOn U (iterateFamily f) :=
    normalOn_pullback (sphericalDistortionNormal a r _ hr hsep) hE'.1
      (fun y hy => (hE'.2 y hy).1.continuousWithinAt) heB (by
        rintro _ ⟨n, rfl⟩
        exact ⟨ratIterate f n ∘ Y, hfamily n, fun y hy => by
          change ratIterate f n y = ratIterate f n (Y (e y))
          rw [hYe hy]⟩)
  obtain ⟨x, hxU, hxJ⟩ := hJ
  exact hxJ (mem_sUnion_of_mem hxU hnorm)

theorem finiteUnivalentIterateTimes_subdisk :
    RtFiniteTimesSpec.finiteUnivalentIterateTimes_subdisk_type := by
  intro d f hd Y U a r hr hBU hY hJ
  have hYh : Holomorphic (M := .plane) (N := .sphere) U Y := hY.1
  have hB := holomorphic_restrict hYh Metric.isOpen_ball hBU
  have hBi : InjOn Y (disk a r) := hY.2.mono hBU
  have hfin := finiteUnivalentIterateTimes f hd Y a r hr ⟨hB, hBi⟩ hJ
  have hnonconstant := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    Metric.isOpen_ball hBi
  have hopen := Germs.open_image hB hnonconstant Metric.isOpen_ball Subset.rfl
  apply hfin.subset
  rintro n ⟨hn, hcomp⟩
  refine ⟨hn, holomorphic_restrict (iterate_sphere_holomorphic f n) hopen (subset_univ _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  exact congrArg Y (hcomp hx hy he)

end YeChenII
