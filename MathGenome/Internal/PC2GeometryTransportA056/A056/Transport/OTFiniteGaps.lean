import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTProfileConcavity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFiniteGaps

open Set MeasureTheory
namespace A056.Transport.Profile
open SineModel

variable (K N : ℝ) (hK : 0 < K) (hN : 1 < N)
include hK hN

theorem J_interval (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    J K N (b - a) ≤ J K N a + J K N b := by
  have symmJ := (J_regular hK hN).2.1
  have h := (J_concave hK hN).2 a (1 - b) ha (sub_nonneg.mpr hb) (by linarith)
  rw [symmJ b ⟨ha.trans hab, hb⟩, show a + (1 - b) = 1 - (b - a) by ring,
    symmJ (b - a) ⟨sub_nonneg.mpr hab, by linarith⟩] at h
  exact h

theorem J_sum {ι : Type} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hs : (∑ i ∈ s, v i) ≤ 1) :
    J K N (∑ i ∈ s, v i) ≤ ∑ i ∈ s, J K N (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(J_endpoints K N hK hN).1]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hvi := hv i (Finset.mem_insert_self i s)
    have hvs : ∀ j ∈ s, 0 ≤ v j := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    exact ((J_concave hK hN).2 _ _ hvi (Finset.sum_nonneg hvs) hs).trans
      (add_le_add le_rfl (ih hvs (by linarith)))

theorem mass_Icc (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (_hy : y ≤ length K N) :
    (m K N).real (Icc x y) = F K N y - F K N x := by
  letI : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  letI : NullSingletonClass (m K N) := by
    unfold m Specs.A056.Transport.SineModel.m Specs.A056.Transport.Distortion.modelMeasure
    infer_instance
  have he : Icc 0 y \ Icc 0 x = Ioc x y := by
    ext z
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hz,hzy⟩,hn⟩
      exact ⟨lt_of_not_ge fun h => hn ⟨hz,h⟩, hzy⟩
    · rintro ⟨hz,hzy⟩
      exact ⟨⟨hx.trans hz.le,hzy⟩, fun h => hz.not_ge h.2⟩
  change _ = (m K N).real (Icc 0 y) - (m K N).real (Icc 0 x)
  rw [← measureReal_sdiff (Icc_subset_Icc_right hxy) measurableSet_Icc, he]
  exact (measureReal_congr Ioc_ae_eq_Icc).symm

theorem finiteGaps {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ length K N)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => Icc (x i) (y i))) :
    J K N ((m K N).real (⋃ i ∈ s, Icc (x i) (y i))) ≤
      ∑ i ∈ s, (w K N (x i) + w K N (y i)) := by
  letI : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  have hmass := measureReal_biUnion_finset (μ := m K N) hd (fun _ _ => measurableSet_Icc)
  have ht : (m K N).real (⋃ i ∈ s, Icc (x i) (y i)) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [hmass] at ht ⊢
  refine (J_sum K N hK hN s _ (fun _ _ => measureReal_nonneg) ht).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hx,hxy,hy⟩ := hs i hi
  obtain ⟨_,hmono,hbij,_,hinv,_⟩ := F_bijection hK hN
  have hx' : x i ∈ Icc 0 (length K N) := ⟨hx,hxy.trans hy⟩
  have hy' : y i ∈ Icc 0 (length K N) := ⟨hx.trans hxy,hy⟩
  rw [mass_Icc K N hK hN _ _ hx hxy hy]
  refine (J_interval K N hK hN _ _ (hbij.mapsTo hx').1
    (hmono.monotoneOn hx' hy' hxy) (hbij.mapsTo hy').2).trans_eq ?_
  change w K N (invF K N (F K N (x i))) + w K N (invF K N (F K N (y i))) = _
  rw [hinv hx', hinv hy']

end A056.Transport.Profile
