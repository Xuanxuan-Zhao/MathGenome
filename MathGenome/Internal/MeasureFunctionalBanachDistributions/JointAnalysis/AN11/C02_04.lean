import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PairSlices
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Set P102.U4 P102.U4.DistributionInterchange
open scoped ContDiff Topology
namespace JointAnalysis.AN11
namespace Tensor
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private horizontal vertical from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PairSlices

variable {a b c : ℕ} {U : Opens (Space a)} {V : Opens (Space b)} {W : Opens (Space c)}
  (E : Space c ≃L[ℝ] Space a × Space b)

private lemma wordBound {M : Compacts (Space c)} (F : FixedSupport c ℂ M)
    (l : List (Fin c)) (r : ℕ) (hl : l.length ≤ r) (z : Space c) :
    ‖directionalWord F (l.map (coordinateVector c)) z‖ ≤ coordinateSupSeminorm ℂ M r F := by
  have h := apply_nonneg (coordinateSupSeminorm ℂ M r) F
  by_cases hz : z ∈ M
  · rw [← partialWord_eq_directionalWord]
    have hp : ((l : Multiset (Fin c)).sort (· ≤ ·)).Perm l :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    rw [← partialWord_perm F.contDiff hp]
    exact (multiIndexSeminormFormula c ℂ M r F _ h).mp le_rfl l hl z hz
  · rw [image_eq_zero_of_notMem_tsupport (fun ht =>
      hz (F.tsupport_subset (directionalWord_tsupport_subset _ ht))), norm_zero]
    exact h

def Axes : Prop :=
  ∃ (i : Fin a → Fin c) (j : Fin b → Fin c),
    (∀ k, E (coordinateVector c (i k)) = (coordinateVector a k, 0)) ∧
    (∀ k, E (coordinateVector c (j k)) = (0, coordinateVector b k))

private lemma mixedBound (he : Axes E) {M : Compacts (Space c)} (F : FixedSupport c ℂ M)
    {m n : ℕ} (α : MultiIndex a) (ha : α.card ≤ m) (β : MultiIndex b) (hb : β.card ≤ n)
    (x : Space a) (y : Space b) :
    ‖multiPartial (fun t => multiPartial (fun z => F (E.symm (z,t))) α x) β y‖ ≤
      coordinateSupSeminorm ℂ M (m+n) F := by
  obtain ⟨i,j,hi,hj⟩ := he
  have hi' (k) : E.symm (coordinateVector a k, 0) = coordinateVector c (i k) :=
    E.symm_apply_eq.mpr (hi k).symm
  have hj' (k) : E.symm (0, coordinateVector b k) = coordinateVector c (j k) :=
    E.symm_apply_eq.mpr (hj k).symm
  let f := fun p => F (E.symm p)
  have hf : ContDiff ℝ ∞ f := F.contDiff.comp E.symm.contDiff
  change ‖multiPartial (fun t => multiPartial (fun z => f (z,t)) α x) β y‖ ≤ _
  simp only [multiPartial, partialWord_eq_directionalWord, horizontal hf,
    vertical (directionalWord_contDiff hf _), ← directionalWord_append]
  unfold f
  erw [directionalWord_comp_linear F.contDiff E.symm.toContinuousLinearMap]
  have h := wordBound F ((β.sort (· ≤ ·)).map j ++ (α.sort (· ≤ ·)).map i)
    (m+n) (by simp; omega) (E.symm (x,y))
  simpa only [List.map_append, List.map_map, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, hi', hj'] using h


variable (u : DistributionSpace ℂ U) (v : DistributionSpace ℂ V)
  (hW : ∀ z, z ∈ W ↔ (E z).1 ∈ U ∧ (E z).2 ∈ V)

def Slice (F : TestSpace ℂ W) (ψ : TestSpace ℂ U) : Prop :=
  ∀ x : Space a, ∃ φ : TestSpace ℂ V, (∀ y, φ y = F (E.symm (x,y))) ∧ ψ x = v φ

include hW in
private theorem stage (he : Axes E) (M : Compacts (Space c)) (hM : (M : Set (Space c)) ⊆ W) :
    ∃ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ F : FixedSupport c ℂ M, ∃ ψ : TestSpace ℂ U,
      Slice E v (stageInclusion ℂ hM F) ψ ∧
      ‖u ψ‖ ≤ C * coordinateSupSeminorm ℂ M r F := by
  let K : Compacts (Space a) := ⟨_, M.isCompact.image E.continuous.fst⟩
  let L : Compacts (Space b) := ⟨_, M.isCompact.image E.continuous.snd⟩
  have hK : (K : Set (Space a)) ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((hW z).mp (hM hz)).1
  have hL : (L : Set (Space b)) ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((hW z).mp (hM hz)).2
  obtain ⟨m,A,hA,hu⟩ := (AN07.localOrder a ℂ U u.toLinearMap).mp u.continuous K hK
  obtain ⟨n,B,hB,hv⟩ := (AN07.localOrder b ℂ V v.toLinearMap).mp v.continuous L hL
  refine ⟨m+n,A*B,mul_nonneg hA hB,?_⟩
  intro F
  have hs : Function.support (fun p => F (E.symm p)) ⊆ (K : Set (Space a)) ×ˢ (L : Set (Space b)) := by
    intro p hp
    have hz := F.tsupport_subset (subset_tsupport F (a := E.symm p) hp)
    exact ⟨⟨_,hz,congrArg Prod.fst (E.apply_symm_apply p)⟩,
      ⟨_,hz,congrArg Prod.snd (E.apply_symm_apply p)⟩⟩
  obtain ⟨ψ,pass,bound⟩ := pairSlices K L hK hL v n B hB hv _
    (F.contDiff.comp E.symm.contDiff) hs
  refine ⟨stageInclusion ℂ hK ψ, ?_, ?_⟩
  · intro x
    obtain ⟨φ,hφ,hψ⟩ := pass 0 x
    simp only [multiPartial, Multiset.sort_zero, partialWord] at hφ hψ
    exact ⟨stageInclusion ℂ hL φ,hφ,hψ⟩
  · rw [mul_assoc]
    exact (hu ψ).trans (mul_le_mul_of_nonneg_left (bound m _ (apply_nonneg _ _)
      fun α ha β hb x _ y _ => mixedBound E he F α ha β hb x y) hA)


private theorem unique {F : TestSpace ℂ W} {ψ χ : TestSpace ℂ U}
    (h : Slice E v F ψ) (k : Slice E v F χ) : ψ = χ := by
  apply TestFunction.ext
  intro x
  obtain ⟨φ,hφ,hx⟩ := h x
  obtain ⟨θ,hθ,hy⟩ := k x
  rw [hx,hy,show φ = θ from TestFunction.ext fun y => (hφ y).trans (hθ y).symm]

include hW in
theorem construct (he : Axes E) :
    ∃ T : DistributionSpace ℂ W, IteratedPairing E.symm u v T := by
  have ex (F : TestSpace ℂ W) : ∃ ψ : TestSpace ℂ U, Slice E v F ψ := by
    let M : Compacts (Space c) := ⟨tsupport F,F.hasCompactSupport⟩
    let f : FixedSupport c ℂ M := .of_support_subset F.contDiff (subset_tsupport F)
    obtain ⟨_,_,_,h⟩ := stage E u v hW he M F.tsupport_subset
    obtain ⟨ψ,hψ,_⟩ := h f
    exact ⟨ψ,hψ⟩
  choose g hg using ex
  let G : TestSpace ℂ W →ₗ[ℂ] TestSpace ℂ U :=
    { toFun := g
      map_add' := by
        intro F H
        apply unique E v (hg _)
        intro x
        obtain ⟨φ,hφ,hx⟩ := hg F x
        obtain ⟨θ,hθ,hy⟩ := hg H x
        refine ⟨φ+θ,fun y => congrArg₂ (· + ·) (hφ y) (hθ y),?_⟩
        rw [map_add]
        exact congrArg₂ (· + ·) hx hy
      map_smul' := by
        intro r F
        apply unique E v (hg _)
        intro x
        obtain ⟨φ,hφ,hx⟩ := hg F x
        refine ⟨r • φ,fun y => congrArg (r • ·) (hφ y),?_⟩
        rw [map_smul]
        exact congrArg (r • ·) hx }
  let T := u.toLinearMap.comp G
  have hc : Continuous T := by
    apply (AN07.localOrder c ℂ W T).mpr
    intro M hM
    obtain ⟨r,C,hC,h⟩ := stage E u v hW he M hM
    refine ⟨r,C,hC,?_⟩
    intro F
    obtain ⟨ψ,hψ,hbound⟩ := h F
    rw [unique E v hψ (hg _)] at hbound
    exact hbound
  exact ⟨⟨T,hc⟩, fun F => ⟨g F,rfl,hg F⟩⟩


variable {u v E} {T : DistributionSpace ℂ W}

theorem separated (ht : IteratedPairing E.symm u v T)
    (F : TestSpace ℂ W) (f : TestSpace ℂ U) (g : TestSpace ℂ V)
    (h : ∀ x y, F (E.symm (x,y)) = f x * g y) : T F = u f * v g := by
  obtain ⟨ψ,hψ,hs⟩ := ht F
  have h' : Slice E v F (v g • f) := by
    intro x
    refine ⟨f x • g,fun y => (h x y).symm,?_⟩
    rw [map_smul]
    exact mul_comm _ _
  rw [hψ, unique E v hs h',map_smul,smul_eq_mul,mul_comm]

include hW in
theorem projection (ht : IteratedPairing E.symm u v T) {z} (hz : z ∈ relativeSupport T) :
    (E z).1 ∈ relativeSupport u := by
  refine ⟨((hW z).mp hz.1).1, fun hx => hz.2 ?_⟩
  obtain ⟨_,ho,_,hv,_⟩ := AN07.largestVanishing a ℂ U u
  refine mem_sUnion.mpr ⟨(W : Set (Space c)) ∩ (fun p => (E p).1) ⁻¹' vanishingRegion u,
    ⟨W.isOpen.inter (ho.preimage E.continuous.fst),inter_subset_left,?_⟩,hz.1,hx⟩
  intro F hF
  obtain ⟨ψ,hψ,hs⟩ := ht F
  rw [hψ]
  apply hv
  have hc : IsCompact (tsupport F) := F.hasCompactSupport
  apply Subset.trans _ (show (fun p => (E p).1) '' tsupport F ⊆ vanishingRegion u from
    image_subset_iff.mpr fun _ hp => (hF hp).2)
  apply closure_minimal _ (hc.image E.continuous.fst).isClosed
  intro x h
  obtain ⟨φ,hφ,he⟩ := hs x
  by_contra hn
  apply h
  have zero : φ = 0 := by
    apply TestFunction.ext
    intro y
    rw [hφ]
    exact image_eq_zero_of_notMem_tsupport fun ht' =>
      hn ⟨_,ht',congrArg Prod.fst (E.apply_symm_apply (x,y))⟩
  rw [he,zero,map_zero]

theorem witness {x : Space a} (hx : x ∈ relativeSupport u)
    {A : Set (Space a)} (ho : IsOpen A) (ha : x ∈ A) :
    ∃ f : TestSpace ℂ U, tsupport f ⊆ A ∧ u f ≠ 0 := by
  by_contra! hn
  exact hx.2 (mem_sUnion.mpr ⟨A ∩ (U : Set (Space a)),
    ⟨ho.inter U.isOpen,inter_subset_right,
      fun f hf => hn f (hf.trans inter_subset_left)⟩,ha,hx.1⟩)

open AN07 (splitCoords productOpen)

theorem lower {S : DistributionSpace ℂ (productOpen U V)}
    (ht : IteratedPairing (splitCoords a b).symm u v S) :
    splitCoords a b ⁻¹' (relativeSupport u ×ˢ relativeSupport v) ⊆ relativeSupport S := by
  intro z hz
  refine ⟨⟨hz.1.1,hz.2.1⟩,?_⟩
  intro h
  obtain ⟨_,ho,_,hv,_⟩ := AN07.largestVanishing _ ℂ _ S
  let E := splitCoords a b
  have hn : E.symm ⁻¹' vanishingRegion S ∈ 𝓝 ((E z).1,(E z).2) :=
    (ho.preimage E.symm.continuous).mem_nhds
      (show E.symm (E z) ∈ vanishingRegion S by rwa [E.symm_apply_apply])
  obtain ⟨A,B,hA,hx,hB,hy,hsub⟩ := mem_nhds_prod_iff'.mp hn
  obtain ⟨f,hf,huf⟩ := witness hz.1 hA hx
  obtain ⟨g,hg,hvg⟩ := witness hz.2 hB hy
  obtain ⟨P,hP⟩ := AN07.existsProductTests a b ℂ U V
  have hzero := hv (P f g) (by
    intro w hw
    have hm := (hP f g).2.1 hw
    have h' : E.symm (E w) ∈ vanishingRegion S := hsub ⟨hf hm.1,hg hm.2⟩
    rwa [E.symm_apply_apply] at h')
  rw [separated ht _ f g (by intro x y; rw [(hP f g).1,
    ContinuousLinearEquiv.apply_symm_apply])] at hzero
  exact mul_ne_zero huf hvg hzero


theorem determine (S R : DistributionSpace ℂ (productOpen U V))
    (h : ∀ (F : TestSpace ℂ (productOpen U V)) (f : TestSpace ℂ U) (g : TestSpace ℂ V),
      (∀ z, F z = f (splitCoords a b z).1 * g (splitCoords a b z).2) → S F = R F) :
    S = R := by
  have hs : AN07.productSpan U V ≤ LinearMap.ker (S - R).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro F ⟨f,g,hfg⟩
    exact sub_eq_zero.mpr (h F f g hfg)
  apply ContinuousLinearMap.ext
  intro F
  obtain ⟨M,hM,x,s,rfl,hm,ht⟩ := AN07.productApproximation a b U V F
  have ht' := ((stageInclusion ℂ hM).continuous.continuousAt.tendsto.comp ht)
  exact tendsto_nhds_unique_of_eventuallyEq (S.continuous.continuousAt.tendsto.comp ht')
    (R.continuous.continuousAt.tendsto.comp ht')
    (Filter.Eventually.of_forall fun i => sub_eq_zero.mp (hs (hm i)))

end Tensor

open AN07 (splitCoords productOpen)
open Tensor
open private coordL coordR from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests

theorem tensorProduct : Expected.tensorProduct := by
  intro a b U V u v
  let E := splitCoords a b
  let D := E.trans (ContinuousLinearEquiv.prodComm ℝ (Space a) (Space b))
  have he : Axes E := ⟨Fin.castAdd b,Fin.natAdd a,coordL,coordR⟩
  have hd : Axes D := by
    refine ⟨Fin.natAdd a,Fin.castAdd b,?_,?_⟩
    · intro k
      exact congrArg Prod.swap (coordR (a := a) k)
    · intro k
      exact congrArg Prod.swap (coordL (b := b) k)
  have hw (z) : z ∈ productOpen U V ↔ (E z).1 ∈ U ∧ (E z).2 ∈ V := Iff.rfl
  have hw' (z) : z ∈ productOpen U V ↔ (D z).1 ∈ V ∧ (D z).2 ∈ U := and_comm
  obtain ⟨S,hs⟩ := construct E u v hw he
  obtain ⟨R,hr⟩ := construct D v u hw' hd
  have eq : S = R := by
    apply determine
    intro F f g h
    have h' (x y) : F (E.symm (x,y)) = f x * g y := by
      rw [h]
      change f (E (E.symm (x,y))).1 * g (E (E.symm (x,y))).2 = _
      rw [E.apply_symm_apply]
    rw [separated hs F f g h', separated hr F g f
      (fun y x => (h' x y).trans (mul_comm _ _)), mul_comm]
  subst R
  exact ⟨S,hs,hr,Subset.antisymm (fun _ hz =>
    ⟨projection hw hs hz,projection hw' hr hz⟩) (lower hs)⟩

end JointAnalysis.AN11
