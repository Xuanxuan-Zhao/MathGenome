import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainIntersection
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation

/-! Intersecting strong chains in a fixed ambient algebra (SA04). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open ChainIntersectionSpec (dividingMeet)
open private restrict_simultaneous inter_nonempty_of_isStep
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SimultaneousWitness
open private chainDomain_mono strongInOfChainIndices CoversTuples CoversTuples.mono
  restrictTupleWitnesses matchRecordedClass satImage sameClassOfDividingClass
  memDividingClassOfEq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation

universe u

theorem strongChainSaturation : ChainSaturationSpec.saturationAtDividingStep :=
  saturationAtDividingStep

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

omit [Finite A] in
private theorem closedInter {B D : Set A} (hB : IsSubuniverse M B) (hD : IsSubuniverse M D) :
    IsSubuniverse M (B ∩ D) :=
  fun f a ha => ⟨hB f a (fun i => (ha i).1), hD f a (fun i => (ha i).2)⟩

omit [Finite A] in
private theorem restrictBA {B C D : Set A} {hB : IsSubuniverse M B}
    (hD : IsSubuniverse M D) (hC : BinaryAbsorbsIn hB C) (hne : (C ∩ D).Nonempty) :
    BinaryAbsorbsIn (closedInter hB hD) (C ∩ D) := by
  let f : Hom (closedInter hB hD).algebra hB.algebra :=
    ⟨fun x => ⟨x.val, x.property.1⟩, fun _ _ => rfl⟩
  have heq : f ⁻¹' subsetIn C B = subsetIn (C ∩ D) (B ∩ D) := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property.2⟩, fun hx => hx.1⟩
  have hpre : (f ⁻¹' subsetIn C B).Nonempty := by
    obtain ⟨a, ha, hd⟩ := hne
    exact ⟨⟨a, hC.1 ha, hd⟩, ha⟩
  obtain ⟨hclosed, _, t, ht⟩ := hC.2
  obtain ⟨hc, hn, ht'⟩ := binaryAbsorption_preimage f hclosed ht hpre
  refine ⟨Set.inter_subset_inter_left _ hC.1, ?_⟩
  rw [← heq]
  exact ⟨hc, hn, t, ht'⟩

private theorem restrictCenter {B C D : Set A} {hB : IsSubuniverse M B}
    (hD : IsSubuniverse M D) (hm : IsStrongAmbient M ()) (hC : CenterIn () hB C)
    (hne : (C ∩ D).Nonempty) : CenterIn () (closedInter hB hD) (C ∩ D) := by
  let f : Hom (closedInter hB hD).algebra hB.algebra :=
    ⟨fun x => ⟨x.val, x.property.1⟩, fun _ _ => rfl⟩
  have heq : f ⁻¹' subsetIn C B = subsetIn (C ∩ D) (B ∩ D) := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property.2⟩, fun hx => hx.1⟩
  have hpre : (f ⁻¹' subsetIn C B).Nonempty := by
    obtain ⟨a, ha, hd⟩ := hne
    exact ⟨⟨a, hC.1 ha, hd⟩, ha⟩
  have hm' := hm.subuniverse (closedInter hB hD)
  refine ⟨Set.inter_subset_inter_left _ hC.1, ?_⟩
  rw [← heq]
  exact isCenter_preimage f (fun k => (hm'.1 k).2) hm'.2 hC.2 (Or.inl hpre)

private abbrev WitnessIntersection (M : Algebra (signature n) A) (B D : Set A) : Prop :=
  ∀ {hB : IsSubuniverse M B} {G : Set A}, IsSimultaneous () hB G → (G ∩ D).Nonempty

private abbrev DividingImageAlternative (M : Algebra (signature n) A) (B D : Set A) : Prop :=
  ∀ {η : Congruence M}, Divides () η B →
    quotientImage η (B ∩ D) = quotientImage η B ∨
      ∃ q : Quotient η.toSetoid, quotientImage η (B ∩ D) = {q}

private theorem divides_of_fullImage {B H : Set A} {η : Congruence M}
    (h : Divides () η B) (hHB : H ⊆ B) (hH : IsSubuniverse M H)
    (heq : quotientImage η H = quotientImage η B) : Divides () η H := by
  obtain ⟨hm, hi, hsq, hB, hnt, hba, hc⟩ := h
  refine ⟨hm, hi, fun p hp => hsq ⟨hHB hp.1, hHB hp.2⟩, hH, ?_⟩
  have transfer (X : Set (Quotient η.toSetoid)) (hX : IsSubuniverse η.quotientAlgebra X)
      (hBX : quotientImage η B = X) :
      Nontrivial X ∧ HasNoProperBinaryAbsorber hX.algebra ∧ HasNoProperCenter hX.algebra () := by
    subst X
    exact ⟨hnt, hba, hc⟩
  exact transfer _ (quotientImage_isSubuniverse η hH) heq.symm

private theorem restrictDividing {B C D : Set A} {η : Congruence M} {t : DividingType}
    (hB : IsSubuniverse M B) (hD : IsSubuniverse M D) (himg : DividingImageAlternative M B D)
    (hs : IsDividingStep () t η C B) (hne : (C ∩ D).Nonempty)
    (hproper : C ∩ D ⊂ B ∩ D) : IsDividingStep () t η (C ∩ D) (B ∩ D) := by
  obtain ⟨q, hq⟩ := hs.2.2.2
  have hclass : C ∩ D = (B ∩ D) ∩ η.quotientMap ⁻¹' {q} := by
    rw [hq]
    ext a
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hfull : quotientImage η (B ∩ D) = quotientImage η B := by
    rcases himg hs.1 with h | ⟨r, hr⟩
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := hne
      have haz : η.quotientMap a ∈ quotientImage η (B ∩ D) := ⟨a, hproper.le ha, rfl⟩
      rw [hr] at haz
      have hq' : q = r := by
        rw [hclass] at ha
        exact (Set.mem_singleton_iff.mp ha.2).symm.trans (Set.mem_singleton_iff.mp haz)
      apply hproper.not_ge
      intro x hx
      have hxz : η.quotientMap x ∈ quotientImage η (B ∩ D) := ⟨x, hx, rfl⟩
      rw [hr, ← hq'] at hxz
      rw [hclass]
      exact ⟨hx, hxz⟩
  exact ⟨divides_of_fullImage hs.1 Set.inter_subset_left (closedInter hB hD) hfull,
    hs.2.1, hne, q, hclass⟩

private theorem restrictStepOfIntersection {B C D : Set A} {T : StepType M}
    (hm : IsStrongAmbient M ()) (hB : IsSubuniverse M B) (hD : IsSubuniverse M D)
    (hw : WitnessIntersection M B D) (himg : DividingImageAlternative M B D)
    (hs : IsStep () T C B) (hne : (C ∩ D).Nonempty) :
    IsWeakStep () T (C ∩ D) (B ∩ D) := by
  have hc := IsStep.properSubalgebra hs
  by_cases heq : C ∩ D = B ∩ D
  · exact Or.inl ⟨heq, hm, closedInter hB hD, heq ▸ hne⟩
  have hproper : C ∩ D ⊂ B ∩ D :=
    lt_of_le_of_ne (Set.inter_subset_inter_left _ hc.2.le) heq
  have hsproper : IsProperSubalgebraOf M (C ∩ D) (B ∩ D) :=
    ⟨⟨closedInter hc.1.1 hD, hne⟩, hproper⟩
  apply Or.inr
  cases T with
  | BA =>
    obtain ⟨_, _, _, hba⟩ := hs
    exact ⟨hm, hsproper, closedInter hB hD, restrictBA hD hba hne⟩
  | C =>
    obtain ⟨_, _, _, hc'⟩ := hs
    exact ⟨hm, hsproper, closedInter hB hD, restrictCenter hD hm hc' hne⟩
  | S =>
    obtain ⟨_, _, _, G, hGC, hG⟩ := hs
    have hGD := hw hG
    have hne' : (G ∩ (B ∩ D)).Nonempty := by
      obtain ⟨x, hx, hd⟩ := hGD
      exact ⟨x, hx, hG.1.1 hx, hd⟩
    have h := restrict_simultaneous (hH := closedInter hB hD) hm
      Set.inter_subset_left hne' hG
    have he : G ∩ (B ∩ D) = G ∩ D := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hG.1.1 hx.1, hx.2⟩⟩
    rw [he] at h
    exact ⟨hm, hsproper, closedInter hB hD, G ∩ D, Set.inter_subset_inter_left _ hGC, h⟩
  | D η => exact restrictDividing hB hD himg hs hne hproper
  | L η => exact restrictDividing hB hD himg hs hne hproper
  | PC η => exact restrictDividing hB hD himg hs hne hproper
  | multiple t =>
    obtain ⟨_, _, _, k, η, U, hU, hC⟩ := hs
    let J := {i : Fin k // U i ∩ D ≠ B ∩ D}
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    refine ⟨hm, closedInter hB hD, hsproper, m, fun i => η (e.symm i).val,
      fun i => U (e.symm i).val ∩ D, ?_, ?_⟩
    · intro i
      let j := e.symm i
      have hsub : C ⊆ U j.val := by
        intro x hx
        rw [hC] at hx
        exact Set.mem_iInter.mp hx.2 j.val
      have hnt : (U j.val ∩ D).Nonempty :=
        hne.mono (Set.inter_subset_inter_left _ hsub)
      have hlt : U j.val ∩ D ⊂ B ∩ D := lt_of_le_of_ne
        (Set.inter_subset_inter_left _ (hU j.val).properSubalgebra.2.le) j.property
      exact restrictDividing hB hD himg (hU j.val) hnt hlt
    · ext x
      constructor
      · intro hx
        refine ⟨hproper.le hx, Set.mem_iInter.mpr (fun i => ⟨?_, hx.2⟩)⟩
        have hxC := hx.1
        rw [hC] at hxC
        exact Set.mem_iInter.mp hxC.2 (e.symm i).val
      · rintro ⟨hxBD, hxU⟩
        refine ⟨?_, hxBD.2⟩
        rw [hC]
        refine ⟨hxBD.1, Set.mem_iInter.mpr (fun j => ?_)⟩
        by_cases hj : U j ∩ D = B ∩ D
        · exact (show x ∈ U j ∩ D from hj.symm ▸ hxBD).1
        · have hx' := Set.mem_iInter.mp hxU (e ⟨j, hj⟩)
          simpa only [Equiv.symm_apply_apply] using hx'.1


private def chainPrefix {B E : Set A} (b : Chain M () B E)
    (j : Fin (b.length + 1)) : Chain M () (b.domain j) E where
  ambient := b.ambient
  length := j.val
  domain i := b.domain (i.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))
  first := b.first
  last := rfl
  subalgebra _i := b.subalgebra _
  label i := b.label (i.castLE (Nat.le_of_lt_succ j.isLt))
  chainType _i := b.chainType _
  step i := b.step (i.castLE (Nat.le_of_lt_succ j.isLt))

private theorem bottom_subset_domain {B E : Set A} (b : Chain M () B E)
    (i : Fin (b.length + 1)) : B ⊆ b.domain i := by
  intro x hx
  exact chainDomain_mono b (Fin.le_last i) (b.last.symm ▸ hx)

private theorem meet_le_label {B E : Set A} (b : Chain M () B E)
    {i : Fin b.length} {η : Congruence M} (h : b.label i = .D η) : dividingMeet b ≤ η :=
  sInf_le ⟨i, h⟩

private theorem dividingMeet_rel {B E : Set A} (b : Chain M () B E)
    {a x : A} (ha : a ∈ B) (hx : x ∈ B) : (dividingMeet b).toSetoid a x := by
  apply (Congruence.sInf_rel_iff _ _ _).mpr
  rintro η ⟨i, hi⟩
  have hs := b.step i
  rw [hi] at hs
  exact sameClassOfDividingClass hs.2.2.2
    (bottom_subset_domain b i.succ ha) (bottom_subset_domain b i.succ hx)

private theorem singleton_of_meet_le {B C : Set A} (b : Chain M () B Set.univ)
    (c : Chain M () C Set.univ) {δ : Congruence M} (hne : (B ∩ C).Nonempty)
    (hle : dividingMeet b ⊓ dividingMeet c ≤ δ) :
    ∃ q : Quotient δ.toSetoid, quotientImage δ (B ∩ C) = {q} := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨δ.quotientMap x, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x, hx, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  apply (δ.quotientMap_eq_iff _ _).mpr
  exact Congruence.le_iff.mp hle ((Congruence.inf_rel_iff _ _ _ _).mpr
    ⟨dividingMeet_rel b hy.1 hx.1, dividingMeet_rel c hy.2 hx.2⟩)

private theorem witnessMeetsRestrictedChain {B C : Set A} (b : Chain M () B Set.univ)
    (c : Chain M () C Set.univ)
    (hsteps : ∀ i, IsWeakStep () (c.label i) (c.domain i.succ ∩ B) (c.domain i.castSucc ∩ B)) :
    WitnessIntersection M B C := by
  intro hB G hG
  have hmeet (j : Fin (c.length + 1)) : (G ∩ (c.domain j ∩ B)).Nonempty := by
    induction j using Fin.induction with
    | zero =>
      rw [c.first]
      obtain ⟨a, ha⟩ := hG.1.isNonemptySubalgebra.2
      exact ⟨a, ha, Set.mem_univ a, hG.1.1 ha⟩
    | succ i ih =>
      rcases hsteps i with ⟨heq, _, _⟩ | hs
      · rw [heq]
        exact ih
      · have hr := restrict_simultaneous
          (hH := closedInter (c.subalgebra i.castSucc).1 hB)
          b.ambient Set.inter_subset_right ih hG
        obtain ⟨a, ha, ha'⟩ := inter_nonempty_of_isStep hr (c.chainType i) hs
        exact ⟨a, ha.1, ha'⟩
  obtain ⟨a, ha, ha'⟩ := hmeet (Fin.last c.length)
  rw [c.last] at ha'
  exact ⟨a, ha, ha'.1⟩

private theorem coverThroughStep {B H L : Set A} {δ α : Congruence M} {I : Type}
    [Finite I] (e : I → quotientImage δ B) (he : Function.Surjective e) (i₀ : I)
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H) (hdiv : Divides () δ B)
    {T : StepType M} (ht : StepsSpec.isChainType T) (hs : IsStep () T L H)
    (hLB : (L ∩ B).Nonempty) (hw : WitnessIntersection M H B)
    (hα : ∀ {η}, T = .D η → α ≤ η)
    (hproj : ∀ {η}, T = .D η →
      satImage η δ B H = quotientImage η H ∨ satImage η δ B H = quotientImage η L)
    (hall : CoversTuples δ α B H I) : CoversTuples δ α B L I := by
  cases T with
  | BA =>
    obtain ⟨_, _, _, hba⟩ := hs
    exact restrictTupleWitnesses hB hH hdiv.1 hdiv (Or.inl hba) hLB hall
  | C =>
    obtain ⟨_, _, _, hc⟩ := hs
    exact restrictTupleWitnesses hB hH hdiv.1 hdiv (Or.inr hc) hLB hall
  | S =>
    obtain ⟨_, _, _, G, hG, hG'⟩ := hs
    exact CoversTuples.mono
      (restrictTupleWitnesses hB hH hdiv.1 hdiv (Or.inl hG'.1) (hw hG') hall) hG
  | D η => exact matchRecordedClass e he i₀ hB hH hdiv hs (hα rfl) (hproj rfl) hall
  | L _ | PC _ | multiple _ => exact False.elim ht

private theorem coversAtBottom {B : Set A} (b : Chain M () B Set.univ)
    {δ α : Congruence M} {m : ℕ} (e : Fin m → quotientImage δ B)
    (he : Function.Surjective e) (i₀ : Fin m)
    (hdiv : Divides () δ B) (hnle : ¬ α ≤ δ) (hle : α ≤ dividingMeet b) :
    CoversTuples δ α B B (Fin m) := by
  have hB : IsSubuniverse M B := b.last ▸ (b.subalgebra (Fin.last b.length)).1
  have hne : B.Nonempty := b.last ▸ (b.subalgebra (Fin.last b.length)).2
  have hcover (j : Fin (b.length + 1)) : CoversTuples δ α B (b.domain j) (Fin m) := by
    induction j using Fin.induction with
    | zero =>
      intro q
      obtain ⟨a₀, a, ha⟩ := simultaneousRepresentatives hdiv hnle q
      refine ⟨fun i => ⟨a i, ?_⟩, fun i => (ha i).1,
        fun i j => α.toSetoid.trans' (α.toSetoid.symm' (ha i).2) (ha j).2⟩
      rw [b.first]
      exact Set.mem_univ _
    | succ i ih =>
      have hLB : (b.domain i.succ ∩ B).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, bottom_subset_domain b i.succ hx, hx⟩
      have hw : WitnessIntersection M (b.domain i.castSucc) B := by
        intro _ _ hg
        have hstrong := strongInOfChainIndices b (Fin.le_last i.castSucc)
        rw [b.last] at hstrong
        exact hg.inter_nonempty_of_isStrongIn hstrong
      refine coverThroughStep e he i₀ hB (b.subalgebra i.castSucc).1 hdiv
        (b.chainType i) (b.step i) hLB hw (fun h => hle.trans (meet_le_label b h)) ?_ ih
      intro η hi
      exact (saturationAtDividingStep b i hi δ).1
  simpa only [b.last] using hcover (Fin.last b.length)

private theorem coversAtIntersection {B C : Set A} (b : Chain M () B Set.univ)
    (c : Chain M () C Set.univ) {δ α : Congruence M} {I : Type} [Finite I]
    (e : I → quotientImage δ B) (he : Function.Surjective e) (i₀ : I)
    (hdiv : Divides () δ B) (hle : α ≤ dividingMeet c)
    (hsteps : ∀ i, IsWeakStep () (c.label i) (c.domain i.succ ∩ B) (c.domain i.castSucc ∩ B))
    (hall : CoversTuples δ α B B I) : CoversTuples δ α B (C ∩ B) I := by
  have hB : IsSubuniverse M B := b.last ▸ (b.subalgebra (Fin.last b.length)).1
  have hcover (j : Fin (c.length + 1)) : CoversTuples δ α B (c.domain j ∩ B) I := by
    induction j using Fin.induction with
    | zero => rwa [c.first, Set.univ_inter]
    | succ i ih =>
      rcases hsteps i with ⟨heq, _, _⟩ | hs
      · rw [heq]
        exact ih
      · have hLB : ((c.domain i.succ ∩ B) ∩ B).Nonempty := by
          obtain ⟨x, hx⟩ := (IsStep.properSubalgebra hs).1.2
          exact ⟨x, hx, hx.2⟩
        have hw : WitnessIntersection M (c.domain i.castSucc ∩ B) B := by
          intro _ _ hg
          obtain ⟨x, hx⟩ := hg.1.isNonemptySubalgebra.2
          exact ⟨x, hx, (hg.1.1 hx).2⟩
        refine coverThroughStep e he i₀ hB (closedInter (c.subalgebra i.castSucc).1 hB)
          hdiv (c.chainType i) hs hLB hw (fun h => hle.trans (meet_le_label c h)) ?_ ih
        intro η _
        apply Or.inl
        have hsub : c.domain i.castSucc ∩ B ⊆ saturation δ B := by
          intro x hx
          exact (mem_saturation_iff δ B x).mpr ⟨x, hx.2, δ.toSetoid.refl' x⟩
        exact congrArg (quotientImage η) (Set.inter_eq_right.mpr hsub)
  rw [← c.last]
  exact hcover _


private abbrev DividingImageWithMeet {B C : Set A} (b : Chain M () B Set.univ)
    (c : Chain M () C Set.univ) : Prop :=
  ∀ {δ : Congruence M}, Divides () δ B →
    quotientImage δ (B ∩ C) = quotientImage δ B ∨
      (∃ q : Quotient δ.toSetoid, quotientImage δ (B ∩ C) = {q}) ∧
        dividingMeet b ⊓ dividingMeet c ≤ δ

private theorem DividingImageWithMeet.alternative {B C : Set A}
    {b : Chain M () B Set.univ} {c : Chain M () C Set.univ}
    (h : DividingImageWithMeet b c) : DividingImageAlternative M B C :=
  fun hd => (h hd).imp id And.left

/-- Joint induction. For each step of the second chain, the assertions for its
parent prefix and the first chain supply the restricted step. The resulting
steps both preserve the simultaneous witness and carry the tuple lifts. -/
private theorem intersectionProperties {B C : Set A} (b : Chain M () B Set.univ)
    (c : Chain M () C Set.univ) (hne : (B ∩ C).Nonempty) :
    WitnessIntersection M B C ∧ DividingImageWithMeet b c := by
  classical
  suffices main : ∀ k : ℕ, ∀ {B C : Set A} (b : Chain M () B Set.univ)
      (c : Chain M () C Set.univ), b.length + c.length = k → (B ∩ C).Nonempty →
      WitnessIntersection M B C ∧ DividingImageWithMeet b c from main _ b c rfl hne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B C b c hlen hne
    have hB : IsSubuniverse M B := b.last ▸ (b.subalgebra (Fin.last b.length)).1
    have hsteps (i : Fin c.length) :
        IsWeakStep () (c.label i) (c.domain i.succ ∩ B) (c.domain i.castSucc ∩ B) := by
      let p := chainPrefix c i.castSucc
      have hlt : p.length + b.length < k := by
        change i.val + b.length < k
        have := i.isLt
        omega
      obtain ⟨x, hxB, hxC⟩ := hne
      have hne' : (c.domain i.castSucc ∩ B).Nonempty :=
        ⟨x, bottom_subset_domain c i.castSucc hxC, hxB⟩
      have hp := ih _ hlt p b rfl hne'
      exact restrictStepOfIntersection c.ambient (c.subalgebra i.castSucc).1 hB
        hp.1 (DividingImageWithMeet.alternative hp.2) (c.step i)
        ⟨x, bottom_subset_domain c i.succ hxC, hxB⟩
    refine ⟨witnessMeetsRestrictedChain b c hsteps, ?_⟩
    intro δ hdiv
    let α := dividingMeet b ⊓ dividingMeet c
    by_cases hle : α ≤ δ
    · exact Or.inr ⟨singleton_of_meet_le b c hne hle, hle⟩
    · obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin (quotientImage δ B)
      let e := f.symm
      have he := f.symm.surjective
      obtain ⟨x, hx, _⟩ := hne
      let i₀ := f ⟨δ.quotientMap x, x, hx, rfl⟩
      have hfirst := coversAtBottom b e he i₀ hdiv hle (inf_le_left : α ≤ dividingMeet b)
      have hfinal := coversAtIntersection b c e he i₀ hdiv (inf_le_right : α ≤ dividingMeet c)
        hsteps hfirst
      apply Or.inl
      refine Set.Subset.antisymm (Set.image_mono Set.inter_subset_left) ?_
      intro q hq
      obtain ⟨a, ha, _⟩ := hfinal (fun _ => ⟨q, hq⟩)
      exact ⟨(a i₀).val, ⟨(a i₀).property.2, (a i₀).property.1⟩, ha i₀⟩

theorem simultaneousMeetsStrong : ChainIntersectionSpec.simultaneousMeetsStrong := by
  intro n A _ M B C G hB hBS hCS hne hG
  obtain ⟨b⟩ := hBS
  obtain ⟨c⟩ := hCS
  exact (intersectionProperties b c hne).1 hG

theorem intersectionDividingImage : ChainIntersectionSpec.intersectionDividingImage := by
  intro n A _ M B C b c δ hdiv hne
  exact (intersectionProperties b c hne).2 hdiv

theorem restrictStrongStep : ChainIntersectionSpec.restrictStrongStep := by
  classical
  intro n A _ M B C D T hB hD hs
  by_cases he : C ∩ D = ∅
  · exact Or.inl he
  apply Or.inr
  obtain ⟨b⟩ := hB
  obtain ⟨d⟩ := hD
  have hne := Set.nonempty_iff_ne_empty.mpr he
  have hi := intersectionProperties b d
    (hne.mono (Set.inter_subset_inter_left _ (IsStep.properSubalgebra hs).2.le))
  have hBc : IsSubuniverse M B := b.last ▸ (b.subalgebra (Fin.last b.length)).1
  have hDc : IsSubuniverse M D := d.last ▸ (d.subalgebra (Fin.last d.length)).1
  exact restrictStepOfIntersection b.ambient hBc hDc hi.1
    (DividingImageWithMeet.alternative hi.2) hs hne

private theorem strongIn_appendWeakStep {B H L : Set A} {T : StepType M}
    (h : IsStrongIn M () H B) (ht : StepsSpec.isChainType T)
    (hs : IsWeakStep () T L H) : IsStrongIn M () L B := by
  rcases hs with ⟨rfl, _, _⟩ | hs
  · exact h
  obtain ⟨c⟩ := h
  have hL := (IsStep.properSubalgebra hs).1
  let domain : Fin (c.length + 2) → Set A := Fin.snoc c.domain L
  let label : Fin (c.length + 1) → StepType M := Fin.snoc c.label T
  have domain_old (j : Fin (c.length + 1)) : domain j.castSucc = c.domain j :=
    Fin.snoc_castSucc _ _ _
  have domain_last : domain (Fin.last (c.length + 1)) = L := Fin.snoc_last _ _
  have label_old (j : Fin c.length) : label j.castSucc = c.label j :=
    Fin.snoc_castSucc _ _ _
  have label_last : label (Fin.last c.length) = T := Fin.snoc_last _ _
  refine ⟨{ ambient := c.ambient
            length := c.length + 1
            domain := domain
            first := (domain_old 0).trans c.first
            last := domain_last
            subalgebra := ?_
            label := label
            chainType := ?_
            step := ?_ }⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [domain_last]
      exact hL
    · rw [domain_old]
      exact c.subalgebra j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [label_last]
      exact ht
    · rw [label_old]
      exact c.chainType j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change StepsSpec.isStep () (label (Fin.last c.length))
        (domain (Fin.last (c.length + 1))) (domain (Fin.last c.length).castSucc)
      rw [label_last, domain_last, domain_old, c.last]
      exact hs
    · rw [label_old, ← Fin.castSucc_succ, domain_old, domain_old]
      exact c.step j

private theorem strongIntersection_right {B D : Set A} (b : Chain M () B Set.univ)
    (d : Chain M () D Set.univ) (hne : (B ∩ D).Nonempty) :
    IsStrongIn M () (B ∩ D) D := by
  have hD : IsNonemptySubalgebra M D := d.last ▸ d.subalgebra (Fin.last d.length)
  have hchain (j : Fin (b.length + 1)) : IsStrongIn M () (b.domain j ∩ D) D := by
    induction j using Fin.induction with
    | zero =>
      rw [b.first, Set.univ_inter]
      exact IsStrongIn.refl d.ambient hD
    | succ i ih =>
      have hs : IsStep () (b.label i) (b.domain i.succ) (b.domain i.castSucc) := b.step i
      have hr := restrictStrongStep ⟨chainPrefix b i.castSucc⟩ ⟨d⟩ hs
      rcases hr with he | hstep
      · obtain ⟨x, hxB, hxD⟩ := hne
        have hx : x ∈ b.domain i.succ ∩ D := ⟨bottom_subset_domain b i.succ hxB, hxD⟩
        rw [he] at hx
        exact hx.elim
      · exact strongIn_appendWeakStep ih (b.chainType i) hstep
  simpa only [b.last] using hchain (Fin.last b.length)

theorem strongIntersection : ChainIntersectionSpec.strongIntersection := by
  intro n A _ M B D hB hD hne
  obtain ⟨b⟩ := hB
  obtain ⟨d⟩ := hD
  refine ⟨?_, strongIntersection_right b d hne⟩
  have hne' : (D ∩ B).Nonempty := by simpa only [Set.inter_comm] using hne
  change IsStrongIn M () (B ∩ D) B
  rw [Set.inter_comm B D]
  exact strongIntersection_right d b hne'

end TopicsUA.CSP.Strong
