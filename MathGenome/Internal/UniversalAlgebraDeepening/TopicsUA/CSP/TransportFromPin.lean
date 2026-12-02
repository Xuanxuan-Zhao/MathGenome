import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TransportFromPin
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinAndCrucialTableWitness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorptionInPrimeSpaces
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.LinearBridgeRecognition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.TableProjections

/-! Transport of a pin through the joined-instance and separated-row-block witnesses. -/

namespace TopicsUA.CSP.TransportFromPin

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open FailingStrongCapsSpec
open PinAndCrucialTableWitnessSpec

open private chainPrefix from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private chainDomain_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation
open private pi_strongAmbient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages
open private theta_compatible liftTheta liftTheta_mem strong_top strong_nonempty
  twoCapsObstruction pairBridge lower_self lower_of_ne lower_le
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinAndCrucialTableWitness

set_option backward.isDefEq.respectTransparency false

universe u v w

private theorem firstFailure {m : ℕ} (P : Fin (m + 1) → Prop)
    (h₀ : P 0) (h₁ : ¬ P (Fin.last m)) :
    ∃ j : Fin m, P j.castSucc ∧ ¬ P j.succ := by
  classical
  let h : ∃ j, ¬ P j := ⟨_, h₁⟩
  let i := Fin.find (fun j => ¬ P j) h
  have hi : ¬ P i := Fin.find_spec (p := fun j => ¬ P j) h
  have hpos : i.val ≠ 0 := fun e => hi (show P i from (Fin.ext e : i = 0).symm ▸ h₀)
  let j : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
  have he : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have hlt : j.castSucc < i := by
    change i.val - 1 < i.val
    omega
  exact ⟨j, Classical.not_not.mp (Fin.find_min (p := fun j => ¬ P j) h hlt), he.symm ▸ hi⟩

section SplittingPin

variable {n : ℕ} {X Y : Type u} [Finite X] [Finite Y]
variable {M : Algebra (signature n) X} {N : Algebra (signature n) Y}

private theorem dividingClass_of_label {T : StepType M} {ξ : Congruence M}
    {B C : Set X} (hξ : dividingCongruence T = some ξ)
    (hT : isStep () T C B) : dividingClass ξ C B := by
  cases T <;> simp [dividingCongruence] at hξ
  all_goals
    subst ξ
    exact hT.2.2.2

private theorem same_dividing_type {ν : Congruence M} {t : DividingType}
    {B C : Set X} {H G : Set Y} {T : StepType M} {L : StepType N}
    (ht : t = .PC ∨ t = .L) (hν : dividingType t ν)
    (hT : isStep () T C B) (hL : isStep () L G H) (hr : Resolves (.D ν) T)
    (hk : stepKind T = stepKind L) :
    dividingCongruence T = some ν ∧
      ∃ η, dividingCongruence L = some η ∧ dividingType t η := by
  rcases hr with rfl | rfl
  · rcases ht with rfl | rfl
    · exact (hν.2 hT.2.1.2).elim
    · cases L <;> simp [stepKind] at hk
      exact ⟨rfl, _, rfl, hL.2.1⟩
  · rcases ht with rfl | rfl
    · cases L <;> simp [stepKind] at hk
      exact ⟨rfl, _, rfl, hL.2.1⟩
    · exact (hT.2.1.2 hν.2).elim

omit [Finite X] in
private theorem dividing_comap_contains {ω : Congruence M}
    {K : StepType ω.quotientAlgebra} {L : StepType M} {η : Congruence M}
    (hresolve : Resolves (Strong.stepTypeComap ω.quotientMap K) L)
    (hη : dividingCongruence L = some η) (hK : isChainType K) : ω ≤ η := by
  have hcomap (δ : Congruence ω.quotientAlgebra) : ω ≤ Congruence.comap ω.quotientMap δ := by
    intro a b hab
    change δ (ω.quotientMap a) (ω.quotientMap b)
    rw [(ω.quotientMap_eq_iff a b).mpr hab]
  cases K with
  | BA | C | S =>
    change L = _ at hresolve
    subst L
    cases hη
  | D δ =>
    change L = .L _ ∨ L = .PC _ at hresolve
    rcases hresolve with rfl | rfl
    all_goals
      have he := Option.some.inj hη
      rw [← he]
      exact hcomap δ
  | L _ | PC _ | multiple _ => exact False.elim hK

end SplittingPin

section RowBlock

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ j, Algebra (signature n) (D j)}
variable {I : TableInstance D} {k : I.Index} {x : (I.table k).scope}
variable {ω : Congruence (A x.val)}

/-- The first failing stage on a pulled-back quotient chain has congruence
exactly the original row congruence. -/
private theorem first_block_failure [∀ j, Finite (D j)]
    {W : ∀ j, Set (D j)} {y : V} {G : Set (D y)}
    {q : Quotient ω.toSetoid}
    (hω : Bridges.Spec.IsIrreducible ω)
    (hE : isStrong (A x.val) () (ω.quotientMap ⁻¹' {q}))
    (hyes : Meets (theta I k x ω) (thetaCaps x.val (lower W y G) (ω.quotientMap ⁻¹' {q})))
    (hno : ¬ (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ lower W y G j) ∧
      a (some x.val) ∈ ω.quotientMap ⁻¹' {q} ∧ a none ∈ ω.quotientMap ⁻¹' {q})) :
    ∃ (H H' : Set (D x.val)) (K : StepType (A x.val)),
      isStrong (A x.val) () H ∧ isChainType K ∧ isStep () K H' H ∧
      (ω.quotientMap ⁻¹' {q}) ⊆ H' ∧
      (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ lower W y G j) ∧
        a (some x.val) ∈ H ∧ a none ∈ ω.quotientMap ⁻¹' {q}) ∧
      (¬ ∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ lower W y G j) ∧
        a (some x.val) ∈ H' ∧ a none ∈ ω.quotientMap ⁻¹' {q}) ∧
      (∀ K' η, Resolves K K' → dividingCongruence K' = some η →
        isStep () K' H' H → η = ω) := by
  classical
  let E : Set (D x.val) := ω.quotientMap ⁻¹' {q}
  have hf := ω.quotientMap_surjective
  have hq : isStrong ω.quotientAlgebra () {q} := by
    have h := Strong.strong_chain_image ω.quotientMap hf (strong_top hE) hE
    rwa [Set.image_univ, Set.range_eq_univ.mpr hf, Set.image_preimage_eq _ hf] at h
  let c := hq.some
  let H (i : Fin (c.length + 1)) : Set (D x.val) := ω.quotientMap ⁻¹' c.domain i
  let P (i : Fin (c.length + 1)) := ∃ a ∈ theta I k x ω,
    (∀ j, a (some j) ∈ lower W y G j) ∧ a (some x.val) ∈ H i ∧ a none ∈ E
  have htop : H 0 = Set.univ := by simp [H, c.first]
  have hlast : H (Fin.last c.length) = E := congrArg (Set.preimage ω.quotientMap) c.last
  have hp₀ : P 0 := by
    obtain ⟨a, ha, hc⟩ := hyes
    exact ⟨a, ha, fun j => hc (some j), htop.symm ▸ Set.mem_univ _, hc none⟩
  have hp₁ : ¬ P (Fin.last c.length) := by simpa only [P, hlast] using hno
  obtain ⟨i, hh, hh'⟩ := firstFailure P hp₀ hp₁
  have he : E ⊆ H i.succ := hlast ▸
    Set.preimage_mono (chainDomain_mono c (Fin.le_last i.succ))
  have hc := c.chainType i
  have hm := hE.some.ambient
  let K := Strong.stepTypeComap ω.quotientMap (c.label i)
  have hK : isChainType K := by
    unfold K
    cases hi : c.label i <;> rw [hi] at hc <;> exact hc
  have hs : isStep () K (H i.succ) (H i.castSucc) :=
    Strong.IsStep.preimage ω.quotientMap hf hm (c.step i)
  refine ⟨_, _, K, Strong.IsStrong.preimage ω.quotientMap hf hm ⟨chainPrefix c i.castSucc⟩,
    hK, hs, he, hh, hh', ?_⟩
  intro K' η hr hη hKs
  have hle := dividing_comap_contains hr hη hc
  by_contra hne
  have hext : Bridges.Spec.congruenceGraph η ∈ Bridges.Spec.strictExtensions ω := by
    refine ⟨Bridges.congruenceGraph_compatible η, ?_, ?_⟩
    · intro a b c d hab hcd h
      exact η.trans (η.symm (hle hab)) (η.trans h (hle hcd))
    · apply lt_of_le_not_ge
      · exact fun _ hp => hle hp
      · intro h
        exact hne (le_antisymm (fun a b hab => h (show (a, b) ∈ Bridges.Spec.congruenceGraph η from hab)) hle)
  obtain ⟨a, ha, hcap, hx, hu⟩ := hh
  obtain ⟨b, hb⟩ := strong_nonempty hE
  have hb' := he hb
  have hxu : η (a (some x.val)) (a none) :=
    (Strong.leastExtension_isLeast hω).2 hext ha.2.2
  have hub : η (a none) b := hle
    ((ω.quotientMap_eq_iff _ _).mp ((Set.mem_singleton_iff.mp hu).trans
      (Set.mem_singleton_iff.mp hb).symm))
  obtain ⟨s, hs'⟩ := dividingClass_of_label hη hKs
  apply hh'
  refine ⟨a, ha, hcap, ?_, hu⟩
  rw [hs']
  have hbq : η.quotientMap b = s := Set.mem_singleton_iff.mp (hs' ▸ hb').2
  exact ⟨hx, (η.quotientMap_eq_iff _ _).mpr (η.trans hxu hub) |>.trans hbq⟩

/-- Two essential cuts in Θ produce the second bridge. The second coordinate
is a fresh copy of `x'`, so the same argument includes the case `y = x`. -/
private theorem block_bridge [Finite V] [∀ j, Finite (D j)]
    {W : ∀ j, Set (D j)} {y : V} {G : Set (D y)} {q : Quotient ω.toSetoid}
    {t : DividingType} {ν : Congruence (A y)}
    (ht : t = .PC ∨ t = .L) (hν : dividingStep () t ν G (W y))
    (hω : Bridges.Spec.IsIrreducible ω)
    (hθ : IsSubuniverse (Algebra.pi fun j => A (duplicateParent x.val j)) (theta I k x ω))
    (hsub : Subdirect (theta I k x ω))
    (hW : ∀ j, isStrong (A j) () (W j))
    (hE : isStrong (A x.val) () (ω.quotientMap ⁻¹' {q}))
    (hWyes : ∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ W j) ∧
      a (some x.val) ∈ ω.quotientMap ⁻¹' {q} ∧ a none ∈ ω.quotientMap ⁻¹' {q})
    (hyes : Meets (theta I k x ω) (thetaCaps x.val (lower W y G) (ω.quotientMap ⁻¹' {q})))
    (hno : ¬ (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ lower W y G j) ∧
      a (some x.val) ∈ ω.quotientMap ⁻¹' {q} ∧ a none ∈ ω.quotientMap ⁻¹' {q})) :
    dividingType t ω ∧
      ∃ R, Bridges.Spec.IsBridge ν ω R ∧
        binaryProjection (theta I k x ω) (some y) (some x.val) ⊆ Bridges.Spec.diagonal R := by
  classical
  let E : Set (D x.val) := ω.quotientMap ⁻¹' {q}
  obtain ⟨H, H', K, hH, hK, hstep, he, hbefore, hafter, hcong⟩ :=
    first_block_failure hω hE hyes hno
  let parent := duplicateParent (some x.val)
  let R := reindexRelation (theta I k x ω) parent
  let P := thetaCaps (some x.val) (thetaCaps x.val W E) H
  let C := thetaCaps (some x.val) (thetaCaps x.val (lower W y G) E) H'
  have hP : ∀ j : Option (Option V), isStrong (A (duplicateParent x.val (parent j))) () (P j) := by
    rintro (_ | (_ | j))
    · exact hH
    · exact hE
    · exact hW j
  have hlow : C (some (some y)) = G := lower_self W y G
  have hstepY : isStep () (.D ν) (C (some (some y))) (P (some (some y))) := by
    rw [hlow]
    exact ⟨hν.1, hν.1.2.1, hν.2.2⟩
  have hother (j : Option (Option V)) (hy : j ≠ some (some y)) (hx : j ≠ none) :
      C j = P j := by
    rcases j with _ | (_ | j)
    · exact (hx rfl).elim
    · rfl
    · exact lower_of_ne (j := j) W G (fun e => hy (by rw [e]))
  have hf : ¬ Meets R C := fun h => by
    obtain ⟨a, ha, hc, he'⟩ := (FailingStrongCaps.duplicateCoordinateCaps _
      (some x.val) (thetaCaps x.val (lower W y G) E) H').mp h
    exact hafter ⟨a, ha, fun j => hc (some j), he', hc none⟩
  have hy : Restores R C (some (some y)) (P (some (some y))) := by
    obtain ⟨a, ha, hcap, hx, hu⟩ := hWyes
    refine ⟨fun j => a (parent j), ⟨a, ha, rfl⟩, hcap y, ?_⟩
    rintro (_ | (_ | j)) hj
    · exact he hx
    · exact hu
    · change a (some j) ∈ lower W y G j
      rw [lower_of_ne W G (fun e : j = y => hj (by rw [e]))]
      exact hcap j
  have hx : Restores R C none (P none) := by
    obtain ⟨a, ha, hcap, hx, hu⟩ := hbefore
    refine ⟨fun j => a (parent j), ⟨a, ha, rfl⟩, hx, ?_⟩
    rintro (_ | (_ | j)) hj
    · exact (hj rfl).elim
    · exact hu
    · exact hcap j
  obtain ⟨hRc, hRs⟩ := FailingStrongCaps.reindexRelationProperties parent hθ hsub
  obtain ⟨T', K', hT', hK', hTy, hKx, hkind, hb⟩ :=
    twoCapsObstruction (i := some (some y)) (j := none) (T := .D ν)
      (by simp) trivial hK hstepY hstep hP hother hRc hRs hf hy hx
  obtain ⟨hν', η, hη, htη⟩ :=
    same_dividing_type ht hν.2.1 hTy hKx hT' hkind
  have eq := hcong K' η hK' hη hKx
  subst η
  obtain ⟨S, hS, hdiag⟩ := hb ν ω hν' hη
  refine ⟨htη, S, hS, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hdiag ⟨fun j => a (parent j), ⟨a, ha, rfl⟩, rfl⟩

end RowBlock

theorem transportDividingPin : TransportFromPinSpec.transportDividingPin := by
  classical
  intro V _ D _ _ n I A k U z B t ξ hc hsub hU hUyes ht hpin hcr hproper hrect hirr x
  obtain ⟨ω, hrow, hω⟩ := hirr x
  let T : StepType (A z) := if t = .PC then .PC ξ else .L ξ
  have hT : isStep () T B (U z) := by
    rcases ht with rfl | rfl <;> simpa [T, isStep] using hpin
  have hsingle : ∀ t, T ≠ .multiple t := by
    rcases ht with rfl | rfl <;> simp [T]
  have hξ : dividingCongruence T = some ξ := by
    rcases ht with rfl | rfl <;> simp [T, dividingCongruence]
  obtain ⟨_, hθsub, _, W, y, G, L, q, hW, _, _, _, hL, _, _, _, _, _,
    hkind, hb, _, _, _, _, hE, hWyes, hyes, hno⟩ :=
    PinAndCrucialTableWitness.pinAndCrucialTableWitness I A k U z B T hc hsub hU hUyes
      hsingle hT hcr hproper hrect hirr x ω hrow
  have hLy : ∃ ν, dividingCongruence L = some ν ∧ dividingStep () t ν G (W y) := by
    rcases ht with rfl | rfl
    · cases L <;> simp [T, stepKind] at hkind
      exact ⟨_, rfl, hL⟩
    · cases L <;> simp [T, stepKind] at hkind
      exact ⟨_, rfl, hL⟩
  obtain ⟨ν, hν, hcut⟩ := hLy
  obtain ⟨R, hR, hRd⟩ := hb ξ ν hξ hν
  obtain ⟨htω, S, hS, hSd⟩ :=
    block_bridge ht hcut hω (theta_compatible hc hω) hθsub hW hE hWyes hyes hno
  obtain ⟨hcomp, hdiag⟩ :=
    Bridges.IsBridge.comp_with_diagonal hR hS hcut.1.2.1
  refine ⟨ω, hrow, htω, _, hcomp, ?_⟩
  change _ ⊆ Bridges.diagonal _
  rw [hdiag]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a y, hRd ⟨a, ha, rfl⟩,
    hSd ⟨liftTheta x.val a, liftTheta_mem hω ha, rfl⟩⟩

section AbsorbingPin

open scoped BigOperators
open Bridges.CommonPrimeOnBridgeBlocksSpec (Block)

private theorem absorption_in_image {n : ℕ} {X : Type u} {Y : Type v} {Z : Type w}
    [Finite X] [Finite Y] [Finite Z]
    {M : Algebra (signature n) X} {N : Algebra (signature n) Y} {P : Algebra (signature n) Z}
    (f : Hom M N) (g : Hom M P) (hg : Function.Surjective g)
    (hM : ambient M ()) (hP : ambient P ()) {C : Set Y} (hne : (f ⁻¹' C).Nonempty)
    (hC : CentersSpec.binaryAbsorber N C ∨ CentersSpec.center N () C) :
    CentersSpec.binaryAbsorber P (g '' (f ⁻¹' C)) ∨
      CentersSpec.center P () (g '' (f ⁻¹' C)) := by
  rcases hC with ⟨hc, _, t, ht⟩ | hc
  · obtain ⟨hpre, hpne, hpt⟩ := binaryAbsorption_preimage f hc ht hne
    obtain ⟨hi, hine, hit⟩ := binaryAbsorption_image g hg hpre hpne hpt
    exact Or.inl ⟨hi, hine, t, hit⟩
  · have hp := isCenter_preimage (w := ()) f (fun s => (hM.1 s).2) hM.2 hc (Or.inl hne)
    exact Or.inr (isOneOperationCenter_image (n := n) (w := M.op ()) (v := P.op ()) g hg hP.2 hp hne)

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ j, Algebra (signature n) (D j)}
variable {I : TableInstance D} {k : I.Index} {x : (I.table k).scope}
variable {ω : Congruence (A x.val)}

/-- Project to the quotient of the row algebra after restricting the fresh
coordinate to its selected block. The projected proper restriction would
absorb a subalgebra of a prime vector space or be a center in it. -/
private theorem linear_block_excludes_absorption [Finite V] [∀ j, Finite (D j)]
    {W : ∀ j, Set (D j)} {y : V} {G : Set (D y)} {q : Quotient ω.toSetoid}
    (hω : linear ω)
    (hθ : IsSubuniverse (Algebra.pi fun j => A (duplicateParent x.val j)) (theta I k x ω))
    (hW : ∀ j, isStrong (A j) () (W j))
    (hE : isStrong (A x.val) () (ω.quotientMap ⁻¹' {q}))
    (hcut : baStep (A y) () G (W y) ∨ centerStep (A y) () G (W y))
    (hWyes : ∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ W j) ∧
      a (some x.val) ∈ ω.quotientMap ⁻¹' {q} ∧ a none ∈ ω.quotientMap ⁻¹' {q})
    (hyes : Meets (theta I k x ω) (thetaCaps x.val (lower W y G) (ω.quotientMap ⁻¹' {q})))
    (hno : ¬ (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ lower W y G j) ∧
      a (some x.val) ∈ ω.quotientMap ⁻¹' {q} ∧ a none ∈ ω.quotientMap ⁻¹' {q})) : False := by
  classical
  let E : Set (D x.val) := ω.quotientMap ⁻¹' {q}
  let U := Bridges.Spec.quotientPairMap ω ω '' leastExtension ω
  let F : Set (Quotient ω.toSetoid) := {b | (q, b) ∈ U}
  have hAx := (hW x.val).some.ambient
  have hAq := Strong.IsStrongAmbient.of_surjective hAx ω.quotientMap ω.quotientMap_surjective
  obtain ⟨R, hR, hd⟩ := hω.2
  obtain ⟨⟨χ, hχ⟩, T, hT⟩ :=
    Bridges.linearBridgeRecognition (m := n) (w := (A x.val).op ()) ω (leastExtension ω) R hAx.2
      (Strong.leastExtension_isLeast hω.1) hR hd
  obtain ⟨_, _, _, _, _, _, p, hp, _, hblocks⟩ := hT
  obtain ⟨a₀, ha₀⟩ := ω.quotientMap_surjective q
  have hFmem (a : D x.val) : ω.quotientMap a ∈ F ↔ χ a₀ a := by
    have hpre := Bridges.IsSaturated.preimage_image_eq
      (Strong.leastExtension_isLeast hω.1).1.2.1
    change Bridges.Spec.quotientPairMap ω ω ⁻¹' U = leastExtension ω at hpre
    change (q, ω.quotientMap a) ∈ U ↔ χ a₀ a
    rw [← ha₀]
    change (a₀, a) ∈ Bridges.Spec.quotientPairMap ω ω ⁻¹' U ↔
      (a₀, a) ∈ Bridges.Spec.congruenceGraph χ
    rw [hpre, hχ]
  have hF : IsSubuniverse ω.quotientAlgebra F := by
    intro s b hb
    choose a ha using fun i => ω.quotientMap_surjective (b i)
    have hχ' : χ a₀ ((A x.val).op s a) := by
      have hh := χ.compatible s (fun _ => a₀) a (fun i => (hFmem (a i)).mp (ha i ▸ hb i))
      change χ ((A x.val).op s (fun _ => a₀)) ((A x.val).op s a) at hh
      rwa [(hAx.1 s).2 a₀] at hh
    have hm := (hFmem _).mpr hχ'
    change ω.quotientMap ((A x.val).op s a) ∈ F at hm
    rw [ω.quotientMap.map_op, funext ha] at hm
    exact hm
  have hFa := Strong.IsStrongAmbient.subuniverse hAq hF
  obtain ⟨groupF, moduleF, sumF, _⟩ := hblocks q
  let : AddCommGroup F := groupF
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) F := moduleF.some
  let w : (Fin n → F) → F := hF.algebra.op ()
  have hw : w = fun b => ∑ i, b i := by
    funext b
    exact Subtype.ext (sumF b)
  have hwDiff : PrimeSpaceAbsorption.PreservesEqualDifferences w := by
    rw [hw]
    exact PrimeSpaceAbsorption.sum_preservesEqualDifferences
  let caps := thetaCaps x.val W E
  let M := fun j => A (duplicateParent x.val j)
  let S : Set (∀ j : Option V, D (duplicateParent x.val j)) :=
    {a | a ∈ theta I k x ω ∧ ∀ j, a j ∈ caps j}
  have hcaps (j : Option V) : isStrong (M j) () (caps j) := by
    rcases j with _ | j
    · exact hE
    · exact hW j
  have hS : IsSubuniverse (Algebra.pi M) S := by
    intro s a ha
    refine ⟨hθ s a (fun i => (ha i).1), fun j => ?_⟩
    let c := (hcaps j).some
    have hc := (c.subalgebra (Fin.last c.length)).1
    rw [c.last] at hc
    exact hc s (fun i => a i j) (fun i => (ha i).2 j)
  have hWy : IsSubuniverse (A y) (W y) := by
    let c := (hW y).some
    exact c.last ▸ (c.subalgebra _).1
  let f : Hom hS.algebra hWy.algebra :=
    ⟨fun a => ⟨a.val (some y), a.property.2 (some y)⟩, fun _ _ => rfl⟩
  let g : Hom hS.algebra hF.algebra :=
    ⟨fun a => ⟨ω.quotientMap (a.val (some x.val)), by
      have he := Set.mem_singleton_iff.mp (a.property.2 none : a.val none ∈ E)
      have hpair : (a.val (some x.val), a.val none) ∈ Bridges.Spec.congruenceGraph χ := by
        rw [hχ]
        exact a.property.1.2.2
      refine ⟨(a.val none, a.val (some x.val)), ?_, Prod.ext he rfl⟩
      rw [← hχ]
      exact χ.symm hpair⟩,
      fun s a => Subtype.ext (ω.quotientMap.map_op s (fun i => (a i).val (some x.val)))⟩
  let C : Set (W y) := subsetIn G (W y)
  have hC : CentersSpec.binaryAbsorber hWy.algebra C ∨ CentersSpec.center hWy.algebra () C := by
    rcases hcut with ⟨_, _, h, _, hb⟩ | ⟨_, _, h, _, hc⟩
    · exact Or.inl hb
    · exact Or.inr hc
  have hmem (a : S) (ha : a ∈ f ⁻¹' C) (j : V) : a.val (some j) ∈ lower W y G j := by
    by_cases e : j = y
    · subst j
      rw [lower_self]
      exact ha
    · rw [lower_of_ne W G e]
      exact a.property.2 (some j)
  have hle : lower W y G ≤ W := by
    rcases hcut with hb | hc
    · exact lower_le (T := .BA) (A := A) (U := W) (z := y) hb
    · exact lower_le (T := .C) (A := A) (U := W) (z := y) hc
  have hne : (f ⁻¹' C).Nonempty := by
    obtain ⟨a, ha, h⟩ := hyes
    refine ⟨⟨a, ha, ?_⟩, ?_⟩
    · rintro (_ | j)
      · exact h none
      · exact hle j (h (some j))
    · change a (some y) ∈ G
      exact lower_self W y G ▸ h (some y)
  have hAmbientS : ambient hS.algebra () :=
    Strong.IsStrongAmbient.subuniverse
      (pi_strongAmbient hAq.2.1.1 (fun j => (hcaps j).some.ambient)) hS
  have hAmbientP : ambient g.rangeAlgebra () :=
    Strong.IsStrongAmbient.subuniverse hFa g.isSubuniverse_range
  let J : Set (Set.range g) := g.toRange '' (f ⁻¹' C)
  have hJn : J.Nonempty := hne.image g.toRange
  have hJproper : J ≠ Set.univ := by
    obtain ⟨a, ha, hcap, hx, hu⟩ := hWyes
    let a' : S := ⟨a, ha, by rintro (_ | j); exacts [hu, hcap j]⟩
    intro e
    have hmemJ : g.toRange a' ∈ J := e.symm ▸ Set.mem_univ _
    obtain ⟨b, hb, eq⟩ := hmemJ
    have eq' := congrArg (fun c : Set.range g => c.val.val) eq
    have hbq : b.val (some x.val) ∈ E := eq'.trans (Set.mem_singleton_iff.mp hx)
    exact hno ⟨b.val, b.property.1, hmem b hb, hbq, b.property.2 none⟩
  rcases absorption_in_image f g.toRange g.toRange_surjective hAmbientS hAmbientP hne hC with hJ | hJ
  · obtain ⟨hs, hn, term, ht⟩ := hJ
    exact hJproper (PrimeSpaceAbsorption.no_proper_absorber (p := p) w hFa.2.1 hwDiff
      g.isSubuniverse_range J ⟨hs, hn, 2, term, ht⟩)
  · exact hJproper (PrimeSpaceAbsorption.no_proper_center (p := p) w hFa.2 hwDiff
      g.isSubuniverse_range J hJ hJn)

end AbsorbingPin

theorem excludeAbsorbingPin : TransportFromPinSpec.excludeAbsorbingPin := by
  intro V _ D _ _ n I A k U z B hc hsub hU hUyes hpin hcr hproper hlinear
  have hscope : Nonempty (I.table k).scope := by
    by_contra h
    obtain ⟨a, ha, _⟩ := hUyes
    apply hproper
    apply Set.eq_univ_of_forall
    intro b
    have he : b = fun j : (I.table k).scope => a j.val := funext fun j => (h ⟨j⟩).elim
    exact he.symm ▸ ha k
  obtain ⟨x⟩ := hscope
  obtain ⟨ω, hrow, hω⟩ := (hlinear x).2
  have hirr (j : (I.table k).scope) : ∃ σ,
      CrucialInstanceSpec.isRowCongruence (I.table k) A j σ ∧ Bridges.Spec.IsIrreducible σ := by
    obtain ⟨σ, hσ, hl⟩ := (hlinear j).2
    exact ⟨σ, hσ, hl.1⟩
  obtain ⟨T, hT, hstep⟩ : ∃ T : StepType (A z),
      (T = .BA ∨ T = .C) ∧ isStep () T B (U z) := by
    rcases hpin with hb | hh
    · exact ⟨.BA, Or.inl rfl, hb⟩
    · exact ⟨.C, Or.inr rfl, hh⟩
  have hs : ∀ t, T ≠ .multiple t := by rcases hT with rfl | rfl <;> simp
  obtain ⟨_, _, _, W, y, G, L, q, hW, _, _, _, hL, _, _, _, _, _,
    hkind, _, _, _, _, _, hE, hWyes, hyes, hno⟩ :=
    PinAndCrucialTableWitness.pinAndCrucialTableWitness I A k U z B T hc hsub hU hUyes
      hs hstep hcr hproper (fun j => (hlinear j).1) hirr x ω hrow
  have hcut : baStep (A y) () G (W y) ∨ centerStep (A y) () G (W y) := by
    rcases hT with rfl | rfl <;> cases L <;> simp [stepKind] at hkind
    · exact Or.inl hL
    · exact Or.inr hL
  exact linear_block_excludes_absorption hω (theta_compatible hc hω.1)
    hW hE hcut hWyes hyes hno


end TopicsUA.CSP.TransportFromPin
