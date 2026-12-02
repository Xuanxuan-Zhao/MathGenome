import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.MinimalObstructions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.PairObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CentralObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.PairObstruction
/-! Conditional derivations for SA07. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open MinimalObstructionsSpec (individual)

open private strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe u

section Single

variable {k n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
variable {B C : Fin k → Set A} {T : Fin k → StepType M}

private theorem strongChild {B C : Set A} {T : StepType M}
    (hB : IsStrong M () B) (hi : individual T) (h : IsStep () T C B) :
    IsStrong M () C := by
  cases T with
  | BA => exact strongIn_appendWeakStep (T := .BA) hB trivial (Or.inr h)
  | C => exact strongIn_appendWeakStep (T := .C) hB trivial (Or.inr h)
  | S => exact strongIn_appendWeakStep (T := .S) hB trivial (Or.inr h)
  | D | multiple => exact False.elim hi
  | L σ | PC σ =>
    exact strongIn_appendWeakStep (T := .D σ) hB trivial
      (Or.inr ⟨h.1, h.1.2.1, h.2.2⟩)

private theorem restrictProperStep {B C D : Set A} {T : StepType M}
    (hB : IsStrong M () B) (hD : IsStrong M () D) (h : IsStep () T C B)
    (hne : (C ∩ D).Nonempty) (hne' : B ∩ D ≠ C ∩ D) :
    IsStep () T (C ∩ D) (B ∩ D) := by
  rcases restrictStrongStep hB hD h with hempty | ⟨heq, _, _⟩ | hs
  · exact False.elim ((Set.nonempty_iff_ne_empty.mp hne) hempty)
  · exact False.elim (hne' heq.symm)
  · exact hs

private def testedPair (T₁ T₂ : StepType M) : Prop :=
  match T₁, T₂ with
  | .BA, .BA | .C, .C => True
  | .L σ, .L τ =>
      ∃ U : Set ((A × A) × (A × A)),
        Bridges.Spec.IsBridge σ τ U ∧
          Bridges.Spec.diagonal U = {p | Relation.Comp σ τ p.1 p.2}
  | .PC σ, .PC τ => σ = τ
  | _, _ => False

private theorem testPair (pair : PairObstructionSpec.strongPairObstruction.{u})
    (hi : ∀ i, individual (T i)) (hB : ∀ i, IsStrong M () (B i))
    (hs : ∀ i, IsStep () (T i) (C i) (B i))
    (hempty : ¬ ∃ a, ∀ i, a ∈ C i)
    (homit : ∀ i, ∃ a ∈ B i, ∀ j, j ≠ i → a ∈ C j)
    {i j : Fin k} (hij : i ≠ j) : testedPair (T i) (T j) := by
  obtain ⟨a, haB, ha⟩ := homit i
  obtain ⟨b, hbB, hb⟩ := homit j
  let J := {l : Fin k // l ≠ i ∧ l ≠ j}
  let D : Set A := ⋂ l : J, C l.val
  have haD : a ∈ D := Set.mem_iInter.mpr fun l => ha l.val l.property.1
  have hbD : b ∈ D := Set.mem_iInter.mpr fun l => hb l.val l.property.2
  have hD : IsStrong M () D :=
    isStrong_iInter (hB i).some.ambient _ (fun l : J => strongChild (hB l.val) (hi l.val) (hs l.val))
      ⟨a, haD⟩
  have hdisjoint : C i ∩ (C j ∩ D) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hempty
    refine ⟨x, fun l => ?_⟩
    by_cases hli : l = i
    · subst l
      exact hx.1
    by_cases hlj : l = j
    · subst l
      exact hx.2.1
    exact Set.mem_iInter.mp hx.2.2 ⟨l, hli, hlj⟩
  have haC : a ∈ C j := ha j hij.symm
  have hbC : b ∈ C i := hb i hij
  have hproper : B j ∩ D ≠ C j ∩ D := by
    intro e
    have hmem : b ∈ C j ∩ D := e ▸ (show b ∈ B j ∩ D from ⟨hbB, hbD⟩)
    have : b ∈ C i ∩ (C j ∩ D) := ⟨hbC, hmem⟩
    simp only [hdisjoint, Set.mem_empty_iff_false] at this
  have hparent : IsStrong M () (B j ∩ D) := (hB j).inter hD ⟨b, hbB, hbD⟩
  have hstep := restrictProperStep (hB j) hD (hs j) ⟨a, haC, haD⟩ hproper
  rcases pair (hi i) (hi j) (hB i) hparent (hs i) hstep hdisjoint ⟨b, hbC, hbB, hbD⟩
      ⟨a, haB, haC, haD⟩ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ |
      ⟨σ, τ, e₁, e₂, hbridge⟩ | ⟨σ, τ, e₁, e₂, _, heq⟩
  · rw [e₁, e₂]
    trivial
  · rw [e₁, e₂]
    trivial
  · rw [e₁, e₂]
    exact hbridge
  · rw [e₁, e₂]
    exact heq

private theorem centralFamily_lt_three (hk : 3 ≤ k)
    (hB : ∀ i, IsStrong M () (B i))
    (hs : ∀ i, IsStep () (.C : StepType M) (C i) (B i))
    (hempty : ¬ ∃ a, ∀ i, a ∈ C i)
    (homit : ∀ i, ∃ a ∈ B i, ∀ j, j ≠ i → a ∈ C j) : False := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun e => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e)
  have hsub (i : Fin k) : C i ⊆ B i := (IsStep.properSubalgebra (hs i)).2.le
  let D : Set A := ⋂ i, B i
  have hwitness (i : Fin k) : ∃ a ∈ D, (∀ j, j ≠ i → a ∈ C j) ∧ a ∉ C i := by
    obtain ⟨a, haB, ha⟩ := homit i
    refine ⟨a, Set.mem_iInter.mpr ?_, ha, ?_⟩
    · intro j
      by_cases e : j = i
      · exact e.symm ▸ haB
      · exact hsub j (ha j e)
    · intro hai
      refine hempty ⟨a, fun j => ?_⟩
      by_cases e : j = i
      · exact e.symm ▸ hai
      · exact ha j e
  have hD : IsStrong M () D := isStrong_iInter (hB i₀).some.ambient B hB (by
    obtain ⟨a, ha, _⟩ := hwitness i₀
    exact ⟨a, ha⟩)
  have closed : IsSubuniverse M D := hD.some.last ▸ (hD.some.subalgebra (Fin.last hD.some.length)).1
  have hcap (i : Fin k) : (C i ∩ D).Nonempty := by
    have hex : ∃ j, i ≠ j := by
      by_cases e : i = i₀
      · exact ⟨i₁, e ▸ h01⟩
      · exact ⟨i₀, e⟩
    obtain ⟨j, hij⟩ := hex
    obtain ⟨a, ha, hc, _⟩ := hwitness j
    exact ⟨a, hc i hij, ha⟩
  let E (i : Fin k) : Set D := Subtype.val ⁻¹' C i
  have hE (i : Fin k) : CentersSpec.center closed.algebra () (E i) := by
    have hparent : B i ∩ D = D :=
      Set.inter_eq_right.mpr (fun _ ha => Set.mem_iInter.mp ha i)
    have hp : B i ∩ D ≠ C i ∩ D := by
      rw [hparent]
      obtain ⟨a, ha, _, hnot⟩ := hwitness i
      exact fun eq => hnot ((show a ∈ C i ∩ D from eq ▸ ha).1)
    have hr := restrictProperStep (hB i) hD (hs i) (hcap i) hp
    rw [hparent] at hr
    obtain ⟨_, _, hD', _, he⟩ := (show StepsSpec.centerStep M () (C i ∩ D) D from hr)
    have heq : StepsSpec.subsetIn (C i ∩ D) D = E i := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
    rwa [heq] at he
  let w : (Fin n → D) → D := closed.algebra.op ()
  let diag : Set (Fin k → D) := Set.range fun a : D => fun _ => a
  have hdiag : IsSubuniverse (Algebra.pi (fun _ : Fin k => OperationIdentitiesSpec.algebra w))
      diag := by
    intro s a ha
    cases s
    choose x hx using ha
    refine ⟨w x, ?_⟩
    funext j
    change w x = w (fun l => a l j)
    exact congrArg w (funext fun l => congrFun (hx l) j)
  have he : CentralObstructionSpec.essential diag E := by
    constructor
    · rintro _ ⟨a, rfl⟩ ha
      exact hempty ⟨a.val, ha⟩
    · intro i
      obtain ⟨a, ha, hc, _⟩ := hwitness i
      exact ⟨fun _ => ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hc⟩
  apply not_isEssentialFor_of_centers hk hdiag (fun j => ?_) (fun j => ?_) he
  · exact hE j
  · obtain ⟨a, ha, hd⟩ := hcap j
    exact ⟨⟨a, hd⟩, ha⟩

private theorem polynomialFamily_lt_three (hk : 3 ≤ k) (σ : Congruence M)
    (hs : ∀ i, IsStep () (.PC σ) (C i) (B i))
    (hempty : ¬ ∃ a, ∀ i, a ∈ C i)
    (homit : ∀ i, ∃ a ∈ B i, ∀ j, j ≠ i → a ∈ C j) : False := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun e => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e)
  have h02 : i₀ ≠ i₂ := fun e => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val e)
  have h12 : i₁ ≠ i₂ := fun e => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val e)
  obtain ⟨q₀, he₀⟩ := (hs i₀).2.2.2
  obtain ⟨q₁, he₁⟩ := (hs i₁).2.2.2
  obtain ⟨a, _, ha⟩ := homit i₂
  have ha₀ := ha i₀ h02
  have ha₁ := ha i₁ h12
  rw [he₀] at ha₀
  rw [he₁] at ha₁
  have heq : q₀ = q₁ := (show σ.quotientMap a = q₀ from ha₀.2).symm.trans ha₁.2
  obtain ⟨b, hbB, hb⟩ := homit i₁
  have hb₀ := hb i₀ h01
  rw [he₀] at hb₀
  have hb₁ : b ∈ C i₁ := by
    rw [he₁, ← heq]
    exact ⟨hbB, hb₀.2⟩
  refine hempty ⟨b, fun j => ?_⟩
  by_cases h : j = i₁
  · exact h.symm ▸ hb₁
  · exact hb j h

omit [Finite A] in
private theorem selfBridge_diag {σ : Congruence M} (hσ : Bridges.IsIrreducible σ) :
    testedPair (.L σ) (.L σ) := by
  obtain ⟨_, U, hU⟩ := hσ
  refine ⟨Bridges.extensionSelfBridge σ U, (Bridges.IsLeastExtension.reflexiveSelfBridge hU).1, ?_⟩
  ext ⟨a, b⟩
  change ((a, a) ∈ U ∧ (b, b) ∈ U ∧ σ a b ∧ σ a b) ↔ Relation.Comp σ σ a b
  constructor
  · rintro ⟨_, _, hab, _⟩
    exact ⟨b, hab, σ.toSetoid.refl' b⟩
  · rintro ⟨c, hac, hcb⟩
    have hab := σ.toSetoid.trans' hac hcb
    exact ⟨hU.1.2.2.le (σ.toSetoid.refl' a), hU.1.2.2.le (σ.toSetoid.refl' b), hab, hab⟩

/-- SA07 in one ambient algebra, conditional on the full two-step theorem. -/
theorem minimalStrongObstruction_conditional :
    PairObstructionSpec.strongPairObstruction.{u} →
      MinimalObstructionsSpec.minimalStrongObstruction.{u} := by
  classical
  intro pair k n A _ M B C T hi hB hs hempty homit
  by_cases hzero : k = 0
  · subst k
    exact Or.inl fun j => Fin.elim0 j
  have hk : 2 ≤ k := by
    by_contra! h
    let i : Fin k := ⟨0, by omega⟩
    obtain ⟨a, ha⟩ := (IsStep.properSubalgebra (hs i)).1.2
    refine hempty ⟨a, fun j => ?_⟩
    have e : j = i := Fin.ext (by have := j.isLt; change j.val = 0; omega)
    exact e.symm ▸ ha
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun e => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e)
  have ht (i j : Fin k) (hij : i ≠ j) : testedPair (T i) (T j) :=
    testPair pair hi hB hs hempty homit hij
  cases e₀ : T i₀ with
  | BA =>
    left
    intro j
    by_cases h : i₀ = j
    · exact h ▸ e₀
    · have hpair := ht i₀ j h
      rw [e₀] at hpair
      cases ej : T j <;> simp [testedPair, ej] at hpair ⊢
  | C =>
    have hc (j : Fin k) : T j = .C := by
      by_cases h : i₀ = j
      · exact h ▸ e₀
      · have hpair := ht i₀ j h
        rw [e₀] at hpair
        cases ej : T j <;> simp [testedPair, ej] at hpair ⊢
    have hstep (j : Fin k) : IsStep () (.C : StepType M) (C j) (B j) := hc j ▸ hs j
    have hlt : ¬ 3 ≤ k := fun h => centralFamily_lt_three h hB hstep hempty homit
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hc⟩))
  | L σ =>
    have hl (j : Fin k) : ∃ τ, T j = .L τ := by
      by_cases h : i₀ = j
      · exact ⟨σ, h ▸ e₀⟩
      · have hpair := ht i₀ j h
        rw [e₀] at hpair
        cases ej : T j <;> simp [testedPair, ej] at hpair ⊢
    choose τ hτ using hl
    refine Or.inr (Or.inl ⟨τ, hτ, fun i j => ?_⟩)
    by_cases hij : i = j
    · subst j
      have hstep : IsStep () (.L (τ i)) (C i) (B i) := hτ i ▸ hs i
      exact selfBridge_diag hstep.1.2.1
    have hpair := ht i j hij
    rw [hτ i, hτ j] at hpair
    exact hpair
  | PC σ =>
    have hp (j : Fin k) : T j = .PC σ := by
      by_cases h : i₀ = j
      · exact h ▸ e₀
      · have hpair := ht i₀ j h
        rw [e₀] at hpair
        cases ej : T j <;> simp [testedPair, ej] at hpair ⊢
        exact hpair.symm
    have hstep (j : Fin k) : IsStep () (.PC σ) (C j) (B j) := hp j ▸ hs j
    have hlt : ¬ 3 ≤ k := fun h => polynomialFamily_lt_three h σ hstep hempty homit
    exact Or.inr (Or.inr (Or.inr ⟨by omega, σ, hp⟩))
  | S | D | multiple =>
    exfalso
    have hpair := ht i₀ i₁ h01
    rw [e₀] at hpair
    cases ej : T i₁ <;> exact hpair

end Single

section Projection

open Bridges.Spec (IsBridge congruenceGraph leftProjection rightProjection diagonal productHom)
open private properCongruence_comap_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

variable {S : Signature} {X A B : Type u}
  {P : Algebra S X} {M : Algebra S A} {N : Algebra S B}
  (f : Hom P M) (g : Hom P N) (hf : Function.Surjective f) (hg : Function.Surjective g)
  {σ : Congruence M} {τ : Congruence N}

include hf hg

/-- Descend a bridge and identify its diagonal by lifting to the domain of
the two projections. Saturation lets us choose equal representatives for
the two entries on each side of a diagonal tuple. -/
private theorem projectBridge {U : Set ((X × X) × (X × X))}
    (hU : IsBridge (Congruence.comap f σ) (Congruence.comap g τ) U)
    (hdiag : diagonal U = {p | Relation.Comp (Congruence.comap f σ)
        (Congruence.comap g τ) p.1 p.2}) :
    ∃ V : Set ((A × A) × (B × B)), IsBridge σ τ V ∧
      diagonal V = {p | ∃ x : X, σ p.1 (f x) ∧ τ (g x) p.2} := by
  let F := productHom f f
  let G := productHom g g
  let H := productHom F G
  have hF : Function.Surjective F := Bridges.productHom_surjective hf hf
  have hG : Function.Surjective G := Bridges.productHom_surjective hg hg
  obtain ⟨hp, hq, hcompat, hsat, hleft, hright, htest⟩ := hU
  refine ⟨H '' U, ⟨(properCongruence_comap_iff f hf σ).1 hp,
    (properCongruence_comap_iff g hg τ).1 hq, H.isSubuniverse_image hcompat,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' ha₁ ha₂ hb₁ hb₂
    rintro ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, hx, he⟩
    change ((f x₁, f x₂), (g y₁, g y₂)) = ((a₁, a₂), (b₁, b₂)) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := he
    obtain ⟨x₁', rfl⟩ := hf a₁'
    obtain ⟨x₂', rfl⟩ := hf a₂'
    obtain ⟨y₁', rfl⟩ := hg b₁'
    obtain ⟨y₂', rfl⟩ := hg b₂'
    exact ⟨((x₁', x₂'), (y₁', y₂')), hsat ha₁ ha₂ hb₁ hb₂ hx, rfl⟩
  · refine Set.ssubset_iff_exists.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨p, rfl⟩ := hF a
      obtain ⟨q, hpq⟩ := Bridges.mem_leftProjection.mp (hleft.le ha)
      exact Bridges.mem_leftProjection.mpr ⟨G q, ⟨(p, q), hpq, rfl⟩⟩
    · obtain ⟨p, hp, hn⟩ := Set.exists_of_ssubset hleft
      obtain ⟨q, hpq⟩ := Bridges.mem_leftProjection.mp hp
      exact ⟨F p, Bridges.mem_leftProjection.mpr ⟨G q, ⟨(p, q), hpq, rfl⟩⟩, hn⟩
  · refine Set.ssubset_iff_exists.mpr ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨q, rfl⟩ := hG b
      obtain ⟨p, hpq⟩ := Bridges.mem_rightProjection.mp (hright.le hb)
      exact Bridges.mem_rightProjection.mpr ⟨F p, ⟨(p, q), hpq, rfl⟩⟩
    · obtain ⟨q, hq, hn⟩ := Set.exists_of_ssubset hright
      obtain ⟨p, hpq⟩ := Bridges.mem_rightProjection.mp hq
      exact ⟨G q, Bridges.mem_rightProjection.mpr ⟨F p, ⟨(p, q), hpq, rfl⟩⟩, hn⟩
  · intro a b
    rintro ⟨⟨p, q⟩, hpq, h⟩
    change (F p, G q) = (a, b) at h
    cases h
    exact htest p q hpq
  · ext ⟨a, b⟩
    change ((a, a), (b, b)) ∈ H '' U ↔ ∃ t : X, σ a (f t) ∧ τ (g t) b
    constructor
    · rintro ⟨⟨⟨x, x'⟩, ⟨y, y'⟩⟩, hx, he⟩
      change ((f x, f x'), (g y, g y')) = ((a, a), (b, b)) at he
      have hxa : f x = a := congrArg (fun p => p.1.1) he
      have hya : g y = b := congrArg (fun p => p.2.1) he
      have hxx : f x' = f x := (congrArg (fun p => p.1.2) he).trans hxa.symm
      have hyy : g y' = g y := (congrArg (fun p => p.2.2) he).trans hya.symm
      have hxrel : Congruence.comap f σ x' x :=
        show σ (f x') (f x) from hxx.symm ▸ σ.toSetoid.refl' (f x)
      have hyrel : Congruence.comap g τ y' y :=
        show τ (g y') (g y) from hyy.symm ▸ τ.toSetoid.refl' (g y)
      have hdiag' : (x, y) ∈ diagonal U :=
        hsat (σ.toSetoid.refl' (f x)) hxrel (τ.toSetoid.refl' (g y)) hyrel hx
      rw [hdiag] at hdiag'
      obtain ⟨t, ht, ht'⟩ := hdiag'
      exact ⟨t, hxa ▸ ht, hya ▸ ht'⟩
    · rintro ⟨t, ht, ht'⟩
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hg b
      have hmem : (x, y) ∈ diagonal U := by
        rw [hdiag]
        exact ⟨t, ht, ht'⟩
      exact ⟨((x, x), (y, y)), hmem, rfl⟩

private theorem quotientIso_of_comap_eq
    (h : Congruence.comap f σ = Congruence.comap g τ) :
    ∃ e : AlgIso σ.quotientAlgebra τ.quotientAlgebra,
      ∀ a b, e a = b ↔ ∃ x : X, σ.quotientMap (f x) = a ∧ τ.quotientMap (g x) = b := by
  let α := Congruence.comap f σ
  let F := quotientComap f σ
  let G : Hom α.quotientAlgebra τ.quotientAlgebra :=
    α.quotientLift (τ.quotientMap.comp g) (fun x y hxy => by
      apply (τ.quotientMap_eq_iff _ _).mpr
      change Congruence.comap g τ x y
      rw [← h]
      exact hxy)
  have hF : Function.Bijective F := quotientComap_bijective f hf σ
  have hG : Function.Bijective G := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := α.quotientMap_surjective a
      obtain ⟨y, rfl⟩ := α.quotientMap_surjective b
      apply (α.quotientMap_eq_iff _ _).2
      change Congruence.comap f σ x y
      rw [h]
      exact (τ.quotientMap_eq_iff _ _).1 hab
    · intro b
      obtain ⟨y, rfl⟩ := τ.quotientMap_surjective b
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨α.quotientMap x, rfl⟩
  let e := (G.comp (F.inverse hF)).toAlgIso
    (hG.comp (F.toAlgIso hF).toEquiv.symm.bijective)
  have he (x : X) : e (σ.quotientMap (f x)) = τ.quotientMap (g x) := by
    change G (F.inverse hF (F (α.quotientMap x))) = _
    rw [(F.inverse_laws hF).1 (α.quotientMap x)]
    rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · intro hab
    obtain ⟨y, rfl⟩ := σ.quotientMap_surjective a
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, rfl, (he x).symm.trans hab⟩
  · rintro ⟨x, rfl, rfl⟩
    exact he x

end Projection

open private pi_strongAmbient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

/-- SA07 in a compatible subdirect relation, conditional on the full
two-step theorem in one ambient algebra. -/
theorem minimalSubdirectObstruction_conditional :
    PairObstructionSpec.strongPairObstruction.{u} →
      MinimalObstructionsSpec.minimalSubdirectObstruction.{u} := by
  classical
  intro pair k n A _ M R hR B C T hsurj hi hB hs hempty homit
  by_cases hzero : k = 0
  · subst k
    exact Or.inl fun i => Fin.elim0 i
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hzero⟩
  let f (i : Fin k) := relationProjection hR i
  let labels (i : Fin k) := stepTypeComap (f i) (T i)
  have hM (i : Fin k) : IsStrongAmbient (M i) () := (hB i).some.ambient
  have hRa : IsStrongAmbient hR.algebra () :=
    (pi_strongAmbient (hM i₀).2.1.1 hM).subuniverse hR
  have hind (i : Fin k) : individual (labels i) := by
    have hf := hi i
    cases h : T i <;>
      simp [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, h, individual] at hf ⊢
  have hparent (i : Fin k) : IsStrong hR.algebra () (f i ⁻¹' B i) :=
    (show IsStrong (M i) () (B i) from hB i).preimage (f i) (hsurj i) hRa
  have hstep (i : Fin k) : IsStep () (labels i) (f i ⁻¹' C i) (f i ⁻¹' B i) :=
    IsStep.preimage (f i) (hsurj i) hRa (hs i)
  have hnone : ¬ ∃ r : R, ∀ i, r ∈ f i ⁻¹' C i := by
    rintro ⟨r, hr⟩
    exact hempty ⟨r.val, r.property, hr⟩
  have hone (i : Fin k) : ∃ r : R, r ∈ f i ⁻¹' B i ∧ ∀ j, j ≠ i → r ∈ f j ⁻¹' C j := by
    obtain ⟨r, hr, hbi, hc⟩ := homit i
    exact ⟨⟨r, hr⟩, hbi, hc⟩
  rcases minimalStrongObstruction_conditional pair hind hparent hstep hnone hone with
    hba | ⟨α, hal, hbridge⟩ | ⟨hk, hc⟩ | ⟨hk, α, hap⟩
  · left
    intro i
    have h := hba i
    cases e : T i <;> simp [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, e] at h ⊢
  · right
    left
    have hl (i : Fin k) : ∃ σ : Congruence (M i), T i = .L σ := by
      have h := hal i
      cases e : T i <;> simp [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, e] at h ⊢
    choose σ hσ using hl
    have he (i : Fin k) : α i = Congruence.comap (f i) (σ i) := by
      simpa [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, hσ i] using (hal i).symm
    refine ⟨σ, hσ, fun i j => ?_⟩
    obtain ⟨U, hU, hdiag⟩ := hbridge i j
    rw [he i, he j] at hU hdiag
    obtain ⟨V, hV, hVdiag⟩ := projectBridge (f i) (f j) (hsurj i) (hsurj j) hU hdiag
    refine ⟨V, hV, hVdiag.trans ?_⟩
    ext p
    exact ⟨fun ⟨r, hr⟩ => ⟨r.val, r.property, hr⟩, fun ⟨r, hr, hσ⟩ => ⟨⟨r, hr⟩, hσ⟩⟩
  · right
    right
    left
    refine ⟨hk, fun i => ?_⟩
    have h := hc i
    cases e : T i <;> simp [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, e] at h ⊢
  · right
    right
    right
    have hp (i : Fin k) : ∃ σ : Congruence (M i), T i = .PC σ := by
      have h := hap i
      cases e : T i <;> simp [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, e] at h ⊢
    choose σ hσ using hp
    have he (i : Fin k) : Congruence.comap (f i) (σ i) = α := by
      simpa [labels, stepTypeComap, SurjectivePreimagesSpec.stepTypeComap, hσ i] using hap i
    refine ⟨hk, σ, hσ, fun i j _ => ?_⟩
    obtain ⟨e, h⟩ :=
      quotientIso_of_comap_eq (f i) (f j) (hsurj i) (hsurj j) ((he i).trans (he j).symm)
    refine ⟨e, fun a b => (h a b).trans ?_⟩
    exact ⟨fun ⟨r, hr⟩ => ⟨r.val, r.property, hr⟩, fun ⟨r, hr, heq⟩ => ⟨⟨r, hr⟩, heq⟩⟩

end TopicsUA.CSP.Strong

universe v8_closure_69b5e3f7930da40f_u0
theorem _root_.«TopicsUA».«CSP».«Strong».«minimalStrongObstruction» : _root_.«TopicsUA».«CSP».«Strong».«MinimalObstructionsSpec».«minimalStrongObstruction».{v8_closure_69b5e3f7930da40f_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«minimalStrongObstruction_conditional».{v8_closure_69b5e3f7930da40f_u0} (@_root_.«TopicsUA».«CSP».«Strong».«strongPairObstruction».{v8_closure_69b5e3f7930da40f_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«minimalSubdirectObstruction» : _root_.«TopicsUA».«CSP».«Strong».«MinimalObstructionsSpec».«minimalSubdirectObstruction».{v8_closure_69b5e3f7930da40f_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«minimalSubdirectObstruction_conditional».{v8_closure_69b5e3f7930da40f_u0} (@_root_.«TopicsUA».«CSP».«Strong».«strongPairObstruction».{v8_closure_69b5e3f7930da40f_u0})
