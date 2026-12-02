import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic

/-! Matching the middle pair of two bridges. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe s u v w

variable {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
variable {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
variable {σ : Congruence M} {τ : Congruence N} {η : Congruence P}
variable {R : Set ((A × A) × (B × B))} {T : Set ((B × B) × (C × C))}

/-- For a diagonal tuple in the composite, the middle pair can be made diagonal. -/
theorem diagonal_comp (hR : IsBridge σ τ R) (hT : IsBridge τ η T) :
    diagonal (SetRel.comp R T) = SetRel.comp (diagonal R) (diagonal T) := by
  obtain ⟨_, _, _, hRsat, _, _, hRtest⟩ := hR
  obtain ⟨_, _, _, hTsat, _, _, _⟩ := hT
  ext ⟨a, c⟩
  constructor
  · rintro ⟨⟨b, b'⟩, hab, hbc⟩
    have hb : τ b b' := (hRtest (a, a) (b, b') hab).1 (σ.toSetoid.refl' a)
    exact ⟨b,
      hRsat (σ.toSetoid.refl' a) (σ.toSetoid.refl' a)
        (τ.toSetoid.refl' b) (τ.toSetoid.symm' hb) hab,
      hTsat (τ.toSetoid.refl' b) (τ.toSetoid.symm' hb)
        (η.toSetoid.refl' c) (η.toSetoid.refl' c) hbc⟩
  · rintro ⟨b, hab, hbc⟩
    exact ⟨(b, b), hab, hbc⟩

/-- The least extension of the middle congruence supplies a common strictness witness. -/
theorem IsBridge.comp (hR : IsBridge σ τ R) (hT : IsBridge τ η T)
    {U : Set (B × B)} (hU : IsLeastExtension τ U) :
    IsBridge σ η (SetRel.comp R T) := by
  obtain ⟨q, hqU, hqOutside⟩ := Set.exists_of_ssubset hU.1.2.2
  obtain ⟨p, hpq⟩ := mem_rightProjection.1 (hU.2 hR.rightProjection_mem_strictExtensions hqU)
  obtain ⟨r, hqr⟩ := mem_leftProjection.1 (hU.2 hT.leftProjection_mem_strictExtensions hqU)
  obtain ⟨hσ, _, hRcompat, hRsat, hRleft, hRright, hRtest⟩ := hR
  obtain ⟨_, hη, hTcompat, hTsat, hTleft, hTright, hTtest⟩ := hT
  refine ⟨hσ, hη, ?_, ?_, ?_, ?_, ?_⟩
  · intro f inputs hinputs
    choose middle hleft hright using fun i => SetRel.mem_comp.1 (hinputs i)
    exact ⟨(N.prod N).op f middle,
      hRcompat f (fun i => ((inputs i).1, middle i)) hleft,
      hTcompat f (fun i => (middle i, (inputs i).2)) hright⟩
  · rintro a₁ a₂ a₁' a₂' c₁ c₂ c₁' c₂' ha₁ ha₂ hc₁ hc₂ ⟨b, hab, hbc⟩
    exact ⟨b, hRsat ha₁ ha₂ (τ.toSetoid.refl' b.1) (τ.toSetoid.refl' b.2) hab,
      hTsat (τ.toSetoid.refl' b.1) (τ.toSetoid.refl' b.2) hc₁ hc₂ hbc⟩
  · refine Set.ssubset_iff_exists.2 ⟨?_, p, mem_leftProjection.2 ⟨r, q, hpq, hqr⟩, ?_⟩
    · intro a ha
      obtain ⟨b, hab⟩ := mem_leftProjection.1 (hRleft.le ha)
      have hb : b ∈ congruenceGraph τ := (hRtest a b hab).1 ha
      obtain ⟨c, hbc⟩ := mem_leftProjection.1 (hTleft.le hb)
      exact mem_leftProjection.2 ⟨c, b, hab, hbc⟩
    · exact fun hp => hqOutside ((hRtest p q hpq).1 hp)
  · refine Set.ssubset_iff_exists.2 ⟨?_, r, mem_rightProjection.2 ⟨p, q, hpq, hqr⟩, ?_⟩
    · intro c hc
      obtain ⟨b, hbc⟩ := mem_rightProjection.1 (hTright.le hc)
      have hb : b ∈ congruenceGraph τ := (hTtest b c hbc).2 hc
      obtain ⟨a, hab⟩ := mem_rightProjection.1 (hRright.le hb)
      exact mem_rightProjection.2 ⟨a, b, hab, hbc⟩
    · exact fun hr => hqOutside ((hTtest q r hqr).2 hr)
  · rintro a c ⟨b, hab, hbc⟩
    exact (hRtest a b hab).trans (hTtest b c hbc)

/-- Pair two members of the extension when the corresponding entries are equivalent. -/
abbrev extensionSelfBridge := @Spec.extensionSelfBridge

theorem IsLeastExtension.reflexiveSelfBridge {U : Set (A × A)} (hU : IsLeastExtension σ U) :
    IsBridge σ σ (extensionSelfBridge σ U) ∧ IsReflexive (extensionSelfBridge σ U) := by
  obtain ⟨hcompat, hsat, hstrict⟩ := hU.1
  have hproper : ProperCongruence σ := by
    intro hfull
    apply hstrict.2
    rw [hfull]
    exact Set.subset_univ U
  have pairSelf (p : A × A) (hp : p ∈ U) : (p, p) ∈ extensionSelfBridge σ U :=
    ⟨hp, hp, σ.toSetoid.refl' p.1, σ.toSetoid.refl' p.2⟩
  have hleft : leftProjection (extensionSelfBridge σ U) = U := by
    ext p
    rw [mem_leftProjection]
    exact ⟨fun ⟨_, hp⟩ => hp.1, fun hp => ⟨p, pairSelf p hp⟩⟩
  have hright : rightProjection (extensionSelfBridge σ U) = U := by
    ext p
    rw [mem_rightProjection]
    exact ⟨fun ⟨_, hp⟩ => hp.2.1, fun hp => ⟨p, pairSelf p hp⟩⟩
  have hgraph := congruenceGraph_saturated σ
  refine ⟨⟨hproper, hproper, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f a ha
    exact ⟨hcompat f (fun i => (a i).1) (fun i => (ha i).1),
      hcompat f (fun i => (a i).2) (fun i => (ha i).2.1),
      σ.compatible f (fun i => (a i).1.1) (fun i => (a i).2.1) (fun i => (ha i).2.2.1),
      σ.compatible f (fun i => (a i).1.2) (fun i => (a i).2.2) (fun i => (ha i).2.2.2)⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' ha₁ ha₂ hb₁ hb₂ hp
    exact ⟨hsat ha₁ ha₂ hp.1, hsat hb₁ hb₂ hp.2.1,
      hgraph ha₁ hb₁ hp.2.2.1, hgraph ha₂ hb₂ hp.2.2.2⟩
  · change congruenceGraph σ ⊂ leftProjection (extensionSelfBridge σ U)
    rwa [hleft]
  · change congruenceGraph σ ⊂ rightProjection (extensionSelfBridge σ U)
    rwa [hright]
  · intro p q hpq
    obtain ⟨_, _, h₁, h₂⟩ := hpq
    exact ⟨fun hp => hgraph h₁ h₂ hp,
      fun hq => hgraph (σ.toSetoid.symm' h₁) (σ.toSetoid.symm' h₂) hq⟩
  · rintro ⟨a, b⟩ hab
    change a = b at hab
    subst b
    exact pairSelf (a, a) (hstrict.le (σ.toSetoid.refl' a))

end TopicsUA.CSP.Bridges
