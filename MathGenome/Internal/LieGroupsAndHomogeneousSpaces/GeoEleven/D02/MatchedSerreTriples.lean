import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MatchedSerreTriples
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.Reconstruction

namespace GeoEleven.D02

open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.Serre
open Specs.GeoEleven.D02.MatchedSerreTriples

universe u v

private theorem serreRelabelHom {ι : Type u} {κ : Type v} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (s : ι ≃ κ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hB : ∀ i j, i ≠ j → B i j ≤ 0)
    (hs : ∀ i j, A i j = B (s i) (s j)) :
    ∃ φ : Algebra A →ₗ⁅ℂ⁆ Algebra B,
      (∀ i, φ (e A i) = e B (s i)) ∧ (∀ i, φ (f A i) = f B (s i)) ∧
        (∀ i, φ (h A i) = h B (s i)) := by
  obtain ⟨hh, he, hf, hef, hse, hsf⟩ := relations_spec B hB
  have hr : RelationsHold A (e B ∘ s) (f B ∘ s) (h B ∘ s) := by
    refine ⟨fun i j => hh (s i) (s j), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simpa only [Function.comp_apply, hs] using he (s i) (s j)
    · intro i j
      simpa only [Function.comp_apply, hs] using hf (s i) (s j)
    · intro i j
      simpa only [Function.comp_apply, s.injective.eq_iff] using hef (s i) (s j)
    · intro i j hij
      simpa only [Function.comp_apply, hs] using hse (s i) (s j) (s.injective.ne hij)
    · intro i j hij
      simpa only [Function.comp_apply, hs] using hsf (s i) (s j) (s.injective.ne hij)
  obtain ⟨φ, hφ, _⟩ := presentation_spec A hA (Algebra B) _ _ _ hr
  exact ⟨φ, hφ⟩

private theorem serreRelabelEquiv {ι : Type u} {κ : Type v} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (s : ι ≃ κ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hs : ∀ i j, A i j = B (s i) (s j)) :
    ∃ g : Algebra A ≃ₗ⁅ℂ⁆ Algebra B,
      ∀ i, g (e A i) = e B (s i) ∧ g (f A i) = f B (s i) ∧ g (h A i) = h B (s i) := by
  have hrev (i j : κ) : B i j = A (s.symm i) (s.symm j) := by
    rw [hs, s.apply_symm_apply, s.apply_symm_apply]
  have hB (i j : κ) (hij : i ≠ j) : B i j ≤ 0 := by
    rw [hrev]
    exact hA _ _ (s.symm.injective.ne hij)
  obtain ⟨φ, hφe, hφf, hφh⟩ := serreRelabelHom A B s hA hB hs
  obtain ⟨ψ, hψe, hψf, hψh⟩ := serreRelabelHom B A s.symm hB hA hrev
  have hleft : ψ.comp φ = LieHom.id := by
    apply Serre.hom_ext A
    · intro i
      simp only [LieHom.comp_apply, LieHom.id_apply, hφe, hψe, s.symm_apply_apply]
    · intro i
      simp only [LieHom.comp_apply, LieHom.id_apply, hφf, hψf, s.symm_apply_apply]
    · intro i
      simp only [LieHom.comp_apply, LieHom.id_apply, hφh, hψh, s.symm_apply_apply]
  have hinj : Function.Injective φ :=
    (show Function.LeftInverse ψ φ from fun x => LieHom.congr_fun hleft x).injective
  have hsurj : Function.Surjective φ := by
    apply (LieHom.range_eq_top φ).mp
    apply generators_generate B
    · intro i
      exact ⟨e A (s.symm i), (hφe (s.symm i)).trans (congrArg (e B) (s.apply_symm_apply i))⟩
    · intro i
      exact ⟨f A (s.symm i), (hφf (s.symm i)).trans (congrArg (f B) (s.apply_symm_apply i))⟩
    · intro i
      exact ⟨h A (s.symm i), (hφh (s.symm i)).trans (congrArg (h B) (s.apply_symm_apply i))⟩
  exact ⟨LieEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun i => ⟨hφe i, hφf i, hφh i⟩⟩

/-- Reconstruction on the specified normalized triples. -/
theorem matchedSerreTriples : matchedSerreTriplesType.{u, v} := by
  classical
  intro L M _ _ _ _ _ _ hss hss' H K hH hK p q hp hq s hs E F E' F' hn hn'
  obtain ⟨A, g₁, hA, hg₁, _⟩ := serre_reconstruction hss H hH p hp E F hn
  obtain ⟨B, g₂, hB, hg₂, _⟩ := serre_reconstruction hss' K hK q hq E' F' hn'
  obtain ⟨C, hC, _, hserre, _⟩ := serre_relations hss H hH p hp E F hn
  have hoff (i j : _) (hij : i ≠ j) : A i j ≤ 0 := by
    have heq : A i j = C i j := Int.cast_injective (α := ℂ) ((hA i j).symm.trans (hC i j))
    rw [heq]
    exact (hserre i j hij).1
  have hAB (i j : _) : A i j = B (s i) (s j) :=
    Int.cast_injective (α := ℂ) ((hA i j).symm.trans ((hs i j).trans (hB (s i) (s j))))
  obtain ⟨g, hg⟩ := serreRelabelEquiv A B s hoff hAB
  refine ⟨g₁.symm.trans (g.trans g₂), fun i => ?_⟩
  obtain ⟨he, hf, hh⟩ := hg₁ i
  rw [← he, ← hf, ← hh]
  simpa only [LieEquiv.trans_apply, LieEquiv.symm_apply_apply, (hg i).1, (hg i).2.1,
    (hg i).2.2] using hg₂ (s i)

end GeoEleven.D02
