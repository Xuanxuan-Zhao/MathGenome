import MathGenome.Internal.NotesSupplements057.NotesR057.D07.U344.Cubic
import MathGenome.Internal.D07.Ch15.RootsUnity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open scoped ComplexConjugate
open IntermediateField

namespace NotesR057.D07.U344

/-- R057-D07-344. A real Galois field of degree three has no pure cubic generator. -/
private theorem noGenerator {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (hd : Module.finrank ℚ K = 3)
    (i : K →ₐ[ℚ] ℂ) (hr : ∀ x, (i x).im = 0) :
    ¬ ∃ u : K, IntermediateField.adjoin ℚ {u} = ⊤ ∧
      ∃ a : ℚ, u ^ 3 = algebraMap ℚ K a := by
  rintro ⟨u, hu, a, ha⟩
  have real (x : K) : ((i x).re : ℂ) = i x :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hr x).symm)
  have hbase : u ∈ Set.range (algebraMap ℚ K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed u).mpr
    intro σ
    have he : (σ u) ^ 3 = u ^ 3 := by
      rw [← map_pow, ha, σ.commutes]
    have hre : (i (σ u)).re = (i u).re := by
      apply (show Odd 3 from ⟨1, rfl⟩).pow_injective
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_pow, real, real, ← map_pow i, ← map_pow i, he]
    apply i.injective
    exact (real _).symm.trans ((congrArg Complex.ofReal hre).trans (real _))
  have htb : (⊤ : IntermediateField ℚ K) = ⊥ :=
    hu.symm.trans (adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr hbase))
  have h := congrArg (fun S : IntermediateField ℚ K => Module.finrank ℚ S) htb
  simp only [IntermediateField.finrank_top', IntermediateField.finrank_bot, hd] at h
  exact absurd h (by decide)

/-- R057-D07-344. The characteristic-zero boundary of the Kummer converse. -/
theorem kummerCounterexample :
  (∃ ζ : ℂ, IsPrimitiveRoot ζ 7) ∧
  (∀ ζ : ℂ, IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∃ c : L ≃ₐ[ℚ] L,
      let E := fixedField (Subgroup.zpowers c)
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      (∀ z : L, z ∈ E ↔ (z : ℂ).im = 0) ∧
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = 3 ∧
      IsCyclic (E ≃ₐ[ℚ] E) ∧
      ¬ ∃ u : E, IntermediateField.adjoin ℚ {u} = ⊤ ∧
        ∃ a : ℚ, u ^ 3 = algebraMap ℚ E a) ∧
  (3 : ℚ) ≠ 0 ∧
  ∃ ξ : AlgebraicClosure ℚ, ξ ^ 3 = 1 ∧
    ¬ ∃ a : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) a = ξ := by
  have hchar : (3 : ℚ) ≠ 0 := by norm_num
  refine ⟨⟨_, Complex.isPrimitiveRoot_exp 7 (by decide)⟩, ?_, hchar, ?_⟩
  · intro ζ hζ L
    obtain ⟨c, hc, _, _, hr, hf, hg, hd, _, hcy⟩ := cubic ζ hζ
    let E := fixedField (Subgroup.zpowers c)
    exact ⟨c, hc, hr, hf, hg, hd, hcy,
      noGenerator hd (L.val.comp E.val) (fun x => (hr x.val).mp x.property)⟩
  · obtain ⟨ξ, hξ⟩ := D07.Ch15.RootsUnity.primitive_root_exists ℚ
      (AlgebraicClosure ℚ) 3 (by decide) hchar
    refine ⟨ξ, hξ.pow_eq_one, ?_⟩
    rintro ⟨a, ha⟩
    have hone : a = 1 := by
      apply (show Odd 3 from ⟨1, rfl⟩).pow_injective
      change a ^ 3 = (1 : ℚ) ^ 3
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      rw [map_pow, ha, hξ.pow_eq_one, one_pow, map_one]
    exact hξ.ne_one (by decide) (ha.symm.trans (by rw [hone, map_one]))

end NotesR057.D07.U344
