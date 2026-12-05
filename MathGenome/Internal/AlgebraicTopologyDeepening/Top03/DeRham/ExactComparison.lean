import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ExactComparison
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open CategoryTheory HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows

namespace Top03.DeRham

universe u

variable {C D C' D' : RealCochain.{u}}

/-- The relative cone with degree `q` term `C^q ⊕ D^{q-1}`. -/
noncomputable abbrev relativeCone (r : C ⟶ D) : RealCochain.{u} :=
  ExactComparisonSpec.relativeCone r

/-- The map of relative cones associated with a commuting square. -/
noncomputable abbrev relativeConeMap (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r') :
    relativeCone r ⟶ relativeCone r' :=
  ExactComparisonSpec.relativeConeMap r r' f g h

/-- The inclusion of the shifted target as the second summand. -/
noncomputable abbrev relativeConeInclusion (r : C ⟶ D) :
    (CochainComplex.shiftFunctor (ModuleCat.{u} ℝ) (-1)).obj D ⟶ relativeCone r :=
  ExactComparisonSpec.relativeConeInclusion r

/-- The projection onto the source of the map. -/
noncomputable abbrev relativeConeProjection (r : C ⟶ D) : relativeCone r ⟶ C :=
  ExactComparisonSpec.relativeConeProjection r

/-- The sequence `D[-1] ⟶ R(r) ⟶ C` of cochain complexes. -/
noncomputable abbrev relativeConeSequence (r : C ⟶ D) : ShortComplex RealCochain.{u} :=
  ExactComparisonSpec.relativeConeSequence r

/-- The map on the canonical sequences associated with a commuting square. -/
noncomputable abbrev relativeConeSequenceMap (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r') :
    relativeConeSequence r ⟶ relativeConeSequence r' :=
  ExactComparisonSpec.relativeConeSequenceMap r r' f g h

theorem relativeCone_d_apply (r : C ⟶ D) (q : ℤ) (x : ExactComparisonSpec.coneDegree C D q) :
    (relativeCone r).d q (q + 1) x =
      (C.d q (q + 1) x.1,
        ExactComparisonSpec.degreeCast D (show q = q + 1 + (-1) by omega) (r.f q x.1) -
          D.d (q + (-1)) (q + 1 + (-1)) x.2) := by
  change (ExactComparisonSpec.relativeCone r).d q (q + 1) x = _
  unfold ExactComparisonSpec.relativeCone
  simp only [CochainComplex.of_d]
  rfl

@[simp]
theorem relativeConeMap_f_apply (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r')
    (q : ℤ) (x : ExactComparisonSpec.coneDegree C D q) :
    (relativeConeMap r r' f g h).f q x = (f.f q x.1, g.f (q + (-1)) x.2) :=
  rfl

theorem relativeConeSequence_shortExact (r : C ⟶ D) : (relativeConeSequence r).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro q
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨c, b⟩ (hc : c = 0)
    exact ⟨b, by subst c; rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    intro b b' h
    exact congrArg Prod.snd h
  · rw [ModuleCat.epi_iff_surjective]
    intro c
    exact ⟨(c, 0), rfl⟩

private theorem pred_rel (q : ℤ) : (ComplexShape.up ℤ).Rel (q - 1) q := by
  simp

private theorem succ_rel (q : ℤ) : (ComplexShape.up ℤ).Rel q (q + 1) := rfl

section

variable {S T : ShortComplex RealCochain.{u}}

/-- The segment of the long exact sequence centered at `H^q(B)`. -/
private noncomputable def middleSegment (hS : S.ShortExact) (q : ℤ) :
    ComposableArrows (ModuleCat.{u} ℝ) 4 :=
  mk₄ (hS.δ (q - 1) q (pred_rel q)) (homologyMap S.f q)
    (homologyMap S.g q) (hS.δ q (q + 1) (succ_rel q))

private theorem middleSegment_exact (hS : S.ShortExact) (q : ℤ) :
    (middleSegment hS q).Exact :=
  exact_of_δ₀ (hS.homology_exact₁ (q - 1) q (pred_rel q)).exact_toComposableArrows
    (exact_of_δ₀ (hS.homology_exact₂ q).exact_toComposableArrows
      (hS.homology_exact₃ q (q + 1) (succ_rel q)).exact_toComposableArrows)

private noncomputable def middleSegmentMap (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (q : ℤ) : middleSegment hS q ⟶ middleSegment hT q :=
  homMk₄ (homologyMap φ.τ₃ (q - 1)) (homologyMap φ.τ₁ q) (homologyMap φ.τ₂ q)
    (homologyMap φ.τ₃ q) (homologyMap φ.τ₁ (q + 1))
    (δ_naturality φ hS hT (q - 1) q (pred_rel q))
    (naturality' (mapComposableArrows₂ φ q) 0 1)
    (naturality' (mapComposableArrows₂ φ q) 1 2)
    (δ_naturality φ hS hT q (q + 1) (succ_rel q))

/-- A comparison of short exact sequences is a quasi-isomorphism on the first term
if it is one on the middle and last terms. -/
theorem quasiIso_left (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let ψ := δ₀Functor.map (mapComposableArrows₅ φ hS hT (q - 1) q (pred_rel q))
  change IsIso (app' ψ 2)
  refine Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (composableArrows₅_exact hS (q - 1) q (pred_rel q)).δ₀
    (composableArrows₅_exact hT (q - 1) q (pred_rel q)).δ₀ ψ ?_ ?_ ?_ ?_
  · change Epi (homologyMap φ.τ₂ (q - 1))
    infer_instance
  · change IsIso (homologyMap φ.τ₃ (q - 1))
    infer_instance
  · change IsIso (homologyMap φ.τ₂ q)
    infer_instance
  · change Mono (homologyMap φ.τ₃ q)
    infer_instance

/-- A comparison of short exact sequences is a quasi-isomorphism on the middle term
if it is one on the first and last terms. -/
theorem quasiIso_middle (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let ψ := middleSegmentMap φ hS hT q
  change IsIso (app' ψ 2)
  refine Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (middleSegment_exact hS q) (middleSegment_exact hT q) ψ ?_ ?_ ?_ ?_
  · change Epi (homologyMap φ.τ₃ (q - 1))
    infer_instance
  · change IsIso (homologyMap φ.τ₁ q)
    infer_instance
  · change IsIso (homologyMap φ.τ₃ q)
    infer_instance
  · change Mono (homologyMap φ.τ₁ (q + 1))
    infer_instance

/-- A comparison of short exact sequences is a quasi-isomorphism on the last term
if it is one on the first and middle terms. -/
theorem quasiIso_right (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₂ : QuasiIso φ.τ₂) : QuasiIso φ.τ₃ :=
  quasiIso_τ₃ φ hS hT h₁ h₂

end

/-- Quasi-isomorphisms on the source and target of a commuting square induce a
quasi-isomorphism on the relative cones. -/
theorem quasiIso_relativeConeMap (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r')
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (relativeConeMap r r' f g h) :=
  quasiIso_middle (relativeConeSequenceMap r r' f g h)
    (relativeConeSequence_shortExact r) (relativeConeSequence_shortExact r')
    ((CochainComplex.quasiIso_shift_iff g (-1)).2 hg) hf

end Top03.DeRham
