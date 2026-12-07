import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TraceDualityForLineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothProjectiveDuality

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry ZeroObject

universe u

namespace SchemeFoundations.TraceDualityForLineBundles

open Specs.SchemeFoundations
open Specs.SchemeFoundations.TraceDualityForLineBundles
open Specs.SchemeFoundations.SmoothProjectiveDuality
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle IsFiniteLocallyFree unit)
open AmbientProjectiveTraceDuality (structuralMap)
open ProjectiveTwistCohomology (ProjectiveComparison)
open ProjectiveTwistSheaves (P)
open SmoothEmbeddingAdjunction (PureDimension)
open RelativeDifferentialSheaf (relativeDifferentialForms)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private lemma finiteLocallyFree_of_lineBundle {X : Scheme.{u}} {L : X.Modules}
    (hL : IsLineBundle L) : IsFiniteLocallyFree L := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  refine ⟨U, hx, 1, ⟨e ≪≫ ?_⟩⟩
  let f := fun _ : ULift.{u} (Fin 1) => unit U.toScheme
  let s : Cofan f := Cofan.mk (unit U.toScheme) (fun _ => 𝟙 _)
  have hs : IsColimit s := Cofan.IsColimit.mk _
    (fun t => t.inj (ULift.up (0 : Fin 1)))
    (fun t j => by
      have hj : j = (⟨0⟩ : ULift (Fin 1)) := Subsingleton.elim _ _
      subst j
      simp [s])
    (fun t m hm => by simpa [s] using hm (ULift.up (0 : Fin 1)))
  exact hs.coconePointUniqueUpToIso (colimit.isColimit _)

private lemma pureDimension_of_integral {X : Scheme.{u}} [IsIntegral X] {d : ℕ}
    (hd : topologicalKrullDim X = (d : WithBot ℕ∞)) : PureDimension X d := by
  intro T hT
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hT
  subst T
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).trans hd

private lemma H_isZero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {W : X.Modules} (Q : CupModel p W)
    (F : X.Modules) (a : ℤ)
    (h : IsZero ((Hk k a).obj ((derivedSheafSections p).obj F))) :
    IsZero (H p F a) := by
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha
    exact h.of_iso ((cohomologyNatIso p F a) ≪≫ (Q.cohomology F a).symm)
  · simpa [H, ha] using (isZero_zero (ModuleCat.{u} k))

section Pairing

variable {k : Type u} [Field k] {n d : ℕ} {X : Scheme.{u}}
  {M : ProjectiveComparison (CommRingCat.of k) n} {i : X ⟶ P M.p}

local notation "π" => i ≫ structuralMap M
local notation "ω" => relativeDifferentialForms π d

private def cupTrace (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (L : X.Modules) (hL : IsFiniteLocallyFree L) (a b : ℕ) (hab : a + b = d) :
    HSheaf π L a →ₗ[k] HSheaf π (dualCoefficients ω L) b →ₗ[k] k :=
  letI := Q.order
  let e : HSheaf π ω (a + b) ≅ HSheaf π ω d := eqToIso (congrArg (fun m => HSheaf π ω m) hab)
  ((Q.evaluation L hL).tensorCup a b).compr₂ (τ.comp e.hom.hom)

private lemma cupTrace_apply (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (L : X.Modules) (hL : IsFiniteLocallyFree L) (a b : ℕ) (hab : a + b = d)
    (x : HSheaf π L a) (y : HSheaf π (dualCoefficients ω L) b) :
    letI := Q.order
    cupTrace Q τ L hL a b hab x y =
      τ (cast (congrArg (fun q : ℕ => ↥(HSheaf π ω q)) hab)
        ((Q.evaluation L hL).tensorCup a b x y)) := by
  subst d
  rfl

private lemma cupTrace_perfect (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (hPerfect : PerfectCupPairings Q τ) (L : X.Modules)
    (hL : IsFiniteLocallyFree L) (a b : ℕ) (hab : a + b = d) :
    (cupTrace Q τ L hL a b hab).IsPerfPair := by
  subst d
  obtain ⟨left, right, agree⟩ := hPerfect L hL a b rfl
  have hLeft : ⇑(cupTrace Q τ L hL a b rfl) = ⇑left := by
    funext x
    apply LinearMap.ext
    intro y
    exact (agree x y).1.symm
  have hRight : ⇑(cupTrace Q τ L hL a b rfl).flip = ⇑right := by
    funext y
    apply LinearMap.ext
    intro x
    exact ((agree x y).2.trans (agree x y).1).symm
  exact ⟨hLeft ▸ left.bijective, hRight ▸ right.bijective⟩

private def tracePairing (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (L : X.Modules) (hL : IsFiniteLocallyFree L) (a : ℤ) :
    H π L a →ₗ[k] H π (dualCoefficients ω L) ((d : ℤ) - a) →ₗ[k] k :=
  if h : 0 ≤ a ∧ a ≤ (d : ℤ) then
    let j := a.toNat
    let l := ((d : ℤ) - a).toNat
    let e := cohomologyAtNat π L (Int.toNat_of_nonneg h.1)
    let f := cohomologyAtNat π (dualCoefficients ω L) (Int.toNat_of_nonneg (by omega))
    (cupTrace Q τ L hL j l (by omega)).compl₁₂ e.hom.hom f.hom.hom
  else 0

private lemma traceAtOne_of_schemeTrace [IsClosedImmersion i]
    (B : Assembly M i d) (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (hNormalized : IsNormalizedRegularComparison B.augmentation B.regular)
    (ht : IsSchemeTrace B Q τ) :
    TraceAtOne B Q τ := by
  refine ⟨hNormalized, fun z => ?_⟩
  have h : pushforwardGlobalSections i (structuralMap M)
      ((globalSectionsIso π).hom (globalOne π)) = (1 : Γ(X, i ⁻¹ᵁ (⊤ : (P M.p).Opens))) := by
    rw [globalOne, ModuleCat.hom_inv_apply]
    rfl
  exact (ht z).trans (congrArg (ambientTraceEvaluation B Q z) h.symm)

private lemma cupTrace_of_duality [IsClosedImmersion i]
    (B : Assembly M i d) (Q : CupModel π ω) (τ : HSheaf π ω d →ₗ[k] k)
    (hNormalized : IsNormalizedRegularComparison B.augmentation B.regular)
    (hTrace : IsSchemeTrace B Q τ) (hCup : CupCompatibility B Q τ)
    (hPerfect : PerfectCupPairings Q τ)
    (hVan : ∀ (L : X.Modules) (_ : IsFiniteLocallyFree L) (a : ℤ), a < 0 ∨ (d : ℤ) < a →
      IsZero ((Hk k a).obj ((derivedSheafSections π).obj L)) ∧
        IsZero ((Hk k ((d : ℤ) - a)).obj ((derivedSheafSections π).obj (dualCoefficients ω L)))) :
    TracePairings B Q τ := by
  refine ⟨traceAtOne_of_schemeTrace B Q τ hNormalized hTrace, hCup, ?_⟩
  intro L hl
  let hL := finiteLocallyFree_of_lineBundle hl
  let E := dualCoefficients ω L
  refine ⟨hL, tracePairing Q τ L hL, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : 0 ≤ a ∧ a ≤ (d : ℤ)
    · rw [tracePairing, dite_eq_left ha]
      let b := a.toNat
      let c := ((d : ℤ) - a).toNat
      let hbc : b + c = d := by omega
      let f := cohomologyAtNat π L (Int.toNat_of_nonneg ha.1)
      let g := cohomologyAtNat π E (Int.toNat_of_nonneg
        (show 0 ≤ (d : ℤ) - a from sub_nonneg.mpr ha.2))
      let : (cupTrace Q τ L hL b c hbc).IsPerfPair :=
        cupTrace_perfect Q τ hPerfect L hL b c hbc
      exact LinearMap.IsPerfPair.compl₁₂ (p := cupTrace Q τ L hL b c hbc)
        f.toLinearEquiv g.toLinearEquiv
    · have hbad : a < 0 ∨ (d : ℤ) < a := by omega
      have ⟨h₁, h₂⟩ := hVan L hL a hbad
      let : Subsingleton (H π L a) :=
        ModuleCat.isZero_iff_subsingleton.mp (H_isZero π Q L a h₁)
      let : Subsingleton (H π E ((d : ℤ) - a)) :=
        ModuleCat.isZero_iff_subsingleton.mp (H_isZero π Q E ((d : ℤ) - a) h₂)
      exact ⟨Function.bijective_of_subsingleton' (tracePairing Q τ L hL a),
        Function.bijective_of_subsingleton' (tracePairing Q τ L hL a).flip⟩
  · intro a ha x y
    rw [tracePairing, dite_eq_left ha]
    exact cupTrace_apply Q τ L hL _ _ (by omega) _ _
  · intro a ha
    have ⟨h₁, h₂⟩ := hVan L hL a ha
    exact ⟨H_isZero π Q L a h₁, H_isZero π Q E ((d : ℤ) - a) h₂⟩

end Pairing

private lemma transportEmbedding {S X : Scheme.{u}} {T T' : Over S} (e : T = T')
    (p : X ⟶ S) (i : X ⟶ T.left) (hi : IsClosedImmersion i) (hp : i ≫ T.hom = p) :
    ∃ j : X ⟶ T'.left, IsClosedImmersion j ∧ j ≫ T'.hom = p := by
  subst T'
  exact ⟨i, hi, hp⟩

/-- The trace of the ordered Čech cup gives Serre duality for every line
bundle on a smooth integral projective scheme over a field. -/
theorem traceDuality_conditional
    (duality : SmoothProjectiveDualityStatement.{u}) : TraceDualityStatement.{u} := by
  intro k _ X _ p hSmooth d hproj hdim
  obtain ⟨n, i, hi, hp⟩ := hproj
  obtain ⟨M, hM⟩ := duality k n
  obtain ⟨j, hj, hp'⟩ := transportEmbedding (ProjectiveTwistSheaves.model_eq (CommRingCat.of k) n M.p)
    p i hi hp
  let : IsClosedImmersion j := hj
  let : Smooth (j ≫ structuralMap M) := by rwa [hp']
  obtain ⟨B, Q, τ, hNormalized, hTrace, hCup, hPerfect, _, hVan, _⟩ :=
    hM d j (pureDimension_of_integral hdim)
  exact ⟨n, M, j, hj, hp', B, Q, τ,
    cupTrace_of_duality B Q τ hNormalized hTrace hCup hPerfect hVan⟩

/-- The normalized projective trace induces the perfect cup pairing on line bundles. -/
theorem traceDuality : TraceDualityStatement.{u} :=
  traceDuality_conditional SchemeFoundations.SmoothProjectiveDuality.smoothProjectiveDuality

end SchemeFoundations.TraceDualityForLineBundles
