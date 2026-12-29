import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Radical
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_PARAM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_FINITE
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_PARAM
open Filter Topology
namespace FourVolumes.AN05
open private holoIff from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs

variable {n k : ℕ} {J : Ideal (Rn n)} {S T : AnalyticSetGerm (0 : Cn n)}

private lemma vanishes_iff {Z : Set (Cn n)} (h : RepresentsGerm S Z)
    {f : Rn n} {g : Cn n → ℂ} (e : f.val = (g : Germ (𝓝 (0 : Cn n)) ℂ)) :
    f ∈ germVanishingIdeal S ↔ ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → g x = 0 := by
  change Germ.LiftRel (fun p c => p → c = 0) S.val f.val ↔ _
  unfold RepresentsGerm at h
  rw [← h,e]
  rfl

lemma germVanishingIdeal_antitone (h : S ≤ T) :
    germVanishingIdeal T ≤ germVanishingIdeal S := by
  intro f hf
  obtain ⟨_,Z,_,_,e⟩ := S.property
  obtain ⟨_,W,_,_,d⟩ := T.property
  obtain ⟨g,_,r⟩ := f.property
  change S.val ≤ T.val at h
  rw [← e,← d,Germ.coe_le] at h
  exact (vanishes_iff (S := S) e r.symm).2
    ((h.and ((vanishes_iff (S := T) d r.symm).1 hf)).mono fun _ hx hz => hx.2 (hx.1 hz))

private lemma generators_iff (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (h : Ideal.span (Set.range G) = J)
    (e : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ)) :
    J ≤ germVanishingIdeal S ↔
      S.val ≤ ((fun x => x ∈ Sheets.locus g) : Germ (𝓝 (0 : Cn n)) Prop) := by
  obtain ⟨_,Z,_,_,r⟩ := S.property
  rw [← h, Ideal.span_le, ← r, Germ.coe_le]
  constructor
  · intro H
    have H' (i : Fin k) : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → g i x = 0 :=
      (vanishes_iff (S := S) r (e i)).1 (H (Set.mem_range_self i))
    exact (eventually_all.2 H').mono fun _ hx hz i => hx i hz
  · rintro H _ ⟨i,rfl⟩
    exact (vanishes_iff (S := S) r (e i)).2 (H.mono fun _ hx hz => hx hz i)

private lemma analytic_locus (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (e : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∃ S : AnalyticSetGerm (0 : Cn n), RepresentsGerm S (Sheets.locus g) := by
  choose f hf using fun i => (G i).property
  choose U o m H using fun i => (hf i).1
  let V := ⋂ i, U i
  have ov : IsOpen V := isOpen_iInter_of_finite o
  have mv : (0 : Cn n) ∈ V := Set.mem_iInter.2 m
  refine ⟨⟨_,V,V ∩ Sheets.locus f,mv,?_,?_⟩,rfl⟩
  · refine ⟨ov,Set.inter_subset_left,fun x hx => ⟨V,ov,hx,Set.Subset.rfl,k,f,?_,?_⟩⟩
    · intro i
      exact (holoIff ov).2 fun y hy => (holoIff (o i)).1 (H i) y (Set.mem_iInter.1 hy i)
    · exact fun y hy => ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
  · have E (i : Fin k) : f i =ᶠ[𝓝 (0 : Cn n)] g i :=
      Germ.coe_eq.1 ((hf i).2.trans (e i))
    apply Germ.coe_eq.2
    filter_upwards [ov.mem_nhds mv, eventually_all.2 E] with x hx he
    exact propext ⟨fun h i => (he i).symm.trans (h.2 i),
      fun h => ⟨hx,fun i => (he i).trans (h i)⟩⟩

private lemma from_generators (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ)
    (h : Ideal.span (Set.range G) = J)
    (e : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∃ S : AnalyticSetGerm (0 : Cn n), IsZeroGermOf J S ∧ RepresentsGerm S (Sheets.locus g) := by
  obtain ⟨S,r⟩ := analytic_locus G g e
  refine ⟨S,⟨(generators_iff G g h e).2 (le_of_eq r.symm),?_⟩,r⟩
  intro T ht
  exact ((generators_iff (S := T) G g h e).1 ht).trans (le_of_eq r)

theorem finiteZeroGerm_conditional : Expected.finiteZeroGerm := by
  intro n J
  constructor
  · obtain ⟨k,G,h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n J)
    obtain ⟨S,H,_⟩ := from_generators G (fun i => Sheets.rep (G i)) h
      (fun i => (G i).property.choose_spec.2.symm)
    exact ⟨S,H,fun _ hT => IsGreatest.unique hT H⟩
  intro S H
  constructor
  · intro k G g h e
    obtain ⟨T,hT,r⟩ := from_generators G g h e
    rwa [H.unique hT]
  · intro hj
    obtain ⟨_,Z,_,_,r⟩ := S.property
    have h1 : (1 : Rn n) ∈ J := hj.symm ▸ (show (1 : Rn n) ∈ (⊤ : Ideal (Rn n)) from trivial)
    have h := (vanishes_iff (S := S) (f := 1) (g := fun _ => 1) r rfl).1 (H.1 h1)
    unfold RepresentsGerm
    rw [← r,Germ.coe_eq]
    exact h.mono fun _ hx => propext ⟨False.elim,fun hz => one_ne_zero (hx hz)⟩

theorem analyticRadical_conditional (param : Expected.finiteLocalParametrization) :
    Expected.analyticRadical := by
  intro n J S hS
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hJP,hP⟩
    obtain ⟨d,b,⟨a⟩⟩ := @finiteProjectionAlgebra n P hP
    obtain ⟨T,_,eq,_⟩ := param a
    have h : T ≤ S := hS.2 (show J ≤ germVanishingIdeal T by rwa [eq])
    exact (germVanishingIdeal_antitone h).trans (le_of_eq eq)
  · intro f hf
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp hf
    obtain ⟨_,Z,_,_,r⟩ := S.property
    obtain ⟨g,_,e⟩ := f.property
    have ep : (f ^ m).val = (g ^ m : Cn n → ℂ) := by
      change f.val ^ m = _
      rw [← e,Germ.coe_pow]
    exact (vanishes_iff (S := S) r e.symm).2
      (((vanishes_iff (S := S) r ep).1 (hS.1 hm)).mono fun x hx hz =>
        eq_zero_of_pow_eq_zero (show g x ^ m = 0 from hx hz))

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«analyticRadical» : _root_.«FourVolumes».«AN05».«Expected».«analyticRadical» :=
  @_root_.«FourVolumes».«AN05».«analyticRadical_conditional» (@_root_.«FourVolumes».«AN05».«Sheets».«finiteLocalParametrization»)
theorem _root_.«FourVolumes».«AN05».«finiteZeroGerm» : _root_.«FourVolumes».«AN05».«Expected».«finiteZeroGerm» :=
  @_root_.«FourVolumes».«AN05».«finiteZeroGerm_conditional»
