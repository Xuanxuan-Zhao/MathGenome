import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteLineTrivialization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (sectionEquiv nonvanishingFiber nonvanishingGerm
  nonvanishingTrivializes nonvanishingLe restrictSection_comp)
open private germ_smul germInFiber_restrict frameStalkEquiv span_singleton_top_iff_surjective
  isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private lineBundle_quasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private localized_basicOpen basicOpenRestriction from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension

universe u
noncomputable section
namespace GeoVolumeTwo.FiniteLineTrivialization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Y X : Scheme.{u}} {U : Y.Opens} {M : Y.Modules}

private def ev (M : Y.Modules) (y : Y) (hy : y ∈ U) : Γ(M,U) →+ residueFiber M y where
  toFun := germInFiber y hy
  map_zero' := by
    change (Submodule.mkQ _) (M.presheaf.germ U y hy 0) = 0
    rw [map_zero (ConcreteCategory.hom (C := Ab.{u}) (M.presheaf.germ U y hy)), map_zero]
  map_add' s t := by
    change (Submodule.mkQ _) (M.presheaf.germ U y hy (s + t)) = _
    rw [map_add (ConcreteCategory.hom (C := Ab.{u}) (M.presheaf.germ U y hy)), map_add]
    rfl

private lemma ev_smul_ne (y : Y) (hy : y ∈ U) (r : Γ(Y,U)) (s : Γ(M,U)) :
    ev M y hy (r • s) ≠ 0 ↔ y ∈ Y.basicOpen r ∧ ev M y hy s ≠ 0 := by
  rw [Y.mem_basicOpen r y hy]
  change (Submodule.mkQ _) (germ y hy (r • s)) ≠ 0 ↔ _
  rw [germ_smul, map_smul]
  by_cases h : IsUnit (Y.presheaf.germ U y hy r)
  · rw [and_iff_right h]
    exact not_congr (IsUnit.smul_eq_zero (x := ev M y hy s) h)
  · have hz : ev M y hy (r • s) = 0 := by
      change Submodule.Quotient.mk (p := IsLocalRing.maximalIdeal (StalkRing y) • ⊤)
        (germ y hy (r • s)) = 0
      rw [Submodule.Quotient.mk_eq_zero, germ_smul]
      exact Submodule.smul_mem_smul (show Y.presheaf.germ U y hy r ∈ IsLocalRing.maximalIdeal (StalkRing y) from h) (Submodule.mem_top)
    rw [← map_smul, ← germ_smul]
    exact iff_of_false (fun hn => hn hz) (fun hh => h hh.1)

private lemma affine_section (L : LineBundle Y) (hU : IsAffineOpen U) (y : Y) (hy : y ∈ U) :
    ∃ s : Γ(L.val,U), ev L.val y hy s ≠ 0 := by
  obtain ⟨V, hyV, ⟨e⟩⟩ := L.property y
  let t := (sectionEquiv L.val V).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((sectionEquiv L.val V) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  have hgen : GermGenerates y hyV t :=
    (span_singleton_top_iff_surjective _).2 (frameStalkEquiv t ht y hyV).surjective
  have hn := (nonvanishingFiber Y L.val L.property V t y hyV).1
    ((nonvanishingGerm Y L.val L.property V t y hyV).2 hgen)
  obtain ⟨f, hf, hyf⟩ := hU.exists_basicOpen_le (V := V) ⟨y, hyV⟩ hy
  let i := homOfLE (Y.basicOpen_le f)
  let a := basicOpenRestriction L.val f
  let _ := FiniteTypeModuleExtension.basicOpenScalars L.val f
  let _ := localized_basicOpen QuasiCoherentAffineTest.module_tensor_restriction L.val
    (lineBundle_quasicoherent L.property) hU f
  let w := restrictSection (homOfLE hf) t
  obtain ⟨n, s, hs⟩ := IsLocalizedModule.Away.surj a f w
  change Y.presheaf.map i.op (f ^ n) • w = LineBundles.restrictSection i s at hs
  refine ⟨s, ?_⟩
  change germInFiber y hy s ≠ 0
  rw [← germInFiber_restrict s i y hyf, ← hs]
  apply (ev_smul_ne y hyf _ w).2
  constructor
  · rw [Y.mem_basicOpen _ y hyf, TopCat.Presheaf.germ_res_apply, map_pow]
    exact ((Y.mem_basicOpen f y hy).1 hyf).pow n
  · exact fun h => hn ((germInFiber_restrict t (homOfLE hf) y hyf).symm.trans h)

/-- On a finite discrete subset we can isolate each point by a principal open.
Multiplying by its equation kills the section at all other points of the subset. -/
lemma simultaneous (L : LineBundle Y) (hU : IsAffineOpen U) (S : Set Y)
    (hf : S.Finite) (hd : _root_.IsDiscrete S) (h : S ⊆ U) :
    ∃ s : Γ(L.val,U), S ⊆ nonvanishing s := by
  classical
  let _ := hf.fintype
  have single (z : S) : ∃ t : Γ(L.val,U), ∀ y : S,
      ev L.val y.val (h y.property) t ≠ 0 ↔ y = z := by
    obtain ⟨A, hA, e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd z.val z.property
    have hz : z.val ∈ A := (show z.val ∈ A ∩ S by rw [e]; exact rfl).1
    obtain ⟨r, hr, hzr⟩ := hU.exists_basicOpen_le (V := ⟨A,hA⟩) ⟨z.val,hz⟩ (h z.property)
    obtain ⟨s, hs⟩ := affine_section L hU z.val (h z.property)
    refine ⟨r • s, fun y => ?_⟩
    rw [ev_smul_ne]
    constructor
    · intro hy
      have : y.val ∈ A ∩ S := ⟨hr hy.1, y.property⟩
      rw [e] at this
      exact Subtype.ext this
    · rintro rfl
      exact ⟨hzr,hs⟩
  choose t ht using single
  refine ⟨∑ z : S, t z, fun y hy => ?_⟩
  let a : S := ⟨y,hy⟩
  apply (nonvanishingFiber Y L.val L.property U _ y (h hy)).2
  change ev L.val y (h hy) (∑ z : S, t z) ≠ 0
  rw [map_sum, Finset.sum_eq_single a]
  · exact (ht a a).2 rfl
  · intro b _ hb
    exact not_ne_iff.mp (fun hn => hb ((ht b a).1 hn).symm)
  · simp

/-- A line bundle trivializes over the whole inverse image of a neighborhood
of any base point under a finite morphism (Stacks Project, Lemma 31.18.1). -/
theorem trivialize (q : Y ⟶ X) [IsFinite q] (L : LineBundle Y) (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (s : Γ(L.val, q ⁻¹ᵁ V)),
      ∀ (W : Y.Opens) (h : W ≤ q ⁻¹ᵁ V),
        Function.Bijective (fun r : Γ(Y,W) =>
          r • L.val.presheaf.map (homOfLE h).op s) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨s, hs⟩ := simultaneous L (hU.preimage q) (q ⁻¹' {x})
    (q.finite_preimage_singleton x) (q.isDiscrete_preimage_singleton x)
    (fun y hy => show q y ∈ U from (show q y = x from hy).symm ▸ hx)
  let V : X.Opens := ⟨(q '' (nonvanishing s : Set Y)ᶜ)ᶜ,
    (q.isClosedMap _ (nonvanishing s).isOpen.isClosed_compl).isOpen_compl⟩
  have hxV : x ∈ V := by
    rintro ⟨y, hy, e⟩
    exact hy (hs e)
  have hV : q ⁻¹ᵁ V ≤ nonvanishing s := by
    intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩
  have i := nonvanishingLe Y L.val _ s
  let t := restrictSection (homOfLE i) s
  refine ⟨V, hxV, restrictSection (homOfLE hV) t, fun W hW => ?_⟩
  change Function.Bijective (fun r : Γ(Y,W) =>
    r • LineBundles.restrictSection (homOfLE hW) (LineBundles.restrictSection (homOfLE hV) t))
  simp only [restrictSection_comp]
  exact (isIso_sectionMap_iff t).mp (nonvanishingTrivializes Y L.val _ s i) W (hW.trans hV)

end GeoVolumeTwo.FiniteLineTrivialization
