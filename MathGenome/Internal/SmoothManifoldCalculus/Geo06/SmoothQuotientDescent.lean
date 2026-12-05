import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothQuotientDescent

/-! Quotient maps and smooth descent for GEO-06 C06.03. -/

namespace Geo06.SmoothQuotientDescent

open _root_.SmoothManifolds.MapData
open Specs.Geo06.SmoothQuotientDescent
open Geo06.ManifoldMaps (manifoldContDiff_comp manifoldContDiff_restrict_open)
open Specs.Geo06.ManifoldMaps (openSubsetAtlasValue)
open Set Topology

def HasSmoothLocalSections.{u, v} : HasSmoothLocalSectionsType.{u, v} :=
  @HasSmoothLocalSectionsValue.{u, v}

/-- An open preimage pulls back along every section, giving an open
neighborhood in the target around each point of the set. -/
theorem quotient.{u, v} : quotientType.{u, v} := by
  intro m n a b M N _ _ S T q hsurj hq hsec
  refine ⟨isCoinducing_iff.mpr ?_, hsurj⟩
  intro B
  refine ⟨?_, fun hB => hB.preimage ?_⟩
  · intro hB
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨U, hU, hyU, s, hs, hqs⟩ := hsec y
    have hscont : Continuous s := continuous_iff_continuousAt.mpr fun z => (hs z).1
    let V : Set U := s ⁻¹' (q ⁻¹' B)
    have hV : IsOpen V := hB.preimage hscont
    have himage : IsOpen (Subtype.val '' V) := hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
    refine Filter.mem_of_superset (himage.mem_nhds ?_) ?_
    · refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      change q (s ⟨y, hyU⟩) ∈ B
      rwa [hqs]
    · rintro z ⟨w, hw, rfl⟩
      change q (s w) ∈ B at hw
      rwa [hqs] at hw
  · exact continuous_iff_continuousAt.mpr fun x => (hq x).1

/-- Choose a representative of each fiber and use the section formula to
prove smoothness on each open neighborhood. -/
theorem descent.{u, v, w} : descentType.{u, v, w} := by
  classical
  intro m n p a b c M N P _ _ _ S T R q hsurj _hq hsec h hh hfiber
  let hbar : N → P := fun y => h (Classical.choose (hsurj y))
  have hfactor : hbar ∘ q = h := by
    funext x
    exact hfiber _ x (Classical.choose_spec (hsurj (q x)))
  refine ⟨hbar, ⟨?_, hfactor⟩, ?_⟩
  · intro y
    obtain ⟨U, hU, hyU, s, hs, hqs⟩ := hsec y
    have hlocal : (fun z : U => hbar z.val) = h ∘ s := by
      funext z
      change hbar z.val = h (s z)
      rw [← hqs z]
      exact congrFun hfactor (s z)
    have hcomp := manifoldContDiff_comp (⊤ : ℕ∞)
      (openSubsetAtlasValue T.smoothStructure.val U hU) S.smoothStructure.val
      R.smoothStructure.val S.smoothStructure.property.1.1 s h hs hh
    rw [← hlocal] at hcomp
    exact ((manifoldContDiff_restrict_open (⊤ : ℕ∞) T.smoothStructure.val R.smoothStructure.val
      hbar U hU).mpr hcomp) y hyU
  · rintro g ⟨_, hg⟩
    funext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (congrFun hg x).trans (congrFun hfactor x).symm

/-- Descend each surjection along the other. Their smooth factors are
mutually inverse and the forward factor determines the diffeomorphism. -/
theorem sameFibers_diffeomorph.{u, v, w} : sameFibers_diffeomorphType.{u, v, w} := by
  intro m n p a b c M N P _ _ _ S T R q₁ q₂ hsurj₁ hsurj₂ hq₁ hq₂ hsec₁ hsec₂ hfibers
  obtain ⟨f, ⟨hf, hfeq⟩, _⟩ := descent
    S T R q₁ hsurj₁ hq₁ hsec₁ q₂ hq₂ (fun x x' h => (hfibers x x').mp h)
  obtain ⟨g, ⟨hg, hgeq⟩, _⟩ := descent
    S R T q₂ hsurj₂ hq₂ hsec₂ q₁ hq₁ (fun x x' h => (hfibers x x').mpr h)
  have hgf : Function.LeftInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj₁ y
    change g ((f ∘ q₁) x) = q₁ x
    rw [hfeq]
    exact congrFun hgeq x
  have hfg : Function.RightInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj₂ y
    change f ((g ∘ q₂) x) = q₂ x
    rw [hgeq]
    exact congrFun hfeq x
  let e : Diffeomorph T.smoothStructure.val R.smoothStructure.val :=
    { toEquiv := ⟨f, g, hgf, hfg⟩
      contDiff_toFun := hf
      contDiff_invFun := hg }
  refine ⟨e, hfeq, hgeq, ?_⟩
  intro d hd
  have hequiv : d.toEquiv = e.toEquiv := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj₁ y
    exact (congrFun hd x).trans (congrFun hfeq x).symm
  have ext : Function.Injective
      (ContDiffDiffeomorph.toEquiv :
        Diffeomorph T.smoothStructure.val R.smoothStructure.val → N ≃ P) := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ he
    cases he
    rfl
  exact ext hequiv

end Geo06.SmoothQuotientDescent
